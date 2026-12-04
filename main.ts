// Nonogram solver for make.fun's nonogram-solver-01.
//
// Strategy: a complete bit-parallel line solver (forward/backward DP
// over block placements as bitsets) maintains, per line, the feasible
// start interval of every block plus a mask of ruled-out starts; forced
// cells and tightened intervals propagate to a fixed point. Search
// branches on the block with the fewest feasible starts, splitting its
// interval at the completion-weighted median, with restarts under
// growing node limits. Work is budgeted in DP units, never by the
// clock, so two runs write identical bytes; an instance whose budget
// runs out is still answered with a well-formed grid.
//
// Local run on the practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

/** puzzle.txt: "<width> <height>", then one clue line a row, then one a column; "0" is an empty clue. */
function parsePuzzle(text: string): Puzzle {
  const lines = text
    .split('\n')
    .map((s) => s.trim())
    .filter((s) => s.length > 0);
  const head = lines[0]!.split(/\s+/).map(Number);
  const width = head[0]!;
  const height = head[1]!;
  const clue = (s: string): number[] => {
    const nums = s.split(/\s+/).map(Number);
    return nums.length === 1 && nums[0] === 0 ? [] : nums;
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]!));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]!));
  return { width, height, rows, cols };
}

interface LineState {
  clue: number[];
  lo: Int32Array;
  hi: Int32Array;
  forb: bigint[];
}

type TrailRec =
  | { kind: 0; idx: number }
  | { kind: 1; line: number; j: number; lo: number; hi: number; forb: bigint };

function popcount(x: bigint): number {
  let c = 0;
  while (x !== 0n) {
    x &= x - 1n;
    c++;
  }
  return c;
}

class Solver {
  private readonly W: number;
  private readonly H: number;
  private readonly N: number;
  private readonly rowClues: number[][];
  private readonly colClues: number[][];
  readonly grid: Int8Array;
  private unknownCount: number;
  private readonly trail: TrailRec[] = [];
  work = 0;
  budget = Number.POSITIVE_INFINITY;
  private nodesLeft = 0;
  private rngState = 1;

  private readonly lines: LineState[] = [];
  private readonly lineUnknown: Int32Array;
  private readonly queue: number[] = [];
  private readonly inQueue: Uint8Array;

  private readonly lineBuf: Int8Array;
  private readonly outBuf: Int8Array;
  private readonly validStarts: bigint[];
  private readonly fwdCount: Float64Array;
  private readonly bwdCount: Float64Array;
  private readonly emptyBefore: Int32Array;
  private readonly impactF: Int32Array;
  private readonly impactE: Int32Array;
  private readonly fillWays: Float64Array;
  private readonly emptyWays: Float64Array;

  constructor(p: Puzzle) {
    this.W = p.width;
    this.H = p.height;
    this.N = p.width * p.height;
    this.rowClues = p.rows;
    this.colClues = p.cols;
    this.grid = new Int8Array(this.N);
    this.unknownCount = this.N;
    const maxL = Math.max(p.width, p.height);
    let maxK = 0;
    for (const c of [...p.rows, ...p.cols]) maxK = Math.max(maxK, c.length);
    this.lineBuf = new Int8Array(maxL);
    this.outBuf = new Int8Array(maxL);
    this.validStarts = new Array(maxK).fill(0n);
    this.fwdCount = new Float64Array((maxK + 1) * (maxL + 1));
    this.bwdCount = new Float64Array((maxK + 1) * (maxL + 1));
    this.emptyBefore = new Int32Array(maxL + 1);
    this.impactF = new Int32Array(this.N);
    this.impactE = new Int32Array(this.N);
    this.fillWays = new Float64Array(maxL);
    this.emptyWays = new Float64Array(maxL);
    this.inQueue = new Uint8Array(p.height + p.width);
    this.lineUnknown = new Int32Array(p.height + p.width);
    for (let y = 0; y < p.height; y++) this.lineUnknown[y] = p.width;
    for (let x = 0; x < p.width; x++) this.lineUnknown[p.height + x] = p.height;
    const mkLine = (clue: number[], L: number): LineState => {
      const k = clue.length;
      const lo = new Int32Array(k);
      const hi = new Int32Array(k);
      const forb: bigint[] = new Array(k).fill(0n);
      let prefix = 0;
      for (let j = 0; j < k; j++) {
        lo[j] = prefix;
        prefix += clue[j]! + 1;
      }
      let suffix = 0;
      for (let j = k - 1; j >= 0; j--) {
        hi[j] = L - suffix - clue[j]!;
        suffix += clue[j]! + 1;
      }
      return { clue, lo, hi, forb };
    };
    for (let y = 0; y < p.height; y++) this.lines.push(mkLine(p.rows[y]!, p.width));
    for (let x = 0; x < p.width; x++) this.lines.push(mkLine(p.cols[x]!, p.height));
    // Deterministic PRNG seeded from the puzzle itself (mulberry32).
    let h = 2166136261;
    for (const clue of [...p.rows, ...p.cols]) {
      for (const b of clue) h = Math.imul(h ^ (b + 1), 16777619);
      h = Math.imul(h ^ 0x9e3779b9, 16777619);
    }
    this.rngState = h >>> 0;
  }

  private rng(): number {
    this.rngState = (this.rngState + 0x6d2b79f5) >>> 0;
    let t = this.rngState;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }

  private cellAt(line: number, i: number): number {
    return line < this.H ? line * this.W + i : i * this.W + (line - this.H);
  }

  private lineLength(line: number): number {
    return line < this.H ? this.W : this.H;
  }

  private perpLine(line: number, i: number): number {
    return line < this.H ? this.H + i : i;
  }

  private setCell(idx: number, value: number): void {
    this.grid[idx] = value;
    this.trail.push({ kind: 0, idx });
    this.unknownCount--;
    this.lineUnknown[Math.floor(idx / this.W)]!--;
    this.lineUnknown[this.H + (idx % this.W)]!--;
  }

  private setBound(line: number, j: number, lo: number, hi: number, forb: bigint): void {
    const ls = this.lines[line]!;
    if (ls.lo[j] === lo && ls.hi[j] === hi && ls.forb[j] === forb) return;
    this.trail.push({ kind: 1, line, j, lo: ls.lo[j]!, hi: ls.hi[j]!, forb: ls.forb[j]! });
    ls.lo[j] = lo;
    ls.hi[j] = hi;
    ls.forb[j] = forb;
  }

  private undo(to: number): void {
    while (this.trail.length > to) {
      const rec = this.trail.pop()!;
      if (rec.kind === 0) {
        this.grid[rec.idx] = UNKNOWN;
        this.unknownCount++;
        this.lineUnknown[Math.floor(rec.idx / this.W)]!++;
        this.lineUnknown[this.H + (rec.idx % this.W)]!++;
      } else {
        const ls = this.lines[rec.line]!;
        ls.lo[rec.j] = rec.lo;
        ls.hi[rec.j] = rec.hi;
        ls.forb[rec.j] = rec.forb;
      }
    }
  }

  /**
   * One line solved exactly, bit-parallel, honouring each block's
   * start interval and forbidden starts. Fills outBuf with forced
   * cells, tightens intervals to the feasible start sets, and answers
   * false on contradiction.
   */
  private solveLine(line: number): boolean {
    const ls = this.lines[line]!;
    const clue = ls.clue;
    const L = this.lineLength(line);
    const k = clue.length;
    const cell = this.lineBuf;
    const out = this.outBuf;
    this.work += (L + 1) * (k + 1);
    let F = 0n;
    let E = 0n;
    for (let i = 0; i < L; i++) {
      const v = this.grid[this.cellAt(line, i)]!;
      cell[i] = v;
      if (v === FILLED) F |= 1n << BigInt(i);
      else if (v === EMPTY) E |= 1n << BigInt(i);
    }
    const cellMask = (1n << BigInt(L)) - 1n;
    const posMask = (1n << BigInt(L + 1)) - 1n;
    const notF = ~F & cellMask;
    const notE = ~E & cellMask;
    const move = notF;
    const move2 = move & (move >> 1n);
    const move4 = move2 & (move2 >> 2n);
    const move8 = move4 & (move4 >> 4n);
    const move16 = move8 & (move8 >> 8n);
    const move32 = move16 & (move16 >> 16n);
    const closeFwd = (x: bigint): bigint => {
      x |= (x & move) << 1n;
      x |= (x & move2) << 2n;
      x |= (x & move4) << 4n;
      x |= (x & move8) << 8n;
      x |= (x & move16) << 16n;
      x |= (x & move32) << 32n;
      return x & posMask;
    };
    const closeBwd = (x: bigint): bigint => {
      x |= (x >> 1n) & move;
      x |= (x >> 2n) & move2;
      x |= (x >> 4n) & move4;
      x |= (x >> 8n) & move8;
      x |= (x >> 16n) & move16;
      x |= (x >> 32n) & move32;
      return x & posMask;
    };
    const fitsArr: bigint[] = new Array(k);
    for (let j = 0; j < k; j++) {
      const b = clue[j]!;
      if (b > L) return false;
      let run = notE;
      for (let t = 1; t < b; t++) run &= run >> 1n;
      let fits = run & ((1n << BigInt(L - b + 1)) - 1n);
      fits &= (notF >> BigInt(b)) | (1n << BigInt(L - b));
      const rangeMask =
        ((1n << BigInt(ls.hi[j]! + 1)) - 1n) & ~((1n << BigInt(ls.lo[j]!)) - 1n);
      fits &= rangeMask & ~ls.forb[j]!;
      fitsArr[j] = fits;
    }
    const A: bigint[] = new Array(k + 1);
    A[0] = closeFwd(1n);
    for (let j = 0; j < k; j++) {
      const b = clue[j]!;
      const starts = A[j]! & fitsArr[j]!;
      let seeds = (starts << BigInt(b + 1)) & posMask;
      if (((starts >> BigInt(L - b)) & 1n) === 1n) seeds |= 1n << BigInt(L);
      A[j + 1] = closeFwd(seeds);
    }
    if (((A[k]! >> BigInt(L)) & 1n) === 0n) return false;
    const B: bigint[] = new Array(k + 1);
    B[k] = closeBwd(1n << BigInt(L));
    for (let j = k - 1; j >= 0; j--) {
      const b = clue[j]!;
      let starts = (B[j + 1]! >> BigInt(b + 1)) & fitsArr[j]!;
      if (((B[j + 1]! >> BigInt(L)) & 1n) === 1n) {
        starts |= fitsArr[j]! & (1n << BigInt(L - b));
      }
      B[j] = closeBwd(starts);
    }
    let canFill = 0n;
    let canEmpty = 0n;
    for (let j = 0; j <= k; j++) {
      canEmpty |= A[j]! & (B[j]! >> 1n) & notF;
    }
    for (let j = 0; j < k; j++) {
      const b = clue[j]!;
      let valid = A[j]! & fitsArr[j]! & (B[j + 1]! >> BigInt(b + 1));
      if (((B[j + 1]! >> BigInt(L)) & 1n) === 1n) {
        valid |= A[j]! & fitsArr[j]! & (1n << BigInt(L - b));
      }
      this.validStarts[j] = valid;
      let expand = valid;
      for (let t = 1; t < b; t++) expand |= valid << BigInt(t);
      canFill |= expand;
      canEmpty |= (valid << BigInt(b)) & cellMask;
    }
    canFill &= cellMask;
    canEmpty &= cellMask;
    const U = cellMask & ~F & ~E;
    if ((U & ~canFill & ~canEmpty) !== 0n) return false;
    const forcedF = canFill & ~canEmpty & U;
    const forcedE = canEmpty & ~canFill & U;
    for (let i = 0; i < L; i++) {
      const bit = 1n << BigInt(i);
      out[i] =
        (forcedF & bit) !== 0n ? FILLED : (forcedE & bit) !== 0n ? EMPTY : UNKNOWN;
    }
    // Tighten each block's interval to its feasible starts.
    for (let j = 0; j < k; j++) {
      const valid = this.validStarts[j]!;
      if (valid === 0n) return false;
      let lo = 0;
      while (((valid >> BigInt(lo)) & 1n) === 0n) lo++;
      let hi = L;
      while (((valid >> BigInt(hi)) & 1n) === 0n) hi--;
      const rangeMask =
        ((1n << BigInt(ls.hi[j]! + 1)) - 1n) & ~((1n << BigInt(ls.lo[j]!)) - 1n);
      const forb = ls.forb[j]! | (rangeMask & ~valid);
      this.setBound(line, j, lo, hi, forb);
    }
    return true;
  }

  /** Propagate forced cells from the seed lines to a fixed point. False on contradiction. */
  propagate(seeds: number[]): boolean {
    const q = this.queue;
    q.length = 0;
    let head = 0;
    for (const s of seeds) {
      if (this.inQueue[s] === 0) {
        this.inQueue[s] = 1;
        q.push(s);
      }
    }
    while (head < q.length) {
      const line = q[head++]!;
      this.inQueue[line] = 0;
      if (this.lineUnknown[line] === 0) continue;
      if (!this.solveLine(line)) {
        while (head < q.length) this.inQueue[q[head++]!] = 0;
        return false;
      }
      const L = this.lineLength(line);
      for (let i = 0; i < L; i++) {
        const v = this.outBuf[i]!;
        if (v === UNKNOWN || this.lineBuf[i] !== UNKNOWN) continue;
        this.setCell(this.cellAt(line, i), v);
        const perp = this.perpLine(line, i);
        if (this.inQueue[perp] === 0) {
          this.inQueue[perp] = 1;
          q.push(perp);
        }
      }
    }
    return true;
  }

  /**
   * Completion counts per feasible start of block j on a line (capped),
   * for choosing a balanced split. Returns ways indexed by start.
   */
  private startWays(line: number, block: number): Float64Array {
    const CAP = 1e12;
    const ls = this.lines[line]!;
    const clue = ls.clue;
    const L = this.lineLength(line);
    const k = clue.length;
    const stride = L + 1;
    this.work += (L + 1) * (k + 1);
    const cell = this.lineBuf;
    for (let i = 0; i < L; i++) cell[i] = this.grid[this.cellAt(line, i)]!;
    const emptyBefore = this.emptyBefore;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i]! + (cell[i] === EMPTY ? 1 : 0);
    }
    const fitsAt = (s: number, j: number): boolean => {
      const b = clue[j]!;
      if (s < ls.lo[j]! || s > ls.hi[j]!) return false;
      if (((ls.forb[j]! >> BigInt(s)) & 1n) === 1n) return false;
      return (
        s + b <= L &&
        emptyBefore[s + b]! - emptyBefore[s]! === 0 &&
        (s + b === L || cell[s + b] !== FILLED)
      );
    };
    const f = this.fwdCount;
    const g = this.bwdCount;
    f.fill(0, 0, (k + 1) * stride);
    f[0] = 1;
    for (let j = 0; j <= k; j++) {
      for (let i = 0; i <= L; i++) {
        const v = f[j * stride + i]!;
        if (v === 0) continue;
        if (i < L && cell[i] !== FILLED) {
          f[j * stride + i + 1] = Math.min(CAP, f[j * stride + i + 1]! + v);
        }
        if (j < k && fitsAt(i, j)) {
          const nxt = i + clue[j]! + 1 > L ? L : i + clue[j]! + 1;
          f[(j + 1) * stride + nxt] = Math.min(CAP, f[(j + 1) * stride + nxt]! + v);
        }
      }
    }
    g.fill(0, 0, (k + 1) * stride);
    g[k * stride + L] = 1;
    for (let j = k; j >= 0; j--) {
      for (let i = L; i >= 0; i--) {
        if (j === k && i === L) continue;
        let v = 0;
        if (i < L && cell[i] !== FILLED) v += g[j * stride + i + 1]!;
        if (j < k && fitsAt(i, j)) {
          const nxt = i + clue[j]! + 1 > L ? L : i + clue[j]! + 1;
          v += g[(j + 1) * stride + nxt]!;
        }
        g[j * stride + i] = Math.min(CAP, v);
      }
    }
    const ways = new Float64Array(L + 1);
    const b = clue[block]!;
    for (let s = 0; s + b <= L; s++) {
      if (!fitsAt(s, block)) continue;
      const nxt = s + b + 1 > L ? L : s + b + 1;
      ways[s] = Math.min(CAP, f[block * stride + s]! * g[(block + 1) * stride + nxt]!);
    }
    return ways;
  }

  /** Allowed-start count of a block (interval minus forbidden). */
  private allowedStarts(line: number, j: number): number {
    const ls = this.lines[line]!;
    const rangeMask =
      ((1n << BigInt(ls.hi[j]! + 1)) - 1n) & ~((1n << BigInt(ls.lo[j]!)) - 1n);
    return popcount(rangeMask & ~ls.forb[j]!);
  }

  /**
   * Count completions of one line (capped), filling fillWays/emptyWays
   * for its cells. Returns the total number of completions, capped.
   */
  private countLine(line: number): number {
    const CAP = 1e12;
    const ls = this.lines[line]!;
    const clue = ls.clue;
    const L = this.lineLength(line);
    const k = clue.length;
    const stride = L + 1;
    this.work += (L + 1) * (k + 1);
    const cell = this.lineBuf;
    for (let i = 0; i < L; i++) cell[i] = this.grid[this.cellAt(line, i)]!;
    const emptyBefore = this.emptyBefore;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i]! + (cell[i] === EMPTY ? 1 : 0);
    }
    const fitsAt = (s: number, j: number): boolean => {
      const b = clue[j]!;
      if (s < ls.lo[j]! || s > ls.hi[j]!) return false;
      if (((ls.forb[j]! >> BigInt(s)) & 1n) === 1n) return false;
      return (
        s + b <= L &&
        emptyBefore[s + b]! - emptyBefore[s]! === 0 &&
        (s + b === L || cell[s + b] !== FILLED)
      );
    };
    const f = this.fwdCount;
    const g = this.bwdCount;
    f.fill(0, 0, (k + 1) * stride);
    f[0] = 1;
    for (let j = 0; j <= k; j++) {
      for (let i = 0; i <= L; i++) {
        const v = f[j * stride + i]!;
        if (v === 0) continue;
        if (i < L && cell[i] !== FILLED) {
          f[j * stride + i + 1] = Math.min(CAP, f[j * stride + i + 1]! + v);
        }
        if (j < k && fitsAt(i, j)) {
          const nxt = i + clue[j]! + 1 > L ? L : i + clue[j]! + 1;
          f[(j + 1) * stride + nxt] = Math.min(CAP, f[(j + 1) * stride + nxt]! + v);
        }
      }
    }
    const total = f[k * stride + L]!;
    g.fill(0, 0, (k + 1) * stride);
    g[k * stride + L] = 1;
    for (let j = k; j >= 0; j--) {
      for (let i = L; i >= 0; i--) {
        if (j === k && i === L) continue;
        let v = 0;
        if (i < L && cell[i] !== FILLED) v += g[j * stride + i + 1]!;
        if (j < k && fitsAt(i, j)) {
          const nxt = i + clue[j]! + 1 > L ? L : i + clue[j]! + 1;
          v += g[(j + 1) * stride + nxt]!;
        }
        g[j * stride + i] = Math.min(CAP, v);
      }
    }
    const fw = this.fillWays;
    const ew = this.emptyWays;
    fw.fill(0, 0, L);
    ew.fill(0, 0, L);
    for (let j = 0; j < k; j++) {
      const b = clue[j]!;
      for (let s = 0; s + b <= L; s++) {
        const fv = f[j * stride + s]!;
        if (fv === 0 || !fitsAt(s, j)) continue;
        const nxt = s + b + 1 > L ? L : s + b + 1;
        const gv = g[(j + 1) * stride + nxt]!;
        if (gv === 0) continue;
        const ways = Math.min(CAP, fv * gv);
        for (let i = s; i < s + b; i++) fw[i] = Math.min(CAP, fw[i]! + ways);
        if (s + b < L) ew[s + b] = Math.min(CAP, ew[s + b]! + ways);
      }
    }
    for (let i = 0; i < L; i++) {
      if (cell[i] === FILLED) continue;
      let v = ew[i]!;
      for (let j = 0; j <= k; j++) {
        v += Math.min(CAP, f[j * stride + i]! * g[j * stride + i + 1]!);
      }
      ew[i] = Math.min(CAP, v);
    }
    return total;
  }

  /**
   * Enumerate placements of one line (respecting start intervals and
   * forbidden starts) as full cell-value arrays. At most `limit`.
   */
  private placements(line: number, limit: number): Int8Array[] {
    const ls = this.lines[line]!;
    const clue = ls.clue;
    const L = this.lineLength(line);
    const k = clue.length;
    this.work += (L + 1) * (k + 1);
    const cell = new Int8Array(L);
    for (let i = 0; i < L; i++) cell[i] = this.grid[this.cellAt(line, i)]!;
    const emptyBefore = this.emptyBefore;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i]! + (cell[i] === EMPTY ? 1 : 0);
    }
    const fitsAt = (s: number, j: number): boolean => {
      const b = clue[j]!;
      if (s < ls.lo[j]! || s > ls.hi[j]!) return false;
      if (((ls.forb[j]! >> BigInt(s)) & 1n) === 1n) return false;
      return (
        s + b <= L &&
        emptyBefore[s + b]! - emptyBefore[s]! === 0 &&
        (s + b === L || cell[s + b] !== FILLED)
      );
    };
    const suffixOk = new Uint8Array((k + 1) * (L + 1));
    suffixOk[k * (L + 1) + L] = 1;
    for (let j = k; j >= 0; j--) {
      for (let i = L; i >= 0; i--) {
        if (j === k && i === L) continue;
        let ok = false;
        if (i < L && cell[i] !== FILLED && suffixOk[j * (L + 1) + i + 1] === 1) ok = true;
        if (!ok && j < k && fitsAt(i, j)) {
          const nxt = i + clue[j]! + 1 > L ? L : i + clue[j]! + 1;
          if (suffixOk[(j + 1) * (L + 1) + nxt] === 1) ok = true;
        }
        suffixOk[j * (L + 1) + i] = ok ? 1 : 0;
      }
    }
    const out: Int8Array[] = [];
    const cur = new Int8Array(L).fill(EMPTY);
    const rec = (j: number, i: number): void => {
      if (out.length >= limit) return;
      if (j === k) {
        for (let t = i; t < L; t++) {
          if (cell[t] === FILLED) return;
          cur[t] = EMPTY;
        }
        out.push(Int8Array.from(cur));
        return;
      }
      const b = clue[j]!;
      for (let s = Math.max(i, ls.lo[j]!); s <= ls.hi[j]! && s + b <= L; s++) {
        if (s > i && cell[s - 1] === FILLED) break;
        if (!fitsAt(s, j)) continue;
        const nxt = s + b + 1 > L ? L : s + b + 1;
        if (suffixOk[(j + 1) * (L + 1) + nxt] === 0) continue;
        for (let t = i; t < s; t++) cur[t] = EMPTY;
        for (let t = s; t < s + b; t++) cur[t] = FILLED;
        if (s + b < L) cur[s + b] = EMPTY;
        rec(j + 1, nxt);
        if (out.length >= limit) return;
      }
    };
    rec(0, 0);
    return out;
  }

  /**
   * Probing at a search node: for each candidate cell (unknown cells
   * of the most constrained lines), try both values under propagation.
   * A contradicting value is ruled out; cells both branches settle the
   * same way are forced. Impacts are recorded for branching. Rounds
   * repeat while they settle anything (bounded). False on contradiction.
   */
  private probeNode(maxCandidates: number): boolean {
    const mark = new Int8Array(this.N);
    for (let round = 0; round < 4; round++) {
      if (this.work > this.budget) return true;
      const cells: number[] = [];
      for (let idx = 0; idx < this.N; idx++) {
        if (this.grid[idx] === UNKNOWN) cells.push(idx);
      }
      cells.sort((a, b) => {
        const sa = this.lineUnknown[Math.floor(a / this.W)]! + this.lineUnknown[this.H + (a % this.W)]!;
        const sb = this.lineUnknown[Math.floor(b / this.W)]! + this.lineUnknown[this.H + (b % this.W)]!;
        return sa - sb || a - b;
      });
      let progress = false;
      let probed = 0;
      for (const idx of cells) {
        if (probed >= maxCandidates) break;
        if (this.grid[idx] !== UNKNOWN) continue;
        if (this.work > this.budget) return true;
        probed++;
        const seeds = [Math.floor(idx / this.W), this.H + (idx % this.W)];
        const touched: number[] = [];
        let start = this.trail.length;
        this.setCell(idx, FILLED);
        const okF = this.propagate(seeds);
        if (okF) {
          for (let t = start; t < this.trail.length; t++) {
            const rec = this.trail[t]!;
            if (rec.kind === 0) {
              mark[rec.idx] = this.grid[rec.idx]!;
              touched.push(rec.idx);
            }
          }
        }
        this.impactF[idx] = okF ? this.trail.length - start : -1;
        this.undo(start);
        start = this.trail.length;
        this.setCell(idx, EMPTY);
        const okE = this.propagate(seeds);
        this.impactE[idx] = okE ? this.trail.length - start : -1;
        const common: number[] = [];
        const commonVal: number[] = [];
        if (okF && okE) {
          for (let t = start; t < this.trail.length; t++) {
            const rec = this.trail[t]!;
            if (rec.kind !== 0) continue;
            const c = rec.idx;
            if (c !== idx && mark[c] !== 0 && mark[c] === this.grid[c]) {
              common.push(c);
              commonVal.push(this.grid[c]!);
            }
          }
        }
        this.undo(start);
        for (const c of touched) mark[c] = 0;
        if (!okF && !okE) return false;
        if (!okF || !okE) {
          this.setCell(idx, okF ? FILLED : EMPTY);
          if (!this.propagate(seeds)) return false;
          progress = true;
        } else if (common.length > 0) {
          const seeds2: number[] = [];
          for (let i = 0; i < common.length; i++) {
            const c = common[i]!;
            if (this.grid[c] !== UNKNOWN) continue;
            this.setCell(c, commonVal[i]!);
            seeds2.push(Math.floor(c / this.W), this.H + (c % this.W));
          }
          if (!this.propagate(seeds2)) return false;
          progress = true;
        }
      }
      if (!progress) break;
    }
    return true;
  }

  /**
   * Depth-first search: probe, then branch on the probed cell with the
   * most balanced impacts (fallback: most balanced cell of the line
   * with fewest unknowns, by completion counts).
   */
  private search(depth: number): boolean {
    if (this.unknownCount === 0) return this.verify();
    if (this.work > this.budget || this.nodesLeft-- <= 0) return false;
    if (!this.probeNode(220)) return false;
    if (this.unknownCount === 0) return this.verify();
    if (this.work > this.budget) return false;
    let best = -1;
    let bestScore = -1;
    for (let idx = 0; idx < this.N; idx++) {
      if (this.grid[idx] !== UNKNOWN) continue;
      const f = this.impactF[idx]!;
      const e = this.impactE[idx]!;
      if (f < 0 || e < 0) continue;
      const score = Math.min(f, e) * 4096 + f + e;
      if (score > bestScore) {
        bestScore = score;
        best = idx;
      }
    }
    let order: number[];
    if (best >= 0 && bestScore > 0) {
      order = this.impactF[best]! >= this.impactE[best]! ? [FILLED, EMPTY] : [EMPTY, FILLED];
    } else {
      let bestLine = -1;
      let bestUnknown = Number.POSITIVE_INFINITY;
      for (let line = 0; line < this.H + this.W; line++) {
        const u = this.lineUnknown[line]!;
        if (u > 0 && u < bestUnknown) {
          bestUnknown = u;
          bestLine = line;
        }
      }
      if (bestLine < 0) return this.verify();
      this.countLine(bestLine);
      const L = this.lineLength(bestLine);
      let bestPos = -1;
      let bestBalance = -1;
      for (let i = 0; i < L; i++) {
        if (this.lineBuf[i] !== UNKNOWN) continue;
        const balance = Math.min(this.fillWays[i]!, this.emptyWays[i]!);
        if (balance > bestBalance) {
          bestBalance = balance;
          bestPos = i;
        }
      }
      if (bestPos < 0) return this.verify();
      best = this.cellAt(bestLine, bestPos);
      order =
        this.fillWays[bestPos]! >= this.emptyWays[bestPos]!
          ? [FILLED, EMPTY]
          : [EMPTY, FILLED];
    }
    if (this.rng() < 0.2) order = [order[1]!, order[0]!];
    const seeds = [Math.floor(best / this.W), this.H + (best % this.W)];
    for (const v of order) {
      const mark = this.trail.length;
      this.setCell(best, v);
      if (this.propagate(seeds) && this.search(depth + 1)) return true;
      this.undo(mark);
      if (this.work > this.budget || this.nodesLeft <= 0) return false;
    }
    return false;
  }

  /** Check the completed grid against every clue. */
  verify(): boolean {
    const check = (cells: number[], clue: number[]): boolean => {
      const runs: number[] = [];
      let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) {
          runs.push(run);
          run = 0;
        }
      }
      if (run > 0) runs.push(run);
      return runs.length === clue.length && runs.every((r, i) => r === clue[i]);
    };
    for (let y = 0; y < this.H; y++) {
      const row: number[] = [];
      for (let x = 0; x < this.W; x++) row.push(this.grid[y * this.W + x]!);
      if (!check(row, this.rowClues[y]!)) return false;
    }
    for (let x = 0; x < this.W; x++) {
      const col: number[] = [];
      for (let y = 0; y < this.H; y++) col.push(this.grid[y * this.W + x]!);
      if (!check(col, this.colClues[x]!)) return false;
    }
    return true;
  }

  private initialized = false;
  private rootMark = 0;
  private nextNodeLimit = 300;

  /**
   * Solve within the work budget (an absolute cap on this.work, so a
   * second call with a larger budget resumes where the first stopped).
   * The grid keeps whatever was settled, solved or not.
   */
  solve(budget: number): boolean {
    this.budget = budget;
    if (!this.initialized) {
      this.initialized = true;
      const all = Array.from({ length: this.H + this.W }, (_, i) => i);
      if (!this.propagate(all)) return false;
      if (this.unknownCount === 0) return this.verify();
      this.rootMark = this.trail.length;
    }
    if (this.unknownCount === 0) return this.verify();
    while (this.work <= this.budget) {
      this.nodesLeft = this.nextNodeLimit;
      if (this.search(0)) return true;
      this.undo(this.rootMark);
      if (this.nodesLeft > 0) return false; // tree exhausted: no solution (should not happen)
      this.nextNodeLimit = Math.floor(this.nextNodeLimit * 1.7);
    }
    return false;
  }

  /** The answer text: one line a row, '#' filled, '.' otherwise. */
  gridText(): string {
    const rows: string[] = [];
    for (let y = 0; y < this.H; y++) {
      let row = '';
      for (let x = 0; x < this.W; x++) {
        row += this.grid[y * this.W + x] === FILLED ? '#' : '.';
      }
      rows.push(row);
    }
    return rows.join('\n') + '\n';
  }
}

// Total DP work units for the whole set, tuned on the practice set so a
// fully exhausted budget stays well inside the 60-second wall.
const TOTAL_BUDGET = 220_000_000;
// First-pass work units per instance: enough for the small/medium tiers.
const FIRST_PASS = 40_000_000;

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const instances = ids.map((id) => {
    const puzzle = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
    return { id, puzzle, area: puzzle.width * puzzle.height };
  });
  // Smallest first: bank the quick instances, roll leftover budget into the large ones.
  instances.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));
  const solvers = instances.map((inst) => ({ inst, solver: new Solver(inst.puzzle), solved: false }));
  let remaining = TOTAL_BUDGET;
  // Pass 1: every instance gets a fair first budget, enough for the
  // small and medium tiers; unused work rolls forward.
  for (const entry of solvers) {
    const before = entry.solver.work;
    entry.solved = entry.solver.solve(Math.min(entry.solver.work + FIRST_PASS, entry.solver.work + remaining));
    remaining -= entry.solver.work - before;
  }
  // Pass 2: whatever is left goes to the unsolved instances, weighted by size.
  const unsolved = solvers.filter((e) => !e.solved);
  let remainingWeight = unsolved.reduce((s, e) => s + Math.pow(e.inst.area, 1.5), 0);
  for (const entry of unsolved) {
    if (remaining <= 0) break;
    const weight = Math.pow(entry.inst.area, 1.5);
    const share = Math.floor((remaining * weight) / remainingWeight);
    const before = entry.solver.work;
    entry.solved = entry.solver.solve(entry.solver.work + share);
    remaining -= entry.solver.work - before;
    remainingWeight -= weight;
  }
  for (const entry of solvers) {
    mkdirSync(join(outputDir, entry.inst.id), { recursive: true });
    writeFileSync(join(outputDir, entry.inst.id, 'solution.txt'), entry.solver.gridText());
  }
}

main();
