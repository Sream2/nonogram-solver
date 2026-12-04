// End-to-end tests: generate seeded random nonograms, run the solver
// as the grader does, and verify every answer against its clues with
// an independent checker. Run: node --test tests/
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');

/** Deterministic PRNG (mulberry32) so the test puzzles never change. */
function rng(seed) {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === 1) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

/** Plant a random grid at the given density and return its puzzle text. */
function makePuzzle(seed, width, height, density) {
  const rand = rng(seed);
  const grid = Array.from({ length: width * height }, () => (rand() < density ? 1 : 0));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(lineClue(grid.slice(y * width, (y + 1) * width)));
  for (let x = 0; x < width; x++) {
    cols.push(lineClue(Array.from({ length: height }, (_, y) => grid[y * width + x])));
  }
  const fmt = (c) => (c.length === 0 ? '0' : c.join(' '));
  const text = [`${width} ${height}`, ...rows.map(fmt), ...cols.map(fmt)].join('\n') + '\n';
  return { text, rows, cols, width, height };
}

/** Independent checker: does this answer text satisfy every clue? */
function satisfies(answer, puzzle) {
  const lines = answer.replace(/\n$/, '').split('\n');
  if (lines.length !== puzzle.height) return false;
  const grid = [];
  for (const line of lines) {
    if (line.length !== puzzle.width) return false;
    const row = [];
    for (const ch of line) {
      if (ch === '#') row.push(1);
      else if (ch === '.') row.push(0);
      else return false;
    }
    grid.push(row);
  }
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < puzzle.height; y++) {
    if (!eq(lineClue(grid[y]), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < puzzle.width; x++) {
    if (!eq(lineClue(grid.map((r) => r[x])), puzzle.cols[x])) return false;
  }
  return true;
}

function runSolver(puzzles) {
  const base = mkdtempSync(join(tmpdir(), 'nonogram-test-'));
  const input = join(base, 'input');
  const output = join(base, 'output');
  puzzles.forEach((p, i) => {
    const id = `i${String(i + 1).padStart(3, '0')}`;
    mkdirSync(join(input, id), { recursive: true });
    writeFileSync(join(input, id, 'puzzle.txt'), p.text);
  });
  execFileSync(process.execPath, [join(ROOT, 'main.ts')], {
    env: { ...process.env, MAKEFUN_INPUT_DIR: input, MAKEFUN_OUTPUT_DIR: output },
    timeout: 120_000,
  });
  return puzzles.map((p, i) => {
    const id = `i${String(i + 1).padStart(3, '0')}`;
    return readFileSync(join(output, id, 'solution.txt'), 'utf8');
  });
}

test('solves seeded random puzzles across sizes', () => {
  const puzzles = [
    makePuzzle(11, 5, 5, 0.5),
    makePuzzle(22, 15, 15, 0.6),
    makePuzzle(33, 25, 20, 0.6),
    makePuzzle(44, 30, 25, 0.58),
    makePuzzle(55, 40, 40, 0.52),
  ];
  const answers = runSolver(puzzles);
  puzzles.forEach((p, i) => {
    assert.ok(
      satisfies(answers[i], p),
      `puzzle ${i + 1} (${p.width}x${p.height}) answer does not satisfy its clues`,
    );
  });
});

test('edge cases: empty grid and full grid', () => {
  const empty = makePuzzle(7, 6, 4, 0);
  const full = makePuzzle(8, 6, 4, 1);
  const [a, b] = runSolver([empty, full]);
  assert.ok(satisfies(a, empty));
  assert.ok(satisfies(b, full));
});

test('two runs write identical bytes', () => {
  const puzzles = [makePuzzle(99, 20, 18, 0.6), makePuzzle(100, 24, 24, 0.55)];
  const first = runSolver(puzzles);
  const second = runSolver(puzzles);
  assert.deepEqual(first, second);
  puzzles.forEach((p, i) => assert.ok(satisfies(first[i], p)));
});
