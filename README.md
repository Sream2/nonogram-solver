# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Sream2/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Sream2/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

An entry for the make.fun bounty "Build the best nonogram solver,
2 December 2026": one program answers a set of ten drawn nonograms
(paint-by-numbers puzzles) inside a single 60-second run.

## Approach

- **Complete line solving, bit-parallel.** Each row and column is
  solved exactly by a forward/backward DP over block placements,
  computed with 70-bit masks: every cell that all valid completions
  of the line agree on is forced, and contradictions surface at once.
- **Start intervals.** The line solver also maintains, per block, the
  interval of feasible start positions plus a mask of ruled-out
  starts, tightened to the exact feasible set on every solve.
- **Propagation.** Forced cells requeue their crossing lines until a
  fixed point; a trail makes every guess cheap to undo.
- **Probing.** At each search node, candidate cells are tried both
  ways under propagation: a value that contradicts is ruled out, and
  cells both branches settle the same way are forced. The recorded
  impacts pick the branching cell.
- **Search with restarts.** Depth-first search branches on the probed
  cell with the most balanced impacts, under growing node limits and
  a PRNG seeded from the puzzle, so restarts explore different trees
  while two runs still write identical bytes.
- **Work budgeting.** Effort is counted in DP units, never by the
  clock. Instances are solved smallest-first with a fair first-pass
  budget each; leftover work rolls into the unsolved ones. An
  instance that exhausts its budget is still answered with a
  well-formed grid.

On the kit's practice set this scores 600,000 of 1,000,000 (the six
small and medium instances solved; the house baseline scores
200,000), in about 36 seconds of wall time locally.

## How it runs

The entrypoint is `main.ts` (Node 22, no dependencies, no network).
It reads every `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` (`#` for filled, `.` for empty, one line
a row). `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the
mounts for local runs:

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Tests

```sh
node --test tests/solver.test.mjs
```

The tests generate seeded random puzzles at several sizes, run the
solver end to end, and verify every answer against its clues with an
independent checker, plus a byte-for-byte determinism check.

## Files

- `main.ts` — the entrypoint the grader runs
- `tests/solver.test.mjs` — end-to-end tests
- `LICENSE` — MIT
- `.makefun/owner.json` — wallet claim file for the entry
