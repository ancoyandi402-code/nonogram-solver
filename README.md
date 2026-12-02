[![b](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
![](https://make.fun/badge/nonogram-solver-01-run-20261202/ancoyandi402-code/nonogram-solver/rank.svg)
![](https://make.fun/badge/nonogram-solver-01-run-20261202/ancoyandi402-code/nonogram-solver/reward.svg)

# Nonogram Solver

A nonogram (paint-by-numbers) solver for the make.fun bounty "Build the best nonogram solver, 2 December 2026". One program, `main.ts`, reads every puzzle under `/input/<id>/puzzle.txt` and writes a solution grid to `/output/<id>/solution.txt`.

## How it solves

1. **Exact line solving.** Each row and column is solved by a forward/backward dynamic program over its block placements, fixing every cell that has the same value in all placements. Repeated to a fixed point over all lines.
2. **Probing.** When propagation stalls, every unknown cell is tried both ways; a value that contradicts is ruled out, and cells both trials agree on are fixed. Repeats until a full pass moves nothing.
3. **Backtracking search.** Branches on the placements of the most-constrained line (fewest placements, capped at 16), falling back to single-cell branching (filled first) in row-major order. Deterministic throughout.
4. **Work budgets, not clocks.** Search is capped by counted line solves (400,000 for small/medium puzzles, 100,000 for the 60-70 puzzles, which fail fast), so two runs on the same set write byte-identical output and the whole set finishes well under 60 seconds.

Node 22, standard library only (`node:fs`, `node:path`).
