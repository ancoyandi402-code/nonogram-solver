// A nonogram solver: exact line solving by forward/backward dynamic programming,
// fixed-point propagation, probing at the root (capped), and depth-first search
// that branches on the placements of the most constrained line (single cells as
// a fallback). Node 22, standard library only. Deterministic: every choice is
// fixed by the grid itself, and all work is capped by counted operations, never
// by the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work is counted in line solves (one exact solve of one row or column). The cap
// is per puzzle and is the same every run, so two runs on one set write the same
// bytes. Placement enumeration is charged a little for each line it reads.
let WORK = 0;
let WORK_LIMIT = 0;
let PROBE_LIMIT = 0;

/** A puzzle: width, height, row clues (top to bottom) and column clues (left to right). */
function readPuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

/**
 * One line solved exactly. `line` holds 0/1/2 (unknown/filled/empty) and `clue` its
 * block lengths. Every placement of the blocks consistent with the known cells is
 * weighed; `out` gets the cells every placement agrees on. Answers false when no
 * placement fits (a contradiction), true otherwise.
 */
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  // fwd[j * W1 + i]: blocks 0..j-1 fit in cells [0, i).
  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
        else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  // bwd[j * W2 + i]: blocks j..k-1 fit in cells [i, L).
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1 ? 1 : 0;
        else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
      }
      bwd[base + i] = ok;
    }
  }
  // canEmpty[c]: some split j has the first j blocks before c and the rest after it.
  const canEmpty = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // canFill[c]: some block of some placement covers c (difference array over starts).
  const mark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s]++;
      mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

/**
 * Line solving to a fixed point on `grid` (changed in place). Only lines flagged
 * dirty are solved, and a line that changes flags its crossing lines dirty.
 * `dirtyRows`/`dirtyCols` start the dirty sets (all lines when left out).
 * Answers 'solved', 'stuck' or 'contradiction'; 'stuck' also when the work cap runs out.
 */
function propagate(p, grid, dirtyRows = null, dirtyCols = null) {
  const W = p.width;
  const H = p.height;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++WORK > WORK_LIMIT) return 'stuck';
      if (!solveLine(rowBuf, p.rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++WORK > WORK_LIMIT) return 'stuck';
      if (!solveLine(colBuf, p.cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

/** Whether a full grid satisfies every clue. */
function verify(p, grid) {
  const W = p.width;
  const H = p.height;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const cells = grid.subarray(y * W, (y + 1) * W);
    if (!same(lineClue(cells), p.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const cells = new Int8Array(H);
    for (let y = 0; y < H; y++) cells[y] = grid[y * W + x];
    if (!same(lineClue(cells), p.cols[x])) return false;
  }
  return true;
}

/** The block lengths of one line of cells (FILLED runs). */
function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

/** Line solving with one cell set, on a copy: the copy and its status. Only the cell's row and column start dirty, so a trial is incremental, not a fresh solve. */
function trial(p, grid, cell, value) {
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(p.height);
  const dc = new Uint8Array(p.width);
  dr[(cell / p.width) | 0] = 1;
  dc[cell % p.width] = 1;
  return { grid: g, status: propagate(p, g, dr, dc) };
}

/**
 * Probing on `grid` (changed in place): line solving, then every unknown cell
 * tried filled and empty. A value that contradicts is ruled out (the other is
 * set); the cells both trials agree on are set; it goes on until a full pass
 * moves nothing. A trial that ends solved IS a solution, so it is returned.
 * Stops at PROBE_LIMIT as 'stuck', so a puzzle where probing is dear does not
 * eat the whole budget; answers 'solved', 'stuck' or 'contradiction'.
 */
function probe(p, grid) {
  let status = propagate(p, grid);
  if (status !== 'stuck') return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(p, grid, cell, FILLED);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(p, grid, cell, EMPTY);
      if (WORK > PROBE_LIMIT || WORK > WORK_LIMIT) return 'stuck';
      if (b.status === 'solved') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          const s = propagate(p, grid);
          if (s !== 'stuck') return s;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

/**
 * All placements of a line's blocks consistent with its known cells, up to `cap`
 * of them (a full Int8Array of FILLED/EMPTY each). Range checks are O(1) through
 * prefix sums, so one enumeration is cheap. Stops as soon as `cap` are found, so
 * a line with more placements than that just reads as "many".
 */
function enumPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const fPre = new Int32Array(L + 1);
  const ePre = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    fPre[i + 1] = fPre[i] + (line[i] === FILLED ? 1 : 0);
    ePre[i + 1] = ePre[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => fPre[b] - fPre[a] === 0;
  const noEmpty = (a, b) => ePre[b] - ePre[a] === 0;
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const sufMin = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) sufMin[j] = sufMin[j + 1] + clue[j] + (j < k - 1 ? 1 : 0);
  const rec = (j, pos) => {
    if (out.length >= cap) return;
    if (j === k) {
      if (!noFilled(pos, L)) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    const last = j === k - 1;
    const maxS = L - sufMin[j];
    for (let s = pos; s <= maxS; s++) {
      if (!noFilled(pos, s)) break;
      if (!noEmpty(s, s + len)) continue;
      if (!last && line[s + len] === FILLED) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      // After a block that is not the last, the next starts past its separator;
      // after the last block the rest of the line just has to be empty.
      rec(j + 1, last ? s + len : s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

/**
 * The line to branch on: among the rows and columns with the fewest unknown
 * cells, the first few are tried, and the first whose placements number 2 to 16
 * is the branch. Answers null when none of them is that tight, and the search
 * falls back to one cell. Only a few lines are ever enumerated per node.
 */
function pickBranch(p, grid) {
  const W = p.width;
  const H = p.height;
  const cands = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) cands.push({ isRow: true, index: y, n });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) cands.push({ isRow: false, index: x, n });
  }
  cands.sort((a, b) => a.n - b.n || (a.isRow === b.isRow ? a.index - b.index : a.isRow ? -1 : 1));
  const lineBuf = new Int8Array(Math.max(W, H));
  const tries = Math.min(4, cands.length);
  for (let t = 0; t < tries; t++) {
    const c = cands[t];
    // A line with many unknowns has an enormous placement tree; enumerating it
    // is dear and uncounted, so only tight lines are ever enumerated.
    if (c.n > 20) return null;
    const L = c.isRow ? W : H;
    if (c.isRow) {
      for (let i = 0; i < L; i++) lineBuf[i] = grid[c.index * W + i];
    } else {
      for (let i = 0; i < L; i++) lineBuf[i] = grid[i * W + c.index];
    }
    WORK++;
    const pls = enumPlacements(lineBuf.subarray(0, L), c.isRow ? p.rows[c.index] : p.cols[c.index], 17);
    if (pls.length >= 2 && pls.length <= 16) return { isRow: c.isRow, index: c.index, placements: pls };
    if (WORK > WORK_LIMIT) return null;
  }
  return null;
}

/** The first unknown cell of the row or column with the fewest unknown cells. */
function pickCell(p, grid) {
  const W = p.width;
  const H = p.height;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

/** Depth-first search: probe at the root, propagate deeper, then branch. */
function dfs(p, grid, depth) {
  const status = depth === 0 ? probe(p, grid) : propagate(p, grid);
  if (WORK > WORK_LIMIT) return null;
  if (status === 'contradiction') return null;
  if (status === 'solved') return grid;
  const b = pickBranch(p, grid);
  if (b) {
    for (const pl of b.placements) {
      const g = grid.slice();
      if (b.isRow) {
        for (let x = 0; x < p.width; x++) g[b.index * p.width + x] = pl[x];
      } else {
        for (let y = 0; y < p.height; y++) g[y * p.width + b.index] = pl[y];
      }
      const s = dfs(p, g, depth + 1);
      if (s) return s;
      if (WORK > WORK_LIMIT) return null;
    }
    return null;
  }
  const cell = pickCell(p, grid);
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const s = dfs(p, g, depth + 1);
    if (s) return s;
    if (WORK > WORK_LIMIT) return null;
  }
  return null;
}

/** One puzzle solved, or its propagated partial grid when the work cap runs out. */
function solvePuzzle(p) {
  WORK = 0;
  // Big puzzles (60-70 a side) leave ~4,000 cells unknown after line solving and
  // do not settle inside any budget that fits the 60s wall, so they get a small
  // cap and fail fast. Small and medium ones get a cap five times the most work
  // a solvable one has needed, so a hard one fails fast instead of eating the wall.
  const big = p.width * p.height > 2500;
  WORK_LIMIT = big ? 100000 : 400000;
  PROBE_LIMIT = big ? 20000 : 150000;
  const grid = new Int8Array(p.width * p.height);
  return dfs(p, grid, 0) ?? grid;
}

for (const id of readdirSync(I).sort()) {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p);
  const rows = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
