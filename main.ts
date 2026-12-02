// Nonogram solver, written from scratch for make.fun's nonogram-solver-01 bounty.
// Approach: exact DP line solver (counts every placement of a line's blocks that
// is consistent with the known cells, intersects them to find forced cells),
// constraint propagation over rows+columns with a work queue, and depth-first
// search that branches on the line with the fewest remaining placements
// (enumerating its placements when there are few, else branching on one cell).
// Work is budgeted by a per-puzzle node count derived from puzzle size only:
// no clock reads, no randomness, no network, so two runs agree byte for byte.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Placement counts are capped; only whether a count is 0, small, or large matters.
const CAP = 1000000000;
// Branch on a line's placements directly when it has at most this many.
const ENUM_LIMIT = 16;
// Puzzles are at most 70 a side; keep scratch comfortably above that.
const MAXL = 96;
const MAXK = 96;

// Scratch buffers shared by the line routines (sequential use only).
const cnt = new Float64Array((MAXK + 1) * (MAXL + 1)); // placement counts, capped
const suf = new Uint8Array((MAXK + 1) * (MAXL + 1)); // suffix feasibility
const ext = new Int8Array(MAXL + 1); // line + forced-empty sentinel cell
const ePref = new Int32Array(MAXL + 2); // prefix counts of EMPTY cells in ext
const fPref = new Int32Array(MAXL + 2); // prefix counts of FILLED cells in ext
const diff = new Int32Array(MAXL + 1); // range marks for "can be filled"
const canEmptyArr = new Uint8Array(MAXL);
const forcedIdx = new Int32Array(MAXL);
const forcedVal = new Int8Array(MAXL);
const lineBuf = new Int8Array(MAXL);
// Placement count of the line analyze() most recently examined.
let lastTotal = 0;
// Cached placement counts per line, refreshed by propagate() whenever it
// solves that line; at a propagation fixpoint they match the current grid.
const rowCount = new Float64Array(MAXL);
const colCount = new Float64Array(MAXL);

// ---------------------------------------------------------------------------
// Line analysis.
//
// A line has length L and clue (block lengths). ext is the line plus one
// forced-empty sentinel cell at index L, so a placement may end at L-1.
//
// cnt[j][i] = number of ways (capped at CAP) to place the first j blocks in
// ext[0..i) with cell i-1 empty (or i == 0). Feasibility of the whole line is
// cnt[k][M] > 0, M = L + 1.
// suf[j][i] = 1 when blocks j..k-1 can be placed in ext[i..M) given that cell
// i-1 is empty (or i == 0).
//
// Full analysis also works out, for every cell, whether some consistent
// placement fills it and whether some leaves it empty, and records the cells
// where only one of those holds (forced cells) in forcedIdx/forcedVal.
// Returns: count-only mode -> total placement count (0 = contradiction);
// full mode -> -1 on contradiction, else the number of forced cells found.
// ---------------------------------------------------------------------------
function analyze(line, L, clue, full) {
  const k = clue.length;
  const M = L + 1;
  const stride = M + 1;
  for (let i = 0; i < L; i++) ext[i] = line[i];
  ext[L] = EMPTY;
  ePref[0] = 0;
  fPref[0] = 0;
  for (let i = 0; i < M; i++) {
    ePref[i + 1] = ePref[i] + (ext[i] === EMPTY ? 1 : 0);
    fPref[i + 1] = fPref[i] + (ext[i] === FILLED ? 1 : 0);
  }

  // Count DP.
  cnt[0] = 1;
  for (let i = 1; i <= M; i++) cnt[i] = ext[i - 1] !== FILLED ? cnt[i - 1] : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * stride;
    const pbase = (j - 1) * stride;
    for (let i = 0; i <= M; i++) {
      let v = 0;
      if (i >= 1 && ext[i - 1] !== FILLED) v = cnt[base + i - 1];
      if (i >= len + 1) {
        const prev = i - len - 1;
        if (ext[i - 1] !== FILLED && cnt[pbase + prev] > 0 && ePref[i - 1] - ePref[prev] === 0) {
          v += cnt[pbase + prev];
          if (v > CAP) v = CAP;
        }
      }
      cnt[base + i] = v;
    }
  }
  const total = cnt[k * stride + M];
  lastTotal = total;
  if (!full) return total;
  if (total <= 0) return -1;

  // Suffix DP.
  for (let i = M; i >= 0; i--) {
    suf[k * stride + i] = i === M ? 1 : ext[i] !== FILLED ? suf[k * stride + i + 1] : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * stride;
    const nbase = (j + 1) * stride;
    for (let i = M; i >= 0; i--) {
      let v = 0;
      if (i < M && ext[i] !== FILLED && suf[base + i + 1]) v = 1;
      if (i + len <= L && ePref[i + len] - ePref[i] === 0 && ext[i + len] !== FILLED && suf[nbase + i + len + 1]) v = 1;
      suf[base + i] = v;
    }
  }

  // Which cells can be filled: union of the spans of every valid block start.
  for (let i = 0; i <= L; i++) diff[i] = 0;
  for (let b = 0; b < k; b++) {
    const len = clue[b];
    const cbase = b * stride;
    const sbase = (b + 1) * stride;
    for (let s = 0; s + len <= L; s++) {
      if (cnt[cbase + s] > 0 && ePref[s + len] - ePref[s] === 0 && ext[s + len] !== FILLED && suf[sbase + s + len + 1]) {
        diff[s]++;
        diff[s + len]--;
      }
    }
  }
  // Which cells can be empty: a split of the blocks around the cell. The
  // prefix must end with the cell itself empty (cnt[j][p+1]), so a block may
  // end exactly at p-1 with p as its following gap.
  for (let p = 0; p < L; p++) canEmptyArr[p] = 0;
  for (let j = 0; j <= k; j++) {
    const base = j * stride;
    for (let p = 0; p < L; p++) {
      if (cnt[base + p + 1] > 0 && suf[base + p + 1]) canEmptyArr[p] = 1;
    }
  }

  let n = 0;
  let run = 0;
  for (let p = 0; p < L; p++) {
    run += diff[p];
    const canFill = run > 0;
    const canEmpty = canEmptyArr[p] === 1;
    if (line[p] === UNKNOWN) {
      if (!canFill && !canEmpty) return -1;
      if (canFill && !canEmpty) {
        forcedIdx[n] = p;
        forcedVal[n] = FILLED;
        n++;
      } else if (!canFill && canEmpty) {
        forcedIdx[n] = p;
        forcedVal[n] = EMPTY;
        n++;
      }
    }
  }
  return n;
}

// Enumerate every placement of a line (as Int8Array of 0/1 over its L cells),
// up to `limit` of them. Call analyze(line, L, clue, true) first so the
// cnt/suf/ext/ePref/fPref scratch reflects this line.
function enumeratePlacements(line, L, clue, limit) {
  const k = clue.length;
  const M = L + 1;
  const stride = M + 1;
  const cur = new Int8Array(L);
  const results = [];
  const rec = (b, pos) => {
    if (results.length >= limit) return;
    if (b === k) {
      if (fPref[L] - fPref[pos] === 0) results.push(cur.slice());
      return;
    }
    const len = clue[b];
    const cbase = b * stride;
    const sbase = (b + 1) * stride;
    for (let s = pos; s + len <= L; s++) {
      if (fPref[s] - fPref[pos] !== 0) continue; // gap before this block: no filled cell
      if (cnt[cbase + s] <= 0) continue;
      if (ePref[s + len] - ePref[s] !== 0) continue; // block must not cover an empty cell
      if (ext[s + len] === FILLED) continue; // cell after the block must be empty
      if (!suf[sbase + s + len + 1]) continue;
      for (let i = s; i < s + len; i++) cur[i] = 1;
      rec(b + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = 0;
      if (results.length >= limit) return;
    }
  };
  rec(0, 0);
  return results;
}

// ---------------------------------------------------------------------------
// Propagation: line-solve the seed lines, then every line a newly fixed cell
// touches, until nothing moves. Returns false on contradiction.
// Line ids: 0..H-1 are rows, H..H+W-1 are columns.
// ---------------------------------------------------------------------------
function propagate(grid, W, H, rows, cols, seeds) {
  const total = H + W;
  const inQ = new Uint8Array(total);
  const q = [];
  for (const id of seeds) {
    if (!inQ[id]) {
      inQ[id] = 1;
      q.push(id);
    }
  }
  let head = 0;
  while (head < q.length) {
    const id = q[head++];
    inQ[id] = 0;
    if (id < H) {
      const r = id;
      for (let c = 0; c < W; c++) lineBuf[c] = grid[r * W + c];
      const res = analyze(lineBuf, W, rows[r], true);
      if (res < 0) return false;
      rowCount[r] = lastTotal;
      for (let i = 0; i < res; i++) {
        const c = forcedIdx[i];
        grid[r * W + c] = forcedVal[i];
        const cid = H + c;
        if (!inQ[cid]) {
          inQ[cid] = 1;
          q.push(cid);
        }
      }
    } else {
      const c = id - H;
      for (let r = 0; r < H; r++) lineBuf[r] = grid[r * W + c];
      const res = analyze(lineBuf, H, cols[c], true);
      if (res < 0) return false;
      colCount[c] = lastTotal;
      for (let i = 0; i < res; i++) {
        const r = forcedIdx[i];
        grid[r * W + c] = forcedVal[i];
        if (!inQ[r]) {
          inQ[r] = 1;
          q.push(r);
        }
      }
    }
  }
  return true;
}

// Pick the unsolved line with the fewest remaining placements, using the
// counts propagate() cached (current at a fixpoint). When that count is
// small, enumerate its placements and branch on them; otherwise branch on
// the line's first unknown cell (filled first).
function chooseBranch(grid, W, H, rows, cols) {
  let best = null;
  for (let r = 0; r < H; r++) {
    let unk = 0;
    for (let c = 0; c < W; c++) if (grid[r * W + c] === UNKNOWN) unk++;
    if (unk === 0) continue;
    const n = rowCount[r];
    if (n <= 0) return { kind: 'dead' };
    if (best === null || n < best.count) best = { isRow: true, idx: r, count: n, len: W };
  }
  for (let c = 0; c < W; c++) {
    let unk = 0;
    for (let r = 0; r < H; r++) if (grid[r * W + c] === UNKNOWN) unk++;
    if (unk === 0) continue;
    const n = colCount[c];
    if (n <= 0) return { kind: 'dead' };
    if (best === null || n < best.count) best = { isRow: false, idx: c, count: n, len: H };
  }
  if (best === null) return { kind: 'dead' };
  const clue = best.isRow ? rows[best.idx] : cols[best.idx];
  if (best.count <= ENUM_LIMIT) {
    if (best.isRow) {
      for (let c = 0; c < W; c++) lineBuf[c] = grid[best.idx * W + c];
    } else {
      for (let r = 0; r < H; r++) lineBuf[r] = grid[r * W + best.idx];
    }
    analyze(lineBuf, best.len, clue, true);
    const placements = enumeratePlacements(lineBuf, best.len, clue, ENUM_LIMIT + 1);
    if (placements.length > 0 && placements.length <= ENUM_LIMIT) {
      return { kind: 'placements', isRow: best.isRow, idx: best.idx, placements };
    }
  }
  let cell = -1;
  if (best.isRow) {
    for (let c = 0; c < W; c++) {
      if (grid[best.idx * W + c] === UNKNOWN) {
        cell = best.idx * W + c;
        break;
      }
    }
  } else {
    for (let r = 0; r < H; r++) {
      if (grid[r * W + best.idx] === UNKNOWN) {
        cell = r * W + best.idx;
        break;
      }
    }
  }
  return { kind: 'cell', cell };
}

function applyPlacement(grid, W, H, br, pl) {
  if (br.isRow) {
    const r = br.idx;
    for (let c = 0; c < W; c++) grid[r * W + c] = pl[c] === 1 ? FILLED : EMPTY;
  } else {
    const c = br.idx;
    for (let r = 0; r < H; r++) grid[r * W + c] = pl[r] === 1 ? FILLED : EMPTY;
  }
}

function placementSeeds(br, W, H) {
  const seeds = [];
  if (br.isRow) {
    seeds.push(br.idx);
    for (let c = 0; c < W; c++) seeds.push(H + c);
  } else {
    seeds.push(H + br.idx);
    for (let r = 0; r < H; r++) seeds.push(r);
  }
  return seeds;
}

// ---------------------------------------------------------------------------
// Depth-first search. nodesLeft is a shared budget; exhausting it throws
// BUDGET, which the caller catches and falls back to the propagated grid.
// ---------------------------------------------------------------------------
let nodesLeft = 0;
const BUDGET = {};

function dfs(grid, W, H, rows, cols, seeds) {
  if (nodesLeft <= 0) throw BUDGET;
  nodesLeft--;
  if (!propagate(grid, W, H, rows, cols, seeds)) return null;
  let firstUnknown = -1;
  for (let i = 0; i < W * H; i++) {
    if (grid[i] === UNKNOWN) {
      firstUnknown = i;
      break;
    }
  }
  if (firstUnknown < 0) return grid;
  const br = chooseBranch(grid, W, H, rows, cols);
  if (br.kind === 'dead') return null;
  if (br.kind === 'placements') {
    const seeds2 = placementSeeds(br, W, H);
    for (const pl of br.placements) {
      const g2 = grid.slice();
      applyPlacement(g2, W, H, br, pl);
      const r = dfs(g2, W, H, rows, cols, seeds2);
      if (r) return r;
    }
    return null;
  }
  const cell = br.cell;
  const r0 = Math.floor(cell / W);
  const c0 = cell % W;
  const seeds2 = [r0, H + c0];
  const g2 = grid.slice();
  g2[cell] = FILLED;
  let res = dfs(g2, W, H, rows, cols, seeds2);
  if (res) return res;
  const g3 = grid.slice();
  g3[cell] = EMPTY;
  return dfs(g3, W, H, rows, cols, seeds2);
}

// ---------------------------------------------------------------------------
// Verification: does a full grid satisfy every row and column clue?
// ---------------------------------------------------------------------------
function lineMatches(grid, start, step, len, clue) {
  let bi = 0;
  let run = 0;
  for (let i = 0; i < len; i++) {
    const v = grid[start + i * step];
    if (v === FILLED) {
      run++;
    } else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

function verifyGrid(grid, W, H, rows, cols) {
  for (let r = 0; r < H; r++) {
    if (!lineMatches(grid, r * W, 1, W, rows[r])) return false;
  }
  for (let c = 0; c < W; c++) {
    if (!lineMatches(grid, c, W, H, cols[c])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Probing: one pass over the unknown cells. For each, try it filled and
// empty on copies and propagate. A value that contradicts is ruled out, and
// the whole propagated grid of the surviving trial is adopted (its forced
// cells are all valid consequences). When neither value contradicts, every
// cell the two trials agree on is forced, and the grid is re-propagated.
// Returns { forced, solved }: how many cells the pass forced, and whether
// a trial solved the puzzle outright.
// ---------------------------------------------------------------------------
function probeRound(grid, W, H, rows, cols, allSeeds) {
  let forced = 0;
  const cells = W * H;
  for (let idx = 0; idx < cells; idx++) {
    if (grid[idx] !== UNKNOWN) continue;
    const r = (idx / W) | 0;
    const c = idx % W;
    const seeds = [r, H + c];
    const gF = grid.slice();
    gF[idx] = FILLED;
    const okF = propagate(gF, W, H, rows, cols, seeds);
    const gE = grid.slice();
    gE[idx] = EMPTY;
    const okE = propagate(gE, W, H, rows, cols, seeds);
    if (!okF && !okE) return { forced, solved: false, contradiction: true };
    if (okF && isFull(gF)) {
      grid.set(gF);
      return { forced: forced + 1, solved: true };
    }
    if (okE && isFull(gE)) {
      grid.set(gE);
      return { forced: forced + 1, solved: true };
    }
    if (!okF) {
      grid.set(gE);
      forced++;
      continue;
    }
    if (!okE) {
      grid.set(gF);
      forced++;
      continue;
    }
    let changed = 0;
    for (let i = 0; i < cells; i++) {
      if (grid[i] === UNKNOWN && gF[i] !== UNKNOWN && gF[i] === gE[i]) {
        grid[i] = gF[i];
        changed++;
      }
    }
    if (changed > 0) {
      forced += changed;
      propagate(grid, W, H, rows, cols, allSeeds);
    }
  }
  return { forced, solved: false };
}

function isFull(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
  return true;
}

// ---------------------------------------------------------------------------
// One puzzle. Node budget scales with puzzle size only (never the clock).
// ---------------------------------------------------------------------------
function solvePuzzle(p) {
  const { W, H, rows, cols } = p;
  const cells = W * H;
  // Node budget scales with puzzle size only (never the clock). It is kept
  // modest: with propagation this weak on the largest grids, deep search
  // there spends the wall for nothing, while the smaller grids settle
  // within a few hundred nodes.
  const budget = 500 + ((cells / 10) | 0);
  const allSeeds = [];
  for (let i = 0; i < H + W; i++) allSeeds.push(i);

  // Fallback answer: the grid line solving alone settles (well-formed always).
  const base = new Int8Array(cells);
  propagate(base, W, H, rows, cols, allSeeds);

  // Probing rounds until a pass stops forcing cells (single-cell probes have
  // no more power on this puzzle) — at most a few passes. A pass that forces
  // only a couple of cells is spent: stop rather than re-probing a grid
  // where probes have nothing left to find.
  let probedSolved = false;
  const probeStop = Math.max(2, (cells / 500) | 0);
  for (let pass = 0; pass < 6; pass++) {
    const res = probeRound(base, W, H, rows, cols, allSeeds);
    if (res.solved) {
      probedSolved = true;
      break;
    }
    if (res.contradiction || res.forced < probeStop) break;
  }
  if (probedSolved && verifyGrid(base, W, H, rows, cols)) return base;

  nodesLeft = budget;
  let solved = null;
  try {
    const grid = base.slice();
    solved = dfs(grid, W, H, rows, cols, allSeeds);
  } catch (e) {
    if (e !== BUDGET) throw e;
  }
  if (solved && verifyGrid(solved, W, H, rows, cols)) return solved;
  return base;
}

// ---------------------------------------------------------------------------
// Parsing and main loop.
// ---------------------------------------------------------------------------
function parseClue(text) {
  const t = text.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const W = Number(parts[0]);
  const H = Number(parts[1]);
  const rows = [];
  const cols = [];
  for (let y = 0; y < H; y++) rows.push(parseClue(lines[1 + y] ?? ''));
  for (let x = 0; x < W; x++) cols.push(parseClue(lines[1 + H + x] ?? ''));
  return { W, H, rows, cols };
}

function main() {
  const ids = readdirSync(INPUT).sort();
  for (const id of ids) {
    const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    const grid = solvePuzzle(p);
    const out = [];
    for (let r = 0; r < p.H; r++) {
      let s = '';
      for (let c = 0; c < p.W; c++) s += grid[r * p.W + c] === FILLED ? '#' : '.';
      out.push(s);
    }
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), out.join('\n') + '\n');
  }
}

main();
