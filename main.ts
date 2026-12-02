// Nonogram solver — written from scratch (line DP + propagation + probing + DFS).
// Deterministic: no clock reads, no unseeded randomness, work-based budgets only.
// Cells: 0 = unknown, 1 = filled, 2 = empty.
// Usage: node /bot/main.ts  (reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt)
import * as fs from "node:fs";
import * as path from "node:path";

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Clues = number[][];

function parsePuzzle(text: string): { W: number; H: number; rowClues: Clues; colClues: Clues } {
  const lines = text.split(/\r?\n/);
  let p = 0;
  while (p < lines.length && lines[p].trim() === "") p++;
  const dims = lines[p++].trim().split(/\s+/).map(Number);
  const W = dims[0];
  const H = dims[1];
  const readClue = (): number[] => {
    while (p < lines.length && lines[p].trim() === "") p++;
    if (p >= lines.length) return [];
    const parts = lines[p++].trim().split(/\s+/).filter((s) => s !== "");
    const nums = parts.map(Number).filter((n) => n !== 0);
    return nums;
  };
  const rowClues: Clues = [];
  for (let r = 0; r < H; r++) rowClues.push(readClue());
  const colClues: Clues = [];
  for (let c = 0; c < W; c++) colClues.push(readClue());
  return { W, H, rowClues, colClues };
}

// ---- reusable scratch buffers for solveLine (no per-call allocation) ----
const MAXN = 128;
const STRIDE = 129; // maxK + 1
const bufFillPref = new Int32Array(MAXN + 1);
const bufEmptyPref = new Int32Array(MAXN + 1);
const bufPref = new Uint8Array((MAXN + 1) * STRIDE);
const bufSuff = new Uint8Array((MAXN + 2) * STRIDE);
const bufCanEmpty = new Uint8Array(MAXN);
const bufDiff = new Int32Array(MAXN + 1);

// Solve one line in place. `cells` is an Int8Array of length N (0/1/2).
// Returns false when the line has no valid placement (contradiction).
// Forced cells are written back into `cells`. `work` counts line solves.
function solveLine(cells: Int8Array, clues: number[], work: { n: number }): boolean {
  work.n++;
  const N = cells.length;
  const k = clues.length;
  let f = 0;
  let e = 0;
  for (let i = 0; i < N; i++) {
    if (cells[i] === FILLED) f++;
    else if (cells[i] === EMPTY) e++;
    bufFillPref[i + 1] = f;
    bufEmptyPref[i + 1] = e;
  }
  // pref[i][j]: first j clues fit in first i cells, all FILLED there covered.
  for (let i = 0; i <= N; i++) bufPref[i * STRIDE] = bufFillPref[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) bufPref[j] = 0; // pref[0][j>0] = 0
  for (let j = 1; j <= k; j++) {
    const c = clues[j - 1];
    let idx = STRIDE + j; // P[1][j]
    for (let i = 1; i <= N; i++, idx += STRIDE) {
      let v = 0;
      if (cells[i - 1] !== FILLED && bufPref[idx - STRIDE]) v = 1;
      else if (i >= c && bufEmptyPref[i] - bufEmptyPref[i - c] === 0 && (i - c - 1 < 0 || cells[i - c - 1] !== FILLED)) {
        const px = i - c - 1;
        if (px < 0 ? j - 1 === 0 : bufPref[px * STRIDE + j - 1]) v = 1;
      }
      bufPref[idx] = v;
    }
  }
  if (!bufPref[N * STRIDE + k]) return false;
  // suff[i][j]: clues j..k-1 fit in cells [i, N), all FILLED there covered.
  for (let i = 0; i <= N; i++) bufSuff[i * STRIDE + k] = bufFillPref[N] - bufFillPref[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bufSuff[N * STRIDE + j] = 0; // suff[N][j<k] = 0
  for (let j = k - 1; j >= 0; j--) {
    const c = clues[j];
    let idx = (N - 1) * STRIDE + j; // S[N-1][j]
    for (let i = N - 1; i >= 0; i--, idx -= STRIDE) {
      let v = 0;
      if (cells[i] !== FILLED && bufSuff[idx + STRIDE]) v = 1;
      else if (i + c <= N && bufEmptyPref[i + c] - bufEmptyPref[i] === 0) {
        if (j === k - 1) {
          if (bufSuff[(i + c) * STRIDE + k]) v = 1;
        } else if (i + c < N && cells[i + c] !== FILLED && bufSuff[(i + c + 1) * STRIDE + j + 1]) {
          v = 1;
        }
      }
      bufSuff[idx] = v;
    }
  }
  // canEmpty[x]: some j with pref[x][j] && suff[x+1][j].
  bufCanEmpty.fill(0, 0, N);
  for (let x = 0; x < N; x++) {
    for (let j = 0; j <= k; j++) {
      if (bufPref[x * STRIDE + j] && bufSuff[(x + 1) * STRIDE + j]) { bufCanEmpty[x] = 1; break; }
    }
  }
  // canFill[x]: difference array over valid block starts.
  bufDiff.fill(0, 0, N + 1);
  for (let j = 0; j < k; j++) {
    const c = clues[j];
    for (let p = 0; p + c <= N; p++) {
      if (bufEmptyPref[p + c] - bufEmptyPref[p] !== 0) continue;
      if (j > 0) {
        if (p === 0 || cells[p - 1] === FILLED) continue;
        if (!bufPref[(p - 1) * STRIDE + j]) continue;
      }
      if (j === k - 1) {
        if (!bufSuff[(p + c) * STRIDE + k]) continue;
      } else {
        if (p + c >= N || cells[p + c] === FILLED) continue;
        if (!bufSuff[(p + c + 1) * STRIDE + j + 1]) continue;
      }
      bufDiff[p]++;
      bufDiff[p + c]--;
    }
  }
  let run = 0;
  for (let x = 0; x < N; x++) {
    run += bufDiff[x];
    const cf = run > 0 ? 1 : 0;
    const ce = bufCanEmpty[x];
    if (cells[x] === UNKNOWN) {
      if (cf && !ce) cells[x] = FILLED;
      else if (ce && !cf) cells[x] = EMPTY;
      else if (!cf && !ce) return false;
    }
  }
  return true;
}

// ---- propagation + search (appended second write) ----

interface Ctx {
  W: number;
  H: number;
  rowClues: Clues;
  colClues: Clues;
  work: { n: number };
}

function countUnknown(grid: Uint8Array): number {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Hoisted propagate scratch (propagate is never re-entered, so sharing is safe).
const pgRowDirty = new Uint8Array(MAXN);
const pgColDirty = new Uint8Array(MAXN);
const pgRowScratch = new Int8Array(MAXN);
const pgRowBefore = new Int8Array(MAXN);
const pgColScratch = new Int8Array(MAXN);
const pgColBefore = new Int8Array(MAXN);

// Propagate line solving to a fixed point. Returns false on contradiction.
// When seedRow/seedCol >= 0, only that row/col start dirty (cheap trial runs).
function propagate(grid: Uint8Array, ctx: Ctx, seedRow = -1, seedCol = -1): boolean {
  const { W, H, rowClues, colClues, work } = ctx;
  const rowDirty = pgRowDirty;
  const colDirty = pgColDirty;
  const rowScratch = pgRowScratch;
  const rowBefore = pgRowBefore;
  const colScratch = pgColScratch;
  const colBefore = pgColBefore;
  rowDirty.fill(0, 0, H);
  colDirty.fill(0, 0, W);
  if (seedRow < 0) {
    rowDirty.fill(1, 0, H);
    colDirty.fill(1, 0, W);
  } else {
    rowDirty[seedRow] = 1;
    colDirty[seedCol] = 1;
  }
  let anyDirty = true;
  while (anyDirty) {
    anyDirty = false;
    for (let r = 0; r < H; r++) {
      if (!rowDirty[r]) continue;
      rowDirty[r] = 0;
      for (let c = 0; c < W; c++) rowScratch[c] = grid[r * W + c];
      rowBefore.set(rowScratch);
      if (!solveLine(rowScratch.subarray(0, W), rowClues[r], work)) return false;
      for (let c = 0; c < W; c++) {
        if (rowScratch[c] !== rowBefore[c]) {
          grid[r * W + c] = rowScratch[c];
          if (!colDirty[c]) { colDirty[c] = 1; anyDirty = true; }
        }
      }
    }
    for (let c = 0; c < W; c++) {
      if (!colDirty[c]) continue;
      colDirty[c] = 0;
      for (let r = 0; r < H; r++) colScratch[r] = grid[r * W + c];
      colBefore.set(colScratch);
      if (!solveLine(colScratch.subarray(0, H), colClues[c], work)) return false;
      for (let r = 0; r < H; r++) {
        if (colScratch[r] !== colBefore[r]) {
          grid[r * W + c] = colScratch[r];
          if (!rowDirty[r]) { rowDirty[r] = 1; anyDirty = true; }
        }
      }
    }
  }
  return true;
}

// Pick the unknown cell in the line (row or col) with fewest unknowns.
function pickCell(grid: Uint8Array, ctx: Ctx): number {
  const { W, H } = ctx;
  let bestIdx = -1;
  let bestUnknown = Infinity;
  for (let r = 0; r < H; r++) {
    let u = 0;
    let first = -1;
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] === UNKNOWN) { u++; if (first < 0) first = r * W + c; }
    }
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestIdx = first; }
  }
  for (let c = 0; c < W; c++) {
    let u = 0;
    let first = -1;
    for (let r = 0; r < H; r++) {
      if (grid[r * W + c] === UNKNOWN) { u++; if (first < 0) first = r * W + c; }
    }
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestIdx = first; }
  }
  return bestIdx;
}

// Trial: set cell to value, propagate on a copy (seeded to its row/col).
// Returns resolved-cell count, or -1 on contradiction.
function trial(grid: Uint8Array, ctx: Ctx, idx: number, value: number, beforeUnknown: number): number {
  const copy = grid.slice();
  copy[idx] = value;
  if (!propagate(copy, ctx, Math.floor(idx / ctx.W), idx % ctx.W)) return -1;
  return beforeUnknown - countUnknown(copy);
}

interface SearchState {
  nodes: number;
  nodeCap: number;
  lineCap: number;
  gaveUp: boolean;
}

function dfs(grid: Uint8Array, ctx: Ctx, st: SearchState, firstIdx = -1): boolean {
  if (st.gaveUp) return false;
  if (ctx.work.n > st.lineCap) { st.gaveUp = true; return false; }
  st.nodes++;
  if (st.nodes > st.nodeCap) { st.gaveUp = true; return false; }
  if (!propagate(grid, ctx)) return false;
  const unk = countUnknown(grid);
  if (unk === 0) return true;
  const idx = firstIdx >= 0 && grid[firstIdx] === UNKNOWN ? firstIdx : pickCell(grid, ctx);
  if (idx < 0) return true;
  const fillRes = trial(grid, ctx, idx, FILLED, unk);
  if (fillRes < 0) {
    grid[idx] = EMPTY;
    return dfs(grid, ctx, st);
  }
  const emptyRes = trial(grid, ctx, idx, EMPTY, unk);
  if (emptyRes < 0) {
    grid[idx] = FILLED;
    return dfs(grid, ctx, st);
  }
  const order = fillRes >= emptyRes ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const copy = grid.slice();
    copy[idx] = v;
    if (dfs(copy, ctx, st)) {
      grid.set(copy);
      return true;
    }
    if (st.gaveUp) return false;
  }
  return false;
}

function solveOne(W: number, H: number, rowClues: Clues, colClues: Clues): { grid: Uint8Array; solved: boolean; work: number } {
  const work = { n: 0 };
  const ctx: Ctx = { W, H, rowClues, colClues, work };
  const grid = new Uint8Array(W * H);
  const st: SearchState = { nodes: 0, nodeCap: 5000, lineCap: 100000, gaveUp: false };
  if (!propagate(grid, ctx)) return { grid, solved: false, work: work.n };
  // Probing rounds: scan unknown cells; a one-sided contradiction forces the other value.
  let bestIdx = -1;
  for (let round = 0; round < 400 && work.n < st.lineCap; round++) {
    const unk = countUnknown(grid);
    if (unk === 0) break;
    let forced = false;
    let roundBest = -1;
    let roundBestScore = -1;
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] !== UNKNOWN) continue;
      if (work.n >= st.lineCap) { st.gaveUp = true; break; }
      const f = trial(grid, ctx, idx, FILLED, unk);
      if (f < 0) { grid[idx] = EMPTY; forced = true; break; }
      const e = trial(grid, ctx, idx, EMPTY, unk);
      if (e < 0) { grid[idx] = FILLED; forced = true; break; }
      const sc = f < e ? f : e;
      if (sc > roundBestScore) { roundBestScore = sc; roundBest = idx; }
    }
    if (st.gaveUp) break;
    if (forced) {
      if (!propagate(grid, ctx)) break;
      continue;
    }
    bestIdx = roundBest;
    break; // full round, nothing forced -> fall through to DFS
  }
  const solved = countUnknown(grid) === 0 ? true : !st.gaveUp && dfs(grid, ctx, st, bestIdx);
  return { grid, solved, work: work.n };
}

function main(): void {
  const inDir = "/input";
  const outDir = "/output";
  let ids: string[] = [];
  try {
    ids = fs.readdirSync(inDir, { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) => d.name).sort();
  } catch {
    return;
  }
  for (const id of ids) {
    try {
      const text = fs.readFileSync(path.join(inDir, id, "puzzle.txt"), "utf8");
      const { W, H, rowClues, colClues } = parsePuzzle(text);
      const { grid } = solveOne(W, H, rowClues, colClues);
      const lines: string[] = [];
      for (let r = 0; r < H; r++) {
        let s = "";
        for (let c = 0; c < W; c++) s += grid[r * W + c] === FILLED ? "#" : ".";
        lines.push(s);
      }
      const outPath = path.join(outDir, id);
      fs.mkdirSync(outPath, { recursive: true });
      fs.writeFileSync(path.join(outPath, "solution.txt"), lines.join("\n") + "\n", "utf8");
    } catch {
      // Always emit a format-valid file even on error (a wrong grid beats a missing one).
      try {
        const outPath = path.join(outDir, id);
        fs.mkdirSync(outPath, { recursive: true });
        fs.writeFileSync(path.join(outPath, "solution.txt"), "", "utf8");
      } catch { /* ignore */ }
    }
  }
}

main();
