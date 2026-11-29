// Fast exact drop-in for makefun-diff 1.0.0.
// Same rule as vendor/makefun-diff/index.js (header there states it):
// tokenize on '\n', common prefix then suffix, Myers greedy search with
// deletion-preferred tie-break, no edge pruning, snake after every step,
// first path to reach both ends; patch with 3 lines of context, hunks merged
// when at most 6 kept lines apart, '%' after a line with no trailing newline.
// Speed: lines interned to integer ids (one Map), Myers on Int32Arrays with
// a stored V-trace, backtracking to rebuild the exact same edit script.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

function tokenize(text, lines, ids, intern, state) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  let count = 0;
  for (let i = 0; i < last; i++) {
    const line = parts[i] + '\n';
    lines[count] = line;
    let id = intern.get(line);
    if (id === undefined) { id = state.next++; intern.set(line, id); }
    ids[count] = id;
    count++;
  }
  if (parts[last] !== '') {
    const line = parts[last];
    lines[count] = line;
    let id = intern.get(line);
    if (id === undefined) { id = state.next++; intern.set(line, id); }
    ids[count] = id;
    count++;
  }
  lines.length = count;
  return count;
}

/**
 * The edit runs of a into b (Int32Arrays of interned line ids, lengths n, m):
 * [{kind, count}] in order, kinds KEEP/DELETE/INSERT, exactly the runs
 * makefun-diff's editRuns returns for the same slices.
 * Returns also the edit distance d (for diagnostics).
 */
function editRuns(a, b, n, m) {
  const trace = [];
  let v0 = new Int32Array(1);
  let x = 0;
  const lim0 = n < m ? n : m;
  while (x < lim0 && a[x] === b[x]) x++;
  v0[0] = x;
  trace.push(v0);
  if (x >= n && x >= m) {
    return { runs: x > 0 ? [{ kind: KEEP, count: x }] : [], d: 0 };
  }
  let D = -1;
  let K = 0;
  const maxEdit = n + m;
  outer:
  for (let d = 1; d <= maxEdit; d++) {
    const v = new Int32Array(2 * d + 1);
    const prev = trace[d - 1];
    const lastJ = 2 * d - 2;
    for (let j = 0; j <= 2 * d; j += 2) {
      const k = j - d;
      const xr = j >= 2 ? prev[j - 2] : -1;
      const xa = j <= lastJ ? prev[j] : -1;
      const canDel = xr >= 0 && xr < n;
      const canIns = xa >= 0 && (xa - (k + 1)) < m;
      if (!canDel && !canIns) { v[j] = -1; continue; }
      const xDel = canDel ? xr + 1 : -2;
      const xIns = canIns ? xa : -2;
      let xx = xDel >= xIns ? xDel : xIns;
      const lim = n < m + k ? n : m + k;
      while (xx < lim && a[xx] === b[xx - k]) xx++;
      v[j] = xx;
      if (xx >= n && xx - k >= m) { D = d; K = k; trace.push(v); break outer; }
    }
    trace.push(v);
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');
  const rev = [];
  const pushRev = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else rev.push([kind, count]);
  };
  let k = K;
  let xx = trace[D][K + D];
  for (let d = D; d >= 1; d--) {
    const prev = trace[d - 1];
    const lastJ = 2 * d - 2;
    const j = k + d;
    const xr = j >= 2 ? prev[j - 2] : -1;
    const xa = j <= lastJ ? prev[j] : -1;
    const canDel = xr >= 0 && xr < n;
    const canIns = xa >= 0 && (xa - (k + 1)) < m;
    const xDel = canDel ? xr + 1 : -2;
    const xIns = canIns ? xa : -2;
    if (xDel >= xIns) {
      pushRev(KEEP, xx - xDel);
      pushRev(DELETE, 1);
      xx = xr;
      k = k - 1;
    } else {
      pushRev(KEEP, xx - xIns);
      pushRev(INSERT, 1);
      xx = xa;
      k = k + 1;
    }
  }
  pushRev(KEEP, xx);
  rev.reverse();
  return { runs: rev.map(([kind, count]) => ({ kind, count })), d: D };
}

function written(op, line, out) {
  if (line.endsWith('\n')) out.push(op + line);
  else out.push(op + line + '\n%\n');
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const intern = new Map();
  const state = { next: 0 };
  const aLines = [];
  const bLines = [];
  const aIds = new Int32Array(input.old.length + 1);
  const bIds = new Int32Array(input.new.length + 1);
  const n = tokenize(input.old, aLines, aIds, intern, state);
  const m = tokenize(input.new, bLines, bIds, intern, state);
  const a = aIds.subarray(0, n);
  const b = bIds.subarray(0, m);

  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const mid = editRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix), n - prefix - suffix, m - prefix - suffix);
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of mid.runs) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) { o += r.count; p += r.count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) { c.dels += r.count; o += r.count; deleted += r.count; }
    else { c.ins += r.count; p += r.count; inserted += r.count; }
  }

  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) written('=', aLines[at], out);
      for (let i = 0; i < c.dels; i++) written('-', aLines[c.o + i], out);
      for (let i = 0; i < c.ins; i++) written('+', bLines[c.p + i], out);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) written('=', aLines[at], out);
  }
  return out.join('');
}
