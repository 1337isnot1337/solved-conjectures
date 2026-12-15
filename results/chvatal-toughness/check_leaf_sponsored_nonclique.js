"use strict";
const assert = require("node:assert/strict");

let checked = 0;
function matchings(nodes, emit, edges = []) {
  if (nodes.length === 0) return emit(edges);
  const [v, ...rest] = nodes;
  matchings(rest, emit, edges);
  for (let i = 0; i < rest.length; ++i) {
    matchings(rest.filter((_, j) => i !== j), emit, [...edges, [v, rest[i]]]);
  }
}

function check(n, m, missing, e) {
  assert(n >= m + 2 * e + 2);
  const g = Array.from({length: n}, (_, i) =>
    Array.from({length: n}, (_, j) => i !== j));
  const missingDegree = Array(n).fill(0);
  for (const [a, b] of missing) {
    g[a][b] = g[b][a] = false;
    ++missingDegree[a]; ++missingDegree[b];
  }
  assert(missingDegree.every(x => x <= e));
  for (let i = 0; i < 2 * m; i += 2) g[i][i+1] = g[i+1][i] = true;
  function mark(v, w) {
    return (v ^ w) === 1 && Math.floor(v / 2) < m ? 1 << Math.floor(v / 2) : 0;
  }
  function extend(v, visited, marked) {
    if (visited === (1 << n) - 1) {
      return g[v][0] && (marked | mark(v, 0)) === (1 << m) - 1;
    }
    for (let w = 1; w < n; ++w) {
      if (!(visited & (1 << w)) && g[v][w] &&
          extend(w, visited | (1 << w), marked | mark(v, w))) return true;
    }
    return false;
  }
  assert(extend(0, 1, 0), JSON.stringify({n, m, missing, e}));
  ++checked;
}

for (let n = 5; n <= 8; ++n) {
  for (let m = 2; m <= Math.min(3, n - 4); ++m) {
    matchings([...Array(n).keys()], edges => check(n, m, edges, 1));
  }
}

let seed = 73;
function rand(n) {
  seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5;
  return (seed >>> 0) % n;
}
for (let trial = 0; trial < 600; ++trial) {
  const n = 8 + rand(3);
  const m = 2 + rand(Math.min(3, n - 6) - 1);
  const e = 2, d = Array(n).fill(0), edges = [];
  for (let j = 0; j < 5 * n; ++j) {
    const a = rand(n), b = rand(n);
    if (a !== b && d[a] < e && d[b] < e &&
        !edges.some(([u,v]) => (u === a && v === b) || (u === b && v === a))) {
      edges.push([a,b]); ++d[a]; ++d[b];
    }
  }
  check(n, m, edges, e);
}

let budgets = 0;
for (let d = 0; d <= 20; ++d) {
  for (let q = 0; q <= 25; ++q) {
    for (let m = 2; m <= 32; ++m) {
      for (let L = Math.ceil(m / 2); L <= m; ++L) {
        const T = 3*d + 3 + q;
        const e = Math.floor((m + q*L - 2) / 2);
        const u = L*(T - d - 2) - (m-L)*(2*d+1);
        assert(u >= q*L);
        assert(2*(2*m + u - 1 - e) >= 2*m + u + m);
        ++budgets;
      }
    }
  }
}
console.log("Leaf-sponsored nonclique separators: " + checked +
  " exact protected-cycle fixtures; " + budgets + " spare-port budget comparisons.");
