"use strict";
const assert = require("node:assert/strict");
let seed = 491, tested = 0, matchings = 0, cuts = 0, colorTests = 0;
function rand(n) { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return (seed >>> 0) % n; }
function components(A, mask) {
  let c = 0;
  while (mask) {
    let frontier = mask & -mask; mask ^= frontier;
    ++c;
    while (frontier) {
      const b = frontier & -frontier; frontier ^= b;
      const u = 31 - Math.clz32(b), next = A[u] & mask;
      mask ^= next; frontier |= next;
    }
  }
  return c;
}
const leq = (a,b) => a[1] === 0 ? b[1] === 0 :
  (b[1] === 0 || a[0]*b[1] <= b[0]*a[1]);
const min = (a,b) => leq(a,b) ? a : b;
function toughness(A) {
  const n = A.length, full = (1 << n) - 1;
  let t = [1,0];
  for (let keep = 1; keep <= full; ++keep) {
    const c = components(A,keep); ++cuts;
    if(c < 2) continue;
    let deleted = full ^ keep, k = 0;
    while(deleted) { deleted &= deleted-1; ++k; }
    t = min(t,[k,c]);
  }
  return t;
}
for (let trial = 0; trial < 950; ++trial) {
  const n = 6 + rand(5), a = 3 + rand(3), q = 1 + rand(2);
  const F = [], used = new Set(), matching = trial % 2 === 0;
  for (let j = 0; j < 40 && a + q*(F.length+1) <= n; ++j) {
    const u = rand(a), v = rand(a);
    if (u >= v || (matching && (used.has(u) || used.has(v))) ||
        F.some(([x,y]) => x === u && y === v)) continue;
    F.push([u,v]); used.add(u); used.add(v);
  }
  if (!F.length) continue;
  const H = Array(n).fill(0);
  function add(A,u,v) { A[u] |= 1 << v; A[v] |= 1 << u; }
  for (let j = 0; j < F.length; ++j) {
    const [u,v] = F[j];
    for (let s = 0; s < q; ++s) { const w = a + j*q + s; add(H,u,w); add(H,w,v); }
  }
  for (let u = 0; u < n; ++u) for (let v = u+1; v < n; ++v)
    if (!F.some(([x,y])=>x===u&&y===v) && rand(10) < 3 + trial%7) add(H,u,v);
  const G = [...H];
  for (const [u,v] of F) add(G,u,v);
  const t = toughness(G);
  if (!t[0]) continue;
  const actual = toughness(H);
  assert(leq(min([q,2], [t[0]*q, t[0]+q*t[1]]),actual));
  if(matching) {
    assert(leq(min([n-2,2],[t[0]*q,2*(q+1)*t[1]]),actual)); ++matchings;
  }
  const col = Array(n).fill(-1), d = Array(n).fill(0);
  for (const [u,v] of F) { ++d[u]; ++d[v]; }
  for (let u = 0; u < n; ++u) {
    const blocked = new Set();
    for (const [x,y] of F) {
      const v = x === u ? y : y === u ? x : -1;
      if (v >= 0 && col[v] >= 0) blocked.add(col[v]);
    }
    let i = 0;
    while (blocked.has(i)) ++i;
    col[u] = i;
  }
  assert(F.every(([u,v]) => col[u] !== col[v]));
  const r = Math.max(2, 1+Math.max(...col)), delta = Math.max(...d);
  const colored = min([q*t[0], r*(q+1)*t[1]], [n-r*delta,r]);
  if (colored[0] > 0) {
    assert(leq(colored,actual)); ++colorTests;
  }
  ++tested;
}
console.log("Color-aware bypass toughness: "+colorTests+" positive exact fixture bounds.");
console.log("Bypass toughness: "+tested+" graph fixtures ("+matchings+
  " matching prescriptions), "+cuts+" residual vertex-cut comparisons.");
