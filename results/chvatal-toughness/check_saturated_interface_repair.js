'use strict';
const assert = require('node:assert/strict');
let complete = 0, repairs = 0, sharp = 0, seed = 4079;
function rng(mod) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % mod;
}

// Red arc from head i to tail i+1 (mod m); all blue arcs are of
// one ordered interface type. Track the cyclic order of blue tails.
function replay(B, m, d, shouldRepair) {
  let order = Array.from({length: m}, (_, i) => i);
  const missingOut = Array(m).fill(0), missingIn = Array(m).fill(0);
  const absent = (i, j) => B.has(i + ':' + j);
  for (const edge of B) {
    const [i, j] = edge.split(':').map(Number);
    missingOut[i]++; missingIn[j]++;
  }
  assert([...missingOut, ...missingIn].every(x => x <= d));
  const head = successor => (successor + m - 1) % m;
  for (;;) {
    const arcs = order.map((v, i) => [v, order[(i + 1) % m]]);
    const bad = ([v,w]) => absent(v,head(w));
    const target = arcs.findIndex(bad);
    if (target === -1) { assert(shouldRepair); complete++; return; }
    const [t0, w0] = arcs[target];
    let fixed = false;
    for (let j = 1; j < m - 1 && !fixed; j++) {
      const [t1, w1] = arcs[(target + j) % m];
      if (absent(t0, head(w1))) continue;
      for (let k = j + 1; k < m; k++) {
        const [t2, w2] = arcs[(target + k) % m];
        if (absent(t1, head(w2)) || absent(t2, head(w0))) continue;
        assert(shouldRepair);
        const next = new Map(arcs);
        next.set(t0,w1); next.set(t1,w2); next.set(t2,w0);
        const out = [0];
        while (next.get(out.at(-1)) !== 0 && out.length <= m) out.push(next.get(out.at(-1)));
        assert.equal(out.length,m);
        assert.equal(new Set(out).size,m);
        assert([...next].filter(bad).length < arcs.filter(bad).length);
        order = out; repairs++; fixed = true; break;
      }
    }
    if (!fixed) { assert(!shouldRepair); sharp++; return; }
  }
}

for (let d = 1; d <= 20; d++) {
  let m = 3*d;
  let B = new Set(['0:0']);
  for (let i = 1; i < d; i++) B.add('0:' + i);
  for (let i = 2*d + 1; i < m; i++) B.add(i + ':0');
  for (let i = d; i <= 2*d; i++)
    for (let j = i + 1; j <= 2*d; j++) B.add(i + ':' + j);
  replay(B, m, d, false);
  for (let trial = 0; trial < 25; trial++) {
    m = 3*d + 1;
    B = new Set(['0:0']);
    const rows = Array(m).fill(0), cols = Array(m).fill(0);
    rows[0] = cols[0] = 1;
    for (let j = 0; j < 4*m*d; j++) {
      const x = rng(m), y = (rng(1000003) + rng(m)) % m, key = x + ':' + y;
      if (rows[x] < d && cols[y] < d && !B.has(key)) { B.add(key); rows[x]++; cols[y]++; }
    }
    replay(B, m, d, true);
  }
}
assert.deepEqual([complete, repairs, sharp], [500, 3560, 20]);
console.log('Saturated interface repair: 500 complete replays, 3560 successful exchanges, 20 sharpness replays.');
