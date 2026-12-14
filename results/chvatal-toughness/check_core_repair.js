'use strict';
const assert = require('node:assert/strict');
let state = 1476285;
function pick(n) {
  state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
  return (state >>> 8) % n;
}
function cut(q, tokens, d, n, scale=1) {
  const full = (1 << n) - 1;
  for (let s = 0; s <= full; s++) {
    const forced = tokens.filter(e => !(e & (full ^ s))).length;
    const cap = q.filter(({o,e}) => ((s >> o) & 1) && (e & (full ^ s))).length;
    const depart = d.reduce((acc,x,i) => acc + (((s >> i)&1) ? x : 0), 0);
    if (forced > scale*cap + depart) return false;
  }
  return true;
}
function brute(q, tokens, d, n) {
  const net = d.map(x => -x);
  function visit(i) {
    if (i === tokens.length + q.length) return net.every(x => x === 0);
    const token = i < tokens.length;
    const {o,e} = token ? {o:-1,e:tokens[i]} : q[i-tokens.length];
    if (!token) net[o]--;
    for (let v = 0; v < n; v++) if ((e >> v) & 1) {
      net[v]++;
      const ok = visit(i+1);
      net[v]--;
      if (ok) {
        if (!token) net[o]++;
        return true;
      }
    }
    if (!token) net[o]++;
    return false;
  }
  return visit(0);
}
let yes = 0;
for (let trial=0; trial<6000; trial++) {
  const n = 2+pick(3), k = 1+pick(4), qm = pick(6), full = (1 << n)-1;
  const tokens = Array.from({length:k},() => 1+pick(full));
  const d = Array(n).fill(0);
  for (let j=0;j<k;j++) d[pick(n)]++;
  const q = Array.from({length:qm},() => {
    const o = pick(n);
    return {o,e: pick(full+1) | (1 << o)};
  });
  const c = cut(q,tokens,d,n);
  assert.equal(c,brute(q,tokens,d,n),JSON.stringify({q,tokens,d,n}));
  yes += Number(c);
}
assert(yes>0 && yes<6000);
for (let t=1;t<=6;t++) {
  const n=2+2*t, slots=[];
  const add=(o,e,x=o,y=o)=>slots.push({o,e,x,y});
  for(let j=0;j<t;j++) {
    add(0,[0,1],0,j===0?1:0); add(1,[0,1],1,j===0?0:1);
    add(0,[0,1],1,1); add(1,[0,1]);
  }
  const u=Array.from({length:2*t},(_,j)=>j+2);
  for(let j=0;j<t;j++) add(1,[1,...u],u[2*j],u[2*j+1]);
  for(const v of u) for(let j=0;j<t;j++)
    add(v,[v,0], j===0 && v%2===0?0:v, j===0 && v%2===1?0:v);
  assert(!Array.from({length:n},(_,v)=>v).some(v=>slots.every(s=>s.e.includes(v))));
  for(const {e,x,y} of slots) assert(e.includes(x)&&e.includes(y));
  const counts = k => {const a=Array(n).fill(0); for(const s of slots)a[s[k]]++;return a;};
  assert.deepEqual(counts('x'),counts('o')); assert.deepEqual(counts('y'),counts('o'));
  for(let m=1;m<(1<<n)-1;m++) {
    const has=v=>Boolean(m & (1<<v));
    assert(slots.filter(s=>!has(s.o)&&s.e.some(has)).length>=t);
    assert(slots.some(s=>has(s.x)!==has(s.y)));
  }
}
console.log('Core repair: 6000 cut-vs-enumeration checks ('+yes+' feasible); six full-width balanced examples.');

let doubled = 0;
for (let trial=0; trial<3000; trial++) {
  const n = 2+pick(3), k = 1+pick(4), qm = pick(5), full = (1<<n)-1;
  const tokens = Array.from({length:k},() => 1+pick(full));
  const d = Array(n).fill(0);
  for (let j=0;j<k;j++) d[pick(n)]++;
  const q = Array.from({length:qm},() => {
    const o = pick(n);
    return {o,e: pick(full+1) | (1<<o)};
  });
  const c = cut(q,tokens,d,n,2);
  assert.equal(c,brute(q.flatMap(s=>[s,s]),tokens,d,n));
  doubled += Number(c);
}
const only = [{o:0,e:3}];
assert(!cut(only,[1,1],[0,2],2));
assert(cut(only,[1,1],[0,2],2,2));
assert(cut(only,[1],[0,1],2));
console.log('Aggregate repair: 3000 doubled-capacity comparisons ('+doubled+' feasible); fixed-color obstruction checked.');
