'use strict';
const assert = require('node:assert/strict');
let state = 19;
function rng(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n);}
function shuffle(xs){for(let j=xs.length-1;j>0;j--){const i=rng(j+1);[xs[i],xs[j]]=[xs[j],xs[i]];}return xs;}
function core(q){
  const n=q*q+q, inv=new Int32Array(q);
  for(let a=1;a<q;a++)for(let b=1;b<q;b++)if(a*b%q===1){inv[a]=b;break;}
  const mod=x=>((x%q)+q)%q, adj=[];
  for(let i=0;i<n;i++){
    const [x,y,z]=i<q*q?[1,Math.floor(i/q),i%q]:[0,1,i-q*q];
    const ns=[];
    if(z){
      for(let a=0;a<q;a++)ns.push(a*q+mod(-(x+y*a)*inv[z]));
      ns.push(q*q+mod(-y*inv[z]));
    }else if(y){
      const a=mod(-x*inv[y]);
      for(let b=0;b<q;b++)ns.push(a*q+b);
    }else{
      for(let c=0;c<q;c++)ns.push(q*q+c);
    }
    adj.push(ns.filter(v=>v!==i));
  }
  assert(adj.every(xs=>xs.length===q||xs.length===q-1||xs.length===q+1));
  return adj;
}
let compressed = 0, inputPairs = 0, checked = 0;
for(const q of [131,149,157]){
  const adj=core(q), N=adj.length, d=(q+1)*N/(N+1), rho=1/128;
  for(let trial=0;trial<9;trial++){
    const centre=trial*173+3;
    let P;
    if(trial<6)P=adj[centre].slice();
    else P=shuffle(Array.from({length:N},(_,i)=>i)).slice(0,2*Math.floor(N/5));
    if(P.length%2)P.pop();
    shuffle(P);
    const marked = new Uint8Array(N);
    for(const v of P)marked[v]=1;
    const bs=[];
    for(let j=0;j<P.length;j+=2)bs.push(rng(2)?[P[j],P[j+1]]:[P[j+1],P[j]]);
    inputPairs+=P.length/2;
    for(let v=0;v<N;v++)if(!marked[v])bs.push([v,v]);
    const K=bs.length, entry=new Int32Array(N).fill(-1), exit=new Int32Array(N).fill(-1);
    bs.forEach(([a,b],i)=>{entry[a]=i;exit[b]=i;});
    const bad = bs.map(([a,b])=>[a,b].some(v=>adj[v].filter(u=>!marked[u]).length<d/4));
    const routes=[], used=new Uint8Array(K);let b=0;
    if(P.length<rho*N){
      for(let i=0;i<K;i++)if(bad[i]){
        const [a,z]=bs[i];
        const pre=adj[a].map(v=>exit[v]).find(j=>j>=0&&!bad[j]&&!used[j]);
        assert(pre!==undefined);used[pre]=1;
        const post=adj[z].map(v=>entry[v]).find(j=>j>=0&&!bad[j]&&!used[j]);
        assert(post!==undefined);used[post]=1;used[i]=1;
        assert(adj[bs[pre][1]].includes(a));assert(adj[z].includes(bs[post][0]));
        routes.push([pre,i,post]);b++;
      }
      assert(b>0);assert(b<=3*rho*d);
    }
    for(let i=0;i<K;i++)if(!used[i])routes.push([i]);
    assert.equal(routes.length,K-2*b);
    const all=routes.flat();assert.equal(all.length,K);assert.equal(new Set(all).size,K);
    const retainedStart=new Set(),retainedEnd=new Set();
    for(const r of routes){retainedStart.add(bs[r[0]][0]);retainedEnd.add(bs[r.at(-1)][1]);}
    assert.equal(retainedStart.size,K-2*b);assert.equal(retainedEnd.size,K-2*b);
    for(const r of routes){
      const [a]=bs[r[0]],z=bs[r.at(-1)][1];
      const priorOut=adj[z].filter(v=>entry[v]>=0&&entry[v]!==r.at(-1)).length;
      const priorIn=adj[a].filter(v=>exit[v]>=0&&exit[v]!==r[0]).length;
      const nowOut=adj[z].filter(v=>retainedStart.has(v)&&v!==a).length;
      const nowIn=adj[a].filter(v=>retainedEnd.has(v)&&v!==z).length;
      assert(nowOut>=priorOut-2*b-1);assert(nowIn>=priorIn-2*b-1);
    }
    compressed+=b;checked++;
  }
}
assert.equal(checked,27);assert(compressed>=18);
console.log('Mixed spectral detours:',checked,'polarity-core layouts,',inputPairs,'input pairs,',compressed,'verified exceptional contractions.');
