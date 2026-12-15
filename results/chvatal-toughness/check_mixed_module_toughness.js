'use strict';
const assert=require('node:assert/strict');
function bits(n){return (1<<n)-1;}
function count(s){let z=0;for(;s;s&=s-1)z++;return z;}
function weight(s,a){return a.reduce((z,v,i)=>z+(((s>>i)&1)?v:0),0);}
function comps(g,left){
  const out=[];
  while(left){
    let q=left&-left,c=0;
    while(q){const b=q&-q;q^=b;if(c&b)continue;c|=b;q|=g[31-Math.clz32(b)]&left&~c;}
    left^=c;out.push(c);
  }
  return out;
}
function complete(n){return Array.from({length:n},(_,i)=>bits(n)^(1<<i));}
function alpha(g){
  let a=0;
  for(let s=0;s<=bits(g.length);s++)if(count(s)>a&&g.every((r,i)=>!((s>>i)&1)||!(r&s)))a=count(s);
  return a;
}
function path(g,s,a=-1,b=-1){
  function extend(u,left,seq){
    if(!left)return b<0||u===b?seq:null;
    if(u===b)return null;
    for(let next=g[u]&left;next;next&=next-1){
      const bit=next&-next,v=31-Math.clz32(bit),p=extend(v,left^bit,[...seq,v]);
      if(p)return p;
    }
    return null;
  }
  for(let i=0;i<g.length;i++)if((s&(1<<i))&&(a<0||a===i)){
    const p=extend(i,s^(1<<i),[i]);if(p)return p;
  }
  return null;
}
function cover(g,ends,k=g.length){
  const e=ends.reduce((u,i)=>u|(1<<i),0), memo=new Map();
  function solve(s){
    if(!s)return [];
    if(memo.has(s))return memo.get(s);
    let best=null;
    for(let u=s;u;u=(u-1)&s)if((u&(s&-s))&&count(u&e)<=1){
      const p=path(g,u,u&e?31-Math.clz32(u&e):-1);
      if(p){const rem=solve(s^u);if(rem&&(!best||rem.length+1<best.length))best=[p,...rem];}
    }
    memo.set(s,best);return best;
  }
  const C=solve(bits(g.length));
  assert.ok(C&&C.length<=k);
  for(let i=0;C.length<k&&i<C.length;i++)while(C[i].length>1&&C.length<k)C.push([C[i].pop()]);
  return C;
}
let seeded=0x694746;
function rng(n){seeded=(Math.imul(seeded,1664525)+1013904223)>>>0;return (seeded>>>6)%n;}
let masks=0,covers=0,lifts=0;
for(let trial=0;trial<65;trial++){
  const n=2+rng(5),g=Array(n).fill(0);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rng(2)){
    g[i]|=1<<j;g[j]|=1<<i;
  }
  for(const endpoints of [[],[0],[0,n-1]]){
    const C=cover(g,endpoints,Math.min(n,alpha(g)+Math.max(0,endpoints.length-1)));
    assert.equal(new Set(C.flat()).size,n);
    const ci=endpoints.map(x=>C.findIndex(a=>a[0]===x||a.at(-1)===x));
    assert.ok(ci.every(x=>x>=0)&&new Set(ci).size===ci.length);
    covers++;
  }
}
for(const [N,missing,pathMode] of [[9,false,false],[14,true,false],[14,false,true],[15,true,true]]){
  const J=complete(N);
  if(missing){J[0]^=1<<2;J[2]^=1;}
  const H=J.map((_,i)=>i%3===0||i===2?[14,1,1,1]:i%3===1?complete(4):[6,5,11,4]);
  const coverType=H.map(g=>!path(g,bits(g.length)));
  assert.ok(coverType[0]&&coverType[2]);
  const a=H.map(alpha), lambdaNum=3,lambdaDen=4;
  const tNum=(pathMode?7:5)*lambdaDen-lambdaNum,tDen=lambdaNum;
  const b=H.map((g,i)=>coverType[i]?Math.min(g.length,a[i]+(pathMode&&i===0?1:0)):g.length);
  for(let d=0;d<=bits(N);d++){
    const cc=comps(J,bits(N)^d);
    let U=0,j=0;
    for(const s of cc){if(count(s)===1&&coverType[31-Math.clz32(s)])U|=s;else j++;}
    const C=j+weight(U,b), Cp=j+weight(U,a);
    if(C>=2){
      assert.ok(Cp>=2);
      const origCost=4*count(d)+4*count(U)-weight(U,a);
      assert.ok(origCost*tDen>=tNum*Cp);
      assert.ok(weight(d,b)>=4*C);
    }
    masks++;
  }
  // A known loop-allowed Euler sequence over all modules, using v -> successor joins.
  const total=Math.max(...b), reserved=b.map(()=>0), seq=[];
  // In these fixtures all path-admissible modules have size four.
  // Repeated base cycles cover all first three positions. Use loops for their fourth.
  const rounds=Math.min(...b);
  for(let k=0;k<rounds;k++)for(let v=0;v<N;v++){
    seq.push(v);reserved[v]++;
    if(k===0&&!coverType[v])while(reserved[v]<b[v]-rounds+1){seq.push(v);reserved[v]++;}
  }
  if(pathMode){seq.push(0);reserved[0]++;}
  assert.ok(total>=rounds);
  assert.deepEqual(reserved,b);
  const noncross=(i,j)=>J[i]&(1<<j);
  for(let i=1;i<seq.length;i++)assert.ok(seq[i]===seq[i-1]||noncross(seq[i-1],seq[i]));
  const runs=[];
  for(const v of seq){if(runs.at(-1)?.v===v)runs.at(-1).n++;else runs.push({v,n:1});}
  const paths=H.map((g,v)=>coverType[v]?cover(g,pathMode&&v===0?[1,2]:[],b[v]):[path(g,bits(g.length))]);
  const occ=paths.map(()=>0);
  for(const [i,run] of runs.entries()){
    const v=run.v;
    if(coverType[v]){
      let index=occ[v];
      if(pathMode&&v===0){
        const s=paths[v].findIndex(q=>q[0]===1),e=paths[v].findIndex(q=>q[0]===2);
        const order=[s,...paths[v].map((_,j)=>j).filter(j=>j!==s&&j!==e),e];
        index=order[index];
      }
      run.segment=paths[v][index].slice();
      if(pathMode&&i===runs.length-1)run.segment.reverse();
      occ[v]++;
    } else {
      run.segment=paths[v][0].slice(occ[v],occ[v]+run.n);occ[v]+=run.n;
    }
    assert.ok(run.segment.length>0);
  }
  const V=runs.flatMap(({v,segment})=>segment.map(i=>[v,i]));
  assert.equal(V.length,4*N);
  assert.equal(new Set(V.map(x=>x.join(':'))).size,4*N);
  if(pathMode){assert.deepEqual(V[0],[0,1]);assert.deepEqual(V.at(-1),[0,2]);}
  else assert.ok(noncross(V.at(-1)[0],V[0][0]));
  for(let i=1;i<V.length;i++){
    const [a,u]=V[i-1],[b,v]=V[i];assert.ok(a===b?(H[a][u]&(1<<v)):noncross(a,b));
  }
  lifts++;
}
console.log('Mixed modules: '+masks+' quotient cuts, '+covers+' constrained path covers, '+lifts+' full path-cover substitutions.');
