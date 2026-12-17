'use strict';
const assert = require('node:assert/strict');
let seed = 311, tours = 0, fixed = 0, changes = 0, onlyTail = 0, onlyHead = 0, blockedCycle = 0;
function rand(mod) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return Math.floor(seed / 4294967296 * mod);
}
function shuffle(xs) {
  for (let i = xs.length - 1; i > 0; i--) {
    const j = rand(i + 1); [xs[i], xs[j]] = [xs[j], xs[i]];
  }
  return xs;
}
function test(d, layout, trial) {
  const width = 4, L = 3*d + 1;
  // A scarce entry bin (layout 1), a scarce exit bin (layout 2),
  // or four scarce types amidst a connected abundant split support.
  const q = Array.from({length:width}, (_,v) =>
    Array.from({length:width}, (_,w) => {
      if (v === w) return 0;
      if (layout === 1 && w === 0) return v === 1 ? d : 0;
      if (layout === 2 && v === 0) return w === 1 ? d : 0;
      if (layout === 0 && w === (v+1)%width) return d;
      return L;
    }));
  const tails = [], heads = [];
  const reserveT = Array(width).fill(0), reserveH = Array(width).fill(0);
  for (let v=0; v<width; v++) for (let w=0; w<width; w++) {
    const n = q[v][w];
    tails.push(...Array(n).fill(v)); heads.push(...Array(n).fill(w));
    if (n >= L) { reserveT[v] += n; reserveH[w] += n; }
  }
  const seen = new Set(), links = Array.from({length:2*width},()=>[]);
  for (let v=0;v<width;v++) for (let w=0;w<width;w++) if(q[v][w]>=L) {
    links[v].push(width+w); links[width+w].push(v);
  }
  const explore=[links.findIndex(xs=>xs.length)];
  while(explore.length){const v=explore.pop(); if(!seen.has(v)){seen.add(v);explore.push(...links[v]);}}
  assert(links.every((xs,v)=>!xs.length || seen.has(v)));
  shuffle(tails); shuffle(heads); // Each index denotes one oriented red pair.
  const ids = tails.map((_,i)=>i);
  const forbidden = Array.from(tails,()=>new Set());
  for (let v=0; v<width; v++) for (let w=0; w<width; w++) if(q[v][w]) {
    const ts=ids.filter(i=>tails[i]===v), hs=ids.filter(i=>heads[i]===w);
    for(let k=0;k<d;k++) {
      shuffle(ts); shuffle(hs);
      for(let j=0;j<Math.min(ts.length,hs.length);j++) forbidden[ts[j]].add(hs[j]);
    }
  }
  const nxt=Array(ids.length).fill(-1), prev=Array(ids.length).fill(-1);
  const scarce=[];
  for(let v=0;v<width;v++)for(let w=0;w<width;w++)if(q[v][w]<L)
    for(let k=0;k<q[v][w];k++)scarce.push([v,w]);
  for (const [v,w] of shuffle(scarce)) {
    const ts=ids.filter(i=>tails[i]===v&&nxt[i]<0);
    const hs=ids.filter(i=>heads[i]===w&&prev[i]<0);
    assert(ts.length&&hs.length);
    let a,b;
    const closes=(i,j)=>{
      let t=j;
      while(nxt[t]>=0)t=nxt[t];
      if(t===i){blockedCycle++;return true;}
      return false;
    };
    if(reserveH[w]>=d+1&&(trial%2===0||reserveT[v]<d+1)){
      if(reserveT[v]<d+1)onlyHead++;
      a=ts[0]; b=hs.find(i=>!forbidden[a].has(i)&&!closes(a,i));
    }else{
      if(reserveH[w]<d+1)onlyTail++;
      assert(reserveT[v]>=d+1);
      b=hs[0]; a=ts.find(i=>!forbidden[i].has(b)&&!closes(i,b));
    }
    assert(a!==undefined&&b!==undefined);
    nxt[a]=b; prev[b]=a; fixed++;
  }
  // Euler circuit on contracted red paths and virtual abundant edges.
  const arcs = Array.from({length:2*width},()=>[]);
  for(const start of ids.filter(i=>prev[i]<0)){
    let end=start; while(nxt[end]>=0)end=nxt[end];
    arcs[width+heads[start]].push({to:tails[end],start,end});
  }
  for(let v=0;v<width;v++)for(let w=0;w<width;w++)if(q[v][w]>=L)
    for(let k=0;k<q[v][w];k++)arcs[v].push({to:width+w});
  let stack=[{v:arcs.findIndex(xs=>xs.length)}], circuit=[];
  const nArcs=arcs.reduce((s,xs)=>s+xs.length,0);
  while(stack.length){
    const {v,e}=stack.at(-1);
    if(arcs[v].length){const f=arcs[v].pop();stack.push({v:f.to,e:f});}
    else {stack.pop();if(e)circuit.push(e);}
  }
  assert.equal(circuit.length,nArcs);
  const paths=circuit.reverse().filter(e=>e.start!==undefined);
  const chosen=Array(nxt.length).fill(false);
  for(let k=0;k<paths.length;k++){
    const a=paths[k].end,b=paths[(k+1)%paths.length].start;
    assert(q[tails[a]][heads[b]]>=L&&nxt[a]<0);
    nxt[a]=b; chosen[a]=true;
  }
  function cycle() {
    const c=[0];
    while(nxt[c.at(-1)]!==0 && c.length<=nxt.length)c.push(nxt[c.at(-1)]);
    assert.equal(c.length,nxt.length);assert.equal(new Set(c).size,nxt.length);
    return c;
  }
  for(;;){
    const c=cycle();
    const bad=c.find(i=>forbidden[i].has(nxt[i]));
    if(bad===undefined)break;
    assert(chosen[bad]);
    const k=c.indexOf(bad), old=nxt[bad];
    const type=c.slice(k+1).concat(c.slice(0,k)).filter(
      i=>chosen[i]&&tails[i]===tails[bad]&&heads[nxt[i]]===heads[old]);
    assert(type.length>=L-1);
    const j=type.findIndex(i=>!forbidden[bad].has(nxt[i]));
    assert(j>=0&&j<d);
    const x=type[j], y=type.slice(j+1).find(i=>!forbidden[x].has(nxt[i])&&!forbidden[i].has(old));
    assert(y!==undefined);
    [nxt[bad],nxt[x],nxt[y]]=[nxt[x],nxt[y],old];
    changes++;
  }
  tours++;
}
for(let d=1;d<=8;d++)for(let k=0;k<3;k++)for(let i=0;i<10;i++)test(d,k,i);
assert(tours===240&&fixed===2160&&onlyTail===360&&onlyHead===360&&changes>0&&blockedCycle>0);
console.log('Scarce interface reservation:', tours,'tours,',fixed,'reserved arcs,',changes,
  'abundant repairs,',blockedCycle,'premature joins rejected.');
