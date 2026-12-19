'use strict';
const assert=require('node:assert/strict');
let seed=13771;
const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
let next=0;
const mk=e=>({id:next++,elig:[...new Set(e)]});
function checkTour(T,actual,p){
 assert.equal(T.length,actual.length);
 const byid=new Map(actual.map(x=>[x.id,x.elig]));
 const cnt=new Map();
 T.forEach(([s,a,b],i)=>{
  assert(byid.has(s)&&byid.get(s).includes(a)&&byid.get(s).includes(b));
  assert.equal(b,T[(i+1)%T.length][1]);byid.delete(s);
  cnt.set(a,(cnt.get(a)||0)+1);
 });
 assert.equal(byid.size,0);
 for(const [v,n] of p)assert.equal(cnt.get(v)||0,n);
}
function segments(T,cut){
 const at=T.findIndex(e=>cut.has(e[0]));assert(at>=0);
 let cur=[],start=T[at][2],pos=start,out=[];
 for(let u=1;u<=T.length;u++){
  const row=T[(at+u)%T.length], [s,a,b]=row;
  assert.equal(a,pos);
  if(cut.has(s)){out.push({start,end:a,rows:cur});cur=[];start=b;}
  else cur.push(row);
  pos=b;
 }
 assert.equal(out.length,cut.size);return out;
}
function expand(Qtours,locals){
 const ordered=Qtours.map(([,a])=>locals[a].pop());assert(ordered.every(Boolean));
 assert(locals.every(x=>!x.length));
 return Qtours.flatMap(([s],i)=>[...ordered[i].rows,[s,ordered[i].end,ordered[(i+1)%ordered.length].start]]);
}
function qTour(cross,rs){
 let at=0;const T=[];
 rs.forEach((r,i)=>{for(let j=1;j<r;j++)T.push([cross[at++].id,i,i]);T.push([cross[at++].id,i,(i+1)%rs.length]);});
 assert.equal(at,cross.length);return T;
}
function cut(labels,fn){
 for(let m=1;m<(1<<labels.length)-1;m++){
  const I=new Set(labels.filter((_,i)=>m>>i&1));fn(I);
 }
}
const neigh=(ss,I)=>ss.filter(x=>x.elig.some(a=>I.has(a))).length;
const quota=(p,I)=>[...I].reduce((s,a)=>s+(p.get(a)||0),0);
let modules=0,identity=0,empty=0,placeholderOnly=0,laminar=0,laminarCuts=0,shared=0,sharedCuts=0;
for(let z=0;z<600;z++){
 next=0;let n=0;
 const k=2+rnd(3),labels=[],B=[],rs=[],locals=[],priv=[],demand=new Map();
 for(let i=0;i<k;i++){
  const q=2+rnd(3),V=Array.from({length:q},()=>n++),Bs=V.slice(0,2+rnd(q-1)),r=2+rnd(4);
  labels.push(V);B.push(Bs);rs.push(r);
  const Paths=Array.from({length:r},()=>[Bs[rnd(Bs.length)]]);
  if(z%4===0){Paths[0]=[V[0]];Paths[1]=[V[1]];for(const v of V.slice(2))Paths[0].push(v);if(V.length>2)Paths[0].push(V[0]);placeholderOnly++;}
  else for(const v of V){const P=Paths[rnd(r)];P.push(v);}
  if(z%4!==0)for(const P of Paths)if(P.length>1)P.push(Bs[rnd(Bs.length)]);
  const ph=Array.from({length:r},()=>mk(Bs)),Pshort=[];
  const T=Paths.flatMap((P,i)=>{
   const rows=[];
   for(let j=0;j<P.length-1;j++){
    const edge=mk([P[j],P[j+1],...(z%5===0?V:[])]);Pshort.push(edge);rows.push([edge.id,P[j],P[j+1]]);
   }
   rows.push([ph[i].id,P.at(-1),Paths[(i+1)%r][0]]);
   return rows;
  });
  T.forEach(([,a])=>demand.set(a,(demand.get(a)||0)+1));
  priv.push(Pshort);
  const seg=segments(T,new Set(ph.map(x=>x.id)));empty+=seg.filter(s=>s.rows.length===0).length;
  locals.push(seg);
 }
 const qRows=rs.flatMap((r,i)=>Array.from({length:r},(_,j)=>[i,j===r-1?(i+1)%k:i]));
 const cross=qRows.map(([a,b])=>mk(a===b?B.flat():[...B[a],...B[b]]));
 const Q=qRows.map(([a,b],i)=>[cross[i].id,a,b]),phys=[...cross,...priv.flat()];
 const T=expand(Q,locals);checkTour(T,phys,demand);
 const reverse=segments(T,new Set(cross.map(s=>s.id)));
 for(let j=0;j<k;j++){
  const V=labels[j],VV=new Set(V),paths=reverse.filter(s=>VV.has(s.start));
  assert.equal(paths.length,rs[j]);assert(paths.every(x=>VV.has(x.end)));
  const p=new Map(V.map(v=>[v,demand.get(v)]));
  const ph=Array.from({length:rs[j]},()=>mk(B[j]));
  const rebuilt=paths.flatMap((x,i)=>[...x.rows,[ph[i].id,x.end,paths[(i+1)%paths.length].start]]);
  checkTour(rebuilt,[...priv[j],...ph],p);
  const others=labels.filter((_,i)=>i!==j).flat();
  cut(V,I=>{
   const J=B[j].some(v=>I.has(v))?new Set([...I,...others]):I;
   assert.equal(neigh([...priv[j],...ph],I)-quota(p,I),neigh(phys,J)-quota(demand,J));identity++;
  });
 }
 modules++;
}
for(let z=0;z<370;z++){
 next=0;const q=2+rnd(28),all=Array.from({length:q},(_,i)=>i),t=1+rnd(4),p=new Map(all.map(v=>[v,t+rnd(4)]));
 const actual=[];
 function solve(V,padded,root=false){
  if(V.length===1){
   const local=Array.from({length:p.get(V[0])-padded.length},()=>mk(V));actual.push(...local);
   return [...local,...padded].map(x=>[x.id,V[0],V[0]]);
  }
  const children=[];for(let at=0;at<V.length;){const size=Math.min(V.length-at,1+rnd(Math.max(1,V.length-1)));children.push(V.slice(at,at+size));at+=size;}
  assert(children.length>=2);
  const rs=children.map(()=>t);
  const local=Array.from({length:children.length*t-padded.length},()=>mk(V));actual.push(...local);
  const quotient=qTour([...local,...padded],rs);
  const answer=children.map(C=>{
   const ph=Array.from({length:t},()=>mk(C));
   return segments(solve(C,ph),new Set(ph.map(x=>x.id)));
  });
  return expand(quotient,answer);
 }
 const T=solve(all,[],true);checkTour(T,actual,p);
 if(q<=11)cut(all,I=>{assert(neigh(actual,I)-quota(p,I)>=t);laminarCuts++;});
 laminar++;
}
for(let z=0;z<400;z++){
 next=0;
 const a=[0,1,2],b=[0,3,4], pa=new Map(a.map(v=>[v,1+rnd(3)])),pb=new Map(b.map(v=>[v,1+rnd(3)]));
 const A=Array.from({length:quota(pa,a)},()=>mk(a.filter(()=>rnd(2)))); A.forEach(x=>{if(!x.elig.length)x.elig.push(0);});
 const B=Array.from({length:quota(pb,b)},()=>mk(b.filter(()=>rnd(2)))); B.forEach(x=>{if(!x.elig.length)x.elig.push(0);});
 const p=new Map([...pa,...pb]);p.set(0,pa.get(0)+pb.get(0));
 for(const [V,local,localP,O] of [[a,A,pa,b],[b,B,pb,a]])cut(V,I=>{
  const J=I.has(0)?new Set([...I,...O]):I;
  assert.equal(neigh(local,I)-quota(localP,I),neigh([...A,...B],J)-quota(p,J));sharedCuts++;
 });
 shared++;
}
assert(placeholderOnly&&identity&&empty);
console.log(JSON.stringify({modules,identity,empty,placeholderOnly,laminar,laminarCuts,shared,sharedCuts}));
