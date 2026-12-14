'use strict';
const A=require('node:assert/strict');
const G=[195,12,48], whole=255, ordinary=63, bit=v=>1<<v;
const roles=(e,I)=>{
 const a=G.flatMap((g,i)=>(e&I&g)?[i]:[]);
 return a.length>=2?a:[];
};
const protects=(e,i,I)=>!!(e&I&G[i])&&!!(e&I&(whole^G[i]));
function solve(E,Z,J){
 const qual=I=>E.flatMap((e,i)=>roles(e,I).length?[i]:[]);
 const q=qual(Z), common=(i,j)=>J.filter(I=>!roles(E[i],I).length&&!roles(E[j],I).length);
 const e=q.find(i=>roles(E[i],Z).length===3);
 let data,branch;
 if(e!==undefined){
  const fragile=J.filter(I=>!protects(E[e],0,I)); A(fragile.length<=1);
  const I=fragile[0]??Z;
  const f=qual(I).find(k=>k!==e);
  data=[[e,[0]],[f,roles(E[f],I).filter(i=>i!==0)]];
  branch='full';
 } else {
  const u=q[0],v=q.find(i=>roles(E[i],Z).join()!==roles(E[u],Z).join());
  A(v!==undefined);
  const d=common(u,v); A(d.length<=2);
  data=[[u,roles(E[u],Z)],[v,roles(E[v],Z)]];
  if(d.length===1) {
   const w=qual(d[0]).find(i=>i!==u&&i!==v);
   data.push([w,roles(E[w],d[0])]);
  }
  if(d.length===2){
   const w=qual(d[0]).find(i=>i!==u&&i!==v);
   const z=qual(d[1]).find(i=>i!==u&&i!==v&&i!==w);
   const s=roles(E[w],d[0]),t=roles(E[z],d[1]);
   const p=s.join()===t.join()&&roles(E[u],Z).join()===s.join()?v:u;
   data=[[p,roles(E[p],Z)],[w,s],[z,t]];
  }
  branch=String(d.length);
 }
 function place(i,used,opts){
  if(i===data.length)return opts;
  for(const r of data[i][1])if(!used.has(r)){
   const s=place(i+1,new Set([...used,r]),[...opts,[data[i][0],r]]);
   if(s)return s;
  }
 }
 const sol=place(0,new Set(),[]);
 A(sol,JSON.stringify({E,Z,J,data}));
 A(sol.filter(([i,r])=>protects(E[i],r,Z)).length>=2);
 for(const I of J)A(sol.some(([i,r])=>protects(E[i],r,I)));
 return branch;
}
let st=859099;
function rng(n){st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;}
const counts={'full':0,'0':0,'1':0,'2':0};
for(let i=0;i<25000;i++){
 const Z=1+rng(whole), O=Z&ordinary;
 if(!G.every(g=>g&O))continue;
 const pick=g=>{const bits=Array.from({length:8},(_,k)=>bit(k)).filter(b=>b&g);return bits[rng(bits.length)];};
 const E=Array.from({length:5+rng(7)},()=>{
  const r=rng(whole+1);
  return G.reduce((e,g)=>e&g?e:e|pick(g),r);
 });
 if(!G.every((_,k)=>E.filter(e=>roles(e,Z).includes(k)).length>=3))continue;
 const B=Array.from({length:6},(_,i)=>bit(i)).filter(b=>b&O);
 for(const s of [64,128])if(Z&s){
  const p=rng(B.length+1);if(p<B.length)B[p]|=s;
 }
 const J=B.map(b=>Z^b).filter(I=>G.filter(g=>g&I).length>=2&&E.filter(e=>roles(e,I).length).length>=3);
 if(J.length)counts[solve(E,Z,J)]++;
}
// Two common mixed blocks, both sightings in the T profile are singletons.
// Repeated physical repairs are allowed even when their eligibility agrees.
{
 const Z=1|4|16|64|128;
 const E=[128|4|32,64|16|8,1|4|32,1|4|32,1|4|32,1|8|16,1|8|16,1|8|16];
 const J=[Z^(4|64),Z^(16|128)];
 A.equal(solve(E,Z,J),'2');counts['2']++;
}
A(Object.values(counts).every(x=>x>0));
console.log('Disjoint-block isolate replay: '+JSON.stringify(counts));

function flow(prof,d){
 const n=d.length,N=prof.length+n+2,source=N-2,sink=N-1,G=Array.from({length:N},()=>[]);
 function arc(a,b,c){G[a].push({b,c,r:G[b].length});G[b].push({b:a,r:G[a].length-1,c:0});}
 prof.forEach((m,i)=>{arc(source,i,1);for(const v of m)arc(i,prof.length+v,1);});
 d.forEach((p,v)=>arc(prof.length+v,sink,2*p));
 let total=0;
 for(;;){
  const L=G.map(()=>-1),Q=[source];L[source]=0;
  for(let i=0;i<Q.length;i++)for(const e of G[Q[i]])if(e.c&&L[e.b]<0){L[e.b]=L[Q[i]]+1;Q.push(e.b);}
  if(L[sink]<0)break;
  const p=G.map(()=>0);
  function dfs(u,f){
   if(u===sink)return f;
   for(;p[u]<G[u].length;p[u]++){
    const e=G[u][p[u]];
    if(e.c&&L[e.b]===L[u]+1){
     const x=dfs(e.b,Math.min(f,e.c));
     if(x){e.c-=x;G[e.b][e.r].c+=x;return x;}
    }
   }
   return 0;
  }
  for(let f;(f=dfs(source,1e9));)total+=f;
 }
 A.equal(total,prof.length);
 return prof.map((_,i)=>G[i].find(e=>e.b>=prof.length&&e.b<prof.length+n&&!e.c).b-prof.length);
}
for(const pure of [false,true]){
 const t=12, q=25;
 const P=[Array.from({length:8},(_,i)=>i),Array.from({length:8},(_,i)=>8+i),Array.from({length:7},(_,i)=>16+i),[23],[24]];
 const d=Array(q).fill(0),E=[],S=[],T=Array.from({length:5},()=>[]), reps=P.map(L=>L[0]);
 function add(L,v,S0=[L,L]){A(L.includes(v)); const i=E.push(L)-1;S.push(S0);d[v]++;return i;}
 for(const L of P.slice(0,3))for(let j=0;j<L.length;j++)for(let k=0;k<t;k++){
  const a=L[j],b=L[(j+1)%L.length];
  add([a,b],a,j+1<L.length&&!k?[[a],[b]]:undefined);
 }
 const a=pure?[0,1,2]:[0,2,3], support=[a,[0,1,3],[0,2,4],[0,1,3],[1,2,4]];
 const common=support.map(L=>L.slice());common[4]=[2,4];
 for(let u=0;u<5;u++)for(let j=0;j<t;j++){
  let L=support[u];
  if(u===3&&j<t-1)L=[0,1,3,4];
  if(u===4&&!j)L=[2,3,4];
  A(common[u].every(k=>L.includes(k)));
  T[u].push(add(L.map(k=>reps[k]),reps[u]));
 }
 for(let u=0;u<5;u++){
  const Q=[u],seen=new Set(Q);
  for(let k=0;k<Q.length;k++)for(const v of common[Q[k]])if(!seen.has(v)){Q.push(v);seen.add(v);}
  A.equal(Q.length,5);
 }
 A.equal(E.reduce((v,L)=>v+L.length-2,0),6*t-1);
 A.equal(E.filter(L=>L.length>3).length,t-1);
 A.equal(E.filter(L=>L.length===3&&L.includes(23)&&L.includes(24)).length,1);
 const ix=T[3][t-1],iy=T[4][1];
 if(pure)for(let j=0;j<3;j++)S[T[0][j]]=[[reps[j]],E[T[0][j]].filter(x=>x!==reps[j])];
 else {
  S[T[1][0]]=[[reps[0]],[reps[1]]];
  S[T[4][2]]=[[reps[1]],[reps[2]]];
 }
 for(const [j,v] of [[ix,23],[iy,24]])S[j]=[[v],E[j].filter(x=>x!==v)];
 const seats=flow(S.flat(),d), root=Array.from({length:q},(_,i)=>i);
 function head(v){while(root[v]!==v)v=root[v];return v;}
 for(let j=0;j<E.length;j++)root[head(seats[2*j])]=head(seats[2*j+1]);
 A(root.every((_,v)=>head(v)===head(0)));
 console.log('Full-width t=12, D=6t−1, H+G=t: '+(pure?'pure-triple':'active-attachment backbone')+' fixture checked.');
}

let fixed=0;
for(let i=0;i<8000;i++){
 const Z=(1+rng(3))*4|(1+rng(3))*16;
 const E=Array.from({length:4+rng(6)},()=>64|(1+rng(3))*4|(1+rng(3))*16);
 const I=Array.from({length:6},(_,j)=>bit(j)).filter(x=>Z&x)
  .map(x=>Z^x).filter(J=>E.filter(e=>roles(e,J).length).length>=2);
 const base=E.flatMap((e,i)=>roles(e,Z).length?[i]:[]);
 if(base.length<2||!I.length)continue;
 A(base.some(i=>base.some(j=>j!==i&&I.every(C=>protects(E[i],1,C)||protects(E[j],2,C)))));
 fixed++;
}
A(fixed>0);
console.log('Fixed two-role, triple of singleton parts: '+fixed+' deletion menus checked.');
