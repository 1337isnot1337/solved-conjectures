'use strict';
const A=require('node:assert/strict');
function build(n,arm,bridge){
 const adj=Array.from({length:n},()=>[]);
 arm.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i]);});
 function path(u,v,p){
   if(u===v)return [];
   for(const [w,i] of adj[u])if(w!==p){
    const rest=path(w,v,u); if(rest!==null)return [i,...rest];
   }
   return null;
 }
 const opts=[];
 bridge.forEach(({u,v,alts},slot)=>alts.forEach(w=>{
  const p=path(u,w,-1);A(p!==null&&p.length%2===0);
  opts.push({slot,inside:1<<w,outside:(1<<u)|(1<<v),p});
 }));
 return opts;
}
function compatible(opts,[u,v]){
 let ins=0,out=0;
 for(const o of opts){ins|=o.inside;out|=o.outside;}
 const z=(1<<u)|(1<<v);
 return !(ins&out) && (!(ins&z)||!(out&z));
}
function analyze(n,arm,bridge,opts){
 const O=bridge.map(()=>0),K=bridge.map(()=>0);
 let depth=0, valid=true;
 for(let i=0;i<arm.length;i++){
  const list=opts.filter(o=>o.p.includes(i));
  depth=Math.max(depth,new Set(list.map(x=>x.slot)).size);
  for(let j=0;j<list.length;j++)for(let k=j+1;k<list.length;k++){
   const x=list[j],y=list[k]; if(x.slot===y.slot)continue;
   O[x.slot]|=1<<y.slot; O[y.slot]|=1<<x.slot;
   if(!compatible([x,y],arm[i]))continue;
   K[x.slot]|=1<<y.slot; K[y.slot]|=1<<x.slot;
   for(let p=k+1;p<list.length;p++){
    const z=list[p];if(z.slot!==x.slot&&z.slot!==y.slot&&compatible([x,y,z],arm[i]))valid=false;
   }
  }
 }
 if(!valid)return {valid,depth};
 function matching(G,m){
   if(!m)return 0;
   const b=m&-m, u=31-Math.clz32(b), rest=m^b;
   let out=matching(G,rest);
   for(let k=G[u]&rest;k;k&=k-1)out=Math.max(out,1+matching(G,rest^(k&-k)));
   return out;
 }
 const size=(1<<bridge.length)-1;
 let actual=0; const bound=n-1+matching(K,size);
 for(let I=0;I<(1<<n);I++){
   const cross=(u,v)=>Boolean(I&(1<<u))!==Boolean(I&(1<<v));
   let d=arm.filter(([u,v])=>cross(u,v)).length;
   for(const {u,v,alts} of bridge){
    if(cross(u,v))d++;
    else if(!(I&((1<<u)|(1<<v)))&&alts.some(w=>I&(1<<w)))d+=2;
   }
   actual=Math.max(actual,d);
   A(d<=bound,JSON.stringify({I,arm,bridge,n,bound,d}));
 }
 return {valid,depth,actual,bound,K:matching(K,size),O:matching(O,size)};
}
const claw=[[0,1],[0,2],[0,3]], tri=[
 {u:1,v:4,alts:[2]}, {u:2,v:5,alts:[3]}, {u:3,v:6,alts:[1]}
];
A.deepEqual(analyze(7,claw,tri,build(7,claw,tri)),{valid:true,depth:2,actual:6,bound:6,K:0,O:1});
const same=[[0,1],[1,2]], mix=[{u:0,v:3,alts:[2]},{u:0,v:4,alts:[2]},{u:2,v:5,alts:[0]}];
const ex=analyze(6,same,mix,build(6,same,mix));
A(ex.valid&&ex.depth===3&&ex.K===1);
let st=31841;
function pick(n){st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>9)%n;}
let accepted=0,improved=0,expanded=0;
for(let k=0;k<3300;k++){
 const c=3+pick(5),b=2+pick(4), n=c+b, ar=[], col=[0],br=[];
 for(let v=1;v<c;v++){const p=pick(v);ar.push([v,p]);col[v]=1-col[p];}
 for(let j=0;j<b;j++){
   const u=pick(c),candidates=col.map((p,v)=>p===col[u]&&v!==u?v:-1).filter(v=>v>=0);
   if(!candidates.length){br.push({u,v:c+j,alts:[]});continue;}
   const a=candidates.splice(pick(candidates.length),1)[0];
   br.push({u,v:c+j,alts:candidates.length&&pick(3)===0?[a,candidates[pick(candidates.length)]]:[a]});
 }
 const a=analyze(n,ar,br,build(n,ar,br));
 if(a.valid){accepted++;improved+=Number(a.K<a.O);expanded+=Number(a.depth>2);}
}
A(accepted>0&&accepted<3300&&improved>0&&expanded>0);
console.log('Compatible debit: '+accepted+' admitted random trees, '+improved+' strict matching improvements, '+expanded+' beyond raw depth two; all cuts audited.');

for(let m=3;m<=7;m++){
 const ar=Array.from({length:m},(_,i)=>[0,i+1]);
 const br=Array.from({length:m},(_,i)=>({u:i+1,v:m+1+i,alts:[(i+1)%m+1]}));
 const z=analyze(2*m+1,ar,br,build(2*m+1,ar,br));
 A(z.valid&&z.depth===2&&z.K===0&&z.O===Math.floor(m/2)&&z.actual===2*m);
}
console.log('Cyclic interference: full-width debit verified on five cycle sizes.');
