'use strict';
const A=require('node:assert/strict');
function measure(c,arms,alternates,extra=false){
 const n=2*c+Number(extra), slots=arms.map(([u,v])=>({u,v,alts:[]}));
 const armIndex=new Map();
 arms.forEach(([u,v],i)=>{armIndex.set(u*c+v,i);armIndex.set(v*c+u,i);});
 for(let v=0;v<c;v++)slots.push({u:v,v:c+v,alts:alternates[v].map(w=>c+w)});
 if(extra)slots.push({u:0,v:2*c,alts:[]});
 const options=[];
 for(let v=0;v<c;v++)for(const w of alternates[v]){
  A(armIndex.has(c*v+w));
  options.push({s:v,w:c+w,path:[armIndex.get(c*v+w),arms.length+w]});
 }
 function fit(opts,g){
  let ins=0,outs=0;
  for(const o of opts){ins|=1<<o.w;outs|=(1<<o.s)|(1<<(c+o.s));}
  const mask=(1<<g.u)|(1<<g.v);
  return !(ins&outs)&&(!(ins&mask)||!(outs&mask));
 }
 const K=Array(c).fill(0),O=Array(c).fill(0);
 let depth=true, peak=0;
 for(let j=0;j<slots.length;j++){
  const g=slots[j],h=options.filter(o=>o.path.includes(j));peak=Math.max(peak,new Set(h.map(o=>o.s)).size);
  for(let a=0;a<h.length;a++)for(let b=a+1;b<h.length;b++){
   if(h[a].s===h[b].s)continue;
   O[h[a].s]|=1<<h[b].s;O[h[b].s]|=1<<h[a].s;
   if(!fit([h[a],h[b]],g))continue;
   K[h[a].s]|=1<<h[b].s;K[h[b].s]|=1<<h[a].s;
   for(let z=b+1;z<h.length;z++)if(h[z].s!==h[a].s&&h[z].s!==h[b].s&&fit([h[a],h[b],h[z]],g))depth=false;
  }
 }
 const all=(1<<c)-1;
 function matching(G,m){
   if(!m)return 0;
   const b=m&-m,u=31-Math.clz32(b),rest=m^b;
   let ans=matching(G,rest);
   for(let k=G[u]&rest;k;k&=k-1)ans=Math.max(ans,1+matching(G,rest^(k&-k)));
   return ans;
 }
 const nu=matching(K,all),raw=matching(O,all);
 let tau=c;
 for(let S=0;S<=all;S++){
   const rest=all^S;
   if(K.every((m,v)=>!(rest&(1<<v))||!(m&rest))){
     let k=0;for(let t=S;t;t&=t-1)k++;tau=Math.min(tau,k);
   }
 }
 let actual=0;
 for(let I=0;I<(1<<n);I++){
   const inside=v=>Boolean(I&(1<<v));
   const foreign=g=>!inside(g.u)&&!inside(g.v)&&g.alts.some(inside);
   const x=slots.reduce((a,g)=>a+Number(inside(g.u)!==inside(g.v))+2*Number(foreign(g)),0);
   actual=Math.max(actual,x);
   for(const o of options)if(inside(o.w)&&!inside(o.s)&&!inside(c+o.s))
     for(const g of o.path)A(!foreign(slots[g]));
   A(x<=slots.length+(depth?nu:Math.min(tau,2*nu)));
 }
 return {actual,nu,raw,depth,peak};
}
for(let m=1;m<=4;m++){
 const c=2*m, arms=Array.from({length:c-1},(_,j)=>[j,j+1]);
 const alt=Array.from({length:c},(_,j)=>[j^1]);
 const z=measure(c,arms,alt,true);
 A(z.depth&&z.nu===0&&z.raw===m&&z.actual===2*c);
}
let seed=15961;
function pick(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
let above=0,filtered=0,flat=0;
for(let trial=0;trial<1400;trial++){
 const c=3+pick(4),arms=[],alts=Array.from({length:c},()=>[]);
 for(let v=1;v<c;v++){
  const u=pick(v); arms.push([u,v]);
  if(pick(4)!==0)alts[u].push(v);
  if(pick(4)!==0)alts[v].push(u);
 }
 const x=measure(c,arms,alts);
 above+=Number(!x.depth);filtered+=Number(x.nu<x.raw);flat+=Number(x.nu===0);
}
A(filtered>0&&flat>0);
console.log('Nonforeign terminal witness: 1400 random hubs, '+above+' beyond compatible depth two, '+filtered+' strict overlap improvements, '+flat+' zero compatible overlap; four paired families at full width.');
