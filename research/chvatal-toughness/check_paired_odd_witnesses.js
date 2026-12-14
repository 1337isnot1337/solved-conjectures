'use strict';
const A=require('node:assert/strict');
function run(c,H,defs,pairs){
 const n=c+defs.length, T=H.concat(defs.map(({u},j)=>[u,c+j]));
 const h=T.map((_,i)=>i<H.length?[]:defs[i-H.length].alts);
 const adj=Array.from({length:n},()=>[]);
 T.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i]);});
 function path(u,v,p=-1){
  if(u===v)return [];
  for(const [w,i] of adj[u])if(w!==p){const z=path(w,v,u);if(z!==null)return [i,...z];}
  return null;
 }
 const used=new Set(), group=new Set();
 for(const [a,b] of pairs){
  A(!group.has(a)&&!group.has(b));group.add(a);group.add(b);
  const aa=defs[a],bb=defs[b],out=new Set([aa.u,bb.u,c+a,c+b]),pile=new Set();
  for(const w of aa.alts)for(const z of bb.alts){
   if(out.has(w)||out.has(z))continue;
   let p=path(w,z);
   if(!(p.length%2))p=path(aa.u,bb.u);
   A(p.length%2);
   for(const i of p){
    A(T[i].includes(w)||T[i].includes(z)||h[i].every(x=>out.has(x)));
    pile.add(i);
   }
  }
  for(const i of pile){A(!used.has(i));used.add(i);}
 }
 const bound=T.length+pairs.length+defs.length-group.size;
 function debit(I){
   const has=v=>Boolean(I&(1<<v));
   let d=0;T.forEach(([u,v],i)=>{if(has(u)!==has(v))d++;else if(!has(u)&&h[i].some(has))d+=2;});
   return d;
 }
 let max=0, odd=0;
 for(let I=0;I<(1<<n);I++){
  const d=debit(I);A(d<=bound);max=Math.max(max,d);
 }
 defs.forEach(({u,alts},j)=>alts.forEach(w=>{
  if(!(path(u,w).length%2))return;
  odd++;
  const idx=H.length+j;
  const flip=(v,p,sign)=>{let mask=sign?(1<<v):0;for(const [k,i] of adj[v])if(k!==p)mask|=flip(k,v,i===idx?sign:1-sign);return mask;};
  A.equal(debit(flip(u,-1,0)),T.length+1);
 }));
 return {max,bound,odd};
}
for(let m=1;m<=3;m++){
 const h=Array.from({length:4*m-1},(_,i)=>[i,i+1]), defs=[], pairs=[];
 for(let i=0;i<m;i++){
  defs.push({u:4*i,alts:[4*i+1]},{u:4*i+3,alts:[4*i+2]});
  pairs.push([2*i,2*i+1]);
 }
 const z=run(4*m,h,defs,pairs);
 A(z.odd===2*m&&z.max===z.bound&&z.bound===7*m-1);
}
let state=59881;
function pick(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>8)%n;}
let count=0,odd=0;
for(let i=0;i<1200;i++){
 const c=4+pick(4),len=2+pick(4),h=[],def=[],ps=[];
 const dist=(a,b)=>Math.abs(a-b);
 for(let v=1;v<c;v++)h.push([v-1,v]);
 for(let j=0;j<len;j++)def.push({u:pick(c),alts:[pick(c)]});
 def.forEach(d=>{if(d.alts[0]===d.u)d.alts[0]=(d.u+1)%c;});
 let used=0;
 for(let a=0;a+1<len;a+=2){
  const b=a+1,w=def[a].alts[0],z=def[b].alts[0],u=def[a].u,v=def[b].u;
  if(w===v||z===u){ps.push([a,b]);continue;}
  let s=w,t=z;if(!(dist(w,z)%2)){s=u;t=v;}
  if(!(dist(s,t)%2))continue;
  let bits=0;for(let j=Math.min(s,t);j<Math.max(s,t);j++)bits|=1<<j;
  if(used&bits)continue;
  used|=bits;ps.push([a,b]);
 }
 const z=run(c,h,def,ps);
 count+=ps.length;odd+=z.odd;
}
A(count>0&&odd>0);
console.log('Paired odd witnesses: 1200 exhaustive cut audits, '+count+' valid pairs, '+odd+' singleton parity obstructions; three planted full-family checks.');
