'use strict';
const A=require('node:assert/strict');
let seed=476533;function pick(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
const bit=v=>1<<v;
let intersect=0,disjoint=0,tight=0,selectedArbitrary=0,vulnerable=0,lowIntersect=0;
for(let trial=0;trial<1250;trial++){
 const t=2+pick(4),delta=pick(3),L=2*t-delta,q=L+1;
 const kmax=Math.min(Math.floor((q-1)/2),delta+Math.max(0,Math.ceil((L-t)/2)));
 if(kmax<1)continue;
 const k=1+pick(kmax),hub=q-2*k,full=(1<<q)-1,forest=[],ports=[],slots=[],demand=Array(q).fill(0);
 function slot(mask,owner){slots.push(mask);demand[owner]++;}
 for(let v=1;v<hub;v++)forest.push([v,pick(v)]);
 for(let i=0;i<k;i++){const x=hub+2*i,y=x+1;ports.push([x,y]);forest.push([x,y]);}
 for(const [u,v] of forest)slot(bit(u)|bit(v),pick(2)?u:v);
 for(const [u,v] of ports){const a=[0,u,v];slot(1|bit(u)|bit(v),a[pick(3)]);}
 // Each vertex owns t directed-ring slots. Every proper cut is entered by
 // at least one ring link, so reserve t is certified independently.
 const perm=Array.from({length:q},(_,j)=>j);
 for(let j=q-1;j>0;j--){const z=pick(j+1);[perm[j],perm[z]]=[perm[z],perm[j]];}
 for(let j=0;j<q;j++)for(let z=0;z<t;z++)slot(bit(perm[j])|bit(perm[(j+1)%q]),perm[j]);
 for(let j=0;j<pick(6);j++){const v=pick(q);slot(bit(v)|pick(full+1),v);}
 const s=Array(full+1).fill(0);
 for(let I=1;I<full;I++){
  const pi=demand.reduce((a,p,v)=>a+((I&bit(v))?p:0),0);
  s[I]=slots.filter(mask=>mask&I).length-pi;
  A(s[I]>=t);tight+=Number(s[I]===t);
 }
 function metrics(I){
  const m=forest.filter(([u,v])=>Boolean(I&bit(u))===Boolean(I&bit(v))).length;
  const r=ports.filter(([u,v])=>!(I&(bit(u)|bit(v)))).length;
  const sigma=s[I]-t;return {I,m,r,sigma,g:m+r+sigma};
 }
 const fam=Array.from({length:full-1},(_,j)=>j+1).filter(I=>!(I&1)).map(metrics);
 const bad=fam.filter(a=>a.m+a.r+2*a.sigma<k-delta);
 vulnerable+=bad.length;
 if(bad.length&&bad.every(a=>bad.every(b=>a.I&b.I)))lowIntersect++;
 for(const subset of [fam,bad]){
  const z=subset.reduce((a,b)=>!a||b.g<a.g?b:a,null);
  const choice=ports.map(([u,v])=>z && !(z.I&bit(u)) && (z.I&bit(v)) ? v : u);
  if(!z)selectedArbitrary++;
  for(const a of fam){
   const I=a.I;
   const b=ports.filter(([u,v],j)=>!(I&bit(choice[j]))&&(I&(bit(u)|bit(v)))).length;
   if(z&&subset.includes(a)){
    if(z.I&I){
     intersect++;A(b<=a.g+a.sigma);
    }else{
     disjoint++;A(z.g+a.g>=L-t);
    }
   }
   A(b<=delta+a.m+a.r+2*a.sigma,JSON.stringify({q,k,t,I,z,a,b}));
  }
 }
}
A(intersect>0&&disjoint>0&&tight>0&&vulnerable>0);
console.log('Many odd ports: 1250 literal slot systems; '+intersect+' intersecting and '+disjoint+' disjoint comparisons; '+tight+' tight cuts, '+vulnerable+' vulnerable cuts, '+lowIntersect+' pairwise-intersecting vulnerable systems, '+selectedArbitrary+' arbitrary-choice passes.');
