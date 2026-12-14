'use strict';
const A=require('node:assert/strict');
const n=6,G=[3,12,48],U=(1<<n)-1;
const bit=v=>1<<v;
function roles(e,X){const m=G.map(g=>!!(e&X&g));return m.filter(Boolean).length<2?[]:m.flatMap((v,i)=>v?[i]:[]);}
function saves(e,i,X){return Boolean(e&X&G[i])&&Boolean(e&X&(U^G[i]));}
function brute(E,Z,D){
 function go(i,used,opts){
  if(i===3)return opts.filter(([e,r])=>saves(e,r,Z)).length>=2&&D.every(x=>opts.some(([e,r])=>saves(e,r,Z^bit(x))));
  for(let j=0;j<E.length;j++)if(!used.has(j)){
   used.add(j);if(go(i+1,used,[...opts,[E[j],i]]))return true;used.delete(j);
  }
  return false;
 }
 return go(0,new Set,[]);
}
let st=641395;function p(n){st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;}
let checked=0,repeat=0;
for(let z=0;z<10000;z++){
 const E=Array.from({length:3+p(5)},()=>1+p(U)), Z=1+p(U);
 if(E.filter(e=>roles(e,Z).length>=2).length<2)continue;
 const D=Array.from({length:n},(_,i)=>i).filter(i=>(Z&bit(i))&&E.filter(e=>roles(e,Z^bit(i)).length>=2).length>=2);
 if(!D.length)continue;
 A(brute(E,Z,D),JSON.stringify({E,Z,D}));
 checked++;repeat+=Number(D.length>=2);
}
A(checked>0&&repeat>0);
console.log('Deletion-safe isolate selection: '+checked+' eligible random menus, including '+repeat+' with at least two deletions; all checked by role enumeration.');
