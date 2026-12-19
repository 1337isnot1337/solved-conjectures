'use strict';
const A=require('node:assert/strict');
const g=[1,2,4], ABit=8;
function solve(E,needs,active,providers){
 const options=g.map((v,i)=>E.flatMap((e,j)=>e&v&&e&ABit&&(!(active&v)||providers[i].includes(j))?[j]:[]));
 return options[0].some(x=>options[1].some(y=>x!==y&&options[2].some(z=>x!==z&&y!==z&&g.every((k,i)=>{
  if(!(needs&k))return true;
  const arr=[x,y,z];
  return g.some((v,l)=>l!==i&&((active&v)||!(E[arr[l]]&k)));
 }))));
}
let trials=0,live=0;
for(let types=0;types<8;types++){
 // Four copies of each present type for the active-bound menu,
 // only one copy for the inactive case; 15 is a full-support slot.
 for(let m=1;m<=4;m++) {
  const E=Array(6).fill(15);
  for(let i=0;i<3;i++)if(types&g[i])E.push(...Array(m).fill(15^g[i]));
  A(solve(E,types,0,[[],[],[]]));trials++;
  for(let i=0;i<3;i++)if((types&g[i])&&m===4){
   const slots=E.flatMap((e,j)=>e&g[i]?[j]:[]);
   // Test every four-provider subset, not merely the first four slots.
   for(let a=0;a<slots.length;a++)for(let b=a+1;b<slots.length;b++)
    for(let c=b+1;c<slots.length;c++)for(let d=c+1;d<slots.length;d++){
     const p=[[],[],[]];p[i]=[slots[a],slots[b],slots[c],slots[d]];
     A(solve(E,types,g[i],p));live++;
    }
  }
 }
}
A(trials===32&&live>0);
console.log('Four-terminal star: '+trials+' inactive menus and '+live+' single-active provider assignments checked.');
