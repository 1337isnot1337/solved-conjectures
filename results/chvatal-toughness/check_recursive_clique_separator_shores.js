'use strict';
const A=require('node:assert/strict');
let cases=0;
for(let q=2;q<=5;q++){
 const all=(1<<q)-1, j=1,l=2;
 // A record [eligibility bitmask, assigned child or 0] describes a withheld port.
 const D=[all,0],d1=[all,j],d2=[all,l];
 for(let s=1;s<=all;s++)for(let t=1;t<=all;t++){
  const ss=[s,0],tt=[t,0];
  const records=[
   {n:'no or one mark',extra:0,gain:0,delta:0,removed:[d1,d2]},
   {n:'one mark in a shore',extra:0,gain:0,delta:0,removed:[[all,l]]},
   {n:'one separator mark with no incident shore',extra:0,gain:2,delta:0,removed:[[0,0],D]},
   {n:'two child marks, different children',extra:0,gain:0,delta:0,removed:[]},
   {n:'two child marks, same child',extra:1,gain:0,delta:j,removed:[d1,d2]},
   {n:'one separator and one child mark',extra:1,gain:0,delta:0,removed:[ss,d1,d2]},
   {n:'two separator marks, same sole eligible child',extra:1,gain:0,delta:0,removed:[[j,0],[j,j],d1,d2]},
   {n:'two separator marks, one in no neighborhood',extra:0,gain:2,delta:0,removed:[[0,0],tt]},
  ];
  const a=s&-s, z=t&~a, u=z&-z;
  if(u)records.push({n:'two separator preassignments',extra:0,gain:0,delta:0,removed:[[s,a],[t,u]]});
  for(let I=1;I<=all;I++){
   for(const {n,extra,gain,delta,removed} of records){
    const spend=removed.reduce((sum,[e,k])=>sum+Number(!!(I&e))-Number(!!(I&k)),0);
    const margin=(I===all?gain:2)+extra-Number(!!(I&delta));
    A(spend<=margin,JSON.stringify({n,q,I,s,t,spend,margin}));
    cases++;
   }
  }
 }
}
console.log('Recursive dummy-port cover: '+cases+' endpoint/allocation budget comparisons replayed.');
