'use strict';
const A=require('node:assert/strict');
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
const count=(H,e)=>H.filter(x=>x===e).length;
const init=n=>Array.from({length:n},(_,i)=>1<<i);
function signature(P,e){return P.reduce((m,x,j)=>m|((x&e)?1<<j:0),0);}
function merge(P,m){let x=0;const Q=[];P.forEach((v,i)=>{if(m&(1<<i))x|=v;else Q.push(v);});return Q.concat(x).sort((a,b)=>a-b);}
function closure(P,H){
 for(;;){const g=H.map(e=>signature(P,e)).find(m=>pop(m)===2);if(g===undefined)return P;P=merge(P,g);}
}
function solve(P,H,depth){
 P=closure(P,H);if(P.length===1)return true;if(!depth)return false;
 const M=H.map(e=>signature(P,e));
 return [...new Set(M)].some(m=>pop(m)===3&&count(M,m)>=3&&solve(merge(P,m),H,depth-1));
}
function reserve(n,E){
 let t=Infinity;
 for(let I=1;I<(1<<n)-1;I++)t=Math.min(t,E.reduce((s,{m,o,w})=>s+((m&I)&&!(I&(1<<o))?w:0),0));
 return t;
}
let state=82129;
function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>7)%n;}
let passed=0, six=0;
for(let trial=0;trial<2100;trial++){
 const n=4+rand(3),E=[];
 for(let o=0;o<n;o++)for(let j=0;j<1+rand(3);j++){
  let m=1<<o;while(pop(m)<3)m|=1<<rand(n);
  if(rand(5)===0)m|=1<<rand(n);
  E.push({m,o,w:1+rand(3)});
 }
 const t=reserve(n,E), D=E.reduce((s,{m,w})=>s+w*(pop(m)-2),0);
 if(t&&D<7*t){
  const H=E.flatMap(({m,w})=>Array(14*w).fill(m));
  A(solve(init(n),H,2),JSON.stringify({n,E,t,D}));passed++;if(n===6)six++;
 }
}
const bit=v=>1<<v;
const cert=[[0,3,4],[0,1,2],[2,4,5],[1,3,5],[0,3,4],[2,4,5]];
const pasch=cert.map((T,o)=>({o,m:T.reduce((s,v)=>s|bit(v),0),w:14}));
A.equal(reserve(6,pasch),14);
const H=pasch.flatMap(({m,w})=>Array(w).fill(m));
A(!solve(init(6),H,1)&&solve(init(6),H,2));
A(passed>0&&six>0);
console.log('Seven-reserve closure: '+passed+' eligible reserve/excess profiles ('+six+' six-part), plus a Pasch profile requiring two ternary merges.');
