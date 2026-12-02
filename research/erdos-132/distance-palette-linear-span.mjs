import assert from "node:assert/strict";

// #132 partial: exact rational tests for the two-circle filter polynomial.
const make=(a,b)=>[b*b-a*a,2*a*b,a*a+b*b];
const X=Array.from({length:24},(_,i)=>make(i+1,29));
const Y=Array.from({length:24},(_,i)=>make(i+1,31));
let seed=75213;
const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
let fixtures=0,checks=0,maxZeros=0;
function test(A){
  if(A.every(x=>x===0))return;
  const [a,b,c,d,e,f,g]=A;
  let zeros=0, full=0;
  for(const [x,u,s] of X){
    // F = a+b Re(x)+c Im(x)+d Re(y)+e Im(y)
    //     +f Re(y conj(x))+g Im(y conj(x)).
    const C=a*s+b*x+c*u,D=d*s+f*x-g*u,E=e*s+f*u+g*x;
    let row=0;
    for(const [y,v,t] of Y){row+=Number(C*t+D*y+E*v===0);checks++;}
    if(C===0&&D===0&&E===0){assert(row===Y.length);full++;}
    else assert(row<=2);
    zeros+=row;
  }
  if(f||g)assert(full<=1);
  assert(zeros<=3*X.length);
  fixtures++;maxZeros=Math.max(maxZeros,zeros);
}
for(let i=0;i<12000;i++)test(Array.from({length:7},()=>rnd(41)-20));
// Whole-row cancellation at a chosen x; also exercise pure-x and pure-y cases.
for(const [x,u,s] of X){test([0,0,0,-x,-u,s,0]);test([-x,s,0,0,0,0,0]);}
for(const [y,v,t] of Y)test([-y,0,0,t,0,0,0]);
console.log({fixtures,checks,maxZeros});
