import assert from "node:assert/strict";

// Erdős #132 partial. Exact tests of inversion orbits in the torsion
// quotient, and the fixed-radius monotonic expression. ESS is a citation.
let pinPairs=0,overlapPairs=0,subgroups=0;
for(let N=3;N<=54;N++)for(let a=1;a<N;a++)if(N%a===0){
  const H=Array.from({length:N/a},(_,i)=>i*a);
  if(H.length<2)continue;
  // In Z/N the real part of a unit angle is identified by inversion.
  const canon=x=>{x=(x%N+N)%N;return Math.min(x,N-x);};
  const B=H.filter((_,i)=>i%3!==1);
  const profiles=Array.from({length:N},(_,p)=>new Set(B.map(x=>canon(x-p))));
  for(let p=0;p<N;p++)for(let q=0;q<N;q++){
    const overlap=[...profiles[p]].some(x=>profiles[q].has(x));
    assert(!overlap || (q-p)%a===0 || (q+p)%a===0);
    pinPairs++;
    overlapPairs+=Number(overlap);
  }
  const reps=[];
  for(let p=0;p<N;p++)if(!reps.some(q=>(q-p)%a===0||(q+p)%a===0))reps.push(p);
  assert(reps.length===Math.floor(a/2)+1);
  subgroups++;
}
let monotoneChecks=0;
for(let D=3n;D<=35n;D++)for(let n=D/3n+1n;n<D;n++){
  const q=n+1n;
  if(q===D)continue;
  // t(1-t)^2 decreases and (1-t) decreases on t in (1/3,1).
  assert(n*(D-n)**2n > q*(D-q)**2n);
  assert(D-n>D-q);
  monotoneChecks++;
}
console.log({pinPairs,overlapPairs,subgroups,monotoneChecks});
