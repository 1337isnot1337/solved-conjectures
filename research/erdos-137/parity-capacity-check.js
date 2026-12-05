// Erdős #137 checkpoint diagnostic, not a conjecture search.
// Run as: node parity-capacity-check.js
const assert = (ok, msg) => { if (!ok) throw Error(msg); };
const primes = [];
for (let p = 2; p <= 512; p++)
  if (!primes.some(q => q*q <= p && p % q === 0)) primes.push(p);

function valuation(m,p) {
  let v=0; while (m%p===0) {m/=p;v++;} return v;
}
let parityChecks=0, capacityChecks=0;
for (let h=3;h<=512;h++) for (const p of primes) if(p<h) {
  let J=0,power=1;
  while (power*p<h) {J++;power*=p;}
  for (const s of [1,2,3,4,5,h-1,h,2*h,h*h,1000007]) {
    let odds=0,max=0;
    for(let i=0;i<h;i++){
      const v=valuation(s+i,p);
      odds+=v%2;max=Math.max(max,v);
    }
    // Subtract the chosen maximal valuation from each divisibility count;
    // no valuation deeper than J can survive.
    let alternating=0,q=1;
    for(let j=1;j<=J;j++){
      q*=p;
      alternating+=(j%2===1?1:-1)*
        (Math.floor((s+h-1)/q)-Math.floor((s-1)/q)-(max>=j?1:0));
    }
    const kept=odds-max%2;
    assert(alternating===kept,[h,p,s,'parity identity']);
    parityChecks++;
    assert(kept<=Math.floor((h-1)/p),[h,p,s,'floor bound']);
    assert(kept*(p+1)<=h+2*(J+1)*(p+1),[h,p,s,'smoothed bound']);
    capacityChecks+=2;
  }
}
const C = 1.6449340668482264;
let partial=0;
for(const p of primes)partial+=2*Math.log(p)/(p*p-1);
console.log({parityChecks,capacityChecks,constantLowerTruncated:partial+Math.log(C)-1});
