// Erdős #132: exact arithmetic in the bare five-cycle exclusion.
import assert from 'node:assert/strict';
// P4 upper bound at r=17/24 and u=2r-1=10/24.
const Q=24n,R=17n,U=10n;
const gap=2n*Q**2n-2n*R**2n-U**2n;
assert(gap>0n);
assert(Q**2n*gap**2n > U**2n*(4n*R**2n-Q**2n)*(4n*Q**2n-U**2n));
assert(2n*R**2n>Q**2n); // extends beyond 1/sqrt(2) for a bare C5
// Factorization after squaring the opposite-side expression.
// Ascending coefficients: (r²+r−1)(1+r−2r²).
const A=[-1n,1n,1n], B=[1n,1n,-2n], P=Array(5).fill(0n);
for(let i=0;i<3;i++)for(let j=0;j<3;j++)P[i+j]+=A[i]*B[j];
assert(P.every((p,i)=>p===[-1n,0n,4n,-1n,-2n][i]));
// m=n−5 isolates. Exact few-distance maxima g(1..5)=3,5,7,9,12.
for(let n=5;n<=16;n++) {
  const m=n-5, min=m<2?0:1+[3,5,7,9,12].filter(x=>m>x).length;
  assert(min+2>Math.floor((n*(n-1)/2-5)/(n+1)));
}
for(let j=1;j<=2;j++)assert(10+4*(j-1)+(5-j)<=17);
console.log('Exact cutoff, factorization, and all bare-C5 pair budgets passed.');
