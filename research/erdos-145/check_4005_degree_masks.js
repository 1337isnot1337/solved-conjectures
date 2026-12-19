// Erdős dot 2, #145. Exact degree-mask endpoint replay at comparison 4.005.
// This extends only the chart degree reductions, not the point counts
// on every retained quadratic and not a moment theorem.
//
// Let v=1-h, t=p(1-2p)/v+1e-7, eta=1e-7.
// Use the existing first-block relation and bounded-derivative charts.
// On the chart the lower bound on determinant cost improvement is
// W_m(t,v)+binom(m,2)(h-eta-t), W_m the sum of the m least Taylor weights.
// Each support below forbids all multiples of the listed monomial.
// Take p_hi=4010*h/3000+1e-6 and p_lo=1-5.010*h-1e-6.
// For h>=.157562 and h<=.1717, p<=.17 is already covered by Chan (24).
// All rows have nonnegative integer cost slope S in p, and t increases
// with p on the range, so the worst margin is on the upper p boundary.
// Along that boundary t'>0 and t'<.44; v/t>5. A minimizing Taylor basis
// has horizontal sum I<=A=binom(m,2), vertical sum J<=A/5 (compare
// the pure horizontal powers). The chart gain derivative is at least
// .36 A, while the integer cost derivative is (4010/3000) S < .36 A
// by 27A>101S. Thus each row's worst h is its lower endpoint.
// The generic weights do not need an exact-rank improvement here;
// the finite exact-rank tests on cheapest supports did not improve the
// limiting (4,1) mask at the new left endpoint, so use (5,1) there.
//
// For the common factors, the same lex/weighted orders as in
// lower-fourth-slope-localization.md give caps (6,4,1) below .157732, then (6,3,1), (6,3,0),
// (5,3,0), (5,2,0), (4,2,0) at the successive lower endpoints.
// The rational-graph removals still apply: h+3p<1, h+4p<1 on p<=.20,
// 8p-1-3h>0 on p>=.20, and 4(h-eta)>1-2p by the lower p line
// until .1651, then by p>.17. Nothing here counts the new quadratic bands.
// Below the first endpoint (13) and (14) overlap at beta=4.005.
"use strict";
const Q=1000000000n,N=29;
const sort=(a,b)=>a<b?-1:a>b?1:0;
function row(h,p,masks){
 const v=Q-h,b=Q-2n*p,t=p*b+100n*v,V=v*v,Z=(h-100n)*v-t;
 let rs=[],cs=[];
 for(let i=0n;i<N;i++)for(let j=0n;j<N;j++)rs.push(i*t+j*V);
 rs.sort(sort);let gain=[],c=0n;
 for(let i=0;i<N;i++){c+=rs[i];gain.push(c+BigInt(i*(i+1)/2)*Z);}
 let out=[];
 for(let [a,b0] of masks){
   cs=[];for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(i<a||j<b0)cs.push([BigInt(i)*p+BigInt(j)*b,i-2*j]);
   cs.sort((a,b)=>sort(a[0],b[0]));let C=0n,S=0,best=-Q*Q,J=0;
   for(let j=0;j<N;j++){
    C+=cs[j][0];S+=cs[j][1];
    let A=j*(j+1)/2, margin=gain[j]-v*C;
    if(j>=2&&S>=0&&27*A>101*S&&margin>best){best=margin;J=j+1;}
   }
   if(best<=0n)throw Error("mask "+[h,p,a,b0]);
   out.push({a,b:b0,used:J,margin:Number(best)/Number(Q*v)});
 }
 return out;
}

const beta=4005000000n, eta=100n, h0=157562000n;
const endpoints=[
 [h0,[[7,0],[5,1],[2,2],[0,3]]],
 [157732000n,[[4,1]]],
 [160270000n,[[1,2]]],
 [162580000n,[[6,0]]],
 [165600000n,[[3,1]]],
 [169800000n,[[5,0]]],
];
for(const [h,ms] of endpoints){
 const p=(4010n*h+2999n)/3000n+1000n;
 console.log({h:String(h),p:String(p),results:row(h,p,ms)});
}
const hTop=171700000n,pTop=(4010n*hTop+2999n)/3000n+1000n;
const hc=165100000n,pSmall=170000000n;
const tests={
 comparison:3n*Q*Q-(8n*beta-13n*Q)*h0,
 fifth1:15n*h0-Q-8n*pSmall,
 fifth2:5n*h0-4n*pSmall,
 fifth3:3n*h0+Q-4n*pSmall,
 degreeTwo:Q-hTop-3n*pTop,
 degreeThreeLow:Q-hTop-4n*(Q/5n),
 degreeThreeHigh:8n*(Q/5n)-Q-3n*hTop,
 degreeFourLow:Q*Q-(4n*eta+2000n)*Q-6020000000n*hc,
 degreeFourHigh:4n*(hc-eta)-Q+2n*pSmall,
};
for(const [name,m] of Object.entries(tests))if(m<=0n)throw Error(name);
console.log({edgeInequalities:Object.keys(tests).length});
