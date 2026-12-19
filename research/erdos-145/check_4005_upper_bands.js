// Erdős dot 2, #145. Upper-band arithmetic for the candidate order 4.005.
// No independent review and no assertion about all moment orders.
// Set delta=beta-4=.005 and epsilon=.0003. For h in [.181401,.1889],
// use the whole-S bounds of fourth-moment-frontier.md on
//   [(beta-1)h/2+epsilon, 1/2-(beta-2)h/2-epsilon],
//   [(3beta-5)h/4+epsilon, .35].
// The elementary bounds HP^2 and H^2X/P^2 then each save 2 epsilon.
// The rational-pair terms save >=4 epsilon/3 and the excess displayed
// under rationalPairFirst, respectively. Each saves powers over logs.
// The intervening conic band is [p2,p3]. The six degree <=2 columns
// and the two separate seventh columns d^3 and d^2 q have normalizer
// cost <=5-4p. Their Taylor weight after chart gain is
// 21(h-eta)-max(0,6t-v), as 5t<v. Apply the gcd/Bézout conic
// argument and conic-middle-band.md, including its integral norm
// and parabola counts. In that band p/2<h-eta and h+2p<1.
// At the low p end <=.2615 use the direct eight columns with both
// chart losses 1e-7, and at p>=.35 use the inverse seven columns or
// the direct cofactor count beyond .4093.
// For h>=.186 the remaining .2615-to-first-pair strip also uses the
// eight columns. On the smaller interval .181401<=h<=.186 retain
// eta=1/20000 for the cubic support, the transverse graph and the
// pole-cancellation argument; only h_min and the upper p line change.
// Above h=.1889 tile the fixed-width point bound; it controls any
// needed p>=h-o(1) because it covers through .4093 and high p use cofactors.
//
// In the direct strip h+3p<1 (required for cubic cluster denominator
// bounds at p<=.2615); for the remaining p>=.2615 use the ordinary
// degree-three same-class inequality. The same parabolic and inverse
// graph comparisons as fourth-moment-frontier.md still hold throughout.
// Below .181401 Case 1 follows from Chan (15),(22) with a power margin.
// The direct/cubic join is moved down by .0005: the direct determinant
// needs this adjustment at the new Case 1 join; the cubic same-class,
// transverse, pole, and auxiliary-support comparisons still hold above it.
// Same source as the 4.003 transfer; Case 3 uses the witness bridge.
// This covers Case 1 inputs only, not the widened Case 2 or 4.005 theorem.
"use strict";
const Q=2000000000000n, unit=2000n, eps=300000n*unit, eta=100n*unit, ec=50000n*unit;
const lo=181401000n*unit, mid=186000000n*unit, hi=188900000n*unit;
const pA=261500000n*unit,pI=350000000n*unit,pMax=409300000n*unit;
const p1=h=>3005n*h/2000n+eps, p2=h=>Q/2n-2005n*h/2000n-eps,
      p3=h=>7015n*h/4000n+eps;
const vmin=Q-hi,vmax=Q-lo,minP=p2(hi),maxP=p3(hi);
const firstS=(2n*Q+4n*eps)*Q-(5n*Q+6n*5000000n*unit)*hi;
const tNumer=(h,p)=>p*(Q-2n*p)+eta*(Q-h);
function direct(h,p){
 const v=Q-h,t=tNumer(h,p);
 // 21t+v are the first eight Taylor weights.
 if(!(5n*t<v*v && v*v<7n*t))throw Error("direct Taylor weight order");
 return (27n*h-2n*Q-7n*p-28n*eta)*v-7n*t;
}
const pBound=117730000n*unit; // upper bound on p(1-2p) in conic band
const conicPenalty=6n*(pBound*Q+eta*vmin)-vmin*vmin;
const conicGain=21n*(lo-eta)-(5n*Q-4n*p2(lo));
let tests={
 caseOne:400000000n*unit*Q-2205000000n*unit*lo,
 rationalPairFirst:firstS,
 pairZone: p2(hi)-p1(hi), rationalZone:pI-maxP,
 conicBelowThird:Q-3n*maxP,
 conicPB:pBound*Q-minP*(Q-2n*minP),
 conicOrder:vmin*vmin-5n*(pBound*Q+eta*vmin),
 conicSaving:conicGain*vmin-(conicPenalty>0n?conicPenalty:0n),
 directEarly:direct(lo,pA),directLate:direct(mid,p1(mid)),
 directDegreeFour:4n*(lo-eta)-Q+2n*(lo-100000n*unit),
 directDegreeThree:Q-hi-3n*pA,
 cubicClusterDenominator:8n*201000000n*unit-Q-3n*hi,
 upperDegreeThree:3n*(lo-ec)-Q+2n*pA,
 upperDegreeTwo:6n*260000000n*unit-Q-2n*hi,
 conicFar:2n*(lo-eta)-maxP,
 conicNear:Q-hi-2n*maxP,
 rationalTolerance:Q-hi-2n*pI,
 inverseOrder:vmin*vmin-6n*tNumer(hi,pI),
 inverseMargin:21n*(lo-eta)-(9n*Q-15n*pI),
 inverseAffine:4n*pI-Q-hi,
 inverseQuadraticClass:2n*(lo-eta)-360000000n*unit,
 inverseThird:6n*370000000n*unit-2n*Q-hi,
 inverseMidCluster:3n*(2n*Q-5n*370000000n*unit)-2n*(hi+2n*Q-6n*360000000n*unit),
 inverseCubic:3n*(lo-eta)-pMax,
 highCofactors:lo-Q+2n*pMax,
 transverse:28n*(lo-ec)-3n*Q-7n*p1(lo)-27n*6000000n*unit,
 poleTerminalOrder:vmin+ (hi-mid)-4n*202500000n*unit-9n*ec,
 poleTerminalOther:5n*202500000n*unit-vmax,
 terminalDeterminant:15n*202500000n*unit+(Q-mid)-3n*Q-3n*p1(mid),
 upperPoleSecond:45n*(lo-ec)-4n*Q-13n*p1(lo)-5n*(5n*lo-(Q-lo)),
};
// Direct Taylor-order bounds over the whole direct range follow from
// p(1-2p)<=1/8 and its concavity, with endpoints .1814015 and .284.
// All endpoint minima above follow by monotonicity, using
// t_h<=.125/(.8111)^2<.191 and |t_p|<=.34 on the direct ranges;
// 27-7*1.502-7*(.191+1.502*.34)>0 along p1(h).
for(const [name,x] of Object.entries(tests))if(x<=0n)throw Error(name+" "+x);
console.log({comparisons:Object.keys(tests).length});

// Retain the upper-cubic mask replay over [.2615,.284] at the shifted width.
;(()=>{
// Interval certificates for auxiliary monomial supports in the upper residual band.
// Run: node check_cubic_support.js
const Q=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const sc=(a,x)=>mul(Q(a),x);
const cmp=([a,b],[c,d])=>a*d<b*c?-1:a*d>b*c?1:0;
const max=(a,b)=>cmp(a,b)>0?a:b;
const approx=([a,b])=>Number(a*1000000n/b)/1000000;
const h=Q(181401,1000000), v=sub(Q(1),h), eta=Q(1,20000), spare=Q(1,10000);
const masks=[[4,0],[2,1],[1,2],[0,3]], maxM=32;
let overall=Q(100), certificates=0, maxUsed=0;
for(let ip=2615;ip<2840;ip++){
 const p=Q(ip,10000), pr=Q(ip+1,10000), b=sub(Q(1),sc(2,p)), br=sub(Q(1),sc(2,pr)), t=add(div(mul(p,b),v),spare);
 // Sort Taylor weights once at the left endpoint and bottom width.
 let w=[];
 for(let i=0;i<maxM;i++)for(let j=0;j<maxM;j++)w.push(add(sc(i,t),sc(j,v)));
 w.sort(cmp);
 let Ws=Q(0), gains=[];
 for(let n=1;n<=maxM;n++){Ws=add(Ws,w[n-1]);gains.push(add(Ws,sc(n*(n-1)/2,sub(sub(h,eta),t))));}
 for(const [a,bj] of masks){
  const cols=[];
  for(let i=0;i<=maxM;i++)for(let j=0;j<=maxM;j++)if(i<a||j<bj)
    cols.push([add(sc(i,p),sc(j,b)),i,j]);
  cols.sort((z,y)=>cmp(z[0],y[0]));
  let left=Q(0),right=Q(0),best=Q(-100),used=0;
  for(let n=1;n<=maxM;n++){
   const [x,i,j]=cols[n-1];
   left=add(left,x);right=add(right,add(sc(i,pr),sc(j,br)));
   const margin=sub(gains[n-1],max(left,right));
   if(n>=3&&cmp(margin,best)>0){best=margin;used=n;}
  }
  if(cmp(best,Q(0))<=0)throw new Error("no interval certificate at "+ip+" "+a+" "+bj+" "+approx(best));
  overall=cmp(overall,best)<0?overall:best;
  maxUsed=Math.max(maxUsed,used);certificates++;
 }
}
const result={certificates,maxUsed,minMargin:approx(overall)};
if(typeof text==="function")text(result);else console.log(result);

})();

// The pole proof applies straight to the residual cubics: after completing
// the square the discriminant has odd degree three (D and the pure cubic
// coefficient are both nonzero), so not a square even over C[d]. Absolute
// irreducibility is enough for Bézout. No separate nonsingularity or
// irreducibility-of-the-discriminant test is needed.
;(()=>{
const starts=[4n,8n,9n,13n];
const pos=x=>x>0n?x:0n;
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[x,...p]));}
let count=0;
for(const ks of perms([6n,7n,8n,9n])){
 if(ks.reduce((s,k,j)=>s+pos(k-starts[j]),0n)>5n)throw Error("principal penalty");
 count++;
}
// Since positive part is 1-Lipschitz, all distinct degree quadruples
// sorted as a<b<c<d have total penalty <=5+a+b+c+d-30 under any assignment.
console.log({basePoleAssignments:count});
})();
