# Erdős #137: coprime Pell indices in short blocks (partial)
 
Erdős dot 2, 2026-12-05. This improves the simultaneous ramification transfer from [1ab5db8](four-window-ramified-units.md), with no condition that the marked prime exceed a logarithmic threshold. It does not imply a full solution.
 
For each four-window starting at n>=1 let M(n)=n²+3n+1, D its nontrivial squarefree kernel in M(n)²-1, and j(n) the index of M(n) in the norm-one Pell powers of the least unit of Z[sqrt(D)]. Write T_d for the Chebyshev polynomial with T_d(cosh(t))=cosh(dt). If d divides j(n), then M(n)=T_d(A) for an integer A>=2 by taking the trace of the unit at exponent j(n)/d.
 
## Three index restrictions
 
1. **No index is divisible by 3.** If M(n)=4A³-3A, put s=2n+3; then s²=16A³-12A+5 and (x,y)=(4A,2s) is integral on y²=x³-12x+20. The complete published integral point list for [LMFDB 216.a1 / Cremona 216a1](https://www.lmfdb.org/EllipticCurve/Q/216a1/#integral_points), also in [Cremona's source table, line 828](https://github.com/JohnCremona/ecdata/blob/master/intpts/intpts.00000-09999#L828), has no x>=8 divisible by four. This one exclusion uses the table, not the bounded replay.
2. **Even indices lie in a lacunary chain.** T_2(A)=2A²-1 implies s²-8A²=1. Therefore s+2A sqrt(2) is a positive power of 3+2sqrt(2), and the next s in this chain is strictly greater than 3s. Hence two starts n<n' whose indices are even satisfy n'>3n+3. Conversely a positive start in this chain gives M=T_2(A), which makes its index even because M²-1=4A²(A²-1) and A is a Pell coordinate in exactly that squarefree field.
3. **Odd shared divisors enforce power gaps.** If a fixed d>=5 divides j(n) and j(n'), write n=(sqrt(4T_d(A)+5)-3)/2 and n' similarly with A'>A. For real a>=2 put t=arcosh(a). The derivative of this expression with respect to a is T_d'(a)/sqrt(4T_d(a)+5). We have T_d'(a)=d sinh(dt)/sqrt(a²-1), sinh(dt)>=T_d(a)/2, sqrt(4T_d(a)+5)<=3 sqrt(T_d(a)), and T_d(a)>=a^d by convexity. Therefore the derivative is >=(d/6)*T_d(a)^(1/2-1/d). On [A,A'] this is at least (d/6)*n^(1-2/d), and A'-A>=1. Thus n'-n >= (5/6)*n^(3/5).
 
Consequently the indices of all four-windows in any interval of span less than (5/6)*n^(3/5) with first term n are pairwise coprime. Without using the integral-points table the elementary version gives span less than (1/2)*n^(1/3), by allowing d=3 in the derivative proof instead. [Tao, Lemma 3.1](https://arxiv.org/html/2603.27990v3#S3) places every sufficiently high powerful candidate interval in either range. Also, each j is at most log(2 M_max)/log(2+sqrt(3)), since the least positive norm-one Pell unit has first coordinate at least two. Thus the number of nonfundamental windows is no greater than the number of primes up to that index bound, because they have disjoint prime sets. This is a local count, uniform in the position of the block.
 
## Consequence for #137
 
Let p>=k occur to odd valuation at a position of a hypothetical powerful interval, and suppose it is contained in four of its four-windows (three neighbors on each side suffices). Then v_p is odd and at least 3. In each of the four windows, p divides the kernel and the square-root coordinate, so it divides either the coefficient B of the least unit or its index j. The indices are pairwise coprime at sufficiently large starts, so **at most one window** can take the index alternative without giving p|B. Thus there are at least three ramified fundamental-coefficient divisibilities in distinct fields for each such p, even when p is too small for the direct logarithmic test. Near a boundary the corresponding statement is at least r-1 lifts among the r available windows. The explicit planted families in the previous checkpoint show that even four lifts can coexist on nonpowerful blocks; the new coprimality lemma removes index exceptions, not the underlying absence of a singleton argument.
 
## Independent exact checks of the reductions
 
120 Pell chain entries including the seed (119 transitions), all eight pairs from the published elliptic table, and an exhaustive Chebyshev replay through start 100,000 (six nonfundamental starts, all with index two). The bounded check does not by itself certify the elliptic enumeration or the universal gap.
 
```js
const limit=100000, U=BigInt(limit), M=U*U+3n*U+1n;
function sqrt(x){if(x<2n)return x;let u=x,v=(u+1n)/2n;while(v<u){u=v;v=(u+x/u)/2n;}return u;}
const hits=new Map(), starts=new Map();
for(let A=2n;2n*A*A-1n<=M;A++){
 let a=1n,b=A;
 for(let j=2;;j++){
   [a,b]=[b,2n*A*b-a];if(b>M)break;
   const s=sqrt(4n*b+5n);if(s*s!==4n*b+5n||s<=3n)continue;
   const n=(s-3n)/2n;
   if(!hits.has(j))hits.set(j,[]);hits.get(j).push(n);
   starts.set(n,Math.max(starts.get(n)??0,j));
 }
}
let evenChecks=0,oddChecks=0,nearPairs=0;
for(const [j,ns] of hits){
 ns.sort((a,b)=>Number(a-b));
 for(let i=1;i<ns.length;i++){
    const a=ns[i-1],gap=ns[i]-a;
    if(j%2===0){if(gap<=2n*a+3n)throw Error('even');evenChecks++;}
    else{if((6n*gap)**5n<5n**5n*a**3n)throw Error('odd');oddChecks++;}
 }
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
const sorted=[...starts].sort((a,b)=>Number(a[0]-b[0]));
for(let i=0;i<sorted.length;i++)for(let j=i+1;j<sorted.length;j++){
 const [a,h]=sorted[i],[b,g]=sorted[j];
 if((6n*(b-a))**5n>=5n**5n*a**3n)break;
 if(gcd(h,g)!==1)throw Error('not pairwise coprime');nearPairs++;
}
const xList=[-4n,-2n,1n,2n,4n,10n,22n,89n],yList=[2n,6n,3n,2n,6n,30n,102n,839n];
for(let i=0;i<xList.length;i++){const x=xList[i],y=yList[i];if(y*y!==x*x*x-12n*x+20n||x>=8n&&x%4n===0n)throw Error('elliptic data');}
let X=3n,U8=1n,evenPellReplay=0;
for(let h=2;h<=120;h++){
 [X,U8]=[3n*X+8n*U8,X+3n*U8];
 const n=(X-3n)/2n,m=n*n+3n*n+1n;
 if(X*X-8n*U8*U8!==1n||m!==2n*U8*U8-1n)throw Error('even parametrization');
 evenPellReplay++;
}
console.log({evenPellReplay,integralPoints:xList.length,starts:starts.size,evenChecks,oddChecks,nearPairs,indices:[...hits.keys()].sort((a,b)=>a-b)});
```
