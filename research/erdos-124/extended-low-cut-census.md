# Erdős #124: the low-cut census extends through 10^1700

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

For every finite set D of distinct bases at least 3 with reciprocal
mass at least one, there is **no** integer cut in (10^6, 10^1700]
where the offset budget
```math
T_D(n)=\sum_{b\in D}\frac{p_b(n)-n}{b-1}
```
is at most two. Here p_b(n) is the least power of b at least n.
This extends the [critical alignment census](https://github.com/1337isnot1337/solved-conjectures/commit/e4a13ae)
and the [strict tight-cut census](https://github.com/1337isnot1337/solved-conjectures/commit/b9940f1).
The interval above 10^1700 up to the
[effective global cutoff](https://github.com/1337isnot1337/solved-conjectures/commit/e04277f)
is not certified by this argument. No completeness claim.

### 1. Force an independent pair at or below 512

Call a base eligible if its individual offset cost is at most two.
Let B=512 and t=log n; our range has 13<t<4000. The total mass of
all selected bases b>n is at most (2√n+3)/n by the tail-count
bound in the global cutoff proof. For B<b≤n the exponent-one
candidate, if any, has b=n. Its weight plus the mass above n
is less than .003 on this range.

For B<b≤n and exponent e≥2, there is at most one eligible base per e,
since distinct e-th powers u^e,v^e have difference
at least 2v−1 for u<v and both next-power values would lie
within 2(v−1) of n. Also b^e−n≤2b≤2b^e/513, so
b^e≤(513/511)n. Put T=t+.004 and H=T/log 513; then e≤H,
and the weight is at most (513/512) exp(−t/e).
For increasing f(u)=exp(−t/u), summing over the integers
e≤H is bounded by f(H)+∫_0^H f(u)du. Substitute v=t/u
and bound v^-2 by (H/t)^2 in that integral. The result is
at most f(H)(1+H²/t). Moreover f(H)≤1/511:
log 513·.004/(t+.004) is less than 7·.004/13, while
log(513/511)≥2/513. Since log 513>6, H²/t≤(4000+.009)/36.
Thus the whole large-base mass is less than
.003+(1+(4000+.009)/36)/510 < 1/4.
At or below B the selected bases have mass greater than 3/4,
which requires two distinct multiplicative classes by the
geometric class bound.

### 2. Exclude the small pairs

For independent a,b≤512 with eligible powers a^i,b^j, both
powers lie in [n,n+1022]. The degree-one two-log
[Matveev bound](https://doi.org/10.1070/IM2000v064n06ABEH000314)
in the [explicit multiplicative version](https://math.colgate.edu/~integers/s84/s84.pdf#page=3)
applies to their nonzero ratio-minus-one. With m=max(i,j),
constant at most 10^9, and log heights less than 7,
it gives log n < 4.9·10^10(1+log m)+log 1024.
If m≥10^16 then n≥3^m−1022 implies log n>m−1,
a contradiction at 10^16 and thereafter by monotonicity of
the difference. We can use M=10^16 for all pairs.

The replay encloses each log using b=2^k r with 1≤r<2
and the rational series for log r and log 2. For each pair
it produces a reduced continued-fraction approximant p/q
to log a/log b, with 2M≤q<10^22 and certified error less
than 1/(2Mq). Since j/i cannot equal p/q, their rational
separation is at least 1/(Mq). Thus the error of j/i as an
approximation to log a/log b is greater than 1/(2Mq).
The eligible powers give that same error at most 1024/n
(take the log of their ratio and divide by i log b).
This excludes n>10^55.

The replay intersects the exact interval lists for all 129,736
independent pairs on [10^6+1,10^55]. The only pair intersection
is (71,294) on [25,411,598,25,411,681]. Any third eligible
base ≤512 there would form an independent pair with at least
one of these two; the exhaustive intersection rules that out.
The two weights total less than 3/4, so this pair cannot meet
the necessary small-base mass either. This proves the exclusion.

### Exact replay

Run in a JavaScript function body. The largest certified q was
2,037,141,782,682,254,229,519. Log enclosures, class labels,
and pair intersections use integer arithmetic. The mathematical
Matveev input is cited, not inferred from the experiment.

~~~js

const B=512, scale=10n**75n, M=10n**16n, CAP=10n**55n, LOW=1000001n;
function series(x,y){let X=x,Y=y,S=0n;const N=96n;for(let k=0n;k<N;k++){S+=2n*scale*X/((2n*k+1n)*Y);X*=x*x;Y*=y*y;}
if(2n*scale*X*y*y>=(2n*N+1n)*Y*(y*y-x*x))throw Error("log tail");return [S,S+N+1n];}
const l2=series(1n,3n), logs=[], roots=[], P=[];
for(let b=3;b<=B;b++){
 let d=1n,k=0n;while(2n*d<=BigInt(b)){d*=2n;k++;}
 const [L,U]=series(BigInt(b)-d,BigInt(b)+d);
 logs[b]=[L+k*l2[0],U+k*l2[1]];
 let F=b;for(let a=2;a*a<=b;a++){let z=a*a;while(z<b)z*=a;if(z===b){F=a;break;}}
 roots[b]=F;
 let w=2n*BigInt(b-1);P[b]=[];
 for(let x=BigInt(b);x<=CAP+w;x*=BigInt(b))if(x>=LOW)P[b].push([x-w,x]);
}
const abs=x=>x<0n?-x:x;
let qMax=0n,pairs=0;
const overlaps=[];
for(let a=3;a<=B;a++)for(let b=a+1;b<=B;b++)if(roots[a]!==roots[b]){
 const [al,au]=logs[a],[bl,bu]=logs[b];
 let i=al,j=bu,p0=0n,p1=1n,q0=1n,q1=0n;
 while(q1<2n*M){const k=i/j;[i,j]=[j,i%j];[p0,p1]=[p1,k*p1+p0];[q0,q1]=[q1,k*q1+q0];}
 if(2n*M*abs(p1*bu-q1*al)>=bu||2n*M*abs(p1*bl-q1*au)>=bl)throw Error("rational endpoints");
 if(q1>qMax)qMax=q1;
 pairs++;let h=0,k=0;
 while(h<P[a].length&&k<P[b].length){
 const [l,u]=P[a][h],[v,w]=P[b][k];
 let x=l>v?l:v,y=u<w?u:w;if(x<LOW)x=LOW;if(y>CAP)y=CAP;
 if(x<=y)overlaps.push([a,b,x.toString(),y.toString()]);
 if(u<w)h++;else k++;
 }
}
if(qMax>=10n**22n||pairs!==129736 || JSON.stringify(overlaps)!==JSON.stringify([[71,294,"25411598","25411681"]]))throw Error("unexpected certificate");
// Budget bound: (1+(4000+.009)/36)/510 + .003 < 1/4.
if(4n*(4036009n+3n*36n*510n)>=36000n*510n)throw Error("mass check");
return {pairs,qMax:String(qMax),overlaps};
~~~
