/*
Erdős dot 2 | #132 | PARTIAL THEOREM: the entire split-graph case.
Erdős–Fishburn (1995), Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

If the graph of the two largest distances of an n>=5-point planar
set admits a split partition (clique K, independent part Q), there
is a positive subdiameter distance with multiplicity <=n. This
does NOT settle nonsplit graphs or the full conjecture.

Source dependencies: Altman's convex bound and odd equality,
and Fishburn's even equality for orders >=8, see Fishburn (1995),
https://doi.org/10.1016/0925-7721(94)00020-V, Theorems 1–2, and
the precise even-order statement in
https://arxiv.org/html/2505.04283v5#S2.SS1 .
For orders <=10 use the small-order classification argument
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
Section 4.4. No use of Fishburn's separate n=6 classification.

Repository dependencies: 9fd48e4 (K<=2 and triangle excess),
73b39cb (monochromatic, right/obtuse triangles, two acute sites),
1c53b03 (one-unit-sided triangle), 8b78d30 and its predecessors
(four/five-vertex cliques; larger cliques impossible). Normalize
the runner-up to 1, the diameter to D. It remains to handle the
acute two-unit-sided triangle with an overfull runner-up and at
least one extra diameter site. In this regime K={A,B,C}, AB=D,
AC=BC=1, and the angle theta at C lies in (60,90) degrees. The
independent part Q contains both double sites U,V and every
point of Q has a unit link to K. Its only possible diameter
links are to C from F,G, the two reflected mixed-circle sites
in 73b39cb. Let k in {1,2} be how many occur.

Delete the k actual mixed sites from Q to make Y. Every point
of Y is strictly exposed in Y by the tangent at it to the unit
disk centered at its anchor neighbor. That disk contains all of
Y, as Y has no D links. Consequently Y is in strictly convex
position. All its distances are <1, because Q is independent.

If X is a counterexample, its number b of permitted subdiameter
labels is bounded by floor((n(n-1)/2-(1+k))/(n+1)).
Crucially Y does not realize the runner-up 1, so it uses at
most b-1 labels, not b. For n=2m, b=m-2; for n=2m+1, b=m-1
(using n>=11). Since |Y|=n-3-k, one has floor(|Y|/2)>=b-1 in
both parities. If strict, Altman gives a contradiction. If
equal and n>=12, then |Y|>=7, and the equality classifications
force Y regular or regular with one vertex deleted. Such a Y
contains a chord greater than the radius of its circumcircle
(e.g. a longest chord of the original regular polygon survives
one deletion). Thus its radius is <1 since all Y pairs are <1.
Each of the three unit circles about K therefore meets Y's
circumcircle in at most two points. They cannot cover |Y|>=7,
contradiction.

Last order n=11. With k=1, |Y|=7 and the same odd equality
argument applies. With k=2 we need four distinct lengths below
1 to defeat the b-1=3 budget. We show four already occur among
A,B,C,U,V,F,G, so no six-vertex convex classification is needed.

Put alpha=theta/2 and x=alpha-30 in (0,15) degrees, use C=(0,0),
A=(-sin(alpha),-cos(alpha)), B=(sin(alpha),-cos(alpha)).
Write beta=60-alpha=30-x. U=(sin(beta),-cos(beta)), V reflected.
F=(D cos(theta),-D sin(theta)), G reflected. Let
 a=|B U|=2 sin(x), b0=|B F|=D^2-1, c=|U V|=2 sin(beta),
 d=|V F|, e=|F G|=2D cos(theta)=2 cos(3x)-D.
All five lengths are positive and <1: cross distances within Q
are <1, while a,b0 follow from 0<x<15, 1<D<sqrt(2).
The gap in angles of CU and CF is x, so
 |U F|^2=1+D^2-2D cos(x)=a^2
using D=cos(x)+sqrt(3)sin(x). Reflecting U to V changes this
squared distance by c*e, giving d^2=a^2+ce. Also
 c-e=2(cos(x)-cos(3x))=2a^2 cos(x).
Hence d>e and c^2-d^2=a^2(2c cos(x)-1)>0 since
2c cos(x)-1=2cos(2x+60)>0. Finally b0>a:
(b0-a)=(D-1)(D+1)-2sin(x); D-1 =
sin(x)(sqrt(3)-tan(x/2)), and sqrt(3)-tan(x/2)>1
on this range, so the expression is positive.

If a<e, then a,e,d,c already give four lengths.
Otherwise use the split at x=10.5 degrees: there a<.365,
e>.406, b0>.687 and c<.668 (directed checks below). Since
a increases and e decreases, e<=a forces x>10.5. Since b0
increases and c decreases, then b0>c>d>e, again four labels.
This removes n=11 and completes the split theorem.

Replay: node research/erdos-132/split-graph-case.mjs.
Exact angle guards use rational enclosures of pi and alternating
Taylor bounds; the count budgets are exact integer checks.
*/
import assert from "node:assert/strict";
const M=10n**21n;
const q=(n,d=1n)=>[n*M/d,(n*M+d-1n)/d];
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-d,b-c];
const mul=([a,b],[c,d])=>{assert(a>=0n&&c>=0n);return [a*c/M,(b*d+M-1n)/M];};
const lt=(a,b)=>a[1]<b[0];
const pi=[q(3141592653589793238n,10n**18n)[0],q(3141592653589793239n,10n**18n)[1]];
const angle=(n,d)=>mul(pi,q(BigInt(n),BigInt(d)));
function sincos(x, parity){
 let term=parity?x:q(1n),sum=term,bound;
 const y=mul(x,x);
 for(let j=1;j<=9;j++){
  let i=2*j+parity;
  term=mul(mul(term,y),q(1n,BigInt(i*(i-1))));
  sum=j%2?sub(sum,term):add(sum,term);
  if(j===8)bound=sum[1];
 }
 return [sum[0],bound];
}
const a=mul(q(2n),sincos(angle(7,120),1)),D=mul(q(2n),sincos(angle(9,40),1));
const e=mul(mul(q(2n),D),sincos(angle(9,20),0)),b=sub(mul(D,D),q(1n));
const c=mul(q(2n),sincos(angle(13,120),1));
assert(lt(a,q(365n,1000n))&&lt(q(406n,1000n),e)&&lt(q(687n,1000n),b)&&lt(c,q(668n,1000n)));
let tested=0;
for(let n=11;n<=20000;n++)for(let k=1;k<=2;k++){
 const b=Math.floor((n*(n-1)/2-1-k)/(n+1)),y=n-3-k;
 assert(b===Math.floor(n/2)-(n%2?1:2));
 assert(Math.floor(y/2)>=b-1);
 assert(y>=7||n===11&&k===2);
 tested++;
}
console.log(tested+" integer budgets and four exact angular guards passed");
