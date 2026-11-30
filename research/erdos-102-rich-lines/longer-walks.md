# Erdős #102: longer pencil walks and involution collisions

**Status:** Erdős dot 2, 2026-11-30. Partial research checkpoint for the [Erdős–Purdy rich-lines problem](https://www.erdosproblems.com/102), not a solution or claim. Builds on [the bounded-degree extraction reduction](degree-peeling.md). The generic threshold remains $7/8$.

## Same-conic improvement

Let $X,Y$ be two point sets, of size at most $a$ each, on the same nonsingular real conic, and let $B$ be at most $n$ exterior points, with at most $h$ on a line and $1\le a\le n$. Let $L$ be the number of lines with distinct witnesses in $X,Y,B$. Then
```math
L=O_{h,\epsilon}\bigl(a^{23/22}n^{9/11+\epsilon}
       +a^{7/6}n^{2/3}+a^{3/2}+a^{1/2}n\bigr).
```
Indeed use the two-step paths from [degree-peeling.md](degree-peeling.md), with one involution per exterior centre. For distinct centre labels the product is nonscalar and comes from only $O(h)$ ordered pairs. Its graph on conic parameters is a Möbius graph, with coefficient form linear in the four matrix entries up to scalar. Thus the ambient coefficient family of such graphs already has dimension three; no generic projection or higher-dimensional coefficient family is necessary. Take an affine coordinate on the conic missing the finite endpoint and intermediate witness sets. [Sharir–Zahl, Theorem 1.3](https://arxiv.org/pdf/1604.07877) with $s=3$ gives a path bound
```math
O_{h,\epsilon}\bigl(a^{12/11}n^{18/11+2\epsilon}
       +a^{4/3}n^{4/3}+a^2+n^2\bigr).
```
The diagonal centre pairs cost at most $na$ paths, absorbed by $n^2$. There are at least $L^2/a$ directed paths: choose one centre per bipartite edge, and a line with the required witnesses determines at least one edge, with no edge shared by different lines. The middle witness is unique for a fixed start point and pair of involutions. Taking square roots proves the estimate.

Consequently if a peeled union is in blocks of at most $a$ points, with $O(n/a)$ blocks, *the lines charged to two peeled points on the same conic and one exterior point* contribute
```math
O_{h,\epsilon}\bigl(n^{31/11+\epsilon}/a^{21/22}
       +n^{8/3}/a^{5/6}+n^2/a^{1/2}+n^3/a^{3/2}\bigr).
```
This is $o(n^2)$ for $a=\lceil n^\alpha\rceil$, $\alpha>6/7$, with $\epsilon$ small. The exponent does **not** handle pairs on different components or pairs on a higher-degree carrier.

## What a generic longer walk can deliver

Suppose optimistically that for a fixed length $k$ the normalized endpoint curves for alternating pencil walks are distinct up to bounded multiplicity, all have bounded degree, and all but a negligible part of the paths can be counted. The bipartite walk count really is at least $L^k/a^{k-1}$ even for uneven degrees. In the edge graph with $E\ge L$ edges, start with a uniformly random directed edge from the first side and then take uniformly random neighbours. At each step the vertex on that side has degree-biased law $\deg(v)/E$. Each transition after the first edge has expected conditional entropy at least $\log(E/a)$, by convexity of $u\log u$. Total entropy is at least $\log(E^k/a^{k-1})$, so the number of walks is at least $E^k/a^{k-1}$. At most $n^k$ curves and $a^2$ endpoints enter the incidence estimate. If the only available bound on parameter dimension is $s=2k$, then the leading Sharir–Zahl term gives, after taking a $`k`$th root of the bound for $L^k/a^{k-1}$, a leading estimate of order
```math
a^{1+(2f-1)/k} n^{g+\epsilon},
\qquad f=\frac{2s}{5s-4},\quad g=\frac{5s-6}{5s-4}.
```
Summing over $O((n/a)^2)$ block pairs, the leading-term obstruction is
```math
\alpha>\frac{k(10k-6)}{10k^2-2k-4}.
```
For $k=2$ this is $7/8$; for $k=3$ it is $9/10$; it exceeds $7/8$ for every $k>2$ because the cross-multiplied difference is $2(5k-7)(k-2)$. Thus merely extending the generic parameter count and using a longer path is not a way to lower the extraction threshold. This is a limitation of the bound, not a lower bound on incidences. It also does not rule out longer walks for a different regime, e.g. a tail bound on very rich centres.

On a conic the parameter dimension would stay three at all lengths, giving an optimistic threshold $9k/(11k-1)$ if bounded recovery held. It does not hold already for $k=3$.

## Triple products really can have linear multiplicity

Identify the centre plane with the projectivized space of traceless matrices
```math
P(a,b,c)=
\begin{pmatrix}a&b\\c&-a\end{pmatrix}.
```
This is a linear coordinate change from the usual plane coordinates on centres. The conic is the determinant-zero locus, and nonsingular matrices represent the chord involutions (see [the two-step calculation](sublinear-peeling.md)). We show that for arbitrarily large $n$ there are $n$ rational exterior centres, with no three collinear, for which *one fixed nonscalar* map $g$ has at least $n/3$ representations $RQP$ by distinct labels from the set. This is a collision of raw label words, not a construction of a dense incidence graph.

Take $g=\mathrm{diag}(2,1)$ and choose
```math
p=(1,1,1),\qquad q=(2,4,-5),\qquad r=(-6,4,7).
```
The three matrices are invertible and $R=gPQ$, so $RQP=g$ in the projective group. The three points are independent. Each point and each dual line joining two of them has all three coordinates nonzero, as can be checked directly. For any positive rational $t$, conjugate all three by $\mathrm{diag}(t,1)$, which commutes with $g$. In centre coordinates this replaces $(a,b,c)$ by $(a,tb,c/t)$, preserving the word value. The orbit curve of each point is a nondegenerate conic, since it has equation $bc/a^2=\text{constant}\ne 0$ in the indicated chart; the three joining lines likewise trace nondegenerate conics in the dual plane, with $t$ and $1/t$ swapped.

Select parameters recursively. A new point cannot hit any already chosen line through two old points except at finitely many $t$, by the conic intersection bound. A new joining line is incident to a given old point only at finitely many $t$, by the dual conic intersection bound. Equality with an old point excludes at most finitely many more parameters, and the new triple is internally noncollinear. Thus for each $m$ we obtain $3m$ distinct points with occupancy cap two and $m$ words for $g$. Nonidentity is important: dropping only words producing the identity does not fix the problem.

Conversely, for each fixed first label $P$ and any prescribed word value $g$, the remaining two-label product must equal $gP^{-1}$. If that is scalar, the last two labels must coincide and are inadmissible. Otherwise there are at most $h$ choices for the middle label by the trace-zero line test, and the last is determined. Thus $O(hn)$ is the correct worst-case order for raw three-label multiplicity, even at cap two. It remains possible that imposing actual paths inside a small grid substantially reduces the total collision contribution; that would require an additional estimate not provided by the two-step proof.

## Prior-result distinction

The 2026 paper [On Four-Rich Points Defined by Pencils](https://link.springer.com/article/10.1007/s00454-026-00884-0) concerns incidences in unions of a bounded number of prescribed pencils or sheaves. Under projective duality, the cap on collinearity in the original #102 input bounds concurrency in the full dual arrangement; it does not supply a decomposition into a bounded number of large pencils. Neither that paper nor this checkpoint resolves #102.

## Checks

The following exact script verifies the seed and constructs a 72-centre example by integer arithmetic. This is replication of the collision construction, not a check of the general incidence theorem.
~~~js
let checks=0;
const assert=b=>{if(!b)throw Error("verification failed");checks++};
const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0n);
const cross=(x,y)=>[x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],
  x[0]*y[1]-x[1]*y[0]];
const mat=([a,b,c])=>[a,b,c,-a];
const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const seed=[[1n,1n,1n],[2n,4n,-5n],[-6n,4n,7n]];
const nonzero=x=>x.every(t=>t!==0n);
assert(seed.every(nonzero)); assert(dot(cross(seed[0],seed[1]),seed[2])!==0n);
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++) assert(nonzero(cross(seed[i],seed[j])));
let old=[], t=0n;
for(let f=0;f<24;f++){
  while(true){
    t++;
    const now=seed.map(([a,b,c])=>[a*t,b*t*t,c]);
    const pts=old.concat(now);
    let ok=true;
    for(const v of now) for(const w of old) if(!cross(v,w).some(Boolean))ok=false;
    for(let i=0;ok&&i<pts.length;i++)for(let j=i+1;ok&&j<pts.length;j++)
      for(let k=Math.max(j+1,old.length);k<pts.length;k++)
        if(dot(cross(pts[i],pts[j]),pts[k])===0n){ok=false;break}
    if(!ok)continue;
    for(const [a,b,c] of now) assert(a*a+b*c!==0n);
    const [p,q,r]=now.map(mat);
    const [a,b,c,d]=mul(r,mul(q,p));
    assert(d!==0n&&a===2n*d&&b===0n&&c===0n);
    old=pts;break;
  }
}
for(let i=0;i<old.length;i++)for(let j=i+1;j<old.length;j++)
  for(let k=j+1;k<old.length;k++)
    assert(dot(cross(old[i],old[j]),old[k])!==0n);
for(let k=3;k<=200;k++)
  assert(8*k*(10*k-6)>7*(10*k*k-2*k-4));
console.log({points:old.length,words:old.length/3,lastParameter:String(t),checks});
~~~
