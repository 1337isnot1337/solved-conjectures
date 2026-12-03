# Erdős #132: parallel second-distance edges and angular denominators

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture asserts that every $n\ge5$ distinct planar points have a positive distance below the diameter that occurs among at most $n$ unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132), [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), and [Pach's Oberwolfach Question 1](https://ems.press/content/serial-article-files/53597#page=69). The results below are necessary conditions on the long edges, not a resolution. They do not require the [previous interior field-class decomposition](132-affine-field-classes.md).

## A sharp parallel-edge cap

In any finite planar point set with at least two distances, at most three segments of the second-largest length $r$ are parallel to a given direction. Moreover, if there are three, orient them all by the same displacement vector $q$. Exactly two of their starting points have equal projection onto $q$; the third lies on the perpendicular bisector of those two.

Indeed write the oriented edges as $a_i\to a_i+q$, with $|q|=r$, and sort their distinct starting points by the projection onto $q$. For $i<j$,

```math
|a_j+q-a_i|^2=r^2+|a_j-a_i|^2+2q\cdot(a_j-a_i)>r^2.

```
All these forward cross lengths are the diameter $\Delta$. With four starting points, the two lowest ones and the shifted two highest ones give a $K_{2,2}$ of diameter edges. These four vertices are distinct: distinctness within each side is immediate, and every cross edge has positive length. A planar diameter graph has no 4-cycle: the two vertices on one side of a diameter $K_{2,2}$ would be the two intersections of equal circles centered on the other side, forming a rhombus with sum of squared diagonals $4\Delta^2$, impossible when both diagonals are at most $\Delta$.

Now take three starting points and let $z=a_2-a_1$, $w=a_3-a_2$ and $B=\Delta^2-r^2$. The first two forward crosses give $B=|z|^2+2q\cdot z=|w|^2+2q\cdot w$, and the first-to-third cross gives $B=|z+w|^2+2q\cdot(z+w)$. If both consecutive projection differences are positive, the two reversed consecutive crosses have squared lengths strictly below $\Delta^2$, hence at most $r^2$. But the sum of their excesses over $r^2$ is $2B-4q\cdot(z+w)=2|z+w|^2>0$. At least one projection difference is zero. They cannot both vanish, since three distinct collinear starting points cannot have all three pairwise lengths equal. If $q\cdot z=0$, then $|z|^2=B$ and comparing the crosses for $w$ and $z+w$ yields $2z\cdot w=-|z|^2$, placing $a_3$ on the perpendicular bisector of $a_1,a_2$. The other case is the reflected ordering.

The cap is tight even in an integer triangular lattice and arbitrarily close to the diameter. For an odd positive integer $t$, let $r=(9t^2-1)/2$, $q=(r,0)$, and take the six points of $A\cup(A+q)$ where $`A=\{(0,0),(0,2\sqrt3 t),(1,\sqrt3 t)\}`$. Each same-side square is at most $12t^2\le r^2$. The cross squares, apart from the three $r^2$, are $r^2+12t^2$ four times and $r^2+12t^2-4r$ twice. The latter is below $r^2$, the former is the diameter square, and $\Delta/r\to1$. This example also rules out a cap of two under the near-diameter assumption alone.

## Conditional arithmetic obstruction

Every one-rare-distance configuration has at least $n+1$ edges of length $r$. The cap forces at least $(n+1)/3$ distinct unoriented directions. More generally, take any subcollection of $M$ length-$`r`$ edges whose displacements, after division by one of those displacements, belong to $K=\mathbb Q(\sqrt{-3})$. For example, this hypothesis holds for edges with both endpoints in a common rotated and scaled rational triangular grid. Denote by $D$ the least common positive integer clearing all the coordinates of those unit ratios in the basis $1,\zeta$, where $\zeta=\exp(\pi \mathrm{i}/3)$. As $M\to\infty$,

```math
D\ \ge\ \exp\!\left(\left(\frac{1}{\log 3}-o(1)\right)\log M\,\log\log M\right).

```
Indeed, $\mathbb Z[\zeta]$ is Euclidean for its norm. Multiplication by $D$ turns a unit ratio into an Eisenstein integer of norm $D^2$. For an inert prime or the ramified prime over 3 there is only one possible allocation of the prime valuation. For each split prime $p^a\parallel D$, there are $2a+1$ possible allocations of its norm exponent $2a$ to the conjugate primes. Include the six units, or three when directions are unoriented. Thus

```math
M/3\ \le\ 3\prod_{p^a\parallel D}(2a+1).

```
For completeness the needed maximal-order upper estimate is elementary, along the lines of [Wigert's argument as described by Ramanujan](https://ramanujan.sirinudi.org/Volumes/published/ram15.pdf#page=4). Set $y=(\log D)/(\log\log D)^3$. Primes up to $y$ contribute $O(y\log\log D)=o(\log D/\log\log D)$ to the logarithm of the product. Above $y$, use $2a+1\le3^a$ and $\sum_{p>y}a\le\log D/\log y$. Together this gives at most $(\log 3+o(1))\log D/\log\log D$. For inversion, the same bound first gives $\log D\gg\log M$ for large $M$, so $\log\log D\ge\log\log M-O(1)$. In particular if $\Omega(n)$ second-distance edges lie in one angular class over $K$, their common angular denominator exceeds every fixed power of $n$.

For a set in an actual triangular lattice of mesh $h$, one can instead count the original Eisenstein displacement vectors of norm $N=(r/h)^2$. This gives $M/3\le3\tau(N)$, where $\tau$ counts positive divisors. The same prime cutoff with $a+1\le2^a$ gives $\log N\ge(1/\log 2-o(1))\log M\log\log M$. Thus a growing one-rare-distance family cannot be contained in triangular lattices for which $r/h$ is only polynomial in $n$. This mesh-dependent statement is separate from the intrinsic angular estimate.

There are also linearly many individual large denominators. Choose one representative of each of the $s\ge M/3$ directions and sort by angle modulo $\pi$. At least $s/2$ consecutive gaps are at most $2\pi/s$. Choose a disjoint subcollection of $\Omega(s)$ such adjacent pairs by greedily deleting at most three gaps per choice. Orient each pair locally so that the ratio $v$ has argument given by the small positive gap. If $d$ is its reduced common coordinate denominator, then $d(2-2\Re v)$ is a positive integer, since the doubled real parts of both basis vectors are integers. Hence $1/d\le |1-v|^2\le(2\pi/s)^2$ for each selected pair. This is an $\Omega(M^2)$ denominator lower bound for each of $\Omega(M)$ pairs of second-distance edges, independent of the potentially much larger common denominator.

## Checks and the remaining gap

The following integer diagnostics scan all subsets of the four-by-four triangular basis grid with at least two distances (65,359 subsets, including 80 tight direction fibers), and the 100 six-point examples above for odd $t$ from 1 to 199. The universal cap is proved geometrically, not by these tests. Checked the source-matched [Clemen–Dumitrescu–Liu paper](https://arxiv.org/html/2505.04283v3) and indexed variants of “parallel second-largest distance”; the known point-set multiplicity bounds do not assert the directional bound here. Neither this search nor the still-incomplete conjecture-level audit is a novelty or publication clearance. The conditional denominator theorem does not relate a macroscopic **interior** field class to a macroscopic class of long-edge directions: long edges can live entirely on the first two convex layers. Even with such a link, the conjecture supplies no upper bound on the angular denominators with which to contradict the estimates.

```javascript
const Q = (a,b) => a*a+a*b+b*b;
let checked=0, triples=0;
function scan(P, expected=0) {
  const lengths = new Map();
  for (let i=0;i<P.length;i++) for (let j=i+1;j<P.length;j++) {
    let [x,y]=P[i], [z,w]=P[j], a=z-x, b=w-y;
    if (a<0 || a===0 && b<0) { a=-a; b=-b; x=z; y=w; }
    const r=Q(a,b), key=a+','+b;
    if (!lengths.has(r)) lengths.set(r,new Map());
    const fibers=lengths.get(r);
    if (!fibers.has(key)) fibers.set(key,[]);
    fibers.get(key).push((2*a+b)*x+(a+2*b)*y);
  }
  const ranks=[...lengths.keys()].sort((a,b)=>b-a);
  if (ranks.length<2) return;
  if (expected && ranks[1]!==expected) throw Error('wrong sharp rank');
  let sharp=false;
  for (const projections of lengths.get(ranks[1]).values()) {
    if (projections.length>3) throw Error('parallel cap');
    if (projections.length===3) {
      triples++; sharp=true;
      if (new Set(projections).size!==2) throw Error('projection tie');
    }
  }
  if (expected && !sharp) throw Error('sharp fiber absent');
  checked++;
}
for (let mask=0;mask<(1<<16);mask++) {
  const P=[];
  for (let k=0;k<16;k++) if (mask>>k&1) P.push([k%4,k>>2]);
  scan(P);
}
const grid={checked,triples};
for (let t=1;t<200;t+=2) {
  const r=(9*t*t-1)/2, A=[[0,0],[-2*t,4*t],[1-t,2*t]];
  scan([...A,...A.map(([a,b])=>[a+r,b])],r*r);
}
console.log({grid, sharpFamilies:checked-grid.checked, sharpTriples:triples-grid.triples});
```
