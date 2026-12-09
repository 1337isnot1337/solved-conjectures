# Erdős #124: noncoalescing omission trees force superlogarithmic growth

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This is a real-scale counting result, not just a modular
condition or a statement about fixed individual bands.

Assume the hypotheses of the
[rigid packet theorem](https://github.com/1337isnot1337/solved-conjectures/commit/ea3642fa4838b41091a2797b03f3cde569f82c2f)
for any packet size $l\ge3$. If the omission set $H$
of a fixed tail is infinite, then
```math
 \lim_{X\to\infty} \frac{|H\cap[1,X]|}{\log X}=+\infty .
```
This rules out a merely logarithmic number of omissions
in that scope. It gives neither positive additive density
nor a fixed power improvement over $\log X$.

## 1. Preserve common signs, and track the first split

Use one fixed small packet shape and fixed good-anchor
parameters. Good anchor indices have positive lower
natural density by the near/far estimates. At a good
cluster with minimum $y$, every omitted $N\ge3y$ has
$l$ distinct children below $y$ in the common interval
$[c_D\delta y,y)$, where the fixed depth $\delta>0$
does not change between clusters. More precisely each
child takes the form
```math
  h=\sigma (N-M)+(1-\sigma)S/2,\qquad \sigma\in\{1,-1\},
```
where $S$ is the low prefix total, and $M$ is a high
subset sum. For one parent $N$ all $l$ outputs have the
**same** sign, and their high masks differ only in which
one of the $l$ packet labels they use.
All labels in a mask have value at least $y$ and at
most $N$, since the low remainder before folding is
nonnegative. This is true also in the shifted frame.

Take a finite group of $k$ good anchors in descending
scale order, each successive scale at most a sufficiently
small fixed multiple of its predecessor, and with
overall scale ratio bounded by a constant depending on
$k$. The spacing ensures every child of one level is
at least three times the next scale. Start from any
omission beyond three times the first scale. At each
generation, group the current nodes by the sign of
their chosen children, keep a majority sign, and
expand all retained nodes to their $l$ children.
Then the sign is uniform at each generation, even
though the particular high masks can differ.

Two retained paths that first split at level $i$
initially differ, up to sign, by $u_j-u_{j'}$ for
two packet labels in distinct classes of that cluster.
If their later endpoints coincide, subtract the
successive affine formulas. The low totals cancel
because signs are uniform at each generation.
Telescoping gives a signed zero sum consisting of
$\pm(u_j-u_{j'})$ plus one signed difference of
high masks at each later level. The labels at all
later levels lie below the minimum $y_i$ of the
first-split cluster. Moreover the labels of different
levels are disjoint: a mask at level $t$ uses values
in $[y_t,y_{t-1})$ since its input was a child of
the preceding level. Thus after canceling shared
physical labels every remaining coefficient is
$1$ or $-1$ without multiplicity reuse. The total
number of terms is bounded in terms of the family,
$k$, and the fixed overall scale ratio.

For any fixed bound on the number of terms, at all
sufficiently late scales a zero relation of this kind
splits into single-class zero relations. Otherwise a
minimal zero block mixes two independent classes.
The [Evertse–Schlickewei–Schmidt theorem](https://annals.math.princeton.edu/2002/155-3/p04)
gives finitely many projective tuples for that block,
by dividing by one term and using its nondegenerate
unit equation. A fixed projective ratio from two
independent bases fixes their exponents. Since every
power in the relation tends to infinity with the
smallest anchor scale, all such mixed blocks are
excluded eventually. Finite choice of bases, signs,
and bounded block size suffices; no effective bound
on the onset is assumed.

But in the class $A$ of one of the first-split packet
labels, say $u_j$, the sum of **all** labels strictly
below $y_i$ is less than $W_Au_j<u_j$,
where $W_A=\sum_{b\in A}1/(b-1)<1$. Indeed the
cluster powers from the same class coincide with
$u_j$ at sufficiently close phases, and the sum
of the lower powers on each of those rays is less
than $u_j/(b-1)$. The other first-split label is
in a different class. Therefore the signed zero
relation cannot cancel in class $A$. This proves
noncoalescence, not just that each individual parent
has distinct children.

It follows that each generation multiplies the
node count by at least $l/2$, and after $k$ levels
there are at least $(l/2)^k$ distinct omissions in
the final anchor's interval.

## 2. Pack many finite-depth trees at disjoint scales

Greedily thin the positively dense good-anchor indices
by a fixed spacing $B$ in exponent time. Take $B$
large enough both for successive parent-to-child
scale separation and for disjoint final intervals
$[c_D\delta y,y)$ at two different retained anchors.
The thinned indices still have fixed positive lower
density $\rho>0$.

For fixed $k$, partition their increasing order into
disjoint groups of exactly $k$ (ignoring any final
remainder). Among the groups with indices at most $T$,
all but at most $T/(Ak)$ have span at most $Ak$:
the sum of their spans is at most $T$. Here take
$A>4/\rho$ once, independent of $k$. Consequently
for large $T$ there are at least $\rho T/(4k)$
groups of span at most $Ak$. Reverse each such
group to get one tree, whose overall scale ratio
is at most $d^{Ak}$. For fixed $k$ discard the
finitely many early groups before the noncoalescence
argument applies. If omissions are infinite the
required initial root exists for each remaining
group, with no upper bound on its size required.

The terminal intervals of the groups are disjoint.
Taking $T=\lfloor\log_d X\rfloor$, we get
```math
 \liminf_{X\to\infty}\frac{|H\cap[1,X]|}{\log X}
 \ \ge\ \frac{\rho}{4\log d}\,\frac{(l/2)^k}{k}
```
for every fixed $k$. The fixed shape and $\rho$ do
not depend on $k$. Let $k\to\infty$ to prove the claim.
The ESS onset can depend arbitrarily strongly on $k$;
this proof does not justify choosing $k$ proportional
to $\log X$ or any stated growing function of $X$.
For two-child packets the majority-sign step gives
no exponential amplification.

## Exact replay

The diagnostic checks 842,320 affine class-vector
children in synthetic trees, up to 10,260 leaves.
It varies the signs and common masks and checks
first-split noncoalescence in separated levels.
It does not test the analytic phase or $S$-unit
inputs or assert that real omissions exist.

~~~js
let checks=0,maxLeaves=0;
for(let trial=0;trial<400;trial++){
 const l=3+trial%3, depth=3+trial%6;
 let roots=[Array(l).fill(0n)], seed=trial+1;
 function bit(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31;}
 for(let t=0;t<depth;t++){
  const v=10n**BigInt(depth-t), groups=[[],[]];
  for(const A of roots)groups[bit()].push(A);
  const q=groups[0].length>=groups[1].length?0:1, sign=q===0?1n:-1n;
  const S=new Set(), children=[];
  for(const A of groups[q]){
   const Z=A.map(()=>BigInt(bit())*2n*v);
   for(let j=0;j<l;j++){
    const H=A.map((x,i)=>sign*(x-Z[i]-(i===j?v:0n)));
    const key=H.join(",");
    if(S.has(key))throw Error("class-vector collision");
    S.add(key);children.push(H);checks++;
   }
  }
  if(children.length<l*Math.ceil(roots.length/2))throw Error("lost branch");
  roots=children;
 }
 maxLeaves=Math.max(maxLeaves,roots.length);
}
return {checks,maxLeaves};
~~~
