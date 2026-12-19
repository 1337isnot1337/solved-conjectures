# Erdős #124: double coverage lowers the surplus-two phase dimension

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This removes the three-class minimum face required by the
[previous surplus-two criterion](https://github.com/1337isnot1337/solved-conjectures/commit/6820dba09cf1774a1e6114e9a529fccc800ce2f3).

**Result.** Let a critical admissible family have at least
four multiplicative classes, $F_0(n)\ge2$ for all aligned
integer cuts $n>1$, and just one cut with $F_0(n)=2$.
For every fixed tail, if its omissions are infinite they
obey the [quantitative binary-tree bound](https://github.com/1337isnot1337/solved-conjectures/commit/996a44298bff6f1034c0e413eb0114ef71c48741):
```math
 |H\cap[1,X]|\ge c\log X
 \exp\!\left(c'\left(
       \frac{\log\log X}{\log\log\log X}\right)^{1/5}\right)
```
for all sufficiently large $X$. In particular this applies
to $(3,5,7,13)$ by the previous exact modular certificate:
**no conjectural reciprocal-log independence is needed**.
This asserts a counting restriction, not completeness
even for that family.

The proof also works with multiple tight cuts if some
two-class minimum face satisfies all their strict tests.

## 1. Two-cover an interval using all three label choices

Let the intact low prefix have weight $S$, and choose
a real endpoint margin $m>0$. Set $P=S-2m$. Withhold
three distinct labels of values $u<v$ and $w$, assuming
$u,v\le P$ and $0<w\le v+P$. A high mask $z$ in the
other labels gives $r=N-z$. An optional subset of the
three labels of weight $a$ produces a raw low remainder
$r-a$ of margin at least $m$ exactly when
$r-m\in[a,a+P]$.

The four optional sums $`A=\{0,u,v,u+v\}`$ give double
coverage on $[u,v+P]$. Indeed before $P$ use the
intervals starting at $0,u$; between $P$ and $u+v$
use those starting at $u,v$; after $u+v$ use those
starting at $v,u+v$. When $P>u+v$, the first and
last regimes overlap and the middle one is unnecessary.
The sums $A+w$ similarly double-cover $[u+w,v+P+w]$.

If these two double-covered intervals have a gap,
every point in that gap still belongs to both
$[u+v,u+v+P]$ and $[w,w+P]$: this follows from
$u\le P$ and $w\le v+P$. Thus the whole
$[u,v+P+w]$ is double-covered. In the application
all three labels are distinct, lie close to the same
scale $y$, and are from distinct classes, so their
eight optional sums are distinct (different sizes are
separated; within a size equality would force equal
labels). One obtains two distinct raw remainders
with high masks differing only in which subset of
these three class labels is used. The bridge $w$ need
not be near the lower pair or even below $S$.

## 2. Only two classes must be near the minimum

Use the phase displacement with two classes on the
minimum face. Perturb to make their two powers $u<v$
distinct and sufficiently close to the bottom, and
choose $w$ from a third class, possibly at the top.
The low prefix weight is $S=\sum_b w_b x_b-C_s$
where $x_b$ are the cluster powers, $w_b=1/(b-1)$,
and $C_s$ is the tail cost. Since another class is
strictly above the minimum, for fixed shape depth
$\delta$ and small $a_0>0$ take $m=a_0\delta y$ so
$S-2m>v$. Also $w\le v+S-2m$ by closeness of the
full cluster. The least cluster label is $y$;
it need not equal $u$.

The double-covered interval for $r$ has length
$G=S+w+(v-u)-2m$. With the three labels deleted,
each high prefix deficit after the cluster is
$S+C_s+u+v+w-F(x)$. Bounding it by $G$ is equivalent
to $F(x)\ge2u+2m+C_s$. In the initial cluster the
trivial deficit bound by the coin value suffices
since $G\sim 2y$. Beyond it, the same finite derivative
test as in the [surplus-two proof](https://github.com/1337isnot1337/solved-conjectures/commit/6820dba09cf1774a1e6114e9a529fccc800ce2f3)
guarantees this inequality: at each tight cut test
```math
 \sum_b w_b p_b(n) U_b -nU_{c(n)}-2U_{\min}>0.
```
Here $u/y$ is the perturbed class scale near the
limiting minimum, so the strict inequality survives
the perturbation. The remaining aligned cuts and
the far test are unchanged. Thus positively dense
good anchors have retained high gaps at most $G$.

For any omission $N\ge3y$, choose $z$ so the interval
for $r$ is met. The candidate interval for $z$ has
length $G$ and a positive upper endpoint; if it
crosses zero use the empty mask. The two remainders
fold to genuine omitted values below $y$ with
endpoint margin $m$, and the complemented-band
construction preserves both raw paths. If two
raw paths merge, their first-split mask difference
contains at least one of $u,v,w$. Its class occurs
only once in the split difference, and all later
terms in that class have total weight smaller than
that label. Thus the exact same mixed-block and
bad-anchor bound applies even though the split
difference may now have three terms rather than two.

## 3. One tight cut gives a suitable face in dimension three

With at least four classes, the reciprocal log
frequencies have rational rank at least three by
the [six-exponentials rank argument](https://github.com/1337isnot1337/solved-conjectures/commit/e2ed683).
The convex hull of class functionals modulo the
common direction has dimension at least two.
For the unique tight cut $n$ form the affine point
$Z=(\sum_b w_b p_b(n)P_{[b]}-nP_{c(n)})/2$ as
before. Some supporting facet has $Z$ strictly in
its inward halfspace (else a ray from $Z$ through
an interior point stays in the bounded hull
forever). This facet has at least two distinct
class points and at least one class lies strictly
above the supporting level. Its inward normal
gives the required strict test and the low pair.
A third distinct class label for $w$ is available
without requiring that it lie on the facet.

## Exact replay

The finite diagnostic checks 59,058 target positions,
including 2,289 that need one optional sum from each
frame rather than two from either alone. There are 110
synthetic settings with a genuine gap between the two
double-covered intervals. This tests the interval
algebra, not the analytic phase or $S$-unit estimates.

~~~js
let targets=0,crossFrame=0,wide=0;
for(const u of [100n,101n,103n])for(const v of [105n,108n,112n])
 for(const S of [116n,129n,147n])for(const m of [1n,2n])
  for(const w of [117n,126n,140n,168n]){
   const S1=S-2n*m;
   if(v>S1||w>v+S1)continue;
   const A=[0n,u,v,u+v], B=A.map(x=>x+w);
   if(new Set([...A,...B]).size!==8)throw Error("test labels overlap");
   for(let x=u;x<=v+S1+w;x++){
    const r=x+m;
    function options(K){return K.filter(z=>m<=r-z&&r-z<=S-m);}
    const a=options(A),b=options(B);
    if(a.length+b.length<2)throw Error("double coverage");
    if(a.length<2&&b.length<2)crossFrame++;
    targets++;
   }
   if(w>S1+(v-u))wide++;
  }
return {targets,crossFrame,wide};
~~~
