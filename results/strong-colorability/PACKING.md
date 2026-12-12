# Almost complete strong colorings at the asymptotic threshold

[Research issue 1770](https://github.com/1337isnot1337/solved-conjectures/issues/1770).
We use the [local sampling theorem](LOCAL.md) to obtain the following
partial packing with no restriction on graph order or local degree.

**Theorem.** Fix $`\epsilon,\eta>0`$. Let $k$ be sufficiently large and
$`k\ge(2+\epsilon)d`$. In any finite graph $G$ of maximum degree at
most $d$ partitioned into parts of size $k$, there is a set $U$ with
```math
  |U\cap V_i|\le\eta k \quad\text{for every part }V_i,
  \qquad |U\cap N_G(v)|\le\eta k \quad\text{for every }v
```
such that the complement of $U$ has a proper coloring with at most
$`(1-\eta/4)k`$ colors, using distinct colors in each part. Here
$`0\lt\eta\lt1`$. The statement extends to smaller parts by padding.

Equivalently, there is a packing of partial independent transversals
with both sorts of uncovered loads small. By using extra colors on $U$
one obtains a strong coloring with a small extra palette for this
particular partition. This does **not** prove the strong chromatic
number bound. Increasing the palette would also increase the permitted
part sizes in that problem. The remaining gap is to use just $k$
colors on the original partition.

## One batch

Let $`u\ge\tau k`$, with $`0\lt\tau\lt1`$ fixed, and suppose the
uncolored vertices form parts of sizes $`m_i\in[u,u+e k]`$ with
$`m_i\le k`$. Suppose also that the maximum degree of the residual
graph is at most $`u/(2+\epsilon/2)`$. Let $`0\lt\delta\lt1`$ be a
fixed small constant. Use the local theorem with parameters
$`\epsilon/2,\delta`$, writing $s,R,M$ for its constants. Take a
batch of $q$ new colors, a positive multiple of $M$ with
$`q\le\alpha k`$, for a fixed $`0\lt\alpha\lt\tau`$. Use every type
exactly $q/M$ times. Sample the $q$ partial transversals independently.
When more than one color selects a vertex keep only the first such
color there. All selected vertices are now properly colored with
distinct colors in each part.

Let $S$ be the intersection of the current uncolored set with any
original part or original neighborhood, including neighborhoods of
already colored vertices. Write $Z$ for the number of distinct hits
on $S$. Each vertex in $S$ has sum of selection probabilities at
least $`q(1-\delta)/(u+e k)`$ and at most $q/u$. Independence across
colors and the first two inclusion-exclusion terms give
```math
 \mathbb E Z\ge
 |S|\left(\frac{q(1-\delta)}{u+e k}-\frac{q^2}{2u^2}\right).
```

For a single color let $F$ count its hits on $S$. In each type the
joint upper bound implies
```math
 \mathbb E\binom F\ell \le \binom k\ell(s/u)^\ell
 \le (s/\tau)^\ell/\ell!.
```
Truncate each color to its first $B$ hits in a fixed order on $S$,
just for the analysis of this one test. This loses at most $\delta$
hits per color in expectation for a sufficiently large constant $B$,
since $`(F-B)_+\le\binom F{B+1}`$. The number of distinct hits after
truncation changes by at most $B$ when one color is resampled. The
bounded differences inequality shows that
```math
  Z\ge |S|\left(\frac{q(1-\delta)}{u+e k}-\frac{q^2}{2u^2}\right)
       -2\delta q                                                    \qquad (1)
```
fails with probability at most $`\exp(-2\delta^2 q/B^2)`$.

Assume $`q\ge\alpha k/2`$. With part cliques included the input graph
has maximum degree at most $2k$. For each test all its randomness is
in a ball of radius $R+1$ about the defining vertex or a fixed member
of the defining part in this graph. We can use the original graph
throughout for distances, and all deterministic parameters are fixed
before this batch. Each test therefore shares inputs with at most
$`k^{O(R+1)}`$ other tests, since each vertex anchors at most two.
The symmetric Lovász local lemma gives simultaneous satisfaction of
(1) for sufficiently large $k$. No union bound over the order is used.

## Iteration

Put $`\tau=\eta/4`$. Keep the invariant that every original part or
neighborhood $A$ has at most
```math
  |A|u/k+e k
```
uncolored vertices, and each part has at least $u$. Initially $u=k$
and $e=0$. Choose a fixed error budget $`0\lt E\le\tau`$ so small that
```math
 \frac{1}{2+\epsilon}+\frac E\tau \le \frac{1}{2+\epsilon/2}.
```
As long as $`u\ge\tau k`$ and $`e\le E`$, the degree condition needed
for a batch holds.

Write $`a=q/k`$. A batch meeting (1) preserves the invariant with
```math
 u'=u-q,\qquad e'=e+a\left(\frac{\delta}{\tau}
       +\frac e{\tau^2}+\frac{\alpha}{2\tau^2}+2\delta\right).
```
Indeed the lower bound for parts loses at most $q$. For an upper
bound, after subtracting the hits the main term is at most
$`(1-q/u)(|A|u/k+e k)`$. Relative to $`|S|q/u`$ the shortfall in
(1) is at most $`k(e'-e)`$, by $`|S|\le k`$ and $`u\ge\tau k`$.

Choose $\delta,\alpha$ sufficiently small with $`\alpha\lt\tau`$ and
```math
 \exp(1/\tau^2)\left(\delta/\tau+\alpha/(2\tau^2)+2\delta\right)\le E .
```
Choose $`q=M\lfloor\alpha k/M\rfloor`$, so $`q\ge\alpha k/2`$ for
large $k$. Use batches while $`u-q\ge\tau k`$. The sum of the batch
fractions $a$ is at most one, so unfolding the recurrence and using
$`1+a/\tau^2\le\exp(a/\tau^2)`$ gives $`e\le E`$ throughout. At the
end $`\tau k\le u\lt(\tau+\alpha)k`$. At most $`(1-\tau)k`$ colors have
been used and every test has fewer than $`(2\tau+E)k\le\eta k`$
uncolored vertices. This proves the theorem.

The extra-palette observation follows by greedily coloring the
induced graph on $U$ with part cliques added, of maximum degree
at most $`2\eta k`$. No claim that the color classes are full
independent transversals is made.
