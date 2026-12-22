# Trifference and the additive energy of projections

[ProofAtlas 378, December 13 edition](https://www.proofatlas.ai/open-problems/#problem-trifference-ternary-perfect-three-hash-exponential-rate) · [Issue 2445](https://github.com/1337isnot1337/solved-conjectures/issues/2445) · [Finite checks](check.py)

**Partial result, 14 December 2026.** Let $C$ be a set of $M$ ternary words of length $n$.
It is trifferent if every three distinct words have a coordinate taking all three values.
Write $T(n)$ for the maximum possible $M$. The objective is to determine
$`R_3=\limsup_{n\to\infty}n^{-1}\log_2 T(n)`$ for unrestricted codes.
[Guruswami and Riazanov](https://arxiv.org/pdf/1805.04151v1) give the perfect hashing
formulation and its interpretation as zero-error list capacity.

The result here improves the signed-triple estimate in Lemma 2 of
[Girardi, Della Fiore, Lami and Dalai](https://zenodo.org/records/25136973/files/Trifferences.pdf)
(GDLL). In their normalization the exponential factor drops from about 2.22548 to
2.18472 or less. More importantly the bound scales linearly with the size of a restricted
code. The proof counts collisions after deleting coordinates, retaining multiplicities.
It does not require a hypothesis about affine dimension.

## Weighted fourth moment

Identify the letters with the three nonzero members of $`\mathbb F_2^2`$, as in GDLL.
Use the sum of the coordinate determinants for the bilinear pairing $[x,v]$ on
$`G=(\mathbb F_2^2)^n`$. Write $|v|$ for the number of nonzero blocks.
For arbitrary complex coefficients $a_x$, put

```math
S(v)=\sum_{x\in C} a_x (-1)^{[x,v]}.
```

**Theorem.** For every trifferent code and $`1/3\le t\le 1`$,

```math
\sum_{v\in G}t^{|v|} |S(v)|^4
\le 9(2+2t)^n \left(\sum_x |a_x|^2\right)^2. \qquad (1)
```

The issue in proving (1) is that the Sidon property of the full code can disappear
upon projection. For example, a projection can collapse many words to one point.
We bound the number of words contributing to any fixed projected sum and then
charge high degrees to projection collisions.

### A graph for each projected sum

Keep coordinates $I$ and let $K$ be the remaining $k$ coordinates. Write $x_I$ for a projection.
For each possible sum $v$ on $I$, join distinct $x,y$ in $C$ when $x_I+y_I=v$.
Write $V_v$ for its nonisolated vertices. Then

```math
|V_v|\le 2^{k+1}. \qquad (2)
```

Indeed, on every coordinate of $I$ where $v$ is nonzero, **all** incident words
use just the two letters other than that block of $v$. At a zero block, the two
ends of any edge agree. Hence for any edge $xy$ and any third member of $V_v$,
a rainbow coordinate must lie in $K$.

For each edge choose one letter on each coordinate of $K$ avoiding both endpoints.
Of the vertices in $V_v$, exactly the endpoints avoid those chosen letters everywhere.
Thus the edge incidence columns occur in the matrix with rows $x\in V_v$ and columns
indexed by strings $b$ of $k$ letters, with entries

```math
\prod_{i\in K}\mathbf{1}_{x_i\ne b_i}.
```

Over $`\mathbb F_2`$ the three-by-three inequality matrix has rank two.
Its $k$-fold tensor power has rank $2^k$, and selecting or repeating rows cannot
increase this. A spanning forest gives independent edge columns by successively
removing leaves. Since every component on $V_v$ has at least two vertices, that forest
has at least $`|V_v|/2`$ edges. This proves (2), also for zero sum and for empty $K$.

### Counting with multiplicities

Write $`A=\sum_x |a_x|^2`$. For each possible projected sum $v$, put

```math
R_v=\sum_{x_I+y_I=v,\ x\ne y}a_x a_y,\qquad
X=\sum_{x_I=y_I,\ x\ne y}|a_x a_y|.
```

All pair counts are ordered. For an endpoint $x$, group its neighbors by their
projections. Each group contributes the sum of their coefficients. For every $x$,

```math
\sum_v\left|\sum_{y\ne x,\ y_I=v+x_I} a_y\right|^2
\le \sum_u\left(\sum_{y_I=u}|a_y|\right)^2=A+X.
```

At a fixed $v$, Cauchy–Schwarz on the at most $2^{k+1}$ incident words
from (2), followed by the preceding estimate, gives

```math
\sum_v |R_v|^2
\le 2^{k+1}\sum_{x\in C}|a_x|^2
\sum_v\left|\sum_{y\ne x,\ y_I=v+x_I}a_y\right|^2
\le 2^{k+1}A(A+X). \qquad (3)
```

Keep each coordinate independently with probability $t$.
For each fixed word $x$, forbid one of the other two letters at random
independently in each coordinate. At most one more word survives, so
$`\sum_{y\ne x}2^{-d(x,y)}\le 1`$ where $d$ is Hamming distance.
This pointwise form of the box argument controls the weighted collisions.
A pair at distance $d$ agrees on $I$ only if all its disagreements lie
in $K$. Thus

```math
\mathbb E_I[4^{|I|}2^k X]
=(2+2t)^n\sum_{x\ne y}|a_x a_y|
\left(\frac{1-t}{1+t}\right)^{d(x,y)}
\le (2+2t)^n A.
```

Indeed $`(1-t)/(1+t)\le 1/2`$, so the inequality follows by replacing
$`|a_x a_y|`$ by $`(|a_x|^2+|a_y|^2)/2`$ and using the row bound.
Since $`\mathbb E_I[4^{|I|}2^k]=(2+2t)^n`$, equation (3) gives
$`\mathbb E_I[4^{|I|}\sum_v|R_v|^2]\le 4(2+2t)^n A^2`$.

To finish, expand the square of the Fourier sum and use Parseval,
first for a fixed projection. The diagonal pairs add $`B=\sum_x a_x^2`$ at zero.

```math
\sum_w t^{|w|}|S(w)|^4
=\mathbb E_I\sum_{\mathrm{supp}(w)\subseteq I}|S(w)^2|^2
=\mathbb E_I 4^{|I|}\sum_v |R_v+\mathbf{1}_{v=0}B|^2 .
```

The square root of the right side is an $`\ell^2`$ norm over the projection
and projected sum. The triangle inequality bounds it by
$`2(2+2t)^{n/2}A+(1+3t)^{n/2}|B|`$. Since $`|B|\le A`$ and
$`1+3t\le 2+2t`$, this proves (1).

### A limitation of the graph estimate

Even with **injective** retained projections and a fixed nonzero projected
sum of weight one, the exponential base two in (2) cannot decrease.
Adapt [Mergen's Theorem 1(4)](https://doi.org/10.5281/zenodo.25173676).
On the $k\ge 1$ deleted coordinates take all binary strings $a$ of weight
$`\lfloor(k-1)/2\rfloor`$. Make two words per string with deleted
parts $a$ and $a+1$, using cyclic shifts of the three symbols.
Give the two words the same retained label identifying $a$, followed by one
retained symbol that distinguishes the shifts. Choose the labels to form
a trifferent code, for instance by allocating one coordinate for each triple
of labels and giving those three distinct values there.

Triples with three different labels are separated on the labels. In a triple
with a repeated label $a$, let $b$ be the other label. If the third word has
shift zero use a coordinate with $`(a_i,b_i)=(1,0)`$. If its shift is one use
$`(a_i,b_i)=(0,1)`$. Both exist by equal weight. The two words per label
give an edge with the same nonzero projected sum, supported at the last
retained symbol. Hence this graph is a matching on
$`2\binom{k}{\lfloor(k-1)/2\rfloor}`$ vertices. This example concerns a
single projection. It leaves open a saving averaged over projections.


## Signed triples

Write $r(x,y,z)$ for the number of rainbow coordinates and $q=3/2$.
For complex coefficients $`|a_x|\le 1`$ and $`|c_{yz}|\le 1`$, we have

```math
\left|\sum_{x,y,z\ {\rm distinct}}
a_x c_{yz}2^{-d(y,z)}(-1)^{r(x,y,z)}\right|
\le 5 M (9/2)^{n/4}. \qquad (4)
```

First, forbidding a uniform letter in every coordinate leaves at most two words,
so $`M\le 2q^n`$. Counting ordered pairs of distinct survivors gives
$`\sum_{y\ne z}2^{-d(y,z)}\le M`$ because the number of such pairs is at most
the number of survivors. The parity identity of GDLL is

```math
r(x,y,z)\equiv [x,y+z]+[y,z]\pmod 2.
```

Indeed, a rainbow contributes three pairwise disagreements, and all other
coordinates contribute zero or two. Extending the sum over $x$ to the two
endpoints costs at most $2M$. For the rest apply Hölder with measure
$`2^{-d(y,z)}`$. A nonzero sum $y+z$ determines its unordered pair by (2)
with $k=0$, and its block weight is $d(y,z)$. Therefore

```math
\begin{aligned}
\sum_{y\ne z} 2^{-d(y,z)} |S(y+z)|
&\le M^{3/4}\left(2\sum_v 2^{-|v|} |S(v)|^4\right)^{1/4}\\ &\le M^{3/4}\left(18\cdot 3^n M^2\right)^{1/4}\\ &\le 36^{1/4} M (9/2)^{n/4}.
\end{aligned}
```

This proves (4). At maximum box size the exponential factor is
$`q(9/2)^{1/4}=2.18471297\ldots`$.
The weight in (1) lets both Hölder factors use the same distance measure.

## What follows for the polynomial method

Take the untilted polynomial of GDLL, equation (36) with their tilt set to zero
and $M>0$. Let $`\eta_{ab}`$ be zero for equal letters, one if $b$ follows $a$
in a fixed three-cycle, and minus one otherwise. Put

```math
P(s)=\frac1M\sum_{x\in C}\sum_{S\subseteq[n]}s^{|S|}
\left(\sum_{y\ne x}2^{-d(x,y)}\prod_{i\in S}\eta_{x_i y_i}\right)^2.
```

Let $D$ be the terms with equal inner words after squaring.
For $`0\le p\le1`$ the improved estimate is

```math
|P(1+2p)-D(1+2p)|
\le 5\left(1+((9/2)^{1/4}-1)p\right)^n. \qquad (5)
```

To see this, independently leave coordinates free with probability $p$ and
otherwise forbid a uniform letter. On the free set $I$ use the signed triple
sum of (4) on projections of survivors with all coefficients one. If at most
two survive the sum is empty. Otherwise the projections are distinct and
trifferent because no forbidden coordinate can be rainbow.
Multiply the sum by $`q^{n-|I|}/M`$ and take expectations. This gives the
difference on the left before taking absolute values. Indeed, for letters
$a,b,c$ of $x,y,z$ the expected local factor, apart from the overall division
by $M$, is respectively $1$, $`(1+p)/2`$, $1/2$, $-p/2$ for all equal,
$`b=c\ne a`$, exactly one of $b,c$ equal to $a$, and all distinct. These are
exactly the four values of

```math
2^{-\mathbf{1}_{a\ne b}-\mathbf{1}_{a\ne c}}
(1+(1+2p)\eta_{ab}\eta_{ac}).
```

Conditionally on $I$ the expected number of survivors is $`M q^{|I|-n}`$.
This cancels the prefactor in (4), leaving the binomial average in (5).

## Distance tilt

The estimate also applies with the distance tilt used in GDLL, equation (36).
Replace each weight $`2^{-d(x,y)}`$ inside the square defining $P$ by

```math
2^{-d(x,y)}\exp\big(h(d(x,y)-n/2)\big),\qquad h\ge0.
```

Denote the resulting polynomials by $P_h,D_h$. Put $E=e^h$ and
$`L=(9/2)^{1/4}`$. Then

```math
|P_h(1+2p)-D_h(1+2p)|
\le 5\left((1-p)E+pL\,\frac{4E-E^{-1}}3\right)^n. \qquad (6)
```

To prove this, apply the same restriction as for (5). The extra weight on a
surviving triple in one coordinate is
$`W(a,b,c)=E^{\mathbf{1}_{a\ne b}+\mathbf{1}_{a\ne c}-1}`$.
Expand this as a sum of products of a function of $a$ with a function of
$(b,c)$. We bound the sum of the products of their respective supremum norms.

* In a restricted coordinate the three letters belong to a two-element set.
  As a function of $a$, the two values are either both one, or $E$ and its
  reciprocal in some order. In the constant and sign basis the suprema of
  the two coefficients are at most $`(E+E^{-1})/2`$ and $`(E-E^{-1})/2`$.
  Their sum is $E$.
* In a free coordinate use the three characters of the cyclic group of order
  three as the basis in $a$. For $b=c$ the three values are a permutation of
  $`(E^{-1},E,E)`$, and the normalized Fourier coefficients have magnitudes
  $`(2E+E^{-1})/3`$ at zero and $`(E-E^{-1})/3`$ elsewhere.
  For $`b\ne c`$ the values are a permutation of $(1,1,E)$, giving
  $`(2+E)/3`$ and $`(E-1)/3`$. Each of the former bounds dominates the
  corresponding latter one, giving a total at most $`(4E-E^{-1})/3`$.

Multiply these expansions over coordinates. Even the restricted letters
are functions of the projected words whenever there are three or more
survivors, by injectivity. Every term now factors between the first word
and the other two. Apply (4) by homogeneity to each term and repeat the
conditional first-moment cancellation from (5). The binomial average gives (6).
This replaces the global $`e^{5hn}`$ tilt cost in GDLL equation (49) by
separate costs for free and restricted coordinates.


**Remaining obstacle.** The bound controls signed cancellation to the right
of one. It does not bound the constant coefficient from below at the optimal
rate or identify an attaining construction. GDLL use a distance tilt and a
second polynomial to compare the constant coefficient with the diagonal.
Their Theorem 2 and its footnote concern the growth rate itself. The smaller
factor in (4) is an estimate for the signed sum only.

## Scope and checks

The argument was written by OpenAI Codex for Cinna Davis's project, batch
`afeee1e96e` worker 1. The proof uses the GDLL binary embedding, box estimates,
parity identity and polynomial. [Mergen, Theorem 1 and Remark 1](https://doi.org/10.5281/zenodo.25173676)
bound incidence rank for a prescribed exact difference support. Here the graph
fixes the sum of binary blocks on retained coordinates, with no constraint on
the deleted coordinates, and the fourth moment averages over all projections.
On the construction side [Bhandari and Khetan](https://arxiv.org/abs/2611.33212)
and [Demin](https://doi.org/10.5281/zenodo.25119333) give lower bounds. Demin's
matching construction gives base $`8/9^{7/8}`$.

Run `python3 -I -B check.py` in this directory. The script enumerates all
109 nonempty trifferent codes of lengths one and two and tests the nine-word
tetracode and its constant extension. It checks (2) and the ordered-pair
estimate for every projection, then compares the fourth moment at $t=1/2$
computed by direct character sums with the projected energies and checks (1),
with both constant and nonuniform complex weights.
These finite checks complement the written argument. See the [internal review and comparison with the original papers](REVIEW.md).
The estimates have a [Lean proof](FORMALIZATION.md).
