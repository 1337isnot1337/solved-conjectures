# A construction for Property B with polynomial-time access to each edge

OpenAI Codex and Cinna Davis, 26 December 2026

For sufficiently large $`k`$, there is a deterministic construction of a $`k`$-uniform hypergraph with no proper two-coloring. Its vertex count is $`\Theta(k^2)`$ and its edge list has at most

```math
2^k k^{5+o(1)}
```

records. There is also a construction with $`2^k k^{6+o(1)}`$ records on the same number of vertices that puts an edge inside every half-set, meaning any set of at least half the vertices.

Fix $`\varepsilon>0`$. On $`\Theta_\varepsilon(k^2/\log k)`$ vertices, the two bounds are $`2^k k^{5+\varepsilon}`$ and $`2^k k^{6+\varepsilon}`$. In each case the construction first computes polynomial-size tables in $`2^{O_\varepsilon(k/\log k)}`$ bit operations. Given the tables, decoding any requested record takes polynomial time in $`k`$. The full enumeration takes $`2^k k^{O_\varepsilon(1)}`$ bit operations. The record bound counts repetitions. The underlying hypergraph contains one copy of each distinct edge.

**Scope.** Erdős 901 <https://www.erdosproblems.com/901> asks for the order of the smallest obstruction, with no requirement on the construction time. The random upper bound $`O(k^2 2^k)`$ is smaller. For the proposed order see Erdős and Lovász, p. 610, <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2>.

The shorter vertex order is necessary for any polynomial overhead. On $`N`$ vertices take a uniform balanced coloring. The chance that a fixed edge is monochromatic vanishes for $`k>\lceil N/2\rceil`$ and otherwise is at most

```math
2^{1-k}\prod_{i=0}^{k-1}\left(1+\frac{1-i}{N-i}\right)
 \le 2^{1-k}\exp\left(\frac1N-\frac{(k-2)(k-1)}{2N}\right).
```

A union bound gives $`N=\Omega(k^2/\log k)`$ whenever there are $`2^k k^{O(1)}`$ records and no proper two-coloring.

## Comparison and proof idea

Kozik <https://arxiv.org/abs/2102.11674> gives an explicit family of size $`2^{k+O(\sqrt{k\log k})}`$. Dev D. Goyal <https://doi.org/10.5281/zenodo.25143688> gives polynomial overhead with exponents $`7+o(1)`$ and $`8+o(1)`$, respectively. His full paper, Theorem 4, also gives half-set covers with exponent $`28/3+o(1)`$ on $`\Theta(k^2)`$ vertices or $`28/3+\varepsilon`$ at the smaller order.

We use Goyal's affine and inversive moment estimates, successive lists of choices, limited independence and selection of short tables by weighting the targets. His small-vertex argument already counts many successes in a column, tests for excess loads, retains full witnesses including optional extensions, and uses graphs of forbidden pairs.

Here an entire physical column belongs to one block of the next cover. This prevents conflicts across blocks. We choose the number of slots in each column and each block so that both conflict graphs have maximum degree bounded by a power of $`\log k`$. In the two table searches we use the variance of the number of successes in a list. This saves a factor comparable to the mean count, up to powers of $`\log k`$, in the number of lists needed. The final cover can afford the cost of avoiding the remaining conflicts even at the smaller vertex order.

## 1. Parameter choices

Let $`h=\lceil\log_2 k\rceil`$, $`p=k^4`$, $`G=16`$, $`C=10^6`$ and $`B_0=10^8`$. Use $`\ell=1`$ or $`\ell=h`$. The positive integer $`A`$ is fixed later. Write

```math
a=\lfloor k^{1/3}/h\rfloor,\quad k=ab+r,\quad 0\le r\lt a,\quad
 u=\lfloor a/h^{80}\rfloor,\quad b=u\nu+z,\quad 0\le z\lt u.
```

Let $`d`$ be the largest power of two at most $`k/(16h)`$. Let $`m`$ and $`P`$ be the smallest powers of two at least $`A k^2/(d\ell)`$ and $`\nu/h^8`$, respectively. Put

```math
\rho_1=a h^{12},\quad \rho_2=\nu h^{20},\quad
 M=m\rho_1,\quad T=M/P,\quad K=P\rho_2.
```

Both $`d`$ and $`P`$ divide $`m`$ for large $`k`$. In a given arrangement there are $`m`$ columns, each offering $`p\rho_1`$ slots. Group these columns into $`P`$ blocks of $`m/P`$ columns, so each block has $`pT`$ slots. Each block offers $`p\rho_2`$ new slots, a total of $`pK`$ for the final cover.

Define the two degree bounds

```math
D_1=\lceil B_0\rho_1 a^2/d\rceil,\qquad
 D_2=\lceil B_0\rho_2 u^2(D_1+1)/T\rceil.
```

For fixed $`A`$ the sizes follow from $`b\sim k^{2/3}h`$, $`u\sim k^{1/3}/h^{81}`$ and $`\nu\sim k^{1/3}h^{82}`$.

```math
\begin{aligned}
 m&=\Theta_A(k h/\ell),& M&=\Theta_A(k^{4/3}h^{12}/\ell),
\\  T&=\Theta_A(k/(h^{62}\ell)),& T/(u^2\nu)&=\Theta_A(h^{18}/\ell),
\\  K&=\Theta(\nu^2 h^{12}),& D_1&=\Theta(h^{10}),\quad D_2=\Theta_A(h^{12}\ell).
\end{aligned}
```

In particular $`T/(u^2\nu(D_1+1))`$ tends to infinity. Also $`a^2/d=o(1)`$ and $`b a^4/d^2=O(1/h)`$.

## 2. The local table

A target consists of a subset $`Y`$ of size $`s`$ in a ground set of size $`V`$, together with a simple graph on $`Y`$ of maximum degree at most $`D`$. We seek subsets of $`Y`$ independent in this graph. We use the following two choices of parameters. In the first table $`l=d`$ for two colors and $`l=d+1`$ for half-sets.

| Parameter | First table | Second table |
|---|---|---|
| Ground set size $`V`$ | $`l`$ | $`pT`$ |
| Base size $`t`$ | $`a`$ | $`u`$ |
| Extension size $`f`$ | $`r`$ | $`z`$ |
| Reciprocal reference density $`q`$ | $`2`$ | $`p`$ |
| Number of bases to combine $`w`$ | $`b`$ | $`\nu`$ |
| Multiplicity $`\rho`$ | $`\rho_1`$ | $`\rho_2`$ |
| Input degree bound $`D`$ | $`0`$ | $`D_1`$ |
| Output degree bound $`D'`$ | $`D_1`$ | $`D_2`$ |

* In the first table allow all subsets. Put $`x=a(2s/l-1)`$. Use $`g=2^a\binom{s}{a}/\binom{l}{a}`$ when $`-2\le x\le2`$, and zero otherwise. We have $`g\le e^2`$ by $`g\le(2s/l)^a`$ on the indicated interval.
* In the second table allow $`s\le s_*=\lceil T(1+2/u)\rceil`$. For $`s\lt s_*`$ put $`y=u(s/T-1)`$ and $`g=(1-2/\nu)\max(0,1+y)`$. At $`s=s_*`$ put $`g=0`$. Thus $`g\le3`$.

There are at most $`2^E`$ targets with $`E=E_1=l`$ in the first table and $`E=E_2=100T(D_1+1)h`$ in the second. To encode the second target, list its points followed by at most $`D_1`$ neighbors per point, using $`\lceil\log_2(pT+1)\rceil`$ bits per name with a reserved blank. Enumerate the strings and check validity and canonical order. Both bounds on $`E`$ are $`O_A(k/h)`$.

A table has $`J`$ lists, each with $`p\rho`$ slots. A slot holds $`B`$ entries. An entry is a $`t`$-set with $`H`$ available $`f`$-set extensions disjoint from it. Use

```math
B=\left\lceil(1+C/w)q^t/p\right\rceil,\qquad
 H=32h\lceil4096q^f\rceil,\qquad
 J=\left\lceil10^5(E+1)w(w+\rho)G/\rho\right\rceil .
```

When $`f=0`$ take $`H=1`$ and use the empty extension throughout.

For each target we mark some slots in each list. A mark has a witness consisting of one base and one of its extensions whose union is independent and contained in the target. Two marks conflict if their witnesses intersect or if an edge of the target graph joins them. Markings are only used in the proof of coverage and in forming the tables. The final decoder does not need them.

**Table lemma.** There is a choice of the $`J`$ lists for which each target has markings of maximum conflict degree at most $`D'`$ in each list, with mean number of marks over the lists at least

```math
\rho\big((1+(C-1)/w)g-2/w\big).                         \qquad (1)
```

The tables admit the preprocessing and access bounds of the theorem.

### A random entry

For $`g=0`$ we mark nothing. Assume now that $`g>0`$. In both tables $`s/(t^2(D+1))\to\infty`$. A uniform $`t`$-subset is contained and independent with probability at least $`q^{-t}g`$. This is immediate in the first table. In the second, draw distinct points sequentially. Each previously selected point rules out at most $`D+1`$ target points, so the probability is at least

```math
(s/V)^u\left(1-\binom u2(D+1)/s\right)
 \ge p^{-u}(1+y)(1-2/\nu).
```

Here $`s\ge T(1-1/u)`$ and $`T/(u^2\nu)=\Theta(h^{18}/\ell)`$. More generally a positive target has uniform base success probability between $`(1-o(1))(s/V)^t`$ and $`(s/V)^t`$ by the same sequential count.

Given a successful base, a uniform extension succeeds with probability at least

```math
\pi_s=\left(\frac{s-2t(D+1)}{V}\right)^f
 \ge q^{-f}/1024.
```

Indeed, for the first table the fraction is at least $`(1-3/a)/2`$, for the second at least $`(1-2/u)/p`$, and $`f\lt t`$. Also $`\pi_s=(1-o(1))(s/V)^f`$. When $`f>0`$ use just the first $`\lceil4/\pi_s\rceil`$ trials in each of $`32h`$ batches of $`\lceil4096q^f\rceil`$ extensions. This prescription depends only on $`s`$, and leaves the stored list unchanged.

We describe the small finite sample space. To sample $`N`$ words of ranks in a set of size $`Q`$ with $`j`$-wise independence, use a uniformly random polynomial of degree below $`j`$ over the binary field of order $`2^v\ge\max(N,k^8 Q)`$ with the least such positive $`v`$. Evaluate at $`N`$ distinct indices, then reduce the binary value modulo $`Q`$. Interpolation gives $`j`$-wise independence. Every rank has probability between $`(1-k^{-8})/Q`$ and $`(1+k^{-8})/Q`$. Rank a subset by binomial counts. Each extension is ranked in the complement of the base. A field presentation can be found in $`2^{O(v)}`$ time by testing monic binary polynomials against all potential factors up to half the degree.

For a single entry use independent uniform bits for the base rank with the above rounding precision, and, for a nonempty extension, independent seeds for $`32h`$ pairwise-independent batches of extension ranks. Given a contained independent base, the expected number of successful trials in the prescribed part of each batch is at least $`4(1-k^{-8})`$ and its variance is at most its expectation. Chebyshev’s inequality gives failure probability below $`1/2`$ per batch. The chance that all batches fail is therefore at most $`2^{-32h}`$. The empty extension always succeeds. Count the entry as successful if the base and at least one prescribed extension succeed. Select the first such extension together with its base as the witness. The success probability $`F`$ satisfies

```math
F\ge(1-2k^{-8})q^{-t}g,\qquad
 (1-o(1))(s/V)^t\le F\le(1+k^{-8})(s/V)^t.                  \qquad (2)
```

Given entry success, the probability that its witness contains a particular point $`v`$ of $`Y`$ is at most $`100t/s`$. For the base this follows by ignoring the graph. A uniform $`t`$-subset conditioned to lie in $`Y`$ contains $`v`$ with probability $`t/s`$. The rounding changes the numerator by a factor at most $`1+k^{-8}`$, and (2) bounds the denominator. For a prescribed extension given a successful base and $`v`$ outside it, the joint probability of lying in the target and using $`v`$ is at most $`2(1+k^{-8})(s/V)^f f/s`$. Indeed $`(s-t)/(V-t)\le s/V`$ and the conditional fraction before rounding is $`f/(s-t)\le2f/s`$. For $`f>0`$ sum over the $`\lceil4/\pi_s\rceil`$ prescribed trials in one batch. The bound per batch is at most $`24f/s`$ since $`\pi_s\sim(s/V)^f`$. Reaching batch $`j`$ requires failure of all earlier batches. This event is independent of batch $`j`$ and has probability at most $`2^{-(j-1)}`$. Summing the geometric series and dividing by the conditional success probability $`1-o(1)`$ gives a bound of $`(48+o(1))f/s`$. The base contributes at most $`2t/s`$ and the empty extension contributes zero. This proves the point bound.

### A random list

Generate the $`p\rho B`$ entire entry words by $`h`$-wise independent uniform binary words, using another random polynomial of degree below $`h`$ on a binary field whose bit length is the larger of the word length and the bit length of $`p\rho B`$. Keep the required initial bits of each output. Distinct words are then $`h`$-wise independent, exactly uniform before the internal rank reductions. This uses $`O((a+u+1)h^3)`$ seed bits in either table. The field data and seed give polynomial-time access to any specified base and extension.

For the fixed positive target let $`\lambda=\rho(1+(C-1)/w)g`$. In every slot consider only the first

```math
B'=\lfloor\lambda/(p\rho F)\rfloor
```

entries. This is at most $`B`$ by (2) and $`w\le k`$. Let $`Z`$ be the total number of successful considered entries. Its mean satisfies

```math
\lambda-p\rho F\le\mu=\mathbb E Z\le\lambda\le2\rho G,\qquad
 \mathrm{Var}(Z)\le\mu.
```

The rounding loss $`p\rho F`$ is smaller than every fixed negative power of $`k`$. In the first table $`(s/V)^a\le 2^{-a}e^2`$, and in the second $`(s/V)^u\le p^{-u}e^2`$.

If a slot contains two successful considered entries, if $`Z>10\rho G`$, or if the conflict graph of successful considered entries has degree greater than $`D'`$, mark nothing in this list. Otherwise mark exactly the $`Z`$ successful slots. Denote the resulting score by $`S`$. The discarded event has probability $`o(k^{-2})`$ uniformly, as the following three bounds show.

* The expected number of pairs in a common slot is at most $`\mu^2/(2p\rho)=O(\rho G^2/p)=o(k^{-2})`$.
* The $`h`$-th falling factorial moment of $`Z`$ is at most $`\mu^h`$. Thus $`\Pr(Z>10\rho G)\le(2/9)^h=o(k^{-2})`$.
* Given a successful entry word, each other considered entry succeeds and conflicts with it with probability at most $`F\cdot 200t^2(D+1)/s`$. This follows from the point bound and the at most $`2t(D+1)`$ points in the closed neighborhood of the witness. The conditional expected number of conflicts is at most $`2\rho G\cdot 200t^2(D+1)/s\le D'/1000`$. Indeed $`s\ge d/3`$ in the first table and $`s\ge T/2`$ in the second. The remaining words are $`(h-1)`$-wise independent conditional on that word. Both output degrees grow faster than $`h`$. The $`(h-1)`$-st falling factorial moment therefore bounds the conditional probability of exceeding $`D'`$ by $`(1/500)^{h-1}`$. Summing over possible successful starting entries costs a factor $`\mu`$.

Consequently, for $`t_Y=\lambda-\rho/w`$ we have, uniformly for large $`k`$,

```math
\mathbb E(t_Y-S)\le-\rho/(2w),\qquad
 \mathbb E(t_Y-S)^2\le 10\rho G.
```

For the first bound, if $`\mathcal D`$ is the discarded event then $`\mathbb E[Z1_{\mathcal D}]\le\mu\Pr(\mathcal D)+\sqrt{\mu\Pr(\mathcal D)}=o(\rho/w)`$ by the variance bound and $`w\le k^{2/3+o(1)}`$. For the second use $`(S-\lambda)^2\le(Z-\lambda)^2+\lambda^2 1_{\mathcal D}`$ and $`(\rho/w)^2\le\rho`$. For $`g=0`$ set $`\lambda=S=0`$. The same two estimates hold directly.

### Deterministic selection

Give each target weight one. At each step choose the row seed minimizing the total weight after multiplying each current weight by

```math
1+x+x^2,\qquad x=\eta(t_Y-S),\qquad \eta=1/(100 (w+\rho)G).
```

The expectation of the multiplier is at most one by the two bounds, so the weight sum never increases. We have $`|x|\le1`$ since $`S\le10\rho G`$ and $`|t_Y|\le2\rho G`$. On this interval $`e^x-1-x\le(e-2)x^2\le x^2`$ by the exponential series. Thus the final weight of each target is at least $`\exp(\eta(J t_Y-\sum S))`$ and at most $`2^E`$. Our $`J`$ gives $`E\ln 2/(J\eta)\le\rho/w`$, as required for (1).

All choices can use exact rational arithmetic. The score threshold $`t_Y`$ has a common polynomial-bit denominator over the targets in each table. Only that threshold and the integer $`S`$ enter the weight update. Compute $`F`$ exactly by enumerating the uniform words of a single entry and testing its prescribed extensions. This takes $`2^{O((a+u+1)h^3)}`$ operations per target with polynomial-bit counts. Testing any row seed directly uses that same subexponential allowance. The number of seeds is also bounded by $`2^{O((a+u+1)h^3)}`$. Since the targets number at most $`2^E`$, preprocessing uses $`2^{O(k/h)}`$ bit operations. Keep just the polynomially many selected seeds and the field presentations.

## 3. Arranging the columns

Use $`m/d`$ disjoint affine planes of order $`d`$. In the two-color case take the parallel classes in each of the $`d+1`$ directions. In the half-set case identify each plane with the field of order $`d^2`$ over the field of order $`d`$. Add a negative dummy point to every line. Also use one arrangement for each possible center $`c`$ in the plane, consisting of the disjoint circles

```math
(x-c)^{d+1}=r',\qquad r'\in\mathbb F_d^*,
```

and one empty position. The center itself is unused. The norm map is surjective on nonzero elements with kernel of size $`d+1`$, so each circle has $`l=d+1`$ points. The lines still form the original $`d+1`$ parallel classes. There are $`d^2+d+1`$ arrangements for half-sets. Use the same arrangement in all planes. In each case there are $`m`$ positions and different columns in one arrangement are physically disjoint.

For the moment calculation identify the dummy points of one plane with one negative point at infinity. Every triple of augmented points lies in exactly one block among all lines and circles. Indeed a line meets a circle at most twice by substituting its parametrization into the quadratic norm. Thus a collinear triple or a triple through infinity lies on its unique line. For noncollinear finite triples, subtract one norm equation from each of the other two. The resulting linear equations determine the center uniquely since the difference vectors are independent and $`v\bar w+\bar v w`$ is nondegenerate for $`\bar w=w^d`$. For $`v\ne0`$ take $`w/v`$ outside the subfield to see nondegeneracy in characteristic two. The common norm is nonzero. In particular any two distinct real blocks intersect in at most two points.

### Excess in many columns

The target is either a color class or a prescribed half-set. For each column use $`x=a(2s/l-1)`$ with $`s`$ the target size there. Suppose

```math
m_*=\lceil10ka/d\rceil
```

distinct columns among all arrangements have $`x>2`$ for the same target. Enumerate all ordered tuples of this many distinct real columns. Discard intersections with other columns in the chosen tuple and any dummy point, then trim to $`l-2m_*`$ points in a fixed order. The required size is available since each column loses at most $`2(m_*-1)+1`$ points. Divide $`k`$ as evenly as possible into $`m_*`$ prescribed sizes $`v_i`$. The indicated tuple has at least

```math
s_0=\lceil(l/2)(1+2/a)\rceil-2m_*
```

target points in each trimmed column. A uniform $`v_i`$-subset of that column is in the target with probability at least $`\pi_i=((s_0-v_i)/l)^{v_i}\ge2^{-v_i}(1+1/a)^{v_i}`$ since $`v_i\le d/(10a)+1`$ and $`m_*=o(d/a)`$.

Use a local cover of the $`s_0`$-sets in the trimmed column by $`O(l/\pi_i)`$ choices, as proved in Section 4. Include the products over all tuples. Only two local sizes occur, so two tables shared across all tuples suffice. Since $`m_*=O(k^{1/3})`$ and only polynomially many blocks are available, the total number of records is at most

```math
2^k\exp(O(m_*\log k)-\Omega(k/a))=o(2^k).
```

### Mean score in the remaining case

Write

```math
A_0=\prod_{i=0}^{a-1}\frac{l-2i}{l-i},\qquad
 c_j=[X^j]\prod_{i=0}^{a-1}\left(1+\frac{X}{a(1-2i/l)}\right),\qquad
 Q(x)=A_0(1+c_1x+c_2x^2+c_3x^3).
```

For $`x\le2`$ the parameter $`g`$ is at least the positive part of $`Q(x)`$. Indeed the full product times $`A_0`$ at $`X=x`$ equals $`2^a\binom{s}{a}/\binom{l}{a}`$. Its coefficients are positive, and its fourth derivative is nonnegative on $`[-2,0]`$, giving the Taylor lower bound. Below $`-2`$ the cubic is negative since $`c_j\to1/j!`$ for fixed $`j`$, $`Q(-2)\lt0`$ and its derivative has negative discriminant with positive leading coefficient.

For two colors average the cubics at $`x,-x`$. This gives $`A_0(1+c_2 x^2)`$. In one plane a uniform line satisfies

```math
\mathbb E x^2=\frac{a^2}{d+1}+
 \frac{a^2}{d^3(d+1)}\left(\sum_v\sigma_v\right)^2
```

for vertex signs $`\sigma_v\in\{-1,1\}`$, since every pair of distinct points is on one line.

For half-sets let $`U`$ denote $`a`$ times the mean sign on the $`n_0=d^2+1`$ augmented points, with target points positive and all others negative. Averaging over nonempty positions across all arrangements gives the inclusion probabilities of a uniform $`l`$-set through order three. Indeed the number of blocks containing $`j`$ given points is $`\binom{n_0-j}{3-j}/\binom{l-j}{3-j}`$ for $`1\le j\le3`$, by counting triples extending them. Hence

```math
\mathbb E x=U,\quad
 \mathbb E x^2=\eta U^2+(1-\eta)a^2,\quad
 \mathbb E x^3=\theta U^3+(1-\theta)a^2 U,
```

where $`\eta=(1-1/l)/(1-1/n_0)`$ and $`\theta=\eta(1-2/l)/(1-2/n_0)`$. These identities follow by separating repeated indices in the square and cube of the sign sum. For a sum $`S`$ of $`n_0`$ signs the repeated terms give $`n_0`$ in the square and $`(3n_0-2)S`$ in the cube.

It follows that

```math
\mathbb E\max(Q(x),0)\ge
 A_0(1+c_2(1-\eta)a^2)+A_0(c_1+c_3(1-\theta)a^2)U.
```

When $`U\ge-2`$ the excess of $`\mathbb E Q(x)`$ over the right side is $`A_0 U^2(c_2\eta+c_3\theta U)\ge0`$ for large $`k`$. When $`U\lt-2`$ the right side is negative because its two coefficients tend to one. The mean of $`U`$ over the planes is at least $`-a/n_0`$. The fraction of empty positions is at most $`1/d`$, and their score is zero.

In both cases $`A_0\ge1-\binom a2/(l-a)`$ and $`a^2 c_2\ge\binom a2`$. In the half-set case $`1-\eta=(1-1/d)/l`$. Multiplying the lower bounds gives a constant term at least $`1-O((a^4+a^3)/d^2)=1-o(1/b)`$ in either calculation. The additional loss for half-sets is $`O(1/d+a/d^2)=o(1/b)`$.

There are fewer than $`2m_*`$ exceptional lines in the two-color case. Discarding their quadratic contributions loses $`O(m_* a^2/(md))=o(1/b)`$ in the overall mean. For half-sets, discarding the fewer than $`m_*`$ exceptional cubic contributions costs $`O(m_*a^3/(md^2))=o(1/b)`$. We conclude that the mean of $`g`$ over arrangements and positions, and also over both colors in the two-color case, is at least $`1-o(1/b)`$.

By (1), some arrangement and common first list index give at least $`m\rho_1=M`$ marked slots for a single target. Keep exactly $`M`$ marks and their witnesses. Connect retained slots if their entire witnesses, including the optional extensions, intersect. This graph has maximum degree at most $`D_1`$, since columns in the chosen arrangement are disjoint. No marks came from empty positions and no used witness contains a dummy point.

## 4. The outer covers

For a target with a graph, a successful record is an independent subset of the target of the prescribed size. A cover is a list containing a successful record for every allowed target.

Group the $`m`$ columns into $`P`$ blocks of $`m/P`$ columns. If any block has at least $`s_*`$ marks, retain any $`s_*`$ of them with their induced graph. A uniform $`b`$-subset of the $`pT`$ slots in this block is successful with probability at least

```math
\left(\frac{s_*-b(D_1+1)}{pT}\right)^b\ge p^{-b}
```

because $`b(D_1+1)/T=o(1/u)`$. Use $`O((E_2+1)p^b)`$ choices per block by the batch argument below. This gives $`b`$ compatible first slots directly.

Otherwise the numbers of marks in the blocks average $`T`$. The $`y`$ values average zero, so the second-table $`g`$ values average at least $`1-2/\nu`$. By (1), some common second list index gives at least $`P\rho_2=K`$ marks. Keep exactly $`K`$. Each has an independent witness of $`u+z`$ first slots. Join two marks when their witnesses meet or there is a first conflict between the witnesses. This graph has maximum degree at most $`D_2`$ by the table lemma within blocks and the disjointness of all physical columns across blocks.

The $`pK`$ positions have at most $`2^{E_3}`$ allowed targets of $`K`$ marks and their graphs, where $`E_3=100K(D_2+1)h`$ by the same adjacency-list encoding. A uniform $`\nu`$-subset succeeds with probability at least

```math
p^{-\nu}\prod_{i=0}^{\nu-1}\left(1-\frac{i(D_2+1)}K\right)
 \ge p^{-\nu}\exp(-\nu^2(D_2+1)/K).
```

Every subtracted fraction tends uniformly to zero, so $`\ln(1-x)\ge-2x`$ applies. Since $`KT=m\rho_1\rho_2`$ and both degree bounds diverge, we have

```math
\frac{\nu^2(D_2+1)}K
 \le \frac{4 B_0^2\nu^2u^2a^2}{md}
 \le \frac{4 B_0^2\ell}A.
```

Use the rational lower probability bound $`p^{-\nu}/F_*`$ with $`F_*=2^{\lceil8B_0^2\ell/A\rceil}`$. Thus $`O((E_3+1)F_*p^\nu)`$ choices suffice.

For a successful choice take one base in each of the $`\nu`$ compatible second slots and the $`z`$-extension in the first such slot only. This gives exactly $`b`$ compatible first slots. Use one base in each of them and the $`r`$-extension in the first only. These choices yield $`k`$ distinct target points because compatibility was tested using full witnesses even where extensions are omitted.

Enumerate every combination of records, bases and indicated extensions. Always use the same ordering convention for slots. Replace a record using a dummy point, an empty position or fewer than $`k`$ distinct real vertices by a fixed $`k`$-set. The successful choice never requires replacement.

### Greedy batches

For a cover of at most $`2^E`$ targets with success probability at least $`\pi`$ on each uniform draw, use a batch of $`\lceil4/\pi\rceil`$ pairwise independent rank samples with relative rounding error at most $`k^{-8}`$. On any target the expected count is at least $`4(1-k^{-8})`$ with variance bounded by its expectation. Thus a batch misses the target with probability at most $`1/2`$. Choose the seed minimizing the number still uncovered after the batch. After $`E+1`$ batches all are covered.

Use $`E=l`$ for the trimmed columns, $`E_2`$ for the dense block and $`E_3`$ for the last cover. The individual subset ranks and batch indices have $`O_A((a+b+\nu)h)`$ bits, as do the seeds. All seed searches and target enumerations cost $`2^{O_A(k/h)}`$ bit operations, and the polynomially many chosen seeds suffice for indexed decoding.

## 5. Count and time

Write $`R`$ for the number of arrangements. The number of ordinary records is at most a constant times

```math
R J_1 B_1^b H_1
 \left[P(E_2+1)p^b+J_2 B_2^\nu H_2(E_3+1)F_*p^\nu\right].
```

There is no further multiplicity factor. The next cover already specifies the selected slot indices. In each table $`q^t/(wp)`$ tends to infinity, whence $`B^w H p^w\le O(h)e^{C+1}q^{tw+f}`$. Thus the second lift cancels $`p^\nu`$ and contributes $`p^b`$. The first lift cancels $`p^b`$ and contributes $`2^k`$.

Up to $`o(1)`$, the exponents of $`k`$ in $`J_1,J_2,E_3+1`$ are $`2,4/3,2/3`$ respectively. In fact $`J_1=k^{1+4/3-1/3+o(1)}`$, and $`J_2=k^{1+1/3+o(1)}`$ since $`\rho_2\ge\nu`$. The dense term $`P(E_2+1)`$ has exponent $`4/3`$, smaller than the exponent of $`J_2(E_3+1)`$. The arrangement count has exponent one for two colors and two for half-sets. For $`\ell=1`$ take $`A=1`$, making $`F_*`$ constant. For $`\ell=h`$ choose an integer $`A>32 B_0^2/\varepsilon`$ so $`F_*=O_\varepsilon(k^{\varepsilon/4})`$. This leaves room for all the $`k^{o(1)}`$ factors. The number of vertices is $`md\in[A k^2/\ell,2A k^2/\ell)`$.

After preprocessing, unpack the Cartesian product indices by mixed-radix division. Evaluate just the indicated words of the chosen rows and batches. The tuples of exceptional columns are ordered choices without replacement. Field arithmetic, ranking and unranking need polynomial bit cost, and a fixed number of layers each requests only polynomially many points. The decoder therefore takes polynomial time per record given the stored tables.
