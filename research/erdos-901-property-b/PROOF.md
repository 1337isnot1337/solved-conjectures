# Large intersections forced by a short Property B obstruction

Fix $`0\lt\epsilon\lt1`$ and $`A\ge3`$. Throughout, $`\log`$ is the
natural logarithm. Put

```math
k=1+\lceil 6/\epsilon\rceil,\qquad
s=\frac{\log_2 n}{\binom{k}{2}} .
```

For a finite $`n`$-uniform hypergraph $`H`$ put

```math
B(H)=
\sum_{\substack{e,f\in H,\ e\ne f\\ |e\cap f|>s}}
|e\cap f|\, n^{-A|e\cap f|/n}\,2^{-|e\cup f|},
```

where we write $`H`$ for its edge set and count ordered pairs.

**Theorem.** If $`|H|\le n^{1-\epsilon}2^n`$ and $`H`$ has no proper
two-coloring, then for all sufficiently large $`n`$ and every subfamily
$`J\subseteq H`$ with $`|H\setminus J|\le2^n/16`$,

```math
B(J)\ \ge\ c_{\epsilon,A}\frac{n}{(\log n)^3}
```

for a positive constant $`c_{\epsilon,A}`$.

Equivalently it suffices to prove that along every sequence with
the stated size bound and such a subfamily with
$`B(J)=o(n/(\log n)^3)`$, the hypergraphs
are two-colorable for all sufficiently large $`n`$. Indeed failure
of the displayed lower bound would provide such a sequence of
non-two-colorable hypergraphs with orders of uniformity tending to
infinity. We use this sequential formulation.

## 1. Adaptive restriction

Make two signed copies $`i=(e,\sigma)`$ of each edge, for signs
$`\sigma=\pm1`$. A copy is a constraint forbidding all its vertices
from taking sign $`\sigma`$. It is alive until assigned a vertex of
the other sign. Write $`U_i`$ for its unassigned vertices and let

```math
w_i=\mathbf 1_{\{i\text{ alive}\}}2^{-|U_i|},
\qquad W=\sum_i w_i,\qquad D=\sum_i \sigma_i w_i.
```

These are conditional expectations under independent fair signs.
The weights retain their original indices even if residual sets
coincide. For any free vertex $`v`$ put
$`d_v=\sum_{i:\,v\in U_i} w_i`$.
Set $`R=2n^{1-\epsilon}`$, $`\tau=n^{-\epsilon/2}`$ and
$`L=n^{1-\epsilon/4}`$. Initially $`W\le R`$ and $`D=0`$.

While there is a vertex with $`d_v>\tau`$, expose one such vertex
with a fair sign $`\xi`$, using a fixed tie rule. The increment of
$`D`$ is exactly $`\xi d_v`$. In particular, the predictable
quadratic variation is $`Q=\sum d_v^2`$, using the values just before
their respective exposures. Stop also if $`W\ge8R`$ or $`Q\ge1024R^2`$.

All stopping times here are bounded by the number of vertices.
At the stop we have $`W\le16R`$ since one step at most doubles it,
and $`Q\le1088R^2`$ since just before a step $`d_v\le W\lt8R`$.
The martingale identities

```math
\mathbb E W=W_0\le R,\qquad
\mathbb E Q=\mathbb E D^2\le256R^2
```

show that either of the two extra stopping conditions occurs with
probability at most $`1/8+1/4`$ in total. If neither occurs then all
remaining loads are at most $`\tau`$.

### How much weight can lose many vertices?

Call a constraint short if more than $`L`$ of its vertices have
been exposed by the stop. We claim

```math
\mathbb E\sum_{i\text{ short}} w_i
\ \le\ R\exp\!\left(-\frac{(L\tau-16R)^2}{2176R^2}\right)
```

for all sufficiently large $`n`$. Here and below use an underlying
fair assignment to **all** vertices, of which the procedure sees only
the exposed coordinates.

Fix $`i=(e,\sigma)`$ and condition on the event $`F_i`$ that the whole
of $`e`$ has sign $`\sigma`$ in this underlying assignment. The
procedure uses the same formulas and stopping rule. On a step exposing
a vertex of $`e`$, the signed process $`\sigma D`$ now has a
deterministic positive increment $`d_v>\tau`$. All other steps are
still conditionally fair given the history, because the next choice
uses only the past. Let $`M`$ be the sum of those other increments.

For any $`b>0`$, under this conditioning,

```math
\Pr(M\le-b\mid F_i)
\ \le\ \exp\!\left(-\frac{b^2}{2176 R^2}\right).
```

Indeed a fair step of magnitude $`d_v`$ has exponential moment
$`\cosh(\theta d_v)\le\exp(\theta^2d_v^2/2)`$. Iterating the
conditional bound for $`\exp(-\theta M-\theta^2Q/2)`$ gives
expectation at most one, since even steps omitted from $`M`$ can
only decrease this factor. Use the deterministic upper bound on
$`Q`$ and optimize over $`\theta>0`$.

If $`i`$ is short then $`M\le16R-L\tau`$, because
$`|\sigma D|\le W\le16R`$. Also $`L\tau/R=n^{\epsilon/4}/2`$.
The identity that converts this conditional estimate back to the
original law is

```math
\mathbb E\bigl[\mathbf 1_{\{i\text{ short}\}} w_i\bigr]
=\Pr(i\text{ short},F_i)
=2^{-n}\Pr(i\text{ short}\mid F_i).
```

The first equality holds because shortness is known at the stop
and $`w_i`$ is the conditional probability of $`F_i`$ there.
Summing proves the claim.

Let $`\mathcal G`$ be the event that neither extra stop occurs and
the total weight of short constraints is at most $`n^{-10}`$.
The bound just proved and Markov's inequality give
$`\Pr(\mathcal G)\ge5/8-o(1)`$.

We will also use a pair estimate at this same stop. For any two
indexed constraints $`i,j`$ with original edges $`e,f`$,

```math
\mathbb E\bigl[
\mathbf1_{\{i,j\text{ alive}\}}2^{-|U_i\cup U_j|}
\bigr]\ \le\ 2^{-|e\cup f|}.
```

In fact the quantity in brackets is a supermartingale. A step in
the union doubles it on survival, which has probability at most
one half. A step outside the union leaves it unchanged. This proof
also covers opposite demands at a common vertex.

## 2. A sparse set of free variables

At the first stop, independently for each remaining vertex, leave it
free with probability $`p=P\log n/n`$, where $`P=4(A+2)`$, and
otherwise assign a fresh fair sign. Write $`V_i\subseteq U_i`$ for
the new free set. Define

```math
h=\frac{1}{P\log n},\qquad a=\frac{1+h}{2},\qquad
x_i=\mathbf1_{\{i\text{ still alive}\}}a^{|V_i|},
\qquad Z_v=\sum_{i:\,v\in V_i} x_i .
```

Sums over vertices may include assigned ones with zero contribution.
Write $`\mathbb E_2`$ for expectation conditional on the first
history. For every constraint,

```math
\mathbb E_2 x_i=w_i(1+ph)^{|U_i|}\le \exp(1)w_i .
```

The conditional probability that it is alive and empty is
$`w_i(1-p)^{|U_i|}`$. On $`\mathcal G`$ the sum of these probabilities
is at most $`n^{-10}+8R\exp(-p(n-L))=o(1)`$. Also the sum of all
$`x_i`$ for short constraints is at most $`h/8`$ with probability
$`1-o(1)`$ on this event, by Markov's inequality.

Call constraints from $`H\setminus J`$ exceptional. The weight of all
exceptional constraints at the first stop has expectation
$`2|H\setminus J|2^{-n}\le1/8`$ by the stopped conditional expectation
identity. Hence

```math
\Pr\left(\sum_{i\text{ exceptional}} x_i\ge1\right)
\le \exp(1)/8\lt3/8.
```

This estimate is unconditional. It will suffice to control the loads
of the constraints in $`J`$, called ordinary. Write $`Y_v`$ for the
part of $`Z_v`$ from ordinary constraints which are not short, called
long ordinary constraints below.

## 3. Splitting the moment at each vertex

Call an ordered pair of indices bad if its original edges have
intersection size greater than $`s`$. Repetitions and opposite
copies of one edge are included here. For each $`v`$ let $`B_v`$
be the sum of $`x_i x_j`$ over bad ordered pairs of long ordinary constraints
with $`v\in V_i\cap V_j`$. Let $`T_v`$ be the sum of $`\prod_{\ell=1}^k x_{i_\ell}`$
over ordered $`k`$-tuples of long ordinary constraints sharing $`v`$ in their
free sets and containing no bad pair in different positions.

Writing $`b=\binom{k}{2}`$, expansion of the power gives

```math
Y_v^k\le T_v+bB_vY_v^{k-2}.
```

In particular $`Y_v>h/4`$ implies either
$`T_v>(h/4)^k/2`$ or $`B_v>(h/4)^2/(2b)`$.

### Tuples with small intersections

For any eligible tuple at $`v`$ the second-step expectation of the
product, including the indicator that $`v`$ is free, is at most

```math
p\,2^k \exp(k)\,2^{bs}\prod_{\ell=1}^k w_{i_\ell}.
```

To check this, start with a factor $`1/2`$ per occurrence of an
unassigned vertex. If it occurs $`d`$ times, its second-step factor
is at most $`(1-p)/2+pa^d\le(1+ph)/2`$, allowing the possibility
that the demands disagree. The sum of $`d-1`$ over vertices in the
union is at most the sum of the pairwise intersections, hence at
most $`bs`$. The factors $`1+ph`$ multiply to at most $`\exp(k)`$.
At the designated vertex $`v`$ the factor is $`p a^k`$, so even the
crude extra factor $`p2^k`$ suffices.

Since $`2^{bs}=n`$, on $`\mathcal G`$ we get

```math
\mathbb E_2\sum_v T_v
\le 2^k\exp(k)\,p n\sum_v d_v^k
\le 2^k\exp(k)\,p n\,\tau^{k-1}n(8R)
= o(h^k).
```

Here $`\sum_v d_v\le nW`$ and $`\tau^{k-1}\le n^{-3}`$.
All parameters other than $`n`$ are fixed.

### Pairs with large intersections

Fix two long ordinary constraints alive after the first step. Put
$`j=|e\cap f|`$ and $`u=|U_i\cap U_{i'}|`$ for their original
and residual intersection sizes, respectively. Then $`j-2L\le u\le j`$.
For $`u\ge1`$,

```math
\mathbb E_2\bigl[|V_i\cap V_{i'}| x_i x_{i'}\bigr]
\le
2^{-|U_i\cup U_{i'}|}\exp(2)\,u\,(2pa^2)(1-p+2pa^2)^{u-1}.
```

Indeed, sum over a designated free common vertex, use at most
$`(1-p)/2+pa^2`$ for each other common vertex and use the single
factor $`(1+ph)/2`$ elsewhere. The expectation is zero for $`u=0`$.

For large $`n`$, $`2a^2\le2/3`$ and $`pL=o(1)`$. Therefore the
right side is at most

```math
C\,2^{-|U_i\cup U_{i'}|}\,p j\, n^{-Aj/n}.
```

This follows from
$`(1-p/3)^{u-1}\le\exp(p(2L+1)/3-pj/3)`$ and $`P/3\ge A`$.

Now take first-stage expectation, bounding the indicator of
$`\mathcal G`$ and the length restrictions by one after this estimate.
Apply the stopped pair estimate of Section 1. Each ordered edge pair
has four possible sign pairs. The diagonal edge pairs $`e=f`$
contribute at most $`4C p n^{1-A}|H|2^{-n}`$. Consequently

```math
\mathbb E\bigl[\mathbf1_{\mathcal G}\sum_v B_v\bigr]
\le 4C p\bigl(B(J)+n^{1-A}|H|2^{-n}\bigr)=o(h^2).
```

This is where the hypothesis on the weighted intersection sum enters.

## 4. Completing the coloring

By the moment split and Markov's inequality, the probability of
$`\mathcal G`$ together with any $`Y_v>h/4`$ is $`o(1)`$. Combining
with Section 2 gives an outcome with no empty live constraint,
$`\sum_{i\text{ exceptional}} x_i\lt1`$ and ordinary load
$`Z_v^*\le h/2`$ at every vertex. Indeed the first-stage event has
probability at least $`5/8-o(1)`$ and we lose at most $`3/8+o(1)`$.

Assign the remaining vertices independent fair signs. The failure
event $`F_i`$ of a live constraint has probability $`2^{-|V_i|}`$ and is
independent of the joint collection with disjoint free sets.
Use the asymmetric Lovász local lemma on the **ordinary** live
constraints with the numbers $`x_i`$.
They are less than one because all live sets are nonempty. For the
ordinary neighbors of any live $`i`$ in the intersection graph
we have

```math
x_i\prod_{j\sim i}(1-x_j)
\ \ge\ a^{|V_i|}\prod_{v\in V_i}(1-Z_v^*)
\ \ge\ \bigl(a(1-h/2)\bigr)^{|V_i|}
\ \ge\ 2^{-|V_i|}.
```

The first inequality uses the union bound for a product of
complements at each vertex. Repetitions of factors and the possible inclusion
of $`i`$ itself only decrease the product. The last inequality holds
for $`0\le h\le1`$. Thus the probability of avoiding
all ordinary failures is positive.

For clarity, the same local lemma induction bounds the conditional
failure probability of **any** live $`i`$, given avoidance of any
subcollection of ordinary failures excluding $`i`$, by $`x_i`$.
Split the conditioning collection into neighbors and nonneighbors.
The latter do not affect $`F_i`$. The conditional probability of
also avoiding the neighbors is at least the product of $`1-x_j`$
over those neighbors, by applying the induction to one neighbor at
a time, starting with the nonneighbors already avoided. Dividing
the unconditional probability of $`F_i`$ by this product proves the
bound. Positivity of the conditioning events follows in the same
induction since each $`x_j\lt1`$ for live constraints.

Conditioning on avoidance of every ordinary failure, the union bound
now gives conditional probability less than one of any exceptional
failure. This proves the theorem.
