# Successive suffixes from conditional entropy on smaller sets

A partial result for [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893) on [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28).
Use the [generalized stars](README.md), their [conditional support reduction](reduction.md),
and the [earlier successive suffix estimate](suffix-entropy.md).
In particular the constants in the hypergraph comparison can depend on the rank $`r`$.

Consider first **exactly two splitting levels** $`a\lt b`$, with $`A=d_a`$,
$`B=d_b`$, $`D=AB\lt n`$, $`g=b-a`$, $`m=r-a`$ and $`c=m-g`$.
Throughout use $`n\ge2r`$ for the Turán number $`E_r`$. Write $`M_r`$ for
the maximum size of an obstructing relation in $`[n]^r`$.

**Two splits near the middle.** Suppose
```math
 g\ge2,\qquad m=(g+1)^2,\qquad a\ge m-1,\qquad
 A^{2g-1}\ge(n/D)^{g^2}.
```
Then
```math
 \frac{n^a D^m}{(2r)^a}\le M_r\le n^a D^m,\qquad
 E_r(n,d)\asymp_r n^a D^m.
```
If $`n/D`$ is a prime power at least $`r`$, the relation maximum is
exactly $`n^a D^m`$. This includes $`r=2m-1`$, where the first split is
at the last position before the middle. The earlier successive suffix
criterion required $`A\ge(n/D)^g`$. Here the exponent is $`g^2/(2g-1)`$,
a fraction $`g/(2g-1)`$ of the earlier exponent.

**General long suffixes.** The same conclusions hold whenever
```math
 m\ge3g+2,\qquad a\ge m-1,\qquad
 A^{m+g^2-g-2}\ge(n/D)^{g(m-g-1)}.
```
The proof gives an upper bound for arbitrary split positions. Its
key step finds a set of just $`2g+2`$ points carrying at least $`g+1`$
times the loss forced by a single failure of safety. We can then count the
conditional loss on the remaining points as well.

## The numerical bound

For a step between consecutive splits write $`D=AB\lt n`$ where
$`A`$ is the degree at the earlier split and $`B`$ is the product
from the later split through the end. Use
```math
 \delta=\log(n/D),\qquad \alpha=\log A,\qquad
 \beta=\log(n/B)=\delta+\alpha,\qquad
 \rho=\min(\delta,\alpha/g).
```
Write $`m`$ for the number of coordinates remaining after the earlier split,
$`g`$ for the distance to the later split, and $`c=m-g`$.
Define
```math
 L=
 \begin{cases}
 (g+1)\beta+(m-2g-2)\rho,&m\ge3g+2,
 \\ \min(g+1,c)\beta,&m\le3g+1.
 \end{cases}
```
Always $`L\le c\beta`$, since $`\rho\le\beta`$.

For two splits the bound is
```math
 M_r\le n^r \exp\big(-\min\{\min(a+1,m)\delta,L\}\big).
```
In particular when $`a\ge m-1`$ and $`L\ge\min(m\delta,c\beta)`$, the
order is $`\max\{n^a D^m,n^b B^c\}`$ by the two suffix constructions.

For an arbitrary list with split indices $`i_1\lt\dots\lt i_k`$, let
$`Q_j=\prod_{h=j}^k d_{i_h}`$, $`m_j=r-i_j`$ and $`\delta_j=\log(n/Q_j)`$.
Assume $`k\ge1`$ and $`Q_1\lt n`$. At each $`j\lt k`$ use the bound
$`L_j`$ above with $`A=d_{i_j}`$, $`B=Q_{j+1}`$, $`m=m_j`$, $`g=i_{j+1}-i_j`$ and $`c=m_{j+1}`$.
Then
```math
 M_r\le n^r\exp\big(-\min\{\min(i_1+1,m_1)\delta_1,L_1,\ldots,L_{k-1}\}\big).
```
The minimum uses just the first entry for one split.
If $`i_1\ge m_1-1`$ and $`L_j\ge m_j\delta_j`$ at each step, then
$`L_j\le m_{j+1}\delta_{j+1}`$ gives $`L_j\ge m_1\delta_1`$.
Thus the same relation bounds and Turán order as in the displayed
family hold with $`a=i_1`$, $`D=Q_1`$ and $`m=m_1`$.

### Comparison for every list

The new upper bound is at least as strong as the
[earlier successive suffix estimate](suffix-entropy.md#theorem).
That estimate uses the same initial term and, for every gap,
the two losses $`m\delta`$ and $`\chi=\delta+(m-1)\alpha/g`$.
Its remaining final suffix term has loss $`m_k\delta_k`$.
It is enough to check $`L\ge\min(m\delta,\chi)`$ at every step.
Indeed the upper bound decreases as the minimum of the losses grows.

Write $`\min(m\delta,\chi)=\delta+(m-1)\rho`$. We have
$`\beta\ge\delta+g\rho`$ and $`\beta\ge2\rho`$.

* For $`m\ge3g+2`$, bound one copy of $`\beta`$ below by $`\delta+\rho`$
  and the other $`g`$ copies by $`2\rho`$ each. Adding the remaining
  $`(m-2g-2)\rho`$ gives $`\delta+(m-1)\rho`$.
* For $`m\le3g+1`$, both choices in the minimum suffice.
  We have $`c\beta\ge\delta+g\rho+(c-1)\rho`$ and
  $`(g+1)\beta\ge\delta+g\rho+2g\rho\ge\delta+(m-1)\rho`$.

In fact $`L\le c\beta`$ already incorporates the next suffix loss.
For a single split the initial term includes the final suffix.
More generally, whenever $`i_1\ge m_1-1`$ and each $`L_j`$ is at least
$`\min_h m_h\delta_h`$, the suffix constructions give the matching order
$`\max_h n^{i_h} Q_h^{m_h}`$.

## A loss bound on every remaining set

We use the following elementary fact. Let $`f`$ be a nondecreasing
supermodular function with $`f(\varnothing)=0`$. Suppose every $`d`$-subset
of an $`s`$-set has value at least $`d\lambda+e`$, where $`1\le d\le s`$
and $`e\ge0`$. The whole set has value at least $`s\lambda+e`$.
Indeed, if more than $`d`$ points remain, process any $`d`$ of them
in order. One point has increment at least $`\lambda`$. By
supermodularity its increment when processed last is at least as
large. Reserve it for that position and repeat on the smaller set.
The final $`d`$ points give the extra term $`e`$.

Let $`w`$ be any such function on a finite set $`U`$, writing
$`w(X\mid P)=w(X\cup P)-w(P)`$ for disjoint sets and omitting singleton
braces. Suppose $`1\le g\lt |U|`$, $`w(x)\le h`$ for all $`x\in U`$ and for every $`g`$-set
$`Y\subseteq U`$ some $`x\in U\setminus Y`$ satisfies
```math
 w(x\mid Y)\ge\beta.
```
Call $`x`$ a witness for $`Y`$. Put
$`\eta=\min\{\beta/(g+1),(\beta-h)/g\}`$, and take $`\beta>0`$.

**Lemma.** For any $`R\subseteq U`$ of size $`s\ge g`$,
```math
 w(R\mid U\setminus R)\ge s\eta.
```

We can suppose $`\eta>0`$. Use induction on $`s`$. Write $`P=U\setminus R`$
and $`f(T)=w(T\mid P)`$ on subsets of $`R`$. For a $`g`$-set $`Y\subseteq R`$
with a witness $`z\in P`$ we have
```math
 f(Y)\ge w(Y\mid z)=w(Y)+w(z\mid Y)-w(z)\ge\beta-h\ge g\eta.
```
If all $`g`$-sets in $`R`$ have such witnesses, the averaging fact gives
the lemma. This includes $`s=g`$. Otherwise take a witness $`x\in R`$
for some $`g`$-set in $`R`$. Its union with $`x`$ has $`f`$-value at least
$`\beta\ge(g+1)\eta`$. This suffices for $`s=g+1`$. If $`s\ge2g+1`$,
process these $`g+1`$ points first and apply induction to the remainder,
with all processed points in its conditioning set.

It remains to handle $`g+2\le s\le2g`$. Suppose $`f(R)\lt s\eta`$.
As $`x`$ is a witness, its last increment is at least $`\beta`$. Thus,
writing $`Z=R\setminus\{x\}`$, we have
```math
 f(Z)\lt(s-g-1)\eta\lt g\eta.
```
Every $`g`$-subset of $`Z`$ must have $`x`$ as its witness. A witness in
$`P`$ would already cost $`g\eta`$, and one in $`Z`$ would cost $`\beta`$.
Conversely every $`g`$-set in $`R`$ containing $`x`$ has its witness
in $`P`$. Indeed if it had a witness $`z\in Z`$, we could first
use $`g`$ points avoiding both $`x,z`$ to charge $`x`$ and finally
charge $`z`$, obtaining $`2\beta\gt s\eta`$.

If $`f(x)\ge\eta`$, every $`g`$-set $`Y\subseteq Z`$ satisfies
$`f(Y\mid x)\ge w(Y\mid x)\ge\beta-h\ge g\eta`$. Averaging gives
$`f(R)\ge f(x)+(s-1)\eta\ge s\eta`$.
If $`f(x)\lt\eta`$, every $`(g-1)`$-set $`T\subseteq Z`$ satisfies
$`f(T\mid x)\ge g\eta-f(x)`$ by the witness in $`P`$ for $`T\cup\{x\}`$.
Here $`g\ge2`$. Apply the same fact with $`d=g-1`$, $`\lambda=\eta`$ and
$`e=\eta-f(x)`$. This gives
```math
 f(R)\ge f(x)+(s-1)\eta+(\eta-f(x))=s\eta.
```
Both cases contradict the supposition.

## A small set carrying many witness losses

Keep the witness hypothesis on $`U`$. For $`P\subseteq U`$ with
$`p=|P|>g`$, call $`P`$ closed if every $`g`$-subset of $`P`$ has a witness
in $`P`$. Then
```math
 w(P)\ge\min(g+1,p-g)\beta.
```
Indeed, consider all $`T\subseteq P`$ for which
$`w(x\mid P\setminus T)\lt\beta`$ for every $`x\in T`$. By supermodularity
this family is union-closed and it contains the empty set. A member
of size $`p-g`$ would leave its complement without a witness in $`P`$.
By the [set selection fact](large.md#a-set-selection-fact) of
[PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920)
with target size $`p-g`$, some set of $`\min(g+1,p-g)`$ points contains
no nonempty member of the family. Process its complement in $`P`$ first.
While a nonempty set $`T`$ remains, some $`x\in T`$ has increment
at least $`\beta`$ given $`P\setminus T`$. Process it next and repeat.
This proves the inequality.

**Block lemma.** If $`|U|\ge2g+2`$, there is an $`S\subseteq U`$ with
```math
 |S|=2g+2,\qquad w(S)\ge(g+1)\beta.
```
Start with any $`g+1`$ points. At step $`k`$ we have a set $`P`$ of
$`g+1+k`$ points with $`w(P)\ge k\beta`$. For $`0\le k\le g`$ add one
point as follows.

* If $`P`$ is closed, the preceding inequality already gives
  $`w(P)\ge(k+1)\beta`$. Add any point of $`U\setminus P`$.
* Otherwise some $`g`$-set $`Y\subseteq P`$ has no witness in $`P`$.
  Its witness $`x`$ in $`U`$ lies outside $`P`$, so adding $`x`$ gains
  $`w(x\mid P)\ge w(x\mid Y)\ge\beta`$.

After $`g+1`$ steps we have the required set.

For odd $`g`$ the size $`2g+2`$ in this lemma is necessary in general.
Partition $`2g+2`$ points into pairs and let $`w(T)`$ be
$`\beta`$ times the number of complete pairs in $`T`$. This function is
nondecreasing and supermodular. Every $`g`$-set has an unpaired point
whose mate is a witness. Reaching $`(g+1)\beta`$ requires at least
$`2g+2`$ points. This example concerns the block size alone.

## Extending a safe suffix

Take a uniform tuple in a nonempty obstructing relation $`R`$ with
coordinate set $`V`$. Write $`H`$ for conditional entropy in natural units.
Call $`U\subseteq V`$ safe at $`D`$ when $`H(x\mid V\setminus U)>\log D`$
for all $`x\in U`$. Suppose $`U`$ is safe at $`D=AB`$, has size $`m`$,
and has no $`c`$-subset safe at $`B`$. Write $`O=V\setminus U`$ and put
```math
 w(T)=|T|\log n-H(T\mid O)\quad(T\subseteq U).
```
This nondecreasing supermodular function vanishes at the empty set.
Every singleton has value below $`\delta`$, and every $`g`$-set $`Y`$
in $`U`$ has a witness with $`w(x\mid Y)\ge\beta`$ because
$`U\setminus Y`$ fails safety at $`B`$.
The total loss $`r\log n-\log|R|`$ is at least $`w(U)`$. We show
$`w(U)\ge L`$.

The whole set $`U`$ is closed, so $`w(U)\ge\min(g+1,c)\beta`$.
For $`m\ge3g+2`$, use the block lemma first. Its complement has
$`m-2g-2\ge g`$ points. Apply the remaining-set lemma to this
complement with $`h=\delta`$. Since $`\beta\ge(g+1)\rho`$ and
$`\beta-\delta\ge g\rho`$, we have $`\eta\ge\rho`$ and hence
```math
 w(U)=w(S)+w(U\setminus S\mid S)
 \ge(g+1)\beta+(m-2g-2)\rho=L.
```

The safety assumption matters here. For example take $`n=32`$, $`A=4`$,
$`B=2`$, $`r=9`$, $`a=1`$ and $`b=3`$. Take one free coordinate outside
$`U`$ and eight independent coordinates in $`U`$, three with two values
and five with all $`32`$ values. The resulting product relation obstructs
every order, since some restricted coordinate always follows the
first split. Every six-set in $`U`$ fails safety at $`B`$. The set $`U`$
itself fails safety at $`D=8`$. In bits $`\delta=2`$, $`\beta=4`$ and
$`w(U)=12\lt L=14`$.

The bound for the relation now follows as in
[successive suffixes](suffix-entropy.md#the-order).
If the total loss were below the claimed minimum, then every
$`\min(i_1+1,m_1)`$-set would contain a nonempty set safe at $`Q_1`$.
Otherwise processing the complementary coordinates first gives
$`\min(i_1+1,m_1)`$ increments of loss at least $`\delta_1`$.
The set selection fact gives a safe $`m_1`$-set. The bound just proved
then gives nested sets of sizes $`m_j`$ safe at $`Q_j`$. Use these
as the suffixes in one order. Each target after $`i_j`$ has
conditional entropy greater than $`\log Q_j`$ given the prefix through
$`i_j`$. Its maximum conditional support therefore exceeds $`Q_j`$,
which is at least the tested product. All tests fail, a contradiction.

The [polynomial suffix constructions](suffix-entropy.md#explicit-factor-and-exact-relation-maximum)
give the lower bound including the explicit constant and finite-field
equality. The [relation reduction](reduction.md) transfers the order
to the Turán number.

## The threshold for long suffixes

When $`m\ge3g+2`$, the formula reaches the first suffix loss precisely when
```math
 L\ge m\delta
 \quad\Longleftrightarrow\quad
 g(m-g-1)\delta\le(m+g^2-g-2)\alpha.
```
For $`\alpha\le g\delta`$, substitute $`\rho=\alpha/g`$, multiply by
$`g`$ and collect terms. For $`\alpha\ge g\delta`$, both inequalities
hold because $`\rho=\delta`$, $`\beta\ge2\delta`$ and
$`m+g^2-g-2\ge m-g-1`$. Exponentiating gives the general degree
condition above. When $`m=(g+1)^2`$ and $`g\ge2`$, we have $`m\ge3g+2`$.
Dividing both sides by $`g+1`$ leaves $`g^2\delta\le(2g-1)\alpha`$.

More generally if $`m=(1+o(1))g^2`$ as $`g\to\infty`$, the ratio
of the new sufficient exponent on $`n/D`$ to the earlier $`g`$ is
```math
 \frac{m-g-1}{m+g^2-g-2}\longrightarrow\frac12.
```
The equivalence above concerns this particular upper bound. The
optimal degree range for the first suffix to give the order could
be larger.

**A rank-fifteen example.** For integers $`z\ge2`$, take $`a=7`$, $`b=9`$,
$`A=z^8`$, $`B=z`$ and $`n=z^{14}`$. Then $`g=2`$, $`m=8`$ and $`c=6`$.
In units of $`\log z`$ we have $`\delta=5`$, $`\beta=13`$, $`\rho=4`$,
so $`L=3\cdot13+2\cdot4=47\ge40=m\delta`$.
The order divided by $`n^{15}`$ is $`z^{-40}`$.
The previous suffix upper bound is $`z^{-33}`$ after normalization.
The two pivots of the [recursive bound](chains.md) give $`z^{-39}`$
and $`z^{-12}`$, so that bound is $`z^{-39}`$.
The first suffix construction attains the new order.

**A family at the threshold.** For integers $`z\ge2`$, $`g\ge2`$ take
```math
 m=(g+1)^2,\qquad a=m-1,\qquad b=a+g,\qquad
 A=z^{g^2},\qquad B=z,\qquad n=z^{g^2+2g}.
```
Here $`\delta=2g-1`$ and $`\beta=g^2+2g-1`$ in units of $`\log z`$.
After division by $`n^r`$ the new upper bound is $`z^{-t}`$ for
$`t=(2g-1)m`$. This is the exact normalized relation maximum whenever
$`z`$ is a prime power with $`z^{2g-1}\ge r`$.

The [previous suffix estimate](suffix-entropy.md) gives exponent
$`\delta+(m-1)g=t-(m-1)(g-1)`$. In the [recursive bound](chains.md)
the first pivot gives exponent $`\min(t,(g+1)\beta)=(g+1)\beta`$
and the second gives $`\min(c\delta,2g^2)=2g^2`$. Since
```math
 2g^2\lt(g+1)\beta=t-g(g^2-1)\lt t,
```
even the better pivot leaves a factor $`z^{g(g^2-1)}`$.
The [large-product bound](large.md) has normalized error $`z^{-4g}`$.
The [trailing-level test](trailing.md#two-splits) requires $`r>2b`$,
whereas here $`r=2m-1\lt2b`$. These comparisons use only the two
listed splitting levels.

## Checks and scope

### Lean verification

The Lean statements use the namespace `Stars.Smaller` and the
existing finite relation and hypergraph maxima.

* [The conditional loss lemma](SuffixSmallerLoss.lean) uses a
  [deterministic averaging argument](SuffixSmallerAverage.lean) on
  [conditioned losses](SuffixSmallerSets.lean). It accepts any
  nonnegative $`\eta`$ with $`(g+1)\eta\le\beta`$ and $`g\eta+h\le\beta`$.
* [The closed-set argument](SuffixSmallerClosed.lean) proves the
  block lemma and combines it with the conditional loss bound.
  [Safe suffixes](SuffixSmallerStep.lean) and
  [their common order](SuffixSmallerChain.lean) give
  [the general relation bound](SuffixSmallerRelation.lean).
  This accepts any common lower bound on the initial and adjacent
  losses. Choosing their minimum gives the formula above.
* [The rate](SuffixSmallerDefs.lean), [its comparison with the earlier
  bound](SuffixSmallerArithmetic.lean) and [the long and square
  criteria](SuffixSmallerFamily.lean) give the numerical estimates.
  [The upper bounds](SuffixSmallerBounds.lean) include the two-volume
  test, the first-suffix criterion for any list and `long_upper`
  with integer powers $`n^{g(m-g-1)}\le A^{m+g^2-g-2}D^{g(m-g-1)}`$.
* [The polynomial lower bounds](SuffixSmallerBoundsLower.lean) and
  the results for [long](SuffixSmallerBoundsLong.lean) and
  [square](SuffixSmallerBoundsMax.lean) suffixes give finite relation
  and Turán bounds. The exact relation statements take a field
  of the required size as an input.

The asymptotic comparison, the examples and the necessity of the
block size for odd gaps are written arguments.

### Independent calculations

Run `python3 -I -B two_check.py` with Python 3.10 or newer.
The [standard-library checker](two_check.py) tests 36,162 arithmetic
cases, the rank-fifteen example, 149 square suffixes, the pair
construction and the failure without safety. For losses from
projections of three independent bits and from sums of uniform
matroid rank deficits, it tests 45,303 witness systems with positive
witness margin, 7,349,181 remaining sets, 11,974 instances of the
block lemma and 34,786 closed sets. These are regression checks.
The order for arbitrary pairs of splitting levels remains open here.

The set selection fact uses the Frankl–Katona intersection lemma
as in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).
The transfer, suffix constructions and entropy framework are the
earlier work linked above. The bounds on arbitrary remaining sets
and on the smaller set carrying the witness losses yield the
improvements here.
