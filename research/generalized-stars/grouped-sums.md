# Lower bounds from sums on disjoint groups

These constructions for [generalized stars](README.md) extend the
[two triples and three pairs](six.md#three-constructions) in uniformity six.
The first improves both the [polynomial formula](small.md#the-formula)
and the [common-index bound](common-index.md) in every uniformity from
seven onward. The second gives an improvement with only two splits in
arbitrarily large uniformities.

Use the [conditional support reduction](reduction.md). Take $`n\ge2r`$
and $`\prod_{i=1}^{r-1}d_i<n`$, since the dense case is already known.
Each time we exhibit an obstructing relation its size gives a lower
bound for the extremal number up to a factor depending only on $`r`$.

## Replacing a coordinate by a sum

In a relation on $`p`$ coordinates over $`\mathbb Z/n\mathbb Z`$, replace
coordinate $`i`$ by a disjoint group of $`k_i`$ coordinates having that sum
modulo $`n`$. Allow $`r-\sum_i k_i`$ additional free coordinates.
The new relation has exactly $`n^{r-p}`$ times the old size. All but one
coordinate of each group can be chosen freely, and then the sum determines
the last one.

When a prefix fixes every member of the groups in a set $`E`$, it fixes
their sums. If just one member of another group $`i`$ remains outside the
prefix, its conditional support is at most the conditional support of sum
$`i`$ given the sums on $`E`$. Indeed its value is a translate of that sum
by a known amount. This observation lets us test an ordering by looking only
at which groups are complete or have one member left.

## Independent sums

Choose $`p`$ groups of sizes $`k_i\ge2`$ with $`\sum_i k_i\le r`$.
Put $`h=r-2p+1`$. Suppose every level from $`\min_i k_i-1`$ through
$`h`$ is a split. Set
```math
 T_i=\min_{k_i-1\le j\le h}d_j.
```
Then
```math
 E_r(n,d)\gg_r n^{r-p}\prod_{i=1}^p T_i.
```
Restrict each sum independently to $`T_i`$ residues. In any ordering,
stop at the first prefix with only one member of some group $`i`$ left.
The prefix length $`j`$ is at least $`k_i-1`$ and at most $`h`$.
Indeed, until this happens at most $`k_i-2`$ members of each group,
and all free coordinates, can have appeared. Test the remaining member
from $`j`$. Its support is at most $`T_i\le d_j`$.

For $`r=7`$ the two groups of sizes $`3,4`$ give
```math
 n^5\min(d_2,d_3,d_4)\min(d_3,d_4)
```
when those three levels split. For example, take $`n=x^{10}`$,
$`d_2=x`$, $`d_3=d_4=x^2`$, $`x\ge2`$ and other degrees one.
The term is $`x^{53}`$. The two triples with a free coordinate give
$`x^{52}`$, the polynomial formula gives $`x^{51}`$ and the earlier
common-index maximum gives $`x^{47}`$. These last two evaluations can
be checked at base two since all the terms are powers of the same base.

Sizes $`2,5`$ give
$`n^5\min(d_1,d_2,d_3,d_4)d_4`$ when levels one through four split.

**Strict gains.** For any $`p\ge2`$ and $`r\ge p(p+1)`$, take
$`p`$ groups of size $`p+1`$, leaving the remaining coordinates free.
Use exactly the splits $`p,\ldots,r-2p+1`$, each of degree $`x\ge2`$.
Write $`L=r-3p+2`$ for their number, $`D=x^L`$ and
$`n=x^{(p+1)L-p+1}`$. The new term is $`n^{r-p}x^p`$. Each previous
term is at most $`n^{r-p-1}D^{p+1}`$, smaller by a factor of at least
$`x`$.

Indeed, for the polynomial formula, if its final rank $`k_r`$ is zero,
all distinguished coordinates cost at most $`D`$ each and there must be
at least $`p+1`$ of them because the first split is at $`p`$. If the
final rank is positive, the test at $`r`$ alone bounds at least
$`r-h=2p-1\ge p+1`$ factors by $`D`$. A common-index term with
parameter $`b`$ requires $`b\ge r-b`$, hence $`b\ge p+1`$, and is
at most $`n^{r-b}D^b`$. Taking $`p=2`$ gives the stated improvements
in every uniformity $`r\ge7`$. The case $`r=6`$ recovers two triples.

## Adjacent splits with one triple and several pairs

Let $`m\ge4`$ be even, $`r=2m-1`$ and $`A=d_{m-1}>1`$,
$`B=d_m>1`$. Other splits are allowed. Put $`D=AB`$ and
$`J=\min(A,B)`$. Then
```math
 E_{2m-1}(n,d)\gg_m n^m D B J^{m-3}.
```
Use one triple and $`m-2`$ pairs. Partition $`D`$ residues into $`A`$
classes of size $`B`$. Within each class choose $`\lfloor B/J\rfloor`$
disjoint subclasses of size $`J`$. Require all group sums to belong to
one class, with all pair sums in one of its subclasses. The triple sum
can be any member of the class. Thus the number of tuples is
```math
 n^m A B \lfloor B/J\rfloor J^{m-2}
 \ \ge\ \tfrac12 n^m D B J^{m-3}.
```
After the first $`m-1`$ positions of an ordering, look at the $`m`$
remaining positions. Call a group with just one remaining member a
singleton at this step.

* If at least two groups are singletons, one remaining member appears
  after position $`m`$. Test it from $`m-1`$ with bound $`AB`$.
* If exactly one group is a singleton, the intact triple must be present
  by parity. The singleton belongs to a pair. Some other pair is complete,
  because if no pair were complete then $`3+1+2(m-3)=2m-2>m`$ positions
  would remain. The complete pair determines the subclass. Test the
  singleton from $`m-1`$ with bound $`J\le A`$.
* If there are no singletons, all nonempty groups in the suffix have
  two members by parity. At least one group is already complete since
  $`m/2<m-1`$. Its sum fixes the class. After position $`m`$, the group
  hit by that position has one member left. Test it from $`m`$ with
  bound $`B`$.

For $`r=7`$ this gives $`n^4(d_3d_4)d_4\min(d_3,d_4)`$ whenever
levels three and four split.

**Strict gains.** Use only these two splits with $`A=B=x\ge2`$ and
$`n=x^{m+2}`$. The new term is $`n^m x^m`$. The [two-split
simplification](common-index.md#strict-improvement-over-the-polynomial-formula)
gives
```math
 F_{2m-1}=\max\{n^{m-1}x^{2m}, n^m x^{m-1}, n^{m-1}x^{2m-1}\}
 =n^m x^{m-1}.
```
Every earlier common-index term has $`b\ge m`$, so is at most
$`n^{m-1}x^{2m}`$. The improvement over their maximum and $`F_{2m-1}`$
is a factor of $`x`$.

## Two triples and a singleton in uniformity seven

There is a further term $`n^4A^2B`$ with $`A=d_3>1`$ and
$`B=d_4>1`$. If $`A<B`$, the suffix term $`n^4B^3`$ suffices.
If $`n<A^2/B`$, the suffix term $`n^3(AB)^4`$ suffices.
In both comparisons we may ignore other splitting levels.

Otherwise take two triples and one separate coordinate. Use
$`\lfloor A/B\rfloor`$ classes, each allowing $`B`$ sums for each
triple and $`A`$ values for the separate coordinate. For each of the
three groups make these classes disjoint across the class indices.
The common index and independent choices within its class give
```math
 n^4\lfloor A/B\rfloor B^2 A\ \ge\ \tfrac12 n^4 A^2 B
```
tuples. The alphabet sizes fit since $`B\lfloor A/B\rfloor\le A`$
and $`A\lfloor A/B\rfloor\le n`$.

Classify the final four positions by their positive group sizes.

* For $`3+1`$ a completed group fixes the class, so test the lone
  member of the other group from position three with bound $`A`$.
* For $`2+1+1`$ a triple with just one member remaining has at most
  $`B\lfloor A/B\rfloor\le A`$ possible sums even before any group
  has been completed. Test that member from position three.
* For $`2+2`$ the separate coordinate fixes the class. The group hit
  by position four has one member left, with support at most $`B`$
  given that prefix.

For example, at $`n=x^{10}`$, $`A=x^3`$, $`B=x`$, $`x\ge2`$, with no
other splits, this gives the term $`x^{47}`$. Both the polynomial
formula and the preceding triple-and-pairs term are smaller.

## Finite checks

With Python 3.10 or newer, run `python3 grouped_sums_check.py` in
this directory. The [checker](grouped_sums_check.py) tests 78,590
coordinate orders of 37 independent group patterns through uniformity
seven. For the one-triple construction it checks 5,425 suffix patterns
including the group at the next position, up to permutation of the pairs,
for even $`m`$ through 64. Trying $`2\le A,B\le7`$ gives 195,300 tests.
It also checks 534 parameter comparisons for the strict-gain examples,
including 18 direct evaluations of the [polynomial formula](examples.py).
The larger examples use the bounds and two-split simplification above.
The arguments here are written proofs.

Clear1nsight used OpenAI Codex for the constructions and finite checks.
