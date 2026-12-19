# How many triangular cacti can Skolem pivots label?

This answers Questions 1 and 2 of
[Dyer, Payne, Shalaby and Wicks (2012), §5, pp. 169–170](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=19).
[Question 3](classification.md) concerns the individual configurations.
The [construction with a linear bound](linear.md)
uses a larger set of operations.

## Statements

A triangular cactus is a connected graph whose blocks are triangles.
Its order $`n`$ here is the number of triangles. It has $`2n+1`$ vertices
and $`3n`$ edges. Call the number of triangles at a vertex its incidence
count. A graceful labelling injects the vertices into $`0,\ldots,3n`$
and uses each difference from $`1`$ through $`3n`$ exactly once. In a
near-graceful labelling the top label allowed and the top required
difference are both raised by one, so the differences are
$`1,\ldots,3n-1,3n+1`$.

1. Let $`T(n)`$ count triangular cacti up to isomorphism and $`S(n)`$
   count those that can be labelled by Skolem sequences and their
   pivots. **The limit is zero.** In fact $`S(n)/T(n)=O(\theta^n)`$ for
   some $`\theta<1`$. This remains true if up to $`\epsilon n`$ triangles
   are exempted from the rules below, for some absolute $`\epsilon>0`$.
   The result holds also when counting graphs on a fixed labelled
   vertex set.
2. **No collection of sequences suffices.** For every $`n=4m`$ with
   $`m\ge5`$ there is a Dutch windmill of order $`n`$ with exactly $`n/4`$
   pendant triangles outside the reach of pivots. Even the union over
   all sequences and all pivot counts misses it.

Question 2 uses the phrase “with $`n/4`$ pivots” for the windmills.
We take this as the corresponding number of pendant triangles to
be produced by pivoting, as in Definition 2.5 and the discussion of
Corollary 4.2. The obstruction also applies if $`n/4`$ counts pivots
available in a sequence and the target is all windmills. If the
question is restricted by definition to graphs already obtained from
such sequences by pivoting, the union of those sequences covers that
restricted set tautologically. The negative result concerns coverage
of the underlying graph configurations.

## The two pivot rules and a local obstruction

Use either an ordinary or a hooked Skolem sequence. Its pairs
$`(a_i,b_i)`$ satisfy $`b_i-a_i=i`$, $`1\le i\le n`$. They partition the
positions $`1,\ldots,2n`$ in the ordinary case. In the hooked case
position $`2n`$ is replaced by $`2n+1`$. A base triple for index $`i`$ is

```math
 \{0,n+a_i,n+b_i\}\quad\text{or}\quad\{0,i,n+b_i\}.
```

Either choice gives the same three absolute differences. A pivot
translates the triple by $`i`$. See the
[2012 paper, Definitions 2.8–2.10 and pp. 158–161](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=5).
In particular the second form occurs in the single-pendant argument
on p. 159. We allow either choice separately at every index and
impose no extra compatibility conditions. This enlarges the class
for our upper bound. A common reflection or translation of the
whole labelling can be undone first.

An exceptional triangle may have any labels at all. The remaining
triangles must use distinct indices, each with one of the two base
triples or its pivot. This convention also covers replacing some
pivots by arbitrary translations. The paper of
[Alkasasbeh, Dyer and Shalaby, p. 23](https://arxiv.org/pdf/2006.16396v2#page=23)
distinguishes that generalization from ordinary pivoting.

Call a triangle **heavy** if all three vertices have incidence count
at least three. Without exceptions every heavy triangle must contain
the vertex labelled $`0`$. Indeed each pivoted triple of index $`i`$
contains the small label $`i`$. Among all the permitted triples that
label occurs at most twice. One occurrence is at index $`i`$ and the
only possible other one is $`2j`$ from the second pivoted form at
$`j=i/2`$. The terms involving $`n+a_j`$ or $`n+b_j`$ all exceed $`n`$.
Injectivity identifies occurrences of a label with triangles at the
same vertex.

Consequently if there are $`e`$ exceptional triangles, every heavy
triangle either contains $`0`$ or meets some exceptional triangle.
For any vertex-disjoint collection of heavy triangles its size is
therefore at most

```math
 1+3e.
\tag{1}
```

This counts an exceptional triangle in the collection as meeting
itself. Each exception has just three vertices. For the first base
form alone every pivoted triangle even has a vertex in no other
triangle when $`e=0`$.

## A large hub must get zero

Here there are no exceptions. Suppose $`n\ge12`$, $`m\le n/4`$ and
a vertex belongs to $`n-m`$ triangles. Its label in the pivot rules
must be zero.

A positive label at most $`n`$ occurs at most twice. For a label
$`M=n+C>n`$ there are three possible sources.

* An original position $`n+a_i`$ or $`n+b_i`$, at most once in total.
  This includes the surviving $`n+a_i+i=n+b_i`$ in a pivot.
* The value $`2i`$ in a second-form pivot, at most once.
* A shifted endpoint $`n+b_j+j`$, which requires $`b_j=C-j`$ and
  $`a_j=C-2j`$.

If $`M=2i`$ for some index, then $`C\le n`$ and $`2j<C`$ in the
third case. The total is at most $`2+\lfloor(n-1)/2\rfloor<n-m`$.
Otherwise the second source is absent. Two indices $`j,2j`$ cannot
both contribute to the third source since that would give
$`a_j=b_{2j}`$. Among $`1,\ldots,n`$ take
the disjoint pairs $`(u,2u)`$ for odd $`u\le n/2`$, and also $`(4,8)`$.
At least $`\lfloor(n+2)/4\rfloor+1`$ indices are excluded. For
$`n\equiv2,3\pmod4`$ this is at least $`m+2`$. For
$`n\equiv0,1\pmod4`$ the sequence is ordinary and $`j=n`$ is
impossible since $`C\le2n`$ and $`2j<C`$. This index is in none of
the displayed pairs, so again at least $`m+2`$ indices are excluded.
Even with the original position this gives at most $`n-m-1`$
occurrences. This proves the assertion.

## Explicit failure at one quarter

Start with $`3m`$ triangles through a common vertex, the hub. At a
non-hub corner of one vane attach a new triangle. Attach two
triangles at each of its two fresh vertices. Each attachment
introduces two fresh vertices. Place the remaining $`m-5`$ triangles
at a corner of a different vane. For $`m\ge5`$ this is a cactus of
order $`4m`$. Its hub is the unique largest windmill centre since
every other vertex belongs to at most $`m+1`$ triangles. Exactly
$`m`$ triangles are pendant in the sense of Definition 2.5.

Zero must be at the hub. Thus the new triangle uses a pivoted triple
of some index $`i`$. Neither of the two fresh corners can take $`i`$
since each has incidence three. The old corner is shared with a
vane, which uses an unshifted triple. Such a triple cannot contain
$`i`$ since its index is different. This proves the negative answer
to Question 2 for every $`m\ge5`$ without imposing any upper bound on
the number of available pivots. It gives no obstruction to other
graceful labellings.

### Finite supplement for the two readings of the pivot count

Here the construction may use both base forms. These small-order
computations refine the boundary. The negative answer above and
both asymptotic results are independent of them.

* **Exactly $`m`$ pivots used, at least $`m`$ available.** For
  $`m=1,2,3,4`$ there are respectively $`1,4,11,38`$ types at
  $`n=4m`$ by the [classification](classification.md).
  The 54 certificates in [`quarter_examples`](check.py)
  give them all. Each first word lists the left positions
  $`a_i`$ in order. Each subsequent word specifies the shifted
  indices to the left of the colon and the second-form indices
  to its right. Digits are in base 32 and a dash means the empty
  set. The checker verifies the partition of positions, pairwise
  compatibility, vertex identifications, all differences and
  equality with the set of types grown directly.
* **Exactly $`m`$ pivots available.** At $`m=1`$ the sequence with
  left positions $`7,2,3,1`$ works. At $`m=2,3,4`$ the
  [exhaustive tests](check.py) give counterexamples even without
  requiring compatibility. The hub must be zero in these cases.
  Indeed a nonzero label occurs at most $`m+2<3m`$ times with just
  $`m`$ pivots available, by the three sources counted above.
  Consequently all available pivots must be used.

Here is the elimination in the last three tests. For $`m=2,4`$ take
all $`m`$ pendants at one vane corner. Its label has incidence at
least three, so write it as $`n+C`$, where $`1\le C\le2n`$.
The vane already uses the original position $`C`$. Every pivot
therefore has $`a_i=C-2i`$ except possibly a single index with
$`2i=n+C`$. For this exception try all $`1\le a_i\le 2n-2i`$.
Discard overlaps and any use of position $`C`$ on a pivot.
The remaining indices must all be nonpivots. The search tries
each free pair $`(a,a+i)`$ with $`2n-2i\lt a\le2n-i`$ for the next
index. No completion survives.

For $`m=3`$ put one pendant at one corner of a vane and two at
its other corner. Trying the free pairs for indices in increasing
order yields 31 Skolem sequences of order 12 with exactly three
available pivots. For each, try both base forms for each pivot.
The three shifted triples must have eight distinct labels in their
union. For every nonpivot, try each base form as the supporting
vane. Each shifted triple must meet its two non-hub corners in
exactly one label, with multiplicities one and two. None does so.

## Exponential estimate for Question 1

Let $`F`$ be a triangle with two additional triangles attached
separately at each of its three vertices, using fresh vertices.
This seven-triangle cactus has a heavy central triangle. Root $`F`$
at one vertex of that central triangle.

In an arbitrary cactus, root at a vertex and orient the incidence tree away from the root.
The incidence tree has the graph vertices on one side and triangles
on the other, adjacent by membership. It is a tree by the block
structure, or by connectedness and the count of $`3n`$ incidences on
$`3n+1`$ nodes. At each vertex count an occurrence if the full
descendant cactus there is the rooted $`F`$ above. Two such occurrences
cannot be nested, since both have exactly seven triangles. They are
vertex-disjoint, and the central triangle stays heavy in the full
graph. Let $`X`$ count occurrences.

For the unmarked rooted decomposition see
[Leroux (2004), equation (51)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r32/pdf#page=21).
For unlabelled vertex-rooted cacti write

```math
 R(z,u)=\sum_C z^{|C|}u^{X(C)},\qquad R(z)=R(z,1).
```

Include the one-vertex cactus. The root carries an unordered
multiset of triangles. Each has an unordered pair of vertex-rooted
cacti at its two other corners. It follows that

```math
\begin{aligned}
 R(z,u)&=\exp\left(\frac z2 R(z,u)^2+H(z,u)\right)+(u-1)z^7,
\\ H(z,u)&=\frac z2 R(z^2,u^2)
 +\sum_{j\ge2}\frac{z^j}{2j}
   \left(R(z^j,u^j)^2+R(z^{2j},u^{2j})\right).
\end{aligned}
\tag{2}
```

For the pair, average over the identity and the transposition.
For the multiset, a type of weight $`w`$ contributes
$`(1-w)^{-1}`$, whose logarithm is $`\sum_{j\ge1}w^j/j`$.
This explains the powers of $`u`$ as well as $`z`$. The correction for
an occurrence at the root is exactly $`(u-1)z^7`$, since $`F`$ has no
proper occurrence of itself.

For vertex-labelled cacti take the same series but divide the number
of rooted labelled objects at order $`n`$ by $`(2n+1)!`$. Equivalently
weight each rooted type by the reciprocal of its rooted automorphism
count. In this convention (2) holds with $`H=0`$ and correction
$`(u-1)c z^7`$, where $`c=1/|\mathrm{Aut}(F)|`$ for the rooted $`F`$.
Indeed unordered pairs now have the factor $`1/2`$ and a set of $`j`$
branches has the factor $`1/j!`$, by distributing distinct vertex
names. Use $`c=1`$ for unlabelled counting.

### The marked series has larger radius

Here are details for both conventions. Let $`\rho`$ be the radius of
$`R(z)`$. It is positive. Ordering the branches and the two children in
each branch gives an encoding by plane rooted trees with $`2n`$ edges
and with children paired consecutively. The number of these trees is
at most $`16^n`$. For $`0\lt r<\rho`$ equation (2) gives

```math
 R(r)\ge \exp(rR(r)^2/2).
```

Thus $`r\le2\log R(r)/R(r)^2\le1/e`$, and $`R(r)`$ stays bounded as
$`r\uparrow\rho`$. In particular $`R(\rho)<\infty`$ and $`\rho<1`$.
The series defining $`H(z,u)`$ for $`0\le u\le1`$ is analytic on
$`|z|<\sqrt\rho`$, by domination on compact subsets. Differentiate
(2) for $`u=1`$ to get

```math
 (1-rR(r)^2)R'(r)=R(r)\bigl(R(r)^2/2+H_z(r,1)\bigr)>0 .
```

It follows that $`\rho R(\rho)^2\le1`$.

Now fix $`u=1/2`$ and put $`B=R(\rho,u)`$. Coefficient comparison gives
$`B+c(1-u)\rho^7\le R(\rho)`$, since at least the contribution of $`F`$
has decreased. The derivative of the right side of (2) in its
unknown $`R(z,u)`$ at $`(\rho,B)`$ is

```math
 \rho B\bigl(B+c(1-u)\rho^7\bigr)<1.
```

The analytic implicit function theorem continues $`R(z,u)`$ across
$`\rho`$. The branch agrees with the original one just to the left by
continuity and local uniqueness. Pringsheim's theorem for nonnegative
coefficients implies that its radius is strictly larger than $`\rho`$.

### From radii to proportions

Write $`r_n=[z^n]R(z)`$. A root with one triangle gives
$`r_{a+b+1}\ge r_a r_b/2`$. Therefore $`r_{j-1}/2`$ for $`j\ge1`$ is
supermultiplicative. Fekete's lemma and the radius formula give
$`\lim r_n^{1/n}=1/\rho`$, including a lower bound at every sufficiently
large order.

Choose $`s>\rho`$ inside the radius of $`R(z,1/2)`$ and choose
$`\epsilon>0`$ so small that $`2^{3\epsilon}\rho\lt s`$. By (1), every
rooting of an object labelable with at most $`\epsilon n`$ exceptions
has $`X\le1+3\epsilon n`$. The total rooted weight of all these objects
at order $`n`$ is at most

```math
 2^{1+3\epsilon n}s^{-n}R(s,1/2).
```

Divide by $`r_n`$. The resulting ratio is exponentially small.
For unlabelled objects forgetting the root costs at most a factor
$`2n+1`$ in the ratio. For labelled objects the same factor occurs on
both sides and cancels. This proves Question 1 and the stronger
exception estimate.
