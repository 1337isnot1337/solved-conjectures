# A quadratic lower bound for the zero-or-two problem

**Theorem.** For every $`n\ge r+1`$ and $`r\ge2`$ there is an
$`r`$-graph on $`n`$ vertices with at least

```math
\frac{1}{800 r^2}\binom nr
```

edges in which every $`r+1`$ vertices span either zero or two edges.
As $`r\to\infty`$ the factor $`1/800`$ can be replaced by
$`3/(2e)-o(1)`$, uniformly in $`n`$.

[Frankl and Füredi, Problem 1, p. 328](https://users.renyi.hu/~furedi/PUBS3/furedi_028_frankl_exact-3-graphs.pdf#page=6)
ask for the maximum. [Jain, Luo and Mubayi, Theorem 2 and §4](https://arxiv.org/pdf/2606.20367v1)
give a lower bound of order $`r^{-3}`$ and ask which allowed counts
permit density at least of order $`r^{-2}`$. The theorem reaches this
scale already for $`\{0,2\}`$. The upper bound on limiting density is
$`1/r`$. The asymptotic order is still open.
The last section also gives a lower bound of order $`r^{-1-1/k}`$
when the allowed numbers are $`0,2,\ldots,2k`$ with $`k`$ fixed.

## The construction

Choose an odd prime $`p`$ and give the vertices labels in
$`\mathbb F_p`$. We call the vertices with a given label a class.
An $`r`$-set $`E`$ can be an edge only if every occupied class has
one or two vertices in $`E`$. Let $`P`$ be its set of occupied labels
and $`D\subseteq P`$ the set of labels used twice. Both depend on $`E`$.

We use one bit $`\epsilon`$, two field elements $`a,b`$, and a
collection of bits $`f_D(T)`$. For each $`D`$, the index $`T`$ ranges
over all sets choosing one vertex in each class in $`D`$ and no other
vertices. Even $`D=\varnothing`$ has one choice, the empty set.
The bits for $`D`$ are shared by **all** sets with these doubled
labels, regardless of the singletons.

We include $`E`$ if all of the following hold.

1. $`|D|\equiv\epsilon\pmod 2`$.
2. There exists a singleton label $`x\in P\setminus D`$ satisfying

```math
\sum_{i\in P\setminus\{x\}}i=a,\qquad
\sum_{i\in P\setminus\{x\}}i^2+\sum_{i\in D}i=b.
```

3. The sum of $`f_D(T)`$ over choices $`T\subseteq E`$ equals one
   modulo two.

The first field equation uniquely specifies the possible $`x`$.
The two power sums adapt the label check of
[Jain, Luo and Mubayi, Proposition 10](https://arxiv.org/pdf/2606.20367v1#page=4).
The extra summand in the second equation allows us to identify a
class losing a duplicate. The bit sum permits many doubled classes
at once. Only one bit needs to pass, however many pairs we have.

## Why every parent works

Fix any $`(r+1)`$-set $`S`$. We count deletions of a vertex from
$`S`$ that give an edge. The proof works for every choice of the bits.

**A class has at least three vertices.** A deletion can succeed only
if exactly one class has three vertices and all others have at most
two. The deleted vertex must be in this triple. The three candidate
sets have the same $`P,D`$, so the first two tests agree. In the sum
of the three bit tests, each choice of a vertex in the triple and of
one vertex from each other doubled class occurs twice. Thus the three
bits sum to zero modulo two. Either zero or two candidates succeed.

**All classes have at most two vertices.** Write $`P_0,D_0`$ for the
occupied and doubled labels of $`S`$. The first test permits only one
of the following two types of deletion, since they leave respectively
$`|D_0|`$ and $`|D_0|-1`$ doubled classes.

*Deleting a singleton.* Let $`y`$ be the deleted label and $`x`$ the
singleton in the second test. These labels are distinct. We must have

```math
x+y=\sum_{i\in P_0}i-a,\qquad
x^2+y^2=\sum_{i\in P_0}i^2+\sum_{i\in D_0}i-b.
```

These values determine the unordered pair, since
$`2xy=(x+y)^2-(x^2+y^2)`$ and $`p`$ is odd. If either deletion
succeeds then interchanging $`x`$ and $`y`$ gives the other. In
particular the bit test has exactly the same summands. There are
zero or two successful deletions.

*Deleting from a double.* Now $`P=P_0`$ and
$`D=D_0\setminus\{y\}`$ for the doubled label $`y`$ that loses a
vertex. Consequently

```math
x=\sum_{i\in P_0}i-a,\qquad
y=\sum_{i\in P_0}i^2-x^2+\sum_{i\in D_0}i-b.
```

There is at most one possible $`y`$. Removing either of its two
vertices gives the same singleton labels and the same pairs in the
remaining doubled classes. The tests agree even if $`x=y`$. Again
the number of successful deletions is zero or two.

## Expected density

Take all labels independently uniform in $`\mathbb F_p`$. Choose
$`a,b`$ independently uniform and all bits independently fair, also
independent of the labels. For a fixed $`r`$-set let $`U`$ count
its singleton classes and $`G`$ be the event that it has no triple
in any class. Conditional on a labeling in $`G`$, the two field
equations specify one possible pair $`(a,b)`$ per singleton.
Those pairs are distinct by the first equation. The parity of
$`|D|`$ agrees with $`\epsilon`$ with probability $`1/2`$.
The last test sums a nonempty set of distinct fair bits and so also
passes with probability $`1/2`$, independently. Thus the expected
edge density is exactly

```math
\frac{\mathbb E[U\mathbf 1_G]}{4p^2}.
```

For a uniform finite bound choose $`m=\lceil4r^{3/2}\rceil`$ and
a prime $`m<p<2m`$ by Bertrand's postulate. A union bound gives
$`\Pr(G^c)\le\binom r3/p^2\le1/96`$. Every nonsingleton vertex
belongs to a same-label pair, so
$`\mathbb E[r-U]\le 2\binom r2/p\le\sqrt r/4`$. Therefore
$`\mathbb E[U\mathbf 1_G]\ge r/2`$. With $`p<10r^{3/2}`$ this
gives density at least $`1/(800r^2)`$ in expectation.

## Optimizing the leading constant

Take $`p\sim c r^{3/2}`$ for a fixed $`c>0`$, possible by the prime
number theorem. We still have $`\mathbb E[r-U]=O(\sqrt r)`$.
The number $`X`$ of monochromatic triples in the $`r`$-set has
asymptotic Poisson mean $`\lambda=1/(6c^2)`$. Here is the calculation
for the probability we need.

For fixed $`j`$, the contribution of disjoint triples to the $`j`$-th
falling factorial moment is

```math
\frac{(r)_{3j}}{6^j}p^{-2j}\longrightarrow\lambda^j,
```

where $`(r)_h=r(r-1)\cdots(r-h+1)`$. For any overlap pattern of
$`j`$ distinct triples on $`v`$ vertices with $`s`$ connected
components, every component must be monochromatic. Its contribution
is $`O_j(r^v p^{s-v})=O_{j,c}(r^{(3s-v)/2})`$. If there is an
overlap then $`v\ge3s+1`$. There are only finitely many patterns for
fixed $`j`$, so their total tends to zero. The even and odd partial
sums of inclusion-exclusion for $`X=0`$ now squeeze $`\Pr(G)`$ to
$`\exp(-\lambda)`$ by first letting $`r`$, then the truncation order,
tend to infinity.

It follows that the expected density is

```math
\left(\frac{\exp(-1/(6c^2))}{4c^2}+o(1)\right)r^{-2}.
```

Choosing $`c=1/\sqrt6`$ gives $`3/(2e)`$. In both estimates some
realization has at least the expected density. All calculations are
for a fixed $`r`$-set and independent of $`n`$.

## Any fixed even cap

The same argument applies when every parent must span a number of
edges in $`\{0,2,\ldots,2k\}`$, where $`k\ge1`$ is fixed. It gives
limiting density at least

```math
\left(\frac14\left(\frac{(2k+1)!}{e k}\right)^{1/k}-o(1)\right)
r^{-1-1/k}.
```

Here are the modifications. Permit classes with counts $`c_i`$ up to
$`2k`$ and set $`d_i=\max(c_i-1,0)`$. Use the parity of
$`\sum_i d_i`$ in the first test. Replace the double-label sum in
the second test by $`\sum_i d_i i`$. In the last test use bits
$`f_d(T)`$ indexed by the excess vector $`d`$ and all sets $`T`$
choosing exactly $`d_i`$ vertices in each class $`i`$. Again the
bits depend only on these data.

For a parent let $`d^0`$ be its excess vector. Deleting a singleton
does not change it, so the unordered-pair argument works with
$`\sum_i d_i^0 i`$ in place of $`\sum_{i\in D_0}i`$. Deleting from
a nonsingleton subtracts one from a single coordinate. Parity still
separates the two cases. In the nonsingleton case the first equation
determines $`x`$ and the second determines the only possible label
$`y`$ of the deletion, by

```math
y=\sum_{i\in P_0}i^2-x^2+\sum_i d_i^0 i-b.
```

If this class has $`h\ge2`$ vertices, all $`h`$ candidate facets
have the same counts. If any pass the occupancy and label conditions
then $`h\le 2k+1`$. Each term in their combined bit sums uses
$`h-2`$ of those vertices and occurs for exactly the two deletions
outside that choice. Thus the number passing is even and at most
$`2k`$.

The expectation is unchanged with $`G`$ now excluding monochromatic
$`(2k+1)`$-sets. Put $`p\sim c r^{1+1/(2k)}`$. Then
$`\mathbb E[r-U]=O_k(r^2/p)=o(r)`$. In the factorial-moment
calculation replace triples by $`(2k+1)`$-sets. The disjoint terms
give mean $`1/((2k+1)!\,c^{2k})`$, while an overlapping pattern on
$`v`$ vertices with $`s`$ components contributes at most a constant
times $`r^{((2k+1)s-v)/(2k)}`$, which tends to zero. Choosing
$`c^{2k}=k/(2k+1)!`$ gives the displayed bound.
