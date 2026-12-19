# Working notes on extending the binary test

**Incomplete, 12 December 2026, c8-01.** These are loose deductions
and obstructions from [the cutoff investigation](BINARY.md).
No unrestricted solution or priority claim. The general problem
is to find how many edges one must test for a transversal with
one vertex per part in order to conclude there is an ordinary
cover of size at most the number of parts. A separate variant
requires a pairwise intersecting family of local covers.

## Linear algebra

Give the distinct vertices of each part distinct slopes in a
two-dimensional space over the reals, representing slope $`a`$ by
$`(1,a)`$. Take tensor products over the parts. The product of the
determinant pairings is nondegenerate, and two words pair to zero
exactly when they agree somewhere. A basis chosen from the edge
tensors thus suffices to test the existence of a global transversal,
giving the standard $`2^r`$ bound. Complete binary products show the
cost of forcing the stronger conclusion. Their ordinary cover
number is just two for positive rank.

For the intersecting-cover version, a fixed pairwise intersecting
family of candidate witnesses has totally isotropic span $`U`$,
so $`U\subseteq U^\perp`$ and $`\dim U\le 2^{r-1}`$. Restrict the edge
functionals to $`U`$ and select a basis of the restrictions from
actual edges. A candidate meeting these edges meets all edges.
This works when all local choices come from one common family,
as in the intersecting version. It does not establish the central
binomial cutoff for unrestricted transversals. No separate novelty
check for this observation.

## Mixing two-choice and unrestricted parts

Suppose $`n`$ parts have two available choices and $`b`$ have arbitrary
choices. Write $`Z`$ for the product of the latter sets. A budget
of $`n+b-s`$ forbidden vertices suggests a bound proportional to
$`W(n,s)`$ from the binary argument with a factor depending only on
$`b`$. A natural supplementary object is $`\{x\}\times Z`$ for a fixed
binary word $`x`$. When $`s\le0`$, keep the edges avoiding the bits
of $`x`$. No transversal of the other parts meets all these edges,
so at most $`2^b`$ actual boxes replace the object by the basis argument.

The difficulty is the second stage of the recurrence. The single
surviving bit above $`x`$ can vary with $`z\in Z`$. Lifting a supplement
can therefore require two constant pieces even when one point
per fibre remains. Paying that factor at every level loses the gain.

A possible refinement is to keep partial graphs $`x=x(z)`$ and
bound the number of their constant pieces by a function of $`b`$.
With actual first-stage boxes only, take points with the same
projected binary coordinates and different surviving bits. A box
that removed the opposite lift at one point must miss every point
where that opposite bit survives. Their $`Z`$ coordinates therefore
lie in a union of at most $`b`$ coordinate hyperplanes, one for each
possible agreement with that edge. Interchanging the bits gives
the same conclusion for the other class. Restricting to a product
with some coordinates fixed gives the corresponding dimension drop,
since the witnessing box already avoids those fixed values.

This does not yet induct. Prior supplementary graphs need not give
a witnessing actual box. Giving every first-stage supplement the
same last bit only forces one class into lower-dimensional pieces.
The other could branch again on each projection. Choosing that bit
consistently on every restricted product, or bounding the resulting
loss of dimension in aggregate, is the missing argument. Pure tensors
lying outside another span individually also need not span a disjoint
subspace. The rank estimate alone does not justify additivity.

## A related binary counting idea

For a family of binary words, impose on every face of dimension $`t`$
a bound $`\lfloor(t+\ell)/2\rfloor`$ on the VC dimension of the family
inside the face. On splitting one coordinate the union of the two
sections inherits the bound with $`\ell+1`$, by considering the face
with that coordinate free. The intersection inherits $`\ell-1`$,
since shattering there also shatters the split coordinate in the
original face. Parameter $`-1`$ forces emptiness on zero-dimensional
faces. This bounds the cardinality by the nonnegative walk count
starting at $`\ell`$. For $`\ell=0`$ this is the central binomial
coefficient. This counts words, whereas the original objective
minimizes the number of disjointness boxes. A packing estimate
alone does not supply such a cover.
