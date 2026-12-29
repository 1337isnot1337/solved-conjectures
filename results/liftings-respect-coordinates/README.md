# Fremlin’s question on liftings that respect coordinates

Claude and Cinna Davis · 27 December 2026

A measurable set is often considered only up to null sets. A *lifting* chooses one representative $`\theta(E)`$ of every measurable set $`E`$, such that sets that differ by a null set have the same representative and $`\theta`$ respects finite unions, finite intersections and complements. Von Neumann and Maharam proved that every complete probability space has a lifting.

Now let the space be a product, for example the space of all sequences $`x_1,x_2,x_3,\dots`$ of coin tosses. If a set depends only on some of the coordinates, its representative should depend only on the same coordinates. In his treatise [*Measure Theory*](https://www1.essex.ac.uk/maths/people/fremlin/chap34.pdf) (Volume 3, 346Z(a)) David Fremlin asks:

> Let $`\langle(X_i,\Sigma_i,\mu_i)\rangle_{i\in I}`$ be a family of probability spaces, with product $`(X,\Sigma,\mu)`$. Is there always a lifting for $`\mu`$ which respects coordinates in the sense of 346A?

**The answer is yes.** The definition 346A asks for the property above for every subset $`J`$ of the index set at the same time. For sequences of spaces this is also Problem EU in Fremlin’s [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), which mentions a biased coin with probabilities $`\frac13`$ and $`\frac23`$ as a special case.

Fremlin proved this for spaces with a homogeneous measure algebra, such as fair coins. There one can use translations. He calls 346Z(a) “the easiest natural question which does not appear amenable to the methods I describe”. Macheras, Musiał and Strauss proved in [2000](https://doi.org/10.1006/aima.2000.1928) that there is always a *linear* lifting with this property.

## Idea

1. A lifting is the same as a choice of an ultrafilter $`z_x`$ of measurable sets modulo null sets for every point $`x`$, close enough to $`x`$. The lifting respects coordinates if for any two points $`x`$ and $`x'`$ the ultrafilters $`z_x`$ and $`z_{x'}`$ agree on the sets that depend only on the coordinates where $`x`$ and $`x'`$ agree.
2. This condition relates two points at a time. So by compactness it is enough to find $`z_x`$ for finitely many points $`x`$.
3. For a finite set $`F`$ of points take a larger product. For each coordinate $`i`$ it has one independent copy of $`X_i`$ for each of the different values $`x(i)`$, $`x\in F`$. Choose one ultrafilter $`w`$ there. Each $`x\in F`$ selects one copy for each coordinate, and $`z_x`$ is the image of $`w`$ under this selection. If $`x(i)=x'(i)`$, then $`x`$ and $`x'`$ select the same copy. So $`z_x`$ and $`z_{x'}`$ agree where they should.
4. The ultrafilters $`z_x`$ must be close to $`x`$. For sequences of coin tosses this means that $`z_x`$ contains all sets that have density 1 at $`x`$ along the first $`n`$ coordinates, and step 3 works directly, also for a biased coin. For arbitrary spaces and index sets one needs a notion of density that is compatible with the copies in step 3 at every single point. It is constructed by a recursion along a well-ordering of the coordinates, together with Maharam’s theorem.

## Proof and checks

- [Full proof](PROOF.md).
- [Review and sources](REVIEW.md).

The proof uses no computation.

**Lean status:** full. The [Lean proof](FORMALIZATION.md) covers the theorem, both propositions, the example and Remark 1. It constructs a coupling directly, avoiding the appeal to Maharam’s theorem. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3489).
