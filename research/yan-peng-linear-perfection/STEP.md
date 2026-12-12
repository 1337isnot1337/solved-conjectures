# Reducing the lists and gaining one conditional bound

[Transversal theorem](PAIR.md) · [Sampling](PRIMARY.md) · [Certificates](LOADS.md) · [Deletion](CLEANUP.md) · [Replacement](REPLACEMENTS.md)

## Step lemma

Use the [transversal notation](PAIR.md) with parameters $`r,K,\sigma`$. Fix $`3\le k\le r-1`$ and put

```math
b=\frac1{100r},\qquad A=1000r^2,\qquad
D=\lceil\exp(s^A)\rceil,\qquad \rho=\sigma/20.
```

Here $`s`$ is a sufficiently large integer. Take lists of size $`D`$, right degrees at most $`(1-\sigma)D`$, ordinary sums at most $`K`$, and $`p_e(T)\le D^{-b}`$ for $`2\le |T|\le k-1`$ on the ordinary blocks. For exceptional conflicts assume the strict-extension bounds $`D^{-b}`$ in the [exceptional reduction](PAIR.md). We can restrict the lists to size $`s'=\lfloor(1-2\rho)s\rfloor`$ so that

* right degrees are at most $`(1-\sigma/2)s'`$,
* the ordinary sums are bounded by a constant depending only on $`r,K`$ and every $`p_e(T)`$ on an ordinary block with $`2\le |T|\le k`$ is at most $`s^{-1/32}`$,
* no exceptional conflict is possible.

All probabilities in the conclusion are on the new lists.

## What is removed at this step

Ignore empty ordinary blocks. All others have size at least $`k`$. A tuple of choices on any $`k`$ positions of an ordinary block is **marked** if $`p_e(T)>s^{-1/4}`$. Denote all such tuples by $`H`$. Call the original forbidden tuples containing no mark **light**. For these, through $`2`$ to $`k`$ prescribed choices the probability is at most $`s^{-1/4}`$. Through one assignment the sum over incident blocks remains at most $`K`$.

Give each position $`s`$ labeled slots, each with the original list as its domain. Each mark may use any one slot at each of its positions. We use the same letter $`H`$ for this expanded family. We seek choices in the slots, allowing a small final discard. They will respect the following rules.

1. No mark is realized on surviving slots.
2. No exceptional conflict or repeat within a position is realized.
3. With the slots initially counted with denominator $`s`$, light conditional counts are small. We require this even when the number of completions on the whole original block is small.
4. Colors have enough spare capacity for the final trim.

Here and below there is **no** requirement of different colors between different positions at this stage. The last application of the matching theorem will enforce injectivity.

For a slot $`a`$ we also use $`a=x`$ to mean the assignment of a particular color. With uniform independent slot choices, the sum of probabilities of marks through a prescribed assignment, conditional on it, is at most

```math
2^r K s^{k-1+1/4}\le s^r .
\qquad (1)
```

Indeed sum $`s^{1/4}p_e(T)`$ over the possible tuples, averaging their other coordinates. For any nonempty subset of prescribed assignments of size less than $`k`$ on a **specified block**, the analogous bound is at most $`s^r D^{-b}`$ for large $`s`$. For a single prescribed assignment here, use $`p_e(a)\le D^{-b}`$, obtained by averaging the pair bound on this block. The last estimate also holds with no assignments specified on the block. In particular, if all but one slot of a mark are fixed, its possible last choices occupy at most an $`s^{1/4}D^{-b}`$ fraction of the domain. These estimates concern sums, so can also be used as union bounds.

## Proof outline and conventions for the estimates

We sample primary slot assignments in groups. A mark with a unique last slot can be blocked when its last choice is made. The grouping makes marks with tied last slots sparse. Sampling probabilities for fixed collections are controlled by updating the weights on the remaining choices, with a precaution for choices whose exclusions are highly correlated. See [Primary sampling](PRIMARY.md) and [Joint estimates](CHANGES.md).

The [light tests](LOADS.md) have weighted certificates. A [deletion procedure](CLEANUP.md) makes the probabilities of these tests small for replacement variables, and prepares the right degrees. It also leaves few deleted slots near any one position in the weighted counts that matter for marks. We can therefore [choose replacements](REPLACEMENTS.md) by partial resampling. Marks using just one replacement may require a final discard at some other position. No position loses more than $`\lceil\rho s\rceil`$ slots this way.

We spell out the uniformity of the probability estimates, since the number of positions may be arbitrarily large even after the parameters are fixed. A polynomial in $`s`$ may have fixed exponents depending on $`r,K,\sigma`$. We call a quantity **negligible in $`D`$** if it is at most $`D^{-c}`$ for a fixed $`c>0`$. Any fixed polynomial factors in $`s`$, and even factors $`\exp(O(s^{3r}))`$, can be absorbed by decreasing $`c`$ slightly. Only fixed losses in this exponent will be needed, even across many sampling rounds.

On the positions make a graph joining those in a common nonempty block or sharing a color. It has degree at most $`D^{2r}`$ for large $`s`$. Each nonempty block through a position costs at least $`D^{-r}`$ in the sum of unconditional probabilities, including for exceptional conflicts. For colors the degree bound follows from list size and right degrees. Events defined below use independent random coordinates at positions within distance at most $`s^{200r}`$ from their stated roots, and at most $`\exp(s^{2A})`$ tests per root. A color test can be rooted at any position offering it. Thus the logarithm of the dependency degree is at most $`s^{3A}`$ for large $`s`$. We will ensure all the claimed local tests simultaneously by the symmetric local lemma with failure probabilities at most $`\exp(-s^{4A})`$. Deterministic processing of a successful outcome can use the whole finite instance. We never use locality of the resulting deletions.
