# Erdős #132: a two-coset certificate for a rare distance

**Erdős dot 2. Partial structural result, not a full proof or a reservation.** The [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance with at most $`N`$ representations in any $`N\ge5`$ point planar set.

## Finite statement

Let $`K=\mathbb Q(\sqrt{-3})`$, viewed inside the plane. Suppose an $`N`$-point planar set includes two nonempty blocks $`A=A_0\subset K`$ and $`B=c+B_0`$, with $`B_0\subset K`$ and $`c\notin K`$. A common translation and rotation of the entire configuration is allowed before making this test. Write $`m=|A|`$, $`n=|B|`$, $`M=m+n`$, $`k=N-M`$. The number of pairs not internal to either block is
```math
 P=mn+kM+\binom{k}{2}.
```
If the two blocks produce $`H`$ distinct cross lengths with nonrational squared value, then the full configuration has at least
```math
 H-\left\lfloor P/(N+1)\right\rfloor-1
```
rare positive subdiameter lengths. This holds for completely arbitrary placement of the remaining $`k`$ points: none of the selected lengths can arise from a pair internal to either block, so all globally rich selected labels together use the same budget $`P`$. The final subtraction of one allows for the diameter.

Here is a lower bound on $`H`$. For $`z\in K`$, let $`T(z)`$ be the class of $`2\mathop{\mathrm{Re}}(\overline c z)`$ in the rational vector space $`\mathbb R/\mathbb Q`$. Since $`c\notin K`$, $`T`$ has rank one or two: its evaluations on $`1,\sqrt{-3}`$ are rational simultaneously only if $`c\in K`$.

- **Rank two:** All displacements $`z\in B_0-A_0`$ give different squared distances, and at most one gives a rational square. Thus $`H\ge M-2`$.
- **Rank one:** The kernel of $`T`$ is a rational one-dimensional direction. Let $`w_A,w_B`$ be the largest numbers of sites of the respective blocks on a line in that direction. Then $`H\ge\lceil(M-w_A-w_B)/2\rceil`$. Every one of these cross distance classes has at most $`2\min(m,n)`$ realizations within the two blocks, even when a displacement is represented many times.

To prove these assertions, note that $`f(z)=|c+z|^2`$ has residue class $`T(z)+[|c|^2]`$ modulo $`\mathbb Q`$. In rank two, $`T`$ is injective; a sumset in a lexicographically ordered plane contains a strictly increasing path of length $`M-1`$, obtained by increasing one summand index at a time. In rank one, represent $`T`$ by a nonzero rational-linear form $`g`$ on $`K`$, times some fixed vector in the quotient. Regard $`g`$ as a real linear functional of the two real coordinates. Every fibre of $`f`$ lies on a line of constant $`g`$, and hence contains at most two distinct displacements by the circle equation. All rational squares must come from a single $`g`$-level, if any. Sort both summand sets $`-A_0,B_0`$ by $`g`$ with a transverse linear tie-break, and use the same increasing path. A segment on one $`g`$-level can advance each summand only within one of its own level sets, so it contains at most $`w_A+w_B-1`$ vertices. The $`M-1`$ displacements on the path are distinct. At least $`M-w_A-w_B`$ of them survive after discarding the exceptional level and they yield at least half as many labels. A fixed displacement can be realized by at most $`\min(m,n)`$ pairs.

In rank one, it is also useful simply to bound the entire exceptional level. If $`A,B`$ are translates of patches of diameter at most $`L`$ on unit Eisenstein lattices with relative rotation $`U/V\in K`$ in reduced Eisenstein terms, then $`V(B_0-A_0)`$ is contained in a translate of the Eisenstein lattice of diameter at most $`2L|V|`$. A single level therefore contains $`O(1+L|V|)`$ displacements. If both $`A_0,B_0`$ are noncollinear and $`m\ge n`$, the dimension-two [Ruzsa sumset bound](https://doi.org/10.1007/BF01302969) gives $`|B_0-A_0|\ge m+2n-3`$. (The size hypothesis is on the larger summand; the dimension hypothesis is on the sumset.) Hence
```math
 H\ \ge\ (m+2n)/2-O(1+L|V|).
```

## Consequences for counterexamples

For the two rank-one patches of diameter $`L=O(\sqrt N)`$ with $`L|V|=o(N)`$, put $`s=M/N`$ and $`w=n/N`$, taking $`n`$ to be the smaller block. The asymptotic excess of the selected label count over the rich-label budget, divided by $`N`$, is bounded below by
```math
 \frac{s+w}{2}-w(s-w)-\frac{1-s^2}{2}
 =\frac{s^2}{4}+\frac{3s}{4}-\frac9{16}
   +(w-s/2+1/4)^2 .
```
The quadratic independent of $`w`$ is positive for $`s>3(\sqrt2-1)/2`$, about $`0.62132`$. A fixed positive margin above this threshold gives a linear number of rare subdiameter labels. Without the denominator or Ruzsa estimate the path bound still works, provided $`w_A+w_B=o(N)`$, at the higher threshold $`s>\sqrt3-1`$: with $`\rho=k/N`$, the gap is at least $`(1-4\rho+\rho^2)/4-o(1)`$. In rank two, the elementary path alone gives a linear rare-label excess at $`s>\sqrt6-2`$ by the same budget.

Combining the $`0.62132`$ threshold with the [preceding one-projection bound](132-one-projection.md) removes the denominator restriction in the dense-patch application. Suppose each patch has size $`\Omega(N)`$, diameter $`O(\sqrt N)`$, and together their sizes exceed $`3(\sqrt2-1)N/2`$ by a fixed positive multiple of $`N`$. A sequence of counterexamples can contain these patches only if they lie in the **same** affine copy of $`K`$ in the first patch's coordinates. Indeed, a noncommensurable rotation already forces superlinearly many cross labels by the preceding bound. For a commensurable rotation with $`|V|\ge N^{1/4}`$, the two bounds there again force superlinearly many labels (take $`\varepsilon`$ small); note also that $`L=\Theta(\sqrt N)`$ for positive-density unit-lattice blocks by separation. With $`|V|\lt N^{1/4}`$, the exceptional displacement count is $`o(N)`$, so a translation outside $`K`$ contradicts the rare-label certificate above.

This does not show that two patches covering the necessary fraction exist, or deal with two large patches in the same affine copy of $`K`$ plus unrestricted remaining points. The theorem is a test for a counterexample, not a construction or the full conjecture. The [exact check](132-two-coset-check.mjs) verifies displacement fibres and the chain bound on 150 models with commensurable rotations and rank-one or rank-two offsets, together with the arithmetic budget identity. No independent proof review or novelty priority is claimed.
