# An odd Latin square without a transversal must have many approximate characters

[ProofAtlas 485](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/357) · [Matching lemma](fibers.md) · [Correction lemma](correction.md) · [Audit](many-audit.md)

For a Latin square $L$ of order $n$, call a triple of functions $`(u,v,w)`$ of modulus one on rows, columns and symbols an **approximate character with error $`\delta`$** if

```math
\left(\mathbb E_{x,i}|u(x)v(i)-w(L(x,i))|^2\right)^{1/2}\le \delta.
```

Averages are uniform. The trivial character has all three functions identically one. Inner products use uniform probability and are conjugate-linear on the left.

**Theorem.** For every positive integer $K$ there exists $`c_K>0`$ such that every sufficiently large **odd** Latin square with no transversal admits $K$ approximate characters of error $`n^{-c_K}`$, including the trivial character, with pairwise inner products at most $`n^{-c_K}`$ in absolute value on **each** of the three parts.

Thus a bounded number of separated approximate characters suffices for existence of a transversal at large odd orders. This strengthens the [one-character obstruction](phases.md), which holds at either parity. The new point is to treat finite abelian structure even when the label equation fails on some cells and the class sizes are imbalanced. The result leaves open the case of unboundedly many approximate characters. An odd cyclic table already has $n$ orthogonal exact characters as well as a transversal.

## Separation or agreement

Products and conjugates are taken componentwise, so errors add under multiplication. For a triple of error $`\delta=o(1)`$, write $`a,b,c`$ for the moduli of the three means. Then

```math
|a-bc|,\ |b-ac|,\ |c-ab|\le \delta.
```

Indeed every pair of coordinates of a uniform cell is independent. Take expectations of the approximate equation and its two rearrangements. If $`\max(a,b,c)\le 1/2`$, then all three are at most $`2\delta`$. Otherwise all three are bounded away from zero for sufficiently small $`\delta`$, and **each function has distance $`O(\delta)`$ in $L^2$ from a constant of modulus one**. For example averaging in the column gives $`\|u\,\mathbb E v-\mathbb E w\|_2\le\delta`$. Hence $`b^2(1-a^2)\le\delta^2`$ and the squared distance of $u$ to the nearest constant phase is $`2(1-a)`$. Use the other two rearrangements as well.

Apply this dichotomy to the product of one triple with the conjugate of another. Call two triples separated if the absolute inner product of their row functions is at most one half. Then separated triples have all three inner products bounded by twice the sum of the errors. Otherwise they agree, on each part, to within order the sum of the errors in $L^2$ after a scalar phase adjustment.

## A scale with no new characters

It suffices to treat $`K\ge2`$. Set $`\eta_j=128^{-j}/100`$ for $`0\le j\le K`$. Let $`r_j`$ be the largest size of a pairwise separated family at error $`n^{-\eta_j}`$ containing the trivial character. This is finite by compactness of the row sphere and is nondecreasing in $j$. If $`r_K\ge K`$ we are done, with $`c_K=\eta_K/2`$ to absorb constant factors.

Suppose otherwise. There is an adjacent pair with equal sizes $`r_j=r_{j+1}=k\lt K`$. Write $`\eta=\eta_j`$ and $`\delta=n^{-\eta}`$. Fix a family of $k$ representatives at the smaller error $`\delta`$. Every triple of error at most $`n^{-\eta/128}`$ must agree up to phases to within $`O(n^{-\eta/128})`$ with some representative, for otherwise we could increase $`r_{j+1}`$.

In particular the product of any two representatives, of error at most $`2\delta`$, agrees with a unique representative to within $`O(\delta)`$ up to phases, by the dichotomy. Use this to multiply indices. This is an abelian group $`\Gamma`$ of order $k$. Indeed products preserve distances when multiplying by a fixed phase function. Both associations of a triple product therefore yield representatives agreeing within $`O(\delta)`$ up to phases, hence the same one. The identity is the trivial representative and complex conjugation followed by choosing the agreeing representative gives inversion.

## Rounding the family to a finite quotient

Write the family as $`(u_\gamma,v_\gamma,w_\gamma)_{\gamma\in\Gamma}`$. For each pair of indices the ratio

```math
u_\gamma u_\rho\,\overline{u_{\gamma\rho}}
```

has $`L^2`$ distance $`O(\delta)`$ from some unit scalar, and similarly for the other parts. Choose a single reference cell $`(x_0,i_0,s_0)`$ such that every one of these ratios at the reference coordinates differs from its scalar by $`O_K(\delta)`$, and the original character equations there have pointwise error $`O_K(\delta)`$. This follows by averaging the sum of the squares of the finitely many errors. Divide every function by its value at the corresponding reference coordinate. All the new ratios differ from one in $`L^2`$ by $`O_K(\delta)`$ and the new triples still have error $`O_K(\delta)`$.

At each row the normalized functions give a map $`z:\Gamma\to S^1`$ with $`z(1)=1`$. If $`\tau=\max_{\gamma,\rho}|z(\gamma)z(\rho)-z(\gamma\rho)|`$, it is within $`O_K(\tau)`$ pointwise of a character of $`\Gamma`$. Indeed $`|z(\gamma)^k-1|\le k\tau`$ by iteration, so round to the nearest roots of unity of order dividing $k$. For sufficiently small $`\tau`$ the rounded multiplication errors vanish by the positive spacing of the roots. For larger $`\tau`$ use the trivial character with a larger constant. The mean square of $`\tau`$ over rows is $`O_K(\delta^2)`$ by summing over the pairs. Apply this to all three parts.

Let $`G=\widehat\Gamma`$, written additively. Assign rows and columns their rounded characters as labels and symbols the negatives of theirs. The rounded functions at index $`\gamma`$ are evaluations at $`\gamma`$, conjugated on symbols. All functions have changed in $`L^2`$ by $`O_K(\delta)`$ since normalization. Since any nontrivial element of $G$ has a nonidentity value separated from one by a constant depending only on $K$, the total number of cells whose labels do not sum to zero is $`O_K(n^2\delta^2)`$. The labels in each part have frequencies $`1/k+O_K(\delta)`$, by separation from the trivial character and Fourier inversion on the finite abelian group. Here we use that there are $k$ characters and their orthogonality, equivalently the elementary character formulas on a product of cyclic groups.

## A new character from a slow direction

Use the walk $T$ of the [matching lemma](fibers.md) with the same $`\eta`$ and $`m=\lceil n^{\eta/8}\log n\rceil`$. Since a transversal was assumed absent, that lemma gives

```math
\lambda_{k+1}(T)>1-n^{-\eta/16}.
```

In the span of the first $`k+1`$ eigenvectors choose a unit vector $f$ orthogonal to all $k$ original row representatives, including the constant. We work in the invariant mean-zero space. For the unitary distribution $`U=P_i^{-1}P_j`$ from independent uniform columns and the products $C,W$ of the [walk](phases.md#a-walk-using-words-of-column-permutations),

```math
\mathbb E\|(UW-WU)Cf\|^2
=4\langle f,(I-T)f\rangle\le4 n^{-\eta/16}.
```

We need the [information lemma](information.md) with one extra observation. In its proof take the random pre-measurement unit vector $g$ at a uniform step, before selecting a particular vector by averaging. The proof gives

```math
\mathbb E_g\mathbb E_U (1-|\langle g,Ug\rangle|)
=O\big(n^{-\eta/16}\big),
\qquad
\mathbb E_g|\langle u_\gamma,g\rangle|^2
=\mathbb E_C|\langle u_\gamma,Cf\rangle|^2.
```

The second equality is precisely the forgotten-outcome formula. It controls the possible loss of orthogonality during the measurements.

In fact each original $`u_\gamma`$ is an approximate eigenvector of the fresh column difference. By the character equation $`P_i u_\gamma`$ is within root mean squared distance $`\delta`$ of $`\overline{v_\gamma(i)}w_\gamma`$ over $i$. Hence the mean squared distance of $`Uu_\gamma`$ to a suitable unit scalar multiple of $`u_\gamma`$ is at most $`4\delta^2`$. The distribution is symmetric under inversion. By telescoping a product of at most $m$ unitaries and applying Cauchy–Schwarz, the mean squared distance for $`C^{-1}u_\gamma`$ is at most $`4m^2\delta^2`$. Orthogonality of $f$ to $`u_\gamma`$ therefore bounds the second expectation by $`4m^2\delta^2`$.

Select a single $g$ making the sum of its first objective and all $k$ squared correlations at most $`O_K(n^{-\eta/16})`$, possible by averaging. Apply the [phase extraction](phases.md#extracting-phases) to this $g$. It gives a triple of error $`O_K(n^{-\eta/32})`$ whose row function is within $`O_K(n^{-\eta/32})`$ of $g$ in $`L^2`$. In particular it is separated from all $k$ representatives, yet its error is smaller than $`n^{-\eta/128}`$ for all sufficiently large $n$. This contradicts the equal packing sizes. All thresholds can be chosen uniformly for fixed $K$, since only finitely many scales and finite groups of bounded order are involved. This proves the theorem.
