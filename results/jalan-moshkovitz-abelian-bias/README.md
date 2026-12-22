# Logarithmic-size expanding sets for finite abelian groups

[Problem and claim #1599](https://github.com/1337isnot1337/solved-conjectures/issues/1599) · [Construction](construction.md) · [Encoder](encoder.md) · [Lossless graphs](lossless.md)

**Verification.** Partial Lean verification covers the constant-bias existence theorem, the $`G^n`$ corollary, the generating property, the matching logarithmic lower bound, the constructive pipeline and selected amplification lemmas ([Lean entry point](../../lean/Conjectures/JalanMoshkovitzAbelianBias.lean), [formalization scope](FORMALIZATION.md)); polynomial-time bounds, permutation-input conversion and the end-to-end $`\epsilon\to0`$ amplification remain written proofs with [author checks and reproducible tests](REVIEW.md) and no independent mathematical review. See [the precise question and prior work](sources.md).

[Jalan and Moshkovitz, *Near-Optimal Cayley Expanders for Abelian Groups*, FSTTCS 2021, §1.5](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.24) ask for a construction of constant-bias subsets of $G^n$ of size $O(n\log |G|)$, uniformly over finite abelian groups.

**Theorem.** There is an absolute constant $\rho<1$ and a deterministic algorithm that, for every nontrivial finite abelian group $H$ of order $N$ given in cyclic coordinates, outputs a symmetric subset $S$ of $H$ with $|S|=O(\log N)$ and
```math
 \left|\frac1{|S|}\sum_{s\in S}\chi(s)\right|\le\rho
 \qquad\text{for every nontrivial character }\chi .
```
It runs in polynomial time in $\log N$. For $H=G^n$ this is the requested size. The set generates $H$ because every proper subgroup is annihilated by some nontrivial character. The identity is allowed. For a trivial group use its sole element.

The logarithmic order is necessary at any fixed bias below one. Partition the circle into $b$ equal arcs with $\cos(2\pi/b)>\rho$ and $b\ge4$. If $N>b^{|S|}$, two of the $N$ characters land in the same arcs on all members of $S$. Their quotient is nontrivial and its mean has real part greater than $\rho$.

The proof uses two tests for characters on the large cyclic factors. One test reads the entire character as a mixed-radix integer when its coordinates are collectively small. A recursive error-correcting code handles the other case. Packing the small factors into powers of one polynomial-size group lets us use the same code with the discrete metric there. Finally we replace lists by genuine sets.

## When the requested error tends to zero

For any $0<\epsilon<1$ the [amplification proof](amplification.md) gives a deterministic symmetric set of absolute bias at most $\epsilon$ and size at most
```math
 O\!\left(\frac{\log N}{\epsilon^2}
 \exp\!\left(O\!\left(\sqrt{R\log R}\right)\right)\right),
 \qquad R=\lceil\log_2(8/\epsilon)\rceil .
```
The algorithm is polynomial in $\log N$ and $1/\epsilon$. The [input conversion](input.md) includes groups given by generating permutations.

Several walks can add to the same element. The construction uses [translated blocks](layers.md) to make all the sums different, and a [simultaneous arithmetic walk](registers.md) to update many registers with a single choice. It includes a separate step for involutions so that symmetrizing preserves uniform weights.
