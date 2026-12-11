# Logarithmic-size expanding sets for finite abelian groups

[Problem and claim #1599](https://github.com/1337isnot1337/solved-conjectures/issues/1599) · [Construction](construction.md) · [Encoder](encoder.md) · [Lossless graphs](lossless.md)

**Research checkpoint.** Written candidate for the constant-bias question. Source and implementation checks are ongoing. No independent review or Lean verification.

[Jalan and Moshkovitz, *Near-Optimal Cayley Expanders for Abelian Groups*, FSTTCS 2021, §1.5](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.24) ask for a construction of constant-bias subsets of $G^n$ of size $O(n\log |G|)$, uniformly over finite abelian groups.

**Theorem.** There is an absolute constant $\rho<1$ and a deterministic algorithm that, for every nontrivial finite abelian group $H$ of order $N$ given in cyclic coordinates, outputs a symmetric subset $S$ of $H$ with $|S|=O(\log N)$ and
```math
 \left|\frac1{|S|}\sum_{s\in S}\chi(s)\right|\le\rho
 \qquad\text{for every nontrivial character }\chi .
```
It runs in polynomial time in $\log N$. For $H=G^n$ this is the requested size. The set generates $H$ because every proper subgroup is annihilated by some nontrivial character. The identity is allowed. For a trivial group use its sole element.

The proof uses two tests for characters on the large cyclic factors. One test reads the entire character as a mixed-radix integer when its coordinates are collectively small. A recursive error-correcting code handles the other case. Packing the small factors into powers of one polynomial-size group lets us use the same code with the discrete metric there. Finally we replace lists by genuine sets.
