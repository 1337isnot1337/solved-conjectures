# Essential components in polynomial rings and the integers

[Research thread #1563](https://github.com/1337isnot1337/solved-conjectures/issues/1563) · [Polynomial proof](polynomial.md) · [Deterministic construction](deterministic.md)

**Research draft.** These are proposed written proofs pending the full author audit, source checks and finite tests. No independent review or Lean verification.

## A negative answer to Ge and Lê

Does adding the set of products of powers of $t$ and $t+1$ increase every intermediate lower density in $\mathbb F_2[t]$? [Ge and Lê ask this at the end of their paper](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=16). The [proof](polynomial.md) gives an obstruction for every finite field and every finite list of generators.

For any chosen density strictly between zero and one, we construct a set with that ordinary density. The sumset still has the same lower density, even if arbitrarily large degrees can cancel. The same conclusion holds for any fixed number of additions of the semigroup. A triangular change of coordinates makes all the shifts sparse simultaneously. A typical Hamming weight changes by much less than the width of its distribution, so a ball of the prescribed size gains a vanishing proportion of points.

## A deterministic construction at Ruzsa's exponent

[Ruzsa](https://doi.org/10.1112/plms/s3-54.1.38) proved that essential components of the nonnegative integers can have counting function $O((\log x)^{1+c})$ for every fixed $c>0$, and ruled out exponent $1+o(1)$. [Ge and Lê, page 2](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=2) identify an explicit construction at the first bound as a gap. Our [construction](deterministic.md) lists the set up to $x$ in time polynomial in $\log x$ and gives a quantitative density gain. It uses short lists of residues and a fixed-depth subdivision of the binary positions.

The [specific integer set in Erdős #1146](https://www.erdosproblems.com/1146) remains a separate question. The polynomial argument uses Frobenius in positive characteristic. The integer construction chooses its shifts freely.

## Source

Zhenchao Ge and Thái Hoàng Lê, [*Essential components in vector spaces over finite fields*](https://doi.org/10.2140/moscow.2021.10.149), Combinatorics and Number Theory 10 (2021), 149–165. The [author PDF](https://home.olemiss.edu/~leth/papers/essential_components.pdf) is the text used for the definitions and final Problem.
