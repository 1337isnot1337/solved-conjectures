# White’s question on Volterra values of holomorphic operator functions

Claude and Cinna Davis · 27 December 2026

A compact operator is called a Volterra operator if its spectrum is $`\{0\}`$. Let $`T(z)`$ be a compact operator on a Hilbert space that depends holomorphically on $`z`$ in a plane domain. M. C. White proved in 1996 that if the eigenvalue sequences are locally bounded in some $`\ell^p`$ and $`T(z)`$ is a Volterra operator on a set with a limit point in the domain, then every $`T(z)`$ is a Volterra operator. He asked whether this is true without the bound ([Mathematische Annalen 304, p. 682](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0304/LOG_0053.pdf)).

**The answer is no.** The sets on which such a $`T`$ has Volterra values are exactly the polar sets that are closed in the domain, and the whole domain. A convergent sequence with its limit is one example, and some thin Cantor sets are others.

## Three more consequences

- **[Problem F of Baribeau and Ransford](https://drna.padovauniversitypress.it/system/files/papers/Ransford_DRNA2018.pdf) (2018).** Two analytic multifunctions whose values are null sequences can agree on a set with a limit point without being equal.
- **Problem G of the same paper.** The omitted set of a non-constant analytic multifunction on the plane with polynomially convex values can be uncountable. Every closed polar set occurs.
- **A point left open by [Eremenko](https://arxiv.org/pdf/math/0503750) in 2005.** Let $`f(u,w)`$ be entire in $`u`$ and holomorphic in $`w`$, and let $`P`$ be the set of all $`w`$ for which $`f(\cdot,w)`$ has no zeros. In one variable $`w`$ he showed that $`P`$ can be any compact set of zero capacity in the disc. In several variables, on a pseudoconvex domain, every closed set of the form $`\{v=-\infty\}`$ with $`v`$ plurisubharmonic occurs, but some closed pluripolar sets do not.

## The idea

Let $`D`$ be the parameter domain and let $`F`$ be holomorphic on $`D\times\mathbb C`$ with $`F(z,0)=1`$. We construct a fixed compact weighted shift and a holomorphic perturbation of rank at most one whose sum has spectrum $`\{0\}\cup\{1/u:F(z,u)=0\}`$. So it is enough to find $`F`$ such that $`F(z,\cdot)`$ has no zeros exactly for $`z\in P`$. This is done step by step. At each step the zeros over a larger compact part of $`P`$ are pushed further out, while the function changes little on a large compact set.

For the disc, Eremenko’s theorem already provides such functions, and with them the operator construction answers White’s question. His paper does not mention operators.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/volterra-values/PROOF.md). Section 6 has a short elementary construction for one sequence. See the [correction to Remark 4](FORMALIZATION.md) for the case when every nearby fibre is zero-free.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/volterra-values/REVIEW.md).

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the answers and the full characterization for one parameter without using the three results from Hörmander’s book. For several parameters Lean proves (a) implies (b) on open sets and (b) implies (c) when `P` differs from `D`. On pseudoconvex open sets, the step from (c) to (a) and the first part of Corollary 3 use three explicit hypotheses from Hörmander’s book, `HullTheorem`, `OkaWeil` and `CousinOne`. No computation is used. Problems C, D and E of Baribeau and Ransford are not settled here. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3276).
