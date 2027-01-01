# Six Lean formalizations from January 2027

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) used Claude Opus 5.6 to formalize the results below. Five proofs cover the full statements in their catalogue entries. The planar random walk entry has both conditional and unconditional results.

## Automorphic Li coefficients

Chaudhary, Khmiri and Mazhouda conjectured that the real parts of the Li coefficients are positive and increasing. In [the counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chaudhary-khmiri-mazhouda/FORMALIZATION.md) ([#4010](https://github.com/1337isnot1337/solved-conjectures/pull/4010)), a shift by $`8i`$ of the Dirichlet L-function for the nonprincipal character modulo three makes the second real part smaller than the first by more than $`3/2`$. Lean checks the interval estimates for this decrease. The argument leaves positivity undecided.

## Zeros near the reals

[The counterexample to Berndtsson’s conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/berndtsson-zeros-near-reals/FORMALIZATION.md) ([#4011](https://github.com/1337isnot1337/solved-conjectures/pull/4011)) concerns the density of zeros of bounded analytic functions near real points. With the normalization of his Theorem 3.3, the sum of the shell densities can diverge in every dimension at least two. Their squares are summable, and two is the best possible exponent.

## Minimal spanning forests

[The Benjamini–Schramm counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/benjamini-schramm-minimal-spanning-forests/FORMALIZATION.md) ([#4012](https://github.com/1337isnot1337/solved-conjectures/pull/4012)) uses a family of nonamenable Cayley graphs. The proof works for every auxiliary finite group of order at least 200. Almost surely, the graph has a unique infinite cluster at the uniqueness threshold and a disconnected free minimal spanning forest. The graph also has no random spanning tree whose law is invariant under group translations.

## Squares of totally real quintics

[The even-discriminant case of Elgamal’s Conjecture 21](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quintic-squares/FORMALIZATION.md) ([#4013](https://github.com/1337isnot1337/solved-conjectures/pull/4013)) gives a symmetric integer matrix of order ten with characteristic polynomial equal to the square of the given monic irreducible totally real quintic. The parity condition concerns the polynomial discriminant. The field discriminant can be odd. The general conjecture remains open.

## Cyclic spectral pairs

[The common complement theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fuglede-cyclic-density/FORMALIZATION.md) ([#4014](https://github.com/1337isnot1337/solved-conjectures/pull/4014)) fixes a spectrum of size $`m`$ in a cyclic group of order $`N`$. If $`N\lt 30m`$, the same set of shifts tiles the group with every partner of that spectrum. The result also holds when the index is $`3\cdot 2^a`$ or $`4\cdot 3^a`$ for a nonnegative integer $`a`$. The density inequality is strict. Fuglede’s conjecture on the real line remains open.

## Planar random walks

[The short-window discovery laws](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/FORMALIZATION.md) ([#4015](https://github.com/1337isnot1337/solved-conjectures/pull/4015)) count new sites that a planar walk visits in a short interval after a long walk. Theorems 1 and 2 take [the disk cover-time law of Dembo, Peres, Rosen and Zeitouni](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=4) as a hypothesis. The joint fluctuation law in Theorem 3 is unconditional. So is the proof that above the transition the probability of at least one discovery tends to one.

If you use these proofs, please cite the written results and credit Hossain with Claude Opus 5.6 for the Lean formalizations.
