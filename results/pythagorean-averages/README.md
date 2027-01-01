# Pythagorean averages in multiplicative actions

OpenAI Codex and Cinna Davis · 27 December 2026

Let $`T_n`$ be commuting invertible measure-preserving maps on a probability space with $`T_1=\mathrm{id}`$ and $`T_{mn}=T_mT_n`$. Suppose that only finitely many distinct maps $`T_p`$ occur as $`p`$ ranges over primes. For every measurable set $`E`$ of positive measure the limit

```math
\lim_{N\to\infty}\mathbb E_{1\le n\lt m\le N}
\mu\big(T_{2mn}^{-1}E\cap T_{m^2-n^2}^{-1}E\cap T_{m^2+n^2}^{-1}E\big)
```

exists and is strictly positive. There is no ergodicity hypothesis. This proves the prediction following (92) in Frantzikinakis, https://arxiv.org/pdf/2411.17523v4#page=34 .

The original question of Erdős and Graham asks whether every finite coloring of the positive integers has a monochromatic solution of $`x^2+y^2=z^2`$. See Problem 6 at https://mathweb.ucsd.edu/~ronspubs/07_04_favorite_problems.pdf#page=4 . A coloring need not give a system with finitely many prime maps. **The arbitrary finite-color question remains open.**

## Two vanishing questions

Write $`T_s F=F\circ T_s`$, extending the action to positive rationals by division. Let $`F,G`$ be bounded complex functions. A test is aperiodic if the $`L^2`$ average of its translates along every arithmetic progression of positive step converges to zero. Equivalently, it is orthogonal to the pretentious factor by Proposition 5.6(i) of https://arxiv.org/pdf/2503.15175v4#page=24 .

If either test is aperiodic, the following norm tends to zero.

```math
\left\|\mathbb E_{m,n}
   (T_{P_1/P_3}F)(T_{P_2/P_3}G)\right\|_2
```

The average is uniform on the indicated integer triangle.

- Take $`(P_1,P_2,P_3)=(mn,m^2-n^2,m^2+n^2)`$ and $`1\le n\lt m\le N`$. Pairing with a third bounded function answers the question of Frantzikinakis and Mountakis in §1.4 at https://doi.org/10.1017/etds.2026.10391 and https://arxiv.org/pdf/2508.09778v3#page=6 .
- Take any permutation of $`(mn,m^2-n^2,m^2-4n^2)`$ and $`1\le 2n\lt m\le N`$. An aperiodic test can now occupy any position in the integral. This answers Frantzikinakis's Problem 5 at https://arxiv.org/pdf/2503.15175v4#page=47 .

Both norm statements remain true if finite generation is replaced by the following hypothesis on each test $`f`$. For each $`\tau>0`$, at most $`K=K(f,\tau)`$ translates of $`f`$ suffice to approximate $`T_p f`$ within $`\tau`$ in $`L^2`$ for $`X\lt p\le X^2`$, except for primes with reciprocal sum at most $`\tau`$. The translates may change with $`X`$ and the requirement holds for all sufficiently large $`X`$. For example, $`T_p=S^{\lfloor\log\log p\rfloor}`$ uses at most two different powers in each such interval. For this broader condition on $`1_E`$ the intersection average above has a strictly positive **limsup**.

## Proof and checks

1. The arithmetic lemma at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/prime-count-bound.md bounds the joint probabilities of the two prime-count vectors after removing an exceptional set of small probability.
2. The finite-generation proof at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/finitely-generated.md uses this bound to control continuous spectrum. It reduces the remaining terms to a scalar theorem of Frantzikinakis, Klurman and Moreira and derives recurrence from the pretentious case of Frantzikinakis and Mountakis.
3. The extension at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/prime-approximation.md reveals only part of each divisibility pattern. Random choices in the first coordinate remain after determining the second. Their effect is measured by the distance between two spectral phases at primes.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves all stated results with two published theorems as explicit hypotheses. See https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/REVIEW.md for the written reviews, prior work and conventions. The research issue is https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

If you use this result, please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and the proof you used.

If you use the Lean formalization, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4021](https://github.com/1337isnot1337/solved-conjectures/pull/4021)).
