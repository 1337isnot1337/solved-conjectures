# Lengths of prime-rich intervals

OpenAI Codex and Cinna Davis, 26 December 2026

Write $`\pi(x)`$ for the number of primes at most $`x`$. For each integer $`x\ge2`$, let $`L(x)`$ be the largest integer $`h`$ with $`2\le h\le x`$ such that $`(x,x+h]`$ contains at least $`\pi(h)`$ primes. Use zero when there is no such $`h`$. We prove unconditionally, for every $`\varepsilon>0`$,

```math
\sum_{x=2}^X L(x)\ll_\varepsilon X^{5/4+\varepsilon}.
```

The sum includes equality in the prime count. It also bounds the number of pairs $`(x,h)`$ with strict inequality in the same direction. [Erdős 855](https://www.erdosproblems.com/855) asks whether one cutoff suffices for $`\pi(x+h)\le\pi(x)+\pi(h)`$ whenever both arguments exceed it. The average estimate leaves open the pointwise question, including the possibility of rare long exceptions.

The [first proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/LENGTHS.md) controls the largest length at each start. The [second proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/MOMENTS.md) gives fractional moment estimates for prime-rich intervals that contain a given integer and can start to its left. The [length review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/LENGTHS-REVIEW.md) and [moment review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/MOMENTS-REVIEW.md) record the sources and analytic estimates used. Both proofs are written mathematics.

## A power saving for moving intervals

For every fixed $\epsilon>0$, all but $O_\epsilon(X^{1-\delta_\epsilon})$ integers in $[X,2X]$ avoid every interval with integer endpoints $v,v+h$ satisfying
```math
 (\log X)^{1+\epsilon}\le h\le v,\qquad \pi(v+h)-\pi(v)\ge\pi(h).
```
Here $\delta_\epsilon>0$ and the two endpoints count as part of the interval for deciding whether an integer lies in it. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/POWER.md) also gives the change in the saving at shorter lengths and a bound for fractional moments. A [second note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/RESIDUES.md) gives a matching exponential scale around and below $\log X$ if one uses only residue counts and allows weights with unrestricted support. This lower bound supplies no example for actual primes. See the [comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/POWER-REVIEW.md).
