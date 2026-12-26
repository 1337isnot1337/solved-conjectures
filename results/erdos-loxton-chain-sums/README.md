# Erdős and Loxton’s question on distinct sums of divisor chains of a primorial

OpenAI Codex and Cinna Davis · 26 December 2026

**Every fixed exponent $`0<\delta<1`$ works for all sufficiently large primorials.** Let $`m`$ be the product of the first $`h`$ primes. At least $`m^\delta`$ different integers $`1\le n\le m`$ can be written as

```math
n=a_1+\cdots+a_k,\qquad
1\le a_1<\cdots\lt a_k,\qquad
a_1\mid a_2\mid\cdots\mid a_k\mid m.
```

We can even require $`k=h`$, the maximum possible number of terms. The threshold for $`h`$ may depend on $`\delta`$.

Erdős and Loxton asked whether some fixed $`\delta>0`$ works. Their question is the last paragraph of §2, p. 323 of *Some problems in partitio numerorum* (1979), <https://www.renyi.hu/~p_erdos/1979-19.pdf#page=5>. The parts are positive and distinct. There is no prescribed first term or length. The sum $`m`$ itself occurs as the singleton $`(m)`$.

Write $`R(m)`$ for the number of different sums and $`R_h(m)`$ for the count at maximum length. For either count $`A`$ we prove

```math
\log\frac mA=h\log\log h+O(h).
```

Thus the proportion of integers represented tends to zero even though $`\log A/\log m\to1`$. All logarithms are natural.

## How the proof works

Start with $`m`$ and divide out its prime factors one at a time. Sum the $`h`$ resulting quotients, including 1. Group the primes into intervals $`(t,2t]`$ and use the intervals from left to right. When two orders first differ, the smaller prime gives the larger sum. Permuting within the intervals gives enough different sums to answer the question.

## Sharper growth estimates

Allowing shorter chains changes the growth by an exponential factor in $`h`$. We prove

```math
R(m)^{1/h}\sim\frac{h}{e\log 2},
\qquad R_h(m)^{1/h}\sim\frac he.
```

A chain starting at 1 groups primes into blocks according to the successive ratios. Subtracting 1 from the sum reveals all primes of the first block among its divisors, sometimes along with extras. We bound how often extra primes occur as we recover the blocks. The estimates leave open whether either count is asymptotic to a positive constant times the corresponding number of chains.

## Proof and checks

* Written proof, with the answer to the power question in §§1–3, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-loxton-chain-sums/PROOF.md>
* Source, mathematical checks and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-loxton-chain-sums/REVIEW.md>

OpenAI Codex developed the proofs, wrote the manuscript and checked the arguments in separate review passes. The power question has a [Lean proof](FORMALIZATION.md). No external refereeing is claimed.
**Lean status:** partial. The power lower bound is [proved in Lean](FORMALIZATION.md); the growth asymptotics are not. The mission files below state both theorems with proof placeholders.

[erdos-loxton-primorial-powers](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-loxton-primorial-powers) · [erdos-loxton-primorial-root](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-loxton-primorial-root)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Erdős and Loxton’s question on distinct sums of divisor chains of a primorial*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-loxton-chain-sums>. Please credit the question and the fixed-order construction to P. Erdős and J. H. Loxton. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
