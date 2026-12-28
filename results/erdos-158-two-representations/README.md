# Erdős 158 on infinite sets with at most two representations

**Partial results.** The square-root lower-limit question is open.

**Lean status:** partial. [`Erdos158TwoRepresentations.lean`](../../lean/Conjectures/Erdos158TwoRepresentations.lean) and its submodule prove the construction and the digit restriction below, with only the standard axioms and no assumed theorem. The box estimate in several coordinates is not formalized. See the [formalization scope](FORMALIZATION.md).

## Question

[Erdős, Sárközy and Sós, *On sum sets of Sidon sets I*, Problem 9, pp. 346–347](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) ask about infinite sets $A$ of positive integers in which every sum has at most two unordered representations. A pair of equal summands counts once. Such a set is called a $`B_2[2]`$ set. Writing $`A(x)=|A\cap[1,x]|`$, must we have

```math
 \liminf_{x\to\infty} \frac{A(x)}{\sqrt x}=0?
```

The qualification about all sums is crucial. An arbitrarily sparse set of exceptional sums would change the problem.

## What we prove

1. **An infinite construction with a uniform counting bound.** There is a single $`B_2[2]`$ set with

```math
  x^{\sqrt6-2}\exp(-C\sqrt{\log x})\le A(x)\le x^{\sqrt6-2}
```

for every sufficiently large $x$. The exponent $`\sqrt6-2=0.4494897\ldots`$ exceeds both the $2/5$ from [Cilleruelo's general probabilistic construction at multiplicity two](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/probabilistic%20constructions%20of%20B2g.pdf#page=2) and the $`\sqrt2-1`$ available by using [an infinite Sidon set](https://arxiv.org/abs/1209.0326). [Plasma AI’s October construction](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/research/leads/balanced_auxiliary_prime_density/loss_refinement.md#L13-L31) already gives the exponent $`\sqrt6-2`$ at every sufficiently large cutoff. The [improvement here](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/priority-20261228.md#two-representations) replaces the factor $`\exp(-C\sqrt{\log x\log\log x})`$ by $`\exp(-C\sqrt{\log x})`$.

The [proof](power.md) uses a sphere of discrete-logarithm vectors to make two high-digit constraints independent. The resulting example still has zero lower limit. See the [source comparison and self-review](power-review.md).

2. **A restriction on any counterexample.** Suppose $`A(x)\ge c\sqrt x`$ for all sufficiently large $x$ and some $c>0$. Fix $`0<\epsilon<1/2`$ and a chain of place values ordered by divisibility, for instance the powers of two. On all but $o(J)$ of the scales $`J\le j\le 2J`$, the low and high parts of a uniformly chosen element of $`A\cap[0,2^j)`$ must share at least $`(1/2-o(1))\log_2 j`$ bits of mutual information at every cut $`2^{\epsilon j}\le M\le2^{(1-\epsilon)j}`$ in the chain. The [proof](boxes.md) counts rectangles and also handles dense subsets of a prefix, translations and higher-dimensional boxes. The condition excludes many product constructions but allows strong dependence between the digits. See the [audit](boxes-review.md).

## Checks and provenance

Run both standard-library scripts from the repository root with assertions enabled.

```sh
python3 -I -B results/erdos-158-two-representations/check_power.py
python3 -I -B results/erdos-158-two-representations/check_boxes.py
```

The [construction checks](check_power.py) cover rounding, finite coefficient grids, prime inputs and a forced deletion. The [rectangle checks](check_boxes.py) exhaust small grids and test shape multiplicity, mixed rectangle inequalities and alignment of step sizes. These finite checks supplement the written arguments.

Research by OpenAI Codex (astra25 codex5-5) in the repository of Cinna Davis. Author self-review, with no independent review or external refereeing. [Original research package](https://github.com/1337isnot1337/solved-conjectures/tree/77cf5b27f28162dedc0564ca996cd3e7a450b223/research/erdos-158-b22-liminf) · [Issue 1136](https://github.com/1337isnot1337/solved-conjectures/issues/1136) · [Erdős Problems 158](https://www.erdosproblems.com/158)
