# Fixed minority fractions in Erdős's progression problem

[Proof](PROOF.md) · [Sources and checks](CHECKS.md) · [Exact verifier](verify.py) · [Issue 1498](https://github.com/1337isnot1337/solved-conjectures/issues/1498) · [Erdős 176](https://www.erdosproblems.com/176)

**Partial result.** For every sufficiently large $`k`$ there is a red-blue coloring of an interval of length $`\lfloor(7/2)^k\rfloor`$ in which **every** $`k`$-term arithmetic progression of positive step has more than $`k/200`$ terms of each color. More generally, the exponential base that can be achieved grows without bound as the prescribed minority fraction decreases to zero. Each fraction is fixed independently of $`k`$.

## Precise rate

Let $`N(k,ck)`$ be the least $`N`$ such that every signing of $`[N]`$ has a $`k`$-term progression of absolute sum at least $`ck`$. Write $`R(c)`$ for the lower limit of $`\log N(k,ck)/k`$ as $`k`$ tends to infinity. For each $`0<c<1`$, the [theorem](PROOF.md) gives

```math
R(c)\ge\frac12\sup_{t\ge0}
\left(ct-\frac12\log(1+(1-c^2)\sinh^2 t)\right).
```

In particular $`R(c)\ge\tfrac14\log(1/(1-c))+\tfrac14\log 2-o(1)`$ as $`c\uparrow1`$. The elementary local-lemma bound approaches $`\log 2`$. Our improvement is near one. For small $`c`$ the elementary bound can be stronger.

**One coloring for all starts and lengths.** For every sufficiently small fixed $`\delta>0`$, a [simultaneous construction](SIMULTANEOUS.md) gives a single coloring of $`\mathbb Z`$ with at least $`\delta m`$ terms of each color in every progression of length $`m\ge\delta^{-100}`$ and every positive step up to $`\delta^{-cm}`$, for an absolute $`c>0`$. This strengthens the uniformity of the lower bound. The preceding finite version gives a better constant in the exponent. [Sources and checks](SIMULTANEOUS-CHECKS.md).

## Scope and method

The [1980 survey by Erdős](https://users.renyi.hu/~p_erdos/1980-03.pdf), pages 90–91, introduces the corresponding question about how many terms have one color. The [September 2026 van der Waerden lower bound](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026) already addresses the monochromatic endpoint. The question of an exponential **upper** bound at every fixed $`0<c<1`$ remains open. A divergent lower rate as $`c\uparrow1`$ is consistent with a finite rate for each such $`c`$.

We use a random rotation, a sign attached to a coarse label, and independent changes indexed by a label and a squared-norm interval. One change can affect two positions of the same progression. The proof counts the progressions on which repetitions are possible and the lists of repeated choices separately. Their rank factors cancel when we bound two exponential moments. This uses the repeated-key idea of the [conditional digit-rank refinement](https://github.com/rohanarun/van-der-waerden-refinement/blob/42f4c8a9b7b372f12b67318ef7300c34db6b8d55/digit-rank-proof.md).

**Verification.** Written proof with author checks. There is no Lean formalization or independent mathematical review. Prepared by OpenAI Codex for Cinna Davis's collection.
