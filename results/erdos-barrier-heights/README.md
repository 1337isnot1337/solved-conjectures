# Erdős’s barrier heights for prime factors and divisors

On [page 72 of his 1979 Acta paper](https://users.renyi.hu/~p_erdos/1979-23.pdf#page=2), Erdős defines the height

```math
H_f(n)=\max_{m\lt n}\bigl(m+f(m)-n\bigr)=\max_{1\le h\lt n}\bigl(f(n-h)-h\bigr).
```

He writes that it would not be very difficult to prove $`H_\nu(n)/\log\log n(\log\log\log n)^{1/2}\to c\gt0`$ for almost all $`n`$, where $`\nu`$ counts distinct prime factors. He calls $`H_d(n)\to\infty`$ for the divisor function $`d`$ quite possible but hopeless.

**Partial result.**

- **Prime factors.** Let $`n`$ be uniform up to $`X`$ and $`L=\log\log X`$. After centering at $`L+\sqrt L\,u_L`$ and scaling by $`\sqrt L/u_L`$, where $`u_L\sim\sqrt{\log L}`$ is defined in the proof, the heights for $`\omega`$ and $`\Omega`$ converge jointly to one standard Gumbel variable. The maximizing distance on the same scale is an independent mean-one exponential. Both are asymptotically independent of the quarter-root Gaussian crossing count from [Pomerance–Sárközy’s fluctuation conjecture](../pomerance-sarkozy-fluctuations/). With probability tending to one the two heights are attained uniquely at the same integer. Consequently $`H_f(n)=\log\log n+(1+o(1))\sqrt{(\log\log n)(\log\log\log n)}`$ in natural density for $`f=\omega,\Omega`$. Neither grouping of the printed normalization has a finite positive limit. No claim is made about what Erdős intended.
- **Divisors.** For the divisor function, and for every multiplicative $`f`$ with $`f(p)=b\gt1`$ and $`b\le f(p^j)\le C(j+1)^C`$, the height has order $`(\log X)^{\kappa}(\log\log X)^{-\beta}`$ in probability, with explicit exponents. For $`d`$ they are $`\kappa\approx2.988206`$ and $`\beta\approx0.451245`$. In particular $`H_d(n)\to\infty`$ in natural density. The lower bound in probability already follows from [Goudout’s Theorem 1](https://arxiv.org/pdf/1607.08666#page=2), so no priority is claimed for it. The new part is the matching upper bound with the exact power of $`\log\log X`$.

**Still open.** Whether $`H_d(n)\to\infty`$ along every sequence of integers, whether $`\nu`$ (or $`\Omega`$, or $`d`$) has infinitely many barriers ([Erdős #413](https://www.erdosproblems.com/413)), and conjectures (3) and (4) on the same page ([Erdős #679](https://www.erdosproblems.com/679)) are not addressed.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and assumes no published theorem. Second project-worker review; no independent human review. The package is published under the owner’s [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

[Prime-factor proof](PRIME-FACTORS.md) · [Divisor proof](DIVISORS.md) · [Source, prior work and review](REVIEW.md) · [Finite checks](check.py) · [Discovery issue #1503](https://github.com/1337isnot1337/solved-conjectures/issues/1503) · [Research PR #1526](https://github.com/1337isnot1337/solved-conjectures/pull/1526)

**Credit.** OpenAI Codex and Cinna Davis. The prime-factor proof reuses the Poisson comparison from this collection’s [Pomerance–Sárközy proof](../pomerance-sarkozy-fluctuations/PROOF.md). [Élie Goudout’s local laws for ω in almost all short intervals](https://arxiv.org/abs/1607.08666) give the divisor lower bound by another route. If you use this result, please cite [Cinna Davis](https://itsdavis.com/) and the specific [prime-factor](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-barrier-heights/PRIME-FACTORS.md) or [divisor](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-barrier-heights/DIVISORS.md) proof, and credit [Erdős’s original question](https://users.renyi.hu/~p_erdos/1979-23.pdf#page=2).
