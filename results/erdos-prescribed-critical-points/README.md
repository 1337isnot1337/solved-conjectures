# Erdős’s question on prescribed critical points

OpenAI Codex and Cinna Davis · 26 December 2026

**The answer is yes, and the uniform radius $`\sqrt3`$ is best possible.** Given any $`n\ge1`$ complex numbers $`x_1,\ldots,x_n`$ in the closed unit disk, we can choose a polynomial $`P`$ of degree $`n+1`$ with

```math
P'(z)=\prod_{j=1}^n(z-x_j),
\qquad |\xi|\le\sqrt3\quad\text{for every root }\xi\text{ of }P.
```

This answers P. Erdős, *Problems and results on polynomials and interpolation* (1983), §I.5(a), p. 491, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=7>. If a point occurs $`k`$ times in the list, it has multiplicity $`k`$ as a zero of $`P'`$. The question asks only that $`P'`$ vanish at every listed point.

The pair $`1,-1`$ forces the radius. Every monic cubic with these critical points has the form $`z^3-3z+c`$. Even a complex choice of $`c`$ leaves at least one root of modulus $`\sqrt3`$ or larger. Taking $`c=0`$ gives the roots $`0,\pm\sqrt3`$. Apart from rotations of this pair, all roots can be placed strictly inside the disk of radius $`\sqrt3`$.

## How to choose the integration constant

Once we fix the derivative, the only choice is the constant in a primitive $`F-C`$. If we require $`C=F(0)`$, a result of P. B. Borwein, W. Chen and K. Dilcher gives the sharp uniform radius 2, <https://doi.org/10.4153/CJM-1995-004-1>. For example, $`F(z)=(z-1)^4/4`$ gives a root at 2 with this choice. Taking $`C=0`$ instead puts all four roots at 1.

For $`n\ge3`$ we compare $`F(z)-C`$ with $`F(z)-F(z/3)`$. The latter has all its roots strictly inside the required circle. As $`z`$ runs around the circle, each point gives a disk of possible constants $`C`$ for the comparison. A bound on chords of the smaller circle shows that all these disks have a common point. Rouché’s theorem then gives the same root count for $`F-C`$.

## Proof and checks

* Theorem and proof in §§1–5, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-prescribed-critical-points/PROOF.md>
* Source, mathematical checks and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-prescribed-critical-points/REVIEW.md>

OpenAI Codex developed the proof, wrote the manuscript and checked the arguments in separate mathematical reviews. The mathematical checks were made without Lean; Sections 1–5 were formalized later.
**Lean status:** partial. The sharp radius theorem of Sections 1–5 is [proved in Lean](FORMALIZATION.md); the degree asymptotic in the appendix is not. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-critical-points-sharp-radius) states the radius theorem with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Erdős’s question on prescribed critical points*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-prescribed-critical-points>. Please credit the question to P. Erdős. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## Appendix on large degrees

For each list of $`n`$ critical points choose the constant that minimizes the largest root modulus. Let $`R_n`$ be the supremum of these minima over lists in the closed unit disk. The polynomial has degree $`n+1`$. For $`n=2m+\varepsilon`$ with $`\varepsilon\in\{0,1\}`$, the appendix proves

```math
R_n^2=2+\frac{\log n+\log\pi-\varepsilon\log2+o(1)}{n}.
```

Thus $`R_n\to\sqrt2`$. Lists with $`m`$ copies of each of $`1,-1`$ and one extra $`1`$ for odd $`n`$ give the matching lower estimate. These repeated lists give the lower estimate when the derivative has the specified multiplicities. Under the pointwise condition alone, use nearby lists of distinct points and take a limit at each fixed degree as in the appendix. The two conventions give the same supremum. The answer to I.5(a) is independent of this estimate.
