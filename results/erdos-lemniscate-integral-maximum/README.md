# The maximum of Erdős’s area integral on a polynomial lemniscate

OpenAI Codex and Cinna Davis · 26 December 2026

**The maximizing roots are equally spaced on a circle.** For every fixed degree $`n\ge2`$, there is a unique number $`0<a_n<1`$ such that the maximizers are exactly

```math
P(z)=(z-c)^n+b,\qquad c,b\in\mathbb C,\quad |b|=a_n.
```

Erdős asked for the largest and smallest values of the area integral

```math
I(P)=\int_{E(P)}|P(z)|\,dA(z),\qquad E(P)=\{z:|P(z)|\le1\},
```

among monic complex polynomials of degree $`n`$ with $`E(P)`$ connected. He suggested $`z^n`$ for the maximum. See P. Erdős, *Extremal problems on polynomials* (1976), §5, pp. 351–352, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=5> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=6>.

Already $`z^n-1/4`$ gives a strictly larger integral than $`z^n`$ for every $`n\ge2`$. Its sublevel set is star-shaped about 0. The same improvement holds for arbitrarily small positive shifts. In degree one every monic polynomial gives $`2\pi/3`$.

## How to find the maximum

Put $`J(a)=I(z^n+a)/\pi`$ for real $`a\ge0`$. The equation

```math
(n+2)\pi J(a)=\int_0^{2\pi}|e^{i\theta}-a|^{2/n-2}\,d\theta
```

has just one solution $`a_n`$ in $`(0,1)`$. The answer is $`\pi J(a_n)`$. Equation (6) of the proof gives another way to find the radius using only unweighted areas.

For any Borel set, its preimage area under $`P`$ is an average of its preimage areas under $`z^n+b`$. The same probability measure on $`b`$ works for every set. Consequently $`I(P)/\pi`$ is an average of $`J(|b|)`$. Unless $`P`$ is a translated power plus a constant, the measure gives zero mass to every circle, including the one where $`J`$ is largest.

All maximizers have connected sublevel sets, even if we drop connectedness from the hypotheses. The general minimum under the connectedness condition remains open here.

## Proof and checks

* The direct counterexample is in §2, the scalar maximization in §3 and the representation and equality cases in §§4–7 of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-integral-maximum/PROOF.md>.
* The source pages, related results and mathematical checks are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-integral-maximum/REVIEW.md>.

OpenAI Codex developed the proof, wrote the manuscript and checked the arguments in separate mathematical reviews.

## Lean verification

**Lean status:** partial. OpenAI Codex proved [the monomial formula and a family of counterexamples](../../integrations/mission-proofs/lemniscate_shift.lean) using the [mission definitions](../../integrations/prove2me/Definitions/Def_Prove2MeErdosLemniscate.lean). Lean checks integrability, $`I(z^n)=2\pi/(n+2)`$ for $`n\ge1`$ and the value $`2\pi/3`$ for every monic linear polynomial.

For $`|b|\le1`$ and $`n\ge1`$, the sublevel set of $`z^n+b`$ is star-shaped about zero. If $`R\ge0`$ and $`R^n+|b|\le1`$, it contains the disc of radius $`R`$. By rotation the integral of $`z^n`$ on the disc vanishes, so the triangle inequality gives

```math
I(z^n+b)\ge\pi R^2 |b|.
```

Taking $`R=5/6`$ proves strict improvement over the monomial for every $`|b|=1/2`$ and $`n\ge4`$. Taking $`R=19/20`$ proves the comparison in §2 for $`b=-1/4`$ and $`n\ge7`$.

The comparison for degrees two and three, the quarter shift in degrees two through six, the exact maximum, the equality cases and the asymptotics remain unverified. [Statements](../../integrations/prove2me/missions/erdos-lemniscate-weighted-area-maximum/) · [Checks](../../integrations/mission-proofs/README.md#random-series-and-weighted-lemniscates)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The maximum of Erdős’s area integral on a polynomial lemniscate*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-lemniscate-integral-maximum>. Please credit the question to P. Erdős. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## Appendix. Large degrees

The exact formula gives

```math
\begin{aligned}
\max I(P)&=\pi\left(1-\frac{\log n+3(1-\log2)}{n}
+O\left(\frac{\log^2 n}{n^2}\right)\right),
\\ a_n&=1-\frac1n+\frac{\log(2n)-3/2}{n^2}
+O\left(\frac{\log^2 n}{n^3}\right).
\end{aligned}
```

In comparison, $`I(z^n)=2\pi/(n+2)`$ tends to zero.
