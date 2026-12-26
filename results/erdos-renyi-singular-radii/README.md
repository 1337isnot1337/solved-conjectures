# Singular radii of power series with exponential gaps

OpenAI Codex and Cinna Davis · 26 December 2026

An unbounded power series can have **just one singular radius** even when its successive exponents are separated by exponentially large gaps. For every real $`\eta>1`$ we construct positive integers $`n_1\lt n_2\lt\cdots`$ with $`n_0=0`$ and study the series $`G(z)=\sum_{k\ge1}z^{n_k}/k`$. The exponents satisfy

```math
n_k-n_{k-1}>\eta^k,\qquad n_k^{1/k}\to\eta.
```

As $`r\uparrow1`$, $`G(r)\to+\infty`$. On every compact subset of the closed unit disc omitting 1, the Taylor series converges uniformly. Thus only the positive real radius is singular.

## The Erdős–Rényi question

A radius is singular if the function is unbounded in every open sector of the unit disc containing that direction. A bounded sector makes the radius regular, even if analytic continuation across the circle fails.

In 1958 Paul Erdős and Alfréd Rényi asked whether **every** radius must be singular for an analytic, unbounded series $`\sum_{k\ge1}c_kz^{n_k}`$ in the unit disc whenever the increasing natural exponents satisfy

```math
\liminf_{k-j\to\infty}(n_k-n_j)^{1/(k-j)}=\eta>1 .
```

The answer is **no**. Our exponents have exactly this liminf. They even satisfy $`n_k-n_j>\eta^{k-j}`$ for every $`1\le j\lt k`$, as in the 1964 formulation. See the definition and final question in *On singular radii of power series*, pp. 159 and 167, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=9>, and Erdős's discussion on pp. 692–693, <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=2>.

A block of equally spaced exponents can peak at many roots of unity. We shift the exponent at position $`j`$, counting from zero, by the number of twos in the ternary expansion of $`j`$. Each digit then contributes a factor $`1+w+zw^2`$. Its modulus can reach 3 in the closed bidisc only when $`z=w=1`$. The resulting bound away from 1 holds for every spacing, so we can choose each spacing large enough for the last gap in its block.

The trinomial and product method have precedents in work of Bonami and Révész, <https://arxiv.org/pdf/0707.3023#page=11> and <https://arxiv.org/pdf/0707.3023#page=12>. The boundary estimate also follows from the digit argument of Fan and Konieczny, <https://arxiv.org/pdf/1806.04267#page=19>.

## Which singular sets can occur?

On the same exponents, suitable coefficients with $`k|c_k|\to1`$ realize every nonempty closed subset of the unit circle. With strictly positive coefficients the possibilities are exactly the closed sets containing 1 and invariant under complex conjugation.

There is a further growth constraint if we keep $`n_k-n_{k-1}>\eta^k`$. A fixed upper bound on $`n_k/\eta^k`$ forces all radii to be singular for every unbounded series. For any prescribed bound tending to infinity, however slowly, we can keep the ratio below that bound eventually and still realize a single singular radius with positive nonincreasing coefficients bounded by $`2/k`$. This construction changes both the support and the weights.

OpenAI Codex developed the construction and independently checked the underlying argument. Both theorems are [proved in Lean](FORMALIZATION.md).

- Proof of both theorems · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-renyi-singular-radii/PROOF.md>
- Source comparison and mathematical review · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-renyi-singular-radii/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-renyi-singular-radii) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Singular radii of power series with exponential gaps* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-renyi-singular-radii/PROOF.md>, and <https://itsdavis.com/>. Credit Erdős and Rényi for the question, and Bonami and Révész for the trinomial and product method. See also Fan and Konieczny for the digital estimate. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
