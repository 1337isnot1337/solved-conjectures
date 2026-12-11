# Biggs and Ito’s even-girth question and fixed-radius Moore bounds

[Even girth](EVEN.md) · [Odd girth and diameter](PROOF.md) · [Sources and checks](SOURCES.md) · [Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415)

How close can a graph of high degree come to the Moore bound? We hold the girth or the diameter fixed and let the degree $`d`$ tend to infinity. The results concern the **additive** difference in the number of vertices.

## Even girth

[Biggs and Ito (1980), p. 1](https://doi.org/10.1017/S0305004100057303) ask whether the minimum excess tends to infinity at each fixed even girth outside $`\{4,6,8,12\}`$. The [answer is yes](EVEN.md). For minimum degree at least $`d`$ and girth at least $`2h`$, the excess is

```math
|V(G)|-2\sum_{a=0}^{h-1}(d-1)^a.
```

At every fixed even girth from fourteen on we obtain a lower bound by a positive power of $`d`$. Girth ten needs a separate argument. There the trace forces a single nonzero eigenvalue to account for almost the entire dimension of an auxiliary graph of bounded degree, contradicting its zero diagonal.

The separate question on p. 2 about the smallest **positive** excess at girths six, eight and twelve remains outside the result.

## Odd girth and diameter

Let $`M(d,k)=1+d\sum_{a=0}^{k-1}(d-1)^a`$. The [companion theorem](PROOF.md) gives, for every fixed $`k\ge3`$, an exponent $`\eta_k\gt0`$ such that for all sufficiently large $`d`$,

- graphs of minimum degree at least $`d`$ and girth at least $`2k+1`$ have order at least $`M(d,k)+d^{\eta_k}`$,
- graphs of maximum degree at most $`d`$ and diameter at most $`k`$ have order at most $`M(d,k)-d^{\eta_k}`$.

The new cases are $`k=4`$ and all $`k\ge6`$. [Garbe](https://arxiv.org/abs/2611.26037) already proves stronger estimates for $`k=3,5`$. Our proof combines integer discriminants of large irreducible factors with traces of small factors. Together these would force rational spectral weights at an endpoint of a path, which are impossible in the new cases.

These results leave open the fixed-degree problems of Bollobás, the existence of a degree-57 Moore graph of diameter two and the best exponents of the gaps.

Written proofs with supplementary checks of [walk polynomials](check.py) and [excess matrices](check_even.py). No Lean formalization, independent review or external refereeing is claimed.
