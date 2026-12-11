# Growing excess and defect at every fixed radius from three on

[Proof](PROOF.md) · [Sources and scope](SOURCES.md) · [Exact checks](check.py) · [Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415)

Let $`M(d,k)=1+d\sum_{a=0}^{k-1}(d-1)^a`$ be the Moore bound. For each fixed $`k\ge3`$ we obtain a positive exponent $`\eta_k`$. For all sufficiently large $`d`$,

- graphs of minimum degree at least $`d`$ and girth at least $`2k+1`$ have order at least $`M(d,k)+d^{\eta_k}`$,
- graphs of maximum degree at most $`d`$ and diameter at most $`k`$ have order at most $`M(d,k)-d^{\eta_k}`$.

The new cases are $`k=4`$ and all $`k\ge6`$. [Garbe](https://arxiv.org/abs/2611.26037) already proves stronger estimates for $`k=3,5`$. The proof compares integer discriminants for large irreducible factors with integral traces for small factors. The two constraints together would force rational spectral weights at the endpoint of a path, which are impossible in the new cases.

This concerns fixed radius and growing degree. It does not decide the fixed-degree problems of Bollobás, the existence of a degree-57 Moore graph of diameter two or the best exponent of the gap.

Written argument with supplementary finite checks. No Lean formalization, independent review or external refereeing is claimed.

## Even girth

[The even-girth theorem](EVEN.md) answers the first question on [p. 1 of Biggs and Ito (1980)](https://doi.org/10.1017/S0305004100057303). For every fixed even girth outside $`\{4,6,8,12\}`$, the minimum excess over the even Moore bound tends to infinity with the degree. At every fixed even girth from fourteen on the proof gives a positive power of the degree. Girth ten uses a separate argument with an integer matrix and a spectral projection. [Matrix checks](check_even.py)

The separate positive-excess question for girths six, eight and twelve remains outside the result.
