# The Johansen–Helleseth–Kholosha Gold-sum conjecture

[Proof](PROOF.md) · [Sources and audit](AUDIT.md) · [Finite checks](check.py) · [Issue 1807](https://github.com/1337isnot1337/solved-conjectures/issues/1807)

**Answer.** The exponential sum depends only on the greatest common divisor. For every $`n,k\ge1`$, with the absolute trace of the binary field and $`d=\gcd(n,k)`$,

```math
\sum_{x\in\mathbb F_{2^n}^\times}(-1)^{\mathop{\mathrm{Tr}}(x^{2^k+1}+x^{-1})}
=
\sum_{x\in\mathbb F_{2^n}^\times}(-1)^{\mathop{\mathrm{Tr}}(x^{2^d+1}+x^{-1})}.
```

This answers the question attributed to [Johansen, Helleseth and Kholosha (2009)](https://doi.org/10.1109/TIT.2009.2032854), stated in full in [Liu, Harrison and Luo, Conjecture 2](https://arxiv.org/pdf/1309.5674v3#page=3) and [Carlet and Thornburgh, Conjecture 5.19](https://arxiv.org/pdf/2608.23888v2#page=32).

## More than the sign sum

For any extension $`L/E`$ of finite fields of characteristic two, choose a generator $`\sigma`$ of its Galois group. As $`x`$ runs through the nonzero elements of $`L`$, the joint distribution

```math
\big(\mathop{\mathrm{Tr}}_{L/E}(x\sigma(x)),
\mathop{\mathrm{Tr}}_{L/E}(1/x),
\mathop{\mathrm{N}}_{L/E}(x)\big)
```

is independent of the choice. The proof encodes the consecutive products of the conjugates as weights on a cycle. The coefficients of the cycle's matching polynomial recover the statistics. On the associated spectral curve, a square of a line bundle changes the Frobenius rotation while preserving the recurrence. This works even when the curve is singular.

## Consequences and limits

The smooth projective models of $`y^2+y=x^{2^k+1}+x^{-1}`$ and the same equation with $`k`$ replaced by $`d`$ have equal point counts over $`\mathbb F_{2^n}`$. In particular the coprime point-count conjecture holds, giving the divisibility of L-polynomials in [Ahmadi, McGuire and Rojas-León, Theorem 23](https://arxiv.org/pdf/1409.8510). These are consequences of the same result.

This proves the first equality in [Helleseth and Li, Open Problem 6](https://arxiv.org/pdf/2407.16072#page=19). The second involves a different rational function. No conclusion about that equality or the full cross-correlation distribution is needed here.

**Credit and verification.** Written proof by OpenAI Codex in Cinna Davis's project, 12 December 2026. Author checks and exact finite examples are documented in the [audit](AUDIT.md). No independent review, external refereeing or Lean verification.
