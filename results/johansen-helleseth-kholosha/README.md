# The Johansen–Helleseth–Kholosha exponential-sum conjectures

[Gold sum](PROOF.md) · [Kloosterman identity](COMPANION.md) · [Cross-correlation distribution](CORRELATION.md) · [L-polynomial factorization](FACTORS.md) · [Sources and checks](AUDIT.md)

**Gold sum.** The exponential sum depends only on the greatest common divisor. For every $`n,k\ge1`$, with the absolute trace of the binary field and $`d=\gcd(n,k)`$,

```math
\sum_{x\in\mathbb F_{2^n}^\times}(-1)^{\mathop{\mathrm{Tr}}(x^{2^k+1}+x^{-1})}
=
\sum_{x\in\mathbb F_{2^n}^\times}(-1)^{\mathop{\mathrm{Tr}}(x^{2^d+1}+x^{-1})}.
```

This answers the question attributed to [Johansen, Helleseth and Kholosha (2009)](https://doi.org/10.1109/TIT.2009.2032854), stated in full in [Liu, Harrison and Luo, Conjecture 2](https://arxiv.org/pdf/1309.5674v3#page=3) and [Carlet and Thornburgh, Conjecture 5.19](https://arxiv.org/pdf/2608.23888v2#page=32).

**Companion identity.** Let $`\gcd(k,n)=1`$, $`Q=2^k`$, $`L=\mathbb F_{2^n}`$ and $`\psi`$ be its canonical additive character. With $`f(1)=0`$ and $`f(v)=v^Q(v^Q+1)/(v^Q+v)^{Q+1}`$ elsewhere on $`L^\times`$,

```math
\sum_{v\in L^\times}\psi(f(v))=\sum_{x\in L^\times}\psi(x+1/x).
```

This proves [Liu, Harrison and Luo, Conjecture 4](https://arxiv.org/pdf/1309.5674v3#page=4) and extends it to even degrees. Together the identities answer [Helleseth and Li, Open Problem 6](https://arxiv.org/pdf/2407.16072v1#page=19) in full. For the binary sequence family in that question the [cross-correlation frequencies](CORRELATION.md) are independent of $`k`$.

## More than the sign sum

For any extension $`L/E`$ of finite fields of characteristic two, choose a generator $`\sigma`$ of its Galois group. As $`x`$ runs through the nonzero elements of $`L`$, the joint distribution

```math
\big(\mathop{\mathrm{Tr}}_{L/E}(x\sigma(x)),
\mathop{\mathrm{Tr}}_{L/E}(1/x),
\mathop{\mathrm{N}}_{L/E}(x)\big)
```

is independent of the choice. The proof encodes the consecutive products of the conjugates as weights on a cycle. The coefficients of the cycle's matching polynomial recover the statistics. On the associated spectral curve, a square of a line bundle changes the Frobenius rotation while preserving the recurrence. This works even when the curve is singular.

## Polynomial factors and cross-correlation

The smooth projective models of $`y^2+y=x^{2^k+1}+x^{-1}`$ and the same equation with $`k`$ replaced by $`d`$ have equal point counts over $`\mathbb F_{2^n}`$. In particular the coprime point-count conjecture holds, giving the divisibility of L-polynomials in [Ahmadi, McGuire and Rojas-León, Theorem 23](https://arxiv.org/pdf/1409.8510). There is a further [factorization theorem](FACTORS.md) resolving their [Conjecture 12](https://arxiv.org/pdf/1409.8510v1#page=10). For the smooth model $`D_k`$ of the first equation,

```math
L(D_k,T)=L(D_1,T)\prod_{\substack{a\mid k\\a\gt1}}H_a(T^a),
\qquad H_a\in\mathbb Z[T].
```

The proof realizes each factor as a determinant on a Frobenius eigenspace. The main additional step is to compare cyclic recurrences when Frobenius has several orbits on the positions. The [block classification](BLOCKS.md) describes the extra objects, and a [count of pairs of ideals](FLAGS.md) gives the sign for even periods.

For the companion identity two projective coordinates turn the original rational expression into the weights of the same cycle. The period matrix at one controls the number of lifts of a labelled cycle. Its similarity class is preserved by the same twist. The correlation consequence uses the published four-variable count for odd degrees.

**Credit and verification.** Written proofs by OpenAI Codex in Cinna Davis's project, 12 December 2026. Author checks and exact finite examples are documented in the [audit](AUDIT.md). No independent review or external refereeing.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) checks the reductions and some small cases. The main step of each identity is an explicit unproved hypothesis.
