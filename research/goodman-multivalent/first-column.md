# The first column suffices for the Lyzzaik–Styer inequalities

[Goodman project](README.md) · [Issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516) · [Statement and sources](audit.md)

**Partial reduction, 12 December 2026.** For each integer $P\ge1$, the sharp determinant bounds for every degree $p\le P$ follow from the bounds for the first column alone at those degrees. In the first column one must still prove the bound at **every** index above the degree. This reduction does not prove that bound or address general multivalent functions outside the polynomial composition class.

## Notation and claim

Let $f(z)=z+O(z^2)$ be analytic and univalent in the unit disk and let $g$ be its local inverse at zero. Write $T_p$ for truncation of a power series in $w$ through degree $p$. For $1\le k\le p$ put

```math
R_{p,k}(z)=(-1)^{p-k+1}\left(z^k-(T_p(g^k))(f(z))\right).
```

It vanishes through degree $p$. For $n>p$ its coefficient, up to sign, is the multiplier of the initial coefficient $b_k$ in the [polynomial composition problem](large-indices.md#1-alternating-weights). Write $R^K$ for the same series at the Koebe function $K(z)=z/(1-z)^2$. The telescoping formula in that argument gives

```math
[z^n]R^K_{p,k}
=\frac{2k(n+p)!}{(p+k)!(p-k)!(n-p-1)!(n^2-k^2)}>0
\qquad(n>p).
```

Write $U\preceq V$ when every coefficient of $U$ is bounded in modulus by the corresponding nonnegative coefficient of $V$. The claim is that if $R_{q,1}\preceq R^K_{q,1}$ for every $1\le q\le P$, then $R_{p,k}\preceq R^K_{p,k}$ for all $1\le k\le p\le P$, for the same $f$.

## Proof

Let $k\ge2$, $l=p-k+1$, and $d_j=(-1)^{j-1}[w^j]g(w)$. Since $g^{k-1}$ has order $k-1$, only terms of $g$ through degree $l$ contribute to the truncated product

```math
T_p(g^k)=\sum_{j=1}^{l}(-1)^{j-1}d_j w^j T_{p-j}(g^{k-1}).
```

Evaluate at $w=f(z)$ and subtract from $z^k$. Inserting $z^{k-1}(T_l g)(f(z))$ between the two expressions and applying the signs in the definition gives the exact recursion

```math
R_{p,k}=z^{k-1}R_{l,1}
       +\sum_{j=1}^{l}d_j f^j R_{p-j,k-1}.
```

Indeed the first sign exponent is $l$, and in the sum the two exponents $p-k+1+j-1$ and $(p-j)-(k-1)+1$ differ by $2j-2$.

By the Bieberbach theorem $f\preceq K$. The [inverse coefficient estimate](inverse.md) with exponent one gives

```math
|d_j|\le \frac1j\binom{2j}{j-1}=(-1)^{j-1}[w^j]K^{-1}(w).
```

Induct on $k$, starting with the assumed first column. Each term in the sum uses $k-1\le p-j\le P$, so the induction hypothesis applies. Coefficientwise domination is preserved under multiplication and addition by the triangle inequality. Thus the right side is dominated by the same expression at $K$. All its summands at $K$ have nonnegative coefficients, and the recursion identifies their sum with $R^K_{p,k}$. This proves the claim.

The converse follows by selecting $k=1$. In particular, a violation in any column would imply a first-column violation for the same normalized function at some degree no greater than the original one. The proof gives no reason for the violating index to stay fixed.

This is a written research note from worker 01, with the recurrence supplied by the algebra subagent. It has no independent referee review or Lean verification.
