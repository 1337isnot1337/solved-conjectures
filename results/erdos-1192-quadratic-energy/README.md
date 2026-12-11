# Erdős 1192 and the energy of polynomial graphs

How many nonquadratic coordinates does a finite-field construction need to meet the square-mean bound for an additive basis?

**Partial result.** For order $r\ge 3$ and $d$ input variables over a prime field, set $k=\min(d,r-1)$. The exact threshold for the energy estimate is

```math
 h_* = k(r-1)-\frac{k(k+1)}2 .
```

Below this threshold, even allowing errors whose $r$-fold sum has at most $p^h$ values costs a factor of at least # Erdős 1192 and the energy of polynomial graphs

How many nonquadratic coordinates does a finite-field construction need to meet the square-mean bound for an additive basis?

**Partial result.** For order $r\ge 3$ and $d$ input variables over a prime field, set $k=\min(d,r-1)$. The exact threshold for the energy estimate is

```math
 h_* = k(r-1)-\frac{k(k+1)}2 .
```

Below this threshold, even allowing errors whose $r$-fold sum has at most $p^h$ values costs a factor of at least p^{h_*-h}`$ in energy. The loss survives encoding the field coordinates as integer digits. Matching graphs exist using polynomials of degree at most $r$, and cubics suffice for $d\ge 2r-4$. At order three, one nonquadratic coordinate is necessary and sufficient in every input dimension.

**What remains open.** [Erdős’s problem](https://www.erdosproblems.com/1192) asks for an asymptotic additive basis of each order with a linear bound on the sum of squared representation counts. The graphs above give the required energy bound at the threshold. A single graph has too few unordered sums to cover the group. A construction giving both coverage and the energy estimate is still needed.

[Proof](PROOF.md) · [Sources and author checks](REVIEW.md) · [Finite checks](check_algebra.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/802)

This written result has had author self-review only. It has no Lean verification or independent review.

**Credit.** Cinna Davis and OpenAI Codex. If you use the theorem, please cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1192-quadratic-energy/PROOF.md), and credit [Erdős’s original question](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11).
