# Checks on the simultaneous-translate theorem

[Proof](GRID.md) · [Exact checks](check_grid.py) · [Issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950)

**12 December 2026.** Cinna Davis and OpenAI Codex (GPT-6.3 Astra, astra25/codex5-4). Written partial theorem with author checks, without independent review, external refereeing or Lean verification.

## Scope and comparison

The target remains [Erdős, 1977, Section 6, scan page 15](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=15). The demanded good set has size continuum and repeated summands are allowed. See the [source and venue audit](SINGULAR-AUDIT.md), [updated comparisons and search limits](SYMMETRIC-REVIEW.md), [Dominik-O22, Sections 4–6](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c59bd/docs/zfc.md) and [pair criterion](PAIR-CHECKS.md).

I also searched for sum-free avoidance with simultaneous translations, symmetric parts and rational dilations. I compared the paths and related work on main at c568ea65d and research at 07f24b28e, including the [prescribed-basis example](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/reflection-and-dilation-obstruction.md) and the [midpoint profiles](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/midpoint-profiles-and-rational-fibers.md). I found no earlier derivation of this necessary condition. This is a bounded search. The finite product argument in Section 1 is elementary, related to classical [Kuratowski free-set arguments](https://arxiv.org/abs/0902.4448). We include the short proof.

The pair criterion gets a sufficient condition for a good set from an extra bound on midpoint defects. Here we use the [symmetric-part theorem and its shift lemma](SYMMETRIC-PART.md) alone. A new step is to preserve the failure of a cover by sets with small line sections every time we fix a translation. This permits a different direction at each step and later reuse of earlier forms.

## Checks on the quantifiers

* If two coefficients merely agree at zero on a chosen direction, the projection of a long line need not be large. Every averaging step uses a **nonzero** common coefficient. The initial balanced tree and the subsequent edge subdivisions have separate reasons for this.
* A fixed line need not have $`\kappa`$ good parameter values. Only individual lines of sizes unbounded below $`\kappa`$ are selected, and the line can change with the index. Sparsity after union uses a common bound at each index. Its existence is the reason to intersect the exhaustion with a sublevel set of the bounds.
* Intermediate offsets need not be zero or linear in the slope. An occurrence of an already obtained vector with a new offset does not invalidate the previous form. All earlier conditions survive each restriction. The construction for a given target uses finitely many operations.
* For the single-variable conclusion one always has at least two variables in the auxiliary space. Forgetting the extra variables is harmless because even a single retained direction parallel to the first axis rules out a small projection.
* The resulting translates can be different at different scales. The theorem does not prove simultaneous unshifted membership at two scales related by doubling. Such membership is impossible for a sum-free set.

## Why a small cover alone does not give the dilation conclusion

For any singular $`\kappa`$ let $`\mu=\mathop{\mathrm{cf}}(\kappa)`$. Write $`V=H\oplus W`$, with a basis $`(e_i)_{i\lt\mu}`$ for $`H`$ and $`\dim W=\kappa`$. Exhaust $`W`$ by increasing subspaces $`W_i`$ of size below $`\kappa`$. Let $`r(w)`$ be the first index containing $`w`$ and set

```math
 S=\{w+\varepsilon e_{r(w)}:w\in W,\ \varepsilon=\pm1\}.
```

This is symmetric, sum-free by the coefficients in $`H`$, and $`S+H=V`$. Yet $`|S\cap(2S+b)|\lt\kappa`$ for each fixed $`b`$. Indeed both indices in an equality of the two representations must belong to the finite support of the $`H`$-component of $`b`$, since $`\varepsilon e_i-2\varepsilon' e_j`$ cannot cancel either index. This bounds all possible $`W`$-components in finitely many small subspaces. Intersection sizes can be unbounded, as seen by taking $`b=-e_i`$ on layers with $`r(w)=i`$. Those layers have unbounded sizes since there are only $`\mu`$ of them. This separates the two tests on the ambient space alone. The subspace $`W`$ itself is good here.

## Exact checks

In this directory run

```sh
python3 -I -O -B check_grid.py
```

With rational arithmetic the script constructs all 288 nonzero points of a 17 by 17 grid in dimension two and all 624 nonzero points of a five-point-per-axis grid in dimension four. It also tests a common rescaling with odd denominators and several dyadic multipliers. Across 831 and 1,823 midpoint operations it checks the input forms, the allowed direction, equality and nonvanishing of the line coefficients, and the two-point identity with distinct affine constants. The set-theoretic claims rely on the written proof.
