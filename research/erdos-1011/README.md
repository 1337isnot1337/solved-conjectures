# Erdős's triangle threshold at six colors

**Later comparison.** [Koch’s 27 December revision, Theorem 1](https://zenodo.org/records/25685165/files/Koch-1011.pdf#page=1) reports the same six-color cutoff of 170 as his 12 December paper. For seven colors it reduces his cutoff from 8,887 to 2,987, retaining $`-191\le C_7\le241`$. This gives a range for the constant and a sufficient order for the formula. The exact constant and least such order are separate questions. We have not checked the revised computation.

**Partial result for [Erdős #1011](https://www.erdosproblems.com/1011).** For all $`n\ge372`$, the least number of edges forcing a triangle in an $`n`$-vertex graph of chromatic number at least six is

```math
f_6(n)=\left\lfloor n^2/4\right\rfloor-6n+1.
```

The proof is computer-assisted. The extremal example starts from a 46-vertex, 237-edge graph. The upper bound reduces a priori unbounded graphs to three possible 12-vertex deletions.

[Six-color proof and replay](CONSTANT.md) · [Three-case reduction](SIX.md) · [General theorems](PROOF.md) · [Sources and attribution](PRIOR.md) · [Audit](REVIEW.md)

## General results

Let $`g(r)`$ be the least number of vertices that must be deleted to obtain a bipartite graph, minimized over triangle-free graphs of chromatic number at least $`r`$. Let $`h(k)`$ be the least order of a triangle-free graph of chromatic number at least $`k`$.

- For $`r\ge3`$, we obtain $`h(r-2)\le g(r)\le h(r-2)+1`$. In particular $`g(6)=12`$.
- Among triangle-free graphs on $`n\ge5k`$ vertices requiring at least $`k`$ vertex deletions to become bipartite, the sharp maximum edge count is $`\lfloor(n-k)^2/4\rfloor+k^2`$. A stronger inequality uses the independence number of the deleted graph.
- A finite list depending only on $`r`$ evaluates the edge maximum at every order, with an effective transition to a single shifted quadratic. The observation that an exact algorithm exists is due to Simonovits, as reported by Tyomkyn and Uzzell. The general numerical coefficients and the optimal cutoff for six colors remain undetermined here.

## Further bounds on the general threshold

The [seven-color census and rainbow criterion](SEVEN.md) give $`g(7)=23`$. The [support bound](SUPPORT.md) gives the maximum of two adjacent shifted quadratics for every chromatic parameter $`r`$ once $`n`$ reaches $`\exp(r\log r+O(r\log\log r))`$. At seven colors the [order-23 deletion bound](DELETIONS.md) gives a single shifted quadratic for $`n\ge12675`$, with additive correction between $`-191`$ and $`276`$ for the edge maximum. The [43-vertex base](SMALL-LIFT.md) gives the lower bound from order 108. The exact correction remains open.

The [vertex-cover reduction](COVERS.md) gives a faster search for the eventual correction when the deletion size is one above the minimum order. At seven colors at most 491 labels per side need to be listed explicitly, with a rule for adding the rest.

## Verification

The [small checks](verify.py) test the deletion inequalities on all labeled triangle-free graphs through order six and check balancing and construction identities. They are separate from the finite proof of the six-color upper bound. The [classification](classify.py), [construction](construction.py) and [upper-bound verifier](upper.cpp) are proof components. See [replay instructions](CONSTANT.md#6-replay).

The seven-color bounds use [order-22 coloring certificates](SEVEN.md), an [explicit construction](SMALL-LIFT.md) and [an order-23 census check](DELETIONS.md#3-reproduction).

This is a written and computational result. It has no independent mathematical review or Lean verification. See [tracking issue #1344](https://github.com/1337isnot1337/solved-conjectures/issues/1344).
