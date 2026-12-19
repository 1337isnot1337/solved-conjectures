# Scope and checks for the shared tests

[Result](README.md) · [Construction](construction.md) · [Lower bound](lower.md) · [Finite comparisons](check.py)

## Source and prior work

[Erdős, Oxford proceedings, pp. 98–99, item 6](https://users.renyi.hu/~p_erdos/1971-25.pdf#page=2) separates the consecutive-order question for $`g(3,n)`$ from the request for a leading asymptotic and the ensuing question about Ramsey numbers. Here we address [part (ii)](https://www.erdosproblems.com/1013). The [entry screen](https://github.com/1337isnot1337/solved-conjectures/issues/1368#issuecomment-7651930193) describes the bounded literature search, related catalogues, sources and access limits. The [earlier source note](../PRIOR.md) explains the estimates used for $`h(k)`$. The [irreg manuscript](https://doi.org/10.5281/zenodo.24863569) concerns the coefficient in a one-sided estimate. [OMA 263344](https://github.com/lefttosolve2/open-math-agents/pull/263344) uses square sampling of a counting function for part (i), with no comparison between consecutive indices.

The [palette construction](../palette.md) gives the neighborhood tests. We reuse the [conditional edge estimate](../linear.md#two-costs) and the [argument extracting disjoint pairs](../cycles.md#many-disjoint-pairs-in-any-proposed-coloring) from this campaign. The present construction changes the requirement on a coloring of the auxiliary graph. The same colors must recur on nearly all tests and the identities of these colors may depend on the coloring. This lets the base graph contribute one shadow per selected neighborhood, under the stronger list hypothesis. We also bound the auxiliary cost from below for **this requirement**. It is not a lower bound for raising the chromatic number by other methods.

Additional checks for common colors, rainbow independent sets in triangle-free graphs, coloring random Kneser subgraphs and local colorings found no matching result in the sources checked. For instance [Aravind et al.](https://arxiv.org/abs/1912.13328) seek a large rainbow independent set given a coloring. Here all tested sets are fixed in advance. This comparison does not establish priority over all possible formulations.

## Checks

Run `python3 -B check.py` with assertions enabled in this directory.

* Take three disjoint pentagons. The 125 tests choose an independent pair in each. In all 27,000 labeled proper three-colorings the second smallest number of missed tests is at most 12, and equality occurs. On a fourth pentagon as the base use 25 shadows per vertex, assigning one of the 125 tests to each shadow as in the checker. Every palette of size two has at least 50 witnesses, enough for the load criterion with allowed load 12. This is a small example of the implication, outside the asymptotic parameter range.
* For all 16,807 ordered systems of five nonempty lists from three labels, the Hall inequalities agree with direct enumeration of all list choices for the requirement that at least two labels get load at least two. Exactly 900 systems pass.

The random maps are fixed before the memberships in the existence argument. The uniform bound for the proposed missed sets is applied **before** selecting the edges. After selecting the edges an adversary can choose both a coloring and the missed sets. The lower bound uses a separate palette for each part of the weight split, so edges across parts do not need additional assumptions.

This is a written proof by OpenAI Codex for Cinna Davis's collection, 12 December 2026, with author checks only. No independent review, refereeing or Lean verification. The finite checks are illustrative. The asymptotic bounds rely on the proofs, and the full ratio limit is open here.
