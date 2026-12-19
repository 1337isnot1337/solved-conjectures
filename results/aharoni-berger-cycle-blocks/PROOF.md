# Aharoni–Berger conjecture: two-pattern cycle blocks

14 December 2026. Restricted exact-threshold theorem and algorithm. The unrestricted Aharoni–Berger conjecture is not proved here. Direct written self-audit; no independent review, formal certification, or priority claim.

## Statement

Let M₁,…,Mₙ be labeled matchings in a bipartite multigraph, each of size at least n+1. Collapse parallel support edges to one simple edge, keeping the list of all colors available on it. Suppose each component of this simple support has at most one cycle. On each such cycle C, assume every color's restriction to the edges of C is either empty or one of the two perfect matchings of C. A color may appear on some cycles and not on others, can choose different parities on different cycles, and can have arbitrary matching edges in the forest parts. Then there is a rainbow matching using every color, constructible in polynomial time.

## Local packing and safe reductions

For an even cycle of length 2m, m≥2, call the two perfect matchings the two patterns. Any set of at most m−1 colors available on the cycle can be packed, regardless of their pattern demands. Label one pattern as aᵢbᵢ, the other as aᵢ₊₁bᵢ, with indices modulo m. If k colors need the first pattern and k>0, take k successive first-pattern edges. They exclude just k+1 second-pattern edges, so at least m−1−k second-pattern edges remain; these can be assigned to the other colors. The case k=0 is immediate. Also m colors asking for the same pattern can fill the cycle.

At a stage with r colors, maintain at least r+1 edges of each. If the active simple support has a leaf edge xy, choose it in any available color and remove that color and both endpoints. Every other matching loses at most one edge: all support edges meeting either endpoint meet the nonleaf endpoint, including any parallel copies. Its size requirement falls by one. Repeat while there is a leaf edge; isolated vertices are irrelevant. The newly surviving cycles are intact original cycles, since vertex and edge deletions cannot make a new cycle. A finite graph in which each connected component has at most one cycle, without any leaf edges, has no positive-degree component except simple cycles. Remaining colors still offer exactly a pattern or nothing on each intact cycle.

Next, whenever one cycle of size 2m offers one pattern in m or more colors, pack any m of those colors into it, remove them, and discard the whole cycle. Every other color loses at most m edges, and its size requirement decreases by m. Discard any cycle no longer used. If removals make a surviving simple support only one parity of a cycle (the other is no longer offered), it is still harmless to treat it as the original pair-of-patterns block for the algorithm; only actually offered edges may be chosen. Use this block convention until all colors are placed or there is no further full same-pattern placement.

## The residual Hall inequality

Suppose r>0 remain and no cycle can be filled by m colors of one pattern. Give each remaining cycle of half-length m a capacity of s=m−1. Join a color to a cycle if it is available there. We prove that the capacities admit an assignment of all colors; the local packing then realizes it.

If a nonempty set of t colors violates Hall, let the neighboring cycles have capacities sᵢ and sum S≤t−1. Each cycle i sees at most min(t,2sᵢ) of these colors, because each pattern is now offered in at most sᵢ colors. A color adjacent to i has exactly sᵢ+1 edges there. Thus the sum of the t individual matching sizes is at most

```
sum_i (s_i + 1) min(t, 2s_i).
```

We show this is at most t(S+1). Subtract ts from the summand for a capacity s. If 2s≥t the excess is t. Otherwise it is s(2s+2−t). If t is even, all terms with 2s<t have nonpositive excess and at most one term can have 2s≥t, since S<t. If t is odd, the only positive excess below that threshold occurs at s=(t−1)/2, where the excess is (t−1)/2. When a term with 2s≥t exists, no term at s=(t−1)/2 can coexist with it under S≤t−1. Otherwise at most two of the positive terms occur, for total at most t−1. For t=1 the sum S must be zero, there are no neighboring cycles, and the bound is immediate. This proves the inequality in all cases.

But t(S+1)≤t²≤tr, while the maintained size lower bound gives at least t(r+1) edges counted with color multiplicity. Contradiction. Capacitated Hall (or a network flow with a unit supply per color) assigns the colors. All cycle packings and all earlier reductions have disjoint vertices and use disjoint color sets, so their union is the desired matching. Polynomial time follows by simple graph updates, one scan per deletion stage, and one bipartite flow.

## Prior art and audit

- [Aharoni and Berger (2009)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v16i1r119) introduced the source rainbow matching problem. [Pokrovskiy, arXiv:1609.06346](https://arxiv.org/abs/1609.06346) proves the n+o(n) full-rainbow result for general bipartite multigraphs. These do not give the exact threshold for arbitrary multigraphs.
- The exact cyclic one-spare case with every color covering all cycles, no forest pieces, and exactly n+1 vertices on either side follows from [Ma, Hou, Gao, Liu and Yin, arXiv:2108.02520v2, Theorem 1.4](https://arxiv.org/pdf/2108.02520#page=2) applied to the line graph. Their path greedy argument in §2 is also closely related to the leaf step. The scope here is the variable and potentially very sparse availability of whole patterns across arbitrarily many cycles, plus arbitrary attached forests. The counted Hall bound is for this missing-block situation.
- [Delcourt and Postle](https://arxiv.org/abs/2204.08981) supply asymptotic rainbow consequences under sparse/codegree hypotheses. [Uyar’s November 2026 manuscript](https://aliuyar.dev/math/aharoni-berger-rainbow/) has finite-order exact results and a weaker global bound, not the unrestricted exact threshold. No full proof was located in the primary sources checked for this checkpoint.
- The n+1 lower bound cannot be replaced with n for this whole class: take the standard two-alternating-pattern obstruction on C_(2n), n≥2, splitting the n colors into two nonempty groups that each offer just one of the perfect matchings. Every matching of size n is a single pattern and misses some color. This obstruction is old, not a contribution.
- Checks in the proof: leaf deletion handles parallel edges because each color is itself a matching. A saturated cycle costs each other color at most its half-length, not the length in edges. Mixed packing uses a one-slot reserve. The Hall calculation counts repeated support edges separately for different colors, as the matching-size hypothesis requires. No exhaustive computation or asymptotic estimate is a premise.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/34f2efb68de55fb389099b91f188273104688a7b/research/aharoni-berger-two-pattern-cycle-blocks.md).
