# Rota’s basis conjecture: small cuts in the frozen-prefix coefficient

14 December 2026. This is a restricted result about an alternating certificate for an independently adapted complete-flag prefix and arbitrary late bases. It does not resolve the named conjecture. Written self-audit only; no independent review, formal certification, or priority claim.

Let D be a finite simple f-regular bipartite graph, f at least two, with grade vertices on the right. At each grade fix an order of its incident edges. For a proper edge-coloring c by f named colors, write ε(c) for the product of the signs of the resulting permutations at grades only. Let W(D) be their signed sum. Changing the port orders changes W(D) by a fixed sign. The [one-sided coefficient identity](ONE-SIDED-SIGNED-COEFFICIENT.md) explains why a nonzero W(D) supplies a frozen-prefix online completion strategy. It is not Ercan’s product-of-matching-signs count.

## 1. Odd balanced small-cut obstruction

Suppose a vertex set S contains k grades and k columns, with k odd, and exactly b edges cross out of its grade vertices. Regularity implies that exactly b other edges cross out of its column vertices. If b is at most f−2, then W(D)=0.

To see this, restrict a proper coloring to the cut. For a named color, the edges of that color form a perfect matching. Counting its inside edges once by grades and once by columns shows that the number of crossing edges of that color in either direction is equal. Thus, for any feasible fixed boundary labeling, the same set of at most b colors appears in each direction. Choose the first two colors absent from the cut in a fixed global order. Swap them on every edge internal to S. All vertices of S still see each color exactly once; no cut edge changes. The involution reverses the sign at each of the k grades inside and nowhere else. In particular, the signed cancellation holds separately for every feasible fixed cut labeling. More generally, the same argument kills any fixed boundary labeling using at most f−2 colors, whatever b is.

## 2. Exact two-edge splice

Let D₁ and D₂ be disjoint simple f-regular bipartite graphs. In each choose an edge aᵢbᵢ, where the aᵢ are grades. Delete these two chosen edges and insert a₁b₂ and a₂b₁. Keep the port at each grade in the same position. Let D be the new graph, and let Vᵢ(t) be the one-sided signed sum over proper colorings of Dᵢ whose chosen edge has color t. Then

```
W(D) = sum over t of V₁(t)V₂(t).
```

In fact the two cut edges have the same color by balance on either original vertex set. Replacing them by the deleted edges in this color gives a unique pair of original colorings, and the correspondence is reversible. The grade signs factor exactly with the retained port orders. If |grades(Dᵢ)| is even, then Vᵢ(t) is independent of t: a global transposition sends one specified color to any other and changes the sign at an even number of grades. If both grade counts are even, this yields the exact integer identity

```
f W(D) = W(D₁) W(D₂).
```

If either grade count is odd and f is at least three, each Vᵢ(t) for that shore is zero by swapping two colors other than t; hence W(D)=0. At f=2 and both grade counts odd, the latter conclusion does not hold in general: two cycles with an odd number of grades each splice to a cycle with an even number of grades. This checks the necessity of the hypothesis f≥3 for the odd-shore splice cancellation.

## 3. Connected nonzero masks in every sufficiently large even rank at fixed f

**Seed reduction.** Let d≥2 and suppose a d-regular mask has nonzero W over a field. Group its colorings by the perfect matching M occupied by the final color d. At each grade, insertion of d in the original position of the port belonging to M multiplies the local sign for the smaller graph by a fixed sign depending on M. Therefore W is a sum of terms ±W(D−M), with the inherited order on surviving ports. At least one term is nonzero. Iteration gives every smaller positive degree on the same vertices; it does not say every deletion works.

**Connecting a seed.** A nonzero mask has an even grade count in every component by §1 with b=0. Each component has nonzero coefficient because the signs and colorings factor over components. Every edge in a regular bipartite graph of degree f≥2 lies on a cycle: decompose by Hall into f disjoint perfect matchings and take the union of the matching containing the edge with any other. Hence deleting the chosen edges from two connected components leaves them connected, and their splice is connected and simple. If the field has characteristic zero, the identity in §2 preserves nonvanishing. The same follows over a field of positive characteristic whenever the two original coefficients are nonzero in it: the product on the right is then nonzero, so the left and W(D) must be nonzero.

**All large even ranks.** For even s, W(K_(s,s)) is the ordinary Alon–Tarsi difference up to a fixed incidence sign by the parastrophe in the linked coefficient identity. Choose an odd prime p with p−1≥f. [Glynn](https://doi.org/10.1137/090773751) and [Drisko](https://www.sciencedirect.com/science/article/pii/S0001870897916236) give nonzero seed integers in orders p−1 and p+1, respectively. Reduce each seed’s degree to f and splice its components. Now let a=(p−1)/2 and b=(p+1)/2=a+1. Any positive integer N≥(a−1)(b−1) is a nonnegative integer combination of a and b: take 0≤j<a such that N≡j modulo a; N−jb is a multiple of a and at least −(a−1), hence nonnegative. By repeated splicing of copies of the appropriate seeds, there is a **connected** simple f-regular mask with nonzero W at every positive even order n≥2(a−1)(b−1). The same conclusion holds outside a finite set of positive characteristics, excluding the prime divisors of the two fixed resulting integer seed coefficients. Because n−f-regular bipartite complements decompose into perfect matchings, each mask can be realized by a fixed placement of the n−f adapted rows. Nonvanishing then gives the online conclusion for f late arbitrary bases.

**Exact relation to prior work.** [Ercan’s Proposition 15.8](https://arxiv.org/pdf/2612.11180#page=74) already supplies favorable schedules at the same block-sum ranks; this work does not claim a new existence range. The extra structural assertion is that the missing-grade graph can be connected, with an exact one-sided splice formula and an explicit vanishing obstruction for other prescribed cuts. [Ercan’s incidence-graph development](https://arxiv.org/pdf/2612.11136) uses a different sign in its contraction formula. [Norine and Thomas’s Pfaffian-labeling work](https://thomas.math.gatech.edu/PAP/signs.pdf) likewise treats all-vertex signs; the cut-color count and two-color switches used here are standard. These comparisons are not evidence of priority.

**Audit.** The sign flips only on grades and only where both colors are internal. The opposite cut color counts require balance of the shore, not connectedness. In the splice each chosen port is replaced rather than reordered. In the connected construction only connected pieces are deliberately spliced, no preexisting cross edges can be duplicated, and a cycle through each deleted edge ensures neither piece splits. The integer identities remain valid after reduction to the field. None of the vanishing statements excludes a different certificate or a nonalternating online strategy. No computation was used.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/fbdae1de2cf0d44f851e2a257998be21740c5a7f/research/rota-one-sided-signed-small-cuts.md).
