# Kelly–Ulam: lifting colored walk profiles by Seidel switching

**Status:** proved deck invariant and sufficient one-card reconstruction criterion. Not an unrestricted resolution. Direct written self-audit only; no independent review, formal certification, or priority claim.

## 1. What the colored deck gives

Let a simple graph have at least three vertices and a named vertex coloring. Its colored vertex deck consists of ordinary one-vertex deletions retaining the names of the surviving colors. Write $S=J-I-2A$ for its Seidel matrix, $R(z)=(zI-S)^{-1}$, and let $X$ have the original color-indicator columns. A vertex profile $b_v$ is the column transpose of row $v$ of $RX$.

**Theorem 1.** The colored deck determines each deleted vertex's original color, the rational vector $b_v$, and $R_{vv}$, attached to its actual colored one-deletion card. In particular it determines every original color-rooted Seidel walk profile, not merely the bilinear sums over color classes. No rational rank or independence hypothesis is needed.

**Proof.** From each card it is clear how many vertices of each color remain; the original sizes follow from the counts across the deck. To obtain $P=\det(zI-S)$ put $M=(z+1)I+2A$. The rank-one determinant is affine in the coefficient of $J$; thus
```math
 P=\tfrac12\bigl(\det M+\det(M-2J)\bigr).
```
Both terms come from the ordinary-deck adjacency characteristic polynomial theorem of Tutte applied to the graph and its complement: $M-2J=(z-1)I-2\bar A$. For any actual card the corresponding Seidel characteristic polynomial is directly calculable.

For any assignment of signs to colors let $s$ be the corresponding signed ones vector on vertices and $`D_s=\mathop{\mathrm{diag}}(s)`$. Ordinary Seidel switching gives a simple graph with adjacency
```math
 A_s=\tfrac12(J-I-D_s S D_s).
```
Switching commutes with restriction to a vertex-deleted card, since each surviving vertex keeps its original color. Hence the ordinary deck of $A_s$ is obtained by switching the known colored cards and forgetting their colors. By Tutte it determines
```math
 P_s=\det(zI-S+ss^{\mathsf T})
     =\det((z+1)I+2A_s).
```
The second equality follows by conjugating with $D_s$. For the corresponding particular deleted card $v$, the two cofactor ratios are $R_{vv}=P_{-v}/P$ and $`(zI-S+ss^{\mathsf T})^{-1}_{vv}=(P_s)_{-v}/P_s`$. The rank-one update identity now gives
```math
 (Rs)_v^2=\frac{P_s}{P}
      \left(\frac{P_{-v}}P-\frac{(P_s)_{-v}}{P_s}\right).
```
Take the rational square root with leading term $s_v/z$, whose sign is known from the missing color. The assigned leading term is nonzero for every vertex and every sign pattern. Taking all signs positive and, for each color, flipping just that color, gives each coordinate of $b_v$ by taking half a difference. This requires no matching of equal-polynomial cards across switches: each polynomial in the numerator is calculated from the **same** input colored card. All formulas are rational identities, so poles do not affect the reconstruction.

## 2. Rebuilding the missing incidence row from one card

Fix one colored card, with omitted type $(c(v),b_v)$. For every surviving vertex $w$ calculate its actual profile $b_w^{(-v)}$ in that card using the restricted color indicators. The block inverse identity gives
```math
 b_w^{(-v)}=b_w-\frac{R_{wv}}{R_{vv}}b_v .
```
The constant-color labels are retained, so candidates for $b_w$ are deck-listed profiles of the surviving color $c(w)$ whose difference from $b_w^{(-v)}$ lies in the line spanned by $b_v$ over $\mathbb Q(z)$. The profile vector $b_v$ is nonzero, since its own color coordinate has leading term $z^{-1}$.

**Theorem 2.** If this set of candidate **values** is a singleton for every surviving vertex in any one card, the graph is reconstructible as a colored graph. More generally it suffices that every surviving vertex has only one possible incident bit under the following test. For a candidate $b$, find the unique scalar $q$ with $b-b_w^{(-v)}=q b_v$. Discard it if $q$ has no expansion $q=\pm z^{-1}+O(z^{-2})$, or if
```math
  \bigl((zI-S[-v,-v])^{-1}\bigr)_{ww}+q^2 R_{vv}
```
does not match a deleted-diagonal rational function for that candidate color and profile in the parent list. Of the remaining candidates, the $z^{-1}$ coefficient of $q$ is $S_{wv}$, so $+1$ means no edge and $-1$ means an edge. If all remaining candidates give the same bit separately at each $w$, append the missing vertex to the actual card and use those bits for its entire incidence row.

For the proof, the actual ratio $R_{wv}/R_{vv}$ passes all filters by the block inverse formula, including its diagonal version, and its leading coefficient gives the true sign because $w\ne v$ and $S_{wv}\in\lbrace-1,1\rbrace$. Any competitor with the same colored deck has the same list and the same filtered tests on an isomorphic copy of this card. Thus every required incidence is forced. Repeated profiles do not harm the singleton-value case: all occurrences of the same profile give the same scalar and bit on that card. Ignoring type multiplicities in the filters only weakens the certificate and cannot yield a false reconstruction.

A convenient stronger hypothesis is that for this omitted type, no difference of two distinct same-color profiles lies in the rational line through $b_v$. It can be checked directly on the profile list and implies the singleton-value criterion even if many vertices share a profile. If it holds for every omitted type, all one-deletion cards can be consistently recolored by the full parent profiles. One can then apply Theorem 1 to the refined colored deck and repeat when the new step is certified. This is a conditional lift of the deck, not an assertion that standard color refinement commutes with deletion. In a one-color deck all profiles live in a single rational line, so the stronger difference condition need not hold; the bit filters still make sense.

## 3. Use with the ordinary deck

Suppose some named anchors are recognizable in every **one-deletion** card when present and their absence is recognizable. For instance each anchor's original degree differs by at least two from all other original degrees, leaving a disjoint range after a single deletion. The cards in which all anchors survive give the complete colored one-deletion deck of the hidden graph after the anchors are removed: color each remaining vertex by its actual adjacency pattern to the surviving anchors. The named anchor-to-anchor edges are seen directly on those cards. If the hidden graph has at least three vertices, either reconstruction criterion above can be applied there. Once the hidden colored graph is recovered, the color vectors specify every incidence to the anchors.

This reduction does not require recognizing anchors on the two-deletion or smaller ordinary cards. It also does not assume each old color appears only once; longer walks in the colored hidden graph can split vertices that have identical adjacency to the anchors.

## Attribution and audit

Seidel's switching and matrix rank-one identities are classical. [Greaves and Yatsyna](https://arxiv.org/abs/1806.08323) develop the linkage between adjacency and Seidel characteristic polynomials; [Lv, Wang, Wang and Zhang](https://doi.org/10.1016/j.laa.2025.09.020) discuss Tutte's characteristic-polynomial theorem and the spectral reconstruction literature. [Verbitsky's work on reconstructional color refinement](https://doi.org/10.1016/j.tcs.2025.115321) concerns information available from stable colorings of the cards; the present criterion uses exact colored cards and tests whether parent labels can be recovered from them. Compare the [marked response spans note](MARKED-RESPONSE-SPANS.md), which requires marks to survive and be identifiable on the smaller cards it uses. The contribution here is the simultaneous recovery of every color-indicator response on each omitted-vertex record and an incidence-row criterion from its card; priority is unverified. The written audit checked determinant scaling and signs, correct pairing of switched card numerators, the leading terms including negative color signs, restrictions of seeds with nonzero omitted coordinates, and the role of repeated profiles.
