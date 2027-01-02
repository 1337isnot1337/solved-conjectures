# Lean formalization: strong edge colorings from clique weights and center deletions

[Lean source](../../lean/Conjectures/ErdosNesetrilStrongEdge.lean) · [Submodules](../../lean/Conjectures/ErdosNesetrilStrongEdge) · [Written proof](PROOF.md)

**Status: partial.** All Lean proofs are complete, in the namespace `ErdosNesetrilStrongEdge`. Three cited published theorems are not in Mathlib and enter as explicit named hypotheses:

* `PengWuTheorem4`, the reciprocal clique inequality of Peng and Wu with its equality case, used by the component theorem and its consequences;
* `BrooksTheorem`, used by the two-step extension for odd $`d`$ and the three-step extension;
* `CranstonRabernTheorem`, used by the three-step extension.

The extension theorems for $`j = 1`$ (both parities) and for $`j = 2`$ with even $`d`$ use no hypothesis. Gallai's theorem on critical graphs with connected complement, used by the clique lemma, is already proved in the repository as `GeneralPositionNordhausGaddum.gallai` and is reused. No claim of the written note is taken as a hypothesis. The computer-assisted degree-five theorem with 31 colors is not formalized (see the last section).

## What the definitions model

Graphs are Mathlib's `SimpleGraph V` on a finite type `V`. Edges are elements of `Sym2 V`.

* `Conflict G e f`: some endpoint of $`e`$ equals or is adjacent to some endpoint of $`f`$. `conflictGraph G` is the square of the line graph: distinct edges of `G` are adjacent when they conflict.
* `IsStrongEdgeColoring G c`: conflicting edges get different colors. `HasStrongEdgeColoring G k`: some `c : Sym2 V → ℕ` is strong and takes values below $`k`$ on the edges. `isStrongEdgeColoring_iff` says color classes are induced matchings (`IsInducedMatching`), and `hasStrongEdgeColoring_iff` says this is `chiOn (conflictGraph G) G.edgeFinset ≤ k`.
* `B d` is $`d^2 + \lfloor d/2 \rfloor^2`$.
* `chiOn J S` is the chromatic number of `J` induced on a finite set `S` (from `GeneralPositionNordhausGaddum`). `degIn J C x` is the degree of $`x`$ inside $`C`$ and `nd J C x` $`= |C| - 1 - \deg_C x`$ its nondegree.
* `restrict G S` keeps the edges of `G` with both ends in `S`; `compSet G c` is the vertex set of a connected component and `edgesIn G S` the edges inside `S`.
* `crossEdges G U` is the set $`X`$ of edges meeting the centers $`U`$, and `restrict G Uᶜ` is $`G[W]`$.

## The clique lemma and the two finishing steps

`cliqueLemma`: for every finite set $`C`$ of vertices of any graph $`J`$ on a finite type and every real $`h \ge 2`$ there is a clique $`Q \subseteq C`$ with

```math
\min\Bigl(1, \frac{2\chi(J[C]) - |C|}{h}\Bigr) \le \sum_{x \in Q} \frac{1}{h + \mathrm{nd}_C(x)}.
```

`StrictAt J C c` says every closed degree in $`C`$ is below $`c`$ and every nonempty clique has $`\sum 1/(c - 1 - \deg_C x) \lt 1`$. Then:

* `chiOn_le_of_strict_of_card_le`: $`|C| \le 2p`$ and $`c \le 2p + 2`$ give $`\chi \le p`$;
* `chiOn_le_of_strict_of_noIndepTriple`: no independent triple and $`c \le 2p + 1`$ give $`\chi \le p`$;
* `chiOn_le_of_strict_peeling`: with $`R = \lfloor 2k + 2 - c \rfloor \ge 0`$ and $`|C| \le 2k + R`$, $`\chi \le k`$.

**Lean excerpt**

```lean
theorem chiOn_le_of_strict_peeling [Fintype V] : ∀ (k : ℕ) (C : Finset V) (c : ℝ),
    StrictAt J C c → 0 ≤ ⌊(2 * k + 2 : ℝ) - c⌋ →
      (C.card : ℤ) ≤ 2 * k + ⌊(2 * k + 2 : ℝ) - c⌋ → chiOn J C ≤ k
```

The section "Limits of the size argument" is `chiOn_le_of_partial_card` and `chiOn_le_of_partial_noIndepTriple`: a subset $`S`$ colored with $`r \le K`$ colors, every other site having at least $`b`$ neighbors in $`S`$, extends to $`K`$ colors under $`c - b \le 2(K - r) + 2`$ and $`|C \setminus S| \le 2(K - r)`$, or under $`c - b \le 2(K - r) + 1`$ and no independent triple in $`C \setminus S`$.

## The component theorem, assuming Peng and Wu

`PengWuTheorem4` states, for every finite simple graph and every positive integer $`D`$ bounding all adjacent degree sums, with $`c = 5D^2/8`$: every closed conflict degree is below $`c`$, every nonempty clique $`Q`$ of the conflict graph has $`\sum_{e \in Q} 1/(c - 1 - d_H(e)) \le 1`$, and equality forces $`Q`$ to be the edge set of a balanced blow-up of $`C_5`$ with parts of size $`D/4`$ (`IsBalancedC5Blowup`). This is the statement quoted in the section "Input and notation" of the written proof.

`componentTheorem`: if all degrees are at most $`\Delta`$ and every component with an edge has some $`D \gt 0`$ bounding its adjacent degree sums with $`R = \lfloor 2B(\Delta) + 2 - 5D^2/8 \rfloor \ge 0`$ and at most $`2B(\Delta) + R`$ edges, then $`G`$ has a strong $`B(\Delta)`$-edge-coloring. `hasStrongEdgeColoring_of_obstructions` is the minimal-obstruction form, for any palette $`k`$: it asks that every induced subgraph of the conflict graph minimal with chromatic number above $`k`$ has at most $`2k + R`$ sites, and that equality cliques fit in $`k`$ colors (automatic for $`k = B(\Delta)`$ by `card_le_B_of_blowup`).

**Lean excerpt**

```lean
theorem componentTheorem (hPW : PengWuTheorem4) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hcomp : ∀ c : G.ConnectedComponent, (edgesIn G (compSet G c)).Nonempty →
      ∃ D : ℕ, 0 < D ∧ (∀ u v, G.Adj u v → u ∈ compSet G c → G.degree u + G.degree v ≤ D) ∧
        0 ≤ ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋ ∧
        ((edgesIn G (compSet G c)).card : ℤ) ≤
          2 * (B Δ) + ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋) :
    HasStrongEdgeColoring G (B Δ)
```

The consequences in the README, all assuming `PengWuTheorem4`:

* `even_componentTheorem`: even $`\Delta`$, every component has at most $`5\Delta^2/2 + 2`$ edges.
* `even_componentTheorem_vertices`: even $`\Delta`$, every component has at most $`5\Delta`$ vertices.
* `even_inducedMatching_components`: even $`\Delta`$, no size bound, if each component has an induced matching $`M`$ such that no three of its other edges form an induced matching. `even_inducedMatching` is the version with one matching for the whole graph (it needs $`\Delta \ge 1`$).
* `odd_componentTheorem_noAdjacentMax`: odd $`\Delta`$, no two adjacent vertices of degree $`\Delta`$, at most $`2B(\Delta) + \lfloor 3\Delta/2 + 15/8 \rfloor`$ edges per component.
* `odd_componentTheorem_unrestricted`: odd $`\Delta`$, palette $`k = \lfloor 5\Delta^2/4 \rfloor`$, at most $`2k + 1`$ edges per component; `odd_palette_loss` gives $`k - B(\Delta) = (\Delta - 1)/2`$.

The discard-and-reinsert remark of the section "The resulting bounds" is `chiOn_le_of_peelOK`: sites whose current conflict degree is below the palette size can be discarded one at a time and reinserted in reverse order. `hasStrongEdgeColoring_of_peeled_pieces` combines it with `PengWuTheorem4`: after an admissible peeling sequence, if the remaining sites split into pieces with no conflicts between pieces, each with at most $`2k+R`$ sites, then $`G`$ has a strong $`k`$-coloring.

## Extending a coloring after deleting centers

Here all degrees of $`G`$ are at most $`d`$, `hW` is a strong coloring of $`G[W]`$ with $`B(d - j)`$ colors, and the conclusion is `HasStrongEdgeColoring G (B d)`. PROOF.md states more: the given coloring of $`G[W]`$ is kept. The extension theorems do not record this. `extend_of_cross_keep` proves the assembly step in that stronger form, but the extension theorems are not restated with it. Nonemptiness of $`U`$ is not needed.

* `extension_one_odd`: $`d`$ odd, $`U`$ independent, each vertex of $`W`$ has at most one center neighbor.
* `extension_one_even`: $`d \ge 2`$ even, each center has at most one center neighbor, each vertex of $`W`$ at most one.
* `extension_two_even`: $`d \ge 2`$ even, $`U`$ independent, each vertex of $`W`$ has at most two center neighbors.
* `extension_two_odd` (assumes `BrooksTheorem`): the same for odd $`d \ge 3`$. The no-clique step is `clique_le_two`: no clique of the conflict graph on $`X`$ has $`5d - 5`$ members.
* `extension_three` (assumes `BrooksTheorem` and `CranstonRabernTheorem`): $`d \ge 4`$ even, $`U`$ independent, each vertex of $`W`$ has at most three center neighbors, from $`B(d - 3)`$ colors.

**Lean excerpt**

```lean
theorem extension_three (hBrooks : BrooksTheorem) (hCR : CranstonRabernTheorem)
    (hdeg : ∀ v, G.degree v ≤ d) (hd : Even d) (hd4 : 4 ≤ d)
    (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') (h3 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 3)
    (hW : HasStrongEdgeColoring (restrict G Uᶜ) (B (d - 3))) : HasStrongEdgeColoring G (B d)
```

`cliqueEstimate` is the general clique estimate: for independent centers, at most $`a`$ centers at each exterior vertex and a nonempty clique $`Q`$ inside $`X`$, there is an exterior $`x`$ maximizing the number $`r`$ of centers joined to it by members of $`Q`$ (`load U Q x`), with $`r \ge 1`$, those centers among the $`s`$ center neighbors of $`x`$, and

```math
|Q| + (s - r) \le sd + r(d - s) + \min(r, a - r)(d - 1).
```

`clique_le_three` derives $`\omega \le 6d - 8`$ for $`a = 3`$ and $`d \ge 4`$. The remark on the two-step condition is `degree_restrict_le_sub_two`: if each exterior vertex of degree $`d`$ sees exactly two centers and each of degree $`d - 1`$ at least one, then $`G[W]`$ has maximum degree at most $`d - 2`$. The counting remark is `double_coverage_count`: a $`d`$-regular host with independent centers and exact double coverage has $`(d + 2)|U| = 2|V|`$.

The assumed theorems, in the generality used by the sources:

**Lean excerpt**

```lean
def BrooksTheorem : Prop :=
  ∀ (α : Type) [DecidableEq α] (J : SimpleGraph α) (S : Finset α) (Δ : ℕ), 3 ≤ Δ →
    (∀ x ∈ S, degIn J S x ≤ Δ) → (∀ Q ⊆ S, J.IsClique (Q : Set α) → Q.card ≤ Δ) →
      chiOn J S ≤ Δ

def CranstonRabernTheorem : Prop :=
  ∀ (α : Type) [DecidableEq α] (J : SimpleGraph α) (S : Finset α) (Δ : ℕ), 13 ≤ Δ →
    (∀ x ∈ S, degIn J S x ≤ Δ) → (∃ x ∈ S, degIn J S x = Δ) →
    (∀ Q ⊆ S, J.IsClique (Q : Set α) → Q.card + 4 ≤ Δ) → chiOn J S ≤ Δ - 1
```

`BrooksTheorem` is Brooks' theorem in its clique form for maximum degree at least three, applied to each component. `CranstonRabernTheorem` is the contrapositive of Cranston and Rabern, Theorem 1: a graph with $`\chi \ge \Delta \ge 13`$ contains $`K_{\Delta - 3}`$.

## What is not covered

* The degree-five theorem (`degree-five-31.md`): every graph of maximum degree at most five has a strong edge coloring with 31 colors. Its list-coloring criterion and the two exhaustive C++ programs `enumerate_31.cpp` and `check_overlap.cpp` are not formalized, and that enumeration stays outside Lean.
* Illustrative remarks in the written proof: the example family built from disjoint copies of the complete graph on $`d - 1`$ vertices, the remark that regular graphs of girth at least five have conflict degree $`2\Delta(\Delta - 1)`$, and the remark that the first limit condition needs $`b \ge 2r + \Delta - 2`$ for unrestricted odd degree. The small-graph checks in `verify.py` only illustrate inequalities that are proved here in general.
* The cited works of Liu–Wang–Shao, Runze Wang, Cheng–Wang, Hu–Kong–Xue and Garcia–Lidický–Methuku are background, not claims of this note. The external Lean proof of Garcia, Lidický and Methuku concerns their Theorem 1.2 for large maximum degree, a different statement, and is not duplicated here.
