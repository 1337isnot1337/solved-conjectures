# Lean formalization of the minimum-degree layer theorems

The target is the written result on Harary's edge reconstruction conjecture in this directory ([landing page](README.md)), parts 1–3. Everything lives in the namespace `EdgeReconstructionMinDegree`. The vertex type is any `Fintype V` with decidable equality, so `Fin n` is included. Graphs are Mathlib `SimpleGraph V`. The edge deck `edgeDeck G` is the multiset, indexed by `G.edgeFinset`, of the isomorphism classes of `G.deleteEdges {e}`. Here `IsoClass` is the quotient of `SimpleGraph V` by `Nonempty (· ≃g ·)`. Two graphs form a counterexample pair when `edgeDeck G = edgeDeck H` and `¬ Nonempty (G ≃g H)`.

The core theorems below take the deck equality, non-isomorphism, $4 \le \lvert E(G)\rvert$ and the absence of isolated vertices in $G$ (`hiso : ∀ v, 0 < G.degree v`). With $d$ the minimum degree and $L$ the set of vertices of degree $d$ (`lowSet`), each conclusion holds for $X = G$ and for $X = H$. The isolate-stripping step of the written proof is formalized separately (see the next section), so parts 1–3 are also proved for arbitrary graphs.

- `first_layer` (part 1): $H$ has the same minimum degree as $G$, and $L$ is independent. A vertex of degree $d+t$ with $t \ge 1$ has at most $t$ neighbours in $L$ (`lowNbrs`). Every vertex outside $L$ has at least $d$ neighbours outside $L$ (`remDeg`).
- `second_layer_edge` (part 2): if $bc$ is an edge outside $L$ and both ends have exactly $d$ neighbours outside $L$, then $b$ or $c$ has exactly one neighbour in $L$.
- `four_path` (part 3): suppose also that both ends have exactly one neighbour in $L$. Then the neighbours $a$ of $b$ and $e$ of $c$ in $L$ are distinct, and $`a\,b\,c\,e`$ is an induced $P_4$. Each of the four vertices has exactly $d-1$ neighbours off the path, and all of them have degree greater than $d$. Delete the three path edges and put them back along the reordering $\pi$ of the four vertices. Each result is isomorphic to $G$ or $H$, and it is isomorphic to $X$ exactly when $\pi$ is even. Further, $`\lvert\mathrm{Aut}\,G\rvert = \lvert\mathrm{Aut}\,H\rvert`$. No automorphism of the frozen exterior acts on the four vertices by an odd permutation. No two of the four vertices have the same neighbourhood off the path.

## Stripping isolated vertices

`strip G` is the subgraph of $G$ induced on its vertices of positive degree, with vertex type `NZ G`; `strip_iso_induce` identifies it with Mathlib's `G.induce {v | 0 < G.degree v}`.

- `strip_isolates`: let $G$, $H$ be nonisomorphic graphs on a common finite vertex type with equal edge decks and $4 \le \lvert E(G)\rvert$, isolated vertices allowed. Then there is a graph `H'` on `NZ G` isomorphic to `strip H`, and the pair `strip G`, `H'` again has equal edge decks and is nonisomorphic. Also `strip G` has the same number of edges as $G$, the same vertex degrees and no isolated vertices.
- `layers_after_stripping`: under the same hypotheses, the conclusions of `first_layer`, `second_layer_edge` and `four_path` hold for $X =$ `strip G` and $X =$ `H'`. This is parts 1–3 as the README states them, after stripping the original isolates.

The proof follows the README. The stripped vertex sets have the same size because the deck determines the number of isolated vertices (`hist_eq_of_deck` at degree $0$). Each card of the stripped graph agrees with the corresponding original card up to isolated vertices (`CoreEq`, an adjacency-preserving bijection between the vertices of positive degree). Two graphs on vertex sets of equal size that agree in this sense are isomorphic (`iso_of_coreEq`). This gives a well-defined map `stripCls` on isomorphism classes, and `edgeDeck_comap` shows it carries the original deck to the stripped deck. The same relation and `iso_of_coreEq` show that an isomorphism of the stripped graphs would extend to one of $G$ and $H$, since the original graphs have equally many vertices.

The deck consequences are proved in the file rather than assumed. `hist_eq_of_deck` recovers the degree histogram by Kelly-type star counting and downward induction from the top degree. `completion_balance` is the signed double count of (non-edge, isomorphism) pairs against (edge, isomorphism) pairs. `setup_of_deck` packages these. No classical lemma enters as a hypothesis.

**Lean excerpt**

```lean
theorem first_layer (hdeck : edgeDeck G = edgeDeck H) (hne : ¬ Nonempty (G ≃g H))
    (h4 : 4 ≤ G.edgeFinset.card) (hiso : ∀ v, 0 < G.degree v)
    (X : SimpleGraph V) (hX : X = G ∨ X = H) :
    X.minDegree = G.minDegree ∧
    (∀ x y, X.Adj x y → x ∈ lowSet X → y ∈ lowSet X → False) ∧
    (∀ y t, 1 ≤ t → X.degree y = X.minDegree + t → lowNbrs X y ≤ t) ∧
    (∀ v, v ∉ lowSet X → X.minDegree ≤ remDeg X v)
```

**Lean excerpt**

```lean
theorem second_layer_edge (hdeck : edgeDeck G = edgeDeck H) (hne : ¬ Nonempty (G ≃g H))
    (h4 : 4 ≤ G.edgeFinset.card) (hiso : ∀ v, 0 < G.degree v)
    (X : SimpleGraph V) (hX : X = G ∨ X = H) {b c : V} (hbc : X.Adj b c)
    (hb : b ∉ lowSet X) (hc : c ∉ lowSet X) (hrb : remDeg X b = X.minDegree)
    (hrc : remDeg X c = X.minDegree) :
    lowNbrs X b = 1 ∨ lowNbrs X c = 1
```

The full statement of `four_path` is in the source.

**Lean excerpt**

```lean
theorem strip_isolates {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H)
    (hne : ¬ Nonempty (G ≃g H)) (h4 : 4 ≤ G.edgeFinset.card) :
    ∃ H' : SimpleGraph (NZ G),
      Nonempty (H' ≃g strip H) ∧
      edgeDeck (strip G) = edgeDeck H' ∧
      ¬ Nonempty (strip G ≃g H') ∧
      (strip G).edgeFinset.card = G.edgeFinset.card ∧
      (∀ v, (strip G).degree v = G.degree v.1) ∧
      (∀ v, 0 < (strip G).degree v)
```

The statement of `layers_after_stripping` repeats the three conclusions with $G$ replaced by `strip G` and $H$ by `H'`; it is in the source.

Not covered: the reduction in [REDUCTION.md](REDUCTION.md), the private-neighbour results in [SLOTS.md](SLOTS.md), the symmetry bounds in [CORE.md](CORE.md) and the spectral condition in [RESOLVENT.md](RESOLVENT.md) are not formalized. The conjecture itself is not claimed.

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/EdgeReconstructionMinDegree.lean)
