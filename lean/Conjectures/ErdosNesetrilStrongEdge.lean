import Conjectures.ErdosNesetrilStrongEdge.Bullets
import Conjectures.ErdosNesetrilStrongEdge.Extension3

/-!
# Strong edge colourings from clique weights and centre deletions

Formalization of `results/erdos-nesetril` (`README.md`, `PROOF.md`). A strong edge colouring
of a finite simple graph gives different colours to edges that meet or are joined by an edge;
`HasStrongEdgeColoring G k` says `k` colours suffice. The parity-refined Erdős–Nešetřil bound is
`B d = d ^ 2 + (d / 2) ^ 2`.

* `Basic`: the integral clique lemma `cliqueLemma`, from Gallai's theorem (already proved in
  `Conjectures.GeneralPositionNordhausGaddum.Gallai`).
* `Peeling`: the two finishing conclusions, peeling, and the partial-colouring variants of
  "Limits of the size argument".
* `Graph`: conflict graphs, induced matchings, components.
* `Component`: the component theorem `componentTheorem` and the minimal-obstruction form
  `hasStrongEdgeColoring_of_obstructions`, assuming Peng and Wu's Theorem 4 (`PengWuTheorem4`).
* `Bullets`: the even-degree and odd-degree consequences listed in the README.
* `ExtensionCount`, `Extension`, `Extension3`: the centre-deletion extension theorems for
  `j = 1, 2, 3`, the clique estimate and the counting remarks; Brooks' theorem and the theorem of
  Cranston and Rabern are the explicit hypotheses `BrooksTheorem` and `CranstonRabernTheorem`.

The computer-assisted degree-five theorem (31 colours) in `degree-five-31.md` is not
formalized here.
-/

/-! ## Review additions (reviewer-written, not part of the author's module) -/

namespace ErdosNesetrilStrongEdge

open Finset SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

section Reinsert

variable {V : Type*} [DecidableEq V] {J : SimpleGraph V}

/-- A deletion sequence `l` is admissible from `C` with palette `k`: each vertex, when removed,
has fewer than `k` neighbours among the vertices still present. -/
def PeelOK (J : SimpleGraph V) (k : ℕ) : Finset V → List V → Prop
  | _, [] => True
  | C, x :: l => degIn J C x < k ∧ PeelOK J k (C.erase x) l

/-- `PROOF.md`, "The resulting bounds", last paragraph: discard sites of current degree below
the palette size, colour what remains, and reinsert in reverse order. -/
theorem chiOn_le_of_peelOK {k : ℕ} : ∀ (l : List V) (C : Finset V), PeelOK J k C l →
    chiOn J (C \ l.toFinset) ≤ k → chiOn J C ≤ k := by
  intro l
  induction l with
  | nil => intro C _ h; simpa using h
  | cons x l ih =>
    intro C hok hcore
    obtain ⟨hx, hok'⟩ := hok
    have hset : C \ (x :: l).toFinset = C.erase x \ l.toFinset := by
      ext y; simp [mem_sdiff, mem_erase]; tauto
    have h1 := ih (C.erase x) hok' (hset ▸ hcore)
    by_cases hxC : x ∈ C
    · have h2 := chiOn_insert_le_of_deg_lt h1
        (lt_of_le_of_lt (degIn_mono (erase_subset x C) x) hx)
      rwa [insert_erase hxC] at h2
    · rwa [erase_eq_of_notMem hxC] at h1

end Reinsert

section Pieces

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pieces without mutual conflicts can share one palette. -/
lemma chiOn_biUnion_le_of_noAdj {α : Type*} [DecidableEq α] (J : SimpleGraph α) {ι : Type*}
    [DecidableEq ι] (P : ι → Finset α) (k : ℕ)
    (hno : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, ¬ J.Adj x y) (hP : ∀ i, chiOn J (P i) ≤ k) :
    ∀ s : Finset ι, chiOn J (s.biUnion P) ≤ k := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp [chiOn_empty]
  | insert a s ha ih =>
    rw [biUnion_insert]
    refine chiOn_union_le_of_noAdj (hP a) ih ?_
    intro x hx y hy
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
    exact hno a j (fun h => ha (h ▸ hj)) x hx y hyj

/-- **Peeled-core form of the size theorem** (`PROOF.md`, "The resulting bounds", last
paragraph). Assume `PengWuTheorem4`, let `D > 0` bound the adjacent degree sums, let `k` be a
palette with `R = ⌊2k + 2 - 5D²/8⌋ ≥ 0` into which equality cliques fit. If the edges are peeled
by an admissible sequence and the remaining sites split into pieces without mutual conflicts,
each with at most `2k + R` sites, then `G` has a strong `k`-edge-colouring. -/
theorem hasStrongEdgeColoring_of_peeled_pieces (hPW : PengWuTheorem4)
    (G : SimpleGraph V) [DecidableRel G.Adj] (D k : ℕ) (hD : 0 < D)
    (hsum : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ D)
    (hR : 0 ≤ ⌊(2 * k + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋)
    (hfit : ∀ Q ⊆ G.edgeFinset, Q.Nonempty → (conflictGraph G).IsClique (Q : Set (Sym2 V)) →
      cliqueSum G (5 * (D : ℝ) ^ 2 / 8) Q = 1 → Q.card ≤ k)
    (l : List (Sym2 V)) (hl : PeelOK (conflictGraph G) k G.edgeFinset l)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (P : ι → Finset (Sym2 V))
    (hcore : G.edgeFinset \ l.toFinset = s.biUnion P)
    (hno : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, ¬ (conflictGraph G).Adj x y)
    (hsize : ∀ i ∈ s, ((P i).card : ℤ) ≤ 2 * k + ⌊(2 * k + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋) :
    HasStrongEdgeColoring G k := by
  obtain ⟨E1, E2, hU, h1, h2, hE⟩ := pengWu_split hPW G D k hD hsum hfit
  rw [hasStrongEdgeColoring_iff]
  refine chiOn_le_of_peelOK l _ hl ?_
  rw [hcore]
  -- restrict to the pieces indexed by `s`
  let P' : ι → Finset (Sym2 V) := fun i => if i ∈ s then P i else ∅
  have hbu : s.biUnion P = s.biUnion P' := biUnion_congr rfl (fun i hi => by simp [P', hi])
  rw [hbu]
  refine chiOn_biUnion_le_of_noAdj _ P' k ?_ ?_ s
  · intro i j hij x hx y hy
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [P', hi, hj] at hx hy
    exact hno i j hij x hx y hy
  · intro i
    by_cases hi : i ∈ s
    · simp only [P', hi, ↓reduceIte]
      have hPE : P i ⊆ G.edgeFinset := by
        intro x hx
        have : x ∈ s.biUnion P := mem_biUnion.mpr ⟨i, hi, hx⟩
        rw [← hcore] at this; exact (mem_sdiff.mp this).1
      have hsplit : P i = (P i ∩ E1) ∪ (P i ∩ E2) := by
        rw [← inter_union_distrib_left, hU, inter_eq_left.mpr hPE]
      rw [hsplit]
      refine chiOn_union_le_of_noAdj ((chiOn_mono inter_subset_right).trans h1) ?_ ?_
      · refine chiOn_le_of_strict_peeling k _ _ (h2.mono inter_subset_right) hR ?_
        exact le_trans (by exact_mod_cast card_le_card inter_subset_left) (hsize i hi)
      · intro x hx y hy
        exact hE x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
    · simp [P', hi, chiOn_empty]

end Pieces


section Keep

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Assembly that keeps the given colouring.** The written extension theorems say that the
given strong colouring `c0` of `G[W]` *extends*. If the crossing edges `X` admit a proper
colouring with `B(d) - B(d - j)` colours, then `c0` extends to a strong `B(d)`-colouring of `G`
agreeing with `c0` on the edges of `G[W]`. -/
lemma extend_of_cross_keep {d : ℕ} {U : Finset V} (j : ℕ) (c0 : Sym2 V → ℕ)
    (hc0 : ∀ e ∈ (restrict G Uᶜ).edgeSet, c0 e < B (d - j))
    (hs0 : IsStrongEdgeColoring (restrict G Uᶜ) c0)
    (hX : chiOn (conflictGraph G) (crossEdges G U) ≤ B d - B (d - j)) :
    ∃ c : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, c e < B d) ∧ IsStrongEdgeColoring G c ∧
      ∀ e ∈ (restrict G Uᶜ).edgeSet, c e = c0 e := by
  obtain ⟨g, hg, hgk⟩ := chiOn_le_iff.mp hX
  have hB := B_mono (Nat.sub_le d j)
  have hW : ∀ e ∈ G.edgeSet, e ∉ crossEdges G U → e ∈ (restrict G Uᶜ).edgeSet := by
    intro e he hx
    refine mem_edgeSet_restrict.mpr ⟨he, fun x hx' => mem_compl.mpr fun hU => hx ?_⟩
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr he, x, hx', hU⟩
  have hnX : ∀ e ∈ (restrict G Uᶜ).edgeSet, e ∉ crossEdges G U := by
    intro e he hx
    obtain ⟨-, x, hx, hxU⟩ := mem_filter.mp hx
    exact (mem_compl.mp ((mem_edgeSet_restrict.mp he).2 x hx)) hxU
  refine ⟨fun e => if e ∈ crossEdges G U then B (d - j) + g e else c0 e, ?_, ?_, ?_⟩
  · intro e he
    by_cases hx : e ∈ crossEdges G U
    · simp only [hx, ↓reduceIte]; have := hgk e hx; omega
    · simp only [hx, ↓reduceIte]; have := hc0 e (hW e he hx); omega
  · intro e he f hf hef hcf
    by_cases hxe : e ∈ crossEdges G U <;> by_cases hxf : f ∈ crossEdges G U <;>
      simp only [hxe, hxf, ↓reduceIte]
    · have := hg e hxe f hxf ⟨hef, he, hf, hcf⟩; omega
    · have := hc0 f (hW f hf hxf); omega
    · have := hc0 e (hW e he hxe); omega
    · have he' := hW e he hxe
      have hf' := hW f hf hxf
      exact hs0 e he' f hf' hef ((conflict_restrict_iff (mem_edgeSet_restrict.mp he').2
        (mem_edgeSet_restrict.mp hf').2).mpr hcf)
  · intro e he
    simp only [hnX e he, ↓reduceIte]

end Keep

/-! ## Sanity checks of the definitions -/

example : B 4 = 20 := by decide
example : B 5 = 29 := by decide
example : B 6 = 45 := by decide

/-- The path `0 - 1 - 2`: its two edges conflict, so one colour does not suffice
(`HasStrongEdgeColoring` is not vacuous). -/
example : ¬ HasStrongEdgeColoring (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)) 1 := by
  rintro ⟨c, hc, hs⟩
  have e1 : s((0 : Fin 3), 1) ∈ (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)).edgeSet := by
    simp [SimpleGraph.fromRel_adj]
  have e2 : s((1 : Fin 3), 2) ∈ (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)).edgeSet := by
    simp [SimpleGraph.fromRel_adj]
  have hne : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide
  have hconf : Conflict (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val))
      s((0 : Fin 3), 1) s((1 : Fin 3), 2) := ⟨1, by simp, 1, by simp, Or.inl rfl⟩
  have := hs _ e1 _ e2 hne hconf
  have h1 := hc _ e1; have h2 := hc _ e2
  omega

/-- Two disjoint edges joined by a third edge: the outer edges `01` and `23` conflict through
`12` even though they share no vertex (the "adjacent endpoints" clause is active). -/
example : Conflict (SimpleGraph.fromRel (fun a b : Fin 4 => a.val + 1 = b.val))
    s((0 : Fin 4), 1) s((2 : Fin 4), 3) :=
  ⟨1, by simp, 2, by simp, Or.inr (by simp [SimpleGraph.fromRel_adj])⟩

end

end ErdosNesetrilStrongEdge
