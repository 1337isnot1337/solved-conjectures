import Conjectures.LaneMorrisonIsolated.Coloring
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Deleting vertices and colours, and extending a specified rainbow clique
-/

namespace LaneMorrisonIsolated

open Finset Function SimpleGraph Filter Real

/-! ## Rainbow cliques inside large cliques -/

section RainbowClique

variable {V C : Type*} [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → C}

/-- The pairs inside `Z` have different colours. -/
def RainbowOn (c : Sym2 V → C) (Z : Finset V) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, ∀ a' ∈ Z, ∀ b' ∈ Z, a ≠ b → a' ≠ b' →
    c s(a, b) = c s(a', b') → s(a, b) = s(a', b')

/-- A clique of order `h ^ 3 + h` contains a rainbow clique of order `h`. -/
lemma exists_rainbowOn (hc : IsProper G c) {h : ℕ} {Y : Finset V} (hY : G.IsClique Y)
    (hcard : h ^ 3 + h ≤ #Y) : ∃ Z ⊆ Y, #Z = h ∧ RainbowOn c Z := by
  classical
  suffices ∀ j ≤ h, ∃ Z ⊆ Y, #Z = j ∧ RainbowOn c Z from this h le_rfl
  intro j
  induction j with
  | zero => exact fun _ => ⟨∅, by simp, by simp, by simp [RainbowOn]⟩
  | succ j ih =>
    intro hj
    obtain ⟨Z, hZY, hZc, hZ⟩ := ih (by omega)
    -- the vertices excluded by the triple `(z, a, b)`
    let bad : V × V × V → Finset V := fun t =>
      {x ∈ Y | x ≠ t.1 ∧ c s(x, t.1) = c s(t.2.1, t.2.2)}
    have hbad : ∀ t ∈ Z ×ˢ Z ×ˢ Z, #(bad t) ≤ 1 := by
      intro t ht
      have htY := hZY (mem_product.1 ht).1
      refine card_le_one.2 fun x hx y hy => ?_
      obtain ⟨hxY, hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hyY, hy1, hy2⟩ := mem_filter.1 hy
      by_contra hne
      refine hc t.1 x y (hY htY hxY hx1.symm) (hY htY hyY hy1.symm) hne ?_
      rw [Sym2.eq_swap, hx2, Sym2.eq_swap (a := t.1), hy2]
    have hB : #((Z ×ˢ Z ×ˢ Z).biUnion bad ∪ Z) < #Y := by
      have h1 := card_union_le ((Z ×ˢ Z ×ˢ Z).biUnion bad) Z
      have h2 := card_biUnion_le_card_mul _ _ _ hbad
      rw [card_product, card_product, hZc] at h2
      have h3 : j * (j * j) ≤ h ^ 3 := by
        calc j * (j * j) = j ^ 3 := by ring
          _ ≤ h ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    obtain ⟨x, hxY, hx⟩ := exists_mem_notMem_of_card_lt_card hB
    rw [mem_union, not_or] at hx
    have hxZ := hx.2
    have hnew : ∀ z ∈ Z, ∀ a ∈ Z, ∀ b ∈ Z, c s(x, z) ≠ c s(a, b) := by
      intro z hz a ha b hb hcc
      refine hx.1 (mem_biUnion.2 ⟨(z, a, b), ?_, ?_⟩)
      · simp [hz, ha, hb]
      · exact mem_filter.2 ⟨hxY, fun h => hxZ (h ▸ hz), hcc⟩
    have hsame : ∀ z ∈ Z, ∀ z' ∈ Z, c s(x, z) = c s(x, z') → z = z' := by
      intro z hz z' hz' hcc
      by_contra hne
      exact hc x z z' (hY hxY (hZY hz) fun h => hxZ (h ▸ hz))
        (hY hxY (hZY hz') fun h => hxZ (h ▸ hz')) hne hcc
    refine ⟨insert x Z, insert_subset hxY hZY, by rw [card_insert_of_notMem hxZ, hZc], ?_⟩
    intro a ha b hb a' ha' b' hb' hab hab' hcc
    rcases mem_insert.1 ha with rfl | ga <;> rcases mem_insert.1 hb with rfl | gb <;>
      rcases mem_insert.1 ha' with rfl | ga' <;> rcases mem_insert.1 hb' with rfl | gb'
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hab'
    · rw [hsame b gb b' gb' hcc]
    · rw [Sym2.eq_swap (a := a')] at hcc ⊢
      rw [hsame b gb a' ga' hcc]
    · exact absurd hcc (hnew b gb a' ga' b' gb')
    · exact absurd rfl hab'
    · rw [Sym2.eq_swap (a := a)] at hcc ⊢
      rw [hsame a ga b' gb' hcc]
    · rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := a')] at hcc ⊢
      rw [hsame a ga a' ga' hcc]
    · rw [Sym2.eq_swap (a := a)] at hcc
      exact absurd hcc (hnew a ga a' ga' b' gb')
    · exact absurd rfl hab'
    · exact absurd hcc.symm (hnew b' gb' a ga b gb)
    · rw [Sym2.eq_swap (a := a')] at hcc
      exact absurd hcc.symm (hnew a' ga' a ga b gb)
    · exact hZ a ga b gb a' ga' b' gb' hab hab' hcc

end RainbowClique

/-! ## Dense components -/

section Dense

variable {V : Type*} [Finite V] {B : SimpleGraph V}

/-- Turán's theorem for the complement: if `X` has no `B`-independent set of order `r + 1`, then
`B` has at least `(|X| ^ 2 - r |X|) / (2 r)` edges inside `X`. -/
lemma sq_card_le_edges {r : ℕ} {X : Finset V}
    (hX : ∀ Z ⊆ X, #Z = r + 1 → ∃ a ∈ Z, ∃ b ∈ Z, a ≠ b ∧ B.Adj a b) :
    #X ^ 2 ≤ 2 * r * {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)}.ncard + r * #X := by
  classical
  let K : SimpleGraph X := B.induce (X : Set V)
  have hfree : Kᶜ.CliqueFree (r + 1) := by
    intro Z hZ
    obtain ⟨a, ha, b, hb, hab, hadj⟩ := hX (Z.map (Embedding.subtype _))
      (fun x hx => by
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact y.2) (by rw [card_map, hZ.card_eq])
    obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
    have := hZ.isClique ha' hb' (fun h => hab (h ▸ rfl))
    exact ((compl_adj _ _ _).1 this).2 hadj
  have h1 := Nat.mul_le_mul_left (2 * r) hfree.card_edgeFinset_le
  have h2 := h1.trans mul_turanNumber_le
  rw [Fintype.card_coe] at h2
  have h3 : #K.edgeFinset + #Kᶜ.edgeFinset = #X * (#X - 1) / 2 := by
    have h4 := K.sum_degrees_eq_twice_card_edges
    have h5 := Kᶜ.sum_degrees_eq_twice_card_edges
    have h6 : ∑ v, K.degree v + ∑ v, Kᶜ.degree v = #X * (#X - 1) := by
      rw [← sum_add_distrib]
      rw [sum_congr rfl (g := fun _ => #X - 1) fun v _ => ?_]
      · simp
      · have := K.degree_lt_card_verts v
        rw [degree_compl, ← Fintype.card_coe X]
        omega
    omega
  have h4 : #K.edgeFinset ≤ {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
      ((Sym2.map.injective Subtype.val_injective).injOn) (Set.toFinite _)
    intro e he
    induction e with
    | _ a b =>
      rw [mem_coe, mem_edgeFinset, mem_edgeSet] at he
      refine ⟨he, fun v hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact a.2
      · exact b.2
  have h5 : 2 * (#X * (#X - 1) / 2) = #X * (#X - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  set x := #X
  set e := #K.edgeFinset
  set e' := #Kᶜ.edgeFinset
  set E := {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)}.ncard
  rcases Nat.eq_zero_or_pos x with hx | hx
  · simp [hx]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exfalso
    obtain ⟨y, hy⟩ := card_pos.1 hx
    obtain ⟨a, ha, b, hb, hab, -⟩ := hX {y} (by simpa using hy) (by simp)
    exact hab ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm)
  obtain ⟨y, hy⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [hy] at h2 h3 h5 ⊢
  simp only [Nat.add_sub_cancel] at h2 h3 h5
  have h7 : 2 * e + 2 * e' = (y + 1) * y := by omega
  have h8 : (q + 1) * (2 * e) + (q + 1) * (2 * e') = (q + 1) * ((y + 1) * y) := by
    rw [← mul_add, h7]
  have h9 : (q + 1) * (2 * e) ≤ (q + 1) * (2 * E) := by gcongr
  nlinarith

/-- If `Y` has no `B`-independent set of order `r + 1`, some connected subset of `Y` spans a
positive proportion of `|Y| ^ 2` edges. -/
lemma exists_dense_component {r : ℕ} (hr : 1 ≤ r) {Y : Finset V}
    (hY : ∀ Z ⊆ Y, #Z = r + 1 → ∃ a ∈ Z, ∃ b ∈ Z, a ≠ b ∧ B.Adj a b)
    (hcard : 2 * r ^ 2 ≤ #Y) :
    ∃ X ⊆ Y, (B.induce (X : Set V)).Connected ∧
      #Y ^ 2 ≤ 4 * r ^ 3 * {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)}.ncard := by
  classical
  have := Fintype.ofFinite V
  -- the edges of `B` inside `Y`
  let B' : SimpleGraph V :=
    { Adj := fun a b => B.Adj a b ∧ a ∈ Y ∧ b ∈ Y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hreach : ∀ a b, B'.Reachable a b → a ∈ Y → b ∈ Y := by
    rintro a b ⟨p⟩ ha
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih h.2.2
  let comps := Y.image B'.connectedComponentMk
  have hcomps : #comps ≤ r := by
    by_contra h
    push Not at h
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    have hex : ∀ C ∈ comps, ∃ y ∈ Y, B'.connectedComponentMk y = C := fun C hC => by
      simpa [comps] using hC
    have hne : Nonempty V := by
      obtain ⟨C, hC⟩ := card_pos.1 (Nat.zero_lt_of_lt h)
      exact ⟨(hex C hC).choose⟩
    choose! f hf using hex
    have hinj : Set.InjOn f T := fun C hC D hD h => by
      rw [← (hf C (hT hC)).2, ← (hf D (hT hD)).2, h]
    obtain ⟨a, ha, b, hb, hab, hadj⟩ := hY (T.image f)
      (image_subset_iff.2 fun C hC => (hf C (hT hC)).1) (by rw [card_image_of_injOn hinj, hTc])
    obtain ⟨C, hC, rfl⟩ := mem_image.1 ha
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hb
    refine hab (congrArg f ?_)
    rw [← (hf C (hT hC)).2, ← (hf D (hT hD)).2]
    exact ConnectedComponent.sound
      (Adj.reachable (G := B') ⟨hadj, (hf C (hT hC)).1, (hf D (hT hD)).1⟩)
  obtain ⟨C, hC, hCc⟩ : ∃ C ∈ comps, #Y ≤ r * #{y ∈ Y | B'.connectedComponentMk y = C} := by
    by_contra h
    push Not at h
    have h1 := card_eq_sum_card_image B'.connectedComponentMk Y
    have hne : comps.Nonempty := by
      refine Nonempty.image (card_pos.1 ?_) _
      nlinarith
    have h2 : ∑ C ∈ comps, r * #{y ∈ Y | B'.connectedComponentMk y = C} < ∑ _C ∈ comps, #Y :=
      sum_lt_sum_of_nonempty hne h
    rw [← mul_sum, sum_const, smul_eq_mul, ← h1] at h2
    exact absurd h2 (not_lt.2 (Nat.mul_le_mul_right _ hcomps))
  set X : Finset V := {y ∈ Y | B'.connectedComponentMk y = C} with hXdef
  have hsupp : (X : Set V) = C.supp := by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hC
    ext z
    simp only [hXdef, coe_filter, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff,
      and_iff_right_iff_imp]
    exact fun h => hreach y z (ConnectedComponent.exact h).symm hy
  refine ⟨X, filter_subset _ _, ?_, ?_⟩
  · have h1 : (B'.induce (X : Set V)).Connected := by
      rw [hsupp]
      exact C.connected_toSimpleGraph
    refine h1.mono ?_
    intro a b h
    exact h.1
  · have h1 := sq_card_le_edges (B := B) (r := r) (X := X)
      fun Z hZ => hY Z (hZ.trans (filter_subset _ _))
    set e := {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)}.ncard
    have h2 : 2 * r ≤ #X := by
      have : r * (2 * r) ≤ r * #X := by nlinarith
      exact Nat.le_of_mul_le_mul_left this hr
    have h3 : #X ^ 2 ≤ 4 * r * e := by nlinarith
    calc #Y ^ 2 ≤ (r * #X) ^ 2 := Nat.pow_le_pow_left hCc 2
      _ = r ^ 2 * #X ^ 2 := by ring
      _ ≤ r ^ 2 * (4 * r * e) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring

end Dense

end LaneMorrisonIsolated
