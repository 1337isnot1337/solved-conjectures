import Conjectures.FoxWigdersonRemovalThresholds.LemmaFive
import Conjectures.FoxWigdersonRemovalThresholds.TheoremOne

/-!
# Two disjoint copies of a graph

If `A` has chromatic number three, two disjoint copies of `A` have no critical edge, so their linear
removal threshold is `1/2`. The chromatic threshold does not change.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

variable {W : Type} [Fintype W] {A : SimpleGraph W}

omit [Fintype W] in
/-- The chromatic threshold is monotone. -/
theorem chromaticThreshold_mono {W' : Type} {H : SimpleGraph W'} (h : A ⊑ H) :
    chromaticThreshold A ≤ chromaticThreshold H := by
  refine csInf_le_csInf (s := {γ | 0 ≤ γ ∧ ChromBounded H γ})
    (t := {γ | 0 ≤ γ ∧ ChromBounded A γ}) ⟨0, fun _ h => h.1⟩
    ⟨1, zero_le_one, chromBounded_one H⟩ ?_
  rintro γ ⟨h0, C, hC⟩
  exact ⟨h0, C, fun V _ G _ hG hd => hC V G (fun h' => hG (h.trans h')) hd⟩

omit [Fintype W] in
theorem contained_double : A ⊑ A ⊕g A :=
  ⟨⟨⟨.inl, fun h => by simpa using h⟩, Sum.inl_injective⟩⟩

theorem chromaticThreshold_double (A : SimpleGraph W) :
    chromaticThreshold (A ⊕g A) = chromaticThreshold A := by
  classical
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun γ hγ => ?_)
    (chromaticThreshold_mono contained_double)
  obtain ⟨γ', h1, h2⟩ := exists_between hγ
  obtain ⟨hγ0, C, hC⟩ := exists_chromBounded_of_lt h1
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (Fintype.card W / (γ - γ'))
  rw [div_le_iff₀ (by linarith)] at hn₀
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨(hγ0.trans h2).le, max n₀ (C + Fintype.card W),
    fun V _ G _ hG hd => ?_⟩
  rcases le_total (Fintype.card V) n₀ with hn | hn
  · exact G.colorable_of_fintype.mono (hn.trans (le_max_left _ _))
  refine Colorable.mono (le_max_right _ _) ?_
  by_cases hA : A ⊑ G
  swap
  · exact (hC V G hA (le_trans (by gcongr) hd)).mono (by omega)
  obtain ⟨f⟩ := hA
  let S : Set V := (Set.range f)ᶜ
  have hS : A.Free (G.induce S) := fun ⟨g⟩ => hG ⟨sumCopy f ((Embedding.induce S).toCopy.comp g)
    fun u w he => (g w).2 ⟨u, he⟩⟩
  have hcol : (G.induce S).Colorable C := by
    rcases isEmpty_or_nonempty S with hS0 | hS0
    · exact .of_isEmpty _
    refine hC S (G.induce S) hS ?_
    obtain ⟨v, hv⟩ := (G.induce S).exists_minimal_degree_vertex
    rw [hv]
    have h6 : G.degree v ≤ (G.induce S).degree v + Fintype.card W := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have h7 : G.neighborFinset v ⊆
          ((G.induce S).neighborFinset v).map (Function.Embedding.subtype _) ∪ univ.image f := by
        intro w hw
        by_cases hwS : w ∈ S
        · refine mem_union_left _ (mem_map.2 ⟨⟨w, hwS⟩, ?_, rfl⟩)
          simpa using hw
        · obtain ⟨u, hu⟩ := Set.notMem_compl_iff.1 hwS
          exact mem_union_right _ (mem_image.2 ⟨u, mem_univ _, hu⟩)
      refine (card_le_card h7).trans ((card_union_le _ _).trans ?_)
      rw [card_map]
      exact Nat.add_le_add_left (card_image_le.trans card_univ.le) _
    have h7 : (G.degree v : ℝ) ≤ (G.induce S).degree v + Fintype.card W := by exact_mod_cast h6
    have h8 : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree _
    have h9 : (Fintype.card S : ℝ) ≤ Fintype.card V :=
      Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)
    have h10 : (n₀ : ℝ) * (γ - γ') ≤ Fintype.card V * (γ - γ') := by
      gcongr
    have h11 : γ' * Fintype.card S ≤ γ' * Fintype.card V := by gcongr
    linarith
  obtain ⟨c⟩ := hcol
  let c' : V → Fin C ⊕ W := fun v => if h : v ∈ S then .inl (c ⟨v, h⟩) else
    .inr (Set.notMem_compl_iff.1 h).choose
  have hc' : ∀ {u v}, G.Adj u v → c' u ≠ c' v := by
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [c', hu, hv, dite_true, dite_false]
    · exact fun h => c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Sum.inl_injective h)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · intro h
      have e1 := (Set.notMem_compl_iff.1 hu).choose_spec
      have e2 := (Set.notMem_compl_iff.1 hv).choose_spec
      rw [Sum.inr_injective h, e2] at e1
      exact huv.ne e1.symm
  simpa using (Coloring.mk c' hc').colorable

omit [Fintype W] in
theorem chromaticNumber_double (hA : A.chromaticNumber = 3) : (A ⊕g A).chromaticNumber = 3 := by
  rw [← hA]
  refine le_antisymm (chromaticNumber_le_of_forall_imp fun n h => ?_)
    (chromaticNumber_le_of_forall_imp fun n h => ?_)
  · exact h.sum_max h |>.mono (max_self n).le
  · exact h.of_hom contained_double.some.toHom

/-- Two disjoint copies of a graph with chromatic number three have linear removal threshold
`1/2`. -/
theorem linRemovalThreshold_double (hA : A.chromaticNumber = 3) :
    linRemovalThreshold (A ⊕g A) = 1 / 2 := by
  have h3 := chromaticNumber_double hA
  have hW : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [chromaticNumber_eq_zero_of_isEmpty] at hA
    exact absurd hA (by norm_num)
  refine le_antisymm ?_ ?_
  · have h := linRemovalThreshold_le_of_colorable (A ⊕g A) (m := 2) two_pos
      (chromaticNumber_le_iff_colorable.1 (by rw [h3]; norm_num))
    refine h.trans (by norm_num)
  · have h := le_linRemovalThreshold_of_no_critical (H := A ⊕g A) 1 (by rw [h3]; norm_num) ?_
    · refine le_trans (by norm_num) h
    rintro u v ⟨-, hlt⟩
    refine absurd hlt (not_lt.2 ?_)
    rw [h3, ← hA]
    refine chromaticNumber_le_of_forall_imp fun n h => ?_
    rcases u with u | u
    · refine h.of_hom ⟨.inr, fun {a b} hab => ?_⟩
      rw [deleteEdges_adj]
      exact ⟨by simpa using hab, by simp⟩
    · refine h.of_hom ⟨.inl, fun {a b} hab => ?_⟩
      rw [deleteEdges_adj]
      exact ⟨by simpa using hab, by simp⟩

end FoxWigdersonRemovalThresholds
