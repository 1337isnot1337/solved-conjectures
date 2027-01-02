import Conjectures.MetschPlaneBlockers.Count

/-!
# Metsch's family has exactly `F(q)` lines
-/

namespace MetschPlaneBlockers

open Module

section Family

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

omit [Fintype K] [Fintype L] in
theorem finrank_line_II [FiniteDimensional K L] {P : Projectivization K (K × K)} {x : Amb K L}
    (hx : x ∉ gLine K L) : finrank K ↥(ptOf P ⊔ K ∙ x) = 2 := by
  rw [finrank_sup_span_singleton (fun h => hx (ptOf_le_gLine P h)), finrank_ptOf]

theorem mem_linesII_iff (e : Projectivization K (K × K) ≃ Projectivization K L)
    (P : Projectivization K (K × K)) (ℓ : Submodule K (Amb K L)) :
    ℓ ∈ linesII e P ↔ ∃ x, x ∈ hypOf (e P) ∧ x ∉ gLine K L ∧ ptOf P ⊔ K ∙ x = ℓ := by
  classical
  unfold linesII
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

theorem card_famII (hL : finrank K L = 2)
    (e : Projectivization K (K × K) ≃ Projectivization K L) :
    (famII e).card = (Fintype.card K + 1) *
      (Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K) := by
  classical
  rw [famII, Finset.card_biUnion]
  · simp_rw [card_linesII hL]
    rw [Finset.sum_const, Finset.card_univ, card_proj_G, smul_eq_mul]
  · intro P _ P' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    obtain ⟨x, -, hxg, rfl⟩ := (mem_linesII_iff e P _).mp h1
    obtain ⟨x', -, -, hx'⟩ := (mem_linesII_iff e P' _).mp h2
    have hle : gLine K L ≤ ptOf P ⊔ K ∙ x := by
      rw [← ptOf_sup_eq_gLine hL hne]
      exact sup_le le_sup_left (hx' ▸ le_sup_left)
    have heq : gLine K L = ptOf P ⊔ K ∙ x :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_gLine hL, finrank_line_II hxg])
    exact hxg (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))

theorem famI_famII_disjoint (e : Projectivization K (K × K) ≃ Projectivization K L) :
    Disjoint (famI (K := K) (L := L)) (famII e) := by
  classical
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  obtain ⟨p, -, h1⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨P, -, h2⟩ := Finset.mem_biUnion.mp h2
  obtain ⟨x, -, -, hx⟩ := (mem_linesII_iff e P _).mp h2
  have hmem : ((P.rep, 0) : Amb K L) ∈ graphSub f := by
    rw [← hx]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have := (Submodule.disjoint_def.mp (graphSub_disjoint f)) _ hmem rfl
  exact ptOf_vec_ne_zero P this

theorem card_metschFamily (hL : finrank K L = 2)
    (e : Projectivization K (K × K) ≃ Projectivization K L) :
    (metschFamily e).card = metschF (Fintype.card K) := by
  classical
  rw [metschFamily, Finset.card_union_of_disjoint (famI_famII_disjoint e), card_famI hL,
    card_famII hL, metschF]
  ring

theorem metschFamily_isLineFamily (hL : finrank K L = 2)
    (e : Projectivization K (K × K) ≃ Projectivization K L) :
    IsLineFamily (metschFamily e) := by
  classical
  intro ℓ hℓ
  rcases Finset.mem_union.mp hℓ with h | h
  · obtain ⟨p, -, h1⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h1
    rw [finrank_graphSub, finrank_spreadElt hL]
  · obtain ⟨P, -, h2⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, -, hxg, rfl⟩ := (mem_linesII_iff e P _).mp h2
    exact finrank_line_II hxg

end Family

end MetschPlaneBlockers
