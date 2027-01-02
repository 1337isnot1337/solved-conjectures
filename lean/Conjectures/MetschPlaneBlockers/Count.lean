import Conjectures.MetschPlaneBlockers.Construction

/-!
# Basic dimensions and the number of lines in Metsch's family
-/

namespace MetschPlaneBlockers

open Module

section Facts

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem finrank_amb [FiniteDimensional K L] (hL : finrank K L = 2) :
    finrank K (Amb K L) = 6 := by
  simp only [Amb, Module.finrank_prod, Module.finrank_self, hL]

theorem finrank_gLine [FiniteDimensional K L] (hL : finrank K L = 2) :
    finrank K (gLine K L) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd K (K × K) (L × L))
  rw [LinearMap.range_eq_top.mpr LinearMap.snd_surjective, finrank_top] at h
  simp only [Module.finrank_prod, Module.finrank_self, hL] at h
  have h2 : finrank K ↥(LinearMap.ker (LinearMap.snd K (K × K) (L × L))) = 2 := by omega
  exact h2

theorem finrank_hypOf [FiniteDimensional K L] (hL : finrank K L = 2)
    (Q : Projectivization K L) : finrank K (hypOf (L := L) Q) = 5 := by
  let φ : Amb K L →ₗ[K] (L ⧸ Q.submodule) := Q.submodule.mkQ ∘ₗ (LinearMap.snd K L L) ∘ₗ (LinearMap.snd K (K × K) (L × L))
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective Q.submodule y
    exact ⟨(0, (0, b)), rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker φ
  have hq := Submodule.finrank_quotient_add_finrank Q.submodule
  rw [Q.finrank_submodule, hL] at hq
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, finrank_amb hL] at h
  have h2 : finrank K ↥(LinearMap.ker φ) = 5 := by omega
  exact h2

theorem ptOf_le_gLine (P : Projectivization K (K × K)) : ptOf (L := L) P ≤ gLine K L := by
  rw [ptOf, Submodule.span_singleton_le_iff_mem]; rfl

theorem gLine_le_hypOf (Q : Projectivization K L) : gLine K L ≤ hypOf Q := by
  intro v hv
  rw [mem_hypOf, show v.2 = 0 from hv]
  exact Submodule.zero_mem _

omit [Algebra K L] in
theorem ptOf_vec_ne_zero (P : Projectivization K (K × K)) :
    ((P.rep, 0) : Amb K L) ≠ 0 := by
  intro h
  exact P.rep_nonzero (congrArg Prod.fst h)

theorem finrank_ptOf (P : Projectivization K (K × K)) : finrank K (ptOf (L := L) P) = 1 :=
  finrank_span_singleton (ptOf_vec_ne_zero P)

theorem vec_not_mem_ptOf {P P' : Projectivization K (K × K)} (h : P ≠ P') :
    ((P'.rep, 0) : Amb K L) ∉ ptOf (L := L) P := by
  intro hm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  apply h
  rw [← P.mk_rep, ← P'.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨t⁻¹, ?_⟩
  have h1 : t • P.rep = P'.rep := congrArg Prod.fst ht
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [zero_smul] at h1; exact P'.rep_nonzero h1.symm
  rw [← h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]

/-- Two different points of `g` span `g`. -/
theorem ptOf_sup_eq_gLine [FiniteDimensional K L] (hL : finrank K L = 2)
    {P P' : Projectivization K (K × K)} (h : P ≠ P') :
    ptOf (L := L) P ⊔ ptOf P' = gLine K L := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le (ptOf_le_gLine P) (ptOf_le_gLine P'))
  rw [finrank_gLine hL]
  change finrank K ↥(ptOf P ⊔ K ∙ ((P'.rep, 0) : Amb K L)) = 2
  rw [finrank_sup_span_singleton (vec_not_mem_ptOf h), finrank_ptOf]

end Facts

section Counting

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

theorem card_L (hL : finrank K L = 2) : Fintype.card L = Fintype.card K ^ 2 := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K), hL,
    Nat.card_eq_fintype_card]

theorem card_proj_W (hL : finrank K L = 2) :
    Fintype.card (Projectivization L (L × L)) = Fintype.card K ^ 2 + 1 := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank_two L (L × L)
    (by simp [Module.finrank_prod]), Nat.card_eq_fintype_card, card_L hL]

omit [Fintype L] in
theorem card_proj_G : Fintype.card (Projectivization K (K × K)) = Fintype.card K + 1 := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank_two K (K × K)
    (by simp [Module.finrank_prod]), Nat.card_eq_fintype_card]

theorem card_hom (hL : finrank K L = 2) (p : Projectivization L (L × L)) :
    Fintype.card (spreadElt (K := K) p →ₗ[K] (K × K)) = Fintype.card K ^ 4 := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K),
    Module.finrank_linearMap, finrank_spreadElt hL, Module.finrank_prod, Module.finrank_self,
    Nat.card_eq_fintype_card]

omit [Fintype K] [Fintype L] in
theorem rep_mem_spreadElt (p : Projectivization L (L × L)) : p.rep ∈ spreadElt (K := K) p :=
  (mem_spreadElt p _).mpr ⟨1, one_smul _ _⟩

theorem card_famI (hL : finrank K L = 2) :
    (famI (K := K) (L := L)).card = (Fintype.card K ^ 2 + 1) * Fintype.card K ^ 4 := by
  classical
  rw [famI, Finset.card_biUnion]
  · simp_rw [Finset.card_image_of_injective _ (graphSub_injective _), Finset.card_univ,
      card_hom hL]
    rw [Finset.sum_const, Finset.card_univ, card_proj_W hL, smul_eq_mul]
  · intro p _ p' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨f', -, hf'⟩ := Finset.mem_image.mp h2
    have hv : (f ⟨p.rep, rep_mem_spreadElt p⟩, p.rep) ∈ graphSub f' := by
      rw [hf', mem_graphSub]; exact ⟨⟨p.rep, rep_mem_spreadElt p⟩, rfl, rfl⟩
    exact hne (spreadElt_eq_of_mem (K := K) p.rep_nonzero (rep_mem_spreadElt p)
      (graphSub_snd_mem f' hv))

omit [Fintype K] [Fintype L] in
theorem not_mem_gLine_of_mem_sup {P : Projectivization K (K × K)} {x y : Amb K L}
    (hx : x ∉ gLine K L) (hy : y ∈ ptOf P ⊔ K ∙ x) (hyP : y ∉ ptOf P) : y ∉ gLine K L := by
  intro hyg
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rcases eq_or_ne t 0 with rfl | ht
  · apply hyP; simpa using ha
  · apply hx
    have : t • x ∈ gLine K L := by
      have := (gLine K L).sub_mem hyg (ptOf_le_gLine P ha)
      simpa using this
    exact ((gLine K L).smul_mem_iff ht).mp this

theorem lines_arith (q c : ℕ) (hq2 : 2 ≤ q) (h : c * (q ^ 2 - q) = q ^ 5 - q ^ 2) :
    c = q ^ 3 + q ^ 2 + q := by
  have h1 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  have h2 : q ^ 2 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hpos : 0 < q ^ 2 - q := by
    have : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq2
    have : q ^ 2 = q * q := sq q
    omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h]
  zify [h1, h2]
  ring

theorem card_X (hL : finrank K L = 2) (Q : Projectivization K L) [DecidableEq (Amb K L)]
    [DecidablePred fun x : Amb K L => x ∈ hypOf Q ∧ x ∉ gLine K L] :
    (Finset.univ.filter fun x : Amb K L => x ∈ hypOf Q ∧ x ∉ gLine K L).card =
      Fintype.card K ^ 5 - Fintype.card K ^ 2 := by
  classical
  have : (Finset.univ.filter fun x : Amb K L => x ∈ hypOf Q ∧ x ∉ gLine K L) =
      Finset.univ.filter (· ∈ hypOf Q) \ Finset.univ.filter (· ∈ gLine K L) := by
    ext x; simp
  rw [this, Finset.card_sdiff_of_subset, card_filter_mem, card_filter_mem, finrank_hypOf hL,
    finrank_gLine hL]
  intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun h => gLine_le_hypOf _ h

theorem card_linesII (hL : finrank K L = 2) (e : Projectivization K (K × K) ≃ Projectivization K L)
    (P : Projectivization K (K × K)) :
    (linesII e P).card = Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K := by
  classical
  unfold linesII
  have hmain := card_lines_through_mul (ptOf (L := L) P) (finrank_ptOf (L := L) P)
    (Finset.univ.filter fun x : Amb K L => x ∈ hypOf (e P) ∧ x ∉ gLine K L)
    (fun x hx h => (Finset.mem_filter.mp hx).2.2 (ptOf_le_gLine P h))
    (by
      intro x hx y hy hyP
      obtain ⟨-, hxH, hxg⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, not_mem_gLine_of_mem_sup hxg hy hyP⟩
      exact (sup_le ((ptOf_le_gLine P).trans (gLine_le_hypOf _))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hxH)) hy)
  rw [card_X hL, pow_one] at hmain
  exact lines_arith _ _ Fintype.one_lt_card hmain

end Counting

end MetschPlaneBlockers
