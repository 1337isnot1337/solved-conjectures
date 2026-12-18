import Conjectures.PlateauedFourierRank.Basic

/-!
# The recursive selector sign

For every power of two `P` there is a Boolean sign whose spectrum consists of `P^2`
coefficients `±1` on the scale `P`, avoids `0`, and spans an ambient space of dimension
`2P - 1`.  This is the construction of Section 1 of the written proof.
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

/-- A packaged selector sign with scale `P`. -/
structure Selector (P : ℕ) where
  H : Type
  [acg : AddCommGroup H]
  [mod : Module (ZMod 2) H]
  [fin : Fintype H]
  c : H → ℤ
  sign : IsSign P c
  zero : c 0 = 0
  pm : ∀ s, c s = 0 ∨ c s = 1 ∨ c s = -1
  card : (supp c).card = P * P
  span_top : Submodule.span (ZMod 2) (supp c : Set H) = ⊤
  dim : finrank (ZMod 2) H = 2 * P - 1

attribute [scoped instance] Selector.acg Selector.mod Selector.fin

theorem sum_zmod2 (f : ZMod 2 → ℤ) : ∑ z, f z = f 0 + f 1 := by
  exact Fin.sum_univ_two f

/-- Base selector: a nonconstant character on one bit. -/
def selector0 : Selector 1 where
  H := ZMod 2
  c := fun s => if s = 1 then 1 else 0
  sign := by
    intro ψ
    unfold spec
    rw [sum_zmod2]
    rcases sgn_pm (ψ 1) with h | h <;> simp [h]
  zero := by simp
  pm := by intro s; rcases zmod2_cases s with rfl | rfl <;> simp
  card := by
    have : supp (fun s : ZMod 2 => if s = 1 then (1 : ℤ) else 0) = {1} := by
      ext s; rcases zmod2_cases s with rfl | rfl <;> simp
    rw [this]; simp
  span_top := by
    have : supp (fun s : ZMod 2 => if s = 1 then (1 : ℤ) else 0) = {1} := by
      ext s; rcases zmod2_cases s with rfl | rfl <;> simp
    rw [this, eq_top_iff]
    intro x _
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨x, by simp⟩
  dim := by simp

section Step

variable {H : Type} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]

/-- Coefficients of the doubled selector on `ZMod 2 × H × H`. -/
def dbl (c : H → ℤ) (w : ZMod 2 × H × H) : ℤ :=
  (if w.2.2 = 0 then c w.2.1 else 0) + (if w.2.1 = 0 then sgn w.1 * c w.2.2 else 0)

omit [Fintype H] in
theorem functional_decomp (ψ : Dual (ZMod 2) (ZMod 2 × H × H)) (z : ZMod 2) (s s' : H) :
    ψ (z, s, s') = z * ψ (1, 0, 0) + ψ (0, s, 0) + ψ (0, 0, s') := by
  have h1 : (z, s, s') = z • ((1 : ZMod 2), (0 : H), (0 : H)) + ((0 : ZMod 2), s, (0 : H)) +
      ((0 : ZMod 2), (0 : H), s') := by
    ext <;> simp
  rw [h1, map_add, map_add, map_smul, smul_eq_mul]

theorem spec_dbl (c : H → ℤ) (_hc : c 0 = 0) (ψ : Dual (ZMod 2) (ZMod 2 × H × H)) :
    spec (dbl c) ψ =
      (1 + sgn (ψ (1, 0, 0))) * spec c (ψ ∘ₗ (LinearMap.inr (ZMod 2) (ZMod 2) (H × H)) ∘ₗ
          (LinearMap.inl (ZMod 2) H H)) +
      (1 - sgn (ψ (1, 0, 0))) * spec c (ψ ∘ₗ (LinearMap.inr (ZMod 2) (ZMod 2) (H × H)) ∘ₗ
          (LinearMap.inr (ZMod 2) H H)) := by
  have hz : ψ (0, (0 : H), (0 : H)) = 0 := by
    have : ((0 : ZMod 2), (0 : H), (0 : H)) = 0 := rfl
    rw [this, map_zero]
  have hA : ∀ s : H, ψ (1, s, 0) = ψ (1, 0, 0) + ψ (0, s, 0) := by
    intro s; rw [functional_decomp ψ 1 s 0, hz, add_zero, one_mul]
  have hB : ∀ s : H, ψ (1, 0, s) = ψ (1, 0, 0) + ψ (0, 0, s) := by
    intro s; rw [functional_decomp ψ 1 0 s]
    have : ψ (0, (0 : H), (0 : H)) = 0 := hz
    rw [this, add_zero, one_mul]
  have e3 : ∀ z : ZMod 2, ∑ s : H, ∑ s' : H, dbl c (z, s, s') * sgn (ψ (z, s, s')) =
      ∑ s : H, c s * sgn (ψ (z, s, 0)) + ∑ s' : H, sgn z * c s' * sgn (ψ (z, 0, s')) := by
    intro z
    simp only [dbl, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  have lhs : spec (dbl c) ψ = ∑ z : ZMod 2, ∑ s : H, ∑ s' : H, dbl c (z, s, s') * sgn (ψ (z, s, s')) := by
    unfold spec
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Fintype.sum_prod_type]
  rw [lhs, sum_zmod2, e3, e3]
  have r1 : spec c (ψ ∘ₗ (LinearMap.inr (ZMod 2) (ZMod 2) (H × H)) ∘ₗ (LinearMap.inl (ZMod 2) H H)) =
      ∑ s : H, c s * sgn (ψ (0, s, 0)) := rfl
  have r2 : spec c (ψ ∘ₗ (LinearMap.inr (ZMod 2) (ZMod 2) (H × H)) ∘ₗ (LinearMap.inr (ZMod 2) H H)) =
      ∑ s : H, c s * sgn (ψ (0, 0, s)) := rfl
  have sA : ∑ s : H, c s * sgn (ψ (1, s, 0)) =
      ∑ s : H, c s * (sgn (ψ (1, 0, 0)) * sgn (ψ (0, s, 0))) :=
    Finset.sum_congr rfl (fun s _ => by rw [hA, sgn_add])
  have sB : ∑ s : H, sgn 1 * c s * sgn (ψ (1, 0, s)) =
      ∑ s : H, sgn 1 * c s * (sgn (ψ (1, 0, 0)) * sgn (ψ (0, 0, s))) :=
    Finset.sum_congr rfl (fun s _ => by rw [hB, sgn_add])
  rw [r1, r2, sA, sB]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [sgn_zero, sgn_one]
  ring

theorem IsSign.dbl {P : ℕ} {c : H → ℤ} (h : IsSign P c) (hc : c 0 = 0) :
    IsSign (2 * P) (PlateauedFourierRank.dbl c) := by
  intro ψ
  rw [spec_dbl c hc]
  rcases sgn_pm (ψ (1, 0, 0)) with he | he <;> rw [he]
  · rcases h (ψ ∘ₗ (LinearMap.inr (ZMod 2) (ZMod 2) (H × H)) ∘ₗ (LinearMap.inl (ZMod 2) H H)) with h1 | h1 <;>
      rw [h1] <;> push_cast <;> [left; right] <;> ring
  · rcases h (ψ ∘ₗ (LinearMap.inr (ZMod 2) (ZMod 2) (H × H)) ∘ₗ (LinearMap.inr (ZMod 2) H H)) with h1 | h1 <;>
      rw [h1] <;> push_cast <;> [left; right] <;> ring

omit [Module (ZMod 2) H] in
theorem supp_dbl (c : H → ℤ) (hc : c 0 = 0) :
    supp (dbl c) = (univ ×ˢ (supp c ×ˢ {(0 : H)})) ∪ (univ ×ˢ ({(0 : H)} ×ˢ supp c)) := by
  ext ⟨z, s, s'⟩
  simp only [mem_supp, dbl, Finset.mem_union, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases h1 : s = 0 <;> by_cases h2 : s' = 0
  · subst h1; subst h2; simp [hc]
  · subst h1; simp [h2, sgn_ne_zero]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- The doubling step of the selector recursion. -/
def selectorStep {P : ℕ} (hP : 1 ≤ P) (S : Selector P) : Selector (2 * P) where
  H := ZMod 2 × S.H × S.H
  c := dbl S.c
  sign := S.sign.dbl S.zero
  zero := by simp [dbl, S.zero]
  pm := by
    rintro ⟨z, s, s'⟩
    simp only [dbl]
    by_cases h1 : s = 0 <;> by_cases h2 : s' = 0
    · subst h1; subst h2; simp [S.zero]
    · subst h1; simp only [h2, ite_false, ite_true, zero_add]
      rcases S.pm s' with h | h | h <;> rcases sgn_pm z with hz | hz <;> simp [h, hz]
    · subst h2; simp only [h1, ite_false, ite_true, add_zero]; exact S.pm s
    · simp [h1, h2]
  card := by
    rw [supp_dbl S.c S.zero, Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Finset.card_univ, Finset.card_singleton, S.card]
      have : Fintype.card (ZMod 2) = 2 := ZMod.card 2
      rw [this]; ring
    · rw [Finset.disjoint_left]
      rintro ⟨z, s, s'⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_singleton, mem_supp] at h1 h2
      rw [h2.1] at h1
      exact h1.1 S.zero
  span_top := by
    have hne : (supp S.c).Nonempty := by
      rw [← Finset.card_pos, S.card]; positivity
    obtain ⟨s0, hs0⟩ := hne
    set W := Submodule.span (ZMod 2) (supp (dbl S.c) : Set (ZMod 2 × S.H × S.H))
    have hmem : ∀ w, w ∈ supp (dbl S.c) → w ∈ W := fun w hw => Submodule.subset_span hw
    have hA : ∀ z s, s ∈ supp S.c → (z, s, (0 : S.H)) ∈ W := by
      intro z s hs; apply hmem; rw [supp_dbl S.c S.zero]
      exact Finset.mem_union_left _ (by simpa using hs)
    have hB : ∀ z s, s ∈ supp S.c → (z, (0 : S.H), s) ∈ W := by
      intro z s hs; apply hmem; rw [supp_dbl S.c S.zero]
      exact Finset.mem_union_right _ (by simpa using hs)
    have h100 : ((1 : ZMod 2), (0 : S.H), (0 : S.H)) ∈ W := by
      have := W.sub_mem (hA 1 s0 hs0) (hA 0 s0 hs0)
      have e : ((1 : ZMod 2), s0, (0 : S.H)) - ((0 : ZMod 2), s0, (0 : S.H)) =
          ((1 : ZMod 2), (0 : S.H), (0 : S.H)) := by ext <;> simp
      rwa [e] at this
    have hA' : ∀ s : S.H, ((0 : ZMod 2), s, (0 : S.H)) ∈ W := by
      intro s
      have hs : s ∈ Submodule.span (ZMod 2) (supp S.c : Set S.H) := by rw [S.span_top]; trivial
      let f : S.H →ₗ[ZMod 2] (ZMod 2 × S.H × S.H) :=
        (LinearMap.inr (ZMod 2) (ZMod 2) (S.H × S.H)) ∘ₗ (LinearMap.inl (ZMod 2) S.H S.H)
      have : Submodule.map f (Submodule.span (ZMod 2) (supp S.c : Set S.H)) ≤ W := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        exact hA 0 t ht
      exact this ⟨s, hs, rfl⟩
    have hB' : ∀ s : S.H, ((0 : ZMod 2), (0 : S.H), s) ∈ W := by
      intro s
      have hs : s ∈ Submodule.span (ZMod 2) (supp S.c : Set S.H) := by rw [S.span_top]; trivial
      let f : S.H →ₗ[ZMod 2] (ZMod 2 × S.H × S.H) :=
        (LinearMap.inr (ZMod 2) (ZMod 2) (S.H × S.H)) ∘ₗ (LinearMap.inr (ZMod 2) S.H S.H)
      have : Submodule.map f (Submodule.span (ZMod 2) (supp S.c : Set S.H)) ≤ W := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        exact hB 0 t ht
      exact this ⟨s, hs, rfl⟩
    rw [eq_top_iff]
    rintro ⟨z, s, s'⟩ -
    have : (z, s, s') = z • ((1 : ZMod 2), (0 : S.H), (0 : S.H)) + ((0 : ZMod 2), s, (0 : S.H)) +
        ((0 : ZMod 2), (0 : S.H), s') := by ext <;> simp
    rw [this]
    exact W.add_mem (W.add_mem (W.smul_mem _ h100) (hA' s)) (hB' s')
  dim := by
    show finrank (ZMod 2) (ZMod 2 × S.H × S.H) = _
    rw [Module.finrank_prod, Module.finrank_prod, S.dim, Module.finrank_self]
    omega

end Step

theorem selector_exists (j : ℕ) : Nonempty (Selector (2 ^ j)) := by
  induction j with
  | zero => exact ⟨selector0⟩
  | succ j ih =>
    obtain ⟨S⟩ := ih
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [this]
    exact ⟨selectorStep (Nat.one_le_two_pow) S⟩

end PlateauedFourierRank
