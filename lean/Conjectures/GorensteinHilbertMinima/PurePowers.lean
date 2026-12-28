import Conjectures.GorensteinHilbertMinima.Functional
import Mathlib.Data.Fintype.Option

/-!
# Pure powers in new variables

Adding the pure power `x ^ e` of a new variable to a functional of degree `e` adds one to every
entry of the Hilbert function strictly between the degrees `0` and `e`.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

variable {k : Type u} [Field k]

section Option

variable {σ : Type} [Fintype σ] (ψ : (σ → ℕ) → k) (e : ℕ)

open Classical in
/-- The sum of `ψ` and the pure power of degree `e` of a new variable. -/
noncomputable def addPure (α : Option σ → ℕ) : k :=
  if α none = 0 then ψ (fun s ↦ α (some s))
  else if (∀ s, α (some s) = 0) ∧ α none = e then 1 else 0

open Classical in
/-- Extension by zero to monomials that contain the new variable. -/
noncomputable def extendZero : ((σ → ℕ) → k) →ₗ[k] ((Option σ → ℕ) → k) where
  toFun f β := if β none = 0 then f (fun s ↦ β (some s)) else 0
  map_add' f g := by
    funext β
    by_cases h : β none = 0 <;> simp [h]
  map_smul' c f := by
    funext β
    by_cases h : β none = 0 <;> simp [h]

omit [Fintype σ] in
lemma extendZero_injective : Function.Injective (extendZero (k := k) (σ := σ)) := by
  intro f g h
  funext β
  simpa [extendZero] using congrFun h fun s ↦ s.elim 0 β

lemma mdeg_option (α : Option σ → ℕ) : mdeg α = α none + mdeg fun s ↦ α (some s) := by
  simp [mdeg, Fintype.sum_option]

lemma finite_mdeg (d : ℕ) : {α : σ → ℕ | mdeg α = d}.Finite := by
  refine (Set.Finite.pi' fun _ : σ ↦ Set.finite_Iic d).subset fun α hα s ↦ ?_
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans_eq hα

open Classical in
/-- The indicator function of a monomial. -/
noncomputable def ind {τ : Type} (p : τ → ℕ) : (τ → ℕ) → k := fun β ↦ if β = p then 1 else 0

variable {ψ e}

lemma mdeg_addPure (hψ : ∀ α, ψ α ≠ 0 → mdeg α = e) (α : Option σ → ℕ) (h : addPure ψ e α ≠ 0) :
    mdeg α = e := by
  rw [mdeg_option]
  by_cases h0 : α none = 0
  · rw [addPure, ite_eq_left h0] at h
    rw [h0, zero_add, hψ _ h]
  · rw [addPure, ite_eq_right h0] at h
    by_cases h1 : (∀ s, α (some s) = 0) ∧ α none = e
    · rw [h1.2]
      simp [mdeg, h1.1]
    · exact absurd (ite_eq_right h1) h

lemma row_addPure_of_zero {d : ℕ} (hd : 1 ≤ d) {α : Option σ → ℕ} (hα : mdeg α = d)
    (h0 : α none = 0) :
    row (addPure ψ e) α = extendZero (row ψ fun s ↦ α (some s)) := by
  funext β
  change addPure ψ e (α + β) = if β none = 0 then ψ _ else 0
  by_cases hβ : β none = 0
  · rw [ite_eq_left hβ, addPure, ite_eq_left (by rw [Pi.add_apply, h0, hβ])]
    rfl
  · rw [ite_eq_right hβ, addPure, ite_eq_right (by rw [Pi.add_apply]; omega), ite_eq_right]
    rintro ⟨h1, -⟩
    rw [mdeg_option, h0, zero_add] at hα
    have : mdeg (fun s ↦ α (some s)) = 0 := Finset.sum_eq_zero fun s _ ↦ by
      have := h1 s
      rw [Pi.add_apply] at this
      omega
    omega

/-- The power of the new variable of degree `d`. -/
def newPow (σ : Type) (d : ℕ) : Option σ → ℕ := fun s ↦ s.elim d fun _ ↦ 0

lemma row_addPure_newPow {d : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) :
    row (addPure ψ e) (newPow σ d) = ind (newPow σ (e - d)) := by
  funext β
  rw [row, ind, addPure, ite_eq_right (by simp only [Pi.add_apply, newPow, Option.elim_none]; omega)]
  congr 1
  rw [eq_iff_iff]
  constructor
  · rintro ⟨h1, h2⟩
    funext s
    cases s with
    | none => simp only [Pi.add_apply, newPow, Option.elim_none] at h2 ⊢; omega
    | some s => simpa [newPow] using h1 s
  · rintro rfl
    refine ⟨fun s ↦ by simp [newPow], ?_⟩
    simp only [Pi.add_apply, newPow, Option.elim_none]
    omega

lemma row_addPure_eq_zero {α : Option σ → ℕ} (h0 : α none ≠ 0) {s : σ} (hs : α (some s) ≠ 0) :
    row (addPure ψ e) α = 0 := by
  funext β
  change addPure ψ e (α + β) = 0
  rw [addPure, ite_eq_right (by rw [Pi.add_apply]; omega), ite_eq_right]
  rintro ⟨h1, -⟩
  have := h1 s
  rw [Pi.add_apply] at this
  omega

lemma hilb_addPure {d : ℕ} (hd : 1 ≤ d) (hde : d < e) :
    hilb (addPure ψ e) d = hilb ψ d + 1 := by
  set S := span k (row ψ '' {α | mdeg α = d})
  have hspan : span k (row (addPure ψ e) '' {α | mdeg α = d})
      = S.map extendZero ⊔ k ∙ ind (newPow σ (e - d)) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨α, hα, rfl⟩
      by_cases h0 : α none = 0
      · refine mem_sup_left ?_
        rw [row_addPure_of_zero hd hα h0]
        refine mem_map_of_mem (subset_span ⟨_, ?_, rfl⟩)
        rw [Set.mem_ofPred_eq, mdeg_option, h0, zero_add] at hα
        exact hα
      · by_cases h1 : ∀ s, α (some s) = 0
        · refine mem_sup_right ?_
          have h2 : α = newPow σ d := by
            have h3 : mdeg (fun s ↦ α (some s)) = 0 := Finset.sum_eq_zero fun s _ ↦ h1 s
            rw [Set.mem_ofPred_eq, mdeg_option, h3] at hα
            funext s
            cases s with
            | none => exact hα
            | some s => exact h1 s
          rw [h2, row_addPure_newPow hd hde.le]
          exact mem_span_singleton_self _
        · push Not at h1
          obtain ⟨s, hs⟩ := h1
          rw [row_addPure_eq_zero h0 hs]
          exact zero_mem _
    · rw [sup_le_iff, map_span, span_le, span_singleton_le_iff_mem]
      constructor
      · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        have h1 : mdeg (fun s : Option σ ↦ s.elim 0 α) = d := by
          rw [mdeg_option]
          simpa using hα
        have h2 : row (addPure ψ e) (fun s : Option σ ↦ s.elim 0 α) = extendZero (row ψ α) :=
          row_addPure_of_zero hd h1 rfl
        rw [← h2]
        exact subset_span ⟨_, h1, rfl⟩
      · rw [← row_addPure_newPow (ψ := ψ) hd hde.le]
        refine subset_span ⟨_, ?_, rfl⟩
        rw [Set.mem_ofPred_eq, mdeg_option]
        simp [newPow, mdeg]
  have hfin : Module.Finite k S := Module.Finite.span_of_finite k ((finite_mdeg d).image _)
  have hne : (ind (newPow σ (e - d)) : (Option σ → ℕ) → k) ≠ 0 := by
    intro h
    have := congrFun h (newPow σ (e - d))
    simp [ind] at this
  have hinf : S.map extendZero ⊓ k ∙ (ind (newPow σ (e - d)) : (Option σ → ℕ) → k) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨f, -, hf⟩, hx⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hx
    have h1 := congrFun hf (newPow σ (e - d))
    have h2 : (newPow σ (e - d)) none ≠ 0 := by
      simp only [newPow, Option.elim_none]
      omega
    simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right h2, Pi.smul_apply, ind,
      ite_true, smul_eq_mul, mul_one] at h1
    rw [← h1, zero_smul]
    exact zero_mem _
  have h3 := finrank_sup_add_finrank_inf_eq (S.map extendZero)
    (k ∙ (ind (newPow σ (e - d)) : (Option σ → ℕ) → k))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne,
    ← (equivMapOfInjective _ extendZero_injective S).finrank_eq] at h3
  rw [hilb, hspan, h3]
  rfl

end Option

/-- The entries of `h` in the degrees strictly between `0` and `e` are the ranks of the rows of a
functional of degree `e`. -/
def IsRank (k : Type u) [Field k] (e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (ψ : (σ → ℕ) → k), (∀ α, ψ α ≠ 0 → mdeg α = e) ∧
    ∀ d, 1 ≤ d → d < e → hilb ψ d = h d

lemma IsRank.zero (e : ℕ) : IsRank k e fun _ ↦ 0 := by
  refine ⟨Empty, inferInstance, 0, fun α h ↦ absurd rfl h, fun d _ _ ↦ ?_⟩
  have : span k (row (0 : (Empty → ℕ) → k) '' {α | mdeg α = d}) = ⊥ := by
    rw [span_eq_bot]
    rintro _ ⟨α, -, rfl⟩
    rfl
  rw [hilb, this, finrank_bot]

/-- Adding `w` pure powers in new variables. -/
lemma IsRank.add {e : ℕ} {h : ℕ → ℕ} (hh : IsRank k e h) (w : ℕ) :
    IsRank k e fun d ↦ h d + w := by
  induction w with
  | zero => exact hh
  | succ w ih =>
    obtain ⟨σ, _, ψ, h1, h2⟩ := ih
    refine ⟨Option σ, inferInstance, addPure ψ e, mdeg_addPure h1, fun d hd hde ↦ ?_⟩
    rw [hilb_addPure hd hde, h2 d hd hde, add_assoc]

/-- A functional with a nonzero rank gives a Gorenstein algebra. -/
lemma IsRank.exists_gorenstein {e : ℕ} {h : ℕ → ℕ} (hh : IsRank k e h) {i : ℕ} (hi : 1 ≤ i)
    (hie : i < e) (hpos : h i ≠ 0) :
    ∃ H, IsGorensteinHilbert k e H ∧ ∀ d, 1 ≤ d → d < e → H d = h d := by
  obtain ⟨σ, _, ψ, h1, h2⟩ := hh
  refine ⟨hilb ψ, isGorensteinHilbert_hilb h1 ?_, h2⟩
  by_contra! h0
  have : span k (row ψ '' {α | mdeg α = i}) = ⊥ := by
    rw [span_eq_bot]
    rintro _ ⟨α, -, rfl⟩
    funext β
    exact h0 _
  rw [← h2 i hi hie, hilb, this, finrank_bot] at hpos
  exact hpos rfl

end GorensteinHilbertMinima
