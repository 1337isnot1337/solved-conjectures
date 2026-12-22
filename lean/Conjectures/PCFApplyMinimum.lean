import Conjectures.PCFApplyDegree

/-! Minimum-degree consequences, including the finitely many small degrees. -/

namespace PCF

open Finset Real

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {γ ξ K : ℝ} {Q₀ Δ δ : ℕ}

theorem Partial.minimum (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ)
    (sn : Simple N) (deg : ∀ x, (N x).card ≤ Δ) (high : Q₀ ≤ Δ)
    (lists : ∀ x, Δ < (A x).card) (low : ∀ x, δ ≤ (N x).card)
    (size : K*log Δ ≤ δ) :
    ∃ c, Coloring N A c ∧ ∀ h : ℕ, (h:ℝ) ≤ γ*δ → PCFColor N A h c := by
  obtain ⟨c,ok,bound⟩ := p.large hξ sn deg high lists
  refine ⟨c,ok,fun h hh => ⟨ok,fun v => ?_⟩⟩
  have vlow : (δ:ℝ) ≤ (N v).card := Nat.cast_le.mpr (low v)
  exact (min_le_left _ _).trans (Nat.cast_le.mp (hh.trans
    ((mul_le_mul_of_nonneg_left vlow hg.le).trans (bound v (size.trans vlow)))))

omit [Fintype C] in
theorem tiny_degree (sn : Simple N) (small : ∀ v, (N v).card ≤ 1)
    (lists : ∀ x, (N x).card < (A x).card) (h : ℕ) :
    ∃ c, PCFColor N A h c := by
  have step : CanFill N A (fun _ => True) :=
    fun _ _ x _ => ⟨∅,by simpa using lists x,fun _ _ => trivial⟩
  have empty : Proper N A (fun _ => none) :=
    ⟨by simp,by simp⟩
  obtain ⟨f,pf,_,_,full⟩ := fill sn step univ empty trivial
  obtain ⟨c,hc,rfl⟩ := pf.total (fun x => full x (mem_univ _))
  refine ⟨c,hc,fun v => (min_le_right _ _).trans (card_le_card ?_)⟩
  exact fun i hi => mem_witnesses.mpr ⟨hi,fun _ hj _ => card_le_one.mp (small v) _ hj _ hi⟩

theorem Partial.range (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ k : ℝ, 0 < k ∧ ∀ Δ h : ℕ, k*log Δ ≤ h →
      ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
      (N : V → Finset V) (A : V → Finset C), Simple N →
      (∀ x, (N x).card ≤ Δ) → (∀ x, Δ < (A x).card) →
      (∀ x, (h:ℝ) ≤ γ*(N x).card) → ∃ c, PCFColor N A h c := by
  let k := max (γ*K) ((γ*Q₀+1)/log 2)
  have left : γ*K ≤ k := le_max_left _ _
  have pos := (mul_pos hg hK).trans_le left
  refine ⟨k,pos,?_⟩
  intro d h hh V C _ _ _ _ N A sn deg lists bound
  have tiny := fun small => tiny_degree sn small
    (fun x => (deg x).trans_lt (lists x)) h
  by_cases hd : d ≤ 1
  · exact tiny (fun x => (deg x).trans hd)
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  have log2 := log_le_log (by norm_num : (0:ℝ) < 2) d2
  have plus : 0 < log 2 := log_pos (by norm_num)
  by_cases big : Q₀ ≤ d
  · obtain ⟨c,ok,large⟩ := p.large hξ sn deg big lists
    refine ⟨c,ok,fun x => ?_⟩
    have size : K*log d ≤ (N x).card := by
      apply le_of_mul_le_mul_left _ hg
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right left (plus.le.trans log2)).trans (hh.trans (bound x))
    exact (min_le_left _ _).trans (Nat.cast_le.mp ((bound x).trans (large x size)))
  apply tiny
  intro x
  have upper : ((N x).card:ℝ) ≤ Q₀ :=
    Nat.cast_le.mpr ((deg x).trans (le_of_not_ge big))
  have lower : γ*Q₀+1 ≤ k*log 2 := (div_le_iff₀ plus).mp (le_max_right _ _)
  exfalso
  linarith only [mul_le_mul_of_nonneg_left upper hg.le,bound x,hh,
    mul_le_mul_of_nonneg_left log2 pos.le,lower]

end PCF
