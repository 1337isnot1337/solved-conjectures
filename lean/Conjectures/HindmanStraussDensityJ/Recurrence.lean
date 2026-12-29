import Conjectures.HindmanStraussDensityJ.DensityHalesJewett
import Conjectures.HindmanStraussDensityJ.Translate

/-!
# Translated intersections with many parameters

This file has Lemma 3 of the written proof, which follows from the density Hales–Jewett theorem, and
the division of the variables of an invariant mean by a positive integer.
-/

open Finset Combinatorics
open scoped Classical

namespace HindmanStraussDensityJ

/-- **Lemma 3.** The numbers `N` and `η` depend only on the number of homomorphisms and on the lower
bound `γ` for the mass of `V`. -/
theorem exists_recurrence (α : Type) [Fintype α] {γ : ℝ} (hγ : 0 < γ) :
    ∃ (N : ℕ) (η : ℝ), 0 < η ∧ ∀ (H : Type) [AddCommGroup H] (ν : Mean H), ν.Inv →
      ∀ V : Set H, γ ≤ ν.mass V → ∀ (G : Type) [AddCommMonoid G] (z : Fin N → G) (l : α → G →+ H),
        ∃ J : Finset (Fin N), J.Nonempty ∧
          η ≤ ν.mass {t | ∀ a, t + l a (∑ j ∈ J, z j) ∈ V} := by
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨1, 1, one_pos, fun H _ ν _ V _ G _ z l => ⟨{0}, singleton_nonempty _, ?_⟩⟩
    rw [← ν.mass_univ]
    exact ν.mass_mono fun t _ a => (hα.false a).elim
  obtain ⟨N, hN⟩ := density_hales_jewett α (γ / 2) (by positivity)
  refine ⟨N, γ / 2 / (Fintype.card (Line α (Idx N)) + 1), by positivity,
    fun H _ ν hν V hV G _ z l => ?_⟩
  let shift : (Idx N → α) → H := fun w => ∑ j : Idx N, l (w j) (z j)
  set n : ℝ := (Fintype.card (Idx N → α) : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let f : H → ℝ := fun t => 1 / n * ∑ w, ind V (t + shift w)
  have hb : ∀ w, Bd fun t => ind V (t + shift w) := fun w => (Bd.ind V).comp fun t => t + shift w
  have hf : ν.val f = ν.mass V := by
    rw [ν.smul _ (Bd.sum fun w _ => hb w), ν.sum _ hb, sum_congr rfl fun w _ => hν _ (Bd.ind V),
      sum_const, nsmul_eq_mul, card_univ, ← hn, ← mul_assoc, one_div_mul_cancel hn0.ne', one_mul]
    rfl
  have h1 := ν.half_le_mass (f := f)
    (fun t => mul_nonneg (by positivity) (sum_nonneg fun w _ => ind_nonneg _ _)) (fun t => by
      simp only [f]
      rw [one_div_mul_eq_div, div_le_one hn0]
      exact (sum_le_sum fun w _ => ind_le_one _ _).trans (by simp [n])) hγ.le (hV.trans hf.ge)
  have h2 : {t | γ / 2 ≤ f t} ⊆ ⋃ m ∈ (univ : Finset (Line α (Idx N))),
      {t | ∀ a, t + shift (m a) ∈ V} := by
    intro t ht
    obtain ⟨m, hm⟩ := hN (Idx N) (by simp) {w | t + shift w ∈ V} (by
      have h3 : γ / 2 ≤ 1 / n * ∑ w, ind V (t + shift w) := ht
      rw [one_div_mul_eq_div, le_div_iff₀ hn0] at h3
      exact h3)
    exact Set.mem_iUnion₂.2 ⟨m, mem_univ m, hm⟩
  have h3 := h1.trans ((ν.mass_mono h2).trans (ν.mass_biUnion_le _ _))
  obtain ⟨m, hm⟩ : ∃ m : Line α (Idx N), γ / 2 / (Fintype.card (Line α (Idx N)) + 1) ≤
      ν.mass {t | ∀ a, t + shift (m a) ∈ V} := by
    by_contra! hcon
    have h4 := sum_le_sum fun m (_ : m ∈ univ) => (hcon m).le
    rw [sum_const, nsmul_eq_mul, card_univ] at h4
    have h5 : (Fintype.card (Line α (Idx N)) : ℝ) *
        (γ / 2 / (Fintype.card (Line α (Idx N)) + 1)) < γ / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- the fixed positions of the line give a common translation
  let J : Finset (Fin N) := univ.filter fun j => m.idxFun j = none
  let b : H := ∑ j : Fin N, if m.idxFun j = none then 0 else l (m hα.some j) (z j)
  refine ⟨J, ?_, hm.trans (le_of_eq ?_)⟩
  · obtain ⟨j, hj⟩ := m.proper
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  · refine Eq.trans ?_ (hν.mass b _)
    refine congrArg _ (Set.ext fun t => forall_congr' fun a => ?_)
    have h4 : shift (m a) = l a (∑ j ∈ J, z j) + b := by
      change ∑ j : Fin N, l (m a j) (z j) = _
      rw [map_sum, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : m.idxFun j = none
      · rw [ite_eq_left h, ite_eq_left h, add_zero, m.apply_none a j h]
      · obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 h
        rw [ite_eq_right h, ite_eq_right h, zero_add, m.apply_some ha', m.apply_some ha']
    change _ ↔ t + b + _ ∈ V
    rw [h4, add_right_comm, add_assoc]

/-! ### Division of the variables -/

variable {σ : Type}

theorem Mean.Inv.floor {ν : Mean (σ → ℤ)} (h : ν.Inv) {k : ℤ} (hk : 0 < k) :
    (ν.map fun x s => x s / k).Inv := by
  intro a f hf
  have h1 := h (fun s => k * a s) (hf.comp fun x s => x s / k)
  refine Eq.trans (congrArg ν.val (funext fun x => congrArg f (funext fun s => ?_))) h1
  rw [Pi.add_apply, Pi.add_apply, Int.add_mul_ediv_left _ _ hk.ne']

theorem Far.floor {ν : Mean (σ → ℤ)} (h : Far ν) {k : ℤ} (hk : 0 < k) :
    Far (ν.map fun x s => x s / k) := by
  intro K
  refine le_antisymm (Mean.mass_le_one _ _) ?_
  rw [← h (k * (K + 1)), Mean.mass_map]
  refine ν.mass_mono fun x hx s => ?_
  have h1 : k * (K + 1) < x s := hx s
  have := (Int.le_ediv_iff_mul_le hk).2 (show (K + 1) * k ≤ x s by linarith)
  change K < x s / k
  omega

/-- Dividing a set of multiples of `k` by `k` does not decrease the mass. -/
theorem mass_floor_ge (ν : Mean (σ → ℤ)) {k : ℤ} {U : Set (σ → ℤ)}
    (hU : ∀ x ∈ U, ∀ s, k ∣ x s) :
    ν.mass U ≤ (ν.map fun x s => x s / k).mass {a | (fun s => k * a s) ∈ U} := by
  rw [Mean.mass_map]
  refine ν.mass_mono fun x hx => ?_
  have : (fun s => k * (x s / k)) = x := funext fun s => Int.mul_ediv_cancel' (hU x hx s)
  change (fun s => k * (x s / k)) ∈ U
  rwa [this]

end HindmanStraussDensityJ
