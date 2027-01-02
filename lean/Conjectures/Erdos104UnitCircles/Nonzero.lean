import Conjectures.Erdos104UnitCircles.Triple

/-!
# The relation between three sites is not trivial
-/

open Polynomial

namespace Erdos104UnitCircles

universe u

/-- Three independent elements in an algebraically closed field. -/
lemma exists_three_independent (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra 𝕜 Ω) (t : Fin 3 → Ω),
      (∀ i i', i ≠ i' → t i ∉ acl 𝕜 {t i'}) ∧ t 2 ∉ acl 𝕜 {t 0, t 1} := by
  let R := MvPolynomial (Fin 3) 𝕜
  let K := FractionRing R
  let Ω := AlgebraicClosure K
  let t : Fin 3 → Ω := fun i => algebraMap R Ω (MvPolynomial.X i)
  have hder : ∀ (i : Fin 3) (S : Set Ω), (∀ s ∈ S, ∃ i', i' ≠ i ∧ s = t i') → t i ∉ acl 𝕜 S := by
    intro i S hS h
    obtain ⟨D, hD⟩ := exists_derivation 𝕜 R K (k := Ω)
      ((Algebra.linearMap R Ω).compDer (MvPolynomial.pderiv i))
    have hD' : ∀ u, D (algebraMap R Ω u) = algebraMap R Ω (MvPolynomial.pderiv i u) := hD
    have h1 := der_acl D (S := S) (by
      intro s hs
      obtain ⟨i', hi', rfl⟩ := hS s hs
      change D (algebraMap R Ω _) = 0
      rw [hD', MvPolynomial.pderiv_X_of_ne hi', map_zero]) h
    change D (algebraMap R Ω _) = 0 at h1
    rw [hD', MvPolynomial.pderiv_X_self, map_one] at h1
    exact one_ne_zero h1
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, t, fun i i' hne => hder i _ ?_, hder 2 _ ?_⟩
  · rintro s rfl; exact ⟨i', hne.symm, rfl⟩
  · rintro s (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

/-- A center at unit distance from two different sites is algebraic over the sites. -/
lemma center_mem_acl {𝕜 Ω : Type*} [Field 𝕜] [Field Ω] [Algebra 𝕜 Ω] {S : Set Ω} {z w a b a' b' : Ω}
    (ha : a ∈ acl 𝕜 S) (hb : b ∈ acl 𝕜 S) (ha' : a' ∈ acl 𝕜 S) (hb' : b' ∈ acl 𝕜 S)
    (h : (z - a) * (w - b) = 1) (h' : (z - a') * (w - b') = 1) (hne : a ≠ a') :
    z ∈ acl 𝕜 S ∧ w ∈ acl 𝕜 S := by
  have hq := center_quadratic h h'
  have hbb := snd_ne h h' hne
  have hX : z - a ∈ acl 𝕜 S := by
    refine mem_acl_of_root (C (b' - b) * X ^ 2 + C (-((a' - a) * (b' - b))) * X + C (a' - a))
      ?_ (fun i => ?_) ?_
    · intro h0
      have := congrArg (fun p => coeff p 2) h0
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
      norm_num at this
      exact hbb (sub_eq_zero.mp this).symm
    · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      refine add_mem (add_mem (mul_mem (sub_mem hb' hb) ?_) (mul_mem ?_ ?_)) ?_
      · split_ifs; exacts [one_mem _, zero_mem _]
      · exact neg_mem (mul_mem (sub_mem ha' ha) (sub_mem hb' hb))
      · split_ifs; exacts [one_mem _, zero_mem _]
      · split_ifs; exacts [sub_mem ha' ha, zero_mem _]
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hq
  constructor
  · have := add_mem hX ha
    rwa [sub_add_cancel] at this
  · rw [center_snd h]; exact add_mem hb (inv_mem hX)

/-- The relation is not trivial unless the three curves are the same unit circle. -/
theorem relation_ne_zero {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] {lam mu : 𝕜}
    {f h : Fin 3 → 𝕜[X][X]} {e d : Fin 3 → ℕ}
    (hf : ∀ i, IsCurve (f i) (e i)) (hlam : lam ≠ 0) (hh : ∀ i, MonicCurve (h i) (d i))
    (hc : ∀ i, Chart lam mu (f i) (h i)) (hcirc : ¬ ∃ z w : 𝕜, ∀ i, f i ∣ circ z w 1) :
    relation lam mu h d ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, _, t, hpair, h2⟩ := exists_three_independent 𝕜
  obtain ⟨p, q, hpq, hphi⟩ := (relation_eq_zero_iff hlam hh hc t).mp (by rw [h0, map_zero])
  obtain ⟨hlinear, hp0, hpne, hqne⟩ := sites_generic hf hpair hpq
  obtain ⟨z, w, hzw⟩ := exists_center hphi fun i i' hne => ⟨hpne i i' hne, hqne i i' hne⟩
  have hpt : ∀ i, p i ∈ acl 𝕜 {t i} := by
    intro i
    obtain ⟨i', hi', -⟩ := exists_third i i
    exact exchange_one (hlinear {p i} i (mem_acl_self _))
      (fun h => hpair i i' hi'.symm (acl_le (Set.empty_subset _) h))
  have hqt : ∀ i, q i ∈ acl 𝕜 {t i} := fun i =>
    acl_le (Set.singleton_subset_iff.mpr (hpt i)) ((hf i).mem_acl (hpq i).2)
  have m0 : acl 𝕜 {t 0} ≤ acl 𝕜 {t 0, t 1} := acl_le (by
    rintro s rfl; exact subset_acl _ (by simp))
  have m1 : acl 𝕜 {t 1} ≤ acl 𝕜 {t 0, t 1} := acl_le (by
    rintro s rfl; exact subset_acl _ (by simp))
  obtain ⟨hz, hw⟩ := center_mem_acl (m0 (hpt 0)) (m0 (hqt 0)) (m1 (hpt 1)) (m1 (hqt 1)) (hzw 0) (hzw 1)
    (hpne 0 1 (by decide))
  have hnc : z ∉ acl 𝕜 (∅ : Set Ω) ∨ w ∉ acl 𝕜 (∅ : Set Ω) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z', rfl⟩ := exists_of_mem_acl_empty hcon.1
    obtain ⟨w', rfl⟩ := exists_of_mem_acl_empty hcon.2
    refine hcirc ⟨z', w', fun i => (hf i).dvd_of_generic (hp0 i) (hpq i).2 ?_⟩
    rw [ev_circ, map_one]
    linear_combination hzw i
  exact h2 (hlinear _ 2 (acl_le (by
    rintro s (rfl | rfl)
    · exact hz
    · exact hw) ((hf 2).site_mem_acl hnc (hzw 2) (hpq 2).2)))

end Erdos104UnitCircles
