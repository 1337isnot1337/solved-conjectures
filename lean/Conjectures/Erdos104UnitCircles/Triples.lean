import Conjectures.Erdos104UnitCircles.Nonreal

/-!
# Unit circles through points of three irreducible curves
-/

open Polynomial ComplexConjugate

namespace Erdos104UnitCircles

lemma totalDegree_pos {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : 0 < G.totalDegree := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hG
  exact hG.not_isUnit ((isUnit_iff_ne_zero.mpr fun h0 =>
    hG.ne_zero (by rw [h0, map_zero])).map MvPolynomial.C)

/-- The main count for three irreducible factors. -/
theorem card_le_factors {κ : ℕ → ℝ} {θ : ℝ} (hκ : Admissible κ θ) {P : Finset ℂ}
    {A : Fin 3 → Finset ℂ} (hAP : ∀ i, A i ⊆ P) {G : Fin 3 → MvPolynomial (Fin 2) ℂ}
    (hG : ∀ i, Irreducible (G i)) (hA : OnFactor A G) {T : Finset ℂ} (hT : ∀ c ∈ T, Spans A c) :
    (T.card : ℝ) ≤ κ (6 * ((G 0).totalDegree * (G 1).totalDegree * (G 2).totalDegree))
      * (P.card : ℝ) ^ θ := by
  set m := 6 * ((G 0).totalDegree * (G 1).totalDegree * (G 2).totalDegree) with hm
  have d0 := totalDegree_pos (hG 0)
  have d1 := totalDegree_pos (hG 1)
  have d2 := totalDegree_pos (hG 2)
  have hdm : ∀ i, (G i).totalDegree ≤ m := by
    have h01 := Nat.le_mul_of_pos_right (G 0).totalDegree d1
    have h10 := Nat.le_mul_of_pos_left (G 1).totalDegree d0
    have h2 := Nat.le_mul_of_pos_left (G 2).totalDegree (Nat.mul_pos d0 d1)
    have h02 := Nat.le_mul_of_pos_right ((G 0).totalDegree * (G 1).totalDegree) d2
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hlin : ∀ k : ℕ, k ≤ 2 * m ^ 2 → T.card ≤ k * P.card →
      (T.card : ℝ) ≤ κ m * (P.card : ℝ) ^ θ := by
    intro k hk h
    calc (T.card : ℝ) ≤ (k : ℝ) * P.card := by exact_mod_cast h
      _ ≤ κ m * (P.card : ℝ) ^ θ := by
        refine mul_le_mul (le_trans ?_ (hκ.sq m)) (hκ.le_rpow _) (by positivity) (hκ.nonneg _)
        exact_mod_cast hk
  have hm1 : 1 ≤ m := d0.trans_le (hdm 0)
  have hone : 1 ≤ 2 * m ^ 2 := by nlinarith
  obtain ⟨lam, mu, τ, hlam, htop, hτ, hinj⟩ := exists_coordinate P G fun i => (hG i).ne_zero
  by_cases hstar : ∀ i, G i ∣ star2 (G i)
  swap
  · push Not at hstar
    obtain ⟨i, hi⟩ := hstar
    have h1 := card_le_of_not_dvd_star2 (hG i) hi hlam (htop i) hτ (hinj.mono (by exact_mod_cast hAP i))
      (hA i)
    obtain ⟨j, hj, -⟩ := exists_third i i
    have h2 := card_le_of_pairs fun c hc => (hT c hc).exists_pair hj.symm
    refine hlin (2 * (G i).totalDegree ^ 2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hdm i) 2)) ?_
    calc T.card ≤ _ := h2
      _ ≤ 2 * ((G i).totalDegree ^ 2 * P.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (Finset.card_le_card (hAP j)))
      _ = _ := by ring
  have hcurve := fun i => isCurve_of_dvd_star2 (hG i) (hstar i)
  by_cases hcirc : ∃ z w : ℂ, ∀ i, toCurve (G i) ∣ circ z w 1
  · obtain ⟨z, w, hzw⟩ := hcirc
    have h1 : T.card ≤ 1 := by
      have hz : ∀ c ∈ T, c = z := by
        intro c hc
        obtain ⟨p, hp, h⟩ := hT c hc
        refine (center_unique (a := p) (b := fun i => conj (p i)) (w := conj c) (w' := w) (fun _ _ hne =>
          ⟨hp.ne hne, (starRingEnd ℂ).injective.ne (hp.ne hne)⟩)
          (fun i => norm_sub_eq_one_iff.mp (h i).2) fun i => ?_).1
        have h2 := ev_eq_zero_of_dvd (hzw i) (x := p i) (y := conj (p i))
          (by rw [ev_toCurve]; exact hA i _ (h i).1)
        rw [ev_circ] at h2
        simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
        linear_combination h2
      exact Finset.card_le_one.mpr fun a ha b hb => (hz a ha).trans (hz b hb).symm
    rcases T.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact hlin 1 hone (by simp)
    · obtain ⟨p, -, h⟩ := hT c hc
      have : 0 < P.card := Finset.card_pos.mpr ⟨_, hAP 0 (h 0).1⟩
      exact hlin 1 hone (by omega)
  by_cases hfree : (∀ i, (toCurve (G i)).natDegree = 1) → ∃ i₀, FreeSide (fun i => toCurve (G i)) i₀
  swap
  · push Not at hfree
    obtain ⟨he, hno⟩ := hfree
    rcases freeSide_or_card_le hG hstar hA (fun i => by rw [← he i]; exact hcurve i) hcirc hT with
      ⟨i₀, h⟩ | ⟨i, h⟩
    · exact absurd h (hno i₀)
    · refine hlin 1 hone ?_
      rw [one_mul]; exact h.trans (Finset.card_le_card (hAP i))
  have hh := fun i => monicCurve_chart (htop i)
  have hc : ∀ i, Chart lam mu (toCurve (G i)) (chart lam mu (G i)) := fun i =>
    chart_isChart hlam (htop i)
  have hdeg := totalDegree_relation (lam := lam) (mu := mu) hh
  refine (card_le_surface hκ hinj hAP
    (relation lam mu (fun i => chart lam mu (G i)) fun i => (G i).totalDegree)
    (relation_ne_zero hcurve hlam hh hc hcirc)
    (fun F hF hd hdvd => factor_not_localAddition hcurve hlam hh hc hcirc hfree hF hd hdvd) T
    fun c hcT => ?_).trans (mul_le_mul_of_nonneg_right (hκ.mono ?_) (by positivity))
  · obtain ⟨p, hp, h⟩ := hT c hcT
    refine ⟨p, hp, h, ?_⟩
    refine (relation_eq_zero_iff hlam hh hc _).mpr ⟨p, fun i => conj (p i), fun i => ⟨?_, ?_⟩,
      phi_eq_zero fun i => norm_sub_eq_one_iff.mp (h i).2⟩
    · rw [hτ]; rfl
    · rw [ev_toCurve]; exact hA i _ (h i).1
  · rw [hm]
    refine hdeg.trans (le_of_eq ?_)
    ring

end Erdos104UnitCircles
