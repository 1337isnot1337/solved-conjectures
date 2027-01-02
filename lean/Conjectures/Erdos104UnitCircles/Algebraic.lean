import Conjectures.Erdos104UnitCircles.Plane
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Unit circles through points of algebraic curves
-/

open MvPolynomial ComplexConjugate Finset Asymptotics Filter

namespace Erdos104UnitCircles

/-- The complex form of the points of the plane. -/
noncomputable abbrev emb (P : Finset Plane) : Finset ℂ := P.map ⟨toC, toC_injective⟩

lemma card_unitCircles_le {κ : ℕ → ℝ} {θ : ℝ} (hκ : Admissible κ θ) {D : ℕ} {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Q ≠ 0) (hD : Q.totalDegree ≤ D) {P : Finset Plane} (hP : ∀ p ∈ P, eval p Q = 0) :
    ((unitCircles P).ncard : ℝ) ≤ κ (6 * D ^ 3) * (#P : ℝ) ^ θ := by
  refine unitCircles_bound_real P (mul_nonneg (hκ.nonneg _) (by positivity)) fun T hT => ?_
  refine (card_le_support hκ (iso_ne_zero hQ) ?_ hT).trans ?_
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
    exact (aeval_iso Q p).trans (by rw [hP p hp, Complex.ofReal_zero])
  · rw [Finset.card_map]
    exact mul_le_mul_of_nonneg_right (hκ.mono (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ((totalDegree_iso Q).trans hD) 3))) (by positivity)

/-- **Three supported sites, polynomial dependence on the degree.** There is an absolute constant `K`
such that `n` points on the zero set of a nonzero real polynomial of degree at most `D` span at most
`K * D ^ (39 / 2) * n ^ (11 / 6)` unit circles. -/
theorem card_unitCircles_le_degree (h : RazSharirDeZeeuw) :
    ∃ K : ℝ, ∀ (D : ℕ) (Q : MvPolynomial (Fin 2) ℝ), Q ≠ 0 → Q.totalDegree ≤ D →
      ∀ P : Finset Plane, (∀ p ∈ P, eval p Q = 0) →
        ((unitCircles P).ncard : ℝ) ≤ K * (D : ℝ) ^ (39 / 2 : ℝ) * (#P : ℝ) ^ (11 / 6 : ℝ) := by
  obtain ⟨K, -, hκ⟩ := h.admissible
  refine ⟨K * 6 ^ (13 / 2 : ℝ), fun D Q hQ hD P hP => (card_unitCircles_le hκ hQ hD hP).trans_eq ?_⟩
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hD0,
    show ((3 : ℕ) : ℝ) * (13 / 2) = 39 / 2 by norm_num]
  ring

/-- **Three supported sites, fixed degree.** For each `D` there is a constant `K` such that `n` points
on the zero set of a nonzero real polynomial of degree at most `D` span at most `K * n ^ (12 / 7)` unit
circles. -/
theorem card_unitCircles_le_fixed (h : SolymosiZahl) (h' : RazSharirDeZeeuw) (D : ℕ) :
    ∃ K : ℝ, ∀ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 → Q.totalDegree ≤ D →
      ∀ P : Finset Plane, (∀ p ∈ P, eval p Q = 0) →
        ((unitCircles P).ncard : ℝ) ≤ K * (#P : ℝ) ^ (12 / 7 : ℝ) := by
  obtain ⟨κ, hκ⟩ := h.admissible h'
  exact ⟨κ (6 * D ^ 3), fun Q hQ hD P hP => card_unitCircles_le hκ hQ hD hP⟩

/-- **Covering by many curves.** If all points of `P` outside a set `E` lie on `m ≤ #P` curves of
degree at most `d`, then `P` spans at most `K * m ^ (9 / 7) * n ^ (12 / 7) + 2 * #E * n` unit circles,
where `K` depends only on `d`. -/
theorem card_unitCircles_le_cover_add (h : SolymosiZahl) (h' : RazSharirDeZeeuw) (d : ℕ) :
    ∃ K : ℝ, ∀ (m : ℕ) (Q : Fin m → MvPolynomial (Fin 2) ℝ), (∀ j, Q j ≠ 0 ∧ (Q j).totalDegree ≤ d) →
      ∀ P E : Finset Plane, m ≤ #P → (∀ p ∈ P, p ∈ E ∨ ∃ j, eval p (Q j) = 0) →
        ((unitCircles P).ncard : ℝ)
          ≤ K * (m : ℝ) ^ (9 / 7 : ℝ) * (#P : ℝ) ^ (12 / 7 : ℝ) + 2 * #E * #P := by
  classical
  obtain ⟨κ, hκ⟩ := h.admissible h'
  have hK0 : 0 ≤ 8 * (6 : ℝ) ^ (12 / 7 : ℝ) * κ (6 * (3 * d) ^ 3) :=
    mul_nonneg (by positivity) (hκ.nonneg _)
  refine ⟨8 * (6 : ℝ) ^ (12 / 7 : ℝ) * κ (6 * (3 * d) ^ 3), fun m Q hQ P E hm hP => ?_⟩
  refine unitCircles_bound_real P (by positivity) fun T hT => ?_
  let P₁ := (emb P).filter fun p => p ∉ emb E
  have hsplit : #T ≤ #(T.filter (Spans fun _ => P₁)) + #(T.filter fun c => ¬ Spans (fun _ => P₁) c) :=
    (Finset.card_filter_add_card_filter_not _).ge
  have h1 : (#(T.filter (Spans fun _ => P₁)) : ℝ)
      ≤ 8 * (6 : ℝ) ^ (12 / 7 : ℝ) * κ (6 * (3 * d) ^ 3) * (m : ℝ) ^ (9 / 7 : ℝ) * (#P : ℝ) ^ (12 / 7 : ℝ) := by
    have hcov : ∀ z ∈ P₁, ∃ j, aeval ![z, conj z] (iso (Q j)) = 0 := by
      intro z hz
      obtain ⟨hz, hzE⟩ := Finset.mem_filter.mp hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨j, hj⟩ := (hP p hp).resolve_left fun hE => hzE (Finset.mem_map_of_mem _ hE)
      exact ⟨j, (aeval_iso (Q j) p).trans (by rw [hj, Complex.ofReal_zero])⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have : T.filter (Spans fun _ => P₁) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun c _ ⟨p, _, hc⟩ => ?_
        obtain ⟨j, -⟩ := hcov _ (hc 0).1
        exact j.elim0
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    · have := card_le_cover hκ hm0 hm (G := fun j => iso (Q j)) (fun j => iso_ne_zero (hQ j).1)
        (fun j => (totalDegree_iso _).trans (hQ j).2) (P := P₁)
        (T := T.filter (Spans fun _ => P₁)) ((Finset.card_filter_le _ _).trans (Finset.card_map _).le) hcov
        (fun c hc => (Finset.mem_filter.mp hc).2)
      refine this.trans_eq ?_
      norm_num
      ring
  have h2 : #(T.filter fun c => ¬ Spans (fun _ => P₁) c) ≤ 2 * (#E * #P) := by
    have := card_le_of_pairs (A := emb E) (A' := emb P) (T := T.filter fun c => ¬ Spans (fun _ => P₁) c)
      fun c hc => by
        obtain ⟨hc, hno⟩ := Finset.mem_filter.mp hc
        obtain ⟨p, hp, h⟩ := hT c hc
        have : ∃ i, p i ∈ emb E := by
          by_contra hcon
          push Not at hcon
          exact hno ⟨p, hp, fun i => ⟨Finset.mem_filter.mpr ⟨(h i).1, hcon i⟩, (h i).2⟩⟩
        obtain ⟨i, hi⟩ := this
        obtain ⟨j, hj, -⟩ := exists_third i i
        exact ⟨p i, hi, p j, (h j).1, hp.ne hj.symm, (h i).2, (h j).2⟩
    rwa [Finset.card_map, Finset.card_map] at this
  calc (#T : ℝ) ≤ #(T.filter (Spans fun _ => P₁)) + #(T.filter fun c => ¬ Spans (fun _ => P₁) c) := by
        exact_mod_cast hsplit
    _ ≤ _ := add_le_add h1 (by
        calc (#(T.filter fun c => ¬ Spans (fun _ => P₁) c) : ℝ) ≤ (2 * (#E * #P) : ℕ) := by exact_mod_cast h2
          _ = _ := by push_cast; ring)

/-- **Covering by many curves**, without exceptional points. -/
theorem card_unitCircles_le_cover (h : SolymosiZahl) (h' : RazSharirDeZeeuw) (d : ℕ) :
    ∃ K : ℝ, ∀ (m : ℕ) (Q : Fin m → MvPolynomial (Fin 2) ℝ), (∀ j, Q j ≠ 0 ∧ (Q j).totalDegree ≤ d) →
      ∀ P : Finset Plane, m ≤ #P → (∀ p ∈ P, ∃ j, eval p (Q j) = 0) →
        ((unitCircles P).ncard : ℝ) ≤ K * (m : ℝ) ^ (9 / 7 : ℝ) * (#P : ℝ) ^ (12 / 7 : ℝ) := by
  obtain ⟨K, hK⟩ := card_unitCircles_le_cover_add h h' d
  refine ⟨K, fun m Q hQ P hm hP => ?_⟩
  simpa using hK m Q hQ P ∅ hm fun p hp => Or.inr (hP p hp)

/-- **The little-oh consequence.** Along a family of point sets with `n → ∞`, if all but `o(n)` of the
points are covered by `m = o(n ^ (2 / 9))` curves of degree at most `d`, then the number of unit circles
through at least three of the points is `o(n ^ 2)`. -/
theorem unitCircles_isLittleO (h : SolymosiZahl) (h' : RazSharirDeZeeuw) (d : ℕ) {ι : Type*}
    {l : Filter ι} (P E : ι → Finset Plane) (m : ι → ℕ) (Q : ∀ k, Fin (m k) → MvPolynomial (Fin 2) ℝ)
    (hQ : ∀ k j, Q k j ≠ 0 ∧ (Q k j).totalDegree ≤ d)
    (hcover : ∀ k, ∀ p ∈ P k, p ∈ E k ∨ ∃ j, eval p (Q k j) = 0)
    (hP : Tendsto (fun k => #(P k)) l atTop)
    (hE : (fun k => (#(E k) : ℝ)) =o[l] fun k => (#(P k) : ℝ))
    (hm : (fun k => (m k : ℝ)) =o[l] fun k => (#(P k) : ℝ) ^ (2 / 9 : ℝ)) :
    (fun k => ((unitCircles (P k)).ncard : ℝ)) =o[l] fun k => (#(P k) : ℝ) ^ 2 := by
  obtain ⟨K, hK⟩ := card_unitCircles_le_cover_add h h' d
  have hpos : ∀ᶠ k in l, 1 ≤ #(P k) := hP.eventually_ge_atTop 1
  have hmle : ∀ᶠ k in l, m k ≤ #(P k) := by
    filter_upwards [hm.bound one_pos, hpos] with k h1 h2
    have h3 : (1 : ℝ) ≤ #(P k) := by exact_mod_cast h2
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
    have h4 : (m k : ℝ) ≤ #(P k) := h1.trans (by
      calc (#(P k) : ℝ) ^ (2 / 9 : ℝ) ≤ (#(P k) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
        _ = _ := Real.rpow_one _)
    exact_mod_cast h4
  have h1 : (fun k => K * (m k : ℝ) ^ (9 / 7 : ℝ) * (#(P k) : ℝ) ^ (12 / 7 : ℝ))
      =o[l] fun k => (#(P k) : ℝ) ^ 2 := by
    have h2 := ((hm.rpow (r := 9 / 7) (by norm_num) (Eventually.of_forall fun k => by
      change (0 : ℝ) ≤ (#(P k) : ℝ) ^ (2 / 9 : ℝ); positivity)).const_mul_left K).mul_isBigO
      (isBigO_refl (fun k => (#(P k) : ℝ) ^ (12 / 7 : ℝ)) l)
    refine h2.congr_right fun k => ?_
    have h3 : (0 : ℝ) ≤ #(P k) := Nat.cast_nonneg _
    rw [← Real.rpow_mul h3, ← Real.rpow_add_of_nonneg h3 (by norm_num) (by norm_num), ← Real.rpow_natCast]
    norm_num
  have h2 : (fun k => 2 * (#(E k) : ℝ) * (#(P k) : ℝ)) =o[l] fun k => (#(P k) : ℝ) ^ 2 := by
    refine ((hE.const_mul_left 2).mul_isBigO (isBigO_refl (fun k => (#(P k) : ℝ)) l)).congr_right
      fun k => (pow_two _).symm
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO (h1.add h2)
  filter_upwards [hmle] with k hk
  have h3 := hK (m k) (Q k) (hQ k) (P k) (E k) hk (hcover k)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact h3.trans (le_abs_self _)

end Erdos104UnitCircles
