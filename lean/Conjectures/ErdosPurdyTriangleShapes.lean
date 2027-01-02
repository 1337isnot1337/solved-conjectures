import Conjectures.ErdosPurdyTriangleShapes.EquiEquality
import Conjectures.ErdosPurdyTriangleShapes.SixTable
import Conjectures.ErdosPurdyTriangleShapes.Unique

/-!
# The largest families of congruent or similar triangles in even dimensions

Fix `d = 2 r ≥ 6` and let `n` be large.  The main theorem
`eventual_maxima_in_even_dimensions` gives the largest number of pairwise congruent and the largest
number of pairwise similar triangles on `n` points of `d`-space and tells which shapes reach them.
Equilateral triangles are the only optimal ones, except for similarity in dimension six when
`n = 12 k ± j` with `1 ≤ j ≤ 3` and `k` composite.

The remaining theorems describe the optimal point sets.  All of them lie on circles with a common
center in perpendicular planes (`extremizers_on_circles`).  The equilateral ones are listed in
`congruent_equilateral_equality` and `similar_equilateral_equality`.  The exceptional shapes and
point sets are listed and counted in `exceptional_cases`, and `exceptional_shapes_unbounded` shows
that their number is unbounded.
-/

namespace ErdosPurdyTriangleShapes

open Finset Filter
open scoped Classical Real

/-- `v` is the largest count over all targets and all point sets.  The targets reaching it are all
equilateral or all nonequilateral, as `equilateralAtTop` holds or fails. -/
def IsClassMaximum (d n : ℕ) (scales : Set ℝ) (v : ℤ) (equilateralAtTop : Prop) : Prop :=
  (∃ a b c : ℝ, v ∈ classCounts d n scales a b c) ∧
  ∀ a b c : ℝ, ∀ w ∈ classCounts d n scales a b c, w ≤ v ∧ (w = v → (a = c ↔ equilateralAtTop))

/-- The values of a score over the partitions of `n` into `r` parts. -/
def partitionScores (r n : ℕ) (score : (Fin r → ℕ) → ℕ) : Set ℤ :=
  {v | ∃ u : Fin r → ℕ, (∑ i, u i) = n ∧ (score u : ℤ) = v}

/-- The value of `S_6(n)` in the exceptional cases, for `n = 12 k + σ j`. -/
def exceptionalScore (k j : ℕ) (σ : ℤ) : ℤ :=
  let m : ℤ := 4 * (k : ℤ)
  let h : ℤ := σ * (j : ℤ)
  m ^ 3 + (6 + h) * m ^ 2 + 4 * h * m + (if j = 3 then 4 - 2 * σ else 0) -
    16 * (Nat.minFac k : ℤ)

lemma exceptionalScore_eq {k j : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    exceptionalScore k j σ = excScore k (σ * j) := by
  unfold exceptionalScore excScore base tt3
  have : (if j = 3 then 4 - 2 * σ else 0) =
      if σ * (j : ℤ) = 3 then 2 else if σ * (j : ℤ) = -3 then 6 else 0 := by
    rcases hσ with rfl | rfl <;> split_ifs <;> omega
  simp only [this]

/-- The balanced sizes maximize both scores over the partitions of `n`. -/
theorem scores_greatest {r : ℕ} (hr : 3 ≤ r) {n : ℕ} (hn : max 10000 (100 * r) ≤ n) :
    IsGreatest (partitionScores r n (rigidScore n)) (rigidScore n (balanced r n)) ∧
      IsGreatest (partitionScores r n (regularScore n)) (regularScore n (balanced r n)) := by
  have hs := balanced_sum hr hn
  refine ⟨⟨⟨_, hs, rfl⟩, ?_⟩, ⟨⟨_, hs, rfl⟩, ?_⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; exact Nat.cast_le.2 (scores_le hr hn hu).1
  · rintro _ ⟨u, hu, rfl⟩; exact Nat.cast_le.2 (scores_le hr hn hu).2

/-- The largest number of congruent triangles, reached by equilateral triangles only. -/
theorem congruence_maximum {r : ℕ} (hr : 3 ≤ r) : ∀ᶠ n : ℕ in atTop,
    IsClassMaximum (2 * r) n {1} (rigidScore n (balanced r n)) True := by
  obtain ⟨N, hN⟩ := congruence_upper (E := Site (2 * r)) hr (by simp)
  refine eventually_atTop.2 ⟨max N (max 10000 (100 * r)), fun n hn => ⟨⟨1, 1, 1,
    (balanced_attained hr (le_of_max_le_right hn)).1⟩, fun a b c w hw => ?_⟩⟩
  obtain ⟨τ, hL, rfl, rfl, rfl, S, rfl, rfl⟩ := (mem_classCounts one_pos').1 hw
  obtain ⟨h1, h2⟩ := hN τ S (le_of_max_le_left hn) hL
  refine ⟨Nat.cast_le.2 h1, fun h => iff_true_intro (τ.equi_iff_eq.1 (h2 (Nat.cast_injective h)))⟩

/-- The similarity maximum in dimensions at least eight, reached by equilateral triangles only. -/
theorem similarity_maximum_four {r : ℕ} (hr : 4 ≤ r) : ∀ᶠ n : ℕ in atTop,
    IsClassMaximum (2 * r) n (Set.Ioi 0) (regularScore n (balanced r n)) True := by
  obtain ⟨N, hN⟩ := similarity_upper_four (E := Site (2 * r)) hr (by simp)
  refine eventually_atTop.2 ⟨max N (max 10000 (100 * r)), fun n hn => ⟨⟨1, 1, 1,
    (balanced_attained (by omega) (le_of_max_le_right hn)).2⟩, fun a b c w hw => ?_⟩⟩
  obtain ⟨τ, hL, rfl, rfl, rfl, S, rfl, rfl⟩ := (mem_classCounts ioi_pos).1 hw
  obtain ⟨h1, h2⟩ := hN τ S (le_of_max_le_left hn) hL
  refine ⟨Nat.cast_le.2 h1, fun h => iff_true_intro (τ.equi_iff_eq.1 (h2 (Nat.cast_injective h)))⟩

/-- The largest number of equilateral triangles of arbitrary sizes. -/
theorem equilateral_maximum {r : ℕ} (hr : 3 ≤ r) : ∀ᶠ n : ℕ in atTop,
    IsGreatest (classCounts (2 * r) n (Set.Ioi 0) 1 1 1) (regularScore n (balanced r n)) := by
  have key : ∃ N : ℕ, ∀ n ≥ N, ∀ τ : Target, τ.L = Set.Ioi 0 → τ.Equi →
      ∀ S : Finset (Site (2 * r)), #S = n → τ.N S ≤ regularScore n (balanced r n) := by
    rcases hr.eq_or_lt with rfl | hr4
    · obtain ⟨N, hN⟩ := similarity_three
      refine ⟨N, fun n hn τ hL he S hS => ?_⟩
      obtain ⟨k, J, hk, hJ1, hJ2⟩ := exists_kJ_nat n
      exact (hN n hn k J hk hJ1 hJ2 τ hL S hS).1 he
    · obtain ⟨N, hN⟩ := similarity_upper_four (E := Site (2 * r)) hr4 (by simp)
      exact ⟨N, fun n hn τ hL _ S hS => hS ▸ (hN τ S (hS ▸ hn) hL).1⟩
  obtain ⟨N, hN⟩ := key
  refine eventually_atTop.2 ⟨max N (max 10000 (100 * r)), fun n hn =>
    ⟨(balanced_attained hr (le_of_max_le_right hn)).2, fun w hw => ?_⟩⟩
  obtain ⟨τ, hL, a1, a2, a3, S, hS, rfl⟩ := (mem_classCounts ioi_pos).1 hw
  exact Nat.cast_le.2 (hN n (le_of_max_le_left hn) τ hL (τ.equi_iff_eq.2 (a1.trans a3.symm)) S hS)

/-- The similarity maximum in dimension six, for `n = 12 k + J`. -/
theorem similarity_maximum_three : ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J →
    -6 ≤ J → J ≤ 6 →
      (Exc k J → (regularScore n (balanced 3 n) : ℤ) < excScore k J ∧
        IsClassMaximum (2 * 3) n (Set.Ioi 0) (excScore k J) False) ∧
      (¬ Exc k J → IsClassMaximum (2 * 3) n (Set.Ioi 0) (regularScore n (balanced 3 n)) True) := by
  obtain ⟨N, hN⟩ := similarity_three
  refine eventually_atTop.2 ⟨max N 100000, fun n hn k J hk hJ1 hJ2 => ?_⟩
  have hn2 := le_of_max_le_right hn
  have key := hN n (le_of_max_le_left hn) k J hk hJ1 hJ2
  refine ⟨fun he => ?_, fun he => ⟨⟨1, 1, 1, (balanced_attained le_rfl (by omega)).2⟩,
    fun a b c w hw => ?_⟩⟩
  · have hlt := regular_lt_exc hk he hn2
    refine ⟨hlt, ?_, fun a b c w hw => ?_⟩
    · have hp := he.minFac.1
      have ha := angs_one hp
      obtain ⟨τ, hL, hτ⟩ := exists_shape (by have := ha.lo; linarith) ha.hi
      obtain ⟨S, h1, h2⟩ := exists_exc hk he (by omega) ha (angP_finite hp.pos)
        (lev_card_angP hp.pos (Nat.coprime_one_right _)) hL hτ
      refine ⟨τ.a, τ.b, τ.c, (mem_classCounts ioi_pos).2 ⟨τ, hL, rfl, rfl, rfl, S, h1, ?_⟩⟩
      refine le_antisymm ?_ h2
      obtain ⟨b1, b2⟩ := key τ hL S h1
      by_cases hE : τ.Equi
      · exact (Nat.cast_le.2 (b1 hE)).trans hlt.le
      · rcases b2 hE with h | h
        · exact (Nat.cast_le.2 h.le).trans hlt.le
        · exact h.2
    · obtain ⟨τ, hL, rfl, rfl, rfl, S, hS, rfl⟩ := (mem_classCounts ioi_pos).1 hw
      obtain ⟨b1, b2⟩ := key τ hL S hS
      by_cases hE : τ.Equi
      · have h3 : (τ.N S : ℤ) < excScore k J := (Nat.cast_le.2 (b1 hE)).trans_lt hlt
        exact ⟨h3.le, fun h => absurd h h3.ne⟩
      · refine ⟨?_, fun _ => iff_false_intro fun h => hE (τ.equi_iff_eq.2 h)⟩
        rcases b2 hE with h | h
        · exact (Nat.cast_le.2 h.le).trans hlt.le
        · exact h.2
  · obtain ⟨τ, hL, rfl, rfl, rfl, S, hS, rfl⟩ := (mem_classCounts ioi_pos).1 hw
    obtain ⟨b1, b2⟩ := key τ hL S hS
    by_cases hE : τ.Equi
    · exact ⟨Nat.cast_le.2 (b1 hE), fun _ => iff_true_intro (τ.equi_iff_eq.1 hE)⟩
    · rcases b2 hE with h | h
      · exact ⟨Nat.cast_le.2 h.le, fun h' => absurd (Nat.cast_injective h') h.ne⟩
      · exact absurd h.1 he

lemma rigid_lt_regular {r : ℕ} (hr : 3 ≤ r) {n : ℕ} (hn : max 10000 (100 * r) ≤ n) :
    rigidScore n (balanced r n) < regularScore n (balanced r n) := by
  have hs := balanced_sum hr hn
  have h1 : ∃ i, 12 ≤ balanced r n i := by
    by_contra hno
    push Not at hno
    have h2 : ∑ i, balanced r n i ≤ ∑ _i : Fin r, 12 := sum_le_sum fun i _ => (hno i).le
    rw [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have := le_of_max_le_right hn
    omega
  obtain ⟨i, hi⟩ := h1
  have h3 : 0 < internalEquilaterals (balanced r n i) := by unfold internalEquilaterals; omega
  have h4 : 0 < ∑ i, internalEquilaterals (balanced r n i) :=
    h3.trans_le (single_le_sum (f := fun i => internalEquilaterals (balanced r n i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  unfold regularScore
  omega

/-- The two maxima.  `C` is the congruence maximum, `A` the equilateral similarity maximum and `S` the
similarity maximum.  The formulas for `C` and `A` are maxima over the partitions of `n` into `r`
parts, reached at the balanced sizes.  Only equilateral triangles reach `C`, and only they reach `S`
when `S = A`; when `S ≠ A` no equilateral triangle reaches `S`.  The last clause lists the exceptions
in dimension six with their value. -/
theorem eventual_maxima_in_even_dimensions : ∀ r : ℕ, 3 ≤ r → ∀ᶠ n : ℕ in atTop, ∃ C A S : ℤ,
    IsGreatest (partitionScores r n (rigidScore n)) C ∧
    IsGreatest (partitionScores r n (regularScore n)) A ∧
    C = rigidScore n (balanced r n) ∧ A = regularScore n (balanced r n) ∧
    IsClassMaximum (2 * r) n {1} C True ∧
    IsGreatest (classCounts (2 * r) n (Set.Ioi 0) 1 1 1) A ∧
    IsClassMaximum (2 * r) n (Set.Ioi 0) S (S = A) ∧ C < S ∧ (4 ≤ r → S = A) ∧
    (r = 3 → ∀ k j : ℕ, ∀ σ : ℤ, j ≤ 6 → (σ = 1 ∨ σ = -1) →
      (n : ℤ) = 12 * (k : ℤ) + σ * (j : ℤ) →
      let wins := 1 ≤ j ∧ j ≤ 3 ∧ 1 < k ∧ ¬ Nat.Prime k
      (A < S ↔ wins) ∧ (wins → S = exceptionalScore k j σ) ∧ (¬ wins → S = A)) := by
  intro r hr
  rcases hr.eq_or_lt with rfl | hr4
  · filter_upwards [congruence_maximum le_rfl, similarity_maximum_three,
      equilateral_maximum le_rfl, eventually_ge_atTop 10000] with n hC hS hE hn
    have hn' : max 10000 (100 * 3) ≤ n := by omega
    obtain ⟨g1, g2⟩ := scores_greatest le_rfl hn'
    have hlt : (rigidScore n (balanced 3 n) : ℤ) < regularScore n (balanced 3 n) :=
      Nat.cast_lt.2 (rigid_lt_regular le_rfl hn')
    obtain ⟨k, J, hk, hJ1, hJ2⟩ := exists_kJ_nat n
    obtain ⟨s1, s2⟩ := hS k J hk hJ1 hJ2
    -- the wins of a representation
    have hw : ∀ k' j : ℕ, ∀ σ : ℤ, j ≤ 6 → (σ = 1 ∨ σ = -1) →
        (n : ℤ) = 12 * (k' : ℤ) + σ * (j : ℤ) →
        ((1 ≤ j ∧ j ≤ 3 ∧ 1 < k' ∧ ¬ Nat.Prime k') ↔ Exc k J) ∧
          (Exc k J → exceptionalScore k' j σ = excScore k J) := by
      intro k' j σ hj hσ hrep
      have e1 : Exc k' (σ * j) ↔ (1 ≤ j ∧ j ≤ 3 ∧ 1 < k' ∧ ¬ Nat.Prime k') := by
        unfold Exc
        rcases hσ with rfl | rfl <;>
          exact ⟨fun h => ⟨by omega, by omega, h.2.2.2⟩,
            fun h => ⟨by omega, by omega, by omega, h.2.2⟩⟩
      have hb : -6 ≤ σ * (j : ℤ) ∧ σ * (j : ℤ) ≤ 6 := by rcases hσ with rfl | rfl <;> omega
      have e2 : Exc k J → k' = k ∧ σ * (j : ℤ) = J := fun h =>
        rep_unique hrep hk hb ⟨h.2.1, h.2.2.1⟩
      have e3 : Exc k' (σ * j) → k = k' ∧ J = σ * (j : ℤ) := fun h =>
        rep_unique hk hrep ⟨hJ1, hJ2⟩ ⟨h.2.1, h.2.2.1⟩
      refine ⟨e1.symm.trans ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
      · obtain ⟨rfl, h5⟩ := e3 h; rw [h5]; exact h
      · obtain ⟨rfl, h5⟩ := e2 h; rw [h5]; exact h
      · obtain ⟨rfl, h5⟩ := e2 h; rw [exceptionalScore_eq hσ, h5]
    by_cases he : Exc k J
    · obtain ⟨h1, h2⟩ := s1 he
      refine ⟨_, _, excScore k J, g1, g2, rfl, rfl, hC, hE, ?_, hlt.trans h1,
        fun h => absurd h (by norm_num), fun _ k' j σ hj hσ hrep => ?_⟩
      · rwa [eq_false h1.ne']
      · obtain ⟨w1, w2⟩ := hw k' j σ hj hσ hrep
        exact ⟨⟨fun _ => w1.2 he, fun _ => h1⟩, fun _ => (w2 he).symm, fun h => absurd (w1.2 he) h⟩
    · refine ⟨_, _, regularScore n (balanced 3 n), g1, g2, rfl, rfl, hC, hE, ?_, hlt,
        fun _ => rfl, fun _ k' j σ hj hσ hrep => ?_⟩
      · rw [eq_self_iff_true]; exact s2 he
      · obtain ⟨w1, -⟩ := hw k' j σ hj hσ hrep
        exact ⟨⟨fun h => absurd h (lt_irrefl _), fun h => absurd (w1.1 h) he⟩,
          fun h => absurd (w1.1 h) he, fun _ => rfl⟩
  · filter_upwards [congruence_maximum hr, similarity_maximum_four hr4, equilateral_maximum hr,
      eventually_ge_atTop (max 10000 (100 * r))] with n hC hS hE hn
    obtain ⟨g1, g2⟩ := scores_greatest hr hn
    refine ⟨_, _, regularScore n (balanced r n), g1, g2, rfl, rfl, hC, hE, ?_,
      Nat.cast_lt.2 (rigid_lt_regular hr hn), fun _ => rfl, fun h => absurd h (by omega)⟩
    rw [eq_self_iff_true]; exact hS

/-! ### The balanced sizes -/

/-- For `n = 2 r b + 2 c + e` there are `r - c - e` sizes `2 b`, `e` sizes `2 b + 1` and `c` sizes
`2 b + 2`. -/
theorem balanced_entries {r n b c e : ℕ} (hc : c < r) (he : e ≤ 1)
    (hn : n = 2 * r * b + 2 * c + e) :
    #{i | balanced r n i = 2 * b} = r - c - e ∧ #{i | balanced r n i = 2 * b + 1} = e ∧
      #{i | balanced r n i = 2 * b + 2} = c := by
  have h1 : n / (2 * r) = b := by
    rw [hn]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · nlinarith
    · nlinarith
  have h2 : n / 2 = r * b + c := by
    have : n = 2 * (r * b + c) + e := by rw [hn]; ring
    omega
  have h3 : n / 2 % r = c := by
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have h4 : n % 2 = e := by
    have : n = 2 * (r * b + c) + e := by rw [hn]; ring
    omega
  have h5 : ∀ i : Fin r, balanced r n i =
      2 * b + if (i : ℕ) < c then 2 else if (i : ℕ) < c + e then 1 else 0 := fun i => by
    unfold balanced; rw [h1, h3, h4]
  have cnt : ∀ u v : ℕ, v ≤ r → #{i : Fin r | u ≤ (i : ℕ) ∧ (i : ℕ) < v} = v - u := by
    intro u v hv
    rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩
  have e1 := cnt (c + e) r le_rfl
  have e2 := cnt c (c + e) (by omega)
  have e3 := cnt 0 c hc.le
  refine ⟨?_, ?_, ?_⟩
  · rw [show r - c - e = r - (c + e) by omega, ← e1]
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [h5]; have := i.2; split_ifs <;> omega
  · rw [show e = c + e - c by omega, ← e2]
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [h5]; split_ifs <;> omega
  · rw [show c = c - 0 by omega, ← e3]
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [h5]; split_ifs <;> omega

/-! ### All extremal sets lie on orthogonal circles -/

/-- The points lie on `r` circles with one center in mutually perpendicular planes. -/
def OnPerpendicularCircles (r : ℕ) {d : ℕ} (S : Finset (Site d)) : Prop :=
  ∃ (o : Site d) (P : Fin r → Submodule ℝ (Site d)) (ρ : Fin r → ℝ),
    (∀ i, Module.finrank ℝ (P i) = 2) ∧ (∀ i j, i ≠ j → P i ⟂ P j) ∧ (∀ i, 0 < ρ i) ∧
      ∀ x ∈ S, ∃ i, x - o ∈ P i ∧ dist x o = ρ i

lemma mem_conf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {o : E} {ρ : Fin r → ℝ} {F : Fin r → Finset Real.Angle} {x : E}
    (hx : x ∈ conf φ o ρ F) : ∃ i, x ∈ arc (φ i) o (ρ i) (F i) := by
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
  exact ⟨i, hi⟩

lemma Circles.onPerpendicular {r d : ℕ} {P : Fin r → Submodule ℝ (Site d)}
    {φ : Fin r → ℂ →ₗᵢ[ℝ] Site d} {ρ : Fin r → ℝ} (h : Circles P φ ρ) (o : Site d)
    (F : Fin r → Finset Real.Angle) : OnPerpendicularCircles r (conf φ o ρ F) := by
  refine ⟨o, P, ρ, h.frame.two, h.frame.ortho, h.pos, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_conf hx
  exact ⟨i, (h.mem_arc hi).1, by rw [dist_eq_norm]; exact (h.mem_arc hi).2⟩

/-- Every set reaching a class maximum lies on orthogonal circles with a common center. -/
theorem extremizers_on_circles {r : ℕ} (hr : 3 ≤ r) : ∀ᶠ n : ℕ in atTop,
    ∀ scales ∈ ({{1}, Set.Ioi 0} : Set (Set ℝ)), ∀ (v : ℤ) (p : Prop),
      IsClassMaximum (2 * r) n scales v p → ∀ a b c : ℝ, 0 < a → a ≤ b → b ≤ c → c < a + b →
        ∀ S : Finset (Site (2 * r)), #S = n → (triangleCount S scales a b c : ℤ) = v →
          OnPerpendicularCircles r S := by
  have hstr : ∃ N : ℕ, ∀ (τ : Target) (S : Finset (Site (2 * r))), N ≤ #S → τ.Ext S →
      High r τ S → OnPerpendicularCircles r S := by
    rcases hr.eq_or_lt with h | h
    · subst h
      obtain ⟨N, hN⟩ := structure_three (E := Site (2 * 3)) (by simp)
      refine ⟨N, fun τ S h1 h2 h3 => ?_⟩
      rcases hN τ S h1 h2 h3 with ⟨-, ω, ⟨P, φ, o, F, hc, hS, -⟩, -⟩ |
        ⟨-, -, P, φ, o, ρ, ρ', F, hU⟩
      · rw [hS]; exact hc.onPerpendicular o F
      · rw [hU.eq]; exact hU.circ.onPerpendicular o F
    · obtain ⟨N, hN⟩ := structure_four (E := Site (2 * r)) h (by simp)
      refine ⟨N, fun τ S h1 h2 h3 => ?_⟩
      obtain ⟨-, ω, ⟨P, φ, o, F, hc, hS, -⟩, -⟩ := hN τ S h1 h2 h3
      rw [hS]; exact hc.onPerpendicular o F
  obtain ⟨N, hN⟩ := hstr
  refine eventually_atTop.2 ⟨max N (max 10000 (100 * r)),
    fun n hn scales hsc v p hv a b c ha hab hbc htri S hS hval => ?_⟩
  have hn2 := le_of_max_le_right hn
  have hpos : ∀ t ∈ scales, 0 < t := by
    rcases hsc with rfl | hsc
    · exact one_pos'
    · rw [Set.mem_singleton_iff.1 hsc]; exact ioi_pos
  let τ : Target := ⟨scales, a, b, c, ha, hab, hbc, htri, hpos⟩
  have hval' : (τ.N S : ℤ) = v := by rw [← hval]; exact_mod_cast (τ.triangleCount_eq S).symm
  have hbal := balanced_attained hr hn2
  have hlow : (rigidScore n (balanced r n) : ℤ) ≤ v := by
    rcases hsc with rfl | hsc
    · exact (hv.2 1 1 1 _ hbal.1).1
    · rw [Set.mem_singleton_iff.1 hsc] at hv
      exact (Nat.cast_le.2 (rigid_le_regular n _)).trans (hv.2 1 1 1 _ hbal.2).1
  refine hN τ S (hS ▸ le_of_max_le_left hn) (fun S' hS' => ?_) fun u hu => ?_
  · have h1 := (hv.2 a b c (τ.N S') ((mem_classCounts hpos).2
      ⟨τ, rfl, rfl, rfl, rfl, S', hS'.trans hS, rfl⟩)).1
    rw [← hval'] at h1
    exact_mod_cast h1
  · rw [hS] at hu ⊢
    have h1 := (scores_le hr hn2 hu).1
    have h2 : (rigidScore n u : ℤ) ≤ τ.N S := by
      rw [hval']; exact (Nat.cast_le.2 h1).trans hlow
    exact_mod_cast h2

/-! ### The exceptional shapes and point sets -/

/-- In the exceptional cases the optimal squared sides are, up to scale, `2, 1 + t, 1 + t` for the
listed angles `2 π i / (4 p)`, and there are `⌊(2 p / π) arccos (-1/3)⌋ - 1` shapes.  Two optimal
point sets are similar exactly when their shapes agree, so there are as many optimal point sets up
to similarity. -/
theorem exceptional_cases : ∀ᶠ n : ℕ in atTop, ∀ k j : ℕ, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    (n : ℤ) = 12 * (k : ℤ) + σ * (j : ℤ) → 1 ≤ j → j ≤ 3 → 1 < k → ¬ k.Prime →
    (∀ a b c : ℝ, exceptionalScore k j σ ∈ classCounts (2 * 3) n (Set.Ioi 0) a b c ↔
      ∃ i : ℕ, 1 ≤ i ∧ (i : ℝ) < 2 * k.minFac / π * Real.arccos (-1 / 3) ∧ i ≠ k.minFac ∧
        IsoscelesShape ((1 + Real.cos (2 * π * i / (4 * k.minFac))) /
          (1 - Real.cos (2 * π * i / (4 * k.minFac)))) a b c) ∧
    {q : ℝ × ℝ | ∃ a b c : ℝ, exceptionalScore k j σ ∈ classCounts (2 * 3) n (Set.Ioi 0) a b c ∧
      q = (b / a, c / a)}.ncard = ⌊2 * k.minFac / π * Real.arccos (-1 / 3)⌋₊ - 1 ∧
    (∀ a b c a' b' c' : ℝ, 0 < a → a ≤ b → b ≤ c → c < a + b →
      0 < a' → a' ≤ b' → b' ≤ c' → c' < a' + b' →
      ∀ S S' : Finset (Site (2 * 3)), #S = n → #S' = n →
        (triangleCount S (Set.Ioi 0) a b c : ℤ) = exceptionalScore k j σ →
        (triangleCount S' (Set.Ioi 0) a' b' c' : ℤ) = exceptionalScore k j σ →
        (SimilarSets S S' ↔ (b / a, c / a) = (b' / a', c' / a'))) ∧
    {q : Quotient (simSetoid (Site (2 * 3))) | ∃ S : Finset (Site (2 * 3)), #S = n ∧
      q = Quotient.mk _ S ∧ ∃ a b c : ℝ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
        (triangleCount S (Set.Ioi 0) a b c : ℤ) = exceptionalScore k j σ}.ncard =
      ⌊2 * k.minFac / π * Real.arccos (-1 / 3)⌋₊ - 1 := by
  obtain ⟨N1, h1⟩ := exc_shapes
  obtain ⟨N2, h2⟩ := exc_shape_count
  obtain ⟨N3, h3⟩ := exc_similar_iff
  obtain ⟨N4, h4⟩ := exc_class_count
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop N3,
    eventually_ge_atTop N4] with n n1 n2 n3 n4 k j σ hσ hn hj1 hj3 hk hkp
  have he : Exc k (σ * j) := ⟨by rcases hσ with rfl | rfl <;> omega,
    by rcases hσ with rfl | rfl <;> omega, by rcases hσ with rfl | rfl <;> omega, hk, hkp⟩
  rw [exceptionalScore_eq hσ]
  refine ⟨fun a b c => ?_, h2 n n2 k _ hn he, ?_, ?_⟩
  · rw [h1 n n1 k _ hn he]
    exact ⟨fun ⟨i, ⟨a1, a2, a3⟩, h⟩ => ⟨i, a1, a2, a3, h⟩,
      fun ⟨i, a1, a2, a3, h⟩ => ⟨i, ⟨a1, a2, a3⟩, h⟩⟩
  · intro a b c a' b' c' ha hab hbc ht ha' hab' hbc' ht' S S' hS hS' hv hv'
    let τ : Target := ⟨Set.Ioi 0, a, b, c, ha, hab, hbc, ht, ioi_pos⟩
    let τ' : Target := ⟨Set.Ioi 0, a', b', c', ha', hab', hbc', ht', ioi_pos⟩
    exact h3 n n3 k _ hn he τ τ' rfl rfl S S' hS hS' (by rw [← τ.triangleCount_eq]; exact hv)
      (by rw [← τ'.triangleCount_eq]; exact hv')
  · refine Eq.trans ?_ (h4 n n4 k _ hn he)
    congr 1
    ext q
    refine exists_congr fun S => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨a, b, c, ha, hab, hbc, ht, hv⟩
      exact ⟨⟨Set.Ioi 0, a, b, c, ha, hab, hbc, ht, ioi_pos⟩, rfl, by
        rw [← Target.triangleCount_eq]; exact hv⟩
    · rintro ⟨τ, hL, hv⟩
      exact ⟨τ.a, τ.b, τ.c, τ.pos, τ.hab, τ.hbc, τ.tri, by
        rw [← hL, τ.triangleCount_eq]; exact hv⟩

/-- The number of optimal shapes is unbounded. -/
theorem exceptional_shapes_unbounded (M : ℕ) : ∃ᶠ n : ℕ in atTop, ∃ v : ℤ,
    IsClassMaximum (2 * 3) n (Set.Ioi 0) v False ∧
      M ≤ {q : ℝ × ℝ | ∃ a b c : ℝ, v ∈ classCounts (2 * 3) n (Set.Ioi 0) a b c ∧
        q = (b / a, c / a)}.ncard := by
  obtain ⟨N1, h1⟩ := exc_shape_count
  obtain ⟨N2, h2⟩ := eventually_atTop.1 similarity_maximum_three
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (N + N1 + N2 + M + 1)
  have hsq : p ≤ p * p := Nat.le_mul_self p
  have hmin : (p * p).minFac = p := by rw [← sq, hpp.pow_minFac two_ne_zero]
  have hk : ((12 * (p * p) + 1 : ℕ) : ℤ) = 12 * ((p * p : ℕ) : ℤ) + 1 := by push_cast; ring
  have he : Exc (p * p) 1 := ⟨by norm_num, by norm_num, by norm_num, by
    have := hpp.two_le; omega, Nat.not_prime_mul hpp.ne_one hpp.ne_one⟩
  refine ⟨12 * (p * p) + 1, by omega, excScore (p * p) 1,
    ((h2 _ (by omega) _ _ hk (by norm_num) (by norm_num)).1 he).2, ?_⟩
  rw [h1 _ (by omega) _ _ hk he, hmin]
  exact le_trans (by omega) (le_shape_count hpp.pos)

/-! ### The equilateral equality cases -/

/-- All optimal sets of congruent equilateral triangles with side `a`. -/
theorem congruent_equilateral_equality {r : ℕ} (hr : 3 ≤ r) : ∀ᶠ n : ℕ in atTop,
    ∀ a : ℝ, 0 < a → ∀ S : Finset (Site (2 * r)), #S = n →
      (triangleCount S {1} a a a = rigidScore n (balanced r n) ↔
        ∃ (P : Fin r → Submodule ℝ (Site (2 * r))) (φ : Fin r → ℂ →ₗᵢ[ℝ] Site (2 * r))
          (o : Site (2 * r)) (ω : ℝ) (F : Fin r → Finset Real.Angle),
          Circles P φ (fun _ => ω) ∧ S = conf φ o (fun _ => ω) F ∧ a ^ 2 = 2 * ω ^ 2 ∧
          (∃ e : Equiv.Perm (Fin r), (fun i => #(F i)) = balanced r n ∘ e) ∧
          ∀ i, OneRun qt (F i)) := by
  obtain ⟨N, hN⟩ := rigid_equality (E := Site (2 * r)) hr (by simp)
  refine eventually_atTop.2 ⟨N, fun n hn a ha S hS => ?_⟩
  subst hS
  let τ : Target := ⟨{1}, a, a, a, ha, le_rfl, le_rfl, by linarith, one_pos'⟩
  rw [← hN τ S hn rfl ⟨rfl, rfl⟩, ← τ.triangleCount_eq]

/-- All optimal sets of similar equilateral triangles. -/
theorem similar_equilateral_equality {r : ℕ} (hr : 3 ≤ r) : ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (Site (2 * r)), #S = n →
      (triangleCount S (Set.Ioi 0) 1 1 1 = regularScore n (balanced r n) ↔
        ∃ (P : Fin r → Submodule ℝ (Site (2 * r))) (φ : Fin r → ℂ →ₗᵢ[ℝ] Site (2 * r))
          (o : Site (2 * r)) (ω : ℝ) (F : Fin r → Finset Real.Angle),
          Circles P φ (fun _ => ω) ∧ S = conf φ o (fun _ => ω) F ∧
          (∃ e : Equiv.Perm (Fin r), (fun i => #(F i)) = balanced r n ∘ e) ∧
          ∀ i, OneRun qt (F i) ∧
            #(twelves qt tt (F i)) = 12 * (#(squares qt (F i)) / 12) ∧
            (#(squares qt (F i)) % 12 = 8 →
              ∀ x ∈ F i \ squares qt (F i), x + tt ∈ F i ∧ x - tt ∈ F i)) := by
  obtain ⟨N, hN⟩ := regular_equality (E := Site (2 * r)) hr (by simp)
  refine eventually_atTop.2 ⟨N, fun n hn S hS => ?_⟩
  subst hS
  let τ : Target := unitT (Set.Ioi 0) ioi_pos
  rw [← hN τ S hn rfl ⟨rfl, rfl⟩, ← τ.triangleCount_eq]
  rfl

end ErdosPurdyTriangleShapes
