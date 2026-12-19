import Conjectures.DaviesKangOccupancy.SqGraph
import Mathlib.Algebra.BigOperators.Field

/-!
# Davies–Kang occupancy: comparison of squares on a bipartite graph (`SQUARES.md`)

The assembly of sections 1–4 of `SQUARES.md`: the local estimate (`local_bound`) at every
vertex of the second part, the correlation bound (`sec1`), the entropy bound
(`entropy_general`) and the scalar lemma (`scalar_estimate`).
-/

open Finset Real
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V]

/-- **Comparison of squares** (`SQUARES.md`). -/
theorem squares_comparison (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 < x v) (U : Finset V)
    (hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U))
    (hord : ∀ i j, G.Adj i j → i ∈ U → vac G x j < vac G x i) :
    ∑ v, x v * (1 / (1 + sN G x v)) ^ 2 ≤ ∑ v, x v * vac G x v ^ 2 := by
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  have ha : ∀ v, 0 < vac G x v := vac_pos G hx0
  have ha1 : ∀ v, (1 + x v) * vac G x v ≤ 1 := one_add_mul_vac_le G hx0
  have hZ : 0 < Z G x := Z_pos hx0
  have hRpos : ∀ i ∈ U, (nbo G i).Nonempty → 0 < vac G x i * (1 + sN G x i) - 1 := by
    intro i hi hne
    obtain ⟨m, hm0, hsum, -⟩ := sec1 hU hx hord hi
    have : 0 < ∑ j ∈ univ.filter (G.Adj i), x j * (vac G x i - vac G x j) := by
      apply sum_pos
      · intro j hj
        exact mul_pos (hx j) (sub_pos.2 (hord i j (mem_filter.1 hj).2 hi))
      · exact hne
    linarith
  -- the scalar constants
  have hconst : ∀ i, ∃ C D F : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ F ∧
      (¬ (i ∈ U ∧ (nbo G i).Nonempty) → D = 0) ∧
      (i ∈ U → (nbo G i).Nonempty →
        C * (vac G x i * (1 + sN G x i) - 1) + D * (1 + log (1 / vac G x i) - x i * vac G x i / 2) ≤
          1 - 1 / (1 + (vac G x i * (1 + sN G x i) - 1)) ^ 2 ∧ 2 * F ≤ C ∧
        ∀ y d : ℝ, 0 < y → 0 < d → d < 1 → (1 + y) * d ≤ (1 / vac G x i) →
          y * (1 - d) / (1 / vac G x i) * (1 / (1 + (1 - d) * (1 + y) / (1 / vac G x i)) ^ 2 +
              d / (1 + (1 - d) * (1 + y) / (1 / vac G x i)))
            ≤ C * (y * (1 - d) / (1 / vac G x i)) + D * log (1 + y) +
              F * (y * d / (1 / vac G x i)) * max 0 (1 - (1 + y) / (1 / vac G x i) - x i * vac G x i)) := by
    intro i
    by_cases hg : i ∈ U ∧ (nbo G i).Nonempty
    · have hai := ha i
      have h1 := ha1 i
      have hz : 1 ≤ (1 / vac G x i) := by rw [le_div_iff₀ hai]; nlinarith [hx0 i]
      have hp1 : x i * vac G x i ≤ 1 - 1 / (1 / vac G x i) := by rw [one_div_one_div]; linarith
      obtain ⟨C, D, F, hC, hD, hF, h1', h2', h3'⟩ :=
        scalar_estimate hz (mul_nonneg (hx0 i) hai.le) hp1 (hRpos i hg.1 hg.2)
      exact ⟨C, D, F, hC, hD, hF, fun h => absurd hg h, fun _ _ => ⟨h1', h2', h3'⟩⟩
    · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose C D F hC hD hF hD0 hCDF using hconst
  have hb : ∀ i, 0 ≤ vac G x i * D i := fun i => mul_nonneg (ha i).le (hD i)
  -- the local estimate at each vertex of the second part
  have hj_bound : ∀ j ∈ univ.filter (· ∉ U),
      x j * ((1 / (1 + sN G x j)) ^ 2 - vac G x j ^ 2) ≤
        ∑ i ∈ nbo G j, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) + log (1 + x j) * (S G x (fun _ => True) (fun I => mn (fun i => vac G x i * D i) (I ∩ nbo G j)) / Z G x) := by
    intro j hj
    have hjU : j ∉ U := (mem_filter.1 hj).2
    by_cases hN : (nbo G j).Nonempty
    · have hNU := nbo_subset hU hjU
      have hadj : ∀ i ∈ nbo G j, G.Adj i j := fun i hi => (mem_nbo.1 hi).symm
      have hlt : ∀ i ∈ nbo G j, vac G x j < vac G x i := fun i hi => hord i j (hadj i hi) (hNU hi)
      have hZv : ∀ i, 0 < Zv G x i := fun i => lt_of_lt_of_le one_pos (one_le_Zv hx0 i)
      have key := local_bound (nbo G j)
        (fun T => S G x (fun I => I ∩ nbo G j = T) (fun _ => 1) / Z G x)
        x (vac G x) (fun i => Zij G x i j / Zv G x i) C D F (x j) (vac G x j)
        (fun T => div_nonneg (S_nonneg hx0 (fun _ _ _ => zero_le_one)) hZ.le)
        (by rw [← sum_div, fiber_one, div_self hZ.ne'])
        (by rw [S_avoid_open, vac]; ring)
        (fun i hi => by
          rw [S_single G x (hadj i hi), vac]
          have := hZv i
          field_simp)
        (fun i hi => by
          rw [vac, ← mul_div_assoc, ← fiber_ind G x hi, sum_div]
          refine sum_congr rfl fun T _ => ?_
          split_ifs <;> simp)
        (hx j) (ha j) (fun i _ => hx i) hlt ha
        (fun i _ => div_nonneg (Zij_nonneg G hx0 i j) (hZv i).le)
        (fun i _ => by
          have e : vac G x j / vac G x i = Zv G x j / Zv G x i := by
            simp only [vac]; field_simp
          rw [e]
          exact div_le_div_of_nonneg_right (Zij_le_Zv G hx0 i j) (hZv i).le)
        (fun i _ => hC i) hD (fun i _ => hF i)
        (fun i hi => by
          have hgi : (nbo G i).Nonempty := ⟨j, mem_nbo.2 (hadj i hi)⟩
          obtain ⟨-, -, h3⟩ := hCDF i (hNU hi) hgi
          have hd0 : 0 < vac G x j / vac G x i := div_pos (ha j) (ha i)
          have hd1 : vac G x j / vac G x i < 1 := (div_lt_one (ha i)).2 (hlt i hi)
          have hyd : (1 + x j) * (vac G x j / vac G x i) ≤ 1 / vac G x i := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (ha1 j) (ha i).le
          exact scal_local (ha i) (h3 (x j) (vac G x j / vac G x i) (hx j) hd0 hd1 hyd))
        hN
      have hf := S_fiber G x (nbo G j) (mn (fun i => vac G x i * D i))
      have e : ∑ T ∈ (nbo G j).powerset,
            S G x (fun I => I ∩ nbo G j = T) (fun _ => 1) * mn (fun i => vac G x i * D i) T / Z G x =
          ∑ T ∈ (nbo G j).powerset,
            S G x (fun I => I ∩ nbo G j = T) (fun _ => 1) / Z G x * mn (fun i => vac G x i * D i) T :=
        sum_congr rfl fun _ _ => by ring
      rw [sN_eq_nbo, ← add_assoc, hf, sum_div, e]
      exact key
    · have hN' : nbo G j = ∅ := not_nonempty_iff_eq_empty.1 hN
      have hv := vac_isolated G hx0 hN'
      rw [hv, sub_self, mul_zero]
      refine add_nonneg (sum_nonneg fun i hi => by rw [hN'] at hi; simp at hi)
        (mul_nonneg (log_nonneg (by linarith [hx0 j]))
          (div_nonneg (S_nonneg hx0 fun I _ _ => mn_nonneg hb _) hZ.le))
  -- the estimate at each vertex of the first part
  have hi_bound : ∀ i ∈ U,
      ∑ j ∈ nbo G i, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) + vac G x i * D i * Kent (x i * vac G x i) (x i) ≤
        x i * (vac G x i ^ 2 - (1 / (1 + sN G x i)) ^ 2) := by
    intro i hi
    by_cases hg : (nbo G i).Nonempty
    · obtain ⟨m, hm0, hsum, hrho⟩ := sec1 hU hx hord hi
      obtain ⟨hCD, h2F, -⟩ := hCDF i hi hg
      have e : ∑ j ∈ nbo G i, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) =
          x i * vac G x i * vac G x i *
            (C i * ∑ j ∈ univ.filter (G.Adj i), x j * (vac G x i - vac G x j) +
              F i * ∑ j ∈ univ.filter (G.Adj i), (x j * vac G x j) *
                max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i)) := by
        simp only [nbo]
        rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      have hSb : C i * ∑ j ∈ univ.filter (G.Adj i), x j * (vac G x i - vac G x j) +
              F i * ∑ j ∈ univ.filter (G.Adj i), (x j * vac G x j) *
                max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i) ≤
            C i * (vac G x i * (1 + sN G x i) - 1) := by
        rw [hsum]
        have h1 := mul_le_mul_of_nonneg_left hrho (hF i)
        have h2 := mul_le_mul_of_nonneg_right h2F hm0
        nlinarith
      have hp1 : x i * vac G x i < 1 := by nlinarith [ha1 i, ha i]
      have hK := kent_le (mul_pos (hx i) (ha i)) hp1 (ha i) rfl
      rw [e]
      exact final_alg (hx i) (ha i) (sN_nonneg hx0 i) (hD i) hCD hSb hK
    · have hN' : nbo G i = ∅ := not_nonempty_iff_eq_empty.1 hg
      rw [hN', sum_empty, hD0 i (fun h => hg h.2), mul_zero, zero_mul, zero_add,
        vac_isolated G hx0 hN', sub_self, mul_zero]
  -- exchanging the double sum over edges
  have hswap : ∑ j ∈ univ.filter (· ∉ U), ∑ i ∈ nbo G j, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) =
      ∑ i ∈ U, ∑ j ∈ nbo G i, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) := by
    apply sum_comm'
    intro j i
    constructor
    · rintro ⟨hj, hi⟩
      exact ⟨mem_nbo.2 (mem_nbo.1 hi).symm, nbo_subset hU (mem_filter.1 hj).2 hi⟩
    · rintro ⟨hj, hi⟩
      have hadj := mem_nbo.1 hj
      exact ⟨mem_filter.2 ⟨mem_univ _, (hU i j hadj).1 hi⟩, mem_nbo.2 hadj.symm⟩
  -- the entropy bound
  have hent' : ∑ j ∈ univ.filter (· ∉ U), log (1 + x j) * (S G x (fun _ => True) (fun I => mn (fun i => vac G x i * D i) (I ∩ nbo G j)) / Z G x) ≤
      ∑ i ∈ U, vac G x i * D i * Kent (x i * vac G x i) (x i) := by
    have hent := entropy_general U (univ.filter (· ∉ U)) (nbo G) x x (fun i _ => hx i) (fun j _ => hx j)
      (fun i => vac G x i * D i) hb
    have e1 : ∑ j ∈ univ.filter (· ∉ U), log (1 + x j) * (S G x (fun _ => True) (fun I => mn (fun i => vac G x i * D i) (I ∩ nbo G j)) / Z G x) =
        ∑ j ∈ univ.filter (· ∉ U), log (1 + x j) *
          ((∑ A ∈ U.powerset, marg (univ.filter (· ∉ U)) (nbo G) x x A * mn (fun i => vac G x i * D i) (nbo G j ∩ A)) /
            Ztot U (univ.filter (· ∉ U)) (nbo G) x x) :=
      sum_congr rfl fun j hj => by rw [sum_marg_mn hU x _ (mem_filter.1 hj).2, Ztot_eq hU]
    have e2 : ∑ i ∈ U, vac G x i * D i * Kent (pmarg U (univ.filter (· ∉ U)) (nbo G) x x i) (x i) =
        ∑ i ∈ U, vac G x i * D i * Kent (x i * vac G x i) (x i) :=
      sum_congr rfl fun i hi => by rw [pmarg_eq hU hi]
    rw [e1, ← e2]
    exact hent
  have hUc : ∑ j ∈ univ.filter (· ∉ U), x j * ((1 / (1 + sN G x j)) ^ 2 - vac G x j ^ 2) ≤
      ∑ i ∈ U, x i * (vac G x i ^ 2 - (1 / (1 + sN G x i)) ^ 2) := by
    calc _ ≤ ∑ j ∈ univ.filter (· ∉ U), (∑ i ∈ nbo G j, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) + log (1 + x j) * (S G x (fun _ => True) (fun I => mn (fun i => vac G x i * D i) (I ∩ nbo G j)) / Z G x)) := sum_le_sum hj_bound
      _ = ∑ j ∈ univ.filter (· ∉ U), ∑ i ∈ nbo G j, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) + ∑ j ∈ univ.filter (· ∉ U), log (1 + x j) * (S G x (fun _ => True) (fun I => mn (fun i => vac G x i * D i) (I ∩ nbo G j)) / Z G x) := sum_add_distrib
      _ ≤ ∑ i ∈ U, ∑ j ∈ nbo G i, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) +
            ∑ i ∈ U, vac G x i * D i * Kent (x i * vac G x i) (x i) := by
        rw [hswap]; exact add_le_add le_rfl hent'
      _ = ∑ i ∈ U, (∑ j ∈ nbo G i, x i * vac G x i * (vac G x i * (C i * (x j * (vac G x i - vac G x j)) + F i * (x j * vac G x j) * max 0 (1 - (1 + x j) * vac G x i - x i * vac G x i))) +
            vac G x i * D i * Kent (x i * vac G x i) (x i)) := sum_add_distrib.symm
      _ ≤ _ := sum_le_sum hi_bound
  have hsplit : ∀ g : V → ℝ, ∑ v, g v = ∑ v ∈ U, g v + ∑ v ∈ univ.filter (· ∉ U), g v := fun g => by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ U)]
    congr 1
    congr 1
    ext v; simp
  rw [← sub_nonneg, ← sum_sub_distrib, hsplit]
  have e1 : ∑ v ∈ U, (x v * vac G x v ^ 2 - x v * (1 / (1 + sN G x v)) ^ 2) =
      ∑ i ∈ U, x i * (vac G x i ^ 2 - (1 / (1 + sN G x i)) ^ 2) :=
    sum_congr rfl fun _ _ => by ring
  have e2 : ∑ v ∈ univ.filter (· ∉ U), (x v * vac G x v ^ 2 - x v * (1 / (1 + sN G x v)) ^ 2) =
      -∑ j ∈ univ.filter (· ∉ U), x j * ((1 / (1 + sN G x j)) ^ 2 - vac G x j ^ 2) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  linarith

end DaviesKangOccupancy
