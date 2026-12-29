import Conjectures.ErdosTuranConjugacyClassOrders.Asymp
import Conjectures.ErdosTuranConjugacyClassOrders.PrimeSums

/-!
# The sum of `D(tp)` over the primes up to `B`
-/

open Real Filter Topology MeasureTheory intervalIntegral

namespace ErdosTuranConjugacyClassOrders

lemma hasDeriv_mainD {z : ℝ} (hz : 0 < z) :
    HasDerivAt mainD (mainD z * (-1 / (2 * z) + bc ^ 2 / z ^ 2)) z := by
  have h1 : HasDerivAt (fun z : ℝ => 2 * π / z) (-(2 * π) / z ^ 2) z := by
    exact ((hasDerivAt_const z (2 * π)).fun_div (hasDerivAt_id' z) hz.ne').congr_deriv (by ring)
  have h2 := h1.sqrt (by positivity)
  have h3 : HasDerivAt (fun z : ℝ => -(bc ^ 2 / z)) (bc ^ 2 / z ^ 2) z := by
    exact ((hasDerivAt_const z (bc ^ 2)).fun_div (hasDerivAt_id' z) hz.ne').fun_neg.congr_deriv
      (by ring)
  refine (show HasDerivAt mainD _ z from h2.fun_mul h3.exp).congr_deriv ?_
  unfold mainD
  have h5 : √(2 * π / z) * √(2 * π / z) = 2 * π / z := mul_self_sqrt (by positivity)
  have h6 : 0 < √(2 * π / z) := sqrt_pos.2 (by positivity)
  have h7 : -(2 * π) / z ^ 2 / (2 * √(2 * π / z)) = √(2 * π / z) * (-1 / (2 * z)) := by
    rw [div_eq_iff (by positivity)]
    calc _ = -(1 / z) * (2 * π / z) := by ring
      _ = -(1 / z) * (√(2 * π / z) * √(2 * π / z)) := by rw [h5]
      _ = _ := by ring
  rw [h7]; ring

/-- The approximate antiderivative of `D(tu) / log u`. -/
noncomputable def lowH (t u : ℝ) : ℝ := t * u ^ 2 / (bc ^ 2 * log u) * mainD (t * u)

section
variable {t : ℝ} (ht : 0 < t)
include ht

lemma hasDeriv_g {u : ℝ} (hu : 0 < u) : HasDerivAt (fun u => mainD (t * u))
    (mainD (t * u) * (-1 / (2 * u) + bc ^ 2 / (t * u ^ 2))) u := by
  refine ((hasDeriv_mainD (show 0 < t * u by positivity)).comp u
    ((hasDerivAt_id' u).const_mul t)).congr_deriv ?_
  field_simp

lemma hasDeriv_lowH {u : ℝ} (hu : 2 ≤ u) : HasDerivAt (lowH t)
    (mainD (t * u) / log u * (1 + t * u / bc ^ 2 * (3 / 2 - 1 / log u))) u := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < log u := log_pos (by linarith)
  have hb := bc_pos
  have h1 : HasDerivAt (fun u : ℝ => t * u ^ 2) (t * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul t
  have h2 : HasDerivAt (fun u : ℝ => bc ^ 2 * log u) (bc ^ 2 * (1 / u)) u := by
    simpa using (hasDerivAt_log hu0.ne').const_mul (bc ^ 2)
  refine (show HasDerivAt (lowH t) _ u from
    (h1.fun_div h2 (by positivity)).fun_mul (hasDeriv_g ht hu0)).congr_deriv ?_
  field_simp
  ring

/-- `∑_{p ≤ B} D(tp)` against the approximate antiderivative. -/
lemma low_sum_compare {B L K : ℝ} (ht1 : t ≤ 1) (hK : 0 ≤ K) (hB : 2 ≤ B) (hL : 8 ≤ L)
    (h1 : t * B ≤ 8 / L) (h2 : 1 / L ≤ t * B) (h3 : L / 4 ≤ log B) (h4 : √t ≤ 1 / L)
    (hM : ∀ u ∈ Set.Icc 2 B, |pntErr u| ≤ K * B / log B ^ 3) :
    |∑ p ∈ primesR B, eulerD (t * p) - lowH t B| ≤ (300 + 5000 * K) * (1 + lowH t B) / L := by
  have hL0 : 0 < L := by linarith
  have hb1 := one_le_bc_sq
  have hb2 := bc_sq_le_two
  have hb := bc_pos
  have hB0 : 0 < B := by linarith
  have hlB : 0 < log B := by linarith
  have h8L : 8 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
  have hg0 : ∀ u : ℝ, 0 < u → 0 < mainD (t * u) := fun u hu => mainD_pos (by positivity)
  have hHB : 0 < lowH t B := by unfold lowH; have := hg0 B hB0; positivity
  -- continuity
  have hcg : ContinuousOn (fun u => mainD (t * u)) (Set.Icc 2 B) := fun u hu =>
    (hasDeriv_g ht (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hcu : ∀ u ∈ Set.Icc 2 B, u ≠ 0 := fun u hu => by linarith [hu.1]
  have hcg' : ContinuousOn (fun u => mainD (t * u) * (-1 / (2 * u) + bc ^ 2 / (t * u ^ 2)))
      (Set.Icc 2 B) := by
    refine hcg.mul (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.div (by fun_prop) fun u hu => mul_ne_zero two_ne_zero (hcu u hu)
    · exact continuousOn_const.div (by fun_prop) fun u hu =>
        mul_ne_zero ht.ne' (pow_ne_zero 2 (hcu u hu))
  -- Abel summation
  have hder0 : ∀ u ∈ Set.Icc 2 B, 0 ≤ mainD (t * u) * (-1 / (2 * u) + bc ^ 2 / (t * u ^ 2)) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have h5 : t * u ≤ 1 := by
      calc t * u ≤ t * B := by gcongr; exact hu.2
        _ ≤ 1 := h1.trans h8L
    refine mul_nonneg (hg0 u hu0).le ?_
    have e : -1 / (2 * u) + bc ^ 2 / (t * u ^ 2) = (2 * bc ^ 2 - t * u) / (2 * (t * u ^ 2)) := by
      field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  have hA := prime_sum_compare (a := 2) (b := B) le_rfl hB
    (fun u hu => hasDeriv_g ht (by linarith [hu.1])) hcg' (hg0 2 two_pos).le (hg0 B hB0).le
    (Or.inl hder0) hM
  -- the antiderivative
  have hlog : ∀ u ∈ Set.Icc 2 B, 0 ≤ 3 / 2 - 1 / log u := by
    intro u hu
    have h5 : 0.69 ≤ log u := by
      have := log_le_log (by norm_num) hu.1
      linarith [Real.log_two_gt_d9]
    have : 1 / log u ≤ 1 / 0.69 := by gcongr
    norm_num at this ⊢; linarith
  have hr : ∀ u ∈ Set.Icc 2 B, 0 ≤ t * u / bc ^ 2 * (3 / 2 - 1 / log u) ∧
      t * u / bc ^ 2 * (3 / 2 - 1 / log u) ≤ 12 / L := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    refine ⟨mul_nonneg (by positivity) (hlog u hu), ?_⟩
    have h5 : 0 ≤ 1 / log u := (one_div_pos.2 (log_pos (by linarith [hu.1]))).le
    calc _ ≤ t * B / 1 * (3 / 2) := by
          refine mul_le_mul ?_ (by linarith) (hlog u hu) (by positivity)
          gcongr; exact hu.2
      _ ≤ 8 / L * (3 / 2) := by rw [div_one]; gcongr
      _ = _ := by ring
  have hcr : ContinuousOn (fun u => t * u / bc ^ 2 * (3 / 2 - 1 / log u)) (Set.Icc 2 B) :=
    ContinuousOn.mul (by fun_prop) (continuousOn_const.sub (cont_inv_log le_rfl))
  have hI := integral_near (a := 2) (b := B) (ρ := 12 / L) le_rfl hB (by positivity) hcg
    (fun u hu => (hg0 u (by linarith [hu.1])).le)
    (fun u hu => hasDeriv_lowH ht hu.1) hcr hr
  -- values at 2
  have hg2 : mainD (t * 2) ≤ 4 / L := by
    unfold mainD
    have e1 : exp (-(bc ^ 2 / (t * 2))) ≤ 2 * t := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
      have h5 := add_one_le_exp (bc ^ 2 / (t * 2))
      have h6 : (2 * t)⁻¹ ≤ bc ^ 2 / (t * 2) := by
        rw [inv_eq_one_div, mul_comm]; gcongr
      linarith
    have e2 : √(2 * π / (t * 2)) ≤ 2 / √t := by
      rw [sqrt_le_left (by positivity), div_pow, sq_sqrt ht.le, div_le_div_iff₀ (by positivity) ht]
      nlinarith [pi_lt_d2]
    calc _ ≤ 2 / √t * (2 * t) := by gcongr
      _ = 4 * √t := by
          have h5 := mul_self_sqrt ht.le
          have : 0 < √t := sqrt_pos.2 ht
          field_simp; nlinarith
      _ ≤ 4 * (1 / L) := by gcongr
      _ = _ := by ring
  have hH2 : 0 ≤ lowH t 2 ∧ lowH t 2 ≤ 32 / L := by
    have hl2 : 0.69 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have := hg0 2 two_pos
    refine ⟨by unfold lowH; positivity, ?_⟩
    unfold lowH
    have h5 : t * 2 ^ 2 / (bc ^ 2 * log 2) ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ 8 * (4 / L) := by gcongr
      _ = _ := by ring
  -- the prime number theorem error
  have hE : 2 * (K * B / log B ^ 3) * (mainD (t * 2) + mainD (t * B)) ≤
      128 * K * lowH t B / L := by
    have hmono : mainD (t * 2) ≤ mainD (t * B) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 2 B) hcg ?_ ?_ ⟨le_rfl, hB⟩ ⟨hB, le_rfl⟩ hB
      · intro u hu
        rw [interior_Icc] at hu
        exact (hasDeriv_g ht (by linarith [hu.1])).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hasDeriv_g ht (by linarith [hu.1])).deriv]
        exact hder0 u (Set.Ioo_subset_Icc_self hu)
    have e : K * B / log B ^ 3 * mainD (t * B) =
        K * lowH t B * bc ^ 2 / (t * B * log B ^ 2) := by
      unfold lowH; field_simp
    have h5 : K * lowH t B * bc ^ 2 / (t * B * log B ^ 2) ≤
        K * lowH t B * 2 / (1 / L * (L / 4) ^ 2) := by gcongr
    have hm0 := (hg0 B hB0).le
    calc _ ≤ 2 * (K * B / log B ^ 3) * (mainD (t * B) + mainD (t * B)) := by gcongr
      _ = 4 * (K * B / log B ^ 3 * mainD (t * B)) := by ring
      _ ≤ 4 * (K * lowH t B * 2 / (1 / L * (L / 4) ^ 2)) := by rw [e]; gcongr
      _ = _ := by field_simp; ring
  -- from `mainD` to `D`
  have hsplit : ∀ f : ℕ → ℝ, ∑ p ∈ primesR B, f p = f 2 + ∑ p ∈ primesIoc 2 B, f p := by
    intro f
    have e : primesR B = insert 2 (primesIoc 2 B) := by
      ext p
      rw [Finset.mem_insert, mem_primesR, mem_primesIoc (by norm_num)]
      constructor
      · rintro ⟨h5, h6⟩
        rcases h6.two_le.eq_or_lt with h7 | h7
        · exact Or.inl h7.symm
        · exact Or.inr ⟨by exact_mod_cast h7, h5, h6⟩
      · rintro (rfl | ⟨_, h5, h6⟩)
        · exact ⟨by exact_mod_cast hB, Nat.prime_two⟩
        · exact ⟨h5, h6⟩
    rw [e, Finset.sum_insert (by rw [mem_primesIoc (by norm_num)]; norm_num)]
  have hS := hsplit fun p => mainD (t * p)
  have hD : |∑ p ∈ primesR B, eulerD (t * p) - ∑ p ∈ primesR B, mainD (t * p)| ≤
      8 / L * ∑ p ∈ primesR B, mainD (t * p) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨hpB, hpp⟩ := mem_primesR.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h5 : t * p ≤ 8 / L := le_trans (by gcongr) h1
    refine (eulerD_near (by positivity) (h5.trans h8L)).trans ?_
    have := (hg0 p hp0).le
    gcongr
  simp only [Nat.cast_ofNat] at hS
  set S0 := ∑ p ∈ primesR B, mainD (t * p) with hS0
  set S1 := ∑ p ∈ primesIoc 2 B, mainD (t * p) with hS1
  set I := ∫ u in (2 : ℝ)..B, mainD (t * u) / log u with hIdef
  set h := lowH t B with hh
  have hg2' := hg0 2 two_pos
  have hLinv : 0 < 1 / L := by positivity
  have hb3 : 12 / L * (h - lowH t 2) ≤ 12 * h / L := by
    rw [div_mul_eq_mul_div]; gcongr; linarith [hH2.1]
  have hT1 : |S0 - h| ≤ (48 + 12 * h + 128 * K * h) / L := by
    have a1 := (abs_le.1 (hA.trans hE))
    have a2 := (abs_le.1 (hI.trans hb3))
    have e : (48 + 12 * h + 128 * K * h) / L = 4 / L + 32 / L + 12 / L + 12 * h / L +
        128 * K * h / L := by ring
    have : 0 < 12 / L := by positivity
    rw [e, hS, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, hH2.1, hH2.2]
  have hS0le : S0 ≤ h + (48 + 12 * h + 128 * K * h) / 8 := by
    have a1 := (abs_le.1 hT1).2
    have : (48 + 12 * h + 128 * K * h) / L ≤ (48 + 12 * h + 128 * K * h) / 8 := by gcongr
    linarith
  calc _ ≤ |∑ p ∈ primesR B, eulerD (t * p) - S0| + |S0 - h| := abs_sub_le _ _ _
    _ ≤ 8 / L * (h + (48 + 12 * h + 128 * K * h) / 8) + (48 + 12 * h + 128 * K * h) / L := by
        refine add_le_add (hD.trans ?_) hT1
        gcongr
    _ = (96 + 32 * h + 256 * K * h) / L := by ring
    _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg hK hHB.le]

end

end ErdosTuranConjugacyClassOrders
