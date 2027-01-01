import Conjectures.PythagoreanAverages.Equivalent

/-!
# Pythagorean averages: decay on a single class

The averages tend to zero when the spectral measure of the first function is carried by the class
of a nonpretentious phase.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem card_tri_le (c N : ℕ) : ((tri c N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
  have h1 := card_le_card (tri_subset_box c N)
  rw [card_box] at h1
  exact_mod_cast h1

theorem sum_coef_le (q : Fin 3 → Quad) (c : ℕ) (γ : Phase) {M L : ℕ}
    (t : Nat.primesLE M → ZMod L) (N : ℕ) : ∑ x ∈ tri c N, ‖((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x))‖ ≤ 1 := by
  refine (sum_le_sum (g := fun _ => ((N : ℝ) ^ 2)⁻¹) fun x _ => ?_).trans ?_
  · rw [norm_mul, norm_mul, norm_phase, mul_one, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_of_le_one_right (by positivity) ?_
    split_ifs <;> simp
  · rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (card_tri_le c N) (by positivity)).trans mul_inv_le_one

/-- Norm decay of the twisted averages of one function on a residue class of valuations. -/
theorem tendsto_residue_average (hFKM : FKMTheorem) {U : Rep H} (G : H) {q : Fin 3 → Quad}
    (hq : Function.Injective q) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (h0 : q 0 ≠ .add) {γ : Phase}
    (hγ : γ ∉ pretSet) {M L : ℕ} [NeZero L] (t : Nat.primesLE M → ZMod L) :
    Tendsto (fun N : ℕ => ‖∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x))) • U.op (ratB q x) G‖)
      atTop (𝓝 0) := by
  have hν := isSpec_specMeasure U G
  set ν := specMeasure U G
  have hsum : ∀ N : ℕ, ∀ ψ : Phase, ‖∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x))) * (ψ (ratB q x) : ℂ)‖ ≤ 1 := by
    intro N ψ
    refine (norm_sum_le_of_le _ fun x _ => ?_).trans (sum_coef_le q c γ t N)
    rw [norm_mul, norm_phase, mul_one]
  have h1 := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun (N : ℕ) ψ => ‖∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x))) * (ψ (ratB q x) : ℂ)‖ ^ 2)
    (f := fun _ => 0) (fun _ => 1)
    (fun N => ((Finset.measurable_sum _ fun x _ =>
      (measurable_eval _).const_mul _).norm.pow_const 2).aestronglyMeasurable)
    (integrable_const 1) (fun N => .of_forall fun ψ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hsum N ψ)) (.of_forall fun ψ => by
      have h2 := ((scalar_decay_residue hFKM hq hc h0 hγ ψ t).norm).pow 2
      rw [norm_zero, zero_pow two_ne_zero] at h2
      refine h2.congr fun N => ?_
      rw [mul_sum]
      congr 2
      exact sum_congr rfl fun x _ => by ring)
  rw [integral_zero] at h1
  have h3 := h1.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun N => ?_
  rw [← hν.norm_sum_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The small part of a ratio, read off from the residues of its valuations. -/
def repPart (M L : ℕ) (t : Nat.primesLE M → ZMod L) : PosRat :=
  ∏ p : Nat.primesLE M, pr p ^ (t p).valMinAbs

theorem ratA_split {q : Fin 3 → Quad} {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) {M N k : ℕ}
    (hk : 0 < k) (hMN : M ≤ 2 * N ^ 2) {x : ℕ × ℕ} (hx : x ∈ tri c N) (hs : ¬ SmallBad q M k x) :
    ratA q x = repPart M (4 * k) (valRes q M (4 * k) x) * bigPart q M N x := by
  have : NeZero (4 * k) := ⟨by omega⟩
  have hx' := mem_tri.mp hx
  have h1 := fun i => (q i).val_pos (hc i) hx'.2 hx'.1.2.1
  have h2 := fun i => (q i).val_le hx'.1.1.2 hx'.1.2.2
  rw [ratA, div_eq_ratPart (h1 0) (h2 0) (h1 2) (h2 2), primesLE_split hMN,
    ratPart_union _ _ (primesLE_disjoint _ _), bigPart]
  congr 1
  rw [ratPart_eq, repPart, ← prod_coe_sort (Nat.primesLE M)]
  refine prod_congr rfl fun p _ => ?_
  congr 1
  have h3 : ∀ i, ((q i).val x.1 x.2).factorization p < 2 * k := fun i => by
    by_contra hcon
    exact hs ⟨(p, i), mem_product.mpr ⟨p.2, mem_univ _⟩, by simpa using hcon⟩
  have h4 := h3 0
  have h5 := h3 2
  refine ((ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩).symm
  rw [Set.mem_Ioc]
  unfold valDiff
  push_cast
  constructor <;> omega

/-- **Decay on a single class.**  If the spectral measure of `f` is carried by the class of a
nonpretentious phase, then the normalized averages tend to zero. -/
theorem decay_single (hFKM : FKMTheorem) {U : Rep H} {f G : H} (Mu : Multiplier U G)
    {ν : Measure Phase} (hν : IsSpec U f ν) {γ : Phase} (hγ : γ ∉ pretSet)
    (hcl : ν (phaseClass γ)ᶜ = 0) {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (hc2 : c ≤ 2) (h0 : q 0 ≠ .add) :
    Tendsto (fun N : ℕ => ‖pairSum Mu q c f N‖ / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  have hb := Mu.bound_nonneg
  set A := 2 * (Mu.bound * ‖f‖) + 2 * Mu.bound + 2 with hA
  have hA0 : 0 < A := by positivity
  refine tendsto_of_eventually_le hA0 (fun _ => norm_nonneg _) fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_common_translate hν hcl hq hc hc2 (show 0 < ε ^ 2 by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_valuation_bound q hc M hε
  set k := k₀ + 1 with hk
  have : NeZero (4 * k) := ⟨by omega⟩
  let Ty := Nat.primesLE M → ZMod (4 * k)
  set n : ℝ := ((Fintype.card Ty : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨D, hD, happ⟩ := Mu.approx f (ε / (n + 1)) (by positivity)
  let v : Ty → ℕ → ℝ := fun t N => ‖∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M (4 * k) x = t then (1 : ℂ) else 0) * γ (ratA q x))) • U.op (ratB q x) G‖
  have hv : Tendsto (fun N => D * ∑ t : Ty, v t N) atTop (𝓝 0) := by
    have h1 := (tendsto_finsetSum (univ : Finset Ty) fun t _ =>
      tendsto_residue_average (U := U) hFKM G hq hc h0 hγ t).const_mul D
    rw [sum_const_zero, mul_zero] at h1
    exact h1
  filter_upwards [hM, hk₀, hv.eventually_le_const hε, eventually_ge_atTop (M + 1)]
    with N ⟨d, hd⟩ hval hvN hMN
  have hN0 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : N ≠ 0))
  have hMN' : M ≤ 2 * N ^ 2 := by nlinarith
  set term : ℕ × ℕ → H := fun x => Mu.op (ratB q x) (U.op (ratA q x) f)
  set r : ℕ × ℕ → PosRat := fun x => repPart M (4 * k) (valRes q M (4 * k) x)
  set app : ℕ × ℕ → H := fun x => ((γ (ratA q x) : ℂ) * (conj (γ (r x) : ℂ) * conj (γ d : ℂ))) •
    Mu.op (ratB q x) (U.op (r x * d) f) with happdef
  have h1 : ∀ x ∈ tri c N, ‖term x - app x‖ ≤
      2 * (Mu.bound * ‖f‖) * (if SmallBad q M k x then 1 else 0) +
        Mu.bound * (ε + ‖twistOp U γ f (bigPart q M N x) - twistOp U γ f d‖ ^ 2 / ε) := by
    intro x hx
    split_ifs with hs
    · have h2 : ‖term x‖ ≤ Mu.bound * ‖f‖ :=
        (Mu.norm_apply_le _ _).trans_eq (by rw [norm_op])
      have h3 : ‖app x‖ ≤ Mu.bound * ‖f‖ := by
        rw [happdef]
        simp only [norm_smul, norm_mul, norm_phase, RCLike.norm_conj, one_mul]
        exact (Mu.norm_apply_le _ _).trans_eq (by rw [norm_op])
      have h4 := norm_sub_le (term x) (app x)
      have h5 : 0 ≤ Mu.bound * (ε + ‖twistOp U γ f (bigPart q M N x) - twistOp U γ f d‖ ^ 2 / ε) := by
        positivity
      linarith
    · have hA' := ratA_split hc (k := k) (by omega) hMN' hx hs
      change ratA q x = r x * bigPart q M N x at hA'
      set g := bigPart q M N x
      have e1 : U.op (ratA q x) f = (γ g : ℂ) • U.op (r x) (twistOp U γ f g) := by
        rw [hA', op_mul, twistOp, map_smul, smul_smul, phase_mul_conj, one_smul]
      have e2 : app x = Mu.op (ratB q x) ((γ g : ℂ) • U.op (r x) (twistOp U γ f d)) := by
        rw [happdef]
        simp only
        simp only [twistOp, map_smul, smul_smul, op_mul]
        congr 1
        rw [hA', map_mul, Circle.coe_mul]
        linear_combination ((γ g : ℂ) * conj (γ d : ℂ)) * phase_mul_conj γ (r x)
      have e3 : ‖term x - app x‖ ≤ Mu.bound * ‖twistOp U γ f g - twistOp U γ f d‖ := by
        rw [e2]
        change ‖Mu.op (ratB q x) (U.op (ratA q x) f) - _‖ ≤ _
        rw [e1, ← map_sub, ← smul_sub, ← map_sub]
        refine (Mu.norm_apply_le _ _).trans_eq ?_
        rw [norm_smul, norm_phase, one_mul, norm_op]
      rw [mul_zero, zero_add]
      refine e3.trans (mul_le_mul_of_nonneg_left ?_ hb)
      set y := ‖twistOp U γ f g - twistOp U γ f d‖
      rw [← sub_nonneg]
      have : ε + y ^ 2 / ε - y = ((y - ε / 2) ^ 2 + 3 / 4 * ε ^ 2) / ε := by field_simp; ring
      rw [this]; positivity
  have h2 : ‖∑ x ∈ tri c N, (term x - app x)‖ ≤
      (2 * (Mu.bound * ‖f‖) + 2 * Mu.bound) * ε * (N : ℝ) ^ 2 := by
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← sum_div, sum_boole]
    have e1 : (((tri c N).filter (SmallBad q M k)).card : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
      refine (cnt_mono subset_rfl (Q := SmallBad q M k₀) fun x _ h => ?_).trans hval
      obtain ⟨y, hy, hy2⟩ := h
      exact ⟨y, hy, by omega⟩
    have e2 := card_tri_le c N
    have e3 : (∑ x ∈ tri c N, ‖twistOp U γ f (bigPart q M N x) - twistOp U γ f d‖ ^ 2) / ε ≤
        ε * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ hε]; refine hd.trans (le_of_eq ?_); ring
    have e4 : 2 * (Mu.bound * ‖f‖) * (((tri c N).filter (SmallBad q M k)).card : ℝ) ≤
        2 * (Mu.bound * ‖f‖) * (ε * (N : ℝ) ^ 2) := by gcongr
    have e5 : Mu.bound * (((tri c N).card : ℝ) * ε + (∑ x ∈ tri c N,
        ‖twistOp U γ f (bigPart q M N x) - twistOp U γ f d‖ ^ 2) / ε) ≤
        Mu.bound * ((N : ℝ) ^ 2 * ε + ε * (N : ℝ) ^ 2) := by gcongr
    linarith
  have h3 : ∑ x ∈ tri c N, app x = ∑ t : Ty, ((N : ℂ) ^ 2 * (conj (γ (repPart M (4 * k) t) : ℂ) *
      conj (γ d : ℂ))) • ∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
        ((if valRes q M (4 * k) x = t then (1 : ℂ) else 0) * γ (ratA q x))) •
          Mu.op (ratB q x) (U.op (repPart M (4 * k) t * d) f) := by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (valRes q M (4 * k) x) (fun t _ ht => by
      rw [ite_eq_right ht.symm]; simp) (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
    change ((γ (ratA q x) : ℂ) * (conj (γ (r x) : ℂ) * conj (γ d : ℂ))) • _ = _
    congr 1
    change _ = (N : ℂ) ^ 2 * (conj (γ (r x) : ℂ) * conj (γ d : ℂ)) *
      (((N : ℂ) ^ 2)⁻¹ * (1 * (γ (ratA q x) : ℂ)))
    linear_combination (-((γ (ratA q x) : ℂ) * (conj (γ (r x) : ℂ) * conj (γ d : ℂ)))) *
      mul_inv_cancel₀ hN0
  have h4 : ‖∑ x ∈ tri c N, app x‖ ≤ 2 * ε * (N : ℝ) ^ 2 := by
    rw [h3]
    refine (norm_sum_le_of_le _ (fun t _ => ?_ :
      ∀ t ∈ (univ : Finset Ty), _ ≤ (N : ℝ) ^ 2 * (D * v t N + ε / (n + 1)))).trans ?_
    · rw [norm_smul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_phase, norm_phase,
        one_mul, mul_one, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact happ (tri c N) _ (ratB q) _ ((sum_coef_le q c γ t N).trans one_le_two)
    · rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hn]
      have e1 : n * (ε / (n + 1)) ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
      have e2 : 0 ≤ (N : ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hvN e1) e2]
  have h5 : pairSum Mu q c f N = ∑ x ∈ tri c N, (term x - app x) + ∑ x ∈ tri c N, app x := by
    rw [sum_sub_distrib, sub_add_cancel]; rfl
  rw [h5, hA]
  refine (norm_add_le _ _).trans ?_
  linarith

end PythagoreanAverages

end
