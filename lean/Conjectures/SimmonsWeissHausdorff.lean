import Conjectures.SimmonsWeissHausdorff.Walk

/-!
# The natural Hausdorff measure of irrationally translated bounded continued fractions

For `N ≥ 2` let `F_N` be the set of `[0; d₁, d₂, …]` with `1 ≤ dᵢ ≤ N` and `δ = dim_H F_N`.
Assuming the Benoist–Quint theorem (`BenoistQuint`, a hypothesis of every main statement),

* `irrational_translate`: `μH[δ] ((F_N + θ) ∩ BA) = 0` for every irrational `θ`;
* `mobius_image`: the same for the image of `F_N` under any real Möbius map with nonzero
  determinant whose coefficients are not a real multiple of rational ones;
* `ae_mobius_of_branching`: the same for any law on two-digit blocks with uniformly positive
  conditional probabilities.

`digitSet_regular` (`0 < μH[δ] F_N < ∞`) and `exists_hausdorff_law` do not depend on the
hypothesis.
-/

open Filter Topology MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal NNReal MatrixGroups

namespace SimmonsWeissHausdorff

variable {N : ℕ}

lemma badlyApproximable_neg {x : ℝ} (h : -x ∈ badlyApproximable) : x ∈ badlyApproximable := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun p q hq => ?_⟩
  have := h (-p) q hq
  rwa [Int.cast_neg, neg_div, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] at this

lemma flat_surjective : Function.Surjective (flat (N := N)) := by
  intro σ
  refine ⟨fun k => (σ (2 * k), σ (2 * k + 1)), funext fun i => ?_⟩
  unfold flat
  split_ifs with h
  · show σ (2 * (i / 2)) = σ i
    congr 1
    omega
  · show σ (2 * (i / 2) + 1) = σ i
    congr 1
    omega

/-- **Section 3.** If the path `M_{e₁⋯eₙ}⁻¹ H⁻¹ SL₂(ℤ)` is not relatively compact, then the
image under `H` of the coded point is not badly approximable. -/
lemma not_badly_of_walk (H : G2) (ω : ℕ → Fin N × Fin N)
    (hw : ¬ IsCompact (closure (Set.range (walk ((H⁻¹ : G2) : X2) ω))))
    (hx : H.1 1 0 * pt (flat ω) + H.1 1 1 ≠ 0) :
    (H.1 0 0 * pt (flat ω) + H.1 0 1) / (H.1 1 0 * pt (flat ω) + H.1 1 1)
      ∉ badlyApproximable := by
  rintro ⟨ε, hε, hBA⟩
  set x := pt (flat ω) with hxdef
  set a := H.1 0 0 with ha
  set b := H.1 0 1 with hb
  set c := H.1 1 0 with hc
  set d := H.1 1 1 with hd
  set β := (a * x + b) / (c * x + d) with hβ
  have hdet : a * d - b * c = 1 := det_two H
  clear_value x a b c d
  set D := |c * x + d| with hD
  have hD0 : 0 < D := abs_pos.2 hx
  set K := (2 * |c| + 2 * D) * 2 / D with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 2 * η < D ∧ K * η < ε := by
    refine ⟨min 1 (min (D / 3) (ε / (2 * K))), lt_min one_pos (lt_min (by positivity)
      (by positivity)), min_le_left _ _, ?_, ?_⟩
    · have := le_trans (min_le_right (1 : ℝ) _) (min_le_left (D / 3) (ε / (2 * K)))
      linarith
    · have h1 := le_trans (min_le_right (1 : ℝ) _) (min_le_right (D / 3) (ε / (2 * K)))
      have h2 := mul_le_mul_of_nonneg_left h1 hK0.le
      have h3 : K * (ε / (2 * K)) = ε / 2 := by field_simp
      linarith
  -- a short vector along the path
  have short : ∃ n, ∃ m : ℤ × ℤ, m ≠ 0 ∧ nsq ((ι (wordMat ω n))⁻¹ * H⁻¹) m < η ^ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC, hsub⟩ := exists_compact_of_no_short hη0
    apply hw
    have hCc : IsCompact (QuotientGroup.mk '' C : Set X2) := hC.image continuous_quotient_mk'
    refine hCc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hCc.isClosed)
    rintro _ ⟨n, rfl⟩
    exact hsub _ (hcon n)
  obtain ⟨n, m, hm, hshort⟩ := short
  set g := (ι (wordMat ω n))⁻¹ * H⁻¹ with hg
  set w₁ := g.1 0 0 * m.1 + g.1 0 1 * m.2 with hw1
  set w₂ := g.1 1 0 * m.1 + g.1 1 1 * m.2 with hw2
  have hw12 : w₁ ^ 2 + w₂ ^ 2 < η ^ 2 := hshort
  have b1 : |w₁| ≤ η := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w₂]) hη0.le
  have b2 : |w₂| ≤ η := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w₁]) hη0.le
  set p' : ℝ := (pp (dig (flat ω)) (2 * n) : ℝ) with hp'
  set p : ℝ := (pp (dig (flat ω)) (2 * n + 1) : ℝ) with hp
  set q' : ℝ := (qq (dig (flat ω)) (2 * n) : ℝ) with hq'
  set q : ℝ := (qq (dig (flat ω)) (2 * n + 1) : ℝ) with hq
  set u := p' * w₁ + p * w₂ with hu
  set v := q' * w₁ + q * w₂ with hv
  have hq1 : 1 ≤ q := by
    rw [hq]; exact_mod_cast qq_pos (dig_pos _) (2 * n)
  have hqq : q' ≤ q := by
    rw [hq, hq']; exact_mod_cast qq_mono (dig_pos _) (2 * n)
  have hq'0 : 0 ≤ q' := by positivity
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1
  have err := abs_qq_mul_val (dig_pos (flat ω)) (2 * n)
  rw [← hp', ← hp, ← hq', ← hq, show val (dig (flat ω)) = x from hxdef.symm] at err
  clear_value p' p q' q
  -- the integer vector in terms of the short vector
  have hmat : H * ι (wordMat ω n) * g = 1 := by rw [hg]; group
  have back : ∀ i, (H * ι (wordMat ω n)).1 i 0 * w₁ + (H * ι (wordMat ω n)).1 i 1 * w₂
      = (1 : G2).1 i 0 * m.1 + (1 : G2).1 i 1 * m.2 := by
    intro i
    have e : ∀ j, (H * ι (wordMat ω n) * g).1 i j
        = (H * ι (wordMat ω n)).1 i 0 * g.1 0 j + (H * ι (wordMat ω n)).1 i 1 * g.1 1 j :=
      fun j => by
        rw [SpecialLinearGroup.coe_mul (H * ι (wordMat ω n)), mul_apply, Fin.sum_univ_two]
    rw [← hmat, e, e, hw1, hw2]
    ring
  clear_value w₁ w₂
  have word : ∀ i j, (ι (wordMat ω n)).1 i j = (mat (dig (flat ω)) (2 * n) i j : ℝ) :=
    fun i j => by rw [ι_apply, wordMat_coe]
  have M00 : (ι (wordMat ω n)).1 0 0 = p' := by rw [word, hp']; exact Int.cast_natCast _
  have M01 : (ι (wordMat ω n)).1 0 1 = p := by rw [word, hp]; exact Int.cast_natCast _
  have M10 : (ι (wordMat ω n)).1 1 0 = q' := by rw [word, hq']; exact Int.cast_natCast _
  have M11 : (ι (wordMat ω n)).1 1 1 = q := by rw [word, hq]; exact Int.cast_natCast _
  have prodH : ∀ i j, (H * ι (wordMat ω n)).1 i j
      = H.1 i 0 * (ι (wordMat ω n)).1 0 j + H.1 i 1 * (ι (wordMat ω n)).1 1 j := fun i j => by
    rw [SpecialLinearGroup.coe_mul H, mul_apply, Fin.sum_univ_two]
  have one : (1 : G2).1 = 1 := SpecialLinearGroup.coe_one
  have m1 : (m.1 : ℝ) = a * u + b * v := by
    have h := back 0
    rw [prodH, prodH, M00, M01, M10, M11, one, one_apply_eq, one_apply_ne (by decide),
      one_mul, zero_mul, add_zero, ← ha, ← hb] at h
    rw [← h, hu, hv]
    ring
  have m2 : (m.2 : ℝ) = c * u + d * v := by
    have h := back 1
    rw [prodH, prodH, M00, M01, M10, M11, one, one_apply_eq, one_apply_ne (by decide),
      one_mul, zero_mul, zero_add, ← hc, ← hd] at h
    rw [← h, hu, hv]
    ring
  have hux : u - x * v = (p' - x * q') * w₁ + (p - x * q) * w₂ := by rw [hu, hv]; ring
  clear_value u v
  have e1 : |p' - x * q'| ≤ 1 / q := by
    rw [abs_sub_comm, mul_comm]
    exact err.1
  have e2 : |p - x * q| ≤ 1 / q := by
    rw [abs_sub_comm, mul_comm]
    exact err.2.1
  have huxb : |u - x * v| ≤ 2 * η / q := by
    rw [hux]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul e1 b1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul e2 b2 (abs_nonneg _) (by positivity)
    refine le_trans (add_le_add h1 h2) (le_of_eq ?_)
    ring
  have hvb : |v| ≤ 2 * η * q := by
    rw [hv]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hq'0, abs_of_pos hq0]
    have h1 := mul_le_mul hqq b1 (abs_nonneg _) hq0.le
    have h2 := mul_le_mul_of_nonneg_left b2 hq0.le
    linarith
  have hlin : (m.1 : ℝ) - β * m.2 = (u - x * v) / (c * x + d) := by
    have hβx : β * (c * x + d) = a * x + b := by
      rw [hβ]
      exact div_mul_cancel₀ _ hx
    rw [eq_div_iff hx, m1, m2]
    linear_combination (u - x * v) * hdet - (c * u + d * v) * hβx
  have hlinb : |(m.1 : ℝ) - β * m.2| ≤ 2 * η / q / D := by
    rw [hlin, abs_div]
    exact div_le_div_of_nonneg_right huxb hD0.le
  have hm2b : |(m.2 : ℝ)| ≤ (2 * |c| + 2 * D) * η * q := by
    have e : (m.2 : ℝ) = c * (u - x * v) + (c * x + d) * v := by rw [m2]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, ← hD]
    have h1 : |u - x * v| ≤ 2 * η * q := by
      refine le_trans huxb ?_
      rw [div_le_iff₀ hq0]
      have h3 : 1 ≤ q * q := one_le_mul_of_one_le_of_one_le hq1 hq1
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * η by positivity)
      rw [mul_one, ← mul_assoc] at h4
      exact h4
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    have h3 := mul_le_mul_of_nonneg_left hvb hD0.le
    linarith
  have hm2 : m.2 ≠ 0 := by
    intro h0
    apply hm
    refine Prod.ext ?_ h0
    have h1 := hlinb
    rw [h0, Int.cast_zero, mul_zero, sub_zero] at h1
    have h2 : 2 * η / q / D < 1 := by
      rw [div_lt_one hD0]
      refine lt_of_le_of_lt ?_ hη2
      exact div_le_self (by positivity) hq1
    have h3 : |m.1| < 1 := by exact_mod_cast lt_of_le_of_lt h1 h2
    exact Int.abs_lt_one_iff.1 h3
  -- the rational approximation
  have prod : |(m.2 : ℝ)| * |(m.1 : ℝ) - β * m.2| < ε := by
    have h := mul_le_mul hm2b hlinb (abs_nonneg _) (by positivity)
    refine lt_of_le_of_lt h (lt_of_le_of_lt ?_ hη3)
    have e : (2 * |c| + 2 * D) * η * q * (2 * η / q / D) = K * η * η := by
      rw [hK]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hη1
  have approx : ∀ (P Q : ℤ), 0 < Q → |(Q : ℝ) * β - P| = |(m.1 : ℝ) - β * m.2| →
      (Q : ℝ) = |(m.2 : ℝ)| → False := by
    intro P Q hQ h1 h2
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hQ.le
    have hk0 : 0 < k := by omega
    have h3 := hBA P k hk0
    have hQk : (Q : ℝ) = (k : ℝ) := by rw [hk]; simp
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
    have e : (k : ℝ) ^ 2 * |β - P / k| = (k : ℝ) * |(Q : ℝ) * β - P| := by
      rw [hQk]
      have : (k : ℝ) * β - P = k * (β - P / k) := by field_simp
      rw [this, abs_mul, abs_of_pos hkr]
      ring
    rw [e, h1, ← hQk, h2] at h3
    exact absurd (lt_of_le_of_lt h3 prod) (lt_irrefl _)
  rcases lt_or_gt_of_ne hm2 with h | h
  · refine approx (-m.1) (-m.2) (by omega) ?_ ?_
    · push_cast
      congr 1
      ring
    · rw [abs_of_neg (by exact_mod_cast h)]
      push_cast
      ring
  · refine approx m.1 m.2 h ?_ ?_
    · rw [abs_sub_comm, mul_comm]
    · rw [abs_of_pos (by exact_mod_cast h)]

/-- **The pushforward statement.** For a law on two-digit blocks with uniformly positive
conditional probabilities and a Möbius map `x ↦ (a x + b) / (c x + d)` with `a d - b c ≠ 0`
which is not projectively rational: almost surely `c x + d ≠ 0` and the image of the coded point
`x ∈ F_N` is not badly approximable. -/
theorem ae_mobius_of_branching (hBQ : BenoistQuint) (hN : 2 ≤ N)
    (μ : Measure (ℕ → Fin N × Fin N)) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η)
    (hb : Branching μ η) (a b c d : ℝ) (hdet : a * d - b * c ≠ 0)
    (hrat : ¬ ProjectivelyRational a b c d) :
    ∀ᵐ ω ∂μ, c * pt (flat ω) + d ≠ 0 ∧
      (a * pt (flat ω) + b) / (c * pt (flat ω) + d) ∉ badlyApproximable := by
  have : Nontrivial (Fin N × Fin N) :=
    ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩⟩
  -- the pole
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at hdet
    simp at hdet
  have pole : ∀ᵐ ω ∂μ, c * pt (flat ω) + d ≠ 0 := by
    have hsub : {ω : ℕ → Fin N × Fin N | c * pt (flat ω) + d = 0}.Subsingleton := by
      intro ω h σ h'
      have h1 : c * pt (flat ω) + d = 0 := h
      have h2 : c * pt (flat σ) + d = 0 := h'
      have hc : c ≠ 0 := by
        intro hc
        rw [hc, zero_mul, zero_add] at h1
        exact hcd.elim (fun h => h hc) (fun h => h h1)
      have : pt (flat ω) = pt (flat σ) := mul_left_cancel₀ hc (by linarith)
      exact flat_injective (pt_injective this)
    rw [ae_iff]
    simp only [not_not]
    exact hsub.induction_on (p := fun s => μ s = 0) measure_empty
      fun ω => measure_singleton_eq_zero μ hη hb ω
  -- normalise the determinant, after a sign change of the output if necessary
  obtain ⟨s, hs, hsdet⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (a * d - b * c) := by
    rcases lt_or_gt_of_ne hdet with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  set r : ℝ := √(s * (a * d - b * c)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hsdet
  have hr2 : r ^ 2 = s * (a * d - b * c) := Real.sq_sqrt hsdet.le
  have hs2 : s * s = 1 := by rcases hs with h | h <;> simp [h]
  have hdetH : (!![s * a / r, s * b / r; c / r, d / r] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [det_fin_two_of]
    field_simp
    linear_combination -hr2
  set H : G2 := ⟨_, hdetH⟩ with hH
  have h00 : H.1 0 0 = s * a / r := rfl
  have h01 : H.1 0 1 = s * b / r := rfl
  have h10 : H.1 1 0 = c / r := rfl
  have h11 : H.1 1 1 = d / r := rfl
  have hirr : ((H⁻¹ : G2) : X2) ∉ finiteOrbitPoints := by
    intro h
    have h' : ProjRat H := by
      refine projRat_of_finite_orbit H ?_
      exact h
    obtain ⟨t, ht, p, q, u, v, e1, e2, e3, e4⟩ := h'
    apply hrat
    rw [h00] at e1
    rw [h01] at e2
    rw [h10] at e3
    rw [h11] at e4
    rw [div_eq_iff hr0.ne'] at e1 e2 e3 e4
    refine ⟨t * r, mul_ne_zero ht hr0.ne', (if s = 1 then p else -p),
      (if s = 1 then q else -q), u, v, ?_, ?_, ?_, ?_⟩
    · rcases hs with h | h
      · rw [h] at e1
        rw [ite_eq_left h]
        linear_combination e1
      · rw [h] at e1
        rw [ite_eq_right (by rw [h]; norm_num)]
        push_cast
        linear_combination -e1
    · rcases hs with h | h
      · rw [h] at e2
        rw [ite_eq_left h]
        linear_combination e2
      · rw [h] at e2
        rw [ite_eq_right (by rw [h]; norm_num)]
        push_cast
        linear_combination -e2
    · linear_combination e3
    · linear_combination e4
  filter_upwards [pole, ae_not_isCompact_closure_walk hBQ hN μ hη hb _ hirr] with ω h0 hw
  refine ⟨h0, fun hBA => ?_⟩
  set x := pt (flat ω) with hx
  have hden : H.1 1 0 * x + H.1 1 1 = (c * x + d) / r := by rw [h10, h11]; ring
  have hden0 : H.1 1 0 * x + H.1 1 1 ≠ 0 := by
    rw [hden]; exact div_ne_zero h0 hr0.ne'
  refine not_badly_of_walk H ω hw hden0 ?_
  have e : (H.1 0 0 * x + H.1 0 1) / (H.1 1 0 * x + H.1 1 1)
      = s * ((a * x + b) / (c * x + d)) := by
    rw [hden, h00, h01]
    field_simp
  rw [← hx, e]
  rcases hs with h | h
  · rwa [h, one_mul]
  · rw [h, neg_one_mul]
    exact badlyApproximable_neg (by rwa [neg_neg])

/-! ## The Hausdorff measure -/

/-- **Section 4.** The normalised Hausdorff measure on `F_N` is the image of a law `ν` on
two-digit blocks with uniformly positive conditional probabilities. -/
theorem exists_hausdorff_law (N : ℕ) (hN : 2 ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ dimH (digitSet N) = ENNReal.ofReal δ ∧
      0 < μH[δ] (digitSet N) ∧ μH[δ] (digitSet N) < ⊤ ∧
      ∃ ν : Measure (ℕ → Fin N × Fin N), IsProbabilityMeasure ν ∧
        (∃ η : ℝ, 0 < η ∧ Branching ν η) ∧
        (∀ A, ν A = (μH[δ] (digitSet N))⁻¹ * μH[δ] ((fun ω => pt (flat ω)) '' A)) ∧
        ν.map (fun ω => pt (flat ω))
          = (μH[δ] (digitSet N))⁻¹ • μH[δ].restrict (digitSet N) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨δ, hδ, hdim, hpos, hfin, η, hη, hbr⟩ := digitSet_regular hN 2
  refine ⟨δ, hδ, hdim, hpos, hfin, ?_⟩
  set X : (ℕ → Fin N × Fin N) → ℝ := fun ω => pt (flat ω) with hX
  have hXr : Set.range X = digitSet N := by
    rw [← range_pt]
    exact flat_surjective.range_comp pt
  have hXc : Continuous X := by
    refine continuous_pt.comp (continuous_pi fun i => ?_)
    unfold flat
    split_ifs
    · exact continuous_fst.comp (continuous_apply _)
    · exact continuous_snd.comp (continuous_apply _)
  have hXe : MeasurableEmbedding X :=
    (hXc.isClosedEmbedding (pt_injective.comp flat_injective)).measurableEmbedding
  set T := μH[δ] (digitSet N) with hT
  set ν : Measure (ℕ → Fin N × Fin N) := T⁻¹ • comap X μH[δ] with hν
  have hνs : ∀ A, ν A = T⁻¹ * μH[δ] (X '' A) := fun A => by
    rw [hν, Measure.smul_apply, hXe.comap_apply, smul_eq_mul]
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hνs, Set.image_univ, hXr, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  have img : ∀ (ω : ℕ → Fin N × Fin N) n, X '' cyl ω n = pt '' cyl (flat ω) (2 * n) := by
    intro ω n
    have : flat '' cyl ω n = cyl (flat ω) (2 * n) := by
      ext τ
      constructor
      · rintro ⟨σ, hσ, rfl⟩ i hi
        unfold flat
        rw [hσ (i / 2) (by omega)]
      · intro hτ
        obtain ⟨σ, rfl⟩ := flat_surjective τ
        refine ⟨σ, fun i hi => ?_, rfl⟩
        have h0 := hτ (2 * i) (by omega)
        have h1 := hτ (2 * i + 1) (by omega)
        have u : (2 * i + 1) % 2 = 1 := by omega
        have v : (2 * i + 1) / 2 = i := by omega
        simp [flat, u, v] at h0 h1
        exact Prod.ext h0 h1
    rw [← this, Set.image_image]
  have hbν : Branching ν η := by
    intro ω n e
    set σ := Function.update ω n e with hσ
    have hagree : ∀ i < n, σ i = ω i := fun i hi => Function.update_of_ne (by omega) _ _
    have h1 : cyl ω n = cyl σ n := by
      ext z
      exact ⟨fun h i hi => (h i hi).trans (hagree i hi).symm,
        fun h i hi => (h i hi).trans (hagree i hi)⟩
    have h2 : cyl ω n ∩ {z | z n = e} = cyl σ (n + 1) := by
      rw [h1]
      have hn : σ n = e := by simp [hσ]
      ext z
      constructor
      · rintro ⟨h, h'⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h i hi
        · rw [hn]; exact h'
      · intro h
        exact ⟨fun i hi => h i (by omega), by rw [← hn]; exact h n (by omega)⟩
    rw [h2, h1, hνs, hνs, img, img, Nat.mul_succ, ← mul_assoc, mul_comm (ENNReal.ofReal η),
      mul_assoc]
    exact mul_le_mul_right (hbr (flat σ) (2 * n)) _
  refine ⟨ν, hprob, ⟨η, hη, hbν⟩, hνs, ?_⟩
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hXc.measurable hB, hνs, Measure.smul_apply, Measure.restrict_apply hB,
    smul_eq_mul, Set.image_preimage_eq_inter_range, hXr]

/-- **Möbius images.** `μH[δ] (H(F_N) ∩ BA) = 0`, where `δ = dim_H F_N`, for every real Möbius
map `H` with nonzero determinant which is not projectively rational (the pole is excluded). -/
theorem mobius_image (hBQ : BenoistQuint) (N : ℕ) (hN : 2 ≤ N) (a b c d : ℝ)
    (hdet : a * d - b * c ≠ 0) (hrat : ¬ ProjectivelyRational a b c d) :
    μH[(dimH (digitSet N)).toReal]
      (((fun x : ℝ => (a * x + b) / (c * x + d)) '' {x | x ∈ digitSet N ∧ c * x + d ≠ 0})
        ∩ badlyApproximable) = 0 := by
  obtain ⟨δ, hδ, hdim, hpos, hfin, ν, hprob, ⟨η, hη, hbν⟩, hνs, -⟩ := exists_hausdorff_law N hN
  rw [hdim, ENNReal.toReal_ofReal hδ.le]
  set X : (ℕ → Fin N × Fin N) → ℝ := fun ω => pt (flat ω) with hX
  have hXr : Set.range X = digitSet N := by
    rw [← range_pt]
    exact flat_surjective.range_comp pt
  have hae := ae_mobius_of_branching hBQ hN ν hη hbν a b c d hdet hrat
  set f : ℝ → ℝ := fun x => (a * x + b) / (c * x + d) with hf
  set E : Set (ℕ → Fin N × Fin N) := {ω | c * X ω + d ≠ 0 ∧ f (X ω) ∈ badlyApproximable}
  have hE : μH[δ] (X '' E) = 0 := by
    have h0 : ν E = 0 := by
      have hsub : E ⊆ {ω | ¬ (c * pt (flat ω) + d ≠ 0 ∧
          (a * pt (flat ω) + b) / (c * pt (flat ω) + d) ∉ badlyApproximable)} :=
        fun ω hω h => h.2 hω.2
      exact measure_mono_null hsub (ae_iff.1 hae)
    rw [hνs] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ENNReal.inv_ne_zero.2 hfin.ne)
  set piece : ℕ → Set ℝ := fun k => X '' E ∩ {x | 1 / ((k : ℝ) + 1) ≤ |c * x + d|} with hpiece
  have hcover : (f '' {x | x ∈ digitSet N ∧ c * x + d ≠ 0}) ∩ badlyApproximable
      ⊆ ⋃ k, f '' piece k := by
    rintro _ ⟨⟨x, ⟨hx, hx0⟩, rfl⟩, hBA⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hx0)
    rw [← hXr] at hx
    obtain ⟨ω, rfl⟩ := hx
    exact Set.mem_iUnion.2 ⟨k, _, ⟨⟨ω, ⟨hx0, hBA⟩, rfl⟩, hk.le⟩, rfl⟩
  refine measure_mono_null hcover (measure_iUnion_null fun k => ?_)
  set C : ℝ := |a * d - b * c| * ((k : ℝ) + 1) ^ 2 with hC
  have hlip : LipschitzOnWith C.toNNReal f (piece k) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hx' : 1 / ((k : ℝ) + 1) ≤ |c * x + d| := hx.2
    have hy' : 1 / ((k : ℝ) + 1) ≤ |c * y + d| := hy.2
    have hx0 : c * x + d ≠ 0 := abs_pos.1 (lt_of_lt_of_le hk0 hx')
    have hy0 : c * y + d ≠ 0 := abs_pos.1 (lt_of_lt_of_le hk0 hy')
    have e : f x - f y = (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
      simp only [hf]
      rw [div_sub_div _ _ hx0 hy0]
      ring
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, e, abs_div, abs_mul,
      abs_mul, div_le_iff₀ (mul_pos (abs_pos.2 hx0) (abs_pos.2 hy0))]
    have h1 := mul_le_mul hx' hy' hk0.le (abs_nonneg _)
    have h2 : 1 ≤ ((k : ℝ) + 1) ^ 2 * (|c * x + d| * |c * y + d|) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((k : ℝ) + 1))
      have h4 : ((k : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1))) = 1 := by
        field_simp
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (abs_nonneg (a * d - b * c)) (abs_nonneg (x - y)))
    rw [mul_one] at h5
    refine le_trans h5 (le_of_eq ?_)
    rw [hC]; ring
  have h := hlip.hausdorffMeasure_image_le hδ.le
  rw [measure_mono_null (Set.inter_subset_left) hE, mul_zero] at h
  exact le_antisymm h zero_le

/-- **The main theorem.** For `N ≥ 2`, `δ = dim_H F_N` and every irrational `θ`,
`μH[δ] ((F_N + θ) ∩ BA) = 0`, given the Benoist–Quint theorem. -/
theorem irrational_translate (hBQ : BenoistQuint) (N : ℕ) (hN : 2 ≤ N) (θ : ℝ)
    (hθ : Irrational θ) :
    μH[(dimH (digitSet N)).toReal]
      (((fun x : ℝ => x + θ) '' digitSet N) ∩ badlyApproximable) = 0 := by
  have hrat : ¬ ProjectivelyRational 1 θ 0 1 := by
    rintro ⟨t, ht, p, q, r, s, h1, h2, -, -⟩
    apply hθ
    refine ⟨q / p, ?_⟩
    have hp : (p : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at h1
      exact one_ne_zero h1
    rw [h2, Rat.cast_div, div_eq_iff hp]
    linear_combination (q : ℝ) * h1
  have h := mobius_image hBQ N hN 1 θ 0 1 (by norm_num) hrat
  simpa using h

end SimmonsWeissHausdorff

namespace SimmonsWeissHausdorff

/-- Nonvacuity: every translate of `F_N` has positive finite measure in the same dimension. -/
theorem translate_measure_pos (N : ℕ) (hN : 2 ≤ N) (θ : ℝ) :
    0 < μH[(dimH (digitSet N)).toReal] ((fun x : ℝ => x + θ) '' digitSet N) ∧
      μH[(dimH (digitSet N)).toReal] ((fun x : ℝ => x + θ) '' digitSet N) < ⊤ := by
  obtain ⟨δ, hδ, hdim, hpos, hfin, -⟩ := digitSet_regular hN 0
  rw [hdim, ENNReal.toReal_ofReal hδ.le]
  have h := (IsometryEquiv.addRight θ).hausdorffMeasure_image δ (digitSet N)
  have e : (IsometryEquiv.addRight θ : ℝ → ℝ) = fun x => x + θ := rfl
  rw [e] at h
  rw [h]
  exact ⟨hpos, hfin⟩

/-- The non-badly-approximable points of an irrational translate carry all of its measure. -/
theorem irrational_translate_full (hBQ : BenoistQuint) (N : ℕ) (hN : 2 ≤ N) (θ : ℝ)
    (hθ : Irrational θ) :
    μH[(dimH (digitSet N)).toReal]
        (((fun x : ℝ => x + θ) '' digitSet N) \ badlyApproximable)
      = μH[(dimH (digitSet N)).toReal] ((fun x : ℝ => x + θ) '' digitSet N) :=
  measure_sdiff_null' (irrational_translate hBQ N hN θ hθ)

/-- Test of the definition: no rational is badly approximable. -/
theorem ratCast_not_badlyApproximable (r : ℚ) : (r : ℝ) ∉ badlyApproximable := by
  rintro ⟨ε, hε, h⟩
  have h1 := h r.num r.den r.den_pos
  rw [← Rat.cast_def, sub_self, abs_zero, mul_zero] at h1
  linarith

/-- Test of the definition: `F_N` lies in `(0, 1)`. -/
theorem digitSet_subset_Ioo (N : ℕ) : digitSet N ⊆ Set.Ioo 0 1 := by
  rintro x ⟨a, ha, hx⟩
  have hp : Pos a := fun i => (ha i).1
  rw [tendsto_nhds_unique hx (tendsto_conv hp)]
  exact ⟨val_pos hp, val_lt_one hp⟩

end SimmonsWeissHausdorff
