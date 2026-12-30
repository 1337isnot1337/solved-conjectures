import Conjectures.ContinuedFractionPatternsMultiples.UPairs
import Conjectures.ContinuedFractionPatternsMultiples.Horizontal
import Conjectures.ContinuedFractionPatternsMultiples.Uniform

/-!
# The uniform theorem through an improved Dirichlet theorem

`POWERS.md` Section 1, for the exponent `k = 1`, where it proves the theorem of `UNIFORM.md`. The
cited Theorem 1.8 of Einsiedler and Lindenstrauss gives, at every scale `X_i`, a multiplier
`(j + 1)! r²` with a bounded `r` and a vector of the lattice (4) of bounded length and coordinate
product at most `1 / (j + 1)`. Made primitive and used as a first basis vector, it gives a flat
pair in the growing windows, and Sections 4–6 of the recurrence proof give the contradiction.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix
open QueffelecContinuedFractionNormal

/-- **Einsiedler and Lindenstrauss, Theorem 1.8** (an improved Dirichlet-type theorem): for every
`ε > 0` and integer `ℓ > 0` there is `N` such that for every real `α` and every `Q > 10` there
are positive integers `n ≤ N` and `q ≤ Q` with `‖q n^{2ℓ} α‖ ≤ min(ε / q, (1 + ε) / Q)`, the
distance to the nearest integer being written with an integer `p`. -/
def ELTheorem18 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 0 < ℓ → ∃ N : ℕ, ∀ α Q : ℝ, 10 < Q →
    ∃ n q : ℕ, 1 ≤ n ∧ n ≤ N ∧ 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
      ∃ p : ℤ, |(q : ℝ) * (n : ℝ) ^ (2 * ℓ) * α - p| ≤ min (ε / q) ((1 + ε) / Q)

theorem continuous_a : Continuous a := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [a] <;> fun_prop

/-- **A flat matrix from a good approximation.** If `q ≤ X` and `‖q β‖ ≤ min(ε / q, (1+ε) / X)`
with `ε = 1 / (j + 1)`, then for some time shift `σ ∈ [-log 2, log(n / c)]` some integral basis
gives a matrix (4) at time `log X + σ` that is flat. -/
theorem flat_point {c β X : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) (hbad : Bad (c / n) β)
    (hβ : Irrational β) {j : ℕ} {q : ℕ} (hq1 : 1 ≤ q) (hqX : (q : ℝ) ≤ X) {p : ℤ}
    (hp : |(q : ℝ) * β - p| ≤ min ((1 / ((j : ℝ) + 1)) / q) ((1 + 1 / ((j : ℝ) + 1)) / X)) :
    ∃ σ ∈ Icc (-Real.log 2) (Real.log (n / c)), ∃ L ∈ Γ,
      (a (Real.log X + σ) * U (-β) * toR L, toP L) ∈ Flat j := by
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hX0 : 0 < X := hq0.trans_le hqX
  -- the primitive vector
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  set d : ℕ := Int.gcd p q
  have hd : 0 < d := Int.gcd_pos_of_ne_zero_right _ hqz
  set p' : ℤ := p / d
  set q' : ℤ := (q : ℤ) / d
  have hpd : p = p' * d := (Int.ediv_mul_cancel (Int.gcd_dvd_left p q)).symm
  have hqd : (q : ℤ) = q' * d := (Int.ediv_mul_cancel (Int.gcd_dvd_right p q)).symm
  have hcop : IsCoprime p' q' := Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hd)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq'pos : 0 < q' := by
    have : (0 : ℤ) < q' * d := by rw [← hqd]; exact_mod_cast hq1
    exact pos_of_mul_pos_left this (by positivity)
  have hq'r : (0 : ℝ) < q' := by exact_mod_cast hq'pos
  have hqdr : (q : ℝ) = q' * d := by exact_mod_cast hqd
  have hpdr : (p : ℝ) = p' * d := by exact_mod_cast hpd
  set e' : ℝ := p' - β * q'
  have he : (q : ℝ) * β - p = -(d * e') := by rw [hqdr, hpdr]; simp only [e']; ring
  have he' : e' ≠ 0 := by
    intro h
    apply hβ
    refine ⟨(p' : ℚ) / q', ?_⟩
    push_cast
    rw [div_eq_iff hq'r.ne']
    simp only [e'] at h
    linarith
  have hepos : 0 < |e'| := abs_pos.2 he'
  have habs : |(q : ℝ) * β - p| = d * |e'| := by
    rw [he, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < d)]
  rw [habs] at hp
  have hp1 : d * |e'| ≤ ε / q := hp.trans (min_le_left _ _)
  have hp2 : d * |e'| ≤ (1 + ε) / X := hp.trans (min_le_right _ _)
  obtain ⟨L, hL, hdet, h00, h01, h01', h10⟩ := exists_unit_basis hcop he'
  -- the time shift
  set σ := -Real.log |e'| - Real.log X
  have hσt : Real.log X + σ = -Real.log |e'| := by simp only [σ]; ring
  have hlog : σ = -Real.log (|e'| * X) := by
    simp only [σ]; rw [Real.log_mul hepos.ne' hX0.ne']; ring
  have hup : |e'| * X ≤ 2 := by
    have : |e'| ≤ (1 + ε) / X := le_trans (le_mul_of_one_le_left hepos.le hd') hp2
    rw [le_div_iff₀ hX0] at this; linarith
  have hlow : c / n ≤ |e'| * X := by
    have h1 := hbad q'.toNat (by omega) p'
    have hc' : ((q'.toNat : ℕ) : ℝ) = q' := by exact_mod_cast Int.toNat_of_nonneg hq'pos.le
    rw [hc', show (q' : ℝ) * β - p' = -e' by simp only [e']; ring, abs_neg] at h1
    have hq'X : (q' : ℝ) ≤ X := by
      refine le_trans ?_ hqX; rw [hqdr]; exact le_mul_of_one_le_right hq'r.le hd'
    calc c / n ≤ q' * |e'| := h1
      _ ≤ X * |e'| := mul_le_mul_of_nonneg_right hq'X hepos.le
      _ = |e'| * X := mul_comm _ _
  have hcn : 0 < c / n := div_pos hc (by exact_mod_cast hn)
  refine ⟨σ, ⟨?_, ?_⟩, L, hL, ?_⟩
  · rw [hlog, neg_le_neg_iff]; exact Real.log_le_log (by positivity) hup
  · rw [hlog, show (n : ℝ) / c = (c / n)⁻¹ by rw [inv_div], Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hcn hlow
  · rw [hσt]
    refine ⟨⟨⟨⟨⟨h00, h01⟩, h01'.le⟩, ?_⟩, det_pair _ β hdet⟩, toP_integral hL⟩
    show |(a (-Real.log |(p' : ℝ) - β * q'|) * U (-β) * toR L) 1 0| ≤ 1 / ((j : ℝ) + 1)
    rw [h10, abs_of_pos hq'r]
    have h3 : (q' : ℝ) * |e'| ≤ q * (d * |e'|) := by
      rw [hqdr]
      have hdd : (1 : ℝ) ≤ d * d := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hdd (mul_nonneg hq'r.le hepos.le)]
    have h4 : (q : ℝ) * (d * |e'|) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hp1 hq0.le
      rwa [mul_div_cancel₀ _ hq0.ne'] at this
    exact h3.trans h4

/-- **Flat pairs in the windows.** Under the cited Theorem 1.8, for every `j` some multiple `n`
of `(j + 1)!` has a flat pair in the windows. -/
theorem exists_flat_PU (hEL : ELTheorem18) {c : ℝ} (hc : 0 < c) {αs Xs : ℕ → ℝ}
    (hb : ∀ i, Bad c (αs i)) (hX : ∀ i, 10 < Xs i) (j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (j + 1).factorial ∣ n ∧ ∃ z, z ∈ PU αs Xs n ∧ z ∈ Flat j := by
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  obtain ⟨H, hH⟩ := hEL ε (by positivity) 1 one_pos
  choose r q hr1 hrH hq1 hqX p hp using fun i => hH (((j + 1).factorial : ℕ) * αs i) (Xs i) (hX i)
  -- a bounded multiplier used infinitely often
  obtain ⟨r₀, -, hfreq⟩ : ∃ r₀ ∈ Finset.Icc 1 H, ∃ᶠ i in atTop, r i = r₀ := by
    by_contra h
    push Not at h
    have : ∀ᶠ i in atTop, ∀ r₀ ∈ Finset.Icc 1 H, r i ≠ r₀ :=
      (Filter.eventually_all_finset _).2 fun r₀ hr₀ => (h r₀ hr₀).mono fun i hi => hi
    obtain ⟨i, hi⟩ := this.exists
    exact hi _ (Finset.mem_Icc.2 ⟨hr1 i, hrH i⟩) rfl
  have hα : ∀ i, Irrational (αs i) := fun i => irrational_of_bad hc (hb i)
  set n : ℕ := (j + 1).factorial * r₀ ^ 2
  have hr₀ : 0 < r₀ := by
    obtain ⟨i, hi⟩ := hfreq.exists; rw [← hi]; exact hr1 i
  have hn : 0 < n := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hr₀ 2)
  refine ⟨n, hn, dvd_mul_right _ _, ?_⟩
  -- the flat matrices
  have hdat : ∀ i, r i = r₀ → ∃ σ ∈ Icc (-Real.log 2) (Real.log (n / c)), ∃ L ∈ Γ,
      (a (Real.log (Xs i) + σ) * U (-(n * αs i)) * toR L, toP L) ∈ Flat j := by
    intro i hi
    have e : (q i : ℝ) * (r i : ℝ) ^ (2 * 1) * (((j + 1).factorial : ℕ) * αs i) =
        q i * (n * αs i) := by
      rw [hi]; simp only [n]; push_cast; ring
    have hpi := hp i
    rw [e] at hpi
    exact flat_point hc hn (bad_mul (hb i) hn) ((hα i).natCast_mul hn.ne') (hq1 i) (hqX i) hpi
  choose! σ hσ L hL hflat using hdat
  set P : ℕ → ℝ × Pair := fun i =>
    (σ i, (a (Real.log (Xs i) + σ i) * U (-(n * αs i)) * toR (L i), toP (L i)))
  set K : Set (ℝ × Pair) := Icc (-Real.log 2) (Real.log (n / c)) ×ˢ Flat j
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Kset).of_isClosed_subset (isClosed_Icc.prod (isClosed_Flat j))
      (prod_mono subset_rfl (Flat_sub_K j))
  set F := atTop ⊓ 𝓟 {i | r i = r₀}
  have : F.NeBot := frequently_iff_neBot.1 hfreq
  have hPK : Filter.map P F ≤ 𝓟 K :=
    tendsto_principal.2 <| eventually_inf_principal.2 (Eventually.of_forall fun i hi => ⟨hσ i hi, hflat i hi⟩)
  obtain ⟨⟨s₀, z₀⟩, hzK, hcl⟩ := hK.exists_mapClusterPt hPK
  refine ⟨z₀, ⟨s₀, fun I => mem_closure_iff_nhds.2 fun O hO => ?_⟩, hzK.2⟩
  -- moving the time shift to `s₀`
  set φ : ℝ × Pair → Pair := fun x => (a (s₀ - x.1) * x.2.1, x.2.2)
  have hφ : Continuous φ :=
    ((continuous_a.comp (continuous_const.sub continuous_fst)).matrix_mul
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hφ0 : φ (s₀, z₀) = z₀ := by simp [φ, a_zero]
  have hO' : φ ⁻¹' O ∈ 𝓝 (s₀, z₀) := hφ.continuousAt.preimage_mem_nhds (by rwa [hφ0])
  have h1 := frequently_inf_principal.1 (hcl.frequently hO')
  obtain ⟨i, ⟨hri, hiO⟩, hiI⟩ := (h1.and_eventually (eventually_ge_atTop I)).exists
  refine ⟨φ (P i), hiO, i, hiI, L i, hL i hri, ?_⟩
  simp only [φ, P, Prod.mk.injEq, and_true]
  rw [show a (s₀ - σ i) * (a (Real.log (Xs i) + σ i) * U (-(n * αs i)) * toR (L i)) =
      a (s₀ - σ i) * a (Real.log (Xs i) + σ i) * U (-(n * αs i)) * toR (L i) by
    simp only [Matrix.mul_assoc], a_add]
  congr 3; ring

/-- **The uniform theorem for `M = 1`**, conditional on the cited Theorem 1.8. -/
theorem uniform_one_of_EL (hEL : ELTheorem18) {c : ℝ} (hc : 0 < c) {k : ℕ} {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) : UniformStatement c 1 w := by
  by_contra hU
  -- a failing number and scale for every `i`
  have hfail : ∀ i : ℕ, ∃ α X : ℝ, Bad c α ∧ Real.exp (2 * ((i : ℝ) + 2)) ≤ X ∧
      ∀ n : ℕ, 0 < n → n ≤ i + 1 → ∀ m : ℕ,
        Real.exp (-((i + 1 : ℕ) : ℝ)) * X ≤ convDen (n * α) m →
        (convDen (n * α) m : ℝ) ≤ Real.exp ((i + 1 : ℕ) : ℝ) * X → ¬ Occurs (n * α) w m := by
    intro i
    by_contra hi
    apply hU
    refine ⟨i + 1, i + 1, by omega, by omega, Real.exp (2 * ((i : ℝ) + 2)),
      by simp only [Real.one_lt_exp_iff]; positivity, fun α hb X hX => ?_⟩
    by_contra hne
    exact hi ⟨α, X, hb, hX, fun n hn hnN m hlo hhi hocc =>
      hne ⟨n, hn, hnN, one_dvd n, m, hlo, hhi, hocc⟩⟩
  choose αs Xs hb hX hF using hfail
  have hX10 : ∀ i, 10 < Xs i := by
    intro i
    refine lt_of_lt_of_le ?_ (hX i)
    have h4 : Real.exp 4 ≤ Real.exp (2 * ((i : ℝ) + 2)) :=
      Real.exp_le_exp.2 (by nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
    have h5 : (10 : ℝ) < Real.exp 4 := by
      have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      calc (10 : ℝ) < 2.7 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 :=
          pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 4
    linarith
  have hXpos : ∀ i, 0 < Xs i := fun i => by linarith [hX10 i]
  have hlog : Tendsto (fun i => Real.log (Xs i)) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [Real.le_log_iff_exp_le (hXpos i)]
    exact (Real.exp_le_exp.2 (by linarith)).trans (hX i)
  have hQ := ops_PU hc hb hlog
  obtain ⟨r₁, r₂, h1, h12, hcyl⟩ := exists_interval (pos_ofFn hw)
  obtain ⟨hav, havW⟩ := avoid_of_Vset (Q := PU αs Xs) h1 h12 fun n z hn hz =>
    PU_avoid hc hb hXpos h1 hcyl hF hn hz
  exact flat_contradiction hQ hav havW (exists_flat_PU hEL hc hb hX10)

/-- **The theorem of `UNIFORM.md`**, conditional on the cited Theorem 1.8 of Einsiedler and
Lindenstrauss: for every `c > 0`, positive integer `M` and finite word `w` of positive integers
there are `N, L ≥ 1` and `X₀ > 1` such that for every `α` with `q ‖q α‖ ≥ c` and every
`X ≥ X₀` some positive multiple `n ≤ N` of `M` has an occurrence of `w` following a convergent
denominator in `[e^{-L} X, e^L X]`. -/
theorem uniform_of_EL (hEL : ELTheorem18) {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M) {k : ℕ}
    {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) : UniformStatement c M w := by
  have hcM : 0 < c / M := div_pos hc (by exact_mod_cast hM)
  obtain ⟨N, L, hN, hL, X₀, hX₀, hU⟩ := uniform_one_of_EL hEL hcM hw
  refine ⟨N * M, L, Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hN hM).ne', hL, X₀, hX₀,
    fun α hb X hX => ?_⟩
  obtain ⟨n, hn, hnN, -, i, hlo, hhi, hocc⟩ := hU (M * α) (bad_mul hb hM) X hX
  have e : ((n * M : ℕ) : ℝ) * α = n * (M * α) := by push_cast; ring
  refine ⟨n * M, Nat.mul_pos hn hM, Nat.mul_le_mul_right _ hnN, dvd_mul_left _ _, i, ?_, ?_, ?_⟩
  · rw [e]; exact hlo
  · rw [e]; exact hhi
  · rw [e]; exact hocc

open Finset in
open scoped Classical in
/-- **The Corollary of `UNIFORM.md`**, conditional on the cited Theorem 1.8: there are `N` and
`η > 0`, depending only on `c, M, w`, such that for each `α` with `q ‖q α‖ ≥ c` one fixed positive
multiple `n ≤ N` of `M` has, for infinitely many `r`, at least `η r` occurrences of `w` starting at
the indices `1 ≤ i ≤ r`. -/
theorem upper_frequency_of_EL (hEL : ELTheorem18) {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ α : ℝ, Bad c α → ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ M ∣ n ∧
      ∃ᶠ r in atTop, η * r ≤ (#{i ∈ Finset.Icc 1 r | Occurs (n * α) w (i - 1)} : ℝ) :=
  upper_frequency_of_uniform hc (uniform_of_EL hEL hc hM hw)

end ContinuedFractionPatternsMultiples
