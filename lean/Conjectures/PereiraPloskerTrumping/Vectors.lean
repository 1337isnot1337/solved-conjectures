module

public import Conjectures.PereiraPloskerTrumping.Counterexample
public import Conjectures.PereiraPloskerTrumping.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # The counterexample as a difference of power sums of two probability vectors -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset

namespace PereiraPloskerTrumping

/-! ### Two probability vectors with prescribed integer differences of multiplicities -/

/-- `p n` copies of `v n` for every `n`, followed by the entries `r / 2^(j+1)`. -/
noncomputable def padded (p : ℕ → ℕ) (v : ℕ → ℝ) (r : ℝ) : (Σ n, Fin (p n)) ⊕ ℕ → ℝ :=
  Sum.elim (fun i => v i.1) fun j => r * (1 / 2) ^ (j + 1)

lemma padded_isProb {p : ℕ → ℕ} {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) {r : ℝ} (hr : 0 < r)
    (hs : Summable fun n => (p n : ℝ) * v n) (h1 : ∑' n, (p n : ℝ) * v n + r = 1) :
    IsProb (padded p v r) ∧ ∀ i, 0 < padded p v r i := by
  have hpos : ∀ i, 0 < padded p v r i := by
    rintro (i | j)
    · exact hv _
    · change 0 < r * (1 / 2) ^ (j + 1); positivity
  refine ⟨⟨fun i => (hpos i).le, ?_⟩, hpos⟩
  rw [← h1]
  refine HasSum.sum (sigma_const (fun n => (hv n).le) hs) ?_
  have h := (hasSum_geometric_two.mul_left (r * (1 / 2)))
  rw [show r * (1 / 2) * 2 = r by ring] at h
  refine h.congr_fun fun j => ?_
  change r * (1 / 2) ^ (j + 1) = _
  rw [pow_succ]; ring

lemma padded_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℕ → ℕ} {v : ℕ → ℝ} {r : ℝ} {f : ℝ → E} (h : Summable fun i => f (padded p v r i)) :
    (Summable fun n => (p n : ℝ) • f (v n)) ∧ ∑' i, f (padded p v r i) =
      ∑' n, (p n : ℝ) • f (v n) + ∑' j : ℕ, f (r * (1 / 2) ^ (j + 1)) := by
  have hl : Summable fun i : Σ n, Fin (p n) => f (v i.1) := h.comp_injective Sum.inl_injective
  have hr : Summable fun j : ℕ => f (r * (1 / 2) ^ (j + 1)) := h.comp_injective Sum.inr_injective
  have e : ∀ n, ∑' _ : Fin (p n), f (v n) = (p n : ℝ) • f (v n) := fun n => by
    rw [tsum_fintype, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  constructor
  · simpa only [e] using hl.sigma
  · have h2 := (HasSum.sum (f := fun i => f (padded p v r i)) hl.hasSum hr.hasSum).tsum_eq
    rw [h2, hl.tsum_sigma]
    simp only [e]

/-- Integer coefficients `z n` at values `v n`, of total signed mass zero and small total mass, are
the differences of the multiplicities in two probability vectors with positive entries. -/
theorem exists_vectors (z : ℕ → ℤ) (v : ℕ → ℝ) (hv : ∀ n, 0 < v n)
    (hs : Summable fun n => |(z n : ℝ) * v n|) (h0 : ∑' n, (z n : ℝ) * v n = 0)
    (h1 : ∑' n, |(z n : ℝ) * v n| < 1) :
    ∃ x y : ℕ → ℝ, IsProb x ∧ IsProb y ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E),
        (Summable fun i => f (x i)) → (Summable fun i => f (y i)) →
        ∑' i, f (y i) - ∑' i, f (x i) = ∑' n, (z n : ℝ) • f (v n) := by
  set p : ℕ → ℕ := fun n => (z n).toNat
  set q : ℕ → ℕ := fun n => (-z n).toNat
  have hpq : ∀ n, (z n : ℝ) = p n - q n := fun n => by
    have : z n = ((z n).toNat : ℤ) - ((-z n).toNat : ℤ) := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  have hle : ∀ (m : ℕ → ℕ), (∀ n, (m n : ℤ) ≤ |z n|) → ∀ n, (m n : ℝ) * v n ≤ |(z n : ℝ) * v n| :=
    fun m hm n => by
      rw [abs_mul, abs_of_pos (hv n)]
      refine mul_le_mul_of_nonneg_right ?_ (hv n).le
      exact_mod_cast hm n
  have hp := hle p fun n => by
    have := le_abs_self (z n); have := abs_nonneg (z n)
    change (((z n).toNat : ℕ) : ℤ) ≤ _; omega
  have hq := hle q fun n => by
    have := neg_le_abs (z n); have := abs_nonneg (z n)
    change (((-z n).toNat : ℕ) : ℤ) ≤ _; omega
  have hps : Summable fun n => (p n : ℝ) * v n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hv n).le) hp hs
  have hqs : Summable fun n => (q n : ℝ) * v n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hv n).le) hq hs
  have heq : ∑' n, (p n : ℝ) * v n = ∑' n, (q n : ℝ) * v n := by
    rw [← sub_eq_zero, ← hps.tsum_sub hqs, ← h0]
    exact tsum_congr fun n => by rw [hpq]; ring
  have hlt : ∑' n, (p n : ℝ) * v n < 1 := (hps.tsum_le_tsum hp hs).trans_lt h1
  set r := 1 - ∑' n, (p n : ℝ) * v n with hr
  have hr0 : 0 < r := sub_pos.2 hlt
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := (Σ n, Fin (q n)) ⊕ ℕ)
  obtain ⟨e'⟩ := nonempty_equiv_of_countable (α := ℕ) (β := (Σ n, Fin (p n)) ⊕ ℕ)
  obtain ⟨x1, x2⟩ := padded_isProb (p := q) hv hr0 hqs (by rw [← heq, hr]; ring)
  obtain ⟨y1, y2⟩ := padded_isProb (p := p) hv hr0 hps (by rw [hr]; ring)
  refine ⟨padded q v r ∘ e, padded p v r ∘ e', ⟨fun i => x1.1 _, e.hasSum_iff.2 x1.2⟩,
    ⟨fun i => y1.1 _, e'.hasSum_iff.2 y1.2⟩, fun i => x2 _, fun i => y2 _, ?_⟩
  intro E _ _ _ f hx hy
  have hx' := (e.summable_iff (f := fun i => f (padded q v r i))).1 hx
  have hy' := (e'.summable_iff (f := fun i => f (padded p v r i))).1 hy
  obtain ⟨a1, a2⟩ := padded_tsum hx'
  obtain ⟨b1, b2⟩ := padded_tsum hy'
  simp only [Function.comp_apply]
  rw [e.tsum_eq fun i => f (padded q v r i), e'.tsum_eq fun i => f (padded p v r i), a2, b2,
    add_sub_add_right_eq_sub, ← b1.tsum_sub a1]
  exact tsum_congr fun n => by rw [hpq, sub_smul]

/-! ### The coefficients are integers and small -/

namespace Weights

variable (W : Weights)

lemma four_pow_big (k : ℕ) : 8 * k + 15 ≤ 4 * len k := by
  induction k with
  | zero => simp [len]
  | succ k ih => rw [len_succ]; omega

lemma cc_int (n : ℕ) : ∃ z : ℤ, W.cc n * 16 ^ n = z := by
  rcases lt_or_ge n 4 with h | h
  · interval_cases n
    · exact ⟨1, by norm_num [cc]⟩
    · exact ⟨-16, by norm_num [cc]⟩
    · exact ⟨0, by norm_num [cc]⟩
    · exact ⟨0, by norm_num [cc]⟩
  · obtain ⟨k, h1, h2⟩ := exists_block h
    obtain ⟨e, he, hw⟩ := W.dyadic k
    have hb := four_pow_big k
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show e + 4 * (k + 1) ≤ 4 * n by omega)
    have hL : (len k : ℝ) ^ 2 = 2 ^ (4 * (k + 1)) := by
      unfold len; push_cast
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
    have h16 : (16 : ℝ) ^ n = 2 ^ e * 2 ^ (4 * (k + 1)) * 2 ^ m := by
      rw [← pow_add, ← pow_add, ← hm, pow_mul]; norm_num
    have key : W.wt k * (1 / (len k : ℝ) ^ 2) * 16 ^ n = 2 ^ m := by
      rw [hw, hL, h16, one_div_pow]; field_simp
    rw [W.cc_block h1 h2]
    refine ⟨(-1) ^ k * 2 ^ m * (if n < 2 * len k then 1 else if n < 3 * len k then -1 else 0), ?_⟩
    push_cast
    rw [← key]
    ring

lemma abs_sum_le (K : ℕ) : ∑ n ∈ range (len K), |W.cc n| ≤ 3 - 1 / (len K : ℝ) := by
  induction K with
  | zero =>
    rw [show len 0 = 4 from rfl, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    norm_num [cc]
  | succ K ih =>
    have hL : (0 : ℝ) < len K := by exact_mod_cast len_pos K
    have hw0 := (W.wt_pos K).le
    have hw := W.wt_le K
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le _)
      (show len K ≤ len (K + 1) by rw [len_succ]; omega), ← range_eq_Ico, len_succ]
    have hblock : ∑ n ∈ Finset.Ico (len K) (4 * len K), |W.cc n| ≤ 2 * W.wt K * (1 / (len K : ℝ)) := by
      refine (sum_le_sum fun n hn => W.abs_cc_block (Finset.mem_Ico.1 hn).1
        (Finset.mem_Ico.1 hn).2).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : ((Finset.Ico (len K) (4 * len K)).filter fun n => n < 3 * len K).card ≤
          2 * len K := by
        refine (card_le_card (t := Finset.Ico (len K) (3 * len K)) fun n hn => ?_).trans ?_
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢; omega
        · rw [Nat.card_Ico]; omega
      calc _ ≤ ((2 * len K : ℕ) : ℝ) * (W.wt K * (1 / (len K : ℝ) ^ 2)) := by gcongr
        _ = _ := by push_cast; field_simp
    have h1 : 0 < 1 / (len K : ℝ) := by positivity
    have h2 : 2 * W.wt K * (1 / (len K : ℝ)) ≤ 1 / 40 * (1 / (len K : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) h1.le
    have h3 : 1 / ((4 * len K : ℕ) : ℝ) = 1 / 4 * (1 / (len K : ℝ)) := by push_cast; field_simp
    rw [h3]; linarith

lemma abs_tsum_le' : ∑' n, |W.cc n| ≤ 3 :=
  le_of_tendsto (W.cc_summable.hasSum.tendsto_sum_nat.comp len_tendsto)
    (Eventually.of_forall fun K => (W.abs_sum_le K).trans (by
      have : (0 : ℝ) ≤ 1 / len K := by positivity
      linarith))

lemma ZZ_atom_sum : ∑' n, W.ZZ.atom n = 0 := by
  have h1 := W.ZZ.evalC_ofReal 1
  rw [Complex.ofReal_one, W.ZZ_one] at h1
  have h2 := W.ZZ.eval_eq 0
  rw [add_zero] at h2
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h2
  rw [← h2]; exact_mod_cast h1.symm

lemma ZZ_coeff_int (n : ℕ) : ∃ z : ℤ, W.ZZ.coeff n = z := by
  obtain ⟨z, hz⟩ := W.cc_int n
  refine ⟨z, ?_⟩
  rw [← hz]
  change W.cc n / 16 * Real.exp ((n + 1) * Real.log 16) = _
  have : Real.exp (((n : ℝ) + 1) * Real.log 16) = 16 ^ (n + 1) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
    exact_mod_cast Real.rpow_natCast 16 (n + 1)
  rw [this, pow_succ]; ring

/-- The series is a difference of power sums of two probability vectors, and no countable
probability vector is a catalyst for them. -/
theorem ZZ_vectors : ∃ x y : ℕ → ℝ, IsProb x ∧ IsProb y ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
    (∀ s ∈ closedHalfPlane, W.ZZ.evalC s = ∑' i, (y i : ℂ) ^ s - ∑' i, (x i : ℂ) ^ s) ∧
    (∀ s : ℝ, 1 < s → powerSum x s < powerSum y s) ∧ ¬ SamePositive x y ∧
    ∀ c : ℕ → ℝ, IsProb c → ¬ Majorized (tensor x c) (tensor y c) := by
  choose z hz using W.ZZ_coeff_int
  have hat : ∀ n, (z n : ℝ) * Real.exp (-W.ZZ.expo n) = W.ZZ.atom n := fun n => by
    rw [← hz]; rfl
  obtain ⟨x, y, hx, hy, hx0, hy0, hf⟩ := exists_vectors z (fun n => Real.exp (-W.ZZ.expo n))
    (fun n => Real.exp_pos _) (by simp only [hat]; exact W.ZZ.atom_summable)
    (by simp only [hat]; exact W.ZZ_atom_sum) (by
      simp only [hat, W.ZZ_atom, abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
      rw [tsum_div_const]
      linarith [W.abs_tsum_le'])
  have hC : ∀ s ∈ closedHalfPlane,
      W.ZZ.evalC s = ∑' i, (y i : ℂ) ^ s - ∑' i, (x i : ℂ) ^ s := by
    intro s hs
    have hs : 1 ≤ s.re := hs
    have hsum : ∀ {v : ℕ → ℝ}, IsProb v → (∀ i, 0 < v i) → Summable fun i => (v i : ℂ) ^ s :=
      fun {v} h h0 => Summable.of_norm ((h.summable_rpow hs).congr fun i => by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (h0 i)])
    rw [hf (fun p => (p : ℂ) ^ s) (hsum hx hx0) (hsum hy hy0), GenDirichlet.evalC]
    refine tsum_congr fun n => ?_
    have e : ((Real.exp (-W.ZZ.expo n) : ℝ) : ℂ) ^ s = Complex.exp (-(W.ZZ.expo n * s)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1; push_cast; ring
    rw [e, Complex.real_smul, hz]
  have hR : ∀ s : ℝ, 1 ≤ s → W.ZZ.eval s = powerSum y s - powerSum x s := by
    intro s hs
    have h := hC s (by simpa [closedHalfPlane] using hs)
    rw [W.ZZ.evalC_ofReal] at h
    have e : ∀ {v : ℕ → ℝ}, IsProb v → ∑' i, (v i : ℂ) ^ (s : ℂ) = (powerSum v s : ℝ) :=
      fun {v} h => by
        rw [powerSum, Complex.ofReal_tsum]
        exact tsum_congr fun i => (Complex.ofReal_cpow (h.1 i) s).symm
    rw [e hx, e hy] at h
    exact_mod_cast h
  have hlt : ∀ s : ℝ, 1 < s → powerSum x s < powerSum y s := fun s hs => by
    have := W.ZZ_pos hs
    rw [hR s hs.le] at this; exact sub_pos.1 this
  have hne : ¬ SamePositive x y := by
    intro h
    have he : IsEmpty (Diff x y) := ⟨fun w => w.2.2 (by
      simp only [mult, w.2.1, ite_true]; exact_mod_cast (h _ w.2.1).symm)⟩
    have h1 := mass_transform hx hy one_pos
    rw [tsum_empty] at h1
    linarith [hlt (1 + 1) (by norm_num)]
  refine ⟨x, y, hx, hy, hx0, hy0, hC, hlt, hne, fun c hc hmaj => ?_⟩
  obtain ⟨g, -, -, -, hg, hg1, -, -, -⟩ := W.ZZ_spec
  obtain ⟨e1, hs, -⟩ := W.ZZ.slope_of_hasDerivWithinAt hg1 (hg 1 (by simp [closedHalfPlane]))
  have hd : Tendsto (fun u : ℝ => (powerSum y (1 + u) - powerSum x (1 + u)) / u) (𝓝[>] 0)
      (𝓝 (g 1).re) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : 0 < u := hu
    rw [e1, sub_zero, hR _ (by linarith)]
  have hint := ((countable_catalyst_iff_of_slope hx hy hne hd).1 ⟨c, hc, hmaj⟩).2.2
  refine W.ZZ_not_integrable (hint.congr_fun (fun t _ => ?_) measurableSet_Ioi)
  have h := hf (fun p => if Real.exp (-t) ≤ p then p else 0) (summable_head hx t)
    (summable_head hy t)
  dsimp only
  unfold headSum GenDirichlet.cumulative
  rw [h]
  refine tsum_congr fun n => ?_
  simp only [Real.exp_le_exp, neg_le_neg_iff, ← hat]
  split_ifs <;> simp

/-! ### Modulus of continuity of the boundary derivative -/

lemma norm_pow_sub_pow_le {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - v ^ n‖ ≤ n * ‖w - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : w ^ (n + 1) - v ^ (n + 1) = w * (w ^ n - v ^ n) + (w - v) * v ^ n := by ring
    have h1 : ‖v ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    push_cast
    nlinarith [norm_nonneg (w ^ n - v ^ n), norm_nonneg w, norm_nonneg (w - v), norm_nonneg (v ^ n)]

lemma blockD_lip {L : ℕ} (hL : 0 < L) {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖blockD L w - blockD L v‖ ≤ 13 * L * ‖w - v‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have key : ∀ (n : ℕ) (c : ℝ), (n : ℝ) ≤ c → ‖(n : ℂ) * (w ^ n - v ^ n)‖ ≤ c ^ 2 * ‖w - v‖ := by
    intro n c hc
    have hn : (0 : ℝ) ≤ n := by positivity
    rw [norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖w ^ n - v ^ n‖ ≤ c * (c * ‖w - v‖) :=
          mul_le_mul hc ((norm_pow_sub_pow_le hw hv n).trans (by gcongr)) (norm_nonneg _)
            (hn.trans hc)
      _ = _ := by ring
  have e : blockD L w - blockD L v = (1 / (L : ℂ) ^ 2) * ∑ i ∈ range L,
      ((L + i + 1 : ℕ) * (w ^ (L + i + 1) - v ^ (L + i + 1)) -
        (2 * L + i + 1 : ℕ) * (w ^ (2 * L + i + 1) - v ^ (2 * L + i + 1))) := by
    rw [blockD, blockD, ← mul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h2 : ‖∑ i ∈ range L, (((L + i + 1 : ℕ) : ℂ) * (w ^ (L + i + 1) - v ^ (L + i + 1)) -
      ((2 * L + i + 1 : ℕ) : ℂ) * (w ^ (2 * L + i + 1) - v ^ (2 * L + i + 1)))‖ ≤
      L * (13 * L ^ 2 * ‖w - v‖) := by
    have : ∑ i ∈ range L, (13 * (L : ℝ) ^ 2 * ‖w - v‖) = L * (13 * L ^ 2 * ‖w - v‖) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [← this]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    have hi : i + 1 ≤ L := Finset.mem_range.1 hi
    have b1 : ((L + i + 1 : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast (by omega : L + i + 1 ≤ 2 * L)
    have b2 : ((2 * L + i + 1 : ℕ) : ℝ) ≤ 3 * L := by
      exact_mod_cast (by omega : 2 * L + i + 1 ≤ 3 * L)
    refine (norm_sub_le _ _).trans ((add_le_add (key _ _ b1) (key _ _ b2)).trans (le_of_eq ?_))
    ring
  have h3 : ‖1 / (L : ℂ) ^ 2‖ = 1 / (L : ℝ) ^ 2 := by simp
  rw [e, norm_mul, h3]
  calc 1 / (L : ℝ) ^ 2 * _ ≤ 1 / (L : ℝ) ^ 2 * (L * (13 * L ^ 2 * ‖w - v‖)) := by gcongr
    _ = _ := by field_simp

lemma DD_lip (m : ℕ) {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖W.DD (len m) w - W.DD (len m) v‖ ≤
      5 * ‖w - v‖ + ∑ i ∈ range m, W.wt i * (13 * len i * ‖w - v‖) := by
  have hD : ∀ w, W.DD (len m) w = (w - 2 * w ^ 2) +
      ∑ i ∈ range m, (-1 : ℂ) ^ i * W.wt i * blockD (len i) w := fun w => by
    have h := W.DD_blocks 0 m w
    have h0 : W.DD (len 0) w = w - 2 * w ^ 2 := by
      rw [DD, W.sum_first]; norm_num
    rw [zero_add, h0, pow_zero, one_mul, sub_eq_iff_eq_add] at h
    rw [h, add_comm]
    simp only [zero_add]
  have e : W.DD (len m) w - W.DD (len m) v = (w - v) - 2 * (w ^ 2 - v ^ 2) +
      ∑ i ∈ range m, (-1 : ℂ) ^ i * W.wt i * (blockD (len i) w - blockD (len i) v) := by
    rw [hD, hD]
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)))
  · refine (norm_sub_le _ _).trans ?_
    have h := norm_pow_sub_pow_le hw hv 2
    rw [norm_mul, Complex.norm_ofNat]
    push_cast at h
    linarith
  · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (W.wt_pos i).le]
    exact mul_le_mul_of_nonneg_left (blockD_lip (len_pos i) hw hv) (W.wt_pos i).le

lemma ww_lip {s t : ℂ} (hs : s ∈ closedHalfPlane) (ht : t ∈ closedHalfPlane) :
    ‖ww s - ww t‖ ≤ Real.log 16 * ‖s - t‖ := by
  have h := (convex_halfSpace_re_ge 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ww) (f' := fun s => ww s * -(Real.log 16 : ℂ)) (C := Real.log 16) (s := closedHalfPlane)
    (fun z _ => ?_) (fun z hz => ?_) ht hs
  · exact h
  · have h1 : HasDerivAt (fun s : ℂ => -((Real.log 16 : ℂ) * (s - 1))) (-(Real.log 16 : ℂ)) z := by
      have := (((hasDerivAt_id z).sub_const 1).const_mul (Real.log 16 : ℂ)).neg
      rw [mul_one] at this; exact this
    exact h1.cexp.hasDerivWithinAt
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg log16_pos.le]
    exact mul_le_of_le_one_left log16_pos.le (norm_ww_le hz)

/-- The boundary derivative inherits a concave modulus dominating the weights. -/
theorem ZZ_modulus {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Icc 0 1)) (hconc : ConcaveOn ℝ (Icc 0 1) ω)
    (h0 : ω 0 = 0) (h1 : ω 1 = 1) (hW : ∀ k, W.wt k ≤ ω ((1 / 16) ^ (k + 1))) {Z' : ℂ → ℂ}
    (hZ : TendstoUniformlyOn W.ZZ.derivPartial Z' atTop closedHalfPlane) :
    ∃ C : ℝ, ∀ s ∈ closedHalfPlane, ∀ t ∈ closedHalfPlane, ‖s - t‖ ≤ 1 →
      ‖Z' s - Z' t‖ ≤ C * ω ‖s - t‖ := by
  have hlog := log16_pos
  set l := Real.log 16 with hl
  -- `ω(b) ≤ (b/a) ω(a)` for `a ≤ b`
  have hratio : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 → ω b * a ≤ b * ω a := by
    intro a b ha hab hb
    have hb0 : 0 < b := ha.trans_le hab
    have h := hconc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show b ∈ Icc (0 : ℝ) 1 from ⟨hb0.le, hb⟩)
      (sub_nonneg.2 ((div_le_one hb0).2 hab)) (show 0 ≤ a / b by positivity) (by ring)
    simp only [smul_eq_mul, h0, mul_zero, zero_add, div_mul_cancel₀ a hb0.ne'] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0] at h
    linarith
  have hge : ∀ a : ℝ, 0 < a → a ≤ 1 → a ≤ ω a := fun a ha ha1 => by
    have := hratio a 1 ha ha1 le_rfl
    rw [h1] at this; linarith
  refine ⟨l / 16 * (92 + 5 * l + 26 * l), fun s hs t ht hst => ?_⟩
  set h := ‖s - t‖ with hh
  rcases (norm_nonneg (s - t)).eq_or_lt with hz | hpos
  · have : s = t := sub_eq_zero.1 (norm_eq_zero.1 hz.symm)
    rw [hh, ← hz, h0, this]; simp
  have hpos : 0 < h := hpos
  have hωh : h ≤ ω h := hge h hpos hst
  -- the scale
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (4 : ℝ) ^ m * h ≤ 1 ∧ 1 < (4 : ℝ) ^ (m + 1) * h := by
    have hex : ∃ n : ℕ, 1 < (4 : ℝ) ^ n * h := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / h) (show (1 : ℝ) < 4 by norm_num)
      exact ⟨n, by rwa [div_lt_iff₀ hpos] at hn⟩
    classical
    have hf := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hn | hn
    · rw [hn, pow_zero, one_mul] at hf; linarith
    · refine ⟨Nat.find hex - 1, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
      rwa [Nat.sub_add_cancel hn]
  have p16 : ∀ k : ℕ, (0 : ℝ) < (1 / 16) ^ (k + 1) ∧ ((1 : ℝ) / 16) ^ (k + 1) ≤ 1 := fun k =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have plen : ∀ k : ℕ, (len k : ℝ) = 4 ^ (k + 1) := fun k => by unfold len; push_cast; rfl
  have h1614 : ∀ k : ℕ, ((1 : ℝ) / 16) ^ (k + 1) * (len k * len k) = 1 := fun k => by
    rw [plen, ← mul_pow, ← mul_pow]; norm_num
  -- the tail
  have htail : W.wt m ≤ ω h := by
    refine (hW m).trans (hmono ⟨(p16 m).1.le, (p16 m).2⟩ ⟨hpos.le, hst⟩ ?_)
    have h3 := h1614 m
    rw [← plen] at hm2
    have h4 : (1 : ℝ) ≤ len m := by exact_mod_cast len_pos m
    have h5 : (1 / 16 : ℝ) ^ (m + 1) * len m ≤ 1 := by
      refine le_trans ?_ h3.le
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg (p16 m).1.le (show (0 : ℝ) ≤ len m by linarith)) h4
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon (show (0 : ℝ) < len m by linarith)]
  -- each low block
  have hlow : ∀ i, W.wt i * (len i * h) ≤ (1 / len i + len i * h) * ω h := by
    intro i
    have hLi : (0 : ℝ) < len i := by exact_mod_cast len_pos i
    have hω0 : 0 ≤ ω h := hpos.le.trans hωh
    have h3 : 1 / (len i : ℝ) = (1 / 16) ^ (i + 1) * len i := by
      rw [div_eq_iff hLi.ne', mul_assoc, h1614]
    refine (mul_le_mul_of_nonneg_right (hW i) (by positivity)).trans ?_
    rcases le_total h ((1 / 16) ^ (i + 1)) with hc | hc
    · have h4 := hratio h _ hpos hc (p16 i).2
      calc ω ((1 / 16) ^ (i + 1)) * (len i * h) = ω ((1 / 16) ^ (i + 1)) * h * len i := by ring
        _ ≤ (1 / 16) ^ (i + 1) * ω h * len i := by gcongr
        _ = 1 / len i * ω h := by rw [h3]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hω0
    · have h4 := hmono ⟨(p16 i).1.le, (p16 i).2⟩ ⟨hpos.le, hst⟩ hc
      calc ω ((1 / 16) ^ (i + 1)) * (len i * h) ≤ ω h * (len i * h) := by gcongr
        _ = len i * h * ω h := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hω0
  have hω0 : 0 ≤ ω h := hpos.le.trans hωh
  have hsum : ∑ i ∈ range m, W.wt i * (len i * h) ≤ 2 * ω h := by
    refine (sum_le_sum fun i _ => hlow i).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hω0
    rw [sum_add_distrib, ← sum_mul]
    have g1 := geom_tail 0 m
    have g2 := geom_head 0 m
    simp only [zero_add] at g1 g2
    have e1 : (len m : ℝ) = 4 * 4 ^ m := by rw [plen, pow_succ]; ring
    have e0 : (len 0 : ℝ) = 4 := by rw [plen]; norm_num
    rw [e1] at g2
    rw [e0] at g1
    have := mul_le_mul_of_nonneg_right g2 hpos.le
    linarith
  -- pass to the limit
  have hws := norm_ww_le hs
  have hwt := norm_ww_le ht
  have hww := ww_lip hs ht
  rw [← hh, ← hl] at hww
  have hlim : Tendsto (fun N => ‖W.ZZ.derivPartial N s - W.ZZ.derivPartial N t‖) atTop
      (𝓝 ‖Z' s - Z' t‖) := ((hZ.tendsto_at hs).sub (hZ.tendsto_at ht)).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (len m)] with N hN
  rw [W.ZZ_derivPartial, W.ZZ_derivPartial, ← mul_sub, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b1 := W.DD_bound hN hws
  have b2 := W.DD_bound hN hwt
  have b3 := W.DD_lip m hws hwt
  have b4 : ∑ i ∈ range m, W.wt i * (13 * len i * ‖ww s - ww t‖) ≤ 13 * l * (2 * ω h) := by
    refine le_trans (sum_le_sum (g := fun i => 13 * l * (W.wt i * (len i * h))) fun i _ => ?_) ?_
    · have := (W.wt_pos i).le
      calc W.wt i * (13 * len i * ‖ww s - ww t‖) ≤ W.wt i * (13 * len i * (l * h)) := by gcongr
        _ = _ := by ring
    · rw [← mul_sum]; gcongr
  have b5 : l * h ≤ l * ω h := by gcongr
  have e : W.DD N (ww s) - W.DD N (ww t) = (W.DD N (ww s) - W.DD (len m) (ww s)) -
      (W.DD N (ww t) - W.DD (len m) (ww t)) + (W.DD (len m) (ww s) - W.DD (len m) (ww t)) := by ring
  rw [e]
  have c1 := norm_add_le ((W.DD N (ww s) - W.DD (len m) (ww s)) -
      (W.DD N (ww t) - W.DD (len m) (ww t))) (W.DD (len m) (ww s) - W.DD (len m) (ww t))
  have c2 := norm_sub_le (W.DD N (ww s) - W.DD (len m) (ww s)) (W.DD N (ww t) - W.DD (len m) (ww t))
  linarith

end Weights

/-! ### The final statements -/

/-- A counterexample built from probability vectors.  `Z` is the difference of the power sums of
`y` and `x`, and `Z'` is its derivative from the closed half-plane, the uniform limit of the
differentiated partial sums. -/
structure VectorCounterexample (x y : ℕ → ℝ) (Z : GenDirichlet) (Z' : ℂ → ℂ) : Prop where
  prob_left : IsProb x
  prob_right : IsProb y
  pos_left : ∀ i, 0 < x i
  pos_right : ∀ i, 0 < y i
  eval_eq : ∀ s ∈ closedHalfPlane, Z.evalC s = ∑' i, (y i : ℂ) ^ s - ∑' i, (x i : ℂ) ^ s
  expo_pos : ∀ n, 0 < Z.expo n
  uniform : TendstoUniformlyOn Z.derivPartial Z' atTop closedHalfPlane
  continuous_deriv : ContinuousOn Z' closedHalfPlane
  hasDeriv : ∀ s ∈ closedHalfPlane, HasDerivWithinAt Z.evalC (Z' s) closedHalfPlane s
  zero_at_one : Z.evalC 1 = 0
  deriv_ne_zero : Z' 1 ≠ 0
  powerSum_lt : ∀ s : ℝ, 1 < s → powerSum x s < powerSum y s
  not_same : ¬ SamePositive x y
  no_multiplier : ¬ Z.HasPositiveMultiplier
  no_catalyst : ∀ c : ℕ → ℝ, IsProb c → ¬ Majorized (tensor x c) (tensor y c)

lemma Weights.vectorCounterexample (W : Weights) :
    ∃ (x y : ℕ → ℝ) (Z' : ℂ → ℂ), VectorCounterexample x y W.ZZ Z' := by
  obtain ⟨Z', a1, a2, a3, a4, a5, a6, -, a8⟩ := W.ZZ_spec
  obtain ⟨x, y, b1, b2, b3, b4, b5, b6, b7, b8⟩ := W.ZZ_vectors
  exact ⟨x, y, Z', b1, b2, b3, b4, b5, a1, a2, a3, a4, a5, a6, b6, b7, a8, b8⟩

/-- **The counterexample from two probability vectors.** -/
theorem exists_vector_counterexample :
    ∃ (x y : ℕ → ℝ) (Z : GenDirichlet) (Z' : ℂ → ℂ), VectorCounterexample x y Z Z' := by
  obtain ⟨W⟩ := nonempty_weights
  obtain ⟨x, y, Z', h⟩ := W.vectorCounterexample
  exact ⟨x, y, W.ZZ, Z', h⟩

/-- If the values at powers of `1/16` are summable then the Dini integral converges. -/
lemma dini_of_summable {ω : ℝ → ℝ} (hc : ContinuousOn ω (Icc 0 1)) (hmono : MonotoneOn ω (Icc 0 1))
    (h0 : ω 0 = 0) (hs : Summable fun k : ℕ => ω ((1 / 16) ^ (k + 1))) :
    IntegrableOn (fun t => ω t / t) (Ioc 0 1) := by
  have hs' : Summable fun k : ℕ => ω ((1 / 16) ^ k) := (summable_nat_add_iff 1).1 hs
  have hunion : Ioc (0 : ℝ) 1 ⊆ ⋃ k : ℕ, Ioc ((1 / 16 : ℝ) ^ (k + 1)) ((1 / 16) ^ k) := by
    intro t ht
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ht.1 ht.2
      (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num)
    exact mem_iUnion.2 ⟨n, hn1, hn2⟩
  refine IntegrableOn.mono_set ?_ hunion
  have hp : ∀ k : ℕ, (0 : ℝ) < (1 / 16) ^ k := fun k => by positivity
  have hp1 : ∀ k : ℕ, ((1 : ℝ) / 16) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hω0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ω t := fun t ht => by
    rw [← h0]; exact hmono (by simp) ht ht.1
  have hi : ∀ k : ℕ, IntegrableOn (fun t => ω t / t) (Ioc ((1 / 16 : ℝ) ^ (k + 1)) ((1 / 16) ^ k)) := by
    intro k
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    refine (hc.mono fun t ht => ⟨(hp _).le.trans ht.1, ht.2.trans (hp1 k)⟩).div continuousOn_id
      fun t ht => ((hp (k + 1)).trans_le ht.1).ne'
  refine integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
      (hs'.mul_left 16))
  have hle : ∀ t ∈ Ioc ((1 / 16 : ℝ) ^ (k + 1)) ((1 / 16) ^ k),
      ‖ω t / t‖ ≤ ω ((1 / 16) ^ k) / (1 / 16) ^ (k + 1) := by
    intro t ht
    have ht0 : 0 < t := (hp _).trans ht.1
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht.2.trans (hp1 k)⟩
    rw [Real.norm_of_nonneg (div_nonneg (hω0 t htI) ht0.le)]
    exact div_le_div₀ (hω0 _ ⟨(hp k).le, hp1 k⟩) (hmono htI ⟨(hp k).le, hp1 k⟩ ht.2) (hp _) ht.1.le
  have h1 := setIntegral_mono_on (hi k).norm (integrableOn_const (by simp)) measurableSet_Ioc hle
  refine h1.trans ?_
  have hlen : (1 / 16 : ℝ) ^ (k + 1) ≤ (1 / 16) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]
  have hk := hp k
  have hωk := hω0 _ ⟨(hp k).le, hp1 k⟩
  rw [pow_succ]
  have e : ((1 / 16 : ℝ) ^ k - (1 / 16) ^ k * (1 / 16)) * (ω ((1 / 16) ^ k) / ((1 / 16) ^ k * (1 / 16))) =
      15 * ω ((1 / 16) ^ k) := by field_simp; ring
  rw [e]; linarith

/-- **Sharpness among concave moduli.**  Let `ω : [0,1] → [0,1]` be continuous, nondecreasing and
concave with `ω 0 = 0` and `ω 1 = 1`, and suppose that `ω(t)/t` is not integrable on `(0,1]`.  Then
there is a counterexample from two probability vectors whose derivative on the closed half-plane
has modulus of continuity `C ω`. -/
theorem exists_vector_counterexample_of_modulus {ω : ℝ → ℝ} (hc : ContinuousOn ω (Icc 0 1))
    (hmono : MonotoneOn ω (Icc 0 1)) (hconc : ConcaveOn ℝ (Icc 0 1) ω) (h0 : ω 0 = 0)
    (h1 : ω 1 = 1) (hdini : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 1)) :
    ∃ (x y : ℕ → ℝ) (Z : GenDirichlet) (Z' : ℂ → ℂ), VectorCounterexample x y Z Z' ∧
      ∃ C : ℝ, ∀ s ∈ closedHalfPlane, ∀ t ∈ closedHalfPlane, ‖s - t‖ ≤ 1 →
        ‖Z' s - Z' t‖ ≤ C * ω ‖s - t‖ := by
  have hp : ∀ k : ℕ, ((1 : ℝ) / 16) ^ (k + 1) ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨W, hW⟩ := exists_weights (u := fun k => ω ((1 / 16) ^ (k + 1)))
    (fun k => (hmono (hp k) (by simp) (hp k).2).trans_eq h1)
    (fun k => by
      have h := hconc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (sub_nonneg.2 (hp k).2) (hp k).1 (by ring)
      simpa [h0, h1] using h)
    (fun a b hab => hmono (hp b) (hp a)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
    (by
      have hcw : Tendsto ω (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have := hc 0 (by simp)
        rwa [ContinuousWithinAt, h0] at this
      refine hcw.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hp⟩)
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
    (fun hs => hdini (dini_of_summable hc hmono h0 hs))
  obtain ⟨x, y, Z', h⟩ := W.vectorCounterexample
  exact ⟨x, y, W.ZZ, Z', h, W.ZZ_modulus hmono hconc h0 h1 hW h.uniform⟩

end PereiraPloskerTrumping
