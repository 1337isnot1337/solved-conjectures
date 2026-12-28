import Conjectures.ErdosStretchedExponentialFrequencies.Cells

/-!
# The pair estimate

The tail of the frequencies is positive and increasing with controlled logarithmic gaps, and every
positive target has at most `O(N ^ ε)` representations as a difference or a sum of two tail
frequencies with indices up to `N`.
-/

open Finset Filter Topology

namespace ErdosStretchedExponentialFrequencies

/-- From index `k₀` on, the frequencies are positive and strictly increasing, and the logarithmic
gap at `k` is at least `c₀ * k ^ (min α 1 - 1)`. -/
def TailGap (α c₀ : ℝ) (k₀ : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → 0 < m k ∧ m k < m (k + 1) ∧
    c₀ * (k : ℝ) ^ (min α 1 - 1) ≤ Real.log ((m (k + 1) : ℝ) / m k)

lemma model_gap {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {k : ℝ} (hk : 1 ≤ k) :
    a * α / 2 * k ^ (min α 1 - 1) ≤ a * (k + 1) ^ α - a * k ^ α := by
  have hk0 : 0 < k := by linarith
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => a * x ^ α)
    (fun x => a * (α * x ^ (α - 1))) (show k < k + 1 by linarith)
    (fun x hx => ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))).const_mul
      a).continuousAt.continuousWithinAt)
    (fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))).const_mul a)
  rw [add_sub_cancel_left, div_one] at he
  rw [← he]
  have hξ0 : 0 < ξ := hk0.trans hξ.1
  have hmain : 1 / 2 * k ^ (min α 1 - 1) ≤ ξ ^ (α - 1) := by
    rcases le_total α 1 with h | h
    · rw [min_eq_left h]
      have h1 : (2 * k) ^ (α - 1) ≤ ξ ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hξ0 (by linarith [hξ.2]) (by linarith)
      have h2 : (1 : ℝ) / 2 ≤ 2 ^ (α - 1) := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
          (by linarith : (-1 : ℝ) ≤ α - 1)
        rwa [Real.rpow_neg_one, ← one_div] at this
      rw [Real.mul_rpow (by norm_num) hk0.le] at h1
      have h3 := Real.rpow_pos_of_pos hk0 (α - 1)
      nlinarith
    · rw [min_eq_right h, sub_self, Real.rpow_zero]
      have := Real.one_le_rpow (by linarith [hξ.1] : 1 ≤ ξ) (by linarith : 0 ≤ α - 1)
      linarith
  have := mul_le_mul_of_nonneg_left hmain (mul_pos ha hα).le
  linarith

/-- The tail property holds from some index on, uniformly over all admissible sequences. -/
theorem exists_tailGap {a α A C : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℕ → ℤ, Approx a α A C m →
      TailGap α c₀ k₀ m := by
  set b := min α 1 with hb
  have hb1 : b ≤ 1 := min_le_right _ _
  set c := a * α / 2 with hc
  have hc0 : 0 < c := by positivity
  have h1 := (eventually_superpoly ha hα one_pos (2 * C) A).and
    ((eventually_superpoly ha hα one_pos (16 * C / c) (A + (1 - b))).and
      (eventually_ge_atTop 1))
  obtain ⟨X, hX⟩ := eventually_atTop.1 h1
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge X
  refine ⟨max k₁ 1, le_max_right _ _, c / 2, by positivity, fun m hm k hk => ?_⟩
  -- one term
  have key : ∀ i : ℕ, k ≤ i → 0 < (m i : ℝ) ∧
      |Real.log (m i) - a * (i : ℝ) ^ α| ≤ c * (i : ℝ) ^ (b - 1) / 8 := by
    intro i hi
    have hi1 : 1 ≤ i := (le_max_right k₁ 1).trans (hk.trans hi)
    have hiX : X ≤ i := hk₁.trans (Nat.cast_le.2 ((le_max_left k₁ 1).trans (hk.trans hi)))
    obtain ⟨g1, g2, g3⟩ := hX i hiX
    have hi0 : (0 : ℝ) < i := by linarith
    rw [Real.rpow_one] at g1 g2
    set F := Real.exp (a * (i : ℝ) ^ α) with hF
    have hF0 : 0 < F := Real.exp_pos _
    have hmi := hm i hi1
    set x := ((m i : ℝ) - F) / F with hx
    have hxabs : |x| ≤ C * (i : ℝ) ^ A / F := by
      rw [hx, abs_div, abs_of_pos hF0]; gcongr
    have hx1 : |x| ≤ 1 / 2 := hxabs.trans (by rw [div_le_iff₀ hF0]; linarith)
    have hx2 : |x| ≤ c * (i : ℝ) ^ (b - 1) / 16 := by
      refine hxabs.trans ?_
      have e : (i : ℝ) ^ (b - 1) = ((i : ℝ) ^ (1 - b))⁻¹ := by
        rw [← Real.rpow_neg hi0.le]; ring_nf
      have h0 : 0 < (i : ℝ) ^ (1 - b) := Real.rpow_pos_of_pos hi0 _
      rw [Real.rpow_add hi0, div_mul_eq_mul_div, div_le_iff₀ hc0] at g2
      rw [e, div_le_div_iff₀ hF0 (by norm_num), ← div_eq_mul_inv, div_mul_eq_mul_div,
        le_div_iff₀ h0]
      linarith
    have hmx : (m i : ℝ) = F * (1 + x) := by rw [hx]; field_simp; ring
    have hx3 := abs_le.1 hx1
    have hpos : 0 < 1 + x := by linarith
    refine ⟨by rw [hmx]; positivity, ?_⟩
    rw [hmx, Real.log_mul hF0.ne' hpos.ne', hF, Real.log_exp, add_sub_cancel_left]
    exact (abs_log_one_add_le hx1).trans (by linarith)
  have hk1 : 1 ≤ k := (le_max_right k₁ 1).trans hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨p1, q1⟩ := key k le_rfl
  obtain ⟨p2, q2⟩ := key (k + 1) (by omega)
  have hgap := model_gap ha hα (k := k) (by exact_mod_cast hk1)
  have hpow : ((k + 1 : ℕ) : ℝ) ^ (b - 1) ≤ (k : ℝ) ^ (b - 1) :=
    Real.rpow_le_rpow_of_nonpos hk0 (by push_cast; linarith) (by linarith)
  have hkb : 0 < (k : ℝ) ^ (b - 1) := Real.rpow_pos_of_pos hk0 _
  have q1' := abs_le.1 q1
  have q2' := abs_le.1 q2
  have hpow' := mul_le_mul_of_nonneg_left hpow hc0.le
  push_cast at q2' hpow'
  have hlog : c / 2 * (k : ℝ) ^ (b - 1) ≤ Real.log ((m (k + 1) : ℝ) / m k) := by
    rw [Real.log_div p2.ne' p1.ne']
    have := mul_pos hc0 hkb
    simp only [← hb, ← hc] at hgap
    linarith [q1'.1, q1'.2, q2'.1, q2'.2]
  refine ⟨by exact_mod_cast p1, ?_, hlog⟩
  have h2 : 0 < Real.log ((m (k + 1) : ℝ) / m k) := lt_of_lt_of_le (by positivity) hlog
  have h3 := (Real.log_pos_iff (by positivity)).1 h2
  rw [one_lt_div p1] at h3
  exact_mod_cast h3

section tail

variable {α c₀ : ℝ} {k₀ : ℕ} {m : ℕ → ℤ}

lemma TailGap.strictMonoOn (h : TailGap α c₀ k₀ m) : StrictMonoOn m (Set.Ici k₀) := by
  intro i hi j _ hij
  have hi' : k₀ ≤ i := hi
  induction j, hij using Nat.le_induction with
  | base => exact (h i hi').2.1
  | succ j hj ih => exact (ih (show k₀ ≤ j by omega)).trans (h j (by omega)).2.1

lemma TailGap.pos (h : TailGap α c₀ k₀ m) {i : ℕ} (hi : k₀ ≤ i) : (0 : ℝ) < m i := by
  exact_mod_cast (h i hi).1

/-- Adding the logarithmic gaps up to index `N`. -/
lemma TailGap.log_gap (h : TailGap α c₀ k₀ m) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀) {i j N : ℕ}
    (hi : k₀ ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    c₀ * (N : ℝ) ^ (min α 1 - 1) * ((j : ℝ) - i) ≤ Real.log (m j) - Real.log (m i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := (h j (by omega)).2.2
    rw [Real.log_div (h.pos (by omega)).ne' (h.pos (by omega)).ne'] at h2
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have h3 : (N : ℝ) ^ (min α 1 - 1) ≤ (j : ℝ) ^ (min α 1 - 1) :=
      Real.rpow_le_rpow_of_nonpos hj0 (Nat.cast_le.2 (by omega))
        (by linarith [min_le_right α 1])
    have h4 := mul_le_mul_of_nonneg_left h3 hc₀.le
    push_cast
    linarith

/-- Consecutive tail frequencies differ by at least a multiple of `1 / N` of their size. -/
lemma TailGap.sub_lower (h : TailGap α c₀ k₀ m) (hα : 0 < α) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀)
    {i j N : ℕ} (hi : k₀ ≤ i) (hij : i < j) (hj : j ≤ N) :
    (m i : ℝ) * (c₀ / N) ≤ m j - m i := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have g := h.log_gap hc₀ hk₀ hi hij.le hj
  have hexp : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (min α 1 - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith [lt_min hα one_pos])
  have hij' : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  have g2 : c₀ / N ≤ Real.log (m j) - Real.log (m i) := by
    refine le_trans ?_ g
    rw [div_eq_mul_inv]
    have : c₀ * (N : ℝ)⁻¹ ≤ c₀ * (N : ℝ) ^ (min α 1 - 1) := by gcongr
    have h0 : 0 ≤ c₀ * (N : ℝ) ^ (min α 1 - 1) := by positivity
    nlinarith
  have p1 := h.pos hi
  have p2 := h.pos (hi.trans hij.le)
  rw [← Real.log_div p2.ne' p1.ne'] at g2
  have g3 := g2.trans (Real.log_le_sub_one_of_pos (div_pos p2 p1))
  have g4 := mul_le_mul_of_nonneg_left g3 p1.le
  have g5 : (m i : ℝ) * ((m j : ℝ) / m i - 1) = m j - m i := by field_simp
  linarith

end tail

/-- The pairs `(ℓ, k)` with `k₀ ≤ ℓ < k ≤ N` and `m k = D + σ * m ℓ`. -/
noncomputable def pairSet (k₀ N : ℕ) (m : ℕ → ℤ) (D σ : ℝ) : Finset (ℕ × ℕ) :=
  {q ∈ range (N + 1) ×ˢ range (N + 1) | k₀ ≤ q.1 ∧ q.1 < q.2 ∧ (m q.2 : ℝ) = D + σ * m q.1}

lemma mem_pairSet {k₀ N : ℕ} {m : ℕ → ℤ} {D σ : ℝ} {q : ℕ × ℕ} :
    q ∈ pairSet k₀ N m D σ ↔
      q.2 ≤ N ∧ k₀ ≤ q.1 ∧ q.1 < q.2 ∧ (m q.2 : ℝ) = D + σ * m q.1 := by
  simp only [pairSet, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨by omega, h'⟩
  · rintro ⟨h, h', h'', h3⟩; exact ⟨⟨by omega, by omega⟩, h', h'', h3⟩

lemma pairSet_card_le_sq (k₀ N : ℕ) (m : ℕ → ℤ) (D σ : ℝ) :
    (pairSet k₀ N m D σ).card ≤ (N + 1) ^ 2 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_range, sq]

section unique

variable {α c₀ : ℝ} {k₀ N : ℕ} {m : ℕ → ℤ} {D σ : ℝ}

lemma pair_eq_of_fst (h : TailGap α c₀ k₀ m) {q q' : ℕ × ℕ} (hq : q ∈ pairSet k₀ N m D σ)
    (hq' : q' ∈ pairSet k₀ N m D σ) (he : q.1 = q'.1) : q = q' := by
  obtain ⟨-, h1, h2, h3⟩ := mem_pairSet.1 hq
  obtain ⟨-, h1', h2', h3'⟩ := mem_pairSet.1 hq'
  rw [← he, ← h3] at h3'
  have h4 : m q.2 = m q'.2 := by exact_mod_cast h3'.symm
  exact Prod.ext he (h.strictMonoOn.injOn (show k₀ ≤ q.2 by omega) (show k₀ ≤ q'.2 by omega) h4)

lemma pair_eq_of_snd (h : TailGap α c₀ k₀ m) (hσ : σ = 1 ∨ σ = -1) {q q' : ℕ × ℕ}
    (hq : q ∈ pairSet k₀ N m D σ) (hq' : q' ∈ pairSet k₀ N m D σ) (he : q.2 = q'.2) :
    q = q' := by
  obtain ⟨-, h1, h2, h3⟩ := mem_pairSet.1 hq
  obtain ⟨-, h1', h2', h3'⟩ := mem_pairSet.1 hq'
  rw [← he, h3] at h3'
  have h4 : (m q.1 : ℝ) = m q'.1 := by
    rcases hσ with rfl | rfl <;> linarith
  exact Prod.ext (h.strictMonoOn.injOn h1 h1' (by exact_mod_cast h4)) he

end unique

/-- For `α ≥ 1` the number of representations is bounded. -/
lemma pair_estimate_lacunary {α c₀ : ℝ} (hα : 1 ≤ α) (hc₀ : 0 < c₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ K : ℕ, ∀ m : ℕ → ℤ, TailGap α c₀ k₀ m → ∀ (N : ℕ) (D σ : ℝ), 0 < D → σ = 1 ∨ σ = -1 →
      (pairSet k₀ N m D σ).card ≤ K := by
  classical
  set ρ := Real.exp (-c₀)
  have hρ1 : ρ < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hρ0 : 0 < ρ := Real.exp_pos _
  set T := Real.log (2 / (1 - ρ)) / c₀
  refine ⟨⌊T⌋₊ + 1, fun m h N D σ hD hσ => ?_⟩
  have hgap : ∀ i j, k₀ ≤ i → i ≤ j → c₀ * ((j : ℝ) - i) ≤ Real.log (m j) - Real.log (m i) := by
    intro i j hi hij
    have := h.log_gap hc₀ hk₀ hi hij le_rfl
    rwa [min_eq_right hα, sub_self, Real.rpow_zero, mul_one] at this
  have hbd : ∀ q ∈ pairSet k₀ N m D σ, (1 - ρ) * m q.2 ≤ D ∧ D ≤ 2 * m q.2 := by
    intro q hq
    obtain ⟨-, h1, h2, h3⟩ := mem_pairSet.1 hq
    have p1 := h.pos h1
    have p2 := h.pos (h1.trans h2.le)
    have g := hgap _ _ h1 h2.le
    have h2' : (q.1 : ℝ) + 1 ≤ q.2 := by exact_mod_cast h2
    have g2 : Real.log (m q.1) ≤ -c₀ + Real.log (m q.2) := by nlinarith
    have g3 : (m q.1 : ℝ) ≤ ρ * m q.2 := by
      have := Real.exp_le_exp.2 g2
      rwa [Real.exp_add, Real.exp_log p1, Real.exp_log p2] at this
    have g4 : ρ * (m q.2 : ℝ) ≤ m q.2 := by nlinarith
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith
  rcases (pairSet k₀ N m D σ).eq_empty_or_nonempty with he | hne
  · rw [he, card_empty]; exact Nat.zero_le _
  have hinj : Set.InjOn Prod.snd (pairSet k₀ N m D σ : Set (ℕ × ℕ)) :=
    fun q hq q' hq' he => pair_eq_of_snd h hσ hq hq' he
  rw [← card_image_of_injOn hinj]
  obtain ⟨q₀, hq₀, hmin⟩ := exists_min_image _ Prod.snd hne
  have hsub : (pairSet k₀ N m D σ).image Prod.snd ⊆ Icc q₀.2 (q₀.2 + ⌊T⌋₊) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
    have hle := hmin q hq
    refine mem_Icc.2 ⟨hle, ?_⟩
    obtain ⟨-, h1, h2, -⟩ := mem_pairSet.1 hq₀
    have p1 := h.pos (h1.trans h2.le)
    have p2 := h.pos ((h1.trans h2.le).trans hle)
    have g := hgap _ _ (h1.trans h2.le) hle
    have hratio : (m q.2 : ℝ) / m q₀.2 ≤ 2 / (1 - ρ) := by
      rw [div_le_div_iff₀ p1 (by linarith)]
      linarith [(hbd q hq).1, (hbd q₀ hq₀).2]
    have g2 : c₀ * ((q.2 : ℝ) - q₀.2) ≤ Real.log (2 / (1 - ρ)) := by
      rw [← Real.log_div p2.ne' p1.ne'] at g
      exact g.trans (Real.log_le_log (div_pos p2 p1) hratio)
    have g3 : (q.2 : ℝ) - q₀.2 ≤ T := by
      rw [le_div_iff₀ hc₀]; linarith
    have g4 : ((q.2 - q₀.2 : ℕ) : ℝ) ≤ T := by rwa [Nat.cast_sub hle]
    have := Nat.le_floor g4
    omega
  refine (card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega

/-- For `0 < α < 1` and large `N`, the number of representations is `O(N ^ ε)`. -/
lemma pair_estimate_large {a α A C c₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hα1 : α < 1) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ → ℤ, Approx a α A C m → TailGap α c₀ k₀ m →
      ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 →
        ((pairSet k₀ N m D σ).card : ℝ) ≤ K * (N : ℝ) ^ ε := by
  classical
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨B, hB⟩ := cell_count (δ := η) (η := η) ha hα hα1 hη0 hη0 hA hC k₀
  refine ⟨3 + B * (4 / η + 1), by positivity, ?_⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop B, hcast.eventually_ge_atTop 2,
    hcast.eventually_ge_atTop (2 / c₀), hcast.eventually_gt_atTop (8 / c₀),
    hcast.eventually (eventually_superpoly ha hα hη0 (2 * C) A)]
    with N h1 h2 h3 h4 h5 m hm h D σ hD hσ
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  set S := pairSet k₀ N m D σ
  let F : ℕ → ℝ := fun l => Real.exp (a * (l : ℝ) ^ α)
  have hF0 : ∀ l, 0 < F l := fun l => Real.exp_pos _
  -- the model and the integers agree up to a factor two beyond the cutoff
  have hmF : ∀ l : ℕ, (N : ℝ) ^ η ≤ l → l ≤ N → F l / 2 ≤ m l ∧ (m l : ℝ) ≤ 2 * F l := by
    intro l hl hlN
    have hη1 : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hN0 _
    have hl0 : (0 : ℝ) < l := hη1.trans_le hl
    have e1 := abs_le.1 (hm l (by exact_mod_cast hl0))
    have e2 : (l : ℝ) ^ A ≤ (N : ℝ) ^ A :=
      Real.rpow_le_rpow hl0.le (Nat.cast_le.2 hlN) hA
    have e3 : Real.exp (a * ((N : ℝ) ^ η) ^ α) ≤ F l := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη1.le hl hα.le) ha.le)
    have e4 := mul_le_mul_of_nonneg_left e2 hC
    have := hF0 l
    constructor <;> simp only [F] at * <;> linarith [e1.1, e1.2]
  have hgap : ∀ i j : ℕ, k₀ ≤ i → i < j → j ≤ N → (m i : ℝ) * (c₀ / N) ≤ m j - m i :=
    fun i j hi hij hj => h.sub_lower hα hc₀ hk₀ hi hij hj
  -- the three parts
  set S1 := {q ∈ S | (q.1 : ℝ) < (N : ℝ) ^ η}
  set S2 := {q ∈ S | (N : ℝ) ^ η ≤ q.1 ∧ F q.1 * (N : ℝ) ^ 2 < D}
  set S3 := {q ∈ S | (N : ℝ) ^ η ≤ q.1 ∧ D ≤ F q.1 * (N : ℝ) ^ 2}
  have hcover : S ⊆ S1 ∪ (S2 ∪ S3) := by
    intro q hq
    simp only [S1, S2, S3, mem_union, mem_filter, hq, true_and]
    rcases lt_or_ge (q.1 : ℝ) ((N : ℝ) ^ η) with h | h
    · exact Or.inl h
    · rcases lt_or_ge (F q.1 * (N : ℝ) ^ 2) D with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hNη : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow (by linarith) hη0.le
  have c1 : (S1.card : ℝ) ≤ (N : ℝ) ^ η + 1 := by
    have hinj : Set.InjOn Prod.fst (S1 : Set (ℕ × ℕ)) := fun q hq q' hq' he =>
      pair_eq_of_fst h (mem_filter.1 hq).1 (mem_filter.1 hq').1 he
    have hsub : S1.image Prod.fst ⊆ range (⌊(N : ℝ) ^ η⌋₊ + 1) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      have := Nat.le_floor (mem_filter.1 hq).2.le
      exact mem_range.2 (by omega)
    have h6 := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at h6
    have h7 : (S1.card : ℝ) ≤ ⌊(N : ℝ) ^ η⌋₊ + 1 := by exact_mod_cast h6
    exact h7.trans (by linarith [Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ η)])
  have c2 : (S2.card : ℝ) ≤ 1 := by
    have hwlog : ∀ q ∈ S2, ∀ q' ∈ S2, ¬ q.2 < q'.2 := by
      intro q hq q' hq' hlt
      obtain ⟨hqS, hq1, hq2⟩ := mem_filter.1 hq
      obtain ⟨hqS', hq1', hq2'⟩ := mem_filter.1 hq'
      obtain ⟨g1, g2, g3, g4⟩ := mem_pairSet.1 hqS
      obtain ⟨g1', g2', g3', g4'⟩ := mem_pairSet.1 hqS'
      have e := hgap q.2 q'.2 (by omega) hlt g1'
      have b1 := (hmF q.1 hq1 (by omega)).2
      have b2 := (hmF q'.1 hq1' (by omega)).2
      have p1 := h.pos g2
      have p2 := h.pos g2'
      have hNsq : 0 ≤ (N : ℝ) ^ 2 := by positivity
      have d1 : (m q.1 : ℝ) * (N : ℝ) ^ 2 ≤ 2 * D := by
        have := mul_le_mul_of_nonneg_right b1 hNsq
        linarith
      have d2 : (m q'.1 : ℝ) * (N : ℝ) ^ 2 ≤ 2 * D := by
        have := mul_le_mul_of_nonneg_right b2 hNsq
        linarith
      have d3 : (m q'.2 : ℝ) - m q.2 ≤ m q'.1 + m q.1 := by
        rcases hσ with rfl | rfl <;> linarith
      have d4 : D / 2 ≤ m q.2 := by
        have : (m q.1 : ℝ) * 4 ≤ 2 * D := (mul_le_mul_of_nonneg_left hN2 p1.le).trans d1
        rcases hσ with rfl | rfl <;> linarith
      have d5 : D / 2 * (c₀ / N) ≤ m q'.1 + m q.1 := by
        have : 0 ≤ c₀ / (N : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right d4 this
        linarith
      have d6 : D / 2 * (c₀ / N) * (N : ℝ) ^ 2 ≤ 4 * D := by
        have := mul_le_mul_of_nonneg_right d5 (by positivity : 0 ≤ (N : ℝ) ^ 2)
        linarith
      have d7 : D / 2 * (c₀ / N) * (N : ℝ) ^ 2 = D * (c₀ * N) / 2 := by field_simp
      rw [d7] at d6
      rw [div_lt_iff₀ hc₀] at h4
      have d8 := mul_lt_mul_of_pos_left h4 hD
      linarith
    have : S2.card ≤ 1 := by
      refine card_le_one.2 fun q hq q' hq' => ?_
      have := hwlog q hq q' hq'
      have := hwlog q' hq' q hq
      exact pair_eq_of_snd h hσ (mem_filter.1 hq).1 (mem_filter.1 hq').1 (by omega)
    exact_mod_cast this
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have c3 : (S3.card : ℝ) ≤ B * (4 * Real.log N * (N : ℝ) ^ η + 1) := by
    let g : ℕ × ℕ → ℝ := fun q =>
      (a * (q.1 : ℝ) ^ α - Real.log D + 2 * Real.log N) * (N : ℝ) ^ η
    have hup : ∀ q ∈ S3, F q.1 ≤ D * (N : ℝ) ^ 2 := by
      intro q hq
      obtain ⟨hqS, hq1, hq2⟩ := mem_filter.1 hq
      obtain ⟨g1, g2, g3, g4⟩ := mem_pairSet.1 hqS
      have e := hgap q.1 q.2 g2 g3 g1
      have b1 := (hmF q.1 hq1 (by omega)).1
      have p1 := h.pos g2
      have p2 := h.pos (g2.trans g3.le)
      have h3' : 2 ≤ c₀ * N := by rw [div_le_iff₀ hc₀] at h3; linarith
      have hD' : (m q.1 : ℝ) * (c₀ / N) ≤ D ∨ (m q.1 : ℝ) ≤ D := by
        have hlt : (m q.1 : ℝ) < m q.2 := by
          exact_mod_cast h.strictMonoOn g2 (show k₀ ≤ q.2 by omega) g3
        rcases hσ with rfl | rfl
        · left; linarith
        · right; linarith
      rcases hD' with hd | hd
      · have e1 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (N : ℝ) ^ 2)
        have e2 : (m q.1 : ℝ) * (c₀ / N) * (N : ℝ) ^ 2 = m q.1 * (c₀ * N) := by field_simp
        rw [e2] at e1
        have e3 := mul_le_mul_of_nonneg_left h3' p1.le
        linarith
      · have e3 := mul_le_mul_of_nonneg_left hN2 hD.le
        linarith
    have hg0 : ∀ q ∈ S3, 0 ≤ g q ∧ g q ≤ 4 * Real.log N * (N : ℝ) ^ η := by
      intro q hq
      have e1 := Real.log_le_log (hF0 q.1) (hup q hq)
      have e2 := Real.log_le_log hD (mem_filter.1 hq).2.2
      rw [Real.log_mul (hF0 _).ne' (by positivity), Real.log_exp, Real.log_pow] at e2
      rw [Real.log_mul hD.ne' (by positivity), Real.log_exp, Real.log_pow] at e1
      push_cast at e1 e2
      constructor
      · exact mul_nonneg (by linarith) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hmaps : ∀ q ∈ S3, ⌊g q⌋₊ ∈ range (⌊4 * Real.log N * (N : ℝ) ^ η⌋₊ + 1) := by
      intro q hq
      have := Nat.floor_le_floor (hg0 q hq).2
      exact mem_range.2 (by omega)
    have hcell : ∀ i ∈ range (⌊4 * Real.log N * (N : ℝ) ^ η⌋₊ + 1),
        #{q ∈ S3 | ⌊g q⌋₊ = i} ≤ B := by
      intro i _
      refine hB N h1 m hm h.strictMonoOn D σ
        (Real.log D - 2 * Real.log N + i * (N : ℝ) ^ (-η)) hD hσ _ ?_
      have hS : ∀ q ∈ ({q ∈ S3 | ⌊g q⌋₊ = i} : Finset (ℕ × ℕ)), q ∈ S3 :=
        fun q hq => (mem_filter.1 hq).1
      have hP : ∀ q ∈ ({q ∈ S3 | ⌊g q⌋₊ = i} : Finset (ℕ × ℕ)), _ :=
        fun q hq => mem_pairSet.1 (mem_filter.1 (hS q hq)).1
      have hinv : (N : ℝ) ^ (-η) * (N : ℝ) ^ η = 1 := by
        rw [← Real.rpow_add hN0]; simp
      have hback : ∀ q, g q * (N : ℝ) ^ (-η) = a * (q.1 : ℝ) ^ α - Real.log D +
          2 * Real.log N := by
        intro q
        simp only [g]
        rw [mul_assoc, mul_comm ((N : ℝ) ^ η), hinv, mul_one]
      have hneg : 0 < (N : ℝ) ^ (-η) := Real.rpow_pos_of_pos hN0 _
      exact
        { tail := fun q hq => (hP q hq).2.1
          lt := fun q hq => (hP q hq).2.2.1
          le := fun q hq => (hP q hq).1
          eq := fun q hq => (hP q hq).2.2.2
          large := fun q hq => (mem_filter.1 (hS q hq)).2.1
          lower := fun q hq => (mem_filter.1 (hS q hq)).2.2
          upper := fun q hq => hup q (hS q hq)
          cell_left := fun q hq => by
            have e := Nat.floor_le (hg0 q (hS q hq)).1
            rw [(mem_filter.1 hq).2] at e
            have := mul_le_mul_of_nonneg_right e hneg.le
            rw [hback] at this
            linarith
          cell_right := fun q hq => by
            have e := (Nat.lt_floor_add_one (g q)).le
            rw [(mem_filter.1 hq).2] at e
            have := mul_le_mul_of_nonneg_right e hneg.le
            rw [hback] at this
            linarith }
    have h6 := card_le_mul_card_image_of_maps_to hmaps B hcell
    rw [card_range] at h6
    have h7 : (S3.card : ℝ) ≤ B * (⌊4 * Real.log N * (N : ℝ) ^ η⌋₊ + 1) := by exact_mod_cast h6
    refine h7.trans ?_
    gcongr
    exact Nat.floor_le (by positivity)
  have hcard : (S.card : ℝ) ≤ S1.card + (S2.card + S3.card) := by
    have := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    exact_mod_cast this
  have hlog : Real.log N ≤ (N : ℝ) ^ η / η := Real.log_le_rpow_div hN0.le hη0
  have hsq : (N : ℝ) ^ η * (N : ℝ) ^ η = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hN0]; congr 1; rw [hη]; ring
  have hle : (N : ℝ) ^ η ≤ (N : ℝ) ^ ε := by rw [← hsq]; nlinarith
  have c4 : 4 * Real.log N * (N : ℝ) ^ η + 1 ≤ (4 / η + 1) * (N : ℝ) ^ ε := by
    have : 4 * Real.log N * (N : ℝ) ^ η ≤ 4 * ((N : ℝ) ^ η / η) * (N : ℝ) ^ η := by gcongr
    have e : 4 * ((N : ℝ) ^ η / η) * (N : ℝ) ^ η = 4 / η * (N : ℝ) ^ ε := by rw [← hsq]; ring
    rw [e] at this
    linarith
  have c5 := mul_le_mul_of_nonneg_left c4 (Nat.cast_nonneg (α := ℝ) B)
  calc (S.card : ℝ) ≤ ((N : ℝ) ^ η + 1) + (1 + B * (4 * Real.log N * (N : ℝ) ^ η + 1)) := by
        linarith
    _ ≤ 3 * (N : ℝ) ^ ε + B * ((4 / η + 1) * (N : ℝ) ^ ε) := by linarith
    _ = _ := by ring

/-- **Pair estimate.** For every `ε > 0`, each positive target has `O(N ^ ε)` representations as a
difference (`σ = 1`) or sum (`σ = -1`) of two tail frequencies with indices up to `N`. The constant
depends on `a`, `α`, `A`, `C`, `ε` and on the tail constants `c₀`, `k₀`, and on nothing else. -/
theorem pair_estimate {a α A C c₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc₀ : 0 < c₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ → ℤ, Approx a α A C m → TailGap α c₀ k₀ m →
      ∀ N : ℕ, 1 ≤ N → ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 →
        ((pairSet k₀ N m D σ).card : ℝ) ≤ K * (N : ℝ) ^ ε := by
  have hone : ∀ N : ℕ, 1 ≤ N → 1 ≤ (N : ℝ) ^ ε := fun N hN =>
    Real.one_le_rpow (by exact_mod_cast hN) hε.le
  rcases le_or_gt 1 α with h1 | h1
  · obtain ⟨K, hK⟩ := pair_estimate_lacunary h1 hc₀ hk₀
    refine ⟨K, Nat.cast_nonneg K, fun m _ h N hN D σ hD hσ => ?_⟩
    have e1 : ((pairSet k₀ N m D σ).card : ℝ) ≤ K := by exact_mod_cast hK m h N D σ hD hσ
    nlinarith [hone N hN, Nat.cast_nonneg (α := ℝ) K]
  · obtain ⟨K, hK0, hK⟩ := pair_estimate_large ha hα h1 hA hC hc₀ hk₀ hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hK
    refine ⟨K + ((N₁ : ℝ) + 1) ^ 2, by positivity, fun m hm h N hN D σ hD hσ => ?_⟩
    have h2 := hone N hN
    rcases le_total N₁ N with h3 | h3
    · have := hN₁ N h3 m hm h D σ hD hσ
      have h4 : 0 ≤ ((N₁ : ℝ) + 1) ^ 2 * (N : ℝ) ^ ε := by positivity
      linarith
    · have e1 : ((pairSet k₀ N m D σ).card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
        exact_mod_cast pairSet_card_le_sq k₀ N m D σ
      have e2 : ((N : ℝ) + 1) ^ 2 ≤ ((N₁ : ℝ) + 1) ^ 2 := by gcongr
      have h4 : 0 ≤ ((N₁ : ℝ) + 1) ^ 2 := by positivity
      nlinarith [mul_nonneg hK0 (by linarith : 0 ≤ (N : ℝ) ^ ε)]

end ErdosStretchedExponentialFrequencies
