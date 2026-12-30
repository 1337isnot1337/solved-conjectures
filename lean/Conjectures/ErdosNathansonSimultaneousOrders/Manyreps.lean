import Conjectures.ErdosNathansonSimultaneousOrders.Blocks

/-!
# Almost surely the random set has many disjoint balanced representations
-/

namespace ErdosNathansonSimultaneousOrders

open MeasureTheory Filter Finset
open scoped ENNReal

/-- The number of blocks used for the target `z`. -/
noncomputable def nblocks (z : ℕ) : ℕ := ⌈2 * Real.log z ^ 3⌉₊

/-- The spacing used for the target `z`. -/
noncomputable def spacing (n z : ℕ) : ℕ := z / (8 * (n + 1) ^ 3 * nblocks z)

/-- A family of balanced representations of `z` all of whose entries lie in `V`. -/
def BalancedFam {w : ℕ} (V : Set ℕ) (q : ℕ) (r : Fin w → ℕ) (z : ℕ)
    (F : Finset (Fin w → ℕ)) : Prop :=
  (∀ x ∈ F, IsRep V q r z x ∧ ∀ i, z ≤ 2 * w * x i ∧ w * x i ≤ 2 * z) ∧ DisjFam F

lemma eventually_log_cube_le {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∀ᶠ z : ℕ in atTop, Real.log z ^ 3 ≤ c * (z : ℝ) ^ β := by
  have h := (isLittleO_log_rpow_atTop (r := β / 3) (by positivity)).def
    (c := c ^ (3 : ℝ)⁻¹) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))]
    with z hz
  obtain ⟨hz, h1⟩ := hz
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hz
  refine (pow_le_pow_left₀ (Real.log_nonneg h1) hz 3).trans (le_of_eq ?_)
  have e1 : (c ^ (3 : ℝ)⁻¹) ^ 3 = c := by
    exact_mod_cast Real.rpow_inv_natCast_pow hc.le three_ne_zero
  have e2 : ((z : ℝ) ^ (β / 3)) ^ 3 = (z : ℝ) ^ β := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1; push_cast; ring
  rw [mul_pow, e1, e2]

/-- The quantitative facts about the parameters which hold for all large targets. -/
lemma eventually_params {α : ℝ} (n q : ℕ) (hn : 3 ≤ n) (hq : 0 < q) (hα1 : α < 1)
    (h1 : 1 < ((n + 1 : ℕ) : ℝ) * α) (M : ℝ) :
    ∀ᶠ z : ℕ in atTop,
      BlockOK q n z (spacing n z) (nblocks z) (spacing n z / q) ∧
      M ≤ (spacing n z / q : ℕ) * (((z : ℝ) / (2 * (n + 1 : ℕ))) ^ (α - 1)) ∧
      M ≤ ((spacing n z / q : ℕ) : ℝ) ^ n * ((2 * (z : ℝ) / (n + 1 : ℕ)) ^ (α - 1)) ^ (n + 1) := by
  set w : ℝ := ((n + 1 : ℕ) : ℝ) with hw
  have hw4 : (4 : ℝ) ≤ w := by rw [hw]; exact_mod_cast Nat.succ_le_succ hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hα0 : 0 < α := by
    by_contra h
    push Not at h
    have : w * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  set β : ℝ := (w * α - 1) / (2 * n) with hβ
  have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
  have hβα : β < α := by
    rw [hβ, div_lt_iff₀ (by linarith)]
    have e : w = n + 1 := by rw [hw]; push_cast; ring
    have h3 : α ≤ (n : ℝ) * α := le_mul_of_one_le_left hα0.le (by linarith)
    rw [e]; nlinarith
  have hβ1 : β < 1 := hβα.trans hα1
  set c : ℝ := 1 / (128 * w ^ 3 * q) with hc
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc0 : 0 < c := by positivity
  have hlim : ∀ (e K : ℝ), 0 < e → ∀ᶠ z : ℕ in atTop, K ≤ (z : ℝ) ^ e := fun e K he =>
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  have hlog1 : ∀ᶠ z : ℕ in atTop, (1 : ℝ) ≤ Real.log z :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_log_cube_le hβ0 one_pos, hlog1, eventually_gt_atTop 0,
    hlim (1 - β) (2 * (n + 3) / c) (by linarith),
    hlim (α - β) (M / (c * (1 / (2 * w)) ^ (α - 1))) (by linarith),
    hlim ((w * α - 1) / 2) (M / (c ^ n * ((2 / w) ^ (α - 1)) ^ (n + 1))) (by linarith),
    eventually_ge_atTop (4 * (n + 1))] with z hlc hl1 hz0 hA hB hC hz4
  have hz : (0 : ℝ) < z := by exact_mod_cast hz0
  rw [one_mul] at hlc
  set L := nblocks z with hL
  have hl3 : (1 : ℝ) ≤ Real.log z ^ 3 := one_le_pow₀ hl1
  have hL1 : (1 : ℝ) ≤ L := by
    have := Nat.le_ceil (2 * Real.log z ^ 3)
    rw [hL, nblocks]; linarith
  have hL4 : (L : ℝ) ≤ 4 * (z : ℝ) ^ β := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log z ^ 3 by positivity)
    rw [hL, nblocks]; linarith
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  set δ := spacing n z with hδ
  set h := δ / q with hh
  set D := 8 * (n + 1) ^ 3 * L with hD
  have hD0 : 0 < D := by positivity
  have hzpow : (z : ℝ) ^ (1 - β) * z ^ β = z := by
    rw [← Real.rpow_add hz, sub_add_cancel, Real.rpow_one]
  -- lower bound for `h`
  have hδlow : (z : ℝ) < ((δ : ℝ) + 1) * D := by
    have : z < (z / D + 1) * D := by
      have h1 := Nat.div_add_mod z D
      have h2 := Nat.mod_lt z hD0
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (z / D)]; omega
    rw [hδ, spacing, ← hL, ← hD]
    exact_mod_cast this
  have hhlow : (δ : ℝ) + 1 ≤ ((h : ℝ) + 1) * q := by
    have : δ + 1 ≤ (δ / q + 1) * q := by
      have h1 := Nat.div_add_mod δ q
      have h2 := Nat.mod_lt δ hq
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (δ / q)]; omega
    rw [hh]; exact_mod_cast this
  have hDle : (D : ℝ) * q ≤ (z : ℝ) ^ β / c := by
    have e : (D : ℝ) = 8 * w ^ 3 * L := by rw [hD, hw]; push_cast; ring
    rw [e, hc, div_div_eq_mul_div, div_one]
    have := mul_le_mul_of_nonneg_left hL4 (show 0 ≤ 8 * w ^ 3 * (q : ℝ) by positivity)
    have h0 : 0 ≤ w ^ 3 * (q : ℝ) * z ^ β := by positivity
    linarith
  have hzc : c * (z : ℝ) ^ (1 - β) ≤ (h : ℝ) + 1 := by
    have h3 : (z : ℝ) < ((h : ℝ) + 1) * ((z : ℝ) ^ β / c) := by
      refine hδlow.trans_le ?_
      refine (mul_le_mul_of_nonneg_right hhlow (Nat.cast_nonneg _)).trans ?_
      rw [mul_assoc, mul_comm (q : ℝ)]
      exact mul_le_mul_of_nonneg_left hDle (by positivity)
    have hzβ : (0 : ℝ) < z ^ β := Real.rpow_pos_of_pos hz _
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < z ^ β / c by positivity)
    have e : c * (z : ℝ) ^ (1 - β) * (z ^ β / c) = z := by
      rw [show c * (z : ℝ) ^ (1 - β) * (z ^ β / c) = z ^ (1 - β) * z ^ β by field_simp, hzpow]
    rw [e]; exact h3.le
  have hbig : 2 * ((n : ℝ) + 3) ≤ c * (z : ℝ) ^ (1 - β) := by
    rw [div_le_iff₀ hc0] at hA; linarith
  have hhh : c / 2 * (z : ℝ) ^ (1 - β) ≤ h := by linarith
  have hhn : n + 2 ≤ h := by
    have : (n : ℝ) + 2 ≤ h := by linarith
    exact_mod_cast this
  have hqh : q * h ≤ δ := Nat.mul_div_le δ q
  have hok : BlockOK q n z δ L h := by
    refine ⟨hq, hn, hqh, ?_, ?_, hz4⟩
    · have : h ≤ q * h := Nat.le_mul_of_pos_left _ hq
      omega
    · rw [hδ, spacing, ← hL, ← hD]; exact Nat.mul_div_le z D
  have hhalf : c * (z : ℝ) ^ (1 - β) / 2 ≤ h := by linarith
  -- a slightly stronger constant
  have hhq : c * (z : ℝ) ^ (1 - β) ≤ h := by
    have h3 : (z : ℝ) ≤ 2 * ((q * h : ℕ) : ℝ) * D * 2 := by
      have hδq : (δ : ℝ) + 1 ≤ 2 * ((q * h : ℕ) : ℝ) := by
        have : δ + 1 ≤ 2 * (q * h) := by
          have h1 := Nat.div_add_mod δ q
          have h2 := Nat.mod_lt δ hq
          have h4 : q * 1 ≤ q * h := Nat.mul_le_mul_left _ (by omega)
          rw [← hh] at h1; omega
        exact_mod_cast this
      have := mul_le_mul_of_nonneg_right hδq (Nat.cast_nonneg (α := ℝ) D)
      have h5 : (0 : ℝ) ≤ 2 * ((q * h : ℕ) : ℝ) * D := by positivity
      linarith
    have h6 : (z : ℝ) ≤ h * ((z : ℝ) ^ β / c) := by
      have e : (D : ℝ) = 8 * w ^ 3 * L := by rw [hD, hw]; push_cast; ring
      have h7 := mul_le_mul_of_nonneg_left hL4
        (show 0 ≤ 32 * w ^ 3 * (q : ℝ) * h by positivity)
      rw [hc, div_div_eq_mul_div, div_one]
      push_cast at h3
      rw [e] at h3
      linarith
    have hzβ : (0 : ℝ) < z ^ β := Real.rpow_pos_of_pos hz _
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < z ^ β / c by positivity)
    have e : c * (z : ℝ) ^ (1 - β) * (z ^ β / c) = z := by
      rw [show c * (z : ℝ) ^ (1 - β) * (z ^ β / c) = z ^ (1 - β) * z ^ β by field_simp, hzpow]
    rw [e]; exact h6
  refine ⟨hok, ?_, ?_⟩
  · have e : (z : ℝ) / (2 * w) = z * (1 / (2 * w)) := by ring
    rw [e, Real.mul_rpow hz.le (by positivity)]
    have hk : 0 < c * (1 / (2 * w)) ^ (α - 1) :=
      mul_pos hc0 (Real.rpow_pos_of_pos (by positivity) _)
    rw [div_le_iff₀ hk] at hB
    have e2 : (z : ℝ) ^ (1 - β) * z ^ (α - 1) = z ^ (α - β) := by
      rw [← Real.rpow_add hz]; congr 1; ring
    calc M ≤ (z : ℝ) ^ (α - β) * (c * (1 / (2 * w)) ^ (α - 1)) := hB
      _ = (c * z ^ (1 - β)) * (z ^ (α - 1) * (1 / (2 * w)) ^ (α - 1)) := by rw [← e2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hhq
          (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg (by positivity) _))
  · have e : 2 * (z : ℝ) / w = z * (2 / w) := by ring
    rw [e, Real.mul_rpow hz.le (by positivity), mul_pow]
    have hk : 0 < c ^ n * ((2 / w) ^ (α - 1)) ^ (n + 1) :=
      mul_pos (pow_pos hc0 _) (pow_pos (Real.rpow_pos_of_pos (by positivity) _) _)
    rw [div_le_iff₀ hk] at hC
    have e2 : ((z : ℝ) ^ (1 - β)) ^ n * (z ^ (α - 1)) ^ (n + 1) = z ^ ((w * α - 1) / 2) := by
      rw [← Real.rpow_mul_natCast hz.le, ← Real.rpow_mul_natCast hz.le, ← Real.rpow_add hz]
      congr 1
      have e3 : β * n = (w * α - 1) / 2 := by
        rw [hβ]; field_simp
      have e4 : w = n + 1 := by rw [hw]; push_cast; ring
      push_cast
      rw [e4] at e3 ⊢
      linear_combination -e3
    calc M ≤ (z : ℝ) ^ ((w * α - 1) / 2) * (c ^ n * ((2 / w) ^ (α - 1)) ^ (n + 1)) := hC
      _ = (c * z ^ (1 - β)) ^ n * ((z ^ (α - 1)) ^ (n + 1) * ((2 / w) ^ (α - 1)) ^ (n + 1)) := by
          rw [← e2, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hc0.le (Real.rpow_nonneg hz.le _)) hhq _)
          (mul_nonneg (pow_nonneg (Real.rpow_nonneg hz.le _) _)
            (pow_nonneg (Real.rpow_nonneg (by positivity) _) _))

/-- A block contains a representation with probability at least one half. -/
lemma block_prob {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {q n z δ L h : ℕ} (ok : BlockOK q n z δ L h)
    (r : Fin (n + 1) → ℕ) {b : ℕ} (hb : b < L)
    (hμ : 2 + 2 ≤ (h : ℝ) ^ n * ((2 * (z : ℝ) / (n + 1 : ℕ)) ^ (α - 1)) ^ (n + 1))
    (hsm : 2 * n * 8 ^ (n + 1) ≤ (h : ℝ) * (((z : ℝ) / (2 * (n + 1 : ℕ))) ^ (α - 1))) :
    1 / 2 ≤ (resμ α).real (⋃ k : Fin n → Fin h, inc (univ.image (bkTuple q z δ b r k))) := by
  classical
  set p0 : ℝ := (2 * (z : ℝ) / (n + 1 : ℕ)) ^ (α - 1) with hp0
  set p1 : ℝ := ((z : ℝ) / (2 * (n + 1 : ℕ))) ^ (α - 1) with hp1
  have hz4 := ok.hz
  have hzpos : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hn3 := ok.hn
  have hw : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp00 : 0 < p0 := Real.rpow_pos_of_pos (by positivity) _
  have hp10 : 0 < p1 := Real.rpow_pos_of_pos (by positivity) _
  have hp14 : p1 ≤ 4 * p0 := by
    have e : (2 * (z : ℝ) / (n + 1 : ℕ)) = 4 * (z / (2 * (n + 1 : ℕ))) := by ring
    rw [hp0, hp1, e, Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc]
    refine le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) ?_
    have h1 : (4 : ℝ) ^ (-1 : ℝ) ≤ 4 ^ (α - 1) := by
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h1
    linarith
  have hentry : ∀ (k : Fin n → Fin h) (i), p0 ≤ (bkTuple q z δ b r k i : ℝ) ^ (α - 1) ∧
      (bkTuple q z δ b r k i : ℝ) ^ (α - 1) ≤ p1 := by
    intro k i
    have hF := (bk_facts ok r hb k).2.2.2.2 i
    have hx : 0 < bkTuple q z δ b r k i := by
      rcases Nat.eq_zero_or_pos (bkTuple q z δ b r k i) with h0 | h0
      · rw [h0, Nat.mul_zero] at hF; omega
      · exact h0
    have hxR : (0 : ℝ) < bkTuple q z δ b r k i := by exact_mod_cast hx
    constructor
    · refine Real.rpow_le_rpow_of_nonpos hxR ?_ (by linarith)
      rw [le_div_iff₀ hw, mul_comm]
      exact_mod_cast hF.2
    · refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hF.1
  set T : (Fin n → Fin h) → Finset ℕ := fun k => univ.image (bkTuple q z δ b r k) with hT
  set P : (Fin n → Fin h) → ℝ := fun k => ∏ i, (bkTuple q z δ b r k i : ℝ) ^ (α - 1) with hP
  have hP0 : ∀ k, 0 ≤ P k := fun k => prod_nonneg fun _ _ => bias_nonneg _ _
  have hmeas : ∀ U : Finset ℕ, (resμ α).real (inc U) = ∏ x ∈ U, (x : ℝ) ^ (α - 1) := by
    intro U
    rw [measureReal_def, resμ_inc hα1, ENNReal.toReal_ofReal]
    exact prod_nonneg fun _ _ => bias_nonneg _ _
  have hPk : ∀ k, (resμ α).real (inc (T k)) = P k := fun k => by
    rw [hmeas, hT, prod_image (bk_injective ok r hb k).injOn]
  set μ : ℝ := ∑ k, P k with hμdef
  have hμlow : (h : ℝ) ^ n * p0 ^ (n + 1) ≤ μ := by
    have : ∀ k, p0 ^ (n + 1) ≤ P k := by
      intro k
      have := prod_le_prod₀ (s := univ) (fun _ _ => hp00.le) fun i _ => (hentry k i).1
      simpa using this
    have h2 := sum_le_sum (s := univ) fun k _ => this k
    simpa using h2
  have hμ4 : 4 ≤ μ := by linarith [hμ.trans hμlow]
  -- pairs of candidates, classified by the set of positions where they differ
  set D : (Fin n → Fin h) → (Fin n → Fin h) → Finset (Fin (n + 1)) := fun k k' =>
    univ.filter fun i => bkTuple q z δ b r k' i ≠ bkTuple q z δ b r k i with hD
  have hpair : ∀ k k', (resμ α).real (inc (T k) ∩ inc (T k')) =
      P k * ∏ i ∈ D k k', (bkTuple q z δ b r k' i : ℝ) ^ (α - 1) := by
    intro k k'
    have hu : inc (T k) ∩ inc (T k') = inc (T k ∪ (D k k').image (bkTuple q z δ b r k')) := by
      ext ω
      simp only [inc, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨h1, h2⟩ x (hx | hx)
        · exact h1 x hx
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
          exact h2 _ (mem_image_of_mem _ (mem_univ _))
      · intro h1
        refine ⟨fun x hx => h1 x (Or.inl hx), fun x hx => ?_⟩
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        by_cases hi : i ∈ D k k'
        · exact h1 _ (Or.inr (mem_image_of_mem _ hi))
        · simp only [hD, mem_filter, mem_univ, true_and, not_not] at hi
          exact h1 _ (Or.inl (hi ▸ mem_image_of_mem _ (mem_univ _)))
    have hdisj : Disjoint (T k) ((D k k').image (bkTuple q z δ b r k')) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, he⟩ := mem_image.1 hx'
      have hij := (bk_distinct ok r hb hb k' k j i he).2
      subst hij
      exact (mem_filter.1 hj).2 he
    rw [hu, hmeas, prod_union hdisj, prod_image (bk_injective ok r hb k').injOn, ← hmeas, hPk]
  set H : ℕ → ℝ := fun s => (h : ℝ) ^ (n - s) * p1 ^ (n + 1 - s) with hH
  have hinner : ∀ k, ∑ k', (resμ α).real (inc (T k) ∩ inc (T k')) ≤
      P k * (μ + 1 + ∑ U ∈ (univ : Finset (Finset (Fin (n + 1)))).filter
        (fun U => U ≠ ∅ ∧ U ≠ univ), H U.card) := by
    intro k
    simp only [hpair]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hP0 k)
    set A : (Fin n → Fin h) → Finset (Fin (n + 1)) := fun k' => (D k k')ᶜ with hA
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := A) (fun _ _ => mem_univ _)]
    set f : (Fin n → Fin h) → ℝ := fun k' => ∏ i ∈ D k k', (bkTuple q z δ b r k' i : ℝ) ^ (α - 1)
    set good := (univ : Finset (Finset (Fin (n + 1)))).filter (fun U => U ≠ ∅ ∧ U ≠ univ)
      with hgood
    have hsplit : (univ : Finset (Finset (Fin (n + 1)))) = insert ∅ (insert univ good) := by
      ext U
      simp only [mem_univ, hgood, mem_insert, mem_filter, true_and, true_iff]
      tauto
    have hne : (∅ : Finset (Fin (n + 1))) ≠ univ :=
      (univ_nonempty (α := Fin (n + 1))).ne_empty.symm
    have h1 : (∅ : Finset (Fin (n + 1))) ∉ insert univ good := by
      simp [hgood, hne]
    have h2 : (univ : Finset (Fin (n + 1))) ∉ good := by simp [hgood]
    rw [hsplit, sum_insert h1, sum_insert h2, ← add_assoc]
    refine add_le_add (add_le_add ?_ ?_) (sum_le_sum fun U hU => ?_)
    · refine le_trans (sum_le_sum (g := P) fun k' hk' => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hP0 _)
      have : D k k' = univ := by
        have := (mem_filter.1 hk').2
        rwa [hA, compl_eq_empty_iff] at this
      simp only [this, hP]
      exact le_rfl
    · have hsub : (univ.filter fun k' => A k' = univ) ⊆ {k} := by
        intro k' hk'
        have : D k k' = ∅ := by
          have := (mem_filter.1 hk').2
          rwa [hA, compl_eq_univ_iff] at this
        rw [mem_singleton]
        funext i
        have hi : bkTuple q z δ b r k' i.castSucc = bkTuple q z δ b r k i.castSucc := by
          by_contra hc
          have : i.castSucc ∈ D k k' := mem_filter.2 ⟨mem_univ _, hc⟩
          simp [‹D k k' = ∅›] at this
        simp only [bkTuple, Fin.snoc_castSucc, bkEntry] at hi
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left ok.hq (Nat.add_left_cancel hi))
      have hfk : f k = 1 := by
        have : D k k = ∅ := by simp [hD]
        simp [f, this]
      refine (sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => prod_nonneg fun _ _ => bias_nonneg _ _)).trans ?_
      rw [sum_singleton]
      exact hfk.le
    · have hU' := (mem_filter.1 hU).2
      have hUc : U.card ≤ n + 1 := card_finset_fin_le U
      have hterm : ∀ k' ∈ univ.filter (fun k' => A k' = U), f k' ≤ p1 ^ (n + 1 - U.card) := by
        intro k' hk'
        have hDU : D k k' = Uᶜ := by
          have := (mem_filter.1 hk').2
          rw [← this, hA, compl_compl]
        refine (prod_le_prod₀ (fun _ _ => bias_nonneg _ _)
          fun i _ => (hentry k' i).2).trans_eq ?_
        rw [prod_const, hDU, card_compl, Fintype.card_fin]
      refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul, hH]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp10.le _)
      have hsub : (univ.filter fun k' => A k' = U) ⊆ univ.filter fun k' =>
          ∀ i ∈ U, bkTuple q z δ b r k' i = bkTuple q z δ b r k i := by
        intro k' hk'
        refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
        rw [← (mem_filter.1 hk').2, hA, mem_compl] at hi
        by_contra hc
        exact hi (mem_filter.2 ⟨mem_univ _, hc⟩)
      exact_mod_cast (card_le_card hsub).trans (bk_agree_card ok r hb k U hU'.2)
  have hh1 : (1 : ℝ) ≤ h * p1 := by
    refine le_trans ?_ hsm
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : (1 : ℝ) ≤ 8 ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hHsum : ∑ U ∈ (univ : Finset (Finset (Fin (n + 1)))).filter
      (fun U => U ≠ ∅ ∧ U ≠ univ), H U.card ≤ μ / 2 := by
    have hhpos : (0 : ℝ) < h := by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · simp [h0] at hh1; linarith
      · exact_mod_cast h0
    have hb' : ∀ U ∈ (univ : Finset (Finset (Fin (n + 1)))).filter
        (fun U => U ≠ ∅ ∧ U ≠ univ), H U.card ≤ (h : ℝ) ^ n * p1 ^ (n + 1) / (h * p1) := by
      intro U hU
      have hU' := (mem_filter.1 hU).2
      have h1 : 1 ≤ U.card := card_pos.2 (nonempty_iff_ne_empty.2 hU'.1)
      have h2 : U.card ≤ n := by
        have := card_lt_card (ssubset_univ_iff.2 hU'.2)
        rw [card_univ, Fintype.card_fin] at this
        omega
      rw [le_div_iff₀ (by positivity), hH]
      obtain ⟨s, hs⟩ : ∃ s, U.card = s + 1 := ⟨U.card - 1, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, n = s + 1 + t := ⟨n - (s + 1), by omega⟩
      have e1 : n - U.card = t := by omega
      have e2 : n + 1 - U.card = t + 1 := by omega
      simp only [e1, e2]
      have e3 : (h : ℝ) ^ t * p1 ^ (t + 1) * (h * p1) = (h : ℝ) ^ (t + 1) * p1 ^ (t + 2) := by
        ring
      have e4 : (h : ℝ) ^ n * p1 ^ (n + 1) =
          (h : ℝ) ^ (t + 1) * p1 ^ (t + 2) * ((h : ℝ) * p1) ^ s := by
        rw [mul_pow, show n = t + 1 + s by omega]; ring
      rw [e3, e4]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh1)
    refine (sum_le_card_nsmul _ _ _ hb').trans ?_
    rw [nsmul_eq_mul]
    have hc : ((univ : Finset (Finset (Fin (n + 1)))).filter
        (fun U => U ≠ ∅ ∧ U ≠ univ)).card ≤ 2 ^ (n + 1) := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    have h2 : (h : ℝ) ^ n * p1 ^ (n + 1) ≤ 4 ^ (n + 1) * μ := by
      have h3 : p1 ^ (n + 1) ≤ 4 ^ (n + 1) * p0 ^ (n + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hp10.le hp14 _
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hμlow (by positivity)
    have h5 : (2 : ℝ) ^ (n + 1) * 4 ^ (n + 1) = 8 ^ (n + 1) := by rw [← mul_pow]; norm_num
    have h6 : (2 : ℝ) * 8 ^ (n + 1) ≤ h * p1 := by
      refine le_trans ?_ hsm
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h7 : (0 : ℝ) ≤ 8 ^ (n + 1) := by positivity
      nlinarith
    have hμ0 : (0 : ℝ) ≤ μ := by linarith
    have hhp : (0 : ℝ) < h * p1 := by linarith
    rw [← mul_div_assoc, div_le_iff₀ hhp]
    calc _ ≤ (2 : ℝ) ^ (n + 1) * (4 ^ (n + 1) * μ) :=
          mul_le_mul (by exact_mod_cast hc) h2 (by positivity) (by positivity)
      _ = μ / 2 * (2 * 8 ^ (n + 1)) := by rw [← mul_assoc, h5]; ring
      _ ≤ μ / 2 * (h * p1) := mul_le_mul_of_nonneg_left h6 (by linarith)
  have hsecond := sq_sum_le_mul_union (resμ α) (univ : Finset (Fin n → Fin h))
    (fun k => inc (T k)) (fun k _ => measurableSet_inc _)
  simp only [hPk, mem_univ, Set.iUnion_true] at hsecond
  rw [← hμdef] at hsecond
  have hdouble : ∑ k, ∑ k', (resμ α).real (inc (T k) ∩ inc (T k')) ≤ μ * (2 * μ) := by
    refine (sum_le_sum fun k _ => (hinner k).trans
      (mul_le_mul_of_nonneg_left (show _ ≤ 2 * μ by linarith) (hP0 k))).trans_eq ?_
    rw [← sum_mul]
  have h9 := hsecond.trans (mul_le_mul_of_nonneg_right hdouble measureReal_nonneg)
  have hμ0 : 0 < μ := by linarith
  have h10 : μ ^ 2 * (1 / 2) ≤ μ ^ 2 * (resμ α).real (⋃ k, inc (T k)) := by nlinarith
  exact le_of_mul_le_mul_left h10 (by positivity)

end ErdosNathansonSimultaneousOrders
