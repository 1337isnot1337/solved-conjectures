import Conjectures.NormalityBeyondPisot.Schedule
import Conjectures.NormalityBeyondPisot.GreedyEntropy

/-!
# The joint step of the phase and of the two orbits

The map `(t, X, Y) ↦ (t + 1 - l r, T_b X, T_a ^ r Y)` with `r = ⌊(t + 1) / l⌋`. For an invariant
probability with uniform phase the information that the phase carries about the dyadic cells of
`(X, Y)` is sublinear.
-/

open MeasureTheory Filter Topology Set Real Asymptotics
open PisotRajchmanNormality

namespace NormalityBeyondPisot

/-- The joint step. -/
noncomputable def jointStep (a b l : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 + 1 - turns l q.1 * l, greedy b q.2.1, (greedy a)^[turns l q.1] q.2.2)

lemma measurable_jointStep (a b l : ℝ) : Measurable (jointStep a b l) := by
  have h1 : Measurable fun q : ℝ × ℝ × ℝ => (turns l q.1 : ℝ) :=
    (measurable_of_countable fun n : ℕ => (n : ℝ)).comp (measurable_turns.comp measurable_fst)
  refine ((measurable_fst.add_const 1).sub (h1.mul_const l)).prodMk
    (((measurable_greedy b).comp (measurable_fst.comp measurable_snd)).prodMk ?_)
  have h2 : Measurable fun p : ℕ × ℝ => (greedy a)^[p.1] p.2 :=
    measurable_from_prod_countable_right fun n => (measurable_greedy a).iterate n
  exact h2.comp ((measurable_turns.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

section continuity

lemma continuousAt_greedy {b x : ℝ} (h : ∀ n : ℤ, b * x ≠ n) : ContinuousAt (greedy b) x := by
  have h1 : ContinuousAt (fun x : ℝ => Int.fract (b * x)) x :=
    ContinuousAt.comp (g := Int.fract) (f := fun x => b * x) (continuousAt_fract (h _)) (by fun_prop)
  exact h1

lemma continuousAt_iterate_greedy {a y : ℝ} (r : ℕ) (h : ∀ i, ∀ n : ℤ, a * (greedy a)^[i] y ≠ n) :
    ContinuousAt (greedy a)^[r] y := by
  induction r with
  | zero => exact continuousAt_id
  | succ r ih =>
    rw [Function.iterate_succ']
    exact ContinuousAt.comp (continuousAt_greedy (h r)) ih

/-- Points of continuity of the joint step. -/
lemma continuousAt_jointStep {a b l : ℝ} (hl : 0 < l) {q : ℝ × ℝ × ℝ} (h0 : 0 ≤ q.1)
    (ht : ∀ n : ℕ, (q.1 + 1) / l ≠ n) (hX : ∀ n : ℤ, b * q.2.1 ≠ n)
    (hY : ∀ i, ∀ n : ℤ, a * (greedy a)^[i] q.2.2 ≠ n) : ContinuousAt (jointStep a b l) q := by
  set r := turns l q.1 with hr
  have h1 : (r : ℝ) < (q.1 + 1) / l := lt_of_le_of_ne (Nat.floor_le (by positivity)) (ht r).symm
  have h2 : (q.1 + 1) / l < r + 1 := Nat.lt_floor_add_one _
  have h3 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 q, turns l p.1 = r := by
    have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ => (p.1 + 1) / l) q := by fun_prop
    filter_upwards [hc.eventually (Ioo_mem_nhds h1 h2)] with p hp
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg r).trans hp.1.le)).2 ⟨hp.1.le, hp.2⟩
  have h4 : jointStep a b l =ᶠ[𝓝 q] fun p => (p.1 + 1 - r * l, greedy b p.2.1, (greedy a)^[r] p.2.2) := by
    filter_upwards [h3] with p hp
    rw [jointStep, hp]
  refine ContinuousAt.congr ?_ h4.symm
  refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk ?_ ?_)
  · exact ContinuousAt.comp (g := greedy b) (f := fun p : ℝ × ℝ × ℝ => p.2.1) (continuousAt_greedy hX)
      (by fun_prop)
  · exact ContinuousAt.comp (g := (greedy a)^[r]) (f := fun p : ℝ × ℝ × ℝ => p.2.2)
      (continuousAt_iterate_greedy r hY) (by fun_prop)

end continuity

section decode

/-- The alphabet of one observation, the number of turns, the next digit of `X` and the next words
of digits of `Y`. -/
abbrev Symbol (a b l : ℝ) : Type := Fin (⌊(l + 1) / l⌋₊ + 1) × Fin (⌊b⌋₊ + 1) ×
  ((r : Fin (⌊(l + 1) / l⌋₊ + 1)) → (Fin r → Fin (⌊a⌋₊ + 1)))

/-- One observation. -/
noncomputable def symbol (a b l : ℝ) (q : ℝ × ℝ × ℝ) : Symbol a b l :=
  (turnSymbol l q.1, digit b q.2.1, fun r => block (greedy a) (digit a) r q.2.2)

lemma measurable_symbol (a b l : ℝ) : Measurable (symbol a b l) :=
  (measurable_turnSymbol.comp measurable_fst).prodMk
    (((measurable_digit b).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_pi_iff.2 fun r => (measurable_block (measurable_greedy a) (measurable_digit a) r).comp
        (measurable_snd.comp measurable_snd)))

/-- The approximation of `Y` read off from a word of observations. -/
noncomputable def decode (a b l : ℝ) : (m : ℕ) → (Fin m → Symbol a b l) → ℝ
  | 0, _ => 0
  | m + 1, w => blockVal a (w 0).1 ((w 0).2.2 (w 0).1) + (a⁻¹) ^ (w 0).1.1 * decode a b l m fun i => w i.succ

variable {a b l : ℝ} (ha : 1 < a) (hl : 0 < l)

lemma snd_iterate (q : ℝ × ℝ × ℝ) (i : ℕ) : ((jointStep a b l)^[i] q).2.1 = (greedy b)^[i] q.2.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', jointStep, ih, Function.iterate_succ_apply']

include ha hl in
lemma decode_eq (m : ℕ) {q : ℝ × ℝ × ℝ} (ht : q.1 ∈ Ico (0 : ℝ) l) (hY : q.2.2 ∈ Ico (0 : ℝ) 1) :
    decode a b l m (block (jointStep a b l) (symbol a b l) m q)
      = q.2.2 - (a⁻¹) ^ total l q.1 m * ((jointStep a b l)^[m] q).2.2 := by
  induction m generalizing q with
  | zero => simp [decode, total_zero hl ht]
  | succ m ih =>
    have h1 : (turnSymbol l q.1).1 = turns l q.1 := turnSymbol_val hl ht.2.le
    have ht' : (jointStep a b l q).1 = q.1 + (1 : ℕ) - total l q.1 1 * l := by
      simp [jointStep, turns, total]
    have hmem : (jointStep a b l q).1 ∈ Ico (0 : ℝ) l := by rw [ht']; exact phase_mem_Ico hl ht.1 1
    have hY' : (jointStep a b l q).2.2 ∈ Ico (0 : ℝ) 1 := iterate_mem_Ico a hY _
    have h2 := ih hmem hY'
    have h3 : total l (jointStep a b l q).1 m + turns l q.1 = total l q.1 (m + 1) := by
      have e : (q.1 + (m + 1 : ℕ)) / l = ((jointStep a b l q).1 + m) / l + turns l q.1 := by
        simp only [jointStep]; push_cast; field_simp; ring
      rw [total, total, e, Nat.floor_add_natCast (div_nonneg (by linarith [hmem.1,
        (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hl.le)]
    have e1 : (fun i : Fin m => block (jointStep a b l) (symbol a b l) (m + 1) q i.succ)
        = block (jointStep a b l) (symbol a b l) m (jointStep a b l q) := by
      funext i; simp only [block, Fin.val_succ, Function.iterate_succ_apply]
    have e2 : block (jointStep a b l) (symbol a b l) (m + 1) q 0 = symbol a b l q := rfl
    rw [decode, e1, h2, e2]
    simp only [symbol]
    rw [blockVal_block ha _ hY, h1, Function.iterate_succ_apply, ← h3, pow_add]
    have e3 : (jointStep a b l q).2.2 = (greedy a)^[turns l q.1] q.2.2 := rfl
    rw [e3]; ring

end decode

/-- **The phase carries a sublinear amount of information about the cells of the two orbits.** -/
theorem info_jointStep_isLittleO {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hirr : Irrational (logb b a))
    {M : Measure (ℝ × ℝ × ℝ)} [IsProbabilityMeasure M]
    (hS : MeasurePreserving (jointStep a b (logb b a)) M M)
    (ht : ∀ᵐ q ∂M, q.1 ∈ Ico (0 : ℝ) (logb b a)) (hX : ∀ᵐ q ∂M, q.2.1 ∈ Ico (0 : ℝ) 1)
    (hY : ∀ᵐ q ∂M, q.2.2 ∈ Ico (0 : ℝ) 1) :
    (fun n : ℕ => info M (MeasurableSpace.comap Prod.fst inferInstance) ⊥
      (fun q => (cell n q.2.1, cell n q.2.2))) =o[atTop] fun n : ℕ => (n : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < log a := log_pos ha
  have hlb : 0 < log b := log_pos hb
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set l := logb b a with hldef
  have hl : 0 < l := logb_pos hb ha
  have hlab : l * log b = log a := by rw [hldef, logb]; field_simp
  have h1 := info_phase_isLittleO hl hS measurable_fst ht (fun q => rfl) hirr (measurable_symbol a b l)
  set m : ℕ → ℕ := fun n => ⌈(log 2 * n + log a) / log b⌉₊ with hm
  have hmt : Tendsto m atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp (Tendsto.atTop_div_const hlb ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hl2)
  have hmO : (fun n : ℕ => (m n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine IsBigO.of_bound ((log 2 + log a) / log b + 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (log 2 * n + log a) / log b)).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    change ((⌈(log 2 * n + log a) / log b⌉₊ : ℕ) : ℝ) ≤ _
    have h4 : (log 2 * n + log a) / log b ≤ (log 2 + log a) / log b * n := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hlb.le
      nlinarith
    rw [add_mul]; linarith
  have h2 := (h1.comp_tendsto hmt).trans_isBigO hmO
  have h3 : (fun n : ℕ => info M (MeasurableSpace.comap Prod.fst inferInstance) ⊥
      (block (jointStep a b l) (symbol a b l) (m n)) + log 4) =o[atTop] fun n : ℕ => (n : ℝ) :=
    h2.add (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)))
  refine (IsBigO.of_norm_le fun n => ?_).trans_isLittleO h3
  have hX' : Measurable fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have hY' : Measurable fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  have hfst : MeasurableSpace.comap (Prod.fst : ℝ × ℝ × ℝ → ℝ) inferInstance
      ≤ (inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)) := measurable_fst.comap_le
  have hcells : Measurable fun q : ℝ × ℝ × ℝ => (cell n q.2.1, cell n q.2.2) :=
    ((measurable_cell n).comp hX').prodMk ((measurable_cell n).comp hY')
  rw [Real.norm_of_nonneg (info_nonneg bot_le hfst hcells)]
  have hmn : log 2 * n + log a ≤ m n * log b := by
    have : (log 2 * n + log a) / log b ≤ m n := Nat.le_ceil _
    rwa [div_le_iff₀ hlb] at this
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hbpow : (b⁻¹) ^ m n ≤ (2⁻¹ : ℝ) ^ n := by
    rw [inv_pow, inv_pow]
    refine inv_anti₀ h2n ?_
    rw [← log_le_log_iff h2n (by positivity), log_pow, log_pow]
    linarith
  refine info_cells_le (P := M) (n := n) bot_le hfst hX' hY'
    (measurable_block hS.measurable (measurable_symbol a b l) (m n))
    (fun w => blockVal b (m n) fun i => (w i).2.1) (decode a b l (m n)) ?_ ?_
  · filter_upwards [hX] with q hq
    have e : (fun i => (block (jointStep a b l) (symbol a b l) (m n) q i).2.1)
        = block (greedy b) (digit b) (m n) q.2.1 := by
      funext i; simp only [block, symbol, snd_iterate]
    rw [e, blockVal_block hb _ hq]
    have h5 := iterate_mem_Ico b hq (m n)
    have h7 : 0 < (b⁻¹) ^ m n := by positivity
    refine ⟨⟨hq.1, hq.2.le⟩, ?_, ?_⟩
    · nlinarith [h5.1]
    · nlinarith [h5.2]
  · filter_upwards [hY, ht, ae_all_iff.2 fun i => (hS.iterate i).quasiMeasurePreserving.ae hY] with q hq hqt hqi
    rw [decode_eq ha hl (m n) hqt hq]
    have h5 := hqi (m n)
    have h7 : 0 < (a⁻¹) ^ total l q.1 (m n) := by positivity
    have h8 : (a⁻¹) ^ total l q.1 (m n) ≤ (2⁻¹ : ℝ) ^ n := by
      rw [inv_pow, inv_pow]
      refine inv_anti₀ h2n ?_
      rw [← log_le_log_iff h2n (by positivity), log_pow, log_pow]
      have h9 : (q.1 + m n) / l < total l q.1 (m n) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hl] at h9
      have h10 : (m n : ℝ) ≤ (total l q.1 (m n) + 1) * l := by linarith [hqt.1]
      have h11 := mul_le_mul_of_nonneg_right h10 hlb.le
      rw [mul_assoc, hlab] at h11
      linarith
    refine ⟨⟨hq.1, hq.2.le⟩, ?_, ?_⟩
    · nlinarith [h5.1]
    · nlinarith [h5.2]

end NormalityBeyondPisot
