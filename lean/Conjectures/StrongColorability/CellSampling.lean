import Conjectures.StrongColorability.Cells

/-!
# The local sampling theorem in cells

The selection probabilities are large on the average, for all weights. A fixed point gives weights for
which every selection probability is large enough, and an independent thinning makes them exact. The
result is the local sampling theorem with distances measured in the graph on the cells.
`Conjectures.StrongColorability.Sampling` states it for the vertices of a partitioned graph.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- The selection rates exceed a multiple of the reciprocal cell sizes on the average. -/
lemma rate_large {G : SimpleGraph V} {cell : ι → Finset V}
    (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j) {s D C : ℕ} {Sh : Type} [Fintype Sh]
    [Nonempty Sh] (hs : 0 < s) (hC : 0 < C) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s)}
    (hf : ∀ G w, Parted G → (∀ a, 0 ≤ w a) → (∀ c col, Pit G w (f c G w col)) ∧
          (1 - α) * ((∑ a, delW w (Heavy G D) a) / s) ≤
            Ex (unifW ι C) fun col => av fun c => ∑ i, val w (f c G w col) i)
    {b : ℕ} (hb : 0 < b) (hbc : ∀ i, b ≤ (cell i).card) {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hd : (2 + ε) * d ≤ b) (hsD : s = 2 * D) (hD : 2 * (2 + ε) / (α * ε ^ 2) ≤ D)
    (deg : ∀ i, ∀ u ∈ cell i, (univ.filter fun v => G.Adj u v ∧ ∃ j, v ∈ cell j).card ≤ d)
    {N : ℕ} (hN : 0 < N) {w : V → ℝ} (w0 : ∀ v, 0 ≤ w v) (w1 : ∀ v, w v ≤ 1)
    (off : ∀ v, (¬ ∃ i, v ∈ cell i) → w v = 0) :
    (1 - α) * (1 - α) * (∑ v, w v * inv cell v) - 2 * (Fintype.card V / N) ≤
      ∑ v, w v * rate G cell N f w v := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc : ∀ i, 0 < (cell i).card := fun i => hb.trans_le (hbc i)
  have hp := slotP_prob (s := s) hc
  have hu := unifW_prob (ι := ι) hC
  have ht : IsProb fun p : ι × V => tent N (w p.2) :=
    ⟨fun p k => tent_nonneg _ _ _, fun p => tent_sum (w0 _) (w1 _)⟩
  have e : ∑ v, w v * rate G cell N f w v =
      Ex (fun p : ι × V => tent N (w p.2)) fun g => av fun c => Ex (slotP (s := s) cell) fun X =>
        Ex (unifW ι C) fun col => ∑ v, w v *
          if v ∈ pick G cell (f c) (fun i v => g (i, v)) X col then (1 : ℝ) else 0 := by
    unfold rate
    rw [← av_Ex]
    simp only [← av_mul, ← Ex_const_mul, ← Ex_sum, ← av_sum]
  rw [e]
  refine le_trans (Ex_const ht _).ge (Ex_mono_supp ht fun g hg => ?_)
  set r := rnd cell fun i v => g (i, v) with hr
  have near : ∀ v, |r v - w v| ≤ 1 / N := by
    intro v
    by_cases hv : ∃ i, v ∈ cell i
    · obtain ⟨i, hi⟩ := hv
      have h1 := tent_near (wt_ne_zero hg (i, v))
      have h2 : r v = ((g (i, v) : ℕ) : ℝ) / N := glue_eq hdis _ hi
      have h3 : r v - w v = -((N * w v - ((g (i, v) : ℕ) : ℝ)) / N) := by
        rw [h2]; field_simp; ring
      rw [h3, abs_neg, abs_div, abs_of_pos hN']
      exact div_le_div_of_nonneg_right h1 hN'.le
    · have h2 : r v = 0 := glue_off _ hv
      rw [h2, off v hv, sub_self, abs_zero]; positivity
  have r0 : ∀ v, 0 ≤ r v := fun v => by rw [hr]; unfold rnd glue; split_ifs <;> positivity
  have hV : ∑ _v : V, (1 / N : ℝ) = Fintype.card V / N := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
  have key := picked_expectation (w := r) hdis hs hC hα1 hf hb hbc hε hα hd hsD hD deg r0
  have i0 : ∀ v, 0 ≤ inv cell v ∧ inv cell v ≤ 1 := by
    intro v
    by_cases hv : ∃ i, v ∈ cell i
    · obtain ⟨i, hi⟩ := hv
      rw [inv, glue_eq hdis _ hi]
      refine ⟨by positivity, ?_⟩
      have : (1 : ℝ) ≤ (cell i).card := by exact_mod_cast hc i
      exact (div_le_one (by linarith)).2 this
    · rw [inv, glue_off _ hv]; norm_num
  rw [sum_inv hdis] at key
  have c1 : ∑ v, w v * inv cell v - Fintype.card V / N ≤ ∑ v, r v * inv cell v := by
    rw [← hV, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    have h1 := (abs_le.1 (near v)).1
    obtain ⟨h2, h3⟩ := i0 v
    have : 0 < 1 / (N : ℝ) := by positivity
    nlinarith
  have c2 : ∀ T : Finset V, ∑ v, r v * (if v ∈ T then (1 : ℝ) else 0) - Fintype.card V / N ≤
      ∑ v, w v * if v ∈ T then (1 : ℝ) else 0 := by
    intro T
    rw [← hV, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    have h1 := (abs_le.1 (near v)).2
    have : 0 < 1 / (N : ℝ) := by positivity
    split_ifs <;> linarith
  have c3 := av_mono fun c : Sh => Ex_mono hp fun X => Ex_mono hu fun col =>
    c2 (pick G cell (f c) (fun i v => g (i, v)) X col)
  simp only [Ex_sub, av_sub, Ex_const hp, Ex_const hu, av_const] at c3
  refine le_trans ?_ c3
  refine le_trans ?_ (sub_le_sub_right key _)
  have c4 := mul_le_mul_of_nonneg_left c1
    (mul_nonneg (sub_nonneg.2 hα1.le) (sub_nonneg.2 hα1.le))
  have c5 : (1 - α) * (1 - α) * (Fintype.card V / N : ℝ) ≤ Fintype.card V / N :=
    mul_le_of_le_one_left (by positivity) (by nlinarith)
  linarith

/-- **Local sampling in cells.** The numbers `s`, `R` and `M` depend only on `ε` and `δ`. The laws of the
inputs depend on the whole graph, but the decision at a vertex of cell `i` reads only the inputs at the
cells within distance `R`. -/
theorem cell_sampling {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ s R M : ℕ, 0 < s ∧ 0 < M ∧ ∀ (V ι : Type) [Fintype V] [Fintype ι] (G : SimpleGraph V)
      (cell : ι → Finset V) (b d : ℕ), (∀ i j v, v ∈ cell i → v ∈ cell j → i = j) → 0 < b →
      (∀ i, b ≤ (cell i).card) → (2 + ε) * d ≤ b →
      (∀ i, ∀ u ∈ cell i, (univ.filter fun v => G.Adj u v ∧ ∃ j, v ∈ cell j).card ≤ d) →
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : ι → Ω → ℝ) (T : Fin M → (ι → Ω) → Finset V),
        IsProb μ ∧ (∀ m ω, CellPit G cell (T m ω)) ∧
        (∀ m i, ∀ v ∈ cell i, ∀ ω ω' : ι → Ω, (∀ j ∈ ball (cellG G cell) R i, ω j = ω' j) →
          (v ∈ T m ω ↔ v ∈ T m ω')) ∧
        (∀ m (S : Finset V), prob μ (fun ω => S ⊆ T m ω) ≤ (s / b) ^ S.card) ∧
        ∀ i, ∀ v ∈ cell i, (∑ m, prob μ fun ω => v ∈ T m ω) / M = (1 - δ) / (cell i).card := by
  have hα : 0 < δ / 4 := by positivity
  have hα1 : δ / 4 < 1 := by linarith
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (2 * (2 + ε) / (δ / 4 * ε ^ 2))
  set D := D₀ + 1 with hDdef
  have hD : 2 * (2 + ε) / (δ / 4 * ε ^ 2) ≤ D := hD₀.trans (by rw [hDdef]; push_cast; linarith)
  have hs : 0 < 2 * D := by omega
  obtain ⟨C, R, Sh, i1, i2, hC, H⟩ := color_rule (2 * D) D hs le_rfl hα hα1
  refine ⟨2 * D, R + 1, Fintype.card Sh, hs, Fintype.card_pos, ?_⟩
  intro V ι _ _ G cell b d hdis hb hbc hd deg
  obtain ⟨f, loc, hf⟩ := H ι
  have hc : ∀ i, 0 < (cell i).card := fun i => hb.trans_le (hbc i)
  let en : Fin (Fintype.card Sh) ≃ Sh := (Fintype.equivFin Sh).symm
  have hM : (Fintype.card Sh : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => ∅, ⟨fun _ _ => zero_le_one, fun _ => by simp⟩,
      fun _ _ => ⟨by simp, by simp, by simp⟩, fun _ i v => (hV.false v).elim, fun m S => ?_,
      fun i v => (hV.false v).elim⟩
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    rw [hS, prob_eq_Ex]
    simp only [card_empty, pow_zero, subset_refl, ite_true]
    exact (Ex_const ⟨fun _ _ => zero_le_one, fun _ => by simp⟩ 1).le
  have hVp : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * (Fintype.card V : ℝ) ^ 2 / δ)
  set N := N₀ + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNb : 4 * (Fintype.card V : ℝ) ^ 2 < δ * N := by
    rw [div_lt_iff₀ hδ] at hN₀
    rw [hNdef]; push_cast; nlinarith
  let c : V → ℝ := fun v => (1 - δ) * inv cell v
  have c_cell : ∀ i, ∀ v ∈ cell i, c v = (1 - δ) / (cell i).card := fun i v hv => by
    simp only [c, inv]
    rw [glue_eq hdis _ hv, mul_one_div]
  have c_pos : ∀ i, ∀ v ∈ cell i, 0 < c v := fun i v hv => by
    rw [c_cell i v hv]
    exact div_pos (by linarith) (Nat.cast_pos.2 (hc i))
  have c_nonneg : ∀ v, 0 ≤ c v := fun v => by
    by_cases hv : ∃ i, v ∈ cell i
    · exact (c_pos _ v hv.choose_spec).le
    · simp only [c, inv]; rw [glue_off _ hv, mul_zero]
  have w_le : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∑ v, w v = 1 → ∀ v, w v ≤ 1 := fun w h0 h1 v =>
    h1 ▸ single_le_sum (fun u _ => h0 u) (mem_univ v)
  have ind : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> norm_num
  have hp := slotP_prob (s := 2 * D) hc
  have hu := unifW_prob (ι := ι) hC
  have rate0 : ∀ w v, 0 ≤ rate G cell N f w v := fun w v =>
    av_nonneg fun c => sum_nonneg fun g _ => mul_nonneg
      (prod_nonneg fun p _ => tent_nonneg _ _ _)
      (Ex_nonneg hp fun X => Ex_nonneg hu fun col => ind _)
  obtain ⟨w, w0, ws, hw⟩ := exists_weights (rate_continuous G cell N f) rate0 c (by
    intro w w0 ws hoff
    have off : ∀ v, (¬ ∃ i, v ∈ cell i) → w v = 0 := fun v hv => hoff v (by
      simp only [c, inv]; rw [glue_off _ hv, mul_zero])
    have h1 := rate_large hdis hs hC hα hα1 hf hb hbc hε hd rfl hD deg hN w0 (w_le w w0 ws) off
    refine lt_of_lt_of_le ?_ h1
    have h2 : ∑ v, w v * c v = (1 - δ) * ∑ v, w v * inv cell v := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by simp only [c]; ring
    have h3 : 1 / (Fintype.card V : ℝ) ≤ ∑ v, w v * inv cell v := by
      calc 1 / (Fintype.card V : ℝ) = ∑ v, w v * (1 / Fintype.card V) := by rw [← sum_mul, ws, one_mul]
        _ ≤ _ := by
          refine sum_le_sum fun v _ => ?_
          by_cases hv : ∃ i, v ∈ cell i
          · obtain ⟨i, hi⟩ := hv
            rw [inv, glue_eq hdis _ hi]
            refine mul_le_mul_of_nonneg_left ?_ (w0 v)
            exact one_div_le_one_div_of_le (Nat.cast_pos.2 (hc i)) (Nat.cast_le.2 (card_le_univ _))
          · rw [off v hv, zero_mul, zero_mul]
    have h4 : 2 * ((Fintype.card V : ℝ) / N) < δ / 2 * (1 / Fintype.card V) := by
      rw [mul_one_div, ← mul_div_assoc, div_lt_div_iff₀ hN' hVp]
      nlinarith
    have h5 : δ / 2 * (1 / (Fintype.card V : ℝ)) ≤ δ / 2 * ∑ v, w v * inv cell v :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : 0 ≤ (∑ v, w v * inv cell v) * (δ / 4) ^ 2 :=
      mul_nonneg (le_trans (by positivity) h3) (sq_nonneg _)
    rw [h2]
    nlinarith)
  let θ : V → ℝ := fun v => c v / rate G cell N f w v
  have t0 : ∀ v, 0 ≤ θ v := fun v => div_nonneg (c_nonneg v) (rate0 w v)
  have t1 : ∀ v, θ v ≤ 1 := fun v => div_le_one_of_le₀ (hw v) (rate0 w v)
  have w1 := w_le w w0 ws
  have hg : IsProb fun p : ι × V => tent N (w p.2) :=
    ⟨fun p k => tent_nonneg _ _ _, fun p => tent_sum (w0 _) (w1 _)⟩
  have hθ : IsProb fun (p : ι × V) (b : Bool) => if b then θ p.2 else 1 - θ p.2 :=
    ⟨fun p b => by split_ifs; exacts [t0 _, sub_nonneg.2 (t1 _)], fun p => by
      rw [Fintype.sum_bool]; simp⟩
  have pit := fun G w h h' => (hf G w h h').1
  have rn : ∀ g : ι → V → Fin (N + 1), ∀ v, 0 ≤ rnd cell g v := fun g v => by
    unfold rnd glue; split_ifs <;> positivity
  have pick_pit : ∀ c g X col, CellPit G cell (pick G cell (f c) g X col) := fun c g X col =>
    picked_pit hdis (pit _ _ slotG_parted (slotW_nonneg (rn g)) c col)
  refine ⟨Inp V (2 * D) C N, inferInstance, law cell N w θ, fun m => sel G cell (f (en m)),
    law_prob hc hC w0 w1 t0 t1, fun m ω => (pick_pit _ _ _ _).mono (filter_subset _ _),
    fun m i v hv ω ω' e => sel_local hdis loc pit (en m) hv e, fun m S => ?_, fun i v hv => ?_⟩
  · rw [prob_eq_Ex, Ex_law]
    refine le_trans ?_ (joint_slots (s := 2 * D) hdis hb hbc S)
    refine le_trans (Ex_mono hg fun g => Ex_mono hp fun X => Ex_mono hu fun col => Ex_mono hθ
      (g := fun _ => if ∀ v ∈ S, ∃ a : ι × Fin (2 * D), v ∈ cell a.1 ∧ X a = v then (1 : ℝ) else 0)
      fun t => ?_) ?_
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · refine absurd (fun v hv => ?_) h2
        have h3 := (mem_filter.1 (h1 hv)).1
        obtain ⟨a, ha, e⟩ := mem_picked.1 h3
        exact ⟨a, e ▸ (picked_slot (pit _ _ slotG_parted (slotW_nonneg (rn _)) _ _) ha).1, e⟩
      · exact zero_le_one
      · exact le_rfl
    · simp only [Ex_const hθ, Ex_const hu, Ex_const hg]
      exact le_rfl
  · have step : ∀ m, prob (law cell N w θ) (fun ω => v ∈ sel G cell (f (en m)) ω) =
        (Ex (fun p : ι × V => tent N (w p.2)) fun g => Ex (slotP (s := 2 * D) cell) fun X =>
          Ex (unifW ι C) fun col =>
            if v ∈ pick G cell (f (en m)) (fun i v => g (i, v)) X col then (1 : ℝ) else 0) * θ v := by
      intro m
      rw [prob_eq_Ex, Ex_law]
      simp only [← Ex_mul_const]
      congr 1; funext g; congr 1; funext X; congr 1; funext col
      have e : ∀ t : ι × V → Bool, (if v ∈ sel G cell (f (en m)) (fun i => (fun v => g (i, v),
          fun k => X (i, k), col i, fun v => t (i, v))) then (1 : ℝ) else 0) =
          (if v ∈ pick G cell (f (en m)) (fun i v => g (i, v)) X col then (1 : ℝ) else 0) *
            if t (i, v) = true then 1 else 0 := by
        intro t
        have : v ∈ sel G cell (f (en m)) (fun i => (fun v => g (i, v),
          fun k => X (i, k), col i, fun v => t (i, v))) ↔
          v ∈ pick G cell (f (en m)) (fun i v => g (i, v)) X col ∧ t (i, v) = true := by
          unfold sel
          rw [mem_filter]
          refine and_congr_right fun _ => ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨i, hv, h⟩⟩
          rw [← hdis j i v hj hv]; exact h
        rw [ite_mul, one_mul, zero_mul, ← ite_and]
        exact if_congr this rfl rfl
      refine Eq.trans (b := Ex _ fun t => (if v ∈ pick G cell (f (en m)) (fun i v => g (i, v)) X col
        then (1 : ℝ) else 0) * if t (i, v) = true then 1 else 0)
        (by congr 1; funext t; convert e t) ?_
      rw [Ex_const_mul, Ex_coord hθ (i, v) fun b => if b = true then (1 : ℝ) else 0, Fintype.sum_bool]
      simp
    have hr : 0 < rate G cell N f w v := (c_pos i v hv).trans_le (hw v)
    rw [sum_congr rfl fun m _ => step m, ← sum_mul, mul_div_right_comm]
    have e1 : (∑ m, Ex (fun p : ι × V => tent N (w p.2)) fun g => Ex (slotP (s := 2 * D) cell)
        fun X => Ex (unifW ι C) fun col =>
          if v ∈ pick G cell (f (en m)) (fun i v => g (i, v)) X col then (1 : ℝ) else 0) /
          (Fintype.card Sh : ℕ) = rate G cell N f w v := by
      unfold rate av
      rw [← Equiv.sum_comp en]
    rw [e1, mul_div_cancel₀ _ hr.ne', c_cell i v hv]

end
end StrongColorability
