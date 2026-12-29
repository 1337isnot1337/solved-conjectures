import Conjectures.NormalityBeyondPisot.Branches
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Splitting and retaining branches

Refining time multiplies the number of branches in a short cylinder by at most two, and a refined
cylinder retains, apart from one branch, only branches whose left end point is close to the sampled
point.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

lemma depth_spec {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (q k : ℕ) :
    (a⁻¹) ^ depth a b q k ≤ (b⁻¹) ^ (k + q) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : 0 < Real.logb b a := Real.logb_pos hb ha
  rw [inv_pow, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  have h1 : ((k : ℝ) + q) ≤ Real.logb b a * depth a b q k := by
    have := Nat.le_ceil (((k : ℝ) + q) / Real.logb b a)
    rw [div_le_iff₀ hl] at this
    rw [depth]; linarith
  have h2 : a ^ depth a b q k = b ^ (Real.logb b a * depth a b q k) := by
    rw [Real.rpow_mul hb0.le, Real.rpow_logb hb0 hb.ne' ha0, Real.rpow_natCast]
  have h3 : b ^ (k + q) = b ^ ((k : ℝ) + q) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [h2, h3]
  exact Real.rpow_le_rpow_of_exponent_le hb.le h1

lemma depth_mono {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (q : ℕ) {k k' : ℕ} (h : k ≤ k') :
    depth a b q k ≤ depth a b q k' := by
  have hl : 0 < Real.logb b a := Real.logb_pos hb ha
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Nat.ceil_mono (by gcongr)

/-- The depth gained in `L` further steps. -/
lemma depth_gain {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (q k L : ℕ) :
    (a⁻¹) ^ (depth a b q (k + L) - depth a b q k) ≤ a * (b⁻¹) ^ L := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : 0 < Real.logb b a := Real.logb_pos hb ha
  set r := depth a b q (k + L) - depth a b q k with hr
  have hle := depth_mono ha hb q (Nat.le_add_right k L)
  have h1 : (depth a b q k : ℝ) ≤ ((k : ℝ) + q) / Real.logb b a + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h2 := Nat.le_ceil (((k + L : ℕ) : ℝ) + q) |>.trans (le_refl _)
  have h3 : (((k + L : ℕ) : ℝ) + q) / Real.logb b a ≤ depth a b q (k + L) := Nat.le_ceil _
  have h4 : (r : ℝ) = depth a b q (k + L) - depth a b q k := by rw [hr, Nat.cast_sub hle]
  have h5 : (L : ℝ) / Real.logb b a ≤ r + 1 := by
    have e : (((k + L : ℕ) : ℝ) + q) / Real.logb b a
        = ((k : ℝ) + q) / Real.logb b a + L / Real.logb b a := by push_cast; ring
    rw [e] at h3; rw [h4]; linarith
  rw [div_le_iff₀ hl] at h5
  have h6 : b ^ L ≤ a ^ (r + 1) := by
    have e1 : a ^ (r + 1) = b ^ (((r : ℝ) + 1) * Real.logb b a) := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_logb hb0 hb.ne' ha0, ← Real.rpow_natCast]
      push_cast; rfl
    rw [e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb.le h5
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
    ← pow_succ]
  exact h6

lemma trunc_add {a : ℝ} (ha : 1 < a) (m r : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    trunc a (m + r) y = trunc a m y + (a⁻¹) ^ m * trunc a r ((greedy a)^[m] y) := by
  rw [trunc, trunc, trunc, val_digs ha _ hy.1, val_digs ha _ hy.1,
    val_digs ha _ (iterate_greedy_mem a hy m).1, add_comm m r, Function.iterate_add_apply, pow_add]
  ring

lemma ofLaw_le_conc {r : ℝ} (L : Law) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ofLaw L (Icc (v - r) (v + r)) ≤ conc r L :=
  le_iSup₂ (f := fun v (_ : v ∈ Icc (0 : ℝ) 1) => ofLaw L (Icc (v - r) (v + r))) v hv

lemma conc_le_one (r : ℝ) (L : Law) : conc r L ≤ 1 := iSup₂_le fun _ _ => prob_le_one

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}
  (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

/-- Refinement of the branches, with a bound for the number of pieces of each branch. -/
lemma ncard_add_le {k d m n : ℕ} {ω : Ω}
    (hn : ∀ w, (br b d '' {u | ∃ v ∈ tcyl a c h x m ω, br b k (pull f c h ω v) = w ∧
      (greedy b)^[k] (pull f c h ω v) = u}).ncard ≤ n) :
    (labels a b f c h x (k + d) m ω).ncard ≤ (labels a b f c h x k m ω).ncard * n := by
  classical
  set A : ℝ → Set ℝ := fun w => {u | ∃ v ∈ tcyl a c h x m ω, br b k (pull f c h ω v) = w ∧
      (greedy b)^[k] (pull f c h ω v) = u} with hA
  set B : ℝ → Set ℝ := fun w => (fun z => b ^ d * w + z) '' (br b d '' A w) with hB
  have hfin := H.labels_finite k m ω
  have hsub : labels a b f c h x (k + d) m ω ⊆ ⋃ w ∈ hfin.toFinset, B w := by
    rintro _ ⟨v, hv, rfl⟩
    refine mem_iUnion₂.2 ⟨br b k (pull f c h ω v), hfin.mem_toFinset.2 ⟨v, hv, rfl⟩, ?_⟩
    exact ⟨_, ⟨_, ⟨v, hv, rfl, rfl⟩, rfl⟩, (br_add b k d _).symm⟩
  have hBfin : ∀ w ∈ hfin.toFinset, (B w).Finite := by
    intro w _
    refine Finite.image _ ((H.labels_finite (k + d) m ω).image (fun z => z - b ^ d * w) |>.subset ?_)
    rintro _ ⟨_, ⟨v, hv, h1, rfl⟩, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    simp only
    rw [br_add, h1]; ring
  calc _ ≤ (⋃ w ∈ hfin.toFinset, B w).ncard :=
        Set.ncard_le_ncard hsub (hfin.toFinset.finite_toSet.biUnion hBfin)
    _ ≤ ∑ w ∈ hfin.toFinset, (B w).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _w ∈ hfin.toFinset, n := Finset.sum_le_sum fun w _ => by
        refine le_trans ?_ (hn w)
        rw [hB]; simp only
        rw [Set.ncard_image_of_injective _ (add_right_injective _)]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]

omit H in
lemma iterate_mem_unit {k : ℕ} (hk : 1 ≤ k) (u : ℝ) : (greedy b)^[k] u ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply']
  exact ⟨greedy_nonneg b _, greedy_lt_one b _⟩

/-- A bounded refinement of time multiplies the number of branches by a constant. -/
lemma ncard_add_le_const {k : ℕ} (hk : 1 ≤ k) (d m : ℕ) (ω : Ω) :
    (labels a b f c h x (k + d) m ω).ncard
      ≤ (labels a b f c h x k m ω).ncard * (br b d '' Ico (0 : ℝ) 1).ncard :=
  H.ncard_add_le fun w => Set.ncard_le_ncard (image_mono (by
    rintro _ ⟨v, -, -, rfl⟩; exact iterate_mem_unit hk _)) (br_finite_unit H.one_lt_b d)

/-- On short cylinders each branch splits into at most two. -/
lemma exists_split (L : ℕ) : ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ k, 1 ≤ k → ∀ ω,
    (labels a b f c h x (k + L) (depth a b q (k + L)) ω).ncard
      ≤ (labels a b f c h x k (depth a b q (k + L)) ω).ncard * 2 := by
  obtain ⟨M, K, -, hK, hMK⟩ := H.exists_bounds
  have hb := H.one_lt_b
  have ha := H.one_lt_a
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨δ, hδ, hsplit⟩ := br_split hb L
  have hlim : Tendsto (fun q : ℕ => K * (b⁻¹) ^ q) atTop (𝓝 (K * 0)) :=
    (pow_inv_tendsto hb).const_mul K
  rw [mul_zero] at hlim
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨q₀, fun q hq k hk ω => H.ncard_add_le fun w => hsplit _ ?_ ?_⟩
  · rintro _ ⟨v, -, -, rfl⟩; exact iterate_mem_unit hk _
  · rintro _ ⟨v, hv, hw, rfl⟩ _ ⟨v', hv', hw', rfl⟩
    have h1 := H.tcyl_mem hv
    have h2 := H.tcyl_mem hv'
    have h3 := (hMK ω).2 v' (mem_tests hv'.1) v (mem_tests hv.1)
    have h4 : |v' - v| ≤ (a⁻¹) ^ depth a b q (k + L) := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 := h4.trans (depth_spec ha hb q (k + L))
    have h6 : (greedy b)^[k] (pull f c h ω v') - (greedy b)^[k] (pull f c h ω v)
        = b ^ k * (pull f c h ω v' - pull f c h ω v) := by
      rw [br] at hw hw'; linear_combination hw - hw'
    have hbk : b ^ k * (b⁻¹) ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow]
    rw [h6]
    calc b ^ k * (pull f c h ω v' - pull f c h ω v) ≤ b ^ k * (K * (b⁻¹) ^ (k + L + q)) := by
          gcongr; exact (le_abs_self _).trans (h3.trans (by gcongr))
      _ = K * (b⁻¹) ^ q * (b⁻¹) ^ L := by
          rw [pow_add, pow_add]; linear_combination K * (b⁻¹) ^ L * (b⁻¹) ^ q * hbk
      _ ≤ K * (b⁻¹) ^ q := mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb.le))
      _ < δ := hq₀ q hq

omit H in
lemma cut_le {k m : ℕ} {w : ℝ} {ω : Ω} {v : ℝ} (hv : v ∈ tcyl a c h x m ω)
    (hw : br b k (pull f c h ω v) = w) : cut a b f c h x k m w ω ≤ v := by
  classical
  have hbd : BddBelow (range fun v : tests a => if digs a m v = digs a m (coord c h x ω) ∧
      br b k (pull f c h ω v) = w then (v : ℝ) else 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    simp only
    split_ifs
    · exact v.2.1.1
    · exact zero_le_one
  refine (ciInf_le hbd ⟨v, hv.1⟩).trans_eq ?_
  exact ite_eq_left ⟨hv.2, hw⟩

omit H in
lemma le_cut {k m : ℕ} {w : ℝ} {ω : Ω} {z : ℝ} (hz : z ≤ 1)
    (hv : ∀ v ∈ tcyl a c h x m ω, br b k (pull f c h ω v) = w → z ≤ v) :
    z ≤ cut a b f c h x k m w ω := by
  classical
  have : Nonempty (tests a) := ⟨⟨0, ⟨by simp, Or.inl ⟨0, by simp⟩⟩⟩⟩
  refine le_ciInf fun v => ?_
  split_ifs with h1
  · exact hv v ⟨v.2, h1.1⟩ h1.2
  · exact hz

lemma cut_mem {k m : ℕ} {w : ℝ} {ω : Ω} (hw : w ∈ labels a b f c h x k m ω) :
    trunc a m (coord c h x ω) ≤ cut a b f c h x k m w ω ∧
      cut a b f c h x k m w ω ≤ trunc a m (coord c h x ω) + (a⁻¹) ^ m := by
  obtain ⟨v, hv, hvw⟩ := hw
  exact ⟨le_cut (mem_tests (H.left_mem m ω).1).2 fun u hu _ => (H.tcyl_mem hu).1,
    (cut_le hv hvw).trans (H.tcyl_mem hv).2⟩

open Classical in
/-- **Retained branches.** Apart from one, the branches that meet a refined cylinder have their left
end point in the interval of the refined cylinder. -/
lemma ncard_retained_le {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W)
    {m m' : ℕ} (hm : m ≤ m') (ω : Ω) :
    ((labels a b f c h x k m' ω).ncard : ℝ) ≤ 1 + ∑ w ∈ W,
      if w ∈ labels a b f c h x k m ω ∧ trunc a m' (coord c h x ω) ≤ cut a b f c h x k m w ω ∧
        cut a b f c h x k m w ω ≤ trunc a m' (coord c h x ω) + (a⁻¹) ^ m' then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card _ (H.labels_finite k m' ω)]
  set S := (H.labels_finite k m' ω).toFinset with hS
  set G := W.filter fun w => w ∈ labels a b f c h x k m ω ∧
    trunc a m' (coord c h x ω) ≤ cut a b f c h x k m w ω ∧
        cut a b f c h x k m w ω ≤ trunc a m' (coord c h x ω) + (a⁻¹) ^ m' with hG
  have key : (S \ G).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w hw w' hw'
    by_contra hne
    have step : ∀ w₁ w₂, w₁ ∈ S → w₂ ∈ S → w₁ ≠ w₂ → (∃ v₁ ∈ tcyl a c h x m' ω, ∃ v₂ ∈ tcyl a c h x m' ω,
        v₁ < v₂ ∧ br b k (pull f c h ω v₁) = w₁ ∧ br b k (pull f c h ω v₂) = w₂) → w₂ ∈ G := by
      rintro w₁ w₂ - h2 h12 ⟨v₁, hv₁, v₂, hv₂, hlt, rfl, rfl⟩
      have h3 := (H.labels_finite k m' ω).mem_toFinset.1 h2
      refine Finset.mem_filter.2 ⟨hW m' ω h3, labels_anti k hm ω h3, ?_, ?_⟩
      · refine (H.tcyl_mem hv₁).1.trans (le_cut (mem_tests hv₁.1).2 fun u hu huw => ?_)
        by_contra hlt'
        have h4 := (not_le.1 hlt').le
        refine h12 ?_
        rcases H.br_pull_mono k ω with hmo | hmo
        · exact le_antisymm (hmo hlt.le) (huw.ge.trans (hmo h4))
        · exact le_antisymm ((hmo h4).trans huw.le) (hmo hlt.le)
      · exact (cut_le (tcyl_anti hm ω hv₂) rfl).trans (H.tcyl_mem hv₂).2
    rw [Finset.mem_sdiff] at hw hw'
    obtain ⟨v, hv, h1⟩ := (H.labels_finite k m' ω).mem_toFinset.1 hw.1
    obtain ⟨v', hv', h2⟩ := (H.labels_finite k m' ω).mem_toFinset.1 hw'.1
    rcases lt_trichotomy v v' with h3 | h3 | h3
    · exact hw'.2 (step w w' hw.1 hw'.1 hne ⟨v, hv, v', hv', h3, h1, h2⟩)
    · subst h3; exact hne (h1.symm.trans h2)
    · exact hw.2 (step w' w hw'.1 hw.1 (Ne.symm hne) ⟨v', hv', v, hv, h3, h2, h1⟩)
  have h5 : S.card ≤ 1 + G.card := by
    have := Finset.card_le_card_sdiff_add_card (s := S) (t := G)
    omega
  exact_mod_cast h5

end Sampling

end NormalityBeyondPisot
