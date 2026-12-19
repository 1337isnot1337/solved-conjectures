import Conjectures.NonpowerWordProbes

/-! Bounded statistics of the random partition induced on a fixed finite
sample. No topology on ranked sequences is needed for these statistics. -/

namespace FerayNonpower

open Equiv Equiv.Perm Filter Topology
open scoped Classical
noncomputable section

variable {J : Type*} [Fintype J] {N n : ℕ} [NeZero n]

def sampleRelation (W : Perm (Fin N)) (p : J → Fin N) : J → J → Prop :=
  fun i j => W.SameCycle (p i) (p j)

/-- Sample with replacement and evaluate a test of which probes share cycles. -/
def sampleTest (H : (J → J → Prop) → ℝ) (W : Perm (Fin N)) : ℝ :=
  uniformMean fun p => H (sampleRelation W p)

variable {H : (J → J → Prop) → ℝ} {M : ℝ} [NeZero N]

theorem sample_bound (hH : ∀ r, |H r| ≤ M) (W : Perm (Fin N)) :
    |sampleTest H W| ≤ M :=
  mean_bound fun _ => hH _

theorem sample_change_bound (w : Fin n → Bool) (b : Bool) (hH : ∀ r, |H r| ≤ M) :
    BoundedChange w b (2*M) (sampleTest (N := N) H) := by
  intro W x y
  unfold cutChange
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (sample_bound hH _) (sample_bound hH _)

theorem sample_stable {C : Type*} {c : Fin N → C} {W : Perm (Fin N)}
    (w : Fin n → Bool) (b : Bool) {β : ℝ} (hM : 0 ≤ M) (hH : ∀ r, |H r| ≤ M)
    (hr : Regions W c) (hc : Thin c β) :
    ColorStable c (cutChange (sampleTest H) w b W)
      (2 * M * (Fintype.card J * (2 * (n : ℝ)) * β)) := by
  intro x y u v hx hy hi
  let E := fun p : J → Fin N => ¬ ∀ j, Avoids c x y (p j)
  let P := W * switches w b x y n
  let Q := W * switches w b u v n
  have point (p : J → Fin N) :
      |H (sampleRelation P p) - H (sampleRelation Q p)| ≤
        2 * M * (if E p then 1 else 0) := by
    by_cases h : E p
    · rw [ite_eq_left h, mul_one, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hH _) (hH _))
    · have ha : ∀ j, Avoids c x y (p j) := not_not.mp h
      have he : sampleRelation P p = sampleRelation Q p := by
        funext i j
        exact propext (probe_preserved hr w b hx hy hi (ha i) (ha j))
      rw [he, sub_self, abs_zero, ite_eq_right h, mul_zero]
  have h := mean_mono point
  have hev : uniformMean (fun p => if E p then 1 else 0) = fraction E := by
    convert mean_event E using 1
    congr!
  rw [mean_smul, hev] at h
  have ht := (mean_abs _).trans h
  rw [mean_sub] at ht
  simp only [cutChange, sub_sub_sub_cancel_right]
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [Fintype.card_fin, E] using probe_exception (J := J) hc x y

theorem sample_covers (w : Fin n → Bool) (b : Bool) (hM : 0 ≤ M) (hH : ∀ r, |H r| ≤ M) :
    FineCovers w b (fun N => sampleTest (N := N) H) := by
  intro ρ hp
  have sm : Tendsto (fun d : ℕ => (2 : ℝ) / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have sm' := (sm.const_mul (Fintype.card J * (2 * (n : ℝ)))).const_mul (2 * M)
  rw [mul_zero,mul_zero] at sm'
  obtain ⟨d,hd,hsmall,hcost⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((sm.eventually (gt_mem_nhds hp)).and (sm'.eventually (gt_mem_nhds hp)))).exists
  refine ⟨2*d+1,2*d+1,Nat.succ_pos _,?_⟩
  filter_upwards [eventually_ge_atTop d] with m hm
  have : NeZero m := ⟨(hd.trans_le hm).ne'⟩
  intro W
  obtain ⟨c,hc,ht⟩ := fixed_alphabet hd hm W
  obtain ⟨E,hE,he⟩ := boundary_of_blocks hc
  refine ⟨c,E,hE,he,fun z => (ht z).trans hsmall.le,?_⟩
  have hstab : ColorStable c (cutChange (sampleTest H) w b W) ρ :=
    fun x y u v hx hy hi => (sample_stable w b hM hH (regions_of_blocks hc) ht x y u v hx hy hi).trans
      hcost.le
  convert hstab using 1
  congr!

theorem sample_drift {w : Fin n → Bool} (hw : NonPower w) (b : Bool) (hM : 0 ≤ M)
    (hH : ∀ r, |H r| ≤ M) :
    Tendsto (fun N => drift w b (sampleTest (N := N) H)) atTop (𝓝 0) := by
  refine drift_tendsto_zero hw (M := 2*M) (by positivity) ?_ (sample_covers w b hM hH)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact sample_change_bound w b hH

/-- The entire induced partition on an arbitrary fixed sample is stationary
in the limit under the independent stack, for every bounded test. -/
theorem sample_stationarity {w : Fin n → Bool} (hw : NonPower w) (b : Bool)
    (hM : 0 ≤ M) (hH : ∀ r, |H r| ≤ M) :
    Tendsto (fun N : ℕ => uniformMean (fun g : Bool → Perm (Fin N) =>
      (oneCut^[occurrences w b n] (sampleTest H)) (prefixPerm w g n) -
        sampleTest H (prefixPerm w g n))) atTop (𝓝 0) := by
  refine (sample_drift hw b hM hH).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact drift_iterate w b (sampleTest H)

end
end FerayNonpower
