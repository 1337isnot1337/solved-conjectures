import Conjectures.Erdos77RamseyLimit.Growth
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper and lower limits of bounded real functions, logarithmic density, and diagonal choices
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

/-- Eventually bounded in absolute value. -/
def Bd {α : Type*} (l : Filter α) (f : α → ℝ) : Prop := ∃ K, ∀ᶠ x in l, |f x| ≤ K

section Bd

variable {α β : Type*} {l : Filter α} [l.NeBot] {l' : Filter β} [l'.NeBot] {f : α → ℝ} {g : β → ℝ}

theorem Bd.le (h : Bd l f) : IsBoundedUnder (· ≤ ·) l f :=
  let ⟨K, hK⟩ := h; ⟨K, by simpa using hK.mono fun _ h => (abs_le.1 h).2⟩

theorem Bd.ge (h : Bd l f) : IsBoundedUnder (· ≥ ·) l f :=
  let ⟨K, hK⟩ := h; ⟨-K, by simpa using hK.mono fun _ h => (abs_le.1 h).1⟩

theorem Bd.lt_of_limsup (h : Bd l f) {c : ℝ} (hc : limsup f l < c) : ∀ᶠ x in l, f x < c :=
  eventually_lt_of_limsup_lt hc h.le

theorem Bd.gt_of_liminf (h : Bd l f) {c : ℝ} (hc : c < liminf f l) : ∀ᶠ x in l, c < f x :=
  eventually_lt_of_lt_liminf hc h.ge

theorem Bd.limsup_le (h : Bd l f) {c : ℝ} (hc : ∀ᶠ x in l, f x ≤ c) : limsup f l ≤ c :=
  limsup_le_of_le h.ge.isCoboundedUnder_le hc

theorem Bd.le_liminf (h : Bd l f) {c : ℝ} (hc : ∀ᶠ x in l, c ≤ f x) : c ≤ liminf f l :=
  le_liminf_of_le h.le.isCoboundedUnder_ge hc

theorem Bd.le_limsup (h : Bd l f) {c : ℝ} (hc : ∃ᶠ x in l, c ≤ f x) : c ≤ limsup f l :=
  le_limsup_of_frequently_le hc h.le

theorem Bd.liminf_le_limsup (h : Bd l f) : liminf f l ≤ limsup f l :=
  Filter.liminf_le_limsup h.le h.ge

theorem Bd.tendsto (h : Bd l f) {c : ℝ} (h1 : c ≤ liminf f l) (h2 : limsup f l ≤ c) :
    Tendsto f l (𝓝 c) := tendsto_of_le_liminf_of_limsup_le h1 h2 h.le h.ge

theorem bd_of_tendsto {c : ℝ} (h : Tendsto f l (𝓝 c)) : Bd l f :=
  ⟨|c| + 1, (h.abs.eventually (gt_mem_nhds (lt_add_one |c|))).mono fun _ h => h.le⟩

theorem limsup_le_limsup_of (hf : Bd l f) (hg : Bd l' g)
    (h : ∀ c, (∀ᶠ x in l', g x < c) → ∀ ε > 0, ∀ᶠ x in l, f x ≤ c + ε) :
    limsup f l ≤ limsup g l' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (limsup g l' + ε / 2) (hg.lt_of_limsup (by linarith)) (ε / 2) (by linarith)
  exact hf.limsup_le (h1.mono fun x hx => by linarith)

theorem liminf_le_liminf_of (hf : Bd l f) (hg : Bd l' g)
    (h : ∀ c, (∀ᶠ x in l, c < f x) → ∀ ε > 0, ∀ᶠ x in l', c - ε ≤ g x) :
    liminf f l ≤ liminf g l' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (liminf f l - ε / 2) (hf.gt_of_liminf (by linarith)) (ε / 2) (by linarith)
  have := hg.le_liminf (h1.mono fun x hx => (show liminf f l - ε ≤ g x by linarith))
  linarith

end Bd

open Classical in
/-- Logarithmic density zero: the sum of `1 / n` over `n ∈ S`, `n ≤ M`, is `o(log M)`. -/
def LogDensityZero (S : Set ℕ) : Prop :=
  Tendsto (fun M : ℕ => (∑ n ∈ (Icc 1 M).filter (· ∈ S), (1 : ℝ) / n) / lg M) atTop (𝓝 0)

theorem tendsto_lg_atTop : Tendsto lg atTop atTop := Real.tendsto_logb_atTop (by norm_num)

theorem tendsto_lg_nat : Tendsto (fun n : ℕ => lg n) atTop atTop :=
  tendsto_lg_atTop.comp tendsto_natCast_atTop_atTop

/-- A bound `a + ε lg M` for the logarithmic counting sum, for each `ε`, gives density zero. -/
theorem logDensityZero_of {S : Set ℕ} (h : ∀ ε > 0, ∃ a : ℝ, ∀ᶠ M : ℕ in atTop,
    ∀ [DecidablePred (· ∈ S)], ∑ n ∈ (Icc 1 M).filter (· ∈ S), (1 : ℝ) / n ≤ a + ε * lg M) :
    LogDensityZero S := by
  classical
  unfold LogDensityZero
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨a, ha⟩ := h (ε / 2) (by linarith)
  have h1 := tendsto_lg_nat.eventually_gt_atTop (max 1 (2 * |a| / ε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.and h1)
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨h2, h3⟩ := hN M hM.le
  have h4 : 0 < lg M := by linarith [(max_lt_iff.1 h3).1]
  have h5 := (max_lt_iff.1 h3).2
  have h6 : 0 ≤ ∑ n ∈ (Icc 1 M).filter (· ∈ S), (1 : ℝ) / n := sum_nonneg fun _ _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by convert h6) h4.le), div_lt_iff₀ h4]
  rw [div_lt_iff₀ hε] at h5
  have := le_abs_self a
  have h7 := h2
  calc _ = ∑ n ∈ (Icc 1 M).filter (· ∈ S), (1 : ℝ) / n := by congr
    _ ≤ _ := h7
    _ < _ := by linarith

theorem LogDensityZero.bound {S : Set ℕ} [DecidablePred (· ∈ S)] (h : LogDensityZero S) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∑ n ∈ (Icc 1 M).filter (· ∈ S), (1 : ℝ) / n ≤ ε * lg M := by
  unfold LogDensityZero at h
  filter_upwards [h.eventually (gt_mem_nhds hε), tendsto_lg_nat.eventually_gt_atTop 0] with M h1 h2
  rw [div_lt_iff₀ h2] at h1
  exact (le_of_eq (by congr)).trans h1.le

theorem LogDensityZero.mono {S T : Set ℕ} (h : LogDensityZero T) (hST : S ⊆ T) :
    LogDensityZero S := by
  classical
  refine logDensityZero_of fun ε hε => ⟨0, ?_⟩
  filter_upwards [h.bound hε] with M hM _
  rw [zero_add]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) hM
  intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hST hn.2⟩

theorem LogDensityZero.union {S T : Set ℕ} (hS : LogDensityZero S) (hT : LogDensityZero T) :
    LogDensityZero (S ∪ T) := by
  classical
  refine logDensityZero_of fun ε hε => ⟨0, ?_⟩
  filter_upwards [hS.bound (half_pos hε), hT.bound (half_pos hε)] with M h1 h2 _
  have : ∑ n ∈ (Icc 1 M).filter (· ∈ S ∪ T), (1 : ℝ) / n
      ≤ ∑ n ∈ (Icc 1 M).filter (· ∈ S) ∪ (Icc 1 M).filter (· ∈ T), (1 : ℝ) / n := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro n hn; simp only [mem_filter, mem_union, Set.mem_union] at hn ⊢; tauto
  have h3 := sum_union_inter (s₁ := (Icc 1 M).filter (· ∈ S)) (s₂ := (Icc 1 M).filter (· ∈ T))
    (f := fun n : ℕ => (1 : ℝ) / n)
  have h4 : 0 ≤ ∑ n ∈ (Icc 1 M).filter (· ∈ S) ∩ (Icc 1 M).filter (· ∈ T), (1 : ℝ) / n :=
    sum_nonneg fun _ _ => by positivity
  linarith

/-- Choose objects whose defects tend to zero, when every positive tolerance is eventually met. -/
theorem diag {β : ℕ → Type*} [∀ i, Nonempty (β i)] (e : ∀ i, β i → ℝ) (h0 : ∀ i b, 0 ≤ e i b)
    (h : ∀ ε > 0, ∀ᶠ i in atTop, ∃ b, e i b ≤ ε) :
    ∃ b : ∀ i, β i, Tendsto (fun i => e i (b i)) atTop (𝓝 0) := by
  have hb : ∀ i, BddBelow (Set.range (e i)) := fun i => ⟨0, by rintro _ ⟨b, rfl⟩; exact h0 i b⟩
  have h1 : ∀ i : ℕ, ∃ b, e i b < (⨅ b, e i b) + 1 / ((i : ℝ) + 1) := fun i =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose b hbb using h1
  refine ⟨b, ?_⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h2 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h (ε / 2) (half_pos hε)).and h2)
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨⟨b', hb'⟩, h3⟩ := hN i hi.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 _ _)]
  have := ciInf_le (hb i) b'
  linarith [hbb i]

/-- Away from a family of sets of logarithmic density zero there are good orders whose
consecutive logarithms have ratio tending to one. -/
theorem exists_good_sequence (ψ : ℕ → ℝ) (h : ∀ δ > 0, LogDensityZero {n | δ < |ψ n|}) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 2 ≤ n i) ∧
      Tendsto (fun i => lg (n (i + 1)) / lg (n i)) atTop (𝓝 1) ∧
      Tendsto (fun i => ψ (n i)) atTop (𝓝 0) := by
  classical
  have key : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, N < n ∧ lg n ≤ (1 + ε) * lg N ∧ |ψ n| ≤ ε := by
    intro ε hε
    -- the bad harmonic sum up to `M = ⌊N ^ (1 + ε)⌋` is too small to cover `(N, M]`
    have hM : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ (1 + ε)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith)).comp
        tendsto_natCast_atTop_atTop)
    have hη : 0 < ε / (4 * (1 + ε)) := by positivity
    filter_upwards [hM.eventually ((h ε hε).bound hη), tendsto_lg_nat.eventually_gt_atTop (8 / ε),
      eventually_ge_atTop 2] with N h1 h2 hN
    by_contra hc
    push Not at hc
    have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    set M := ⌊(N : ℝ) ^ (1 + ε)⌋₊ with hMdef
    have hMle : (M : ℝ) ≤ (N : ℝ) ^ (1 + ε) := Nat.floor_le (by positivity)
    have hMlt : (N : ℝ) ^ (1 + ε) < M + 1 := Nat.lt_floor_add_one _
    have hNM : N ≤ M := Nat.le_floor (by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := by simp
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hM0 : (2 : ℝ) ≤ M := hN0.trans (by exact_mod_cast hNM)
    have hlgM : lg M ≤ (1 + ε) * lg N := by
      rw [← lg_rpow (by linarith)]; exact lg_mono (by linarith) hMle
    have h3 : ∑ n ∈ Ioc N M, (1 : ℝ) / n ≤ ε / (4 * (1 + ε)) * lg M := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) h1
      intro n hn
      simp only [mem_Ioc, mem_filter, mem_Icc] at hn ⊢
      refine ⟨⟨by omega, hn.2⟩, hc n hn.1 ?_⟩
      exact (lg_mono (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.2)).trans hlgM
    have h4 : Real.log ((M : ℝ) + 1) - Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Ioc N M, (1 : ℝ) / n := by
      have gen : ∀ m, N ≤ m → Real.log ((m : ℝ) + 1) - Real.log ((N : ℝ) + 1)
          ≤ ∑ n ∈ Ioc N m, (1 : ℝ) / n := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [← insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp)]
          have hm0 : (0 : ℝ) < m + 1 := by positivity
          have : Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) ≤ 1 / (m + 1) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
            field_simp; ring
          push_cast
          linarith
      exact gen M hNM
    have h5 : (1 + ε) * Real.log N ≤ Real.log ((M : ℝ) + 1) := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by positivity) hMlt.le
    have h6 : Real.log ((N : ℝ) + 1) ≤ Real.log N + 1 := by
      have : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at this
      linarith [Real.log_two_lt_d9]
    have h7 : ε / (4 * (1 + ε)) * lg M ≤ ε / 4 * lg N := by
      calc _ ≤ ε / (4 * (1 + ε)) * ((1 + ε) * lg N) := by gcongr
        _ = _ := by field_simp
    have h8 := lg_le_log (x := N) (by linarith)
    rw [div_lt_iff₀ hε] at h2
    have h9 := mul_le_mul_of_nonneg_left h8 hε.le
    nlinarith
  obtain ⟨b, hb⟩ := diag (β := fun N => {n : ℕ // N < n})
    (fun N n => |lg n.1 / lg N - 1| + |ψ n.1|) (fun _ _ => by positivity) (by
      intro ε hε
      filter_upwards [key (ε / 2) (by linarith), eventually_ge_atTop 2] with N hN h2
      obtain ⟨n, h3, h4, h5⟩ := hN
      have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast h2
      have h6 : 0 < lg N := lg_pos (by linarith)
      have h7 : lg N ≤ lg n := lg_mono (by linarith) (by exact_mod_cast h3.le)
      refine ⟨⟨n, h3⟩, ?_⟩
      have h8 : 1 ≤ lg n / lg N := (one_le_div h6).2 h7
      have h9 : lg n / lg N ≤ 1 + ε / 2 := by rwa [div_le_iff₀ h6]
      simp only
      rw [abs_of_nonneg (by linarith)]; linarith) 
  have : ∀ N, Nonempty {n : ℕ // N < n} := fun N => ⟨⟨N + 1, by omega⟩⟩
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℕ → ℕ, n 0 = 2 ∧ ∀ i, n (i + 1) = (b (n i)).1 :=
    ⟨fun i => Nat.rec 2 (fun _ m => (b m).1) i, rfl, fun i => rfl⟩
  have hs : StrictMono n := strictMono_nat_of_lt_succ fun i => by rw [hn]; exact (b (n i)).2
  have ht := hb.comp hs.tendsto_atTop
  refine ⟨n, hs, fun i => hn0 ▸ hs.monotone (Nat.zero_le i), ?_, ?_⟩
  · have : Tendsto (fun i : ℕ => lg (n (i + 1)) / lg (n i) - 1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun i => by
        simp only [Function.comp, hn, Real.norm_eq_abs]; have := abs_nonneg (ψ (b (n i)).1); linarith) ht
    simpa using this.add_const 1
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact squeeze_zero_norm (fun i => by
      simp only [Function.comp, hn, Real.norm_eq_abs]; have := abs_nonneg (lg (b (n i)).1 / lg (n i : ℕ) - 1); linarith) ht

end Erdos77RamseyLimit
