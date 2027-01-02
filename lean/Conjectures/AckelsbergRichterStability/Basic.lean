import Conjectures.AckelsbergRichterStability.Comparison
import Conjectures.AckelsbergRichterStability.Limits
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Densities, discrepancies and windows

`dens S M` is the density of `S` in `[1, M]`, and `HasDensity S d` states that `S` has natural
density `d`.  `disc S d N` is the largest discrepancy of an initial segment of length at most
`2 N`.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

open Classical in
/-- The number of elements of `S` in `[1, M]`. -/
noncomputable def cnt (S : Set ℕ) (M : ℕ) : ℕ := #((Icc 1 M).filter fun n => n ∈ S)

/-- The density of `S` in `[1, M]`. -/
noncomputable def dens (S : Set ℕ) (M : ℕ) : ℝ := (cnt S M : ℝ) / M

/-- `S` has natural density `d`. -/
def HasDensity (S : Set ℕ) (d : ℝ) : Prop := Tendsto (dens S) atTop (𝓝 d)

/-- `S` meets every residue class modulo every positive integer. -/
def MeetsAll (S : Set ℕ) : Prop := ∀ q > 0, ∀ r, ∃ b ∈ S, b ≡ r [MOD q]

theorem cnt_le (S : Set ℕ) (M : ℕ) : cnt S M ≤ M := by
  classical
  exact (card_filter_le _ _).trans_eq (by simp)

theorem cnt_mono {S T : Set ℕ} (h : S ⊆ T) (M : ℕ) : cnt S M ≤ cnt T M := by
  classical
  exact card_le_card (monotone_filter_right _ fun _ _ hx => h hx)

theorem cnt_mono_right (S : Set ℕ) {M M' : ℕ} (h : M ≤ M') : cnt S M ≤ cnt S M' := by
  classical
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

theorem dens_nonneg (S : Set ℕ) (M : ℕ) : 0 ≤ dens S M := by unfold dens; positivity

theorem dens_le_one (S : Set ℕ) (M : ℕ) : dens S M ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast cnt_le S M) (Nat.cast_nonneg _)

theorem cnt_eq_dens (S : Set ℕ) (M : ℕ) : (cnt S M : ℝ) = dens S M * M := by
  rcases Nat.eq_zero_or_pos M with rfl | h
  · simp [cnt]
  · rw [dens, div_mul_cancel₀]; exact_mod_cast h.ne'

/-- The largest discrepancy of an initial segment of length at most `2 N`. -/
noncomputable def disc (S : Set ℕ) (d : ℝ) (N : ℕ) : ℝ :=
  (range (2 * N + 1)).sup' nonempty_range_add_one fun M => |(cnt S M : ℝ) - d * M|

theorem le_disc {S : Set ℕ} {d : ℝ} {N M : ℕ} (h : M ≤ 2 * N) :
    |(cnt S M : ℝ) - d * M| ≤ disc S d N :=
  le_sup' (fun M : ℕ => |(cnt S M : ℝ) - d * M|) (mem_range.2 (Nat.lt_succ_of_le h))

theorem disc_nonneg (S : Set ℕ) (d : ℝ) (N : ℕ) : 0 ≤ disc S d N :=
  (abs_nonneg _).trans (le_disc (Nat.zero_le _))

theorem tendsto_disc {S : Set ℕ} {d : ℝ} (h : HasDensity S d) :
    Tendsto (fun N => disc S d N / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 h (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M₀ * (1 + |d|) / (ε / 2))
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNN : (N₀ : ℝ) ≤ N := by exact_mod_cast (by omega : N₀ ≤ N)
  rw [div_lt_iff₀ (by positivity)] at hN₀
  have : disc S d N ≤ ε / 2 * N := by
    refine sup'_le _ _ fun M hM => ?_
    have hM := mem_range.1 hM
    rcases lt_or_ge M M₀ with h1 | h1
    · have h2 : |(cnt S M : ℝ) - d * M| ≤ M * (1 + |d|) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, Nat.abs_cast, Nat.abs_cast]
        have : (cnt S M : ℝ) ≤ M := by exact_mod_cast cnt_le S M
        linarith
      have h3 : (M : ℝ) * (1 + |d|) ≤ M₀ * (1 + |d|) := by gcongr
      have h4 : (N₀ : ℝ) * (ε / 2) ≤ N * (ε / 2) := by gcongr
      linarith
    · have h2 := (hM₀ M h1).le
      rw [Real.dist_eq] at h2
      have h3 : (cnt S M : ℝ) - d * M = (dens S M - d) * M := by rw [cnt_eq_dens]; ring
      rw [h3, abs_mul, Nat.abs_cast]
      have h4 : (M : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : M ≤ 2 * N)
      calc _ ≤ ε / 4 * (2 * N) := by gcongr
        _ = _ := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (disc_nonneg _ _ _) hN'.le),
    div_lt_iff₀ hN']
  nlinarith

theorem card_window_eq {S : Set ℕ} {n H : ℕ} (hn : 1 ≤ n) :
    #(window S n H) + cnt S (n - 1) = cnt S (n + H - 1) := by
  classical
  have h1 : #(window S n H) = #((Ico n (n + H)).filter fun t => t ∈ S) := by
    refine card_nbij' (fun t => n + t) (fun t => t - n) ?_ ?_ ?_ ?_
    · intro t ht
      have := mem_window.1 (mem_coe.1 ht)
      have h3 : n ≤ n + t ∧ n + t < n + H := by omega
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 h3, this.2⟩)
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      have h1 := mem_Ico.1 h1
      have h3 : t - n < H := by omega
      refine mem_coe.2 (mem_window.2 ⟨h3, ?_⟩)
      change n + (t - n) ∈ S
      rwa [Nat.add_sub_cancel' h1.1]
    · intro t _; exact Nat.add_sub_cancel_left _ _
    · intro t ht
      have h1 := mem_Ico.1 (mem_filter.1 (mem_coe.1 ht)).1
      exact Nat.add_sub_cancel' h1.1
  rw [h1, cnt, cnt, ← card_union_of_disjoint]
  · congr 1
    ext t
    simp only [mem_union, mem_filter, mem_Ico, mem_Icc]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact ⟨by omega, h'⟩
    · rintro ⟨h, h'⟩
      by_cases h2 : n ≤ t
      · exact .inl ⟨by omega, h'⟩
      · exact .inr ⟨by omega, h'⟩
  · rw [disjoint_left]
    intro t h1 h2
    have h1 := mem_Ico.1 (mem_filter.1 h1).1
    have h2 := mem_Icc.1 (mem_filter.1 h2).1
    omega

/-- Windows inherit the density up to twice the discrepancy. -/
theorem card_window_disc {S : Set ℕ} {d : ℝ} {n H N : ℕ} (hn : 1 ≤ n) (hH : n + H ≤ 2 * N + 1) :
    |(#(window S n H) : ℝ) - d * H| ≤ 2 * disc S d N := by
  have h1 := card_window_eq (S := S) (H := H) hn
  have h2 : (#(window S n H) : ℝ) + cnt S (n - 1) = cnt S (n + H - 1) := by exact_mod_cast h1
  have h3 := le_disc (S := S) (d := d) (show n - 1 ≤ 2 * N by omega)
  have h4 := le_disc (S := S) (d := d) (show n + H - 1 ≤ 2 * N by omega)
  have h5 : ((n + H - 1 : ℕ) : ℝ) = (n - 1 : ℕ) + H := by
    exact_mod_cast (by omega : n + H - 1 = n - 1 + H)
  have h6 : (#(window S n H) : ℝ) - d * H = ((cnt S (n + H - 1) : ℝ) - d * (n + H - 1 : ℕ))
      - ((cnt S (n - 1) : ℝ) - d * (n - 1 : ℕ)) := by rw [h5]; linarith
  rw [h6]
  exact (abs_sub _ _).trans (by linarith)

theorem card_window_le (S : Set ℕ) (n H : ℕ) : #(window S n H) ≤ H := by
  classical
  exact (card_filter_le _ _).trans_eq (card_range H)

theorem window_subset_range (S : Set ℕ) (n H : ℕ) : window S n H ⊆ range H :=
  fun _ ht => mem_range.2 (mem_window.1 ht).1

theorem window_mono {S T : Set ℕ} (h : S ⊆ T) (n H : ℕ) : window S n H ⊆ window T n H :=
  fun _ ht => mem_window.2 ⟨(mem_window.1 ht).1, h (mem_window.1 ht).2⟩

theorem card_window_mono_right {S : Set ℕ} {n H Q : ℕ} (h : H ≤ Q) :
    #(window S n H) ≤ #(window S n Q) ∧ #(window S n Q) ≤ #(window S n H) + (Q - H) := by
  constructor
  · exact card_le_card fun t ht =>
      mem_window.2 ⟨(mem_window.1 ht).1.trans_le h, (mem_window.1 ht).2⟩
  · have : window S n Q ⊆ window S n H ∪ Ico H Q := by
      intro t ht
      have ht := mem_window.1 ht
      by_cases h1 : t < H
      · exact mem_union_left _ (mem_window.2 ⟨h1, ht.2⟩)
      · exact mem_union_right _ (mem_Ico.2 ⟨not_lt.1 h1, ht.1⟩)
    refine (card_le_card this).trans ((card_union_le _ _).trans_eq ?_)
    rw [Nat.card_Ico]

/-- The sum of the sizes of the windows that start in `[1, N]`. -/
theorem sum_windows (S : Set ℕ) (N H : ℕ) :
    (∑ n ∈ Icc 1 N, #(window S n H)) ≤ H * (cnt S N + H) ∧
      H * cnt S N ≤ (∑ n ∈ Icc 1 N, #(window S n H)) + H * H := by
  classical
  have h1 : ∑ n ∈ Icc 1 N, #(window S n H)
      = ∑ t ∈ range H, #((Icc 1 N).filter fun n => n + t ∈ S) := by
    simp_rw [window, card_filter]
    exact sum_comm
  have hs : ∀ t, #((Icc 1 N).filter fun n => n + t ∈ S) + cnt S t = cnt S (N + t) := by
    intro t
    have e := card_window_eq (S := S) (n := t + 1) (H := N) (by omega)
    rw [Nat.add_sub_cancel, show t + 1 + N - 1 = N + t by omega] at e
    rw [← e]
    congr 1
    refine card_nbij' (fun n => n - 1) (fun n => n + 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hn)
      have h1 := mem_Icc.1 h1
      have h3 : n - 1 < N := by omega
      refine mem_coe.2 (mem_window.2 ⟨h3, ?_⟩)
      change t + 1 + (n - 1) ∈ S
      rwa [show t + 1 + (n - 1) = n + t by omega]
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_window.1 (mem_coe.1 hn)
      have h3 : 1 ≤ n + 1 ∧ n + 1 ≤ N := by omega
      refine mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 h3, ?_⟩)
      change n + 1 + t ∈ S
      rwa [show n + 1 + t = t + 1 + n by omega]
    · intro n hn
      have h1 := mem_Icc.1 (mem_filter.1 (mem_coe.1 hn)).1
      exact Nat.sub_add_cancel h1.1
    · intro n _; exact Nat.add_sub_cancel _ _
  have hadd : ∀ t, cnt S (N + t) ≤ cnt S N + t := by
    intro t
    have h2 := card_window_eq (S := S) (n := N + 1) (H := t) (by omega)
    have h3 := card_window_le S (N + 1) t
    rw [Nat.add_sub_cancel, show N + 1 + t - 1 = N + t by omega] at h2
    omega
  rw [h1]
  constructor
  · have : ∀ t ∈ range H, #((Icc 1 N).filter fun n => n + t ∈ S) ≤ cnt S N + H := by
      intro t ht
      have := hs t; have := hadd t; have := mem_range.1 ht
      omega
    simpa using sum_le_card_nsmul _ _ _ this
  · have : ∀ t ∈ range H, cnt S N ≤ #((Icc 1 N).filter fun n => n + t ∈ S) + H := by
      intro t ht
      have := hs t
      have := cnt_mono_right S (show N ≤ N + t by omega)
      have := cnt_le S t
      have := mem_range.1 ht
      omega
    have h2 := sum_le_sum this
    rw [sum_const, sum_add_distrib, sum_const, card_range, smul_eq_mul, smul_eq_mul] at h2
    exact h2

end AckelsbergRichterStability
