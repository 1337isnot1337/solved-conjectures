import Conjectures.Erdos124Powers.Prefix
import Conjectures.Erdos124Powers.Window
import Conjectures.Erdos124Powers.Growth

/-!
# The restriction on counterexamples (`window.md`, conclusion (2))

Under bounded gaps let `α = lim |P_n| / (S_n + c)`.  For a cutoff `x`, let `n` be the number of
labels below `x` (`cutIndex a x`), so that `P` and `P_n` agree on `[0, x)`.  If the initial
count is at least `(α + δ) x`, then `S_n / x → ∞` and `S_n = O_δ(x log x)`
(`window_restriction`).  The second assertion uses `exists_dense_shift` in the windows
`[3jx, 3jx + x)` and part 1 of the finite-prefix lemma on the rest of each block of length
`3x`; this contradicts `|P_n| / L_n → α` unless `S_n < max(2K, 6) x`.
-/

namespace Erdos124Powers

open Finset Filter Topology

/-- The number of labels below `x`: `cutIndex a x = min {n | x ≤ a n}`. -/
noncomputable def cutIndex (a : ℕ → ℕ) (x : ℕ) : ℕ := sInf {n | x ≤ a n}

lemma lt_cutIndex_iff {a : ℕ → ℕ} (hmono : Monotone a) (htend : Tendsto a atTop atTop) (x i : ℕ) :
    i < cutIndex a x ↔ a i < x := by
  have hne : ({n | x ≤ a n} : Set ℕ).Nonempty :=
    (htend.eventually (eventually_ge_atTop x)).exists
  constructor
  · intro h
    have := Nat.notMem_of_lt_sInf h
    simpa using this
  · intro h
    by_contra hle
    have h1 : x ≤ a (cutIndex a x) := Nat.sInf_mem hne
    have := hmono (not_lt.1 hle)
    omega

lemma le_a_cutIndex {a : ℕ → ℕ} (htend : Tendsto a atTop atTop) (x : ℕ) : x ≤ a (cutIndex a x) :=
  Nat.sInf_mem (htend.eventually (eventually_ge_atTop x)).exists

/-- `P ∩ [0, x) = P_n ∩ [0, x)` for `n = cutIndex a x`. -/
lemma ncard_initial {a : ℕ → ℕ} (hmono : Monotone a) (htend : Tendsto a atTop atTop) (x : ℕ) :
    (allSums a ∩ Set.Iio x).ncard = ((prefixSums a (cutIndex a x)).filter (· < x)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Set.mem_inter_iff, Set.mem_Iio, coe_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨I, rfl⟩, hm⟩
    refine ⟨mem_idxSums.2 ⟨I, fun i hi => ?_, rfl⟩, hm⟩
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
    exact mem_range.2 ((lt_cutIndex_iff hmono htend x i).2 (by omega))
  · rintro ⟨hmP, hm⟩
    exact ⟨idxSums_subset_allSums a _ hmP, hm⟩

lemma cnt_zero (a : ℕ → ℕ) (n v : ℕ) : cnt a n v 0 = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro m _ h
  omega

/-- Counting over consecutive blocks of equal length. -/
lemma cnt_blocks (a : ℕ → ℕ) (n v w : ℕ) :
    ∀ J, cnt a n v (J * w) = ∑ j ∈ range J, cnt a n (v + j * w) w := by
  intro J
  induction J with
  | zero => simp [cnt_zero]
  | succ J ih => rw [Nat.succ_mul, cnt_add, ih, sum_range_succ]

lemma card_prefix_eq_cnt (a : ℕ → ℕ) (n c : ℕ) (hc : 0 < c) :
    (prefixSums a n).card = cnt a n 0 (S a n + c) := by
  unfold cnt
  congr 1
  symm
  apply filter_true_of_mem
  intro m hm
  obtain ⟨I, hI, rfl⟩ := mem_idxSums.1 hm
  have := sum_le_sum_of_subset (f := a) hI
  rw [S] at *
  omega

lemma cnt_filter_lt (a : ℕ → ℕ) (n x : ℕ) :
    cnt a n 0 x = ((prefixSums a n).filter (· < x)).card := by
  unfold cnt; congr 1; ext m; simp

lemma arith_mid (α d x : ℝ) (hα1 : α ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1 / 2)
    (hx : 0 ≤ x) : (α + d / 4) * x ≤ (1 - d / 2) * ((α + d) * x) := by
  have h1 : 0 ≤ d * (3 / 4 - α / 2 - d / 2) := mul_nonneg hd (by linarith)
  have h2 := mul_nonneg h1 hx
  nlinarith

lemma arith_block (α d x T c1 c2 c3 p q : ℝ) (l1 : (α - d / 128) * p - T ≤ c1)
    (l2 : (α - d / 128) * q - T ≤ c3) (hpq : p + q = 2 * x) (hm : (α + d / 4) * x ≤ c2)
    (hdx : 0 ≤ d * x) : 3 * α * x + d * x / 5 - 2 * T ≤ c1 + (c2 + c3) := by
  have e : (α - d / 128) * p + (α - d / 128) * q = 2 * (α * x) - d * x / 64 := by
    rw [← mul_add, hpq]; ring
  nlinarith

lemma arith_final (α d x T J R S c card sum rem : ℝ) (hcard : card = sum + rem)
    (hsumb : J * (3 * α * x + d * x / 5 - 2 * T) ≤ sum)
    (hrem : (α - d / 128) * R - T ≤ rem) (hup : card < (α + d / 160) * (S + c))
    (hRr : R + J * (3 * x) = S + c) (hJT : J * T ≤ d * S / 3000) (hTS : T ≤ d * S / 6000)
    (hδJ : d * (S / 6) ≤ d * (J * x)) (hδR : d * R ≤ d * (S + c))
    (hδL : d * (S + c) ≤ 2 * (d * S)) (hδS : 0 < d * S) : False := by
  have e1 : J * (3 * α * x + d * x / 5 - 2 * T) = α * (J * (3 * x)) + d * (J * x) / 5 - 2 * (J * T) := by
    ring
  have e2 : α * R + α * (J * (3 * x)) = α * (S + c) := by rw [← mul_add, hRr]
  have e3 : (α + d / 160) * (S + c) = α * (S + c) + d * (S + c) / 160 := by ring
  have e4 : (α - d / 128) * R = α * R - d * R / 128 := by ring
  nlinarith

/-- **The restriction (2) of `window.md`.** Assume positive nondecreasing labels tending to
infinity with bounded gaps `a_{n+1} ≤ S_n + c`, and let `α = lim |P_n| / (S_n + c)`. Fix
`δ > 0`. For cutoffs `x` with `|P ∩ [0, x)| ≥ (α + δ) x`, writing `n = cutIndex a x`:
`S_n / x → ∞`, and `S_n ≤ C x log x` for a constant `C` depending on `δ`. -/
theorem window_restriction (a : ℕ → ℕ) (c : ℕ) (ha : StandardSeq a) (hc : 0 < c)
    (hgap : ∀ n, a n ≤ S a n + c) (α : ℝ)
    (hα : Tendsto (fun n => ((prefixSums a n).card : ℝ) / (S a n + c : ℕ)) atTop (𝓝 α))
    (δ : ℝ) (hδ : 0 < δ) :
    (∀ M : ℝ, ∃ X : ℕ, ∀ x, X ≤ x → (α + δ) * x ≤ (allSums a ∩ Set.Iio x).ncard →
        M * x ≤ S a (cutIndex a x)) ∧
    (∃ C : ℝ, ∃ X : ℕ, ∀ x, X ≤ x → (α + δ) * x ≤ (allSums a ∩ Set.Iio x).ncard →
        (S a (cutIndex a x) : ℝ) ≤ C * x * Real.log x) := by
  obtain ⟨hpos, hmono, htend⟩ := ha
  obtain ⟨α₀, hα0, hα1, part1, part2, -⟩ :=
    prefixLemma a c ⟨hpos, hmono, htend⟩ hc (Eventually.of_forall hgap)
  -- identify `α` with the `α₀` of the prefix lemma
  have hα₀ : Tendsto (fun n => ((prefixSums a n).card : ℝ) / (S a n + c : ℕ)) atTop (𝓝 α₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := part2 1 one_pos (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h : |(cnt a n 0 (S a n + c) : ℝ) / ((S a n + c : ℕ) : ℝ) - α₀| ≤ ε / 2 :=
      hN n 0 (S a n + c) hn (by push_cast; linarith) (by omega)
    rw [← card_prefix_eq_cnt a n c hc] at h
    rw [Real.dist_eq]
    push_cast at h ⊢
    linarith
  have hαeq : α = α₀ := tendsto_nhds_unique hα hα₀
  subst hαeq
  have hcut : ∀ N x, a N < x → N < cutIndex a x := fun N x h =>
    (lt_cutIndex_iff hmono htend x N).2 h
  have hcount : ∀ x, (allSums a ∩ Set.Iio x).ncard = cnt a (cutIndex a x) 0 x := fun x => by
    rw [ncard_initial hmono htend, cnt_filter_lt]
  constructor
  · -- `S_n / x → ∞`
    intro M
    set M' := max M 1
    obtain ⟨N, hN⟩ := part2 (1 / (2 * M')) (by positivity) (δ / 2) (by positivity)
    refine ⟨a N + 1 + c, fun x hx hexc => ?_⟩
    set n := cutIndex a x
    have hnN : N < n := hcut N x (by omega)
    by_contra hlt
    push Not at hlt
    have hM1 : (1 : ℝ) ≤ M' := le_max_right _ _
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hSx : (S a n : ℝ) < M' * x := lt_of_lt_of_le hlt (by
      have : (0 : ℝ) ≤ x := hxpos.le
      nlinarith [le_max_left M 1])
    have hcx : (c : ℝ) ≤ x := by exact_mod_cast (by omega : c ≤ x)
    have hxL : x ≤ S a n + c := (le_a_cutIndex htend x).trans (hgap n)
    have hη : 1 / (2 * M') * ((S a n + c : ℕ) : ℝ) ≤ x := by
      push_cast
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    have h : |(cnt a n 0 x : ℝ) / x - α| ≤ δ / 2 :=
      hN n 0 x hnN.le (by push_cast at hη; exact hη) (by omega)
    rw [← hcount x] at h
    rw [abs_le] at h
    have := h.2
    rw [sub_le_iff_le_add, div_le_iff₀ hxpos] at this
    nlinarith
  · -- `S_n = O(x log x)`
    set δ' := min δ (1 / 2) with hδ'
    have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
    have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
    have hδ'δ : δ' ≤ δ := min_le_left _ _
    set ε := δ' / 2
    have hε1 : ε < 1 := by simp only [ε]; linarith
    have hε0 : 0 < ε := by simp only [ε]; linarith
    obtain ⟨T, hT⟩ := part1 (δ' / 128) (by positivity)
    have hTall : ∀ n v t : ℕ, v + t ≤ S a n + c →
        (α - δ' / 128) * t - T ≤ (cnt a n v t : ℝ) := by
      intro n v t hvt
      rcases le_total T t with h | h
      · have h1 : (α - δ' / 128) * t ≤ (cnt a n v t : ℝ) := hT n v t h hvt
        have h2 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
        linarith
      · have hr : (t : ℝ) ≤ T := by exact_mod_cast h
        have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
        have h1 : (α - δ' / 128) * t ≤ t := by nlinarith
        have h2 : (0 : ℝ) ≤ cnt a n v t := Nat.cast_nonneg _
        linarith
    -- the limit of the full prefix ratio
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hα (δ' / 160) (by positivity)
    set κ := -Real.log (1 - ε)
    have hκ : 0 < κ := by
      simp only [κ]; rw [neg_pos]; exact Real.log_neg (by linarith) (by linarith)
    refine ⟨2 / κ + 2 + 6, a N + 1 + 3 + c + ⌈1000 * T / δ'⌉₊ + ⌈Real.exp 1⌉₊,
      fun x hx hexc => ?_⟩
    set n := cutIndex a x
    have hnN : N < n := hcut N x (by omega)
    have hx3 : 3 ≤ x := by omega
    have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
    have hxpos : (0 : ℝ) < x := by linarith
    have hxX : ((a N + 1 + 3 + c + ⌈1000 * T / δ'⌉₊ + ⌈Real.exp 1⌉₊ : ℕ) : ℝ) ≤ x := by
      exact_mod_cast hx
    push_cast at hxX
    have hlogx : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hxpos]
      have := Nat.le_ceil (Real.exp 1)
      have : (0 : ℝ) ≤ ⌈1000 * T / δ'⌉₊ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ a N + 1 + 3 + c := by positivity
      linarith
    have hTx : (T : ℝ) ≤ δ' * x / 1000 := by
      have h1 := Nat.le_ceil (1000 * T / δ')
      have : (0 : ℝ) ≤ ⌈Real.exp 1⌉₊ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ a N + 1 + 3 + c := by positivity
      have : 1000 * T / δ' ≤ x := by linarith
      rw [div_le_iff₀ hδ'0] at this
      linarith
    set K := 1 + ⌊Real.log x / κ⌋₊ with hKdef
    have hKspec := window_K_spec x (by omega) ε hε0 hε1
    have hKle : (K : ℝ) ≤ 1 + Real.log x / κ := by
      have := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)) hκ.le)
      have e : (K : ℝ) = 1 + (⌊Real.log x / κ⌋₊ : ℝ) := by simp only [hKdef]; push_cast; ring
      linarith
    have hxlog : x ≤ x * Real.log x := by nlinarith
    have hKx : (K : ℝ) * x ≤ (2 / κ + 2 + 6) * x * Real.log x / 2 := by
      have h1 : (K : ℝ) * x ≤ (1 + Real.log x / κ) * x := mul_le_mul_of_nonneg_right hKle hxpos.le
      have e1 : (1 + Real.log x / κ) * x = x + (1 / κ) * (x * Real.log x) := by
        field_simp
      have e2 : (2 / κ + 2 + 6) * x * Real.log x / 2 = (1 / κ) * (x * Real.log x) + 4 * (x * Real.log x) := by
        field_simp; ring
      linarith
    -- it suffices to rule out `S_n ≥ max(2K, 6) x`
    by_contra hbig
    push Not at hbig
    have hK2 : 2 * K * x ≤ S a n := by
      have : ((2 * K * x : ℕ) : ℝ) ≤ S a n := by
        have e : ((2 * K * x : ℕ) : ℝ) = 2 * ((K : ℝ) * x) := by push_cast; ring
        rw [e]; linarith
      exact_mod_cast this
    have h6 : 6 * x ≤ S a n := by
      have : ((6 * x : ℕ) : ℝ) ≤ S a n := by
        have hκ' : 0 ≤ 2 / κ * (x * Real.log x) := by positivity
        have e : (2 / κ + 2 + 6) * x * Real.log x = 2 / κ * (x * Real.log x) + 8 * (x * Real.log x) := by ring
        push_cast
        linarith
      exact_mod_cast this
    -- the labels below `x`
    have hlab : ∀ i < n, a i < x := fun i hi => (lt_cutIndex_iff hmono htend x i).1 hi
    have hc0 : (α + δ') * x ≤ (cnt a n 0 x : ℝ) := by
      rw [hcount x] at hexc
      have : (α + δ') * x ≤ (α + δ) * x := by nlinarith
      linarith
    -- blocks
    set J := S a n / (6 * x) + 1 with hJdef
    have hJ1 : 6 * x * (J - 1) ≤ S a n := by
      simp only [hJdef, Nat.add_sub_cancel]; exact Nat.mul_div_le _ _
    have hJ2 : S a n < 6 * x * J := by
      simp only [hJdef]; exact Nat.lt_mul_div_succ _ (by omega)
    have hJ0 : 1 ≤ J := by simp [hJdef]
    have hblock : ∀ j ∈ range J, 3 * α * x + δ' * x / 5 - 2 * T ≤
        (cnt a n (0 + j * (3 * x)) (3 * x) : ℝ) := by
      intro j hj
      have hjJ : j + 1 ≤ J := mem_range.1 hj
      obtain ⟨u, hu⟩ : ∃ u, u = 3 * j * x := ⟨_, rfl⟩
      have hjx : 6 * x * j ≤ 6 * x * (J - 1) := Nat.mul_le_mul_left _ (by omega)
      have hu2 : 2 * u ≤ S a n := by
        have : 2 * u = 6 * x * j := by rw [hu]; ring
        omega
      have hu3 : u + K * x ≤ S a n := by
        have : 2 * (K * x) = 2 * K * x := by ring
        omega
      obtain ⟨y, hy1, hy2, hy⟩ := exists_dense_shift a n x (by omega) hlab ε hε1 K hKspec u hu3
      have hin : u + 3 * x ≤ S a n + c := by omega
      have e0 : 0 + j * (3 * x) = u := by rw [hu]; ring
      have hsplit : cnt a n (0 + j * (3 * x)) (3 * x) =
          cnt a n u (y - u) + (cnt a n y x + cnt a n (y + x) (u + 2 * x - y)) := by
        have e : 3 * x = (y - u) + (x + (u + 2 * x - y)) := by omega
        rw [e0]
        conv_lhs => rw [e]
        rw [cnt_add, cnt_add, show u + (y - u) = y by omega]
      rw [hsplit]
      have l1 := hTall n u (y - u) (by omega)
      have l2 := hTall n (y + x) (u + 2 * x - y) (by omega)
      have hyx : ((y - u : ℕ) : ℝ) + ((u + 2 * x - y : ℕ) : ℝ) = 2 * x := by
        have : (y - u) + (u + 2 * x - y) = 2 * x := by omega
        exact_mod_cast this
      have hmid : (1 - ε) * (cnt a n 0 x : ℝ) ≤ (cnt a n y x : ℝ) := by
        rw [cnt_filter_lt]
        exact hy
      have hmid2 : (α + δ' / 4) * x ≤ (1 - ε) * (cnt a n 0 x : ℝ) := by
        have h1 : (1 - ε) * ((α + δ') * x) ≤ (1 - ε) * (cnt a n 0 x : ℝ) :=
          mul_le_mul_of_nonneg_left hc0 (by linarith)
        exact (arith_mid α δ' x hα1 hδ'0.le hδ'1 hxpos.le).trans h1
      have hδx : 0 ≤ δ' * x := by positivity
      have := arith_block α δ' x T _ _ _ _ _ l1 l2 hyx (hmid2.trans hmid) hδx
      exact_mod_cast this
    have hsumb : (J : ℝ) * (3 * α * x + δ' * x / 5 - 2 * T) ≤
        ∑ j ∈ range J, (cnt a n (0 + j * (3 * x)) (3 * x) : ℝ) := by
      have := sum_le_sum hblock
      rwa [sum_const, card_range, nsmul_eq_mul] at this
    -- the remainder
    have h3J : J * (3 * x) ≤ S a n + c := by
      have e : J * (3 * x) = 3 * x * (J - 1) + 3 * x := by
        obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
        rw [hJ']; simp; ring
      have : 2 * (3 * x * (J - 1)) = 6 * x * (J - 1) := by ring
      omega
    set R := S a n + c - J * (3 * x) with hRdef
    have hrem := hTall n (0 + J * (3 * x)) R (by omega)
    have htot : (prefixSums a n).card = cnt a n 0 (J * (3 * x)) + cnt a n (0 + J * (3 * x)) R := by
      rw [card_prefix_eq_cnt a n c hc, ← cnt_add]
      congr 1; omega
    rw [cnt_blocks] at htot
    have hratio := hN n hnN.le
    rw [Real.dist_eq, abs_lt] at hratio
    have hLpos : (0 : ℝ) < ((S a n + c : ℕ) : ℝ) := by positivity
    have hup := hratio.2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hLpos] at hup
    -- real bookkeeping
    have hRr : (R : ℝ) + J * (3 * x) = (S a n : ℝ) + c := by
      have : R + J * (3 * x) = S a n + c := by omega
      exact_mod_cast this
    have hJx6 : (S a n : ℝ) < 6 * x * J := by exact_mod_cast hJ2
    have hJx6' : 6 * (x : ℝ) * (J - 1) ≤ S a n := by
      have : ((6 * x * (J - 1) : ℕ) : ℝ) ≤ S a n := by exact_mod_cast hJ1
      push_cast [Nat.cast_sub hJ0] at this
      linarith
    have hS6 : (6 : ℝ) * x ≤ S a n := by exact_mod_cast h6
    have hcS : (c : ℝ) ≤ S a n := by
      have : (c : ℝ) ≤ x := by exact_mod_cast (by omega : c ≤ x)
      linarith
    have hJ0r : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have hJxS : (S a n : ℝ) / 6 ≤ J * x := by linarith only [hJx6]
    have hJx2 : (J : ℝ) * x ≤ S a n / 6 + x := by linarith only [hJx6']
    have hxS6 : (x : ℝ) ≤ S a n / 6 := by linarith only [hS6]
    have hJT : (J : ℝ) * T ≤ δ' * S a n / 3000 := by
      have h1 : (J : ℝ) * T ≤ J * (δ' * x / 1000) := mul_le_mul_of_nonneg_left hTx hJ0r
      have h2 : δ' * (J * x) ≤ δ' * (S a n / 6 + x) := mul_le_mul_of_nonneg_left hJx2 hδ'0.le
      have h3 : δ' * x ≤ δ' * (S a n / 6) := mul_le_mul_of_nonneg_left hxS6 hδ'0.le
      have e1 : (J : ℝ) * (δ' * x / 1000) = δ' * (J * x) / 1000 := by ring
      have e2 : δ' * (S a n / 6 + x) = δ' * (S a n / 6) + δ' * x := by ring
      have e3 : δ' * ((S a n : ℝ) / 6) = δ' * S a n / 6 := by ring
      linarith only [h1, h2, h3, e1, e2, e3]
    have hTS : (T : ℝ) ≤ δ' * S a n / 6000 := by
      have h3 : δ' * x ≤ δ' * (S a n / 6) := mul_le_mul_of_nonneg_left hxS6 hδ'0.le
      have e3 : δ' * ((S a n : ℝ) / 6) = δ' * S a n / 6 := by ring
      linarith only [hTx, h3, e3]
    have hRle : (R : ℝ) ≤ (S a n : ℝ) + c := by
      have : (0 : ℝ) ≤ J * (3 * x) := by positivity
      linarith only [this, hRr]
    have hδR : δ' * (R : ℝ) ≤ δ' * ((S a n : ℝ) + c) := mul_le_mul_of_nonneg_left hRle hδ'0.le
    have hδL : δ' * ((S a n : ℝ) + c) ≤ 2 * (δ' * S a n) := by
      have := mul_le_mul_of_nonneg_left hcS hδ'0.le
      linarith only [this]
    have hδJ : δ' * (S a n / 6) ≤ δ' * (J * x) := mul_le_mul_of_nonneg_left hJxS hδ'0.le
    have hδS : 0 < δ' * S a n := by
      have : (0 : ℝ) < S a n := by linarith only [hS6, hxpos]
      positivity
    have hcard : ((prefixSums a n).card : ℝ) =
        ∑ j ∈ range J, (cnt a n (0 + j * (3 * x)) (3 * x) : ℝ) + cnt a n (0 + J * (3 * x)) R := by
      rw [htot]; push_cast; ring
    push_cast at hup
    exact arith_final α δ' x T J R (S a n) c _ _ _ hcard hsumb hrem (by rw [add_comm α]; exact hup) hRr hJT hTS hδJ
      hδR hδL hδS

end Erdos124Powers
