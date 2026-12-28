import Conjectures.ErdosAdjacentGcdPermutations.Lower
import Conjectures.ErdosAdjacentGcdPermutations.Upper
import Mathlib.Analysis.PSeries

/-!
# Upper bound of Appendix B.1

Keep the positions whose value is at most `j * c * i` and has its smooth part in `S`.  Consecutive
kept entries of a permutation with `c * i ≤ gcd` share their rough part.  The runs of kept entries,
completed by singletons, give partitions of the rough multiples of `S` (Appendix B.3).
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology
open scoped ENNReal

/-- Position of the first entry of the run containing position `i`, for a set `kept` of
positions. -/
noncomputable def start (kept : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | i + 1 => by
    classical
    exact if kept i ∧ kept (i + 1) then start kept i else i + 1

lemma start_succ {kept : ℕ → Prop} {i : ℕ} (h : kept i ∧ kept (i + 1)) :
    start kept (i + 1) = start kept i := ite_eq_left h

lemma start_succ' {kept : ℕ → Prop} {i : ℕ} (h : ¬ (kept i ∧ kept (i + 1))) :
    start kept (i + 1) = i + 1 := ite_eq_right h

lemma start_spec {kept : ℕ → Prop} (r : ℕ → ℕ)
    (hr : ∀ i, kept i → kept (i + 1) → r (i + 1) = r i) :
    ∀ i, kept i → start kept i ≤ i ∧ ∀ k, start kept i ≤ k → k ≤ i → kept k ∧ r k = r i
  | 0, h => ⟨le_rfl, fun k _ hk => by
      rw [Nat.le_zero.1 hk]
      exact ⟨h, rfl⟩⟩
  | i + 1, h => by
    by_cases hc : kept i ∧ kept (i + 1)
    · obtain ⟨h1, h2⟩ := start_spec r hr i hc.1
      rw [start_succ hc]
      refine ⟨by omega, fun k hk hk' => ?_⟩
      rcases (by omega : k ≤ i ∨ k = i + 1) with h3 | rfl
      · exact ⟨(h2 k hk h3).1, (h2 k hk h3).2.trans (hr i hc.1 h).symm⟩
      · exact ⟨h, rfl⟩
    · rw [start_succ' hc]
      refine ⟨le_rfl, fun k hk hk' => ?_⟩
      rw [le_antisymm hk' hk]
      exact ⟨h, rfl⟩

/-- The kept positions and the positions just after a run are disjoint. -/
lemma kept_sum (kept : ℕ → Prop) [DecidablePred kept] (n : ℕ) :
    ∑ i ∈ Icc 1 n, ((if kept i then 1 / (i : ℝ) else 0) +
      (if kept i ∧ ¬ kept (i + 1) then 1 / ((i + 1 : ℕ) : ℝ) else 0)) ≤
    ∑ i ∈ Icc 1 (n + 1), 1 / (i : ℝ) := by
  have key : ∑ i ∈ Icc 1 n, ((if kept i then 1 / (i : ℝ) else 0) +
      (if kept i ∧ ¬ kept (i + 1) then 1 / ((i + 1 : ℕ) : ℝ) else 0)) ≤
      ∑ i ∈ Icc 1 n, 1 / (i : ℝ) +
        (if kept n ∧ ¬ kept (n + 1) then 1 / ((n + 1 : ℕ) : ℝ) else 0) := by
    induction n with
    | zero =>
      simp only [Icc_eq_empty_of_lt, zero_lt_one, sum_empty, zero_add]
      split_ifs <;> positivity
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have h1 : (if kept n ∧ ¬ kept (n + 1) then 1 / ((n + 1 : ℕ) : ℝ) else 0) +
          (if kept (n + 1) then 1 / ((n + 1 : ℕ) : ℝ) else 0) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        by_cases h : kept (n + 1)
        · simp [h]
        · simp only [h, not_false_eq_true, and_true, ite_false, add_zero]
          split_ifs
          · exact le_rfl
          · exact this
      linarith
  refine key.trans ?_
  rw [Finset.sum_Icc_succ_top (by omega)]
  gcongr
  split_ifs
  · exact le_rfl
  · positivity

open Classical in
/-- The rough numbers up to `X`. -/
noncomputable def rset (j X : ℕ) : Finset ℕ := (Icc 1 X).filter (Rough j)

lemma mem_rset {j X r : ℕ} : r ∈ rset j X ↔ r ≤ X ∧ Rough j r := by
  classical
  simp only [rset, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩

/-- Reciprocals of the rough numbers up to `X`. -/
lemma rough_harmonic (j X : ℕ) : delta j * ∑ i ∈ Icc 1 X, 1 / (i : ℝ) ≤
    ∑ r ∈ rset j X, 1 / (r : ℝ) := by
  classical
  have h1 : ∑ n ∈ Icc 1 X, 1 / (n : ℝ) ≤
      (∑ r ∈ rset j X, 1 / (r : ℝ)) * ∑ s ∈ sset j X, 1 / (s : ℝ) := by
    have hinj : Set.InjOn (fun n => (rp j n, sp j n)) (Icc 1 X : Finset ℕ) := by
      intro m _ n _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rw [← rp_mul_sp j m, ← rp_mul_sp j n]
      exact congrArg₂ (· * ·) h1 h2
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    calc ∑ n ∈ Icc 1 X, 1 / (n : ℝ)
        = ∑ x ∈ (Icc 1 X).image fun n => (rp j n, sp j n), 1 / (x.1 : ℝ) * (1 / (x.2 : ℝ)) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun n _ => ?_
          conv_lhs => rw [← rp_mul_sp j n]
          push_cast
          rw [div_mul_div_comm, one_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
          obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
          obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
          refine mem_product.2 ⟨mem_rset.2 ⟨(rp_le j n).trans hn2, rp_rough j hn1⟩,
            mem_sset.2 ⟨(Nat.le_of_dvd hn1 (sp_dvd j n)).trans hn2, sp_smooth j n⟩⟩
  have h2 := tauB_nonneg j X
  unfold tauB at h2
  have h3 : (0 : ℝ) ≤ ∑ r ∈ rset j X, 1 / (r : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc delta j * ∑ i ∈ Icc 1 X, 1 / (i : ℝ)
      ≤ delta j * ((∑ r ∈ rset j X, 1 / (r : ℝ)) * ∑ s ∈ sset j X, 1 / (s : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (delta_pos j).le
    _ = (∑ r ∈ rset j X, 1 / (r : ℝ)) * (delta j * ∑ s ∈ sset j X, 1 / (s : ℝ)) := by ring
    _ ≤ (∑ r ∈ rset j X, 1 / (r : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by linarith) h3
    _ = _ := mul_one _

section

variable {A : ℕ → ℕ} {c : ℝ} {I j M N : ℕ}

/-- Positions from `I` to `N` whose value is at most `j * c * i` and has smooth part in `S`. -/
def kept (A : ℕ → ℕ) (c : ℝ) (I j M N i : ℕ) : Prop :=
  I ≤ i ∧ i ≤ N ∧ (A i : ℝ) ≤ j * c * i ∧ sp j (A i) ∈ sset j M

lemma smooth_of_le {j p : ℕ} (h0 : 0 < p) (h : p ≤ j) : Smooth j p :=
  ⟨h0, fun _ _ hd => (Nat.le_of_dvd h0 hd).trans h⟩

/-- Consecutive kept entries have the same rough part. -/
lemma kept_rp (h : LowSeq A c I) (hIj : j < I) (i : ℕ) (h1 : kept A c I j M N i)
    (h2 : kept A c I j M N (i + 1)) : rp j (A (i + 1)) = rp j (A i) := by
  have hi := h.pos i (h.hI.trans h1.1)
  have hi' := h.pos (i + 1) (by omega)
  have hlow := h.low i h1.1
  set d := Nat.gcd (A i) (A (i + 1)) with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hi
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left (A i) (A (i + 1))
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right (A i) (A (i + 1))
  rw [← hd] at hp hq
  have hc := h.hc
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun h => by rw [h] at hp; omega
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h] at hq; omega
  have hpj : p ≤ j := by
    have h3 := h1.2.2.1
    rw [hp] at h3
    push_cast at h3
    have h4 : (d : ℝ) * p ≤ d * j := by
      refine h3.trans ?_
      rw [mul_assoc, mul_comm]
      gcongr
    exact_mod_cast le_of_mul_le_mul_left h4 hd0'
  have hqj : q ≤ j := by
    have h3 := h2.2.2.1
    rw [hq] at h3
    push_cast at h3
    have h5 : (j : ℝ) + 1 ≤ i := by exact_mod_cast (by have := h1.1; omega : j + 1 ≤ i)
    have h6 : (j : ℝ) * c < d := by nlinarith
    have h7 : (j : ℝ) * (c * i) ≤ j * d := by gcongr
    have h4 : (d : ℝ) * q < d * ((j + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have h8 : q < j + 1 := by exact_mod_cast lt_of_mul_lt_mul_left h4 hd0'.le
    omega
  rw [hp, hq, rp_mul_smooth hd0 (smooth_of_le hp0 hpj), rp_mul_smooth hd0 (smooth_of_le hq0 hqj)]

/-- A run has at most `|S|` entries. -/
lemma run_length (h : LowSeq A c I) (hIj : j < I) (i : ℕ) (h1 : kept A c I j M N i) :
    I ≤ start (kept A c I j M N) i ∧ start (kept A c I j M N) i ≤ i ∧
      i < start (kept A c I j M N) i + #(sset j M) := by
  obtain ⟨h2, h3⟩ := start_spec (kept := kept A c I j M N) (fun i => rp j (A i))
    (kept_rp h hIj) i h1
  refine ⟨(h3 _ le_rfl h2).1.1, h2, ?_⟩
  set s := start (kept A c I j M N) i
  have h4 : #(Icc s i) ≤ #(sset j M) := by
    refine card_le_card_of_injOn (fun k => sp j (A k)) (fun k hk => ?_) fun k hk l hl hkl => ?_
    · obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
      exact (h3 k hk1 hk2).1.2.2.2
    · obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
      obtain ⟨hl1, hl2⟩ := mem_Icc.1 hl
      refine h.inj ?_
      rw [← rp_mul_sp j (A k), ← rp_mul_sp j (A l)]
      exact congrArg₂ (· * ·) ((h3 k hk1 hk2).2.trans (h3 l hl1 hl2).2.symm) hkl
  rw [Nat.card_Icc] at h4
  omega

open Classical in
/-- Cost charged to a position. -/
noncomputable def phi (A : ℕ → ℕ) (c : ℝ) (I j M N i : ℕ) : ℝ :=
  if kept A c I j M N i then
    ((if kept A c I j M N (i + 1) then 1 else 2 : ℕ) : ℝ) / (c * start (kept A c I j M N) i)
  else 2 / A i

/-- The runs inside `r * S`, completed by singletons, form a partition of `S` after division
by `r`. -/
lemma cost_class (h : LowSeq A c I) (hIj : j < I) {pos : ℕ → ℕ}
    (hpos : ∀ n, 0 < n → 0 < pos n ∧ A (pos n) = n) {r : ℕ} (hr : Rough j r) :
    minCost (sset j M) * (1 / r) ≤ ∑ s ∈ sset j M, phi A c I j M N (pos (r * s)) := by
  classical
  set K := kept A c I j M N with hK
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
  have hpA : ∀ i, 0 < i → pos (A i) = i := fun i hi =>
    h.inj (hpos (A i) (h.pos i hi)).2
  have hS : ∀ s ∈ sset j M, 0 < r * s ∧ sp j (r * s) = s ∧ rp j (r * s) = r := fun s hs =>
    have h1 := (mem_sset.1 hs).2
    ⟨Nat.mul_pos hr.1 h1.1, sp_mul hr h1, rp_mul hr h1⟩
  let nx : ℕ → ℕ := fun s =>
    if K (pos (r * s)) ∧ K (pos (r * s) + 1) then sp j (A (pos (r * s) + 1)) else 0
  let ℓ : ℕ → ℝ := fun s =>
    if K (pos (r * s)) then c * start K (pos (r * s)) / r else s
  have hstep : ∀ s ∈ sset j M, nx s ≠ 0 → K (pos (r * s)) ∧ K (pos (r * s) + 1) ∧
      A (pos (r * s) + 1) = r * nx s ∧ nx s ∈ sset j M ∧ pos (r * nx s) = pos (r * s) + 1 := by
    intro s hs hn
    by_cases hc : K (pos (r * s)) ∧ K (pos (r * s) + 1)
    · have e : nx s = sp j (A (pos (r * s) + 1)) := ite_eq_left hc
      have h1 := kept_rp h hIj _ hc.1 hc.2
      rw [(hpos _ (hS s hs).1).2, (hS s hs).2.2] at h1
      have h2 : A (pos (r * s) + 1) = r * nx s := by
        rw [e]
        conv_lhs => rw [← rp_mul_sp j (A (pos (r * s) + 1)), h1]
      refine ⟨hc.1, hc.2, h2, e ▸ hc.2.2.2.2, ?_⟩
      rw [← h2]
      exact hpA _ (by omega)
    · exact absurd (ite_eq_right hc) hn
  have hle : ∀ s ∈ sset j M, 0 < ℓ s ∧ ℓ s ≤ s := by
    intro s hs
    by_cases hc : K (pos (r * s))
    · have e : ℓ s = c * start K (pos (r * s)) / r := ite_eq_left hc
      obtain ⟨h1, h2, -⟩ := run_length h hIj _ hc
      have h3 : (0 : ℝ) < start K (pos (r * s)) := by exact_mod_cast h.hI.trans h1
      have hc0 := h.hc
      rw [e]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hr0]
      have h4 := h.le_val hc.1
      rw [(hpos _ (hS s hs).1).2] at h4
      have h5 : c * start K (pos (r * s)) ≤ c * pos (r * s) := by gcongr
      push_cast at h4
      linarith
    · have e : ℓ s = s := ite_eq_right hc
      rw [e]
      exact ⟨by exact_mod_cast (mem_sset.1 hs).2.1, le_rfl⟩
  have hmain := minCost_le_of_succ (S := sset j M) (nx := nx) (rk := fun s => pos (r * s))
    (ℓ := ℓ) (zero_notMem_sset j M) (fun s hs hn => ?_) (fun s hs t ht hn e => ?_) hle
  · rw [mul_one_div, div_le_iff₀ hr0, Finset.sum_mul]
    refine hmain.trans (Finset.sum_le_sum fun s hs => ?_)
    by_cases hc : K (pos (r * s))
    · have e1 : ℓ s = c * start K (pos (r * s)) / r := ite_eq_left hc
      have e2 : phi A c I j M N (pos (r * s)) =
        ((if K (pos (r * s) + 1) then 1 else 2 : ℕ) : ℝ) / (c * start K (pos (r * s))) :=
        ite_eq_left hc
      have e3 : wn (nx s) = if K (pos (r * s) + 1) then 1 else 2 := by
        by_cases hc' : K (pos (r * s) + 1)
        · have e : nx s = sp j (A (pos (r * s) + 1)) := ite_eq_left ⟨hc, hc'⟩
          rw [ite_eq_left hc', wn, e, ite_eq_right (sp_smooth j _).1.ne']
        · have e : nx s = 0 := ite_eq_right fun h => hc' h.2
          rw [ite_eq_right hc', wn, e, ite_eq_left rfl]
      rw [e1, e2, e3, div_div_eq_mul_div, div_mul_eq_mul_div]
    · have e1 : ℓ s = s := ite_eq_right hc
      have e2 : phi A c I j M N (pos (r * s)) = 2 / A (pos (r * s)) := ite_eq_right hc
      have e : nx s = 0 := ite_eq_right fun h => hc h.1
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (mem_sset.1 hs).2.1.ne'
      rw [e1, e2, (hpos _ (hS s hs).1).2, e, wn, ite_eq_left rfl]
      push_cast
      apply le_of_eq
      field_simp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hstep s hs hn
    have e1 : ℓ s = c * start K (pos (r * s)) / r := ite_eq_left h1
    have e2 : ℓ (nx s) = c * start K (pos (r * nx s)) / r := ite_eq_left (h5.symm ▸ h2)
    refine ⟨h4, h5, ?_, ?_⟩
    · rw [e1, e2, h5, start_succ ⟨h1, h2⟩]
    · obtain ⟨-, h6, -⟩ := run_length h hIj _ h1
      have h7 := h.low _ h1.1
      rw [h3, (hpos _ (hS s hs).1).2, Nat.gcd_mul_left] at h7
      push_cast at h7
      have hc0 := h.hc
      have h8 : c * start K (pos (r * s)) ≤ c * pos (r * s) := by gcongr
      rw [e1, div_le_iff₀ hr0]
      linarith
  · obtain ⟨-, -, -, -, h1⟩ := hstep s hs hn
    obtain ⟨-, -, -, -, h2⟩ := hstep t ht (e ▸ hn)
    rw [e, h2] at h1
    have h3 : pos (r * t) = pos (r * s) := by omega
    have h4 := congrArg A h3
    rw [(hpos _ (hS s hs).1).2, (hpos _ (hS t ht).1).2] at h4
    exact (Nat.eq_of_mul_eq_mul_left hr.1 h4).symm

open Classical in
lemma phi_le (h : LowSeq A c I) (hj : 0 < j) (hIj : j < I) {i : ℕ} (hi : 0 < i) (hiN : i ≤ N)
    (hS : sp j (A i) ∈ sset j M) :
    phi A c I j M N i ≤ (if i < I then 2 else 0) +
      1 / c * ((if kept A c I j M N i then 1 / (i : ℝ) else 0) +
        (if kept A c I j M N i ∧ ¬ kept A c I j M N (i + 1) then 1 / ((i + 1 : ℕ) : ℝ) else 0)) +
      1 / c * (2 * (#(sset j M) : ℝ) ^ 2 + 1) * (1 / (i : ℝ) ^ 2) +
      2 / (j * c) * (1 / (i : ℝ)) := by
  have hc0 := h.hc
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hA : (0 : ℝ) < A i := by exact_mod_cast h.pos i hi
  by_cases hk : kept A c I j M N i
  · obtain ⟨h1, h2, h3⟩ := run_length h hIj _ hk
    set s := start (kept A c I j M N) i
    set K := #(sset j M)
    have hs0 : 1 ≤ s := h.hI.trans h1
    have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs0
    have hiI : ¬ i < I := not_lt.2 hk.1
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have h4 : (i : ℝ) + 1 ≤ s + K := by exact_mod_cast h3
    have h2' : (s : ℝ) ≤ i := by exact_mod_cast h2
    have h5 : (i : ℝ) ≤ K * s := by nlinarith
    have h6 : 1 / (s : ℝ) ≤ 1 / i + K ^ 2 * (1 / (i : ℝ) ^ 2) := by
      have e : 1 / (i : ℝ) + K ^ 2 * (1 / (i : ℝ) ^ 2) = (i + K ^ 2) / i ^ 2 := by field_simp
      rw [e, div_le_div_iff₀ hs0' (by positivity)]
      have h7 : (i : ℝ) * (i - s) ≤ (K * s) * K := by
        have : (i : ℝ) - s ≤ K := by linarith
        have : 0 ≤ (i : ℝ) - s := by linarith
        gcongr
      nlinarith
    have h7 : 1 / (i : ℝ) ≤ 1 / ((i + 1 : ℕ) : ℝ) + 1 / (i : ℝ) ^ 2 := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hi0 (by positivity)]
      nlinarith
    have hsq : 0 ≤ 1 / (i : ℝ) ^ 2 := by positivity
    have h8 : 0 ≤ 2 / (j * c) * (1 / (i : ℝ)) := by positivity
    have hK2 : 0 ≤ (K : ℝ) ^ 2 * (1 / (i : ℝ) ^ 2) := by positivity
    rw [phi, ite_eq_left hk, ite_eq_right hiI, ite_eq_left hk, zero_add]
    by_cases hk' : kept A c I j M N (i + 1)
    · rw [ite_eq_left hk', ite_eq_right (fun h => h.2 hk')]
      have e : ((1 : ℕ) : ℝ) / (c * s) = 1 / c * (1 / s) := by push_cast; field_simp
      rw [e]
      have : 1 / c * (1 / (s : ℝ)) ≤
          1 / c * (1 / i + 0 + (2 * (K : ℝ) ^ 2 + 1) * (1 / (i : ℝ) ^ 2)) := by
        gcongr
        linarith
      linarith
    · rw [ite_eq_right hk', ite_eq_left ⟨hk, hk'⟩]
      have e : ((2 : ℕ) : ℝ) / (c * s) = 1 / c * (2 * (1 / s)) := by push_cast; field_simp
      rw [e]
      have : 1 / c * (2 * (1 / (s : ℝ))) ≤
          1 / c * (1 / i + 1 / ((i + 1 : ℕ) : ℝ) + (2 * (K : ℝ) ^ 2 + 1) * (1 / (i : ℝ) ^ 2)) := by
        gcongr
        linarith
      linarith
  · have hk2 : ¬ (kept A c I j M N i ∧ ¬ kept A c I j M N (i + 1)) := fun h => hk h.1
    rw [phi, ite_eq_right hk, ite_eq_right hk, ite_eq_right hk2]
    have h1 : 0 ≤ 1 / c * (2 * (#(sset j M) : ℝ) ^ 2 + 1) * (1 / (i : ℝ) ^ 2) := by positivity
    by_cases hiI : i < I
    · rw [ite_eq_left hiI]
      have h2 : 2 / (A i : ℝ) ≤ 2 := by
        have : (1 : ℝ) ≤ A i := by exact_mod_cast h.pos i hi
        rw [div_le_iff₀ hA]
        linarith
      have h3 : 0 ≤ 2 / (j * c) * (1 / (i : ℝ)) := by positivity
      linarith
    · rw [ite_eq_right hiI]
      have h2 : j * c * i < A i := by
        by_contra hlt
        exact hk ⟨not_lt.1 hiI, hiN, not_lt.1 hlt, hS⟩
      have h3 : 2 / (A i : ℝ) ≤ 2 / (j * c) * (1 / (i : ℝ)) := by
        rw [div_mul_div_comm, mul_one]
        gcongr
      linarith

/-- The estimate of Appendix B.3 at the cutoff `N`. -/
lemma total_cost (h : LowSeq A c I) (hj : 0 < j) (hIj : j < I) (hM : 1 ≤ M) (hN : I ≤ N) :
    minCost (sset j M) * ∑ r ∈ rset j ⌊c * N / M⌋₊, 1 / (r : ℝ) ≤
      2 * I + 1 / c * (∑ i ∈ Icc 1 (N + 1), 1 / (i : ℝ)) +
        1 / c * (2 * (#(sset j M) : ℝ) ^ 2 + 1) * (∑' i : ℕ, 1 / (i : ℝ) ^ 2) +
        2 / (j * c) * ∑ i ∈ Icc 1 N, 1 / (i : ℝ) := by
  classical
  have hc0 := h.hc
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  choose! pos hpos using fun n (hn : 0 < n) => h.surj n hn
  have h1 : minCost (sset j M) * ∑ r ∈ rset j ⌊c * N / M⌋₊, 1 / (r : ℝ) ≤
      ∑ x ∈ rset j ⌊c * N / M⌋₊ ×ˢ sset j M, phi A c I j M N (pos (x.1 * x.2)) := by
    rw [Finset.mul_sum, Finset.sum_product]
    exact Finset.sum_le_sum fun r hr => cost_class h hIj hpos (mem_rset.1 hr).2
  set T := (Icc 1 N).filter fun i => sp j (A i) ∈ sset j M with hT
  have hphi : ∀ i, 0 ≤ phi A c I j M N i := by
    intro i
    unfold phi
    split_ifs <;> positivity
  have h2 : ∑ x ∈ rset j ⌊c * N / M⌋₊ ×ˢ sset j M, phi A c I j M N (pos (x.1 * x.2)) ≤
      ∑ i ∈ T, phi A c I j M N i := by
    have hx : ∀ x ∈ rset j ⌊c * N / M⌋₊ ×ˢ sset j M, 0 < x.1 * x.2 ∧ sp j (x.1 * x.2) = x.2 ∧
        rp j (x.1 * x.2) = x.1 := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_product.1 hx
      have a1 := (mem_rset.1 hx1).2
      have a2 := (mem_sset.1 hx2).2
      exact ⟨Nat.mul_pos a1.1 a2.1, sp_mul a1 a2, rp_mul a1 a2⟩
    rw [← Finset.sum_image (f := phi A c I j M N) (g := fun x : ℕ × ℕ => pos (x.1 * x.2))]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hphi i
      obtain ⟨x, hx', rfl⟩ := mem_image.1 hi
      obtain ⟨a1, a2, a3⟩ := hx x hx'
      obtain ⟨b1, b2⟩ := hpos _ a1
      obtain ⟨hx1, hx2⟩ := mem_product.1 hx'
      refine mem_filter.2 ⟨mem_Icc.2 ⟨b1, ?_⟩, by rw [b2, a2]; exact hx2⟩
      have h3 : (x.1 : ℝ) ≤ c * N / M :=
        (Nat.le_floor_iff (by positivity)).1 (mem_rset.1 hx1).1
      have h4 : (x.2 : ℝ) ≤ M := by exact_mod_cast (mem_sset.1 hx2).1
      have h5 : ((x.1 * x.2 : ℕ) : ℝ) ≤ c * N := by
        push_cast
        calc (x.1 : ℝ) * x.2 ≤ c * N / M * M := by gcongr
          _ = c * N := by field_simp
      obtain ⟨i, hi0, hiN, hi⟩ := h.occurs hN a1 h5
      rw [h.inj (b2.trans hi.symm)]
      exact hiN
    · intro x hx1 y hy1 hxy
      obtain ⟨a1, a2, a3⟩ := hx x hx1
      obtain ⟨b1, b2, b3⟩ := hx y hy1
      have h3 : x.1 * x.2 = y.1 * y.2 := by
        have := congrArg A hxy
        dsimp only at this
        rwa [(hpos _ a1).2, (hpos _ b1).2] at this
      exact Prod.ext (by rw [← a3, ← b3, h3]) (by rw [← a2, ← b2, h3])
  have h3 : ∑ i ∈ T, phi A c I j M N i ≤ ∑ i ∈ Icc 1 N, ((if i < I then 2 else 0) +
      1 / c * ((if kept A c I j M N i then 1 / (i : ℝ) else 0) +
        (if kept A c I j M N i ∧ ¬ kept A c I j M N (i + 1) then 1 / ((i + 1 : ℕ) : ℝ) else 0)) +
      1 / c * (2 * (#(sset j M) : ℝ) ^ 2 + 1) * (1 / (i : ℝ) ^ 2) +
      2 / (j * c) * (1 / (i : ℝ))) := by
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => ?_)
    · obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
      exact phi_le h hj hIj (mem_Icc.1 hi1).1 (mem_Icc.1 hi1).2 hi2
    · have b1 : (0 : ℝ) ≤ if i < I then 2 else 0 := by split_ifs <;> norm_num
      have b2 : (0 : ℝ) ≤ if kept A c I j M N i then 1 / (i : ℝ) else 0 := by
        split_ifs <;> positivity
      have b3 : (0 : ℝ) ≤ if kept A c I j M N i ∧ ¬ kept A c I j M N (i + 1) then
          1 / ((i + 1 : ℕ) : ℝ) else 0 := by split_ifs <;> positivity
      positivity
  have h4 : ∑ i ∈ Icc 1 N, (if i < I then (2 : ℝ) else 0) ≤ 2 * I := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have : #((Icc 1 N).filter (· < I)) ≤ I := by
      calc _ ≤ #(range I) := card_le_card fun i hi => mem_range.2 (mem_filter.1 hi).2
        _ = I := card_range I
    have : (#((Icc 1 N).filter (· < I)) : ℝ) ≤ I := by exact_mod_cast this
    linarith
  have h5 := mul_le_mul_of_nonneg_left (kept_sum (kept A c I j M N) N)
    (by positivity : 0 ≤ 1 / c)
  have h6 : ∑ i ∈ Icc 1 N, 1 / (i : ℝ) ^ 2 ≤ ∑' i : ℕ, 1 / (i : ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).sum_le_tsum _ fun _ _ => by positivity
  have h7 := mul_le_mul_of_nonneg_left h6
    (by positivity : 0 ≤ 1 / c * (2 * (#(sset j M) : ℝ) ^ 2 + 1))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at h3
  linarith

lemma QB_pos (j : ℕ) (hM : 1 ≤ M) : 0 < QB j M := by
  refine lt_of_lt_of_le ?_ (le_QB j M)
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ ∑ s ∈ sset j M, 1 / (s : ℝ) :=
    Finset.single_le_sum (f := fun s : ℕ => 1 / (s : ℝ)) (fun _ _ => by positivity)
      (mem_sset.2 ⟨hM, one_pos, fun _ hp hd => absurd (Nat.dvd_one.1 hd) hp.one_lt.ne'⟩)
  have h2 := delta_pos j
  have h3 := mul_le_mul_of_nonneg_left h1 h2.le
  unfold tauB
  norm_num at h3
  simp only [one_div]
  linarith

lemma LowSeq.le_finite (h : LowSeq A c I) (hj : 0 < j) (hIj : j < I) (hM : 1 ≤ M) : c ≤ (1 + 2 / j) / QB j M := by
  have hQ := QB_pos j hM
  have hc0 := h.hc
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hF : 0 ≤ minCost (sset j M) := by
    by_contra hlt
    have := mul_neg_of_pos_of_neg (delta_pos j) (not_le.1 hlt)
    unfold QB at hQ
    linarith
  have hcoef : 1 / c + 2 / (j * c) = (1 + 2 / j) / c := by field_simp
  set Z := 2 * (I : ℝ) + 1 / c * (2 * (#(sset j M) : ℝ) ^ 2 + 1) * (∑' i : ℕ, 1 / (i : ℝ) ^ 2)
  have key : QB j M ≤ (1 + 2 / j) / c := by
    refine coeff_le (K₀ := I) (C := Z + 1 / c + (1 + 2 / j) / c - QB j M * Real.log (c / M))
      fun N hN => ?_
    have hN0 : (0 : ℝ) < N := by exact_mod_cast h.hI.trans hN
    have h1 := total_cost h hj hIj hM hN
    have h2 := mul_le_mul_of_nonneg_left (rough_harmonic j ⌊c * N / M⌋₊) hF
    have h3 := mul_le_mul_of_nonneg_left (log_le_sum_inv (x := c * N / M) (by positivity)) hQ.le
    have e1 : c * N / M = c / M * N := by ring
    have e2 : Real.log (c * N / M) = Real.log (c / M) + Real.log N := by
      rw [e1, Real.log_mul (by positivity) hN0.ne']
    rw [e2] at h3
    have e3 : minCost (sset j M) * (delta j * ∑ i ∈ Icc 1 ⌊c * N / M⌋₊, 1 / (i : ℝ)) =
        QB j M * ∑ i ∈ Icc 1 ⌊c * N / M⌋₊, 1 / (i : ℝ) := by
      unfold QB
      ring
    rw [e3] at h2
    have h4 := sum_inv_le N
    have h5 : ∑ i ∈ Icc 1 (N + 1), 1 / (i : ℝ) ≤ ∑ i ∈ Icc 1 N, 1 / (i : ℝ) + 1 := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      gcongr
      exact (div_le_one (by positivity)).2 (by push_cast; linarith)
    have h6 : 1 / c * ∑ i ∈ Icc 1 (N + 1), 1 / (i : ℝ) ≤ 1 / c * (1 + Real.log N + 1) := by
      gcongr
      linarith
    have h7 : 2 / (j * c) * ∑ i ∈ Icc 1 N, 1 / (i : ℝ) ≤ 2 / (j * c) * (1 + Real.log N) := by
      gcongr
    rw [← hcoef]
    linarith
  rw [le_div_iff₀ hc0] at key
  rw [le_div_iff₀ hQ]
  linarith

end

/-- **Appendix B.1, upper bound**: `γ ≤ (1 + 2 / L) / Q`. -/
theorem upper_bound {j M : ℕ} (hj : 0 < j) (hM : 1 ≤ M) :
    gam ≤ ENNReal.ofReal ((1 + 2 / j) / QB j M) := by
  have hQ := QB_pos j hM
  refine iSup_le fun a => L_le_of_lowSeq (by positivity) (j + 1) (fun A c I hI h => ?_) a
  exact h.le_finite hj (by omega) hM

/-- `τ → 0` as `M → ∞`, for a fixed level. -/
lemma tauB_tendsto (j : ℕ) : Tendsto (tauB j) atTop (𝓝 0) := by
  classical
  have h1 := (hasSum_smooth j).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 := (h1.const_mul (delta j)).const_sub 1
  rw [mul_one_div_cancel (delta_pos j).ne', sub_self] at h2
  refine h2.congr fun M => ?_
  have h3 : sset j M = (range (M + 1)).filter (Smooth j) := by
    ext s
    rw [mem_sset, mem_filter, mem_range, Nat.lt_succ_iff]
  simp only [Function.comp, tauB, h3, Finset.sum_filter, Set.indicator, Set.mem_ofPred_eq]

/-- Some `M ≥ 1` has `τ ≤ 1 / L`. -/
lemma exists_tauB_le {j : ℕ} (hj : 0 < j) : ∃ M, 1 ≤ M ∧ tauB j M ≤ 1 / j := by
  have hj0 : (0 : ℝ) < 1 / j := by positivity
  obtain ⟨M, h1, h2⟩ :=
    (((tauB_tendsto j).eventually_lt_const hj0).and (eventually_ge_atTop 1)).exists
  exact ⟨M, h2, h1.le⟩

/-- The width of the interval for `γ` when `τ ≤ 1 / L`. -/
theorem interval_width {j M : ℕ} (hj : 2 ≤ j) (hM : 1 ≤ M) (hτ : tauB j M ≤ 1 / j) :
    (1 + 2 / j) / QB j M - 1 / CB j M = 2 / (j * QB j M) + 2 * tauB j M / (QB j M * CB j M) ∧
      (1 + 2 / j) / QB j M - 1 / CB j M ≤
        2 / (j * (1 - 1 / j)) + 2 / (j * (1 - 1 / j) ^ 2) := by
  have hQ := QB_pos j hM
  have hC : 0 < CB j M := lt_of_lt_of_le one_pos (one_le_CB j M)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj2 : (1 : ℝ) / j ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    gcongr
  have e : (1 + 2 / j) / QB j M - 1 / CB j M =
      2 / (j * QB j M) + 2 * tauB j M / (QB j M * CB j M) := by
    have : CB j M = QB j M + 2 * tauB j M := rfl
    have h1 : 2 * tauB j M = CB j M - QB j M := by linarith
    rw [h1]
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have h0 : 0 < 1 - 1 / (j : ℝ) := by linarith
  have h1 : 1 - 1 / (j : ℝ) ≤ QB j M := by have := le_QB j M; linarith
  have h2 : 1 - 1 / (j : ℝ) ≤ CB j M := by
    have := one_le_CB j M
    have : (0 : ℝ) < 1 / j := by positivity
    linarith
  have h3 := tauB_nonneg j M
  have h4 : 2 / (j * QB j M) ≤ 2 / (j * (1 - 1 / j)) := by gcongr
  have h5 : 2 * tauB j M / (QB j M * CB j M) ≤ 2 * (1 / j) / ((1 - 1 / j) * (1 - 1 / j)) := by
    gcongr
  have h6 : 2 * (1 / (j : ℝ)) / ((1 - 1 / j) * (1 - 1 / j)) = 2 / (j * (1 - 1 / j) ^ 2) := by
    rw [mul_one_div, div_div, sq]
  linarith

end ErdosAdjacentGcdPermutations
