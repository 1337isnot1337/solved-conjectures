import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace PoissonCorrelationsBoundedGaps

open Finset Filter Topology

/-! ## The construction -/

/-- Number of letters of the alphabet `A_b = {1,2,3} × {0,…,b-1}^4`. -/
def M (b : ℕ) : ℕ := 3 * b ^ 4

/-- `P b = b (3 b^4)^b`, the length in blocks of the complete list of words of length `b`. -/
def P (b : ℕ) : ℕ := b * M b ^ b

/-- First block of stage `b`; stage `b` consists of `P (b+1)` copies of the list, so it
occupies the blocks `[stageStart b, stageStart (b+1))`. Stage `0` is empty. -/
def stageStart : ℕ → ℕ
  | 0 => 0
  | b + 1 => stageStart b + P (b + 1) * P b

lemma M_pos {b : ℕ} (hb : 0 < b) : 0 < M b := by unfold M; positivity

lemma P_pos {b : ℕ} (hb : 0 < b) : 0 < P b := by
  unfold P; have := M_pos hb; positivity

lemma le_stageStart_succ (b : ℕ) : b ≤ stageStart (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    show b + 1 ≤ stageStart (b + 1) + P (b + 1 + 1) * P (b + 1)
    have := Nat.mul_pos (P_pos (b := b + 1 + 1) (by omega)) (P_pos (b := b + 1) (by omega))
    omega

lemma stageStart_mono : Monotone stageStart :=
  monotone_nat_of_le_succ (fun b => by simp [stageStart])

lemma exists_stage (n : ℕ) : ∃ b, n < stageStart (b + 1) :=
  ⟨n + 1, by have := le_stageStart_succ (n + 1); omega⟩

/-- The stage containing block `n`. -/
def stage (n : ℕ) : ℕ := Nat.find (exists_stage n)

lemma lt_stageStart_stage (n : ℕ) : n < stageStart (stage n + 1) :=
  Nat.find_spec (exists_stage n)

lemma stageStart_stage_le (n : ℕ) : stageStart (stage n) ≤ n := by
  rcases Nat.eq_zero_or_pos (stage n) with h | h
  · rw [h]; simp [stageStart]
  · have := Nat.find_min (exists_stage n) (show stage n - 1 < stage n by omega)
    rw [show stage n - 1 + 1 = stage n by omega] at this
    omega

lemma stage_pos (n : ℕ) : 0 < stage n := by
  by_contra h
  have h0 : stage n = 0 := by omega
  have := lt_stageStart_stage n
  rw [h0] at this
  simp [stageStart, P] at this

lemma stage_eq {n b : ℕ} (h1 : stageStart b ≤ n) (h2 : n < stageStart (b + 1)) :
    stage n = b := by
  apply le_antisymm
  · exact Nat.find_min' _ h2
  · by_contra h
    push Not at h
    have := stageStart_mono (show stage n + 1 ≤ b by omega)
    have := lt_stageStart_stage n
    omega

/-- The letter code of block `n`: block `n` lies in stage `b`, at position `r` of a copy
of the list; it is letter `p = r % b` of word number `q = r / b`, and the words are listed
in lexicographic order, i.e. word `q` has base-`M b` digits `q / M^(b-1-p) % M`, most
significant first.  A letter code `c * b^4 + u₁ b^3 + u₂ b^2 + u₃ b + u₄` encodes the
letter `(c+1, u₁, u₂, u₃, u₄)`; numeric order of codes is lexicographic order of letters. -/
def letterCode (n : ℕ) : ℕ :=
  (n - stageStart (stage n)) % P (stage n) / stage n /
      M (stage n) ^ (stage n - 1 - (n - stageStart (stage n)) % P (stage n) % stage n)
    % M (stage n)

/-- `cOf n + 1 ∈ {1,2,3}` is the first coordinate `c` of the letter of block `n`. -/
def cOf (n : ℕ) : ℕ := letterCode n / stage n ^ 4

/-- `uOf n s` is the coordinate `u_{s+1}` of the letter of block `n`. -/
def uOf (n : ℕ) (s : Fin 4) : ℕ := letterCode n / stage n ^ (3 - (s : ℕ)) % stage n

/-- The letter of block `n` has `c = 3`: its odd cell carries three points. -/
def hasThree (n : ℕ) : Prop := cOf n = 2

instance (n : ℕ) : Decidable (hasThree n) := by unfold hasThree; infer_instance

/-- Position of slot `s` of block `n`.  Block `n` occupies `[2n, 2n+2)`; slot `0` is the
point of the even cell `[2n,2n+1)` at offset `(u₁+1/5)/b`, slots `1,2,3` are the points of the
odd cell `[2n+1,2n+2)` at offsets `(u_i+i/5)/b`, `i = 2,3,4`. -/
noncomputable def pos (n : ℕ) (s : Fin 4) : ℝ :=
  2 * n + (if s = 0 then 0 else 1) + ((uOf n s : ℝ) + ((s : ℕ) + 1) / 5) / stage n

/-- Slot `s` of block `n` carries a point. -/
def present (n : ℕ) (s : Fin 4) : Prop := s = 0 ∨ hasThree n

instance (n : ℕ) : DecidablePred (present n) := fun s => by unfold present; infer_instance

/-- The points of block `n`. -/
noncomputable def blockPts (n : ℕ) : Finset ℝ := (univ.filter (present n)).image (pos n)

/-- Number of points of block `n`. -/
noncomputable def cnt (n : ℕ) : ℕ := (blockPts n).card

/-- Number of points in blocks `0, …, n-1`. -/
noncomputable def K (n : ℕ) : ℕ := ∑ m ∈ range n, cnt m

lemma uOf_lt (n : ℕ) (s : Fin 4) : uOf n s < stage n := Nat.mod_lt _ (stage_pos n)

lemma pos_zero_bounds (n : ℕ) : 2 * (n : ℝ) < pos n 0 ∧ pos n 0 < 2 * n + 1 := by
  have hb : (0 : ℝ) < stage n := by exact_mod_cast stage_pos n
  have hu : (uOf n 0 : ℝ) + 1 ≤ stage n := by exact_mod_cast uOf_lt n 0
  have hu0 : (0 : ℝ) ≤ uOf n 0 := by positivity
  unfold pos
  simp only [ite_true, Fin.val_zero]
  constructor
  · have : 0 < ((uOf n 0 : ℝ) + ((0 : ℕ) + 1) / 5) / stage n := by
      apply div_pos _ hb; push_cast; linarith
    linarith
  · have : ((uOf n 0 : ℝ) + ((0 : ℕ) + 1) / 5) / stage n < 1 := by
      rw [div_lt_one hb]; push_cast; linarith
    linarith

lemma pos_succ_bounds (n : ℕ) {s : Fin 4} (hs : s ≠ 0) :
    2 * (n : ℝ) + 1 < pos n s ∧ pos n s < 2 * n + 2 := by
  have hb : (0 : ℝ) < stage n := by exact_mod_cast stage_pos n
  have hu : (uOf n s : ℝ) + 1 ≤ stage n := by exact_mod_cast uOf_lt n s
  have hu0 : (0 : ℝ) ≤ uOf n s := by positivity
  have hs4 : ((s : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show (s : ℕ) ≤ 3 by omega)
  have hs0 : (0 : ℝ) ≤ ((s : ℕ) : ℝ) := by positivity
  unfold pos
  simp only [hs, ite_false]
  constructor
  · have : 0 < ((uOf n s : ℝ) + ((s : ℕ) + 1) / 5) / stage n := by
      apply div_pos _ hb; linarith
    linarith
  · have : ((uOf n s : ℝ) + ((s : ℕ) + 1) / 5) / stage n < 1 := by
      rw [div_lt_one hb]; linarith
    linarith

lemma pos_bounds (n : ℕ) (s : Fin 4) : 2 * (n : ℝ) < pos n s ∧ pos n s < 2 * n + 2 := by
  by_cases hs : s = 0
  · subst hs; have := pos_zero_bounds n; constructor <;> linarith
  · have := pos_succ_bounds n hs; constructor <;> linarith

lemma pos_injective (n : ℕ) : Function.Injective (pos n) := by
  intro s s' h
  by_cases hs : s = 0 <;> by_cases hs' : s' = 0
  · rw [hs, hs']
  · subst hs; have := pos_zero_bounds n; have := pos_succ_bounds n hs'; linarith
  · subst hs'; have := pos_zero_bounds n; have := pos_succ_bounds n hs; linarith
  · have hb : (stage n : ℝ) ≠ 0 := by exact_mod_cast (stage_pos n).ne'
    unfold pos at h
    simp only [hs, hs', ite_false, add_right_inj] at h
    rw [div_left_inj' hb] at h
    have h5 : (5 * uOf n s + (s : ℕ) : ℝ) = 5 * uOf n s' + (s' : ℕ) := by linarith
    have h5' : 5 * uOf n s + (s : ℕ) = 5 * uOf n s' + (s' : ℕ) := by exact_mod_cast h5
    have : (s : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
    have : (s' : ℕ) ≠ 0 := fun h => hs' (Fin.ext h)
    have := s.isLt; have := s'.isLt
    exact Fin.ext (by omega)

lemma mem_blockPts {n : ℕ} {x : ℝ} : x ∈ blockPts n ↔ ∃ s, present n s ∧ pos n s = x := by
  simp [blockPts]

lemma blockPts_bounds {n : ℕ} {x : ℝ} (hx : x ∈ blockPts n) : 2 * (n : ℝ) < x ∧ x < 2 * n + 2 := by
  obtain ⟨s, -, rfl⟩ := mem_blockPts.1 hx
  exact pos_bounds n s

lemma pos_zero_mem (n : ℕ) : pos n 0 ∈ blockPts n := mem_blockPts.2 ⟨0, Or.inl rfl, rfl⟩

lemma cnt_eq (n : ℕ) : cnt n = if hasThree n then 4 else 1 := by
  unfold cnt blockPts
  rw [card_image_of_injective _ (pos_injective n)]
  by_cases h : hasThree n
  · have : univ.filter (present n) = univ := by ext s; simp [present, h]
    simp [this, h]
  · have : univ.filter (present n) = {0} := by ext s; simp [present, h]
    simp [this, h]

lemma cnt_pos (n : ℕ) : 0 < cnt n := by rw [cnt_eq]; split_ifs <;> norm_num

lemma cnt_le (n : ℕ) : cnt n ≤ 4 := by rw [cnt_eq]; split_ifs <;> norm_num

lemma K_succ (n : ℕ) : K (n + 1) = K n + cnt n := by simp [K, sum_range_succ]

lemma K_strictMono : StrictMono K := strictMono_nat_of_lt_succ (fun n => by
  rw [K_succ]; have := cnt_pos n; omega)

lemma le_K (n : ℕ) : n ≤ K n := by
  induction n with
  | zero => simp [K]
  | succ n ih => rw [K_succ]; have := cnt_pos n; omega

lemma exists_block (i : ℕ) : ∃ n, i < K (n + 1) := ⟨i, by have := le_K (i + 1); omega⟩

/-- The block containing the point with index `i`. -/
noncomputable def blockOf (i : ℕ) : ℕ := Nat.find (exists_block i)

lemma lt_K_blockOf (i : ℕ) : i < K (blockOf i + 1) := Nat.find_spec (exists_block i)

lemma K_blockOf_le (i : ℕ) : K (blockOf i) ≤ i := by
  rcases Nat.eq_zero_or_pos (blockOf i) with h | h
  · rw [h]; simp [K]
  · have := Nat.find_min (exists_block i) (show blockOf i - 1 < blockOf i by omega)
    rw [show blockOf i - 1 + 1 = blockOf i by omega] at this
    omega

lemma blockOf_eq {i n : ℕ} (h1 : K n ≤ i) (h2 : i < K (n + 1)) : blockOf i = n := by
  apply le_antisymm
  · exact Nat.find_min' _ h2
  · by_contra h
    push Not at h
    have := K_strictMono.monotone (show blockOf i + 1 ≤ n by omega)
    have := lt_K_blockOf i
    omega

lemma blockOf_mono : Monotone blockOf := by
  intro i j hij
  exact Nat.find_mono (fun n h => lt_of_le_of_lt hij h)

/-- **The sequence** `γ`: the points sorted within each block, read from left to right.
`seq i` is the source's `γ_{i+1}`. -/
noncomputable def seq (i : ℕ) : ℝ :=
  ((blockPts (blockOf i)).sort (· ≤ ·)).getD (i - K (blockOf i)) 0

lemma seq_eq (i : ℕ) :
    ∃ h : i - K (blockOf i) < ((blockPts (blockOf i)).sort (· ≤ ·)).length,
      seq i = ((blockPts (blockOf i)).sort (· ≤ ·))[i - K (blockOf i)] := by
  have h : i - K (blockOf i) < ((blockPts (blockOf i)).sort (· ≤ ·)).length := by
    rw [Finset.length_sort]
    have := lt_K_blockOf i; have := K_blockOf_le i; rw [K_succ] at *
    unfold cnt at *; omega
  exact ⟨h, List.getD_eq_getElem _ _ h⟩

lemma seq_mem (i : ℕ) : seq i ∈ blockPts (blockOf i) := by
  obtain ⟨h, he⟩ := seq_eq i
  rw [he, ← Finset.mem_sort (· ≤ ·)]
  exact List.getElem_mem h

lemma seq_bounds (i : ℕ) : 2 * (blockOf i : ℝ) < seq i ∧ seq i < 2 * blockOf i + 2 :=
  blockPts_bounds (seq_mem i)

lemma seq_lt_succ (i : ℕ) : seq i < seq (i + 1) := by
  rcases (blockOf_mono (Nat.le_succ i)).lt_or_eq with h | h
  · have h1 := seq_bounds i; have h2 := seq_bounds (i + 1)
    have : (blockOf i : ℝ) + 1 ≤ blockOf (i + 1) := by exact_mod_cast h
    linarith
  · obtain ⟨h1, e1⟩ := seq_eq i
    obtain ⟨h2, e2⟩ := seq_eq (i + 1)
    rw [e1, e2]
    have hs := (Finset.sortedLT_sort (blockPts (blockOf i))).strictMono_get
    have hlt : i - K (blockOf i) < i + 1 - K (blockOf (i + 1)) := by
      have := K_blockOf_le i; rw [← h]; omega
    have key := @hs ⟨_, h1⟩ ⟨_, by rw [← h] at h2; exact h2⟩ (by
      show i - K (blockOf i) < i + 1 - K (blockOf i)
      have := K_blockOf_le i; omega)
    simp only [List.get_eq_getElem] at key
    convert key using 3 <;> rw [h]

lemma seq_strictMono : StrictMono seq := strictMono_nat_of_lt_succ seq_lt_succ

lemma seq_image (m : ℕ) : (range (K m)).image seq = (range m).biUnion blockPts := by
  ext x
  simp only [mem_image, mem_range, mem_biUnion]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨blockOf i, ?_, seq_mem i⟩
    by_contra h; push Not at h
    have := K_strictMono.monotone h; have := K_blockOf_le i; omega
  · rintro ⟨n, hn, hx⟩
    rw [← Finset.mem_sort (· ≤ ·)] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjc : j < cnt n := by rw [Finset.length_sort] at hj; exact hj
    have hb : blockOf (K n + j) = n := blockOf_eq (by omega) (by rw [K_succ]; omega)
    refine ⟨K n + j, ?_, ?_⟩
    · have := K_strictMono.monotone (show n + 1 ≤ m by omega); rw [K_succ] at this; omega
    · obtain ⟨h1, e1⟩ := seq_eq (K n + j)
      rw [e1]
      congr 1 <;> simp [hb]

lemma mem_seq_range {x : ℝ} {n : ℕ} (hx : x ∈ blockPts n) : ∃ i, seq i = x := by
  have : x ∈ (range (K (n + 1))).image seq := by
    rw [seq_image]; exact mem_biUnion.2 ⟨n, by simp, hx⟩
  obtain ⟨i, -, hi⟩ := mem_image.1 this
  exact ⟨i, hi⟩


/-! ## Letters at list positions -/

lemma list_lt {b q p : ℕ} (hq : q < M b ^ b) (hp : p < b) : q * b + p < P b := by
  unfold P
  have : (q + 1) * b ≤ M b ^ b * b := Nat.mul_le_mul_right _ hq
  nlinarith

lemma stage_list {b l q p : ℕ} (_hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b)
    (hp : p < b) : stage (stageStart b + l * P b + q * b + p) = b := by
  apply stage_eq (by omega)
  show _ < stageStart b + P (b + 1) * P b
  have h1 := list_lt hq hp
  have : (l + 1) * P b ≤ P (b + 1) * P b := Nat.mul_le_mul_right _ hl
  nlinarith

lemma letterCode_list {b l q p : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b)
    (hp : p < b) :
    letterCode (stageStart b + l * P b + q * b + p) = q / M b ^ (b - 1 - p) % M b := by
  have hs := stage_list hb hl hq hp
  have h1 : (stageStart b + l * P b + q * b + p - stageStart b) % P b = q * b + p := by
    rw [show stageStart b + l * P b + q * b + p - stageStart b = (q * b + p) + P b * l by ring_nf; omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (list_lt hq hp)]
  have h2 : (q * b + p) % b = p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  have h3 : (q * b + p) / b = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hp, zero_add]
  unfold letterCode
  rw [hs, h1, h2, h3]

/-! ## Gaps -/

lemma seq_gap_lt (i : ℕ) : seq (i + 1) - seq i < 3 := by
  set n := blockOf i
  obtain ⟨j, hj⟩ := mem_seq_range (pos_zero_mem (n + 1))
  have hb := seq_bounds i
  have he := pos_zero_bounds (n + 1)
  have hji : i < j := by
    by_contra h; push Not at h
    have := seq_strictMono.monotone h
    push_cast at he; linarith
  have := seq_strictMono.monotone (show i + 1 ≤ j by omega)
  push_cast at he
  linarith

lemma seq_nonneg : 0 ≤ seq 0 := by
  have := seq_bounds 0; have : (0 : ℝ) ≤ blockOf 0 := by positivity
  linarith

/-- For `b ≥ 2` the word `(1,0,0,0,0) (1,b-1,0,0,0) (1,0,0,0,0) …` produces a gap `3 - 1/b`. -/
lemma exists_gap (b : ℕ) (hb : 2 ≤ b) :
    ∃ i, stageStart b ≤ i ∧ seq (i + 1) - seq i = 3 - 1 / (b : ℝ) := by
  have hb0 : 0 < b := by omega
  have hM := M_pos hb0
  set q := (b - 1) * b ^ 3 * M b ^ (b - 2) with hq
  have hL4 : (b - 1) * b ^ 3 < b ^ 4 := by
    have : (b - 1) * b ^ 3 < b * b ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have h4 : b * b ^ 3 = b ^ 4 := by ring
    omega
  have hL : (b - 1) * b ^ 3 < M b := by
    unfold M; omega
  have hqlt : q < M b ^ (b - 1) := by
    rw [show b - 1 = (b - 2) + 1 by omega, pow_succ', hq]
    exact Nat.mul_lt_mul_of_pos_right hL (by positivity)
  have hqlt' : q < M b ^ b :=
    lt_of_lt_of_le hqlt (Nat.pow_le_pow_right hM (by omega))
  have hP1 : 0 < P (b + 1) := P_pos (by omega)
  set n := stageStart b + 0 * P b + q * b + 0 with hn
  have c0 : letterCode n = 0 := by
    rw [hn, letterCode_list hb0 hP1 hqlt' hb0, Nat.sub_zero, Nat.div_eq_of_lt hqlt]; simp
  have c1 : letterCode (n + 1) = (b - 1) * b ^ 3 := by
    rw [show n + 1 = stageStart b + 0 * P b + q * b + 1 by omega,
      letterCode_list hb0 hP1 hqlt' (by omega), show b - 1 - 1 = b - 2 by omega, hq,
      Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt hL]
  have s0 : stage n = b := stage_list hb0 hP1 hqlt' hb0
  have s1 : stage (n + 1) = b := by
    rw [show n + 1 = stageStart b + 0 * P b + q * b + 1 by omega]
    exact stage_list hb0 hP1 hqlt' (by omega)
  have nt0 : ¬ hasThree n := by simp only [hasThree, cOf, c0, Nat.zero_div]; omega
  have nt1 : ¬ hasThree (n + 1) := by
    simp only [hasThree, cOf, c1, s1]
    rw [Nat.div_eq_of_lt hL4]
    omega
  have u0 : uOf n 0 = 0 := by simp [uOf, c0]
  have u1 : uOf (n + 1) 0 = b - 1 := by
    simp only [uOf, c1, s1, Fin.val_zero, Nat.sub_zero]
    rw [Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt (by omega)]
  have bp : ∀ m, ¬ hasThree m → blockPts m = {pos m 0} := by
    intro m hm
    ext x; simp only [mem_blockPts, present, hm, or_false, mem_singleton]
    constructor
    · rintro ⟨s, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨0, rfl, rfl⟩
  have cn : cnt n = 1 := by rw [cnt_eq]; simp [nt0]
  have bi0 : blockOf (K n) = n := blockOf_eq le_rfl (by rw [K_succ]; omega)
  have bi1 : blockOf (K n + 1) = n + 1 := blockOf_eq (by rw [K_succ, cn]) (by
    rw [K_succ, K_succ, cn]; have := cnt_pos (n + 1); omega)
  refine ⟨K n, ?_, ?_⟩
  · have := le_K n; omega
  · have m0 := seq_mem (K n); rw [bi0, bp n nt0, mem_singleton] at m0
    have m1 := seq_mem (K n + 1); rw [bi1, bp (n + 1) nt1, mem_singleton] at m1
    rw [m0, m1]
    unfold pos
    simp only [↓reduceIte, Fin.val_zero, u0, u1, s0, s1]
    have hbr : (b : ℝ) ≠ 0 := by positivity
    have : ((b - 1 : ℕ) : ℝ) = b - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; push_cast
    field_simp
    ring

lemma seq_limsup_gap : limsup (fun i => seq (i + 1) - seq i) atTop = 3 := by
  apply le_antisymm
  · apply limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (x := 0) (fun i => by
        have := seq_lt_succ i; linarith)
    · exact Eventually.of_forall (fun i => (seq_gap_lt i).le)
  · apply le_of_forall_pos_lt_add
    intro ε hε
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun i => seq (i + 1) - seq i) :=
      isBoundedUnder_of ⟨3, fun i => (seq_gap_lt i).le⟩
    have : 3 - ε / 2 ≤ limsup (fun i => seq (i + 1) - seq i) atTop := by
      apply le_limsup_of_frequently_le _ hb
      rw [frequently_atTop]
      intro N
      obtain ⟨B, hB⟩ := exists_nat_gt (2 / ε)
      obtain ⟨i, hi, he⟩ := exists_gap (N + B + 2) (by omega)
      refine ⟨i, ?_, ?_⟩
      · have := le_stageStart_succ (N + B + 1)
        rw [show N + B + 1 + 1 = N + B + 2 by omega] at this
        omega
      · rw [he]
        have hpos : (0 : ℝ) < (N + B + 2 : ℕ) := by positivity
        have : 1 / ((N + B + 2 : ℕ) : ℝ) ≤ ε / 2 := by
          rw [div_le_iff₀ hpos]
          have : (B : ℝ) ≤ (N + B + 2 : ℕ) := by push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
          rw [div_lt_iff₀ hε] at hB
          nlinarith
        linarith
    linarith


/-! ## Decoded letters and generic counting -/

/-- A decoded letter of `A_b`: `(c - 1, (u₁, u₂, u₃, u₄))`. -/
abbrev Letter (b : ℕ) := Fin 3 × (Fin 4 → Fin b)

/-- Decoding of letter codes (base `b` digits, first coordinate most significant). -/
def dec (b : ℕ) : Fin (M b) ≃ Letter b :=
  (finProdFinEquiv (m := 3) (n := b ^ 4)).symm.trans
    (Equiv.prodCongr (Equiv.refl _)
      (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr Fin.revPerm (Equiv.refl _))))

lemma dec_fst (b : ℕ) (x : Fin (M b)) : ((dec b x).1 : ℕ) = x / b ^ 4 := by
  have : ∀ y : Fin (3 * b ^ 4), ((finProdFinEquiv.symm y).1 : ℕ) = y / b ^ 4 := fun y => by
    rw [finProdFinEquiv_symm_apply, Fin.coe_divNat]
  exact this x

lemma dec_snd (b : ℕ) (x : Fin (M b)) (s : Fin 4) :
    ((dec b x).2 s : ℕ) = x / b ^ (3 - (s : ℕ)) % b := by
  have key : ∀ y : Fin (3 * b ^ 4),
      ((finFunctionFinEquiv.symm (finProdFinEquiv.symm y).2 (Fin.rev s) : Fin b) : ℕ) =
        y / b ^ (3 - (s : ℕ)) % b := fun y => by
    rw [finFunctionFinEquiv_symm_apply_val, finProdFinEquiv_symm_apply, Fin.coe_modNat,
      Fin.val_rev]
    have h3 : 4 - ((s : ℕ) + 1) = 3 - (s : ℕ) := by omega
    rw [h3]
    have : b ^ 4 = b ^ (3 - (s : ℕ)) * b ^ ((s : ℕ) + 1) := by
      rw [← pow_add]; congr 1; omega
    have gen : ∀ z : ℕ, z % b ^ 4 / b ^ (3 - (s : ℕ)) % b = z / b ^ (3 - (s : ℕ)) % b := by
      intro z
      rw [this, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))]
    exact gen y
  exact key x

lemma card_fiber {ι κ β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype β]
    [DecidableEq β] (e : κ → ι) (he : Function.Injective e) (v : κ → β) :
    (univ.filter (fun w : ι → β => ∀ k, w (e k) = v k)).card =
      Fintype.card β ^ (Fintype.card ι - Fintype.card κ) := by
  classical
  let S : ∀ _ : ι, Finset β := fun j => univ.filter (fun y => ∀ k, e k = j → y = v k)
  have hS : univ.filter (fun w : ι → β => ∀ k, w (e k) = v k) = Fintype.piFinset S := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · rintro hw j k rfl; exact hw k
    · intro hw k; exact hw (e k) k rfl
  rw [hS, Fintype.card_piFinset]
  have : ∀ j, (S j).card = if ∃ k, e k = j then 1 else Fintype.card β := by
    intro j
    split_ifs with h
    · obtain ⟨k0, rfl⟩ := h
      have : S (e k0) = {v k0} := by
        ext y
        simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hy; exact hy k0 rfl
        · rintro rfl k hk; rw [he hk]
      rw [this, card_singleton]
    · have : S j = univ := by
        ext y; simp only [S, mem_filter, mem_univ, true_and, iff_true]
        intro k hk; exact absurd ⟨k, hk⟩ h
      rw [this, card_univ]
  simp_rw [this]
  rw [Finset.prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have h1 : (univ.filter (fun j => ∃ k, e k = j)) = univ.image e := by ext j; simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun j => ∃ k, e k = j)
  rw [h1, card_image_of_injective _ he, card_univ, card_univ] at h2
  omega

lemma sum_comp_inj {ι κ β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype β] [DecidableEq β] (e : κ → ι) (he : Function.Injective e) (H : (κ → β) → ℝ) :
    ∑ w : ι → β, H (fun k => w (e k)) =
      (Fintype.card β : ℝ) ^ (Fintype.card ι - Fintype.card κ) * ∑ v, H v := by
  rw [← Finset.sum_fiberwise (univ : Finset (ι → β)) (fun w k => w (e k)), mul_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [sum_congr rfl (g := fun _ => H v) (fun w hw => by rw [(mem_filter.1 hw).2]), sum_const,
    nsmul_eq_mul]
  congr 1
  rw [show (univ.filter fun w : ι → β => (fun k => w (e k)) = v) =
    univ.filter (fun w => ∀ k, w (e k) = v k) from by ext w; simp [funext_iff],
    card_fiber e he v]
  push_cast; rfl

lemma sum_range_mul_split (g : ℕ → ℝ) (L b : ℕ) :
    ∑ w ∈ range (L * b), g w = ∑ q ∈ range L, ∑ p ∈ range b, g (q * b + p) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma word_avg {b D p : ℕ} (hb : 0 < b) (hp1 : D ≤ p) (hp2 : p + D < b)
    (G : (Fin (2 * D + 1) → Fin (M b)) → ℝ) :
    ∑ q ∈ range (M b ^ b),
        G (fun i => ⟨q / M b ^ (b - 1 - (p - D + i)) % M b, Nat.mod_lt _ (M_pos hb)⟩) =
      (M b : ℝ) ^ (b - (2 * D + 1)) * ∑ t, G t := by
  let e : Fin (2 * D + 1) → Fin b := fun i => ⟨b - 1 - (p - D + i), by omega⟩
  have he : Function.Injective e := by
    intro i j h
    simp only [e, Fin.mk.injEq] at h
    ext; have := i.isLt; have := j.isLt; omega
  have := sum_comp_inj e he G
  simp only [Fintype.card_fin] at this
  rw [← this, Finset.sum_range (fun q => G _), ← (finFunctionFinEquiv).sum_comp]
  refine sum_congr rfl (fun w _ => ?_)
  congr 1; funext i; ext
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv w) (e i)
  rw [Equiv.symm_apply_apply] at this
  rw [this]

/-! ## Block averages along the word lists -/

/-- At list positions whose window of `D` blocks on each side stays inside one word,
`a` is bounded above by the window functional `F`. -/
def WindowBound (a : ℕ → ℝ) (D : ℕ) (F : ∀ b, (Fin (2 * D + 1) → Letter b) → ℝ) : Prop :=
  ∀ b l q p (hb : 0 < b), l < P (b + 1) → q < M b ^ b → D ≤ p → p + D < b →
    a (stageStart b + l * P b + q * b + p) ≤
      F b (fun i => dec b ⟨q / M b ^ (b - 1 - (p - D + i)) % M b, Nat.mod_lt _ (M_pos hb)⟩)

/-- Average of a window functional over independent uniform letters. -/
noncomputable def Ewin (D b : ℕ) (F : (Fin (2 * D + 1) → Letter b) → ℝ) : ℝ :=
  (∑ t, F t) / (M b : ℝ) ^ (2 * D + 1)

lemma card_letters (D b : ℕ) : Fintype.card (Fin (2 * D + 1) → Letter b) = M b ^ (2 * D + 1) := by
  simp [M]

lemma list_sum_le (a : ℕ → ℝ) (C : ℝ) (D : ℕ) (F : ∀ b, (Fin (2 * D + 1) → Letter b) → ℝ)
    (hC : 0 ≤ C) (haC : ∀ n, a n ≤ C) (hW : WindowBound a D F)
    {b l : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hD : 2 * D + 1 ≤ b) (Lb : ℝ)
    (hE : Ewin D b (F b) ≤ Lb) :
    ∑ r ∈ range (P b), a (stageStart b + l * P b + r) ≤
      (M b : ℝ) ^ b * (Lb * b + (C + |Lb|) * (2 * D)) := by
  have hM : (0 : ℝ) < M b := by exact_mod_cast M_pos hb
  rw [show range (P b) = range (M b ^ b * b) by unfold P; rw [Nat.mul_comm], sum_range_mul_split,
    sum_comm]
  set X := (M b : ℝ) ^ b * (C + |Lb|)
  have hX : 0 ≤ X := by positivity
  have hgood : ∀ p ∈ range b, ∑ q ∈ range (M b ^ b), a (stageStart b + l * P b + (q * b + p)) ≤
      (M b : ℝ) ^ b * Lb + (if D ≤ p ∧ p + D < b then 0 else X) := by
    intro p hp
    have hp' : p < b := mem_range.1 hp
    split_ifs with h
    · calc _ ≤ ∑ q ∈ range (M b ^ b), F b (fun i => dec b
              ⟨q / M b ^ (b - 1 - (p - D + i)) % M b, Nat.mod_lt _ (M_pos hb)⟩) := by
            apply sum_le_sum; intro q hq
            rw [← add_assoc]; exact hW b l q p hb hl (mem_range.1 hq) h.1 h.2
        _ = (M b : ℝ) ^ (b - (2 * D + 1)) *
              ∑ t : Fin (2 * D + 1) → Fin (M b), F b (fun i => dec b (t i)) :=
            word_avg hb h.1 h.2 (fun t : Fin (2 * D + 1) → Fin (M b) => F b (fun i => dec b (t i)))
        _ = (M b : ℝ) ^ (b - (2 * D + 1)) * ∑ t, F b t := by
            congr 1
            exact (Equiv.arrowCongr (Equiv.refl _) (dec b)).sum_comp (F b)
        _ = (M b : ℝ) ^ b * Ewin D b (F b) := by
            unfold Ewin
            rw [mul_div_assoc', eq_div_iff (by positivity),
              show (M b : ℝ) ^ b = (M b : ℝ) ^ (b - (2 * D + 1)) * (M b : ℝ) ^ (2 * D + 1) from by
                rw [← pow_add, Nat.sub_add_cancel hD]]
            ring
        _ ≤ (M b : ℝ) ^ b * Lb + 0 := by
            rw [add_zero]; exact mul_le_mul_of_nonneg_left hE (by positivity)
    · calc _ ≤ ∑ q ∈ range (M b ^ b), C := sum_le_sum (fun q _ => haC _)
        _ = (M b : ℝ) ^ b * C := by simp
        _ ≤ (M b : ℝ) ^ b * Lb + X := by
            simp only [X]
            have : C ≤ Lb + (C + |Lb|) := by linarith [neg_abs_le Lb]
            nlinarith [pow_pos hM b]
  calc _ ≤ ∑ p ∈ range b, ((M b : ℝ) ^ b * Lb + (if D ≤ p ∧ p + D < b then 0 else X)) :=
        sum_le_sum hgood
    _ = (M b : ℝ) ^ b * Lb * b + X * ((range b).filter (fun p => ¬ (D ≤ p ∧ p + D < b))).card := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite, sum_const_zero,
          zero_add, sum_const, nsmul_eq_mul]; ring
    _ ≤ (M b : ℝ) ^ b * Lb * b + X * (2 * D) := by
        have hcard : ((range b).filter (fun p => ¬ (D ≤ p ∧ p + D < b))).card ≤ 2 * D := by
          have hsub : (range b).filter (fun p => ¬ (D ≤ p ∧ p + D < b)) ⊆
              range D ∪ Ico (b - D) b := by
            intro p hp
            simp only [mem_filter, mem_range] at hp
            simp only [mem_union, mem_range, mem_Ico]
            omega
          calc _ ≤ (range D ∪ Ico (b - D) b).card := card_le_card hsub
            _ ≤ (range D).card + (Ico (b - D) b).card := card_union_le _ _
            _ = 2 * D := by simp; omega
        have : (((range b).filter (fun p => ¬ (D ≤ p ∧ p + D < b))).card : ℝ) ≤ 2 * D := by
          exact_mod_cast hcard
        nlinarith
    _ = _ := by simp only [X]; ring

lemma stage_ge {B m : ℕ} (h : stageStart (B + 1) ≤ m) : B + 1 ≤ stage m := by
  by_contra h'
  have := stageStart_mono (show stage m + 1 ≤ B + 1 by omega)
  have := lt_stageStart_stage m
  omega

lemma P_mul_le (m : ℕ) : P (stage m - 1) * P (stage m) ≤ m := by
  have h1 := stageStart_stage_le m
  have h2 : stageStart (stage m) = stageStart (stage m - 1) + P (stage m) * P (stage m - 1) := by
    have := stage_pos m
    conv_lhs => rw [show stage m = (stage m - 1) + 1 by omega]
    rw [stageStart, show stage m - 1 + 1 = stage m by omega]
  rw [h2] at h1
  nlinarith

lemma le_P (k : ℕ) : k ≤ P k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · unfold P; have := Nat.one_le_pow k (M k) (M_pos h); nlinarith

theorem block_avg_upper (a : ℕ → ℝ) (C L : ℝ) (D : ℕ)
    (F : ∀ b, (Fin (2 * D + 1) → Letter b) → ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C) (hW : WindowBound a D F)
    (hE : ∀ ε > 0, ∀ᶠ b in atTop, Ewin D b (F b) ≤ L + ε) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∑ n ∈ range m, a n ≤ (L + ε) * m := by
  intro ε hε
  have hC : 0 ≤ C := (ha0 0).trans (haC 0)
  set ε' := ε / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨b1, hb1⟩ := eventually_atTop.1 (hE (ε' / 2) (by positivity))
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * D * (C + |L| + ε') / ε')
  set b0 := b1 + 2 * D + N0 + 1 with hb0
  have hlist : ∀ b, b0 ≤ b → ∀ l < P (b + 1),
      ∑ r ∈ range (P b), a (stageStart b + l * P b + r) ≤ (L + ε') * P b := by
    intro b hb l hl
    have hbpos : 0 < b := by omega
    have h := list_sum_le a C D F hC haC hW hbpos hl (by omega) (L + ε' / 2) (hb1 b (by omega))
    have hbr : (N0 : ℝ) < b := by exact_mod_cast (show N0 < b by omega)
    have habs : |L + ε' / 2| ≤ |L| + ε' / 2 := by
      calc _ ≤ |L| + |ε' / 2| := abs_add_le _ _
        _ = _ := by rw [abs_of_pos (show (0 : ℝ) < ε' / 2 by positivity)]
    have hkey : (C + |L + ε' / 2|) * (2 * D) ≤ ε' / 2 * b := by
      rw [div_lt_iff₀ hε'0] at hN0
      have : (C + |L + ε' / 2|) * (2 * D) ≤ (C + |L| + ε') * (2 * D) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      nlinarith
    have hP : (P b : ℝ) = (M b : ℝ) ^ b * b := by unfold P; push_cast; ring
    rw [hP]
    have hM : (0 : ℝ) ≤ (M b : ℝ) ^ b := by positivity
    calc _ ≤ _ := h
      _ ≤ (M b : ℝ) ^ b * ((L + ε' / 2) * b + ε' / 2 * b) := by
          apply mul_le_mul_of_nonneg_left _ hM; linarith
      _ = _ := by ring
  set f : ℕ → ℝ := fun m => ∑ n ∈ range m, a n - (L + ε') * m with hf
  have fstep : ∀ m k, f (m + k) = f m + (∑ r ∈ range k, a (m + r) - (L + ε') * k) := by
    intro m k; simp only [hf, sum_range_add]; push_cast; ring
  have f_list : ∀ b, b0 ≤ b → ∀ l ≤ P (b + 1), f (stageStart b + l * P b) ≤ f (stageStart b) := by
    intro b hb l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      rw [show stageStart b + (l + 1) * P b = (stageStart b + l * P b) + P b by ring, fstep]
      have := hlist b hb l (by omega)
      linarith [ih (by omega)]
  have f_stage : ∀ b, b0 ≤ b → f (stageStart b) ≤ f (stageStart b0) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      have := f_list b hb (P (b + 1)) le_rfl
      rw [show stageStart b + P (b + 1) * P b = stageStart (b + 1) by rfl] at this
      linarith
  set C2 := C + |L + ε'|
  have hC2 : 0 ≤ C2 := by have := abs_nonneg (L + ε'); simp only [C2]; linarith
  have f_bound : ∀ m, stageStart (b0 + 1) ≤ m → f m ≤ f (stageStart b0) + C2 * P (stage m) := by
    intro m hm
    set b := stage m
    have hb : b0 + 1 ≤ b := stage_ge hm
    have hbpos : 0 < b := by omega
    have hPb := P_pos hbpos
    set l := (m - stageStart b) / P b
    set r := (m - stageStart b) % P b
    have hm' : m = stageStart b + l * P b + r := by
      have h0 : l * P b + r = m - stageStart b := Nat.div_add_mod' _ _
      have : stageStart b ≤ m := stageStart_stage_le m
      omega
    have hr : r < P b := Nat.mod_lt _ hPb
    have hl : l ≤ P (b + 1) := by
      have h1 : m < stageStart (b + 1) := lt_stageStart_stage m
      have h2 : m - stageStart b < P (b + 1) * P b := by
        show m - stageStart b < P (b + 1) * P b
        have : stageStart (b + 1) = stageStart b + P (b + 1) * P b := rfl
        omega
      exact (Nat.div_lt_iff_lt_mul hPb).2 h2 |>.le
    rw [hm', fstep]
    have h1 := f_list b (by omega) l hl
    have h2 := f_stage b (by omega)
    have h3 : ∑ k ∈ range r, a (stageStart b + l * P b + k) ≤ C * r := by
      calc _ ≤ ∑ k ∈ range r, C := sum_le_sum (fun k _ => haC _)
        _ = C * r := by simp; ring
    have h4 : -((L + ε') * r) ≤ |L + ε'| * r := by
      have := neg_abs_le (L + ε')
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have h5 : (r : ℝ) ≤ P b := by exact_mod_cast hr.le
    have : C2 * r ≤ C2 * P b := mul_le_mul_of_nonneg_left h5 hC2
    simp only [C2] at this ⊢
    linarith
  set K0 := f (stageStart b0)
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * C2 / ε' + b0 + 1)
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * |K0| / ε')
  rw [eventually_atTop]
  refine ⟨stageStart (B + 1) + N1, fun m hm => ?_⟩
  have hmB : stageStart (B + 1) ≤ m := by omega
  have hsB := stage_ge hmB
  have hb0' : stageStart (b0 + 1) ≤ m := le_trans (stageStart_mono (by
    have : (b0 : ℝ) + 1 < B := by linarith [show 0 ≤ 2 * C2 / ε' by positivity]
    have : b0 + 1 < B := by exact_mod_cast this
    omega)) hmB
  have hfm := f_bound m hb0'
  have hmr : (N1 : ℝ) ≤ m := by exact_mod_cast (show N1 ≤ m by omega)
  -- C2 * P b ≤ ε'/2 * m
  have hPm : (P (stage m - 1) : ℝ) * P (stage m) ≤ m := by exact_mod_cast P_mul_le m
  have hPB : (B : ℝ) ≤ P (stage m - 1) := by
    have := le_P (stage m - 1)
    exact_mod_cast (show B ≤ P (stage m - 1) by omega)
  have hB0 : 2 * C2 / ε' < B := by linarith [show (0 : ℝ) ≤ b0 by positivity]
  have hBpos : (0 : ℝ) < B := lt_of_le_of_lt (by positivity) hB0
  have hT1 : C2 * P (stage m) ≤ ε' / 2 * m := by
    rw [div_lt_iff₀ hε'0] at hB0
    have hPs : (0 : ℝ) ≤ P (stage m) := by positivity
    have e1 : C2 * P (stage m) ≤ (B * ε' / 2) * P (stage m) :=
      mul_le_mul_of_nonneg_right (by linarith) hPs
    have e2 : (B * ε' / 2) * P (stage m) ≤ (P (stage m - 1) * ε' / 2) * P (stage m) := by
      apply mul_le_mul_of_nonneg_right _ hPs
      have := mul_le_mul_of_nonneg_right hPB hε'0.le
      linarith
    have e3 : (P (stage m - 1) * ε' / 2) * P (stage m) ≤ ε' / 2 * m := by
      have := mul_le_mul_of_nonneg_left hPm (show 0 ≤ ε' / 2 by positivity)
      linarith
    linarith
  have hT2 : K0 ≤ ε' / 2 * m := by
    rw [div_lt_iff₀ hε'0] at hN1
    nlinarith [le_abs_self K0]
  have : f m ≤ ε' * m := by linarith
  simp only [hf] at this
  have : ε = 2 * ε' := by rw [hε']; ring
  rw [this]; linarith

theorem block_avg_lower (a : ℕ → ℝ) (C L : ℝ) (D : ℕ)
    (F : ∀ b, (Fin (2 * D + 1) → Letter b) → ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C)
    (hW : ∀ b l q p (hb : 0 < b), l < P (b + 1) → q < M b ^ b → D ≤ p → p + D < b →
      F b (fun i => dec b ⟨q / M b ^ (b - 1 - (p - D + i)) % M b, Nat.mod_lt _ (M_pos hb)⟩) ≤
        a (stageStart b + l * P b + q * b + p))
    (hE : ∀ ε > 0, ∀ᶠ b in atTop, L - ε ≤ Ewin D b (F b)) :
    ∀ ε > 0, ∀ᶠ m in atTop, (L - ε) * m ≤ ∑ n ∈ range m, a n := by
  have hC : 0 ≤ C := (ha0 0).trans (haC 0)
  have h := block_avg_upper (fun n => C - a n) C (C - L) D (fun b t => C - F b t)
    (fun n => by linarith [haC n]) (fun n => by linarith [ha0 n])
    (fun b l q p hb hl hq hp1 hp2 => by linarith [hW b l q p hb hl hq hp1 hp2])
    (by
      intro ε hε
      filter_upwards [hE ε hε, eventually_gt_atTop 0] with b hb hb0
      have hM : (0 : ℝ) < (M b : ℝ) ^ (2 * D + 1) := by
        have := M_pos hb0; positivity
      have : Ewin D b (fun t => C - F b t) = C - Ewin D b (F b) := by
        unfold Ewin
        rw [sum_sub_distrib, sum_const, card_univ, card_letters, nsmul_eq_mul]
        push_cast
        field_simp
      rw [this]; linarith)
  intro ε hε
  filter_upwards [h ε hε] with m hm
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hm
  nlinarith

lemma tendsto_of_bounds (A : ℕ → ℝ) (L : ℝ)
    (hu : ∀ ε > 0, ∀ᶠ m in atTop, A m ≤ (L + ε) * m)
    (hl : ∀ ε > 0, ∀ᶠ m in atTop, (L - ε) * m ≤ A m) :
    Tendsto (fun m : ℕ => A m / m) atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a' ha'
    filter_upwards [hl ((L - a') / 2) (by linarith), eventually_gt_atTop 0] with m hm hm0
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [lt_div_iff₀ this]; nlinarith
  · intro a' ha'
    filter_upwards [hu ((a' - L) / 2) (by linarith), eventually_gt_atTop 0] with m hm hm0
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [div_lt_iff₀ this]; nlinarith


/-! ## Letters at list positions, decoded -/

lemma code_lt {b : ℕ} (hb : 0 < b) (x : ℕ) : x % M b < M b := Nat.mod_lt _ (M_pos hb)

lemma cOf_list {b l q p : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b) (hp : p < b) :
    cOf (stageStart b + l * P b + q * b + p) =
      ((dec b ⟨q / M b ^ (b - 1 - p) % M b, code_lt hb _⟩).1 : ℕ) := by
  rw [dec_fst]; unfold cOf; rw [letterCode_list hb hl hq hp, stage_list hb hl hq hp]

lemma uOf_list {b l q p : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b) (hp : p < b)
    (s : Fin 4) :
    uOf (stageStart b + l * P b + q * b + p) s =
      ((dec b ⟨q / M b ^ (b - 1 - p) % M b, code_lt hb _⟩).2 s : ℕ) := by
  rw [dec_snd]; unfold uOf; rw [letterCode_list hb hl hq hp, stage_list hb hl hq hp]

/-! ## Mean spacing one -/

/-- Window functional for the number of points of a block. -/
noncomputable def Fcnt (b : ℕ) (t : Fin (2 * 0 + 1) → Letter b) : ℝ :=
  if (t 0).1 = 2 then 4 else 1

lemma Ewin_cnt {b : ℕ} (hb : 0 < b) : Ewin 0 b (Fcnt b) = 2 := by
  unfold Ewin
  have hs : ∑ t, Fcnt b t = ∑ x : Letter b, (if x.1 = 2 then (4 : ℝ) else 1) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Letter b)) _ _ (fun t => rfl)
  rw [hs, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.isValue, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  have hM : (M b : ℝ) = 3 * (b : ℝ) ^ 4 := by unfold M; push_cast; ring
  rw [hM]
  have : (0 : ℝ) < b := by exact_mod_cast hb
  norm_num
  field_simp
  ring

lemma cnt_window {b l q p : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b)
    (hp : p < b) :
    (cnt (stageStart b + l * P b + q * b + p) : ℝ) =
      Fcnt b (fun i => dec b ⟨q / M b ^ (b - 1 - (p - 0 + i)) % M b, code_lt hb _⟩) := by
  rw [cnt_eq]
  have hc := cOf_list hb hl hq hp
  simp only [Fcnt, Fin.val_zero, Nat.sub_zero, add_zero]
  by_cases h : hasThree (stageStart b + l * P b + q * b + p)
  · have h2 : (dec b ⟨q / M b ^ (b - 1 - p) % M b, code_lt hb _⟩).1 = 2 := by
      unfold hasThree at h; rw [hc] at h; exact Fin.ext h
    simp [h, h2]
  · have h2 : ¬ (dec b ⟨q / M b ^ (b - 1 - p) % M b, code_lt hb _⟩).1 = 2 := fun h' =>
      h (by unfold hasThree; rw [hc, h']; rfl)
    simp [h, h2]

lemma K_avg : Tendsto (fun m : ℕ => (K m : ℝ) / m) atTop (𝓝 2) := by
  have hK : ∀ m, (K m : ℝ) = ∑ n ∈ range m, (cnt n : ℝ) := by intro m; simp [K]
  simp_rw [hK]
  apply tendsto_of_bounds
  · apply block_avg_upper (fun n => (cnt n : ℝ)) 4 2 0 Fcnt
    · intro n; positivity
    · intro n; exact_mod_cast cnt_le n
    · intro b l q p hb hl hq _ hp2; exact le_of_eq (cnt_window hb hl hq (by omega))
    · intro ε hε
      filter_upwards [eventually_gt_atTop 0] with b hb
      rw [Ewin_cnt hb]; linarith
  · apply block_avg_lower (fun n => (cnt n : ℝ)) 4 2 0 Fcnt
    · intro n; positivity
    · intro n; exact_mod_cast cnt_le n
    · intro b l q p hb hl hq _ hp2; exact ge_of_eq (cnt_window hb hl hq (by omega))
    · intro ε hε
      filter_upwards [eventually_gt_atTop 0] with b hb
      rw [Ewin_cnt hb]; linarith

lemma blockOf_tendsto : Tendsto blockOf atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨K b, fun i hi => ?_⟩
  by_contra h; push Not at h
  have := K_strictMono.monotone (show blockOf i + 1 ≤ b by omega)
  have := lt_K_blockOf i
  omega

lemma seq_mean_spacing : Tendsto (fun N : ℕ => seq N / (N + 1)) atTop (𝓝 1) := by
  -- upper and lower bounds as functions of the block index
  have hup : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 2) / (K n + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (2 + 2 / (n : ℝ)) / ((K n : ℝ) / n + 1 / n)) atTop
        (𝓝 ((2 + 0) / (2 + 0))) := by
      apply Tendsto.div _ _ (by norm_num)
      · exact tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
      · exact K_avg.add (tendsto_const_div_atTop_nhds_zero_nat 1)
    norm_num at h1
    apply h1.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have hlo : Tendsto (fun n : ℕ => 2 * (n : ℝ) / K (n + 1)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => (K (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 2) :=
      K_avg.comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) / ((n : ℝ) + 1)) /
        ((K (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (2 * 1 / 2)) :=
      (h3.const_mul 2).div h2 (by norm_num)
    norm_num at h1
    apply h1.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have hK : (0 : ℝ) < K (n + 1) := by
      have := le_K (n + 1); have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      exact lt_of_lt_of_le this (by exact_mod_cast le_K (n + 1))
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hlo.comp blockOf_tendsto)
    (hup.comp blockOf_tendsto)
  · intro N
    simp only [Function.comp]
    have hb := seq_bounds N
    have h1 := lt_K_blockOf N
    have hN : (N : ℝ) + 1 ≤ K (blockOf N + 1) := by exact_mod_cast h1
    have hpos : (0 : ℝ) < N + 1 := by positivity
    have hn0 : (0 : ℝ) ≤ 2 * blockOf N := by positivity
    calc 2 * (blockOf N : ℝ) / K (blockOf N + 1) ≤ 2 * blockOf N / (N + 1) :=
          div_le_div_of_nonneg_left hn0 hpos hN
      _ ≤ seq N / (N + 1) := div_le_div_of_nonneg_right hb.1.le hpos.le
  · intro N
    simp only [Function.comp]
    have hb := seq_bounds N
    have h1 := K_blockOf_le N
    have hN : (K (blockOf N) : ℝ) + 1 ≤ N + 1 := by
      have : (K (blockOf N) : ℝ) ≤ N := by exact_mod_cast h1
      linarith
    have hpos : (0 : ℝ) < K (blockOf N) + 1 := by positivity
    have hn0 : (0 : ℝ) ≤ 2 * blockOf N + 2 := by positivity
    calc seq N / (N + 1) ≤ (2 * blockOf N + 2) / (N + 1) :=
          div_le_div_of_nonneg_right hb.2.le (by positivity)
      _ ≤ (2 * (blockOf N : ℝ) + 2) / (K (blockOf N) + 1) :=
          div_le_div_of_nonneg_left hn0 hpos hN


/-! ## The shift identity for the factorial-moment weights -/

/-- `cntKB3 p e`: ordered choices of distinct slots in three cells with oddness flags `p`
and coincidence pattern `e` (even cells have one slot, odd cells three). -/
def cntKB3 (p1 p2 p3 e12 e13 e23 : Bool) : ℕ :=
  (univ.filter (fun k : Fin 3 × Fin 3 × Fin 3 =>
    (p1 = true ∨ k.1 = 0) ∧ (p2 = true ∨ k.2.1 = 0) ∧ (p3 = true ∨ k.2.2 = 0) ∧
    (e12 = true → k.1 ≠ k.2.1) ∧ (e13 = true → k.1 ≠ k.2.2) ∧ (e23 = true → k.2.1 ≠ k.2.2))).card

/-- Number of distinct odd cells. -/
def mBB3 (p1 p2 p3 e12 e13 e23 : Bool) : ℕ :=
  (if p1 = true then 1 else 0) + (if p2 = true ∧ e12 = false then 1 else 0) +
    (if p3 = true ∧ e13 = false ∧ e23 = false then 1 else 0)

theorem key3 : ∀ p1 p2 p3 e12 e13 e23 : Bool,
    (e12 = true → p1 = p2) → (e13 = true → p1 = p3) → (e23 = true → p2 = p3) →
    (e12 = true → e13 = true → e23 = true) → (e12 = true → e23 = true → e13 = true) →
    (e13 = true → e23 = true → e12 = true) →
    cntKB3 p1 p2 p3 e12 e13 e23 * 3 ^ (3 - mBB3 p1 p2 p3 e12 e13 e23) +
      cntKB3 (!p1) (!p2) (!p3) e12 e13 e23 * 3 ^ (3 - mBB3 (!p1) (!p2) (!p3) e12 e13 e23)
        = 54 := by
  decide

lemma mBB3_le (p1 p2 p3 e12 e13 e23 : Bool) : mBB3 p1 p2 p3 e12 e13 e23 ≤ 3 := by
  unfold mBB3; split_ifs <;> omega

def cntKB2 (p1 p2 e12 : Bool) : ℕ :=
  (univ.filter (fun k : Fin 3 × Fin 3 =>
    (p1 = true ∨ k.1 = 0) ∧ (p2 = true ∨ k.2 = 0) ∧ (e12 = true → k.1 ≠ k.2))).card

def mBB2 (p1 p2 e12 : Bool) : ℕ :=
  (if p1 = true then 1 else 0) + (if p2 = true ∧ e12 = false then 1 else 0)

theorem key2 : ∀ p1 p2 e12 : Bool, (e12 = true → p1 = p2) →
    cntKB2 p1 p2 e12 * 3 ^ (2 - mBB2 p1 p2 e12) +
      cntKB2 (!p1) (!p2) e12 * 3 ^ (2 - mBB2 (!p1) (!p2) e12) = 18 := by
  decide

lemma mBB2_le (p1 p2 e12 : Bool) : mBB2 p1 p2 e12 ≤ 2 := by
  unfold mBB2; split_ifs <;> omega

/-- The weight `ρ₃(c₁,c₂,c₃)`: the density of ordered distinct triples of points in the
cells `c₁,c₂,c₃` under the reference law (one point in even cells; three points with
probability `1/3` in odd cells). -/
noncomputable def rho3 (c1 c2 c3 : ℤ) : ℝ :=
  (cntKB3 (decide (Odd c1)) (decide (Odd c2)) (decide (Odd c3)) (decide (c1 = c2))
    (decide (c1 = c3)) (decide (c2 = c3)) : ℝ) /
    3 ^ mBB3 (decide (Odd c1)) (decide (Odd c2)) (decide (Odd c3)) (decide (c1 = c2))
      (decide (c1 = c3)) (decide (c2 = c3))

noncomputable def rho2 (c1 c2 : ℤ) : ℝ :=
  (cntKB2 (decide (Odd c1)) (decide (Odd c2)) (decide (c1 = c2)) : ℝ) /
    3 ^ mBB2 (decide (Odd c1)) (decide (Odd c2)) (decide (c1 = c2))

lemma odd_add_one_iff (c : ℤ) : Odd (c + 1) ↔ ¬ Odd c := by
  rw [← Int.not_even_iff_odd, Int.even_add_one, not_not, Int.not_odd_iff_even]

/-- **The cancellation** `ρ₃(x) + ρ₃(x+1) = 2`. -/
lemma rho3_shift (c1 c2 c3 : ℤ) : rho3 c1 c2 c3 + rho3 (c1 + 1) (c2 + 1) (c3 + 1) = 2 := by
  unfold rho3
  have e1 : ∀ x y : ℤ, decide (x + 1 = y + 1) = decide (x = y) := by
    intro x y; simp
  have o1 : ∀ x : ℤ, decide (Odd (x + 1)) = !decide (Odd x) := by
    intro x; simp only [odd_add_one_iff, decide_not]
  simp only [e1, o1]
  set p1 := decide (Odd c1); set p2 := decide (Odd c2); set p3 := decide (Odd c3)
  set e12 := decide (c1 = c2); set e13 := decide (c1 = c3); set e23 := decide (c2 = c3)
  have h := key3 p1 p2 p3 e12 e13 e23
    (by intro h; simp only [e12, decide_eq_true_eq] at h; simp [p1, p2, h])
    (by intro h; simp only [e13, decide_eq_true_eq] at h; simp [p1, p3, h])
    (by intro h; simp only [e23, decide_eq_true_eq] at h; simp [p2, p3, h])
    (by intro h h'; simp only [e12, e13, e23, decide_eq_true_eq] at h h' ⊢; rw [← h, h'])
    (by intro h h'; simp only [e12, e13, e23, decide_eq_true_eq] at h h' ⊢; rw [h, h'])
    (by intro h h'; simp only [e12, e13, e23, decide_eq_true_eq] at h h' ⊢; rw [h, h'])
  have m1 := mBB3_le p1 p2 p3 e12 e13 e23
  have m2 := mBB3_le (!p1) (!p2) (!p3) e12 e13 e23
  set m := mBB3 p1 p2 p3 e12 e13 e23
  set m' := mBB3 (!p1) (!p2) (!p3) e12 e13 e23
  set x := cntKB3 p1 p2 p3 e12 e13 e23
  set y := cntKB3 (!p1) (!p2) (!p3) e12 e13 e23
  have hr : (x : ℝ) * 3 ^ (3 - m) + y * 3 ^ (3 - m') = 54 := by exact_mod_cast h
  have a1 : (3 : ℝ) ^ (3 - m) * 3 ^ m = 27 := by rw [← pow_add, Nat.sub_add_cancel m1]; norm_num
  have a2 : (3 : ℝ) ^ (3 - m') * 3 ^ m' = 27 := by rw [← pow_add, Nat.sub_add_cancel m2]; norm_num
  have p3m : (0 : ℝ) < 3 ^ m := by positivity
  have p3m' : (0 : ℝ) < 3 ^ m' := by positivity
  rw [div_add_div _ _ p3m.ne' p3m'.ne', div_eq_iff (by positivity)]
  have : (x : ℝ) * 3 ^ m' + y * 3 ^ m = 2 * (3 ^ m * 3 ^ m') := by
    have h27 : (x : ℝ) * 3 ^ (3 - m) * (3 ^ m * 3 ^ m') + y * 3 ^ (3 - m') * (3 ^ m * 3 ^ m')
        = 54 * (3 ^ m * 3 ^ m') := by rw [← add_mul, hr]
    have : (x : ℝ) * 3 ^ (3 - m) * (3 ^ m * 3 ^ m') = 27 * (x * 3 ^ m') := by
      rw [show (x : ℝ) * 3 ^ (3 - m) * (3 ^ m * 3 ^ m') = x * (3 ^ (3 - m) * 3 ^ m) * 3 ^ m' by
        ring, a1]; ring
    have h2 : (y : ℝ) * 3 ^ (3 - m') * (3 ^ m * 3 ^ m') = 27 * (y * 3 ^ m) := by
      rw [show (y : ℝ) * 3 ^ (3 - m') * (3 ^ m * 3 ^ m') = y * (3 ^ (3 - m') * 3 ^ m') * 3 ^ m by
        ring, a2]; ring
    linarith
  linarith

lemma rho2_shift (c1 c2 : ℤ) : rho2 c1 c2 + rho2 (c1 + 1) (c2 + 1) = 2 := by
  unfold rho2
  have e1 : ∀ x y : ℤ, decide (x + 1 = y + 1) = decide (x = y) := by
    intro x y; simp
  have o1 : ∀ x : ℤ, decide (Odd (x + 1)) = !decide (Odd x) := by
    intro x; simp only [odd_add_one_iff, decide_not]
  simp only [e1, o1]
  set p1 := decide (Odd c1); set p2 := decide (Odd c2)
  set e12 := decide (c1 = c2)
  have h := key2 p1 p2 e12
    (by intro h; simp only [e12, decide_eq_true_eq] at h; simp [p1, p2, h])
  have m1 := mBB2_le p1 p2 e12
  have m2 := mBB2_le (!p1) (!p2) e12
  set m := mBB2 p1 p2 e12
  set m' := mBB2 (!p1) (!p2) e12
  set x := cntKB2 p1 p2 e12
  set y := cntKB2 (!p1) (!p2) e12
  have hr : (x : ℝ) * 3 ^ (2 - m) + y * 3 ^ (2 - m') = 18 := by exact_mod_cast h
  have a1 : (3 : ℝ) ^ (2 - m) * 3 ^ m = 9 := by rw [← pow_add, Nat.sub_add_cancel m1]; norm_num
  have a2 : (3 : ℝ) ^ (2 - m') * 3 ^ m' = 9 := by rw [← pow_add, Nat.sub_add_cancel m2]; norm_num
  have p3m : (0 : ℝ) < 3 ^ m := by positivity
  have p3m' : (0 : ℝ) < 3 ^ m' := by positivity
  rw [div_add_div _ _ p3m.ne' p3m'.ne', div_eq_iff (by positivity)]
  have h27 : (x : ℝ) * 3 ^ (2 - m) * (3 ^ m * 3 ^ m') + y * 3 ^ (2 - m') * (3 ^ m * 3 ^ m')
      = 18 * (3 ^ m * 3 ^ m') := by rw [← add_mul, hr]
  have h1 : (x : ℝ) * 3 ^ (2 - m) * (3 ^ m * 3 ^ m') = 9 * (x * 3 ^ m') := by
    rw [show (x : ℝ) * 3 ^ (2 - m) * (3 ^ m * 3 ^ m') = x * (3 ^ (2 - m) * 3 ^ m) * 3 ^ m' by
      ring, a1]; ring
  have h2 : (y : ℝ) * 3 ^ (2 - m') * (3 ^ m * 3 ^ m') = 9 * (y * 3 ^ m) := by
    rw [show (y : ℝ) * 3 ^ (2 - m') * (3 ^ m * 3 ^ m') = y * (3 ^ (2 - m') * 3 ^ m') * 3 ^ m by
      ring, a2]; ring
  linarith


/-! ## Window slots and the window functionals -/

section Window

open Classical

variable {D b : ℕ}

/-- Cells of a window of `2D+1` blocks (cell `c` is the unit interval `[c, c+1)`). -/
abbrev Cell (D : ℕ) := Fin (2 * (2 * D + 1))
/-- A slot: a cell and an index `k`; even cells have the single slot `k = 0`, odd cells three. -/
abbrev Slot (D : ℕ) := Cell D × Fin 3

/-- The block of a cell. -/
def blk (c : Cell D) : Fin (2 * D + 1) := ⟨(c : ℕ) / 2, by omega⟩
/-- The letter coordinate (`u₁,…,u₄`) used by a slot. -/
def sIdx (σ : Slot D) : Fin 4 := if (σ.1 : ℕ) % 2 = 0 then 0 else σ.2.succ
def valid (σ : Slot D) : Prop := (σ.1 : ℕ) % 2 = 1 ∨ σ.2 = 0
/-- Occupation condition: odd cells need the letter to have `c = 3`. -/
def oddOK (lc : Fin (2 * D + 1) → Fin 3) (σ : Slot D) : Prop :=
  (σ.1 : ℕ) % 2 = 0 ∨ lc (blk σ.1) = 2
def uAt {b : ℕ} (u : Fin (2 * D + 1) → Fin 4 → Fin b) (σ : Slot D) : ℕ := u (blk σ.1) (sIdx σ)
/-- Discretized position (left end of the grid bin). -/
noncomputable def binpos {b : ℕ} (u : Fin (2 * D + 1) → Fin 4 → Fin b) (σ : Slot D) : ℝ :=
  ((σ.1 : ℕ) : ℝ) + (uAt u σ : ℝ) / b
/-- Exact position relative to the window. -/
noncomputable def relpos {b : ℕ} (u : Fin (2 * D + 1) → Fin 4 → Fin b) (σ : Slot D) : ℝ :=
  ((σ.1 : ℕ) : ℝ) + ((uAt u σ : ℝ) + ((sIdx σ : ℕ) + 1) / 5) / b

def cz (c : Cell D) : ℤ := ((c : ℕ) : ℤ)

def stat3 (σ1 σ2 σ3 : Slot D) : Prop :=
  (σ1.1 : ℕ) / 2 = D ∧ valid σ1 ∧ valid σ2 ∧ valid σ3 ∧ σ1 ≠ σ2 ∧ σ1 ≠ σ3 ∧ σ2 ≠ σ3

def stat2 (σ1 σ2 : Slot D) : Prop :=
  (σ1.1 : ℕ) / 2 = D ∧ valid σ1 ∧ valid σ2 ∧ σ1 ≠ σ2

noncomputable def F3gen (pos : Slot D → ℝ) (lc : Fin (2 * D + 1) → Fin 3) (J2 J3 : Set ℝ) : ℝ :=
  ∑ σ1 : Slot D, ∑ σ2 : Slot D, ∑ σ3 : Slot D,
    (if stat3 σ1 σ2 σ3 then 1 else 0) *
      ((if oddOK lc σ1 ∧ oddOK lc σ2 ∧ oddOK lc σ3 then 1 else 0) *
        (if pos σ2 - pos σ1 ∈ J2 ∧ pos σ3 - pos σ1 ∈ J3 then 1 else 0))

noncomputable def F2gen (pos : Slot D → ℝ) (lc : Fin (2 * D + 1) → Fin 3) (J : Set ℝ) : ℝ :=
  ∑ σ1 : Slot D, ∑ σ2 : Slot D,
    (if stat2 σ1 σ2 then 1 else 0) *
      ((if oddOK lc σ1 ∧ oddOK lc σ2 then 1 else 0) * (if pos σ2 - pos σ1 ∈ J then 1 else 0))

variable (D) in
noncomputable def F3bin (J2 J3 : Set ℝ) (b : ℕ) (t : Fin (2 * D + 1) → Letter b) : ℝ :=
  F3gen (binpos (fun i => (t i).2)) (fun i => (t i).1) J2 J3

variable (D) in
noncomputable def F3rel (J2 J3 : Set ℝ) (b : ℕ) (t : Fin (2 * D + 1) → Letter b) : ℝ :=
  F3gen (relpos (fun i => (t i).2)) (fun i => (t i).1) J2 J3

variable (D) in
noncomputable def F2bin (J : Set ℝ) (b : ℕ) (t : Fin (2 * D + 1) → Letter b) : ℝ :=
  F2gen (binpos (fun i => (t i).2)) (fun i => (t i).1) J

variable (D) in
noncomputable def F2rel (J : Set ℝ) (b : ℕ) (t : Fin (2 * D + 1) → Letter b) : ℝ :=
  F2gen (relpos (fun i => (t i).2)) (fun i => (t i).1) J

/-- Grid count for one difference coordinate. -/
noncomputable def Acnt (b : ℕ) (J : Set ℝ) (d : ℤ) (a : Fin b) : ℝ :=
  ∑ β : Fin b, if (d : ℝ) + (((β : ℕ) : ℝ) - ((a : ℕ) : ℝ)) / b ∈ J then 1 else 0

noncomputable def N3 (b : ℕ) (J2 J3 : Set ℝ) (d2 d3 : ℤ) : ℝ :=
  ∑ a : Fin b, Acnt b J2 d2 a * Acnt b J3 d3 a

noncomputable def N2 (b : ℕ) (J : Set ℝ) (d : ℤ) : ℝ := ∑ a : Fin b, Acnt b J d a

def mB3 (c1 c2 c3 : ℤ) : ℕ :=
  mBB3 (decide (Odd c1)) (decide (Odd c2)) (decide (Odd c3)) (decide (c1 = c2))
    (decide (c1 = c3)) (decide (c2 = c3))

def mB2 (c1 c2 : ℤ) : ℕ := mBB2 (decide (Odd c1)) (decide (Odd c2)) (decide (c1 = c2))

lemma odd_cz (c : Cell D) : Odd (cz c) ↔ (c : ℕ) % 2 = 1 := by
  unfold cz; rw [Int.odd_iff]; omega

lemma cz_eq (c c' : Cell D) : cz c = cz c' ↔ c = c' := by
  unfold cz; rw [Nat.cast_inj, Fin.val_inj]

lemma sum_letters {b : ℕ} (g : (Fin (2 * D + 1) → Letter b) → ℝ) :
    ∑ t, g t = ∑ lc : Fin (2 * D + 1) → Fin 3, ∑ u : Fin (2 * D + 1) → Fin 4 → Fin b,
      g (fun i => (lc i, u i)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ (fun t => rfl)

lemma card_odd3 {α : Type*} [DecidableEq α] (odd : α → Prop) [DecidablePred odd] (c1 c2 c3 : α) :
    (({c1, c2, c3} : Finset α).filter odd).card =
      (if odd c1 then 1 else 0) + (if odd c2 ∧ c1 ≠ c2 then 1 else 0) +
        (if odd c3 ∧ c1 ≠ c3 ∧ c2 ≠ c3 then 1 else 0) := by
  by_cases e12 : c1 = c2 <;> by_cases e13 : c1 = c3 <;> by_cases e23 : c2 = c3 <;>
  by_cases h1 : odd c1 <;> by_cases h2 : odd c2 <;> by_cases h3 : odd c3 <;>
  simp_all [Finset.filter_insert, Finset.filter_singleton]

lemma card_odd2 {α : Type*} [DecidableEq α] (odd : α → Prop) [DecidablePred odd] (c1 c2 : α) :
    (({c1, c2} : Finset α).filter odd).card =
      (if odd c1 then 1 else 0) + (if odd c2 ∧ c1 ≠ c2 then 1 else 0) := by
  by_cases e12 : c1 = c2 <;> by_cases h1 : odd c1 <;> by_cases h2 : odd c2 <;>
  simp_all [Finset.filter_insert, Finset.filter_singleton]

lemma mB3_eq (c1 c2 c3 : Cell D) :
    mB3 (cz c1) (cz c2) (cz c3) =
      (({c1, c2, c3} : Finset (Cell D)).filter (fun c : Cell D => (c : ℕ) % 2 = 1)).card := by
  rw [card_odd3]
  simp only [mB3, mBB3, decide_eq_true_eq, decide_eq_false_iff_not, odd_cz, cz_eq]

lemma mB2_eq (c1 c2 : Cell D) :
    mB2 (cz c1) (cz c2) =
      (({c1, c2} : Finset (Cell D)).filter (fun c : Cell D => (c : ℕ) % 2 = 1)).card := by
  rw [card_odd2]
  simp only [mB2, mBB2, decide_eq_true_eq, decide_eq_false_iff_not, odd_cz, cz_eq]

/-- Counting letter first coordinates compatible with a set `S` of occupied odd cells. -/
lemma odd_count_gen (S : Finset (Cell D)) (hS : ∀ c ∈ S, (c : ℕ) % 2 = 1) :
    (∑ lc : Fin (2 * D + 1) → Fin 3, if ∀ c ∈ S, lc (blk c) = 2 then (1 : ℝ) else 0) *
      3 ^ S.card = 3 ^ (2 * D + 1) := by
  set O := S.image blk
  have hinj : Set.InjOn blk (S : Set (Cell D)) := by
    intro c hc c' hc' h
    have h1 := hS c hc; have h2 := hS c' hc'
    simp only [blk, Fin.mk.injEq] at h
    ext; omega
  have hO : O.card = S.card := card_image_of_injOn hinj
  have hsum : (∑ lc : Fin (2 * D + 1) → Fin 3, if ∀ c ∈ S, lc (blk c) = 2 then (1 : ℝ) else 0) =
      ((univ.filter (fun lc : Fin (2 * D + 1) → Fin 3 =>
        ∀ k : O, lc (Subtype.val k) = (fun _ => (2 : Fin 3)) k)).card : ℝ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl (fun lc _ => ?_)
    congr 1
    apply propext
    constructor
    · rintro h ⟨j, hj⟩
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hj
      exact h c hc
    · intro h c hc
      exact h ⟨blk c, mem_image_of_mem _ hc⟩
  rw [hsum, card_fiber Subtype.val Subtype.val_injective, Fintype.card_coe, hO,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel]
  calc S.card = O.card := hO.symm
    _ ≤ (univ : Finset (Fin (2 * D + 1))).card := card_le_univ _
    _ = 2 * D + 1 := by simp

lemma odd_count3 (σ1 σ2 σ3 : Slot D) :
    (∑ lc : Fin (2 * D + 1) → Fin 3,
        if oddOK lc σ1 ∧ oddOK lc σ2 ∧ oddOK lc σ3 then (1 : ℝ) else 0) *
      3 ^ mB3 (cz σ1.1) (cz σ2.1) (cz σ3.1) = 3 ^ (2 * D + 1) := by
  rw [mB3_eq]
  rw [← odd_count_gen _ (fun c hc => (mem_filter.1 hc).2)]
  congr 1
  refine sum_congr rfl (fun lc _ => ?_)
  congr 1
  apply propext
  simp only [oddOK, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩ c ⟨hc, hodd⟩
    rcases hc with rfl | rfl | rfl
    · exact h1.resolve_left (by omega)
    · exact h2.resolve_left (by omega)
    · exact h3.resolve_left (by omega)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_cases hp : (σ1.1 : ℕ) % 2 = 0
      · exact Or.inl hp
      · exact Or.inr (h _ ⟨Or.inl rfl, by omega⟩)
    · by_cases hp : (σ2.1 : ℕ) % 2 = 0
      · exact Or.inl hp
      · exact Or.inr (h _ ⟨Or.inr (Or.inl rfl), by omega⟩)
    · by_cases hp : (σ3.1 : ℕ) % 2 = 0
      · exact Or.inl hp
      · exact Or.inr (h _ ⟨Or.inr (Or.inr rfl), by omega⟩)

lemma odd_count2 (σ1 σ2 : Slot D) :
    (∑ lc : Fin (2 * D + 1) → Fin 3, if oddOK lc σ1 ∧ oddOK lc σ2 then (1 : ℝ) else 0) *
      3 ^ mB2 (cz σ1.1) (cz σ2.1) = 3 ^ (2 * D + 1) := by
  rw [mB2_eq]
  rw [← odd_count_gen _ (fun c hc => (mem_filter.1 hc).2)]
  congr 1
  refine sum_congr rfl (fun lc _ => ?_)
  congr 1
  apply propext
  simp only [oddOK, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩ c ⟨hc, hodd⟩
    rcases hc with rfl | rfl
    · exact h1.resolve_left (by omega)
    · exact h2.resolve_left (by omega)
  · intro h
    refine ⟨?_, ?_⟩
    · by_cases hp : (σ1.1 : ℕ) % 2 = 0
      · exact Or.inl hp
      · exact Or.inr (h _ ⟨Or.inl rfl, by omega⟩)
    · by_cases hp : (σ2.1 : ℕ) % 2 = 0
      · exact Or.inl hp
      · exact Or.inr (h _ ⟨Or.inr rfl, by omega⟩)


/-- The letter coordinate of a slot. -/
def slot (σ : Slot D) : Fin (2 * D + 1) × Fin 4 := (blk σ.1, sIdx σ)

lemma slot_inj {σ σ' : Slot D} (h : valid σ) (h' : valid σ') (he : slot σ = slot σ') :
    σ = σ' := by
  obtain ⟨c, k⟩ := σ
  obtain ⟨c', k'⟩ := σ'
  simp only [slot, blk, sIdx, valid, Prod.mk.injEq, Fin.mk.injEq] at h h' he
  obtain ⟨h1, h2⟩ := he
  by_cases hc : (c : ℕ) % 2 = 0 <;> by_cases hc' : (c' : ℕ) % 2 = 0 <;>
    simp only [hc, hc', ↓reduceIte] at h2
  · have e1 : k = 0 := h.resolve_left (by omega)
    have e2 : k' = 0 := h'.resolve_left (by omega)
    have : c = c' := Fin.ext (by omega)
    rw [this, e1, e2]
  · exact absurd h2.symm (Fin.succ_ne_zero _)
  · exact absurd h2 (Fin.succ_ne_zero _)
  · have e1 := Fin.succ_injective _ h2
    have : c = c' := Fin.ext (by omega)
    rw [this, e1]

lemma binpos_sub {b : ℕ} (u : Fin (2 * D + 1) → Fin 4 → Fin b) (σ σ' : Slot D) :
    binpos u σ' - binpos u σ =
      ((cz σ'.1 - cz σ.1 : ℤ) : ℝ) + (((uAt u σ' : ℕ) : ℝ) - ((uAt u σ : ℕ) : ℝ)) / b := by
  unfold binpos cz; push_cast; ring

/-- `(Fin 3 → β) ≃ β × β × β`. -/
def fin3Equiv (β : Type*) : (Fin 3 → β) ≃ β × β × β where
  toFun v := (v 0, v 1, v 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

def fin2Equiv (β : Type*) : (Fin 2 → β) ≃ β × β where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

set_option linter.unusedSimpArgs false in
lemma bin_count3 {b : ℕ} (J2 J3 : Set ℝ) {σ1 σ2 σ3 : Slot D} (h : stat3 σ1 σ2 σ3) :
    (∑ u : Fin (2 * D + 1) → Fin 4 → Fin b,
        if binpos u σ2 - binpos u σ1 ∈ J2 ∧ binpos u σ3 - binpos u σ1 ∈ J3 then (1 : ℝ) else 0) *
      (b : ℝ) ^ 3 =
      (b : ℝ) ^ (4 * (2 * D + 1)) * N3 b J2 J3 (cz σ2.1 - cz σ1.1) (cz σ3.1 - cz σ1.1) := by
  obtain ⟨-, v1, v2, v3, n12, n13, n23⟩ := h
  set e : Fin 3 → Fin (2 * D + 1) × Fin 4 := ![slot σ1, slot σ2, slot σ3] with he_def
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hij ⊢ <;> first
      | exact absurd (slot_inj v1 v2 hij) n12
      | exact absurd (slot_inj v1 v3 hij) n13
      | exact absurd (slot_inj v2 v3 hij) n23
      | exact absurd (slot_inj v2 v1 hij).symm n12
      | exact absurd (slot_inj v3 v1 hij).symm n13
      | exact absurd (slot_inj v3 v2 hij).symm n23
  set d2 := cz σ2.1 - cz σ1.1
  set d3 := cz σ3.1 - cz σ1.1
  set H : (Fin 3 → Fin b) → ℝ := fun v =>
    if (d2 : ℝ) + (((v 1 : ℕ) : ℝ) - ((v 0 : ℕ) : ℝ)) / b ∈ J2 ∧
      (d3 : ℝ) + (((v 2 : ℕ) : ℝ) - ((v 0 : ℕ) : ℝ)) / b ∈ J3 then 1 else 0 with hH
  have step1 : (∑ u : Fin (2 * D + 1) → Fin 4 → Fin b,
        if binpos u σ2 - binpos u σ1 ∈ J2 ∧ binpos u σ3 - binpos u σ1 ∈ J3 then (1 : ℝ) else 0) =
      ∑ u' : Fin (2 * D + 1) × Fin 4 → Fin b, H (fun k => u' (e k)) := by
    rw [← (Equiv.curry _ _ _).sum_comp]
    refine sum_congr rfl (fun u' _ => ?_)
    simp only [binpos_sub]
    rfl
  have hNv : ∑ v, H v = N3 b J2 J3 d2 d3 := by
    rw [← (fin3Equiv (Fin b)).symm.sum_comp, Fintype.sum_prod_type, N3]
    refine sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, Acnt, Acnt, sum_mul_sum]
    refine sum_congr rfl (fun β _ => sum_congr rfl (fun γ _ => ?_))
    rw [ite_zero_mul_ite_zero, one_mul]
    rfl
  rw [step1, sum_comp_inj e he H, hNv]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [mul_comm ((b : ℝ) ^ ((2 * D + 1) * 4 - 3)), mul_assoc, ← pow_add,
    show (2 * D + 1) * 4 - 3 + 3 = 4 * (2 * D + 1) by omega]
  ring

set_option linter.unusedSimpArgs false in
lemma bin_count2 {b : ℕ} (J : Set ℝ) {σ1 σ2 : Slot D} (h : stat2 σ1 σ2) :
    (∑ u : Fin (2 * D + 1) → Fin 4 → Fin b,
        if binpos u σ2 - binpos u σ1 ∈ J then (1 : ℝ) else 0) * (b : ℝ) ^ 2 =
      (b : ℝ) ^ (4 * (2 * D + 1)) * N2 b J (cz σ2.1 - cz σ1.1) := by
  obtain ⟨-, v1, v2, n12⟩ := h
  set e : Fin 2 → Fin (2 * D + 1) × Fin 4 := ![slot σ1, slot σ2] with he_def
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at hij ⊢ <;> first
      | exact absurd (slot_inj v1 v2 hij) n12
      | exact absurd (slot_inj v2 v1 hij).symm n12
  set d2 := cz σ2.1 - cz σ1.1
  set H : (Fin 2 → Fin b) → ℝ := fun v =>
    if (d2 : ℝ) + (((v 1 : ℕ) : ℝ) - ((v 0 : ℕ) : ℝ)) / b ∈ J then 1 else 0 with hH
  have step1 : (∑ u : Fin (2 * D + 1) → Fin 4 → Fin b,
        if binpos u σ2 - binpos u σ1 ∈ J then (1 : ℝ) else 0) =
      ∑ u' : Fin (2 * D + 1) × Fin 4 → Fin b, H (fun k => u' (e k)) := by
    rw [← (Equiv.curry _ _ _).sum_comp]
    refine sum_congr rfl (fun u' _ => ?_)
    simp only [binpos_sub]
    rfl
  have hNv : ∑ v, H v = N2 b J d2 := by
    rw [← (fin2Equiv (Fin b)).symm.sum_comp, Fintype.sum_prod_type, N2]
    refine sum_congr rfl (fun a _ => ?_)
    rw [Acnt]
    refine sum_congr rfl (fun β _ => ?_)
    rfl
  rw [step1, sum_comp_inj e he H, hNv]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [mul_comm ((b : ℝ) ^ ((2 * D + 1) * 4 - 2)), mul_assoc, ← pow_add,
    show (2 * D + 1) * 4 - 2 + 2 = 4 * (2 * D + 1) by omega]
  ring

lemma M_pow (D b : ℕ) : (M b : ℝ) ^ (2 * D + 1) = 3 ^ (2 * D + 1) * (b : ℝ) ^ (4 * (2 * D + 1)) := by
  unfold M; push_cast; rw [mul_pow, ← pow_mul]

lemma sum_split {b : ℕ} (A : (Fin (2 * D + 1) → Fin 3) → ℝ)
    (B : (Fin (2 * D + 1) → Fin 4 → Fin b) → ℝ) :
    ∑ t : Fin (2 * D + 1) → Letter b, A (fun i => (t i).1) * B (fun i => (t i).2) =
      (∑ lc, A lc) * (∑ u, B u) := by
  rw [sum_letters, sum_mul_sum]

lemma Ewin_F3bin {b : ℕ} (hb : 0 < b) (J2 J3 : Set ℝ) :
    Ewin D b (F3bin D J2 J3 b) = ∑ σ1 : Slot D, ∑ σ2 : Slot D, ∑ σ3 : Slot D,
      (if stat3 σ1 σ2 σ3 then 1 else 0) *
        (N3 b J2 J3 (cz σ2.1 - cz σ1.1) (cz σ3.1 - cz σ1.1) / (b : ℝ) ^ 3 /
          3 ^ mB3 (cz σ1.1) (cz σ2.1) (cz σ3.1)) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  unfold Ewin F3bin F3gen
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun σ1 _ => ?_)
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun σ2 _ => ?_)
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun σ3 _ => ?_)
  rw [← mul_sum, mul_div_assoc]
  by_cases hs : stat3 σ1 σ2 σ3
  · simp only [hs, ↓reduceIte, one_mul]
    have hsplit := sum_split (b := b)
      (fun lc => if oddOK lc σ1 ∧ oddOK lc σ2 ∧ oddOK lc σ3 then (1 : ℝ) else 0)
      (fun u => if binpos u σ2 - binpos u σ1 ∈ J2 ∧ binpos u σ3 - binpos u σ1 ∈ J3
        then (1 : ℝ) else 0)
    rw [hsplit]
    have hO := odd_count3 σ1 σ2 σ3
    have hB := bin_count3 (b := b) J2 J3 hs
    rw [M_pow]
    set O := ∑ lc : Fin (2 * D + 1) → Fin 3,
        if oddOK lc σ1 ∧ oddOK lc σ2 ∧ oddOK lc σ3 then (1 : ℝ) else 0
    set B := ∑ u : Fin (2 * D + 1) → Fin 4 → Fin b,
        if binpos u σ2 - binpos u σ1 ∈ J2 ∧ binpos u σ3 - binpos u σ1 ∈ J3 then (1 : ℝ) else 0
    have h3 : (0 : ℝ) < 3 ^ mB3 (cz σ1.1) (cz σ2.1) (cz σ3.1) := by positivity
    have hb3 : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
    have hO' : O = 3 ^ (2 * D + 1) / 3 ^ mB3 (cz σ1.1) (cz σ2.1) (cz σ3.1) := by
      rw [eq_div_iff h3.ne']; exact hO
    have hB' : B = (b : ℝ) ^ (4 * (2 * D + 1)) *
        N3 b J2 J3 (cz σ2.1 - cz σ1.1) (cz σ3.1 - cz σ1.1) / (b : ℝ) ^ 3 := by
      rw [eq_div_iff hb3.ne']; exact hB
    rw [hO', hB']
    field_simp
  · simp [hs]

lemma Ewin_F2bin {b : ℕ} (hb : 0 < b) (J : Set ℝ) :
    Ewin D b (F2bin D J b) = ∑ σ1 : Slot D, ∑ σ2 : Slot D,
      (if stat2 σ1 σ2 then 1 else 0) *
        (N2 b J (cz σ2.1 - cz σ1.1) / (b : ℝ) ^ 2 / 3 ^ mB2 (cz σ1.1) (cz σ2.1)) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  unfold Ewin F2bin F2gen
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun σ1 _ => ?_)
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun σ2 _ => ?_)
  rw [← mul_sum, mul_div_assoc]
  by_cases hs : stat2 σ1 σ2
  · simp only [hs, ↓reduceIte, one_mul]
    have hsplit := sum_split (b := b)
      (fun lc => if oddOK lc σ1 ∧ oddOK lc σ2 then (1 : ℝ) else 0)
      (fun u => if binpos u σ2 - binpos u σ1 ∈ J then (1 : ℝ) else 0)
    rw [hsplit]
    have hO := odd_count2 σ1 σ2
    have hB := bin_count2 (b := b) J hs
    rw [M_pow]
    set O := ∑ lc : Fin (2 * D + 1) → Fin 3, if oddOK lc σ1 ∧ oddOK lc σ2 then (1 : ℝ) else 0
    set B := ∑ u : Fin (2 * D + 1) → Fin 4 → Fin b,
        if binpos u σ2 - binpos u σ1 ∈ J then (1 : ℝ) else 0
    have h3 : (0 : ℝ) < 3 ^ mB2 (cz σ1.1) (cz σ2.1) := by positivity
    have hb3 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    have hO' : O = 3 ^ (2 * D + 1) / 3 ^ mB2 (cz σ1.1) (cz σ2.1) := by
      rw [eq_div_iff h3.ne']; exact hO
    have hB' : B = (b : ℝ) ^ (4 * (2 * D + 1)) * N2 b J (cz σ2.1 - cz σ1.1) / (b : ℝ) ^ 2 := by
      rw [eq_div_iff hb3.ne']; exact hB
    rw [hO', hB']
    field_simp
  · simp [hs]


lemma inner3 (c1 c2 c3 : Cell D) :
    ∑ k1 : Fin 3, ∑ k2 : Fin 3, ∑ k3 : Fin 3,
      (if stat3 (c1, k1) (c2, k2) (c3, k3) then (1 : ℝ) else 0) =
    (if (c1 : ℕ) / 2 = D then 1 else 0) *
      (cntKB3 (decide (Odd (cz c1))) (decide (Odd (cz c2))) (decide (Odd (cz c3)))
        (decide (cz c1 = cz c2)) (decide (cz c1 = cz c3)) (decide (cz c2 = cz c3)) : ℝ) := by
  unfold cntKB3
  rw [card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl (fun k1 _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun k2 _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun k3 _ => ?_)
  by_cases h : (c1 : ℕ) / 2 = D
  · simp only [h, ↓reduceIte, one_mul, stat3, valid, true_and, decide_eq_true_eq, odd_cz, cz_eq,
      ne_eq, Prod.mk.injEq, not_and]
  · simp [stat3, h]

lemma inner2 (c1 c2 : Cell D) :
    ∑ k1 : Fin 3, ∑ k2 : Fin 3, (if stat2 (c1, k1) (c2, k2) then (1 : ℝ) else 0) =
    (if (c1 : ℕ) / 2 = D then 1 else 0) *
      (cntKB2 (decide (Odd (cz c1))) (decide (Odd (cz c2))) (decide (cz c1 = cz c2)) : ℝ) := by
  unfold cntKB2
  rw [card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl (fun k1 _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun k2 _ => ?_)
  by_cases h : (c1 : ℕ) / 2 = D
  · simp only [h, ↓reduceIte, one_mul, stat2, valid, true_and, decide_eq_true_eq, odd_cz, cz_eq,
      ne_eq, Prod.mk.injEq, not_and]
  · simp [stat2, h]

lemma group3 (Φ : ℤ → ℤ → ℤ → ℝ) :
    ∑ σ1 : Slot D, ∑ σ2 : Slot D, ∑ σ3 : Slot D, (if stat3 σ1 σ2 σ3 then 1 else 0) *
      (Φ (cz σ1.1) (cz σ2.1) (cz σ3.1) / 3 ^ mB3 (cz σ1.1) (cz σ2.1) (cz σ3.1)) =
    ∑ c1 : Cell D, (if (c1 : ℕ) / 2 = D then 1 else 0) * ∑ c2 : Cell D, ∑ c3 : Cell D,
      rho3 (cz c1) (cz c2) (cz c3) * Φ (cz c1) (cz c2) (cz c3) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl (fun c1 _ => ?_)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun c2 _ => ?_)
  rw [sum_congr rfl (fun k1 _ => sum_comm), sum_comm, mul_sum]
  refine sum_congr rfl (fun c3 _ => ?_)
  simp_rw [← sum_mul]
  rw [inner3]
  unfold rho3 mB3
  ring

lemma group2 (Φ : ℤ → ℤ → ℝ) :
    ∑ σ1 : Slot D, ∑ σ2 : Slot D, (if stat2 σ1 σ2 then 1 else 0) *
      (Φ (cz σ1.1) (cz σ2.1) / 3 ^ mB2 (cz σ1.1) (cz σ2.1)) =
    ∑ c1 : Cell D, (if (c1 : ℕ) / 2 = D then 1 else 0) * ∑ c2 : Cell D,
      rho2 (cz c1) (cz c2) * Φ (cz c1) (cz c2) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl (fun c1 _ => ?_)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun c2 _ => ?_)
  simp_rw [← sum_mul]
  rw [inner2]
  unfold rho2 mB2
  ring

lemma sum_anchor (Ψ : Cell D → ℝ) :
    ∑ c1 : Cell D, (if (c1 : ℕ) / 2 = D then 1 else 0) * Ψ c1 =
      Ψ ⟨2 * D, by omega⟩ + Ψ ⟨2 * D + 1, by omega⟩ := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have : (univ.filter (fun c1 : Cell D => (c1 : ℕ) / 2 = D)) =
      {⟨2 * D, by omega⟩, ⟨2 * D + 1, by omega⟩} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [this, sum_pair]
  intro h
  rw [Fin.ext_iff] at h
  simp at h

lemma reindex (hD : 1 ≤ D) (c1 : ℕ) (hc : c1 = 2 * D ∨ c1 = 2 * D + 1) (g : ℤ → ℝ)
    (hg : ∀ d : ℤ, (d < -(2 * D - 1 : ℤ) ∨ (2 * D - 1 : ℤ) < d) → g d = 0) :
    ∑ c : Cell D, g (cz c - c1) = ∑ ℓ ∈ range (4 * D - 1), g ((ℓ : ℤ) - (2 * D - 1)) := by
  show ∑ c : Cell D, g (((c : ℕ) : ℤ) - c1) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => g ((j : ℤ) - c1))]
  rcases hc with rfl | rfl
  · rw [show 2 * (2 * D + 1) = 1 + (4 * D - 1) + 2 by omega, sum_range_add, sum_range_add]
    have h1 : ∑ x ∈ range 1, g ((x : ℤ) - ((2 * D : ℕ) : ℤ)) = 0 :=
      sum_eq_zero (fun x hx => hg _ (Or.inl (by simp at hx; subst hx; push_cast; omega)))
    have h3 : ∑ x ∈ range 2, g (((1 + (4 * D - 1) + x : ℕ) : ℤ) - ((2 * D : ℕ) : ℤ)) = 0 :=
      sum_eq_zero (fun x hx => hg _ (Or.inr (by simp at hx; push_cast; omega)))
    rw [h1, h3, zero_add, add_zero]
    refine sum_congr rfl (fun ℓ hℓ => ?_)
    congr 1; push_cast; ring
  · rw [show 2 * (2 * D + 1) = 2 + (4 * D - 1) + 1 by omega, sum_range_add, sum_range_add]
    have h1 : ∑ x ∈ range 2, g ((x : ℤ) - ((2 * D + 1 : ℕ) : ℤ)) = 0 :=
      sum_eq_zero (fun x hx => hg _ (Or.inl (by simp at hx; push_cast; omega)))
    have h3 : ∑ x ∈ range 1, g (((2 + (4 * D - 1) + x : ℕ) : ℤ) - ((2 * D + 1 : ℕ) : ℤ)) = 0 :=
      sum_eq_zero (fun x hx => hg _ (Or.inr (by simp at hx; subst hx; push_cast; omega)))
    rw [h1, h3, zero_add, add_zero]
    refine sum_congr rfl (fun ℓ hℓ => ?_)
    congr 1; push_cast; ring

/-- Out-of-range differences. -/
def Far (D : ℕ) (d : ℤ) : Prop := d < -(2 * D - 1 : ℤ) ∨ (2 * D - 1 : ℤ) < d

lemma shift3 (hD : 1 ≤ D) (G : ℤ → ℤ → ℝ)
    (hG : ∀ d2 d3 : ℤ, (Far D d2 ∨ Far D d3) → G d2 d3 = 0) :
    ∑ c1 : Cell D, (if (c1 : ℕ) / 2 = D then 1 else 0) * ∑ c2 : Cell D, ∑ c3 : Cell D,
      rho3 (cz c1) (cz c2) (cz c3) * G (cz c2 - cz c1) (cz c3 - cz c1) =
    2 * ∑ ℓ2 ∈ range (4 * D - 1), ∑ ℓ3 ∈ range (4 * D - 1),
      G ((ℓ2 : ℤ) - (2 * D - 1)) ((ℓ3 : ℤ) - (2 * D - 1)) := by
  have key : ∀ c1 : ℕ, (c1 = 2 * D ∨ c1 = 2 * D + 1) → ∀ hc : c1 < 2 * (2 * D + 1),
      ∑ c2 : Cell D, ∑ c3 : Cell D, rho3 (cz (⟨c1, hc⟩ : Cell D)) (cz c2) (cz c3) *
        G (cz c2 - cz (⟨c1, hc⟩ : Cell D)) (cz c3 - cz (⟨c1, hc⟩ : Cell D)) =
      ∑ ℓ2 ∈ range (4 * D - 1), ∑ ℓ3 ∈ range (4 * D - 1),
        rho3 c1 (c1 + ((ℓ2 : ℤ) - (2 * D - 1))) (c1 + ((ℓ3 : ℤ) - (2 * D - 1))) *
          G ((ℓ2 : ℤ) - (2 * D - 1)) ((ℓ3 : ℤ) - (2 * D - 1)) := by
    intro c1 hc1 hc
    have hcz : cz (⟨c1, hc⟩ : Cell D) = (c1 : ℤ) := rfl
    simp only [hcz]
    have inner : ∀ c2 : Cell D, ∑ c3 : Cell D, rho3 c1 (cz c2) (cz c3) *
        G (cz c2 - c1) (cz c3 - c1) = ∑ ℓ3 ∈ range (4 * D - 1),
          rho3 c1 (c1 + (cz c2 - c1)) (c1 + ((ℓ3 : ℤ) - (2 * D - 1))) *
            G (cz c2 - c1) ((ℓ3 : ℤ) - (2 * D - 1)) := by
      intro c2
      rw [← reindex hD c1 hc1 (fun d3 => rho3 c1 (c1 + (cz c2 - c1)) (c1 + d3) *
        G (cz c2 - c1) d3) (fun d3 hd3 => by rw [hG _ _ (Or.inr hd3), mul_zero])]
      refine sum_congr rfl (fun c3 _ => ?_)
      simp only [add_sub_cancel]
    simp only [inner]
    exact reindex hD c1 hc1 (fun d2 => ∑ ℓ3 ∈ range (4 * D - 1),
          rho3 c1 (c1 + d2) (c1 + ((ℓ3 : ℤ) - (2 * D - 1))) *
            G d2 ((ℓ3 : ℤ) - (2 * D - 1)))
      (fun d2 hd2 => sum_eq_zero (fun ℓ3 _ => by rw [hG _ _ (Or.inl hd2), mul_zero]))
  rw [sum_anchor, key (2 * D) (Or.inl rfl), key (2 * D + 1) (Or.inr rfl), ← sum_add_distrib,
    mul_sum]
  refine sum_congr rfl (fun ℓ2 _ => ?_)
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl (fun ℓ3 _ => ?_)
  rw [← add_mul]
  congr 1
  have := rho3_shift ((2 * D : ℕ) : ℤ) (((2 * D : ℕ) : ℤ) + ((ℓ2 : ℤ) - (2 * D - 1)))
    (((2 * D : ℕ) : ℤ) + ((ℓ3 : ℤ) - (2 * D - 1)))
  convert this using 3 <;> push_cast <;> ring_nf

lemma shift2 (hD : 1 ≤ D) (G : ℤ → ℝ) (hG : ∀ d : ℤ, Far D d → G d = 0) :
    ∑ c1 : Cell D, (if (c1 : ℕ) / 2 = D then 1 else 0) * ∑ c2 : Cell D,
      rho2 (cz c1) (cz c2) * G (cz c2 - cz c1) =
    2 * ∑ ℓ ∈ range (4 * D - 1), G ((ℓ : ℤ) - (2 * D - 1)) := by
  have key : ∀ c1 : ℕ, (c1 = 2 * D ∨ c1 = 2 * D + 1) → ∀ hc : c1 < 2 * (2 * D + 1),
      ∑ c2 : Cell D, rho2 (cz (⟨c1, hc⟩ : Cell D)) (cz c2) * G (cz c2 - cz (⟨c1, hc⟩ : Cell D)) =
      ∑ ℓ ∈ range (4 * D - 1), rho2 c1 (c1 + ((ℓ : ℤ) - (2 * D - 1))) *
          G ((ℓ : ℤ) - (2 * D - 1)) := by
    intro c1 hc1 hc
    have hcz : cz (⟨c1, hc⟩ : Cell D) = (c1 : ℤ) := rfl
    simp only [hcz]
    rw [← reindex hD c1 hc1 (fun d => rho2 c1 (c1 + d) * G d)
      (fun d hd => by rw [hG _ hd, mul_zero])]
    refine sum_congr rfl (fun c2 _ => ?_)
    simp only [add_sub_cancel]
  rw [sum_anchor, key (2 * D) (Or.inl rfl), key (2 * D + 1) (Or.inr rfl), ← sum_add_distrib,
    mul_sum]
  refine sum_congr rfl (fun ℓ _ => ?_)
  rw [← add_mul]
  congr 1
  have := rho2_shift ((2 * D : ℕ) : ℤ) (((2 * D : ℕ) : ℤ) + ((ℓ : ℤ) - (2 * D - 1)))
  convert this using 2
  push_cast
  ring_nf


/-! ### Lattice counts -/

lemma lattice_upper {b : ℕ} (hb : 0 < b) (x y : ℝ) (hxy : x ≤ y) (s : ℤ) (L : ℕ) :
    ∑ w ∈ range L, (if ((((w : ℤ) - s : ℤ) : ℝ) / b ∈ Set.Icc x y) then (1 : ℝ) else 0) ≤
      b * (y - x) + 1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  set S := (range L).filter (fun w : ℕ => ((((w : ℤ) - s : ℤ) : ℝ) / b ∈ Set.Icc x y))
  have hc : S.card ≤ (Finset.Icc ⌈(b : ℝ) * x⌉ ⌊(b : ℝ) * y⌋).card := by
    apply Finset.card_le_card_of_injOn (fun w : ℕ => (w : ℤ) - s)
    · intro w hw
      simp only [S, coe_filter, Set.mem_ofPred_eq, Set.mem_Icc] at hw
      obtain ⟨-, h1, h2⟩ := hw
      rw [le_div_iff₀ hbr] at h1
      rw [div_le_iff₀ hbr] at h2
      simp only [coe_Icc, Set.mem_Icc]
      constructor
      · rw [Int.ceil_le]; linarith
      · rw [Int.le_floor]; linarith
    · intro w _ w' _ h
      simp only at h
      exact_mod_cast (show (w : ℤ) = w' by linarith)
  rw [Int.card_Icc] at hc
  have hz : ((⌊(b : ℝ) * y⌋ + 1 - ⌈(b : ℝ) * x⌉ : ℤ) : ℝ) ≤ b * (y - x) + 1 := by
    have := Int.floor_le ((b : ℝ) * y)
    have := Int.le_ceil ((b : ℝ) * x)
    push_cast; nlinarith
  have hpos : (0 : ℝ) ≤ b * (y - x) + 1 := by nlinarith
  calc (S.card : ℝ) ≤ ((⌊(b : ℝ) * y⌋ + 1 - ⌈(b : ℝ) * x⌉).toNat : ℝ) := by exact_mod_cast hc
    _ ≤ b * (y - x) + 1 := by
      rcases le_or_gt 0 (⌊(b : ℝ) * y⌋ + 1 - ⌈(b : ℝ) * x⌉) with h | h
      · have := Int.toNat_of_nonneg h
        calc (((⌊(b : ℝ) * y⌋ + 1 - ⌈(b : ℝ) * x⌉).toNat : ℕ) : ℝ)
            = (((⌊(b : ℝ) * y⌋ + 1 - ⌈(b : ℝ) * x⌉).toNat : ℤ) : ℝ) := by norm_cast
          _ = ((⌊(b : ℝ) * y⌋ + 1 - ⌈(b : ℝ) * x⌉ : ℤ) : ℝ) := by rw [this]
          _ ≤ _ := hz
      · rw [Int.toNat_eq_zero.2 h.le]; simpa using hpos

lemma lattice_lower {b : ℕ} (hb : 0 < b) (x y : ℝ) (s : ℤ) (L : ℕ)
    (hcont : ∀ v : ℤ, x < (v : ℝ) / b → (v : ℝ) / b < y → 0 ≤ v + s ∧ v + s < L) :
    b * (y - x) - 1 ≤
      ∑ w ∈ range L, (if ((((w : ℤ) - s : ℤ) : ℝ) / b ∈ Set.Ioo x y) then (1 : ℝ) else 0) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  set S := (range L).filter (fun w : ℕ => ((((w : ℤ) - s : ℤ) : ℝ) / b ∈ Set.Ioo x y))
  have hmem : ∀ v ∈ Finset.Icc (⌊(b : ℝ) * x⌋ + 1) (⌈(b : ℝ) * y⌉ - 1),
      x < (v : ℝ) / b ∧ (v : ℝ) / b < y := by
    intro v hv
    simp only [Finset.mem_Icc] at hv
    have h1 : (b : ℝ) * x < v := by
      have := Int.lt_floor_add_one ((b : ℝ) * x)
      have : ((⌊(b : ℝ) * x⌋ + 1 : ℤ) : ℝ) ≤ v := by exact_mod_cast hv.1
      push_cast at this; linarith
    have h2 : (v : ℝ) < b * y := by
      have := Int.ceil_lt_add_one ((b : ℝ) * y)
      have : (v : ℝ) ≤ ((⌈(b : ℝ) * y⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hv.2
      push_cast at this; linarith
    constructor
    · rw [lt_div_iff₀ hbr]; linarith
    · rw [div_lt_iff₀ hbr]; linarith
  have hc : (Finset.Icc (⌊(b : ℝ) * x⌋ + 1) (⌈(b : ℝ) * y⌉ - 1)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun v : ℤ => (v + s).toNat)
    · intro v hv
      obtain ⟨h1, h2⟩ := hmem v hv
      obtain ⟨h3, h4⟩ := hcont v h1 h2
      simp only [S, coe_filter, Set.mem_ofPred_eq, mem_range]
      have e : (((v + s).toNat : ℕ) : ℤ) = v + s := Int.toNat_of_nonneg h3
      refine ⟨by omega, ?_⟩
      rw [e, show v + s - s = v by ring]
      exact ⟨h1, h2⟩
    · intro v hv v' hv' h
      have h3 := (hcont v (hmem v hv).1 (hmem v hv).2).1
      have h3' := (hcont v' (hmem v' hv').1 (hmem v' hv').2).1
      simp only at h
      have := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h3'] at this
      linarith
  rw [Int.card_Icc] at hc
  have hz : (b : ℝ) * (y - x) - 1 ≤
      ((⌈(b : ℝ) * y⌉ - 1 + 1 - (⌊(b : ℝ) * x⌋ + 1) : ℤ) : ℝ) := by
    have := Int.floor_le ((b : ℝ) * x)
    have := Int.le_ceil ((b : ℝ) * y)
    push_cast; nlinarith
  calc (b : ℝ) * (y - x) - 1 ≤
        (((⌈(b : ℝ) * y⌉ - 1 + 1 - (⌊(b : ℝ) * x⌋ + 1)).toNat : ℕ) : ℝ) := by
        rcases le_or_gt 0 (⌈(b : ℝ) * y⌉ - 1 + 1 - (⌊(b : ℝ) * x⌋ + 1)) with h | h
        · have := Int.toNat_of_nonneg h
          calc _ ≤ _ := hz
            _ = (((⌈(b : ℝ) * y⌉ - 1 + 1 - (⌊(b : ℝ) * x⌋ + 1)).toNat : ℤ) : ℝ) := by rw [this]
            _ = _ := by norm_cast
        · have : ((⌈(b : ℝ) * y⌉ - 1 + 1 - (⌊(b : ℝ) * x⌋ + 1) : ℤ) : ℝ) < 0 := by exact_mod_cast h
          have : (0 : ℝ) ≤ (((⌈(b : ℝ) * y⌉ - 1 + 1 - (⌊(b : ℝ) * x⌋ + 1)).toNat : ℕ) : ℝ) :=
            by positivity
          linarith
    _ ≤ S.card := by exact_mod_cast hc

/-- Rewriting the grid count for one coordinate as a lattice count. -/
lemma Acnt_sum (hb : 0 < b) (J : Set ℝ) (n : ℕ) (X : ℤ) (a : Fin b) :
    ∑ ℓ ∈ range n, Acnt b J ((ℓ : ℤ) - X) a =
      ∑ w ∈ range (n * b), (if ((((w : ℤ) - (X * b + a) : ℤ) : ℝ) / b ∈ J) then (1 : ℝ) else 0) := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [sum_range_mul_split]
  refine sum_congr rfl (fun ℓ _ => ?_)
  unfold Acnt
  rw [Fin.sum_univ_eq_sum_range (fun β => if ((((ℓ : ℤ) - X : ℤ) : ℝ) +
    ((β : ℝ) - ((a : ℕ) : ℝ)) / b ∈ J) then (1 : ℝ) else 0)]
  refine sum_congr rfl (fun β _ => ?_)
  congr 2
  push_cast
  field_simp
  ring


/-- A lattice count. -/
noncomputable def Lcnt (b : ℕ) (J : Set ℝ) (L : ℕ) (s : ℤ) : ℝ :=
  ∑ w ∈ range L, if ((((w : ℤ) - s : ℤ) : ℝ) / b ∈ J) then 1 else 0

lemma Lcnt_nonneg (J : Set ℝ) (L : ℕ) (s : ℤ) : 0 ≤ Lcnt b J L s :=
  sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

lemma Acnt_far (hb : 0 < b) (J : Set ℝ) (hJ : J ⊆ Set.Icc (-(2 * (D : ℝ) - 1)) (2 * D - 1))
    (d : ℤ) (hd : Far D d) (a : Fin b) : Acnt b J d a = 0 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  unfold Acnt
  refine sum_eq_zero (fun β _ => ?_)
  rw [ite_eq_right_iff]
  intro hm
  exfalso
  have hm' := hJ hm
  have hβ : ((β : ℕ) : ℝ) < b := by exact_mod_cast β.2
  have ha : ((a : ℕ) : ℝ) < b := by exact_mod_cast a.2
  have h1 : -1 < (((β : ℕ) : ℝ) - ((a : ℕ) : ℝ)) / b := by
    rw [lt_div_iff₀ hbr]; have : (0 : ℝ) ≤ (β : ℕ) := by positivity
    linarith
  have h2 : (((β : ℕ) : ℝ) - ((a : ℕ) : ℝ)) / b < 1 := by
    rw [div_lt_iff₀ hbr]; have : (0 : ℝ) ≤ (a : ℕ) := by positivity
    linarith
  rcases hd with hd | hd
  · have : (d : ℝ) ≤ -(2 * (D : ℝ) - 1) - 1 := by
      have : d ≤ -(2 * (D : ℤ) - 1) - 1 := by omega
      exact_mod_cast this
    linarith [hm'.1]
  · have : 2 * (D : ℝ) - 1 + 1 ≤ (d : ℝ) := by
      have : 2 * (D : ℤ) - 1 + 1 ≤ d := by omega
      exact_mod_cast this
    linarith [hm'.2]

lemma Ewin_F3bin_eq (hD : 1 ≤ D) (hb : 0 < b) (J2 J3 : Set ℝ)
    (h2 : J2 ⊆ Set.Icc (-(2 * (D : ℝ) - 1)) (2 * D - 1))
    (h3 : J3 ⊆ Set.Icc (-(2 * (D : ℝ) - 1)) (2 * D - 1)) :
    Ewin D b (F3bin D J2 J3 b) = 2 / (b : ℝ) ^ 3 * ∑ a : Fin b,
      Lcnt b J2 ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) *
        Lcnt b J3 ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) := by
  rw [Ewin_F3bin hb]
  have hg := group3 (D := D) (fun c1 c2 c3 => N3 b J2 J3 (c2 - c1) (c3 - c1) / (b : ℝ) ^ 3)
  rw [hg]
  have hs := shift3 hD (fun d2 d3 => N3 b J2 J3 d2 d3 / (b : ℝ) ^ 3) (fun d2 d3 hd => by
    rcases hd with hd | hd
    · simp [N3, Acnt_far hb J2 h2 d2 hd]
    · simp [N3, Acnt_far hb J3 h3 d3 hd])
  rw [hs]
  unfold Lcnt
  simp_rw [← Acnt_sum hb, sum_mul_sum, N3, ← sum_div, mul_sum (s := univ)]
  rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  congr 2
  rw [sum_comm (s := univ)]
  refine sum_congr rfl (fun _ _ => ?_)
  exact sum_comm

lemma Ewin_F2bin_eq (hD : 1 ≤ D) (hb : 0 < b) (J : Set ℝ)
    (h2 : J ⊆ Set.Icc (-(2 * (D : ℝ) - 1)) (2 * D - 1)) :
    Ewin D b (F2bin D J b) = 2 / (b : ℝ) ^ 2 * ∑ a : Fin b,
      Lcnt b J ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) := by
  rw [Ewin_F2bin hb]
  have hg := group2 (D := D) (fun c1 c2 => N2 b J (c2 - c1) / (b : ℝ) ^ 2)
  rw [hg]
  have hs := shift2 hD (fun d => N2 b J d / (b : ℝ) ^ 2) (fun d hd => by
    simp [N2, Acnt_far hb J h2 d hd])
  rw [hs]
  unfold Lcnt
  simp_rw [← Acnt_sum hb, N2, ← sum_div]
  rw [div_mul_eq_mul_div, mul_div_assoc, sum_comm]


lemma Lcnt_upper (hb : 0 < b) (x y : ℝ) (hxy : x ≤ y) (L : ℕ) (s : ℤ) :
    Lcnt b (Set.Icc x y) L s ≤ b * (y - x) + 1 := by
  unfold Lcnt; convert lattice_upper hb x y hxy s L

lemma Lcnt_lower (hD : 1 ≤ D) (hb : 0 < b) (x y : ℝ) (hx : -(2 * (D : ℝ) - 1) ≤ x)
    (hy : y ≤ 2 * D - 1) (a : Fin b) :
    b * max 0 ((y - x) - 1 / b) ≤
      Lcnt b (Set.Ioo x y) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have h0 := Lcnt_nonneg (b := b) (Set.Ioo x y) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ))
  have hl := lattice_lower hb x y ((2 * D - 1 : ℤ) * b + (a : ℕ)) ((4 * D - 1) * b)
    (fun v h1 h2 => by
      have h1' : -((2 * (D : ℝ) - 1) * b) < v := by
        rw [lt_div_iff₀ hbr] at h1; nlinarith
      have h2' : (v : ℝ) < (2 * (D : ℝ) - 1) * b := by
        rw [div_lt_iff₀ hbr] at h2; nlinarith
      have i1 : -((2 * (D : ℤ) - 1) * b) < v := by exact_mod_cast h1'
      have i2 : v < (2 * (D : ℤ) - 1) * b := by exact_mod_cast h2'
      have ha : ((a : ℕ) : ℤ) < b := by exact_mod_cast a.2
      have ha0 : (0 : ℤ) ≤ ((a : ℕ) : ℤ) := by positivity
      have hc : (((4 * D - 1) * b : ℕ) : ℤ) = (4 * (D : ℤ) - 1) * b := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      constructor <;> nlinarith)
  unfold Lcnt
  rcases le_total ((y - x) - 1 / b) 0 with h | h
  · rw [max_eq_left h, mul_zero]; exact h0
  · rw [max_eq_right h]
    have : (b : ℝ) * ((y - x) - 1 / b) = b * (y - x) - 1 := by field_simp
    rw [this]; convert hl

lemma Ewin3_upper (hD : 1 ≤ D) (hb : 0 < b) (x2 y2 x3 y3 : ℝ) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3)
    (hx2 : -(2 * (D : ℝ) - 1) ≤ x2) (hy2 : y2 ≤ 2 * D - 1)
    (hx3 : -(2 * (D : ℝ) - 1) ≤ x3) (hy3 : y3 ≤ 2 * D - 1) :
    Ewin D b (F3bin D (Set.Icc x2 y2) (Set.Icc x3 y3) b) ≤
      2 * ((y2 - x2) + 1 / b) * ((y3 - x3) + 1 / b) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Ewin_F3bin_eq hD hb _ _ (Set.Icc_subset_Icc hx2 hy2) (Set.Icc_subset_Icc hx3 hy3)]
  have hsum : ∑ a : Fin b,
      Lcnt b (Set.Icc x2 y2) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) *
        Lcnt b (Set.Icc x3 y3) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) ≤
      ∑ _a : Fin b, (b * (y2 - x2) + 1) * (b * (y3 - x3) + 1) :=
    sum_le_sum (fun a _ => mul_le_mul (Lcnt_upper hb _ _ h2 _ _) (Lcnt_upper hb _ _ h3 _ _)
      (Lcnt_nonneg _ _ _) (by nlinarith))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc 2 / (b : ℝ) ^ 3 * _ ≤ 2 / (b : ℝ) ^ 3 * (b * ((b * (y2 - x2) + 1) * (b * (y3 - x3) + 1))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

lemma Ewin3_lower (hD : 1 ≤ D) (hb : 0 < b) (x2 y2 x3 y3 : ℝ)
    (hx2 : -(2 * (D : ℝ) - 1) ≤ x2) (hy2 : y2 ≤ 2 * D - 1)
    (hx3 : -(2 * (D : ℝ) - 1) ≤ x3) (hy3 : y3 ≤ 2 * D - 1) :
    2 * max 0 ((y2 - x2) - 1 / b) * max 0 ((y3 - x3) - 1 / b) ≤
      Ewin D b (F3bin D (Set.Ioo x2 y2) (Set.Ioo x3 y3) b) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Ewin_F3bin_eq hD hb _ _ (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
  have hsum : ∑ _a : Fin b, (b * max 0 ((y2 - x2) - 1 / b)) * (b * max 0 ((y3 - x3) - 1 / b)) ≤
      ∑ a : Fin b,
      Lcnt b (Set.Ioo x2 y2) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) *
        Lcnt b (Set.Ioo x3 y3) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) :=
    sum_le_sum (fun a _ => mul_le_mul (Lcnt_lower hD hb _ _ hx2 hy2 a)
      (Lcnt_lower hD hb _ _ hx3 hy3 a) (by positivity) (Lcnt_nonneg _ _ _))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc 2 * max 0 ((y2 - x2) - 1 / b) * max 0 ((y3 - x3) - 1 / b) =
      2 / (b : ℝ) ^ 3 * (b * ((b * max 0 ((y2 - x2) - 1 / b)) *
        (b * max 0 ((y3 - x3) - 1 / b)))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

lemma Ewin2_upper (hD : 1 ≤ D) (hb : 0 < b) (x y : ℝ) (h : x ≤ y)
    (hx : -(2 * (D : ℝ) - 1) ≤ x) (hy : y ≤ 2 * D - 1) :
    Ewin D b (F2bin D (Set.Icc x y) b) ≤ 2 * ((y - x) + 1 / b) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Ewin_F2bin_eq hD hb _ (Set.Icc_subset_Icc hx hy)]
  have hsum : ∑ a : Fin b,
      Lcnt b (Set.Icc x y) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) ≤
      ∑ _a : Fin b, (b * (y - x) + 1) :=
    sum_le_sum (fun a _ => Lcnt_upper hb _ _ h _ _)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc 2 / (b : ℝ) ^ 2 * _ ≤ 2 / (b : ℝ) ^ 2 * (b * (b * (y - x) + 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

lemma Ewin2_lower (hD : 1 ≤ D) (hb : 0 < b) (x y : ℝ)
    (hx : -(2 * (D : ℝ) - 1) ≤ x) (hy : y ≤ 2 * D - 1) :
    2 * max 0 ((y - x) - 1 / b) ≤ Ewin D b (F2bin D (Set.Ioo x y) b) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Ewin_F2bin_eq hD hb _ (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
  have hsum : ∑ _a : Fin b, (b * max 0 ((y - x) - 1 / b)) ≤
      ∑ a : Fin b, Lcnt b (Set.Ioo x y) ((4 * D - 1) * b) ((2 * D - 1 : ℤ) * b + (a : ℕ)) :=
    sum_le_sum (fun a _ => Lcnt_lower hD hb _ _ hx hy a)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc 2 * max 0 ((y - x) - 1 / b) = 2 / (b : ℝ) ^ 2 * (b * (b * max 0 ((y - x) - 1 / b))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end Window





/-! ## From the actual sequence to window functionals -/

section Bridge

open Classical

variable {D b : ℕ}

/-- Points of the blocks `m` with `|m - n| ≤ D`. -/
noncomputable def win (D n : ℕ) : Finset ℝ :=
  ((range (n + D + 1)).filter (fun m => n ≤ m + D)).biUnion blockPts

/-- Ordered triples of distinct points, first in `X`, others in `S`, with prescribed differences. -/
noncomputable def T3 (J2 J3 : Set ℝ) (X S : Finset ℝ) : ℕ :=
  ((X ×ˢ S ×ˢ S).filter (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
    p.2.1 - p.1 ∈ J2 ∧ p.2.2 - p.1 ∈ J3)).card

/-- Ordered pairs of distinct points, first in `X`, second in `S`, with prescribed difference. -/
noncomputable def T2 (J : Set ℝ) (X S : Finset ℝ) : ℕ :=
  ((X ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ p.2 - p.1 ∈ J)).card

/-- The actual point of a slot of the window around block `n`. -/
noncomputable def gpos (n : ℕ) (σ : Slot D) : ℝ := pos (n - D + (blk σ.1 : ℕ)) (sIdx σ)

lemma sIdx_eq_zero (σ : Slot D) : sIdx σ = 0 ↔ (σ.1 : ℕ) % 2 = 0 := by
  unfold sIdx
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; exact Fin.succ_ne_zero _

lemma gpos_bounds (n : ℕ) (σ : Slot D) :
    2 * ((n - D + (blk σ.1 : ℕ) : ℕ) : ℝ) < gpos n σ ∧
      gpos n σ < 2 * ((n - D + (blk σ.1 : ℕ) : ℕ) : ℝ) + 2 :=
  pos_bounds _ _

lemma block_eq_of_bounds {m m' : ℕ} {v : ℝ} (h1 : 2 * (m : ℝ) < v) (h2 : v < 2 * m + 2)
    (h1' : 2 * (m' : ℝ) < v) (h2' : v < 2 * m' + 2) : m = m' := by
  have a : (m : ℝ) < m' + 1 := by linarith
  have c : (m' : ℝ) < m + 1 := by linarith
  have a' : m < m' + 1 := by exact_mod_cast a
  have c' : m' < m + 1 := by exact_mod_cast c
  omega

lemma gpos_inj (n : ℕ) {σ σ' : Slot D} (h : valid σ) (h' : valid σ')
    (he : gpos n σ = gpos n σ') : σ = σ' := by
  have hb := gpos_bounds n σ
  have hb' := gpos_bounds n σ'
  rw [he] at hb
  have hm := block_eq_of_bounds hb.1 hb.2 hb'.1 hb'.2
  have hblk : blk σ.1 = blk σ'.1 := Fin.ext (by omega)
  unfold gpos at he
  rw [hm] at he
  have hs := pos_injective _ he
  exact slot_inj h h' (by unfold slot; rw [hblk, hs])

lemma gpos_mem_win (n : ℕ) (hn : D ≤ n) (σ : Slot D) (hp : present (n - D + (blk σ.1 : ℕ)) (sIdx σ)) :
    gpos n σ ∈ win D n := by
  unfold win
  rw [mem_biUnion]
  refine ⟨n - D + (blk σ.1 : ℕ), ?_, mem_blockPts.2 ⟨_, hp, rfl⟩⟩
  have := (blk σ.1).isLt
  simp only [mem_filter, mem_range]
  omega

lemma gpos_surj (n : ℕ) (hn : D ≤ n) {y : ℝ} (hy : y ∈ win D n) :
    ∃ σ : Slot D, valid σ ∧ present (n - D + (blk σ.1 : ℕ)) (sIdx σ) ∧ gpos n σ = y := by
  unfold win at hy
  rw [mem_biUnion] at hy
  obtain ⟨m, hm, hy⟩ := hy
  simp only [mem_filter, mem_range] at hm
  obtain ⟨s, hs, rfl⟩ := mem_blockPts.1 hy
  set i := m - (n - D) with hi
  have hmi : m = n - D + i := by omega
  by_cases h0 : s = 0
  · refine ⟨(⟨2 * i, by omega⟩, 0), Or.inr rfl, ?_, ?_⟩
    · have e1 : sIdx ((⟨2 * i, by omega⟩, 0) : Slot D) = s := by
        unfold sIdx; simp [h0]
      have e2 : ((blk (⟨2 * i, by omega⟩ : Cell D) : ℕ)) = i := by simp [blk]
      rw [e1, e2, ← hmi]; exact hs
    · have e1 : sIdx ((⟨2 * i, by omega⟩, 0) : Slot D) = s := by
        unfold sIdx; simp [h0]
      have e2 : ((blk (⟨2 * i, by omega⟩ : Cell D) : ℕ)) = i := by simp [blk]
      unfold gpos; rw [e1, e2, ← hmi]
  · refine ⟨(⟨2 * i + 1, by omega⟩, s.pred h0), Or.inl (by simp), ?_, ?_⟩
    · have e1 : sIdx ((⟨2 * i + 1, by omega⟩, s.pred h0) : Slot D) = s := by
        unfold sIdx; simp
      have e2 : ((blk (⟨2 * i + 1, by omega⟩ : Cell D) : ℕ)) = i := by simp [blk]; omega
      rw [e1, e2, ← hmi]; exact hs
    · have e1 : sIdx ((⟨2 * i + 1, by omega⟩, s.pred h0) : Slot D) = s := by
        unfold sIdx; simp
      have e2 : ((blk (⟨2 * i + 1, by omega⟩ : Cell D) : ℕ)) = i := by simp [blk]; omega
      unfold gpos; rw [e1, e2, ← hmi]

lemma gpos_mem_block (n : ℕ) (hn : D ≤ n) (σ : Slot D)
    (hp : present (n - D + (blk σ.1 : ℕ)) (sIdx σ)) :
    gpos n σ ∈ blockPts n ↔ (σ.1 : ℕ) / 2 = D := by
  constructor
  · intro h
    have hb := blockPts_bounds h
    have hb' := gpos_bounds n σ
    have := block_eq_of_bounds hb.1 hb.2 hb'.1 hb'.2
    simp only [blk] at this
    omega
  · intro h
    have e : n - D + (blk σ.1 : ℕ) = n := by simp only [blk]; omega
    unfold gpos
    rw [e] at hp ⊢
    exact mem_blockPts.2 ⟨_, hp, rfl⟩


lemma blockPts_sub_win (n : ℕ) : blockPts n ⊆ win D n := by
  intro x hx
  unfold win
  rw [mem_biUnion]
  exact ⟨n, by simp only [mem_filter, mem_range]; omega, hx⟩

lemma present_iff (n : ℕ) (lc : Fin (2 * D + 1) → Fin 3)
    (hc : ∀ i : Fin (2 * D + 1), cOf (n - D + i) = lc i) (σ : Slot D) :
    present (n - D + (blk σ.1 : ℕ)) (sIdx σ) ↔ oddOK lc σ := by
  unfold present oddOK hasThree
  rw [sIdx_eq_zero, hc, Fin.ext_iff]
  rfl

lemma gpos_eq (n : ℕ) (u : Fin (2 * D + 1) → Fin 4 → Fin b)
    (hs : ∀ i : Fin (2 * D + 1), stage (n - D + i) = b)
    (hu : ∀ (i : Fin (2 * D + 1)) s, uOf (n - D + i) s = u i s) (σ : Slot D) :
    gpos n σ = 2 * ((n - D : ℕ) : ℝ) + relpos u σ := by
  unfold gpos pos relpos uAt
  rw [hs, hu]
  have hc : (σ.1 : ℕ) = 2 * ((σ.1 : ℕ) / 2) + (σ.1 : ℕ) % 2 := (Nat.div_add_mod _ _).symm
  have hblk : ((blk σ.1 : Fin (2 * D + 1)) : ℕ) = (σ.1 : ℕ) / 2 := rfl
  rw [hblk]
  by_cases h : (σ.1 : ℕ) % 2 = 0
  · have h0 : sIdx σ = 0 := (sIdx_eq_zero σ).2 h
    rw [h0]
    rw [h, add_zero] at hc
    have : ((σ.1 : ℕ) : ℝ) = 2 * (((σ.1 : ℕ) / 2 : ℕ) : ℝ) := by exact_mod_cast hc
    rw [this]
    simp only [↓reduceIte]
    push_cast
    ring
  · have h1 : (σ.1 : ℕ) % 2 = 1 := by omega
    have h0 : sIdx σ ≠ 0 := fun h' => h ((sIdx_eq_zero σ).1 h')
    rw [h1] at hc
    have : ((σ.1 : ℕ) : ℝ) = 2 * (((σ.1 : ℕ) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    rw [this]
    simp only [h0, ↓reduceIte]
    push_cast
    ring

lemma F3gen_card (ps : Slot D → ℝ) (lc : Fin (2 * D + 1) → Fin 3) (J2 J3 : Set ℝ) :
    F3gen ps lc J2 J3 = ((univ : Finset (Slot D × Slot D × Slot D)).filter (fun τ =>
      stat3 τ.1 τ.2.1 τ.2.2 ∧ (oddOK lc τ.1 ∧ oddOK lc τ.2.1 ∧ oddOK lc τ.2.2) ∧
        (ps τ.2.1 - ps τ.1 ∈ J2 ∧ ps τ.2.2 - ps τ.1 ∈ J3))).card := by
  unfold F3gen
  simp only [ite_zero_mul_ite_zero, mul_one]
  rw [card_filter]
  push_cast
  symm
  refine (Fintype.sum_prod_type' (fun (σ1 : Slot D) (τ : Slot D × Slot D) =>
    if stat3 σ1 τ.1 τ.2 ∧ (oddOK lc σ1 ∧ oddOK lc τ.1 ∧ oddOK lc τ.2) ∧
        (ps τ.1 - ps σ1 ∈ J2 ∧ ps τ.2 - ps σ1 ∈ J3) then (1 : ℝ) else 0)).trans ?_
  refine sum_congr rfl (fun σ1 _ => ?_)
  exact Fintype.sum_prod_type' (fun σ2 σ3 : Slot D =>
    if stat3 σ1 σ2 σ3 ∧ (oddOK lc σ1 ∧ oddOK lc σ2 ∧ oddOK lc σ3) ∧
        (ps σ2 - ps σ1 ∈ J2 ∧ ps σ3 - ps σ1 ∈ J3) then (1 : ℝ) else 0)

lemma F2gen_card (ps : Slot D → ℝ) (lc : Fin (2 * D + 1) → Fin 3) (J : Set ℝ) :
    F2gen ps lc J = ((univ : Finset (Slot D × Slot D)).filter (fun τ =>
      stat2 τ.1 τ.2 ∧ (oddOK lc τ.1 ∧ oddOK lc τ.2) ∧ ps τ.2 - ps τ.1 ∈ J)).card := by
  unfold F2gen
  simp only [ite_zero_mul_ite_zero, mul_one]
  rw [card_filter]
  push_cast
  exact (Fintype.sum_prod_type' (fun σ1 σ2 : Slot D =>
    if stat2 σ1 σ2 ∧ (oddOK lc σ1 ∧ oddOK lc σ2) ∧ ps σ2 - ps σ1 ∈ J then (1 : ℝ) else 0)).symm

lemma bridge3 (n : ℕ) (hn : D ≤ n) (u : Fin (2 * D + 1) → Fin 4 → Fin b)
    (lc : Fin (2 * D + 1) → Fin 3)
    (hs : ∀ i : Fin (2 * D + 1), stage (n - D + i) = b)
    (hu : ∀ (i : Fin (2 * D + 1)) s, uOf (n - D + i) s = u i s)
    (hc : ∀ i : Fin (2 * D + 1), cOf (n - D + i) = lc i) (J2 J3 : Set ℝ) :
    (T3 J2 J3 (blockPts n) (win D n) : ℝ) = F3gen (relpos u) lc J2 J3 := by
  have hd : ∀ σ σ' : Slot D, relpos u σ' - relpos u σ = gpos n σ' - gpos n σ := by
    intro σ σ'; rw [gpos_eq n u hs hu, gpos_eq n u hs hu]; ring
  have hP := present_iff n lc hc
  rw [F3gen_card, Nat.cast_inj]
  symm
  unfold T3
  apply Finset.card_bij (fun τ _ => (gpos n τ.1, gpos n τ.2.1, gpos n τ.2.2))
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    obtain ⟨σ1, σ2, σ3⟩ := τ
    simp only [mem_univ, true_and, stat3] at hτ
    obtain ⟨⟨hD1, v1, v2, v3, n12, n13, n23⟩, ⟨o1, o2, o3⟩, j2, j3⟩ := hτ
    rw [hd] at j2; rw [hd] at j3
    simp only [mem_filter, mem_product]
    refine ⟨⟨(gpos_mem_block n hn σ1 ((hP σ1).2 o1)).2 hD1,
      gpos_mem_win n hn σ2 ((hP σ2).2 o2), gpos_mem_win n hn σ3 ((hP σ3).2 o3)⟩,
      fun h => n12 (gpos_inj n v1 v2 h), fun h => n13 (gpos_inj n v1 v3 h),
      fun h => n23 (gpos_inj n v2 v3 h), j2, j3⟩
  · intro τ hτ τ' hτ' he
    rw [Finset.mem_filter] at hτ hτ'
    obtain ⟨σ1, σ2, σ3⟩ := τ
    obtain ⟨σ1', σ2', σ3'⟩ := τ'
    simp only [mem_univ, true_and, stat3, valid] at hτ hτ'
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    rw [gpos_inj n hτ.1.2.1 hτ'.1.2.1 e1, gpos_inj n hτ.1.2.2.1 hτ'.1.2.2.1 e2,
      gpos_inj n hτ.1.2.2.2.1 hτ'.1.2.2.2.1 e3]
  · intro w hp
    rw [Finset.mem_filter] at hp
    obtain ⟨x, y, z⟩ := w
    simp only [mem_product] at hp
    obtain ⟨⟨hx, hy, hz⟩, nxy, nxz, nyz, j2, j3⟩ := hp
    obtain ⟨σ1, v1, p1, rfl⟩ := gpos_surj n hn (blockPts_sub_win n hx)
    obtain ⟨σ2, v2, p2, rfl⟩ := gpos_surj n hn hy
    obtain ⟨σ3, v3, p3, rfl⟩ := gpos_surj n hn hz
    refine ⟨(σ1, σ2, σ3), ?_, rfl⟩
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, stat3]
    rw [hd, hd]
    exact ⟨⟨(gpos_mem_block n hn σ1 p1).1 hx, v1, v2, v3, fun h => nxy (by rw [h]),
      fun h => nxz (by rw [h]), fun h => nyz (by rw [h])⟩,
      ⟨(hP σ1).1 p1, (hP σ2).1 p2, (hP σ3).1 p3⟩, j2, j3⟩

lemma bridge2 (n : ℕ) (hn : D ≤ n) (u : Fin (2 * D + 1) → Fin 4 → Fin b)
    (lc : Fin (2 * D + 1) → Fin 3)
    (hs : ∀ i : Fin (2 * D + 1), stage (n - D + i) = b)
    (hu : ∀ (i : Fin (2 * D + 1)) s, uOf (n - D + i) s = u i s)
    (hc : ∀ i : Fin (2 * D + 1), cOf (n - D + i) = lc i) (J : Set ℝ) :
    (T2 J (blockPts n) (win D n) : ℝ) = F2gen (relpos u) lc J := by
  have hd : ∀ σ σ' : Slot D, relpos u σ' - relpos u σ = gpos n σ' - gpos n σ := by
    intro σ σ'; rw [gpos_eq n u hs hu, gpos_eq n u hs hu]; ring
  have hP := present_iff n lc hc
  rw [F2gen_card, Nat.cast_inj]
  symm
  unfold T2
  apply Finset.card_bij (fun τ _ => (gpos n τ.1, gpos n τ.2))
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    obtain ⟨σ1, σ2⟩ := τ
    simp only [mem_univ, true_and, stat2] at hτ
    obtain ⟨⟨hD1, v1, v2, n12⟩, ⟨o1, o2⟩, j⟩ := hτ
    rw [hd] at j
    simp only [mem_filter, mem_product]
    exact ⟨⟨(gpos_mem_block n hn σ1 ((hP σ1).2 o1)).2 hD1,
      gpos_mem_win n hn σ2 ((hP σ2).2 o2)⟩, fun h => n12 (gpos_inj n v1 v2 h), j⟩
  · intro τ hτ τ' hτ' he
    rw [Finset.mem_filter] at hτ hτ'
    obtain ⟨σ1, σ2⟩ := τ
    obtain ⟨σ1', σ2'⟩ := τ'
    simp only [mem_univ, true_and, stat2, valid] at hτ hτ'
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    rw [gpos_inj n hτ.1.2.1 hτ'.1.2.1 e1, gpos_inj n hτ.1.2.2.1 hτ'.1.2.2.1 e2]
  · intro w hp
    rw [Finset.mem_filter] at hp
    obtain ⟨x, y⟩ := w
    simp only [mem_product] at hp
    obtain ⟨⟨hx, hy⟩, nxy, j⟩ := hp
    obtain ⟨σ1, v1, p1, rfl⟩ := gpos_surj n hn (blockPts_sub_win n hx)
    obtain ⟨σ2, v2, p2, rfl⟩ := gpos_surj n hn hy
    refine ⟨(σ1, σ2), ?_, rfl⟩
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, stat2]
    rw [hd]
    exact ⟨⟨(gpos_mem_block n hn σ1 p1).1 hx, v1, v2, fun h => nxy (by rw [h])⟩,
      ⟨(hP σ1).1 p1, (hP σ2).1 p2⟩, j⟩


lemma window_data {b l q p : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b)
    (hp1 : D ≤ p) (hp2 : p + D < b) :
    let n := stageStart b + l * P b + q * b + p
    let t : Fin (2 * D + 1) → Letter b :=
      fun i => dec b ⟨q / M b ^ (b - 1 - (p - D + i)) % M b, Nat.mod_lt _ (M_pos hb)⟩
    D ≤ n ∧ (∀ i : Fin (2 * D + 1), stage (n - D + i) = b) ∧
      (∀ (i : Fin (2 * D + 1)) s, uOf (n - D + i) s = (t i).2 s) ∧
      (∀ i : Fin (2 * D + 1), cOf (n - D + i) = (t i).1) := by
  intro n t
  have key : ∀ i : Fin (2 * D + 1), n - D + i = stageStart b + l * P b + q * b + (p - D + i) := by
    intro i; simp only [n]; omega
  refine ⟨by simp only [n]; omega, fun i => ?_, fun i s => ?_, fun i => ?_⟩
  · rw [key]; exact stage_list hb hl hq (by omega)
  · rw [key, uOf_list hb hl hq (by omega)]
  · rw [key, cOf_list hb hl hq (by omega)]

lemma a3_window (J2 J3 : Set ℝ) {b l q p : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b)
    (hp1 : D ≤ p) (hp2 : p + D < b) :
    (T3 J2 J3 (blockPts (stageStart b + l * P b + q * b + p))
      (win D (stageStart b + l * P b + q * b + p)) : ℝ) =
    F3rel D J2 J3 b
      (fun i => dec b ⟨q / M b ^ (b - 1 - (p - D + i)) % M b, Nat.mod_lt _ (M_pos hb)⟩) := by
  obtain ⟨hn, hs, hu, hc⟩ := window_data (D := D) hb hl hq hp1 hp2
  exact bridge3 _ hn _ _ hs hu hc J2 J3

lemma a2_window (J : Set ℝ) {b l q p : ℕ} (hb : 0 < b) (hl : l < P (b + 1)) (hq : q < M b ^ b)
    (hp1 : D ≤ p) (hp2 : p + D < b) :
    (T2 J (blockPts (stageStart b + l * P b + q * b + p))
      (win D (stageStart b + l * P b + q * b + p)) : ℝ) =
    F2rel D J b
      (fun i => dec b ⟨q / M b ^ (b - 1 - (p - D + i)) % M b, Nat.mod_lt _ (M_pos hb)⟩) := by
  obtain ⟨hn, hs, hu, hc⟩ := window_data (D := D) hb hl hq hp1 hp2
  exact bridge2 _ hn _ _ hs hu hc J

lemma F3gen_mono (ps ps' : Slot D → ℝ) (lc : Fin (2 * D + 1) → Fin 3) (J2 J3 J2' J3' : Set ℝ)
    (h2 : ∀ σ σ', ps σ' - ps σ ∈ J2 → ps' σ' - ps' σ ∈ J2')
    (h3 : ∀ σ σ', ps σ' - ps σ ∈ J3 → ps' σ' - ps' σ ∈ J3') :
    F3gen ps lc J2 J3 ≤ F3gen ps' lc J2' J3' := by
  unfold F3gen
  refine sum_le_sum (fun σ1 _ => sum_le_sum (fun σ2 _ => sum_le_sum (fun σ3 _ => ?_)))
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num))
    (by split_ifs <;> norm_num)
  split_ifs with ha hb'
  · exact le_rfl
  · exact absurd ⟨h2 _ _ ha.1, h3 _ _ ha.2⟩ hb'
  · norm_num
  · exact le_rfl

lemma F2gen_mono (ps ps' : Slot D → ℝ) (lc : Fin (2 * D + 1) → Fin 3) (J J' : Set ℝ)
    (h : ∀ σ σ', ps σ' - ps σ ∈ J → ps' σ' - ps' σ ∈ J') :
    F2gen ps lc J ≤ F2gen ps' lc J' := by
  unfold F2gen
  refine sum_le_sum (fun σ1 _ => sum_le_sum (fun σ2 _ => ?_))
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num))
    (by split_ifs <;> norm_num)
  split_ifs with ha hb'
  · exact le_rfl
  · exact absurd (h _ _ ha) hb'
  · norm_num
  · exact le_rfl

lemma rel_bin_close (hb : 0 < b) (u : Fin (2 * D + 1) → Fin 4 → Fin b) (σ σ' : Slot D) :
    |(relpos u σ' - relpos u σ) - (binpos u σ' - binpos u σ)| < 1 / b := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have e : ∀ τ : Slot D, relpos u τ - binpos u τ = (((sIdx τ : ℕ) : ℝ) + 1) / 5 / b := by
    intro τ; unfold relpos binpos; field_simp; ring
  have bd : ∀ τ : Slot D, 0 < (((sIdx τ : ℕ) : ℝ) + 1) / 5 / b ∧
      (((sIdx τ : ℕ) : ℝ) + 1) / 5 / b ≤ 4 / 5 / b := by
    intro τ
    have h4 : ((sIdx τ : ℕ) : ℝ) ≤ 3 := by
      have := (sIdx τ).isLt; exact_mod_cast (show (sIdx τ : ℕ) ≤ 3 by omega)
    constructor
    · positivity
    · gcongr; linarith
  have hx : (relpos u σ' - relpos u σ) - (binpos u σ' - binpos u σ) =
      (relpos u σ' - binpos u σ') - (relpos u σ - binpos u σ) := by ring
  rw [hx, e, e, abs_lt]
  have h1 := bd σ; have h2 := bd σ'
  have : 4 / 5 / (b : ℝ) < 1 / b := by gcongr; norm_num
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma F3rel_le_bin (hb : 0 < b) (x2 y2 x3 y3 : ℝ) (t : Fin (2 * D + 1) → Letter b) :
    F3rel D (Set.Icc x2 y2) (Set.Icc x3 y3) b t ≤
      F3bin D (Set.Icc (x2 - 1 / b) (y2 + 1 / b)) (Set.Icc (x3 - 1 / b) (y3 + 1 / b)) b t := by
  apply F3gen_mono
  · intro σ σ' h
    have := abs_lt.1 (rel_bin_close hb (fun i => (t i).2) σ σ')
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro σ σ' h
    have := abs_lt.1 (rel_bin_close hb (fun i => (t i).2) σ σ')
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma F3bin_le_rel (hb : 0 < b) (x2 y2 x3 y3 : ℝ) (t : Fin (2 * D + 1) → Letter b) :
    F3bin D (Set.Ioo (x2 + 1 / b) (y2 - 1 / b)) (Set.Ioo (x3 + 1 / b) (y3 - 1 / b)) b t ≤
      F3rel D (Set.Ioo x2 y2) (Set.Ioo x3 y3) b t := by
  apply F3gen_mono
  · intro σ σ' h
    have := abs_lt.1 (rel_bin_close hb (fun i => (t i).2) σ σ')
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro σ σ' h
    have := abs_lt.1 (rel_bin_close hb (fun i => (t i).2) σ σ')
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma F2rel_le_bin (hb : 0 < b) (x y : ℝ) (t : Fin (2 * D + 1) → Letter b) :
    F2rel D (Set.Icc x y) b t ≤ F2bin D (Set.Icc (x - 1 / b) (y + 1 / b)) b t := by
  apply F2gen_mono
  intro σ σ' h
  have := abs_lt.1 (rel_bin_close hb (fun i => (t i).2) σ σ')
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma F2bin_le_rel (hb : 0 < b) (x y : ℝ) (t : Fin (2 * D + 1) → Letter b) :
    F2bin D (Set.Ioo (x + 1 / b) (y - 1 / b)) b t ≤ F2rel D (Set.Ioo x y) b t := by
  apply F2gen_mono
  intro σ σ' h
  have := abs_lt.1 (rel_bin_close hb (fun i => (t i).2) σ σ')
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma card_win (n : ℕ) : (win D n).card ≤ 4 * (2 * D + 1) := by
  unfold win
  refine (card_biUnion_le).trans ?_
  have h1 : ∀ m ∈ (range (n + D + 1)).filter (fun m => n ≤ m + D), (blockPts m).card ≤ 4 :=
    fun m _ => cnt_le m
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, smul_eq_mul]
  have : ((range (n + D + 1)).filter (fun m => n ≤ m + D)).card ≤ 2 * D + 1 := by
    have hs : (range (n + D + 1)).filter (fun m => n ≤ m + D) ⊆ Ico (n - D) (n + D + 1) := by
      intro m hm; simp only [mem_filter, mem_range] at hm; simp only [mem_Ico]; omega
    refine (card_le_card hs).trans ?_
    rw [Nat.card_Ico]; omega
  nlinarith

lemma T3_le (J2 J3 : Set ℝ) (X S : Finset ℝ) : T3 J2 J3 X S ≤ X.card * S.card * S.card := by
  unfold T3
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_product, mul_assoc]

lemma T2_le (J : Set ℝ) (X S : Finset ℝ) : T2 J X S ≤ X.card * S.card := by
  unfold T2
  refine (card_filter_le _ _).trans ?_
  rw [card_product]

lemma a3_bound (J2 J3 : Set ℝ) (n : ℕ) :
    (T3 J2 J3 (blockPts n) (win D n) : ℝ) ≤ 4 * (4 * (2 * D + 1)) * (4 * (2 * D + 1)) := by
  have h := T3_le J2 J3 (blockPts n) (win D n)
  have h1 := cnt_le n
  have h2 := card_win (D := D) n
  have : T3 J2 J3 (blockPts n) (win D n) ≤ 4 * (4 * (2 * D + 1)) * (4 * (2 * D + 1)) := by
    refine h.trans ?_
    unfold cnt at h1
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
  exact_mod_cast this

lemma a2_bound (J : Set ℝ) (n : ℕ) :
    (T2 J (blockPts n) (win D n) : ℝ) ≤ 4 * (4 * (2 * D + 1)) := by
  have h := T2_le J (blockPts n) (win D n)
  have h1 := cnt_le n
  have h2 := card_win (D := D) n
  have : T2 J (blockPts n) (win D n) ≤ 4 * (4 * (2 * D + 1)) := by
    refine h.trans ?_
    unfold cnt at h1
    exact Nat.mul_le_mul h1 h2
  exact_mod_cast this


lemma tendsto_inv_b : Tendsto (fun b : ℕ => 3 * (1 / (b : ℝ))) atTop (𝓝 0) := by
  have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (3 : ℝ)
  rwa [mul_zero] at this

lemma block3_upper (hD : 1 ≤ D) (x2 y2 x3 y3 : ℝ) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3)
    (hx2 : -(2 * (D : ℝ) - 1) + 1 ≤ x2) (hy2 : y2 + 1 ≤ 2 * D - 1)
    (hx3 : -(2 * (D : ℝ) - 1) + 1 ≤ x3) (hy3 : y3 + 1 ≤ 2 * D - 1) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∑ n ∈ range m,
      (T3 (Set.Icc x2 y2) (Set.Icc x3 y3) (blockPts n) (win D n) : ℝ) ≤
        (2 * (y2 - x2) * (y3 - x3) + ε) * m := by
  apply block_avg_upper _ _ _ D
    (fun b t => F3bin D (Set.Icc (x2 - 1 / b) (y2 + 1 / b)) (Set.Icc (x3 - 1 / b) (y3 + 1 / b)) b t)
  · intro n; positivity
  · intro n; exact a3_bound _ _ n
  · intro b l q p hb hl hq hp1 hp2
    dsimp only
    rw [a3_window _ _ hb hl hq hp1 hp2]
    exact F3rel_le_bin hb _ _ _ _ _
  · intro ε hε
    have hT := ((tendsto_const_nhds (x := y2 - x2)).add tendsto_inv_b).const_mul 2 |>.mul
      ((tendsto_const_nhds (x := y3 - x3)).add tendsto_inv_b)
    rw [add_zero, add_zero] at hT
    filter_upwards [hT.eventually (gt_mem_nhds (show 2 * (y2 - x2) * (y3 - x3) <
      2 * (y2 - x2) * (y3 - x3) + ε by linarith)), eventually_ge_atTop 1] with b hb hb1
    have hb0 : 0 < b := by omega
    have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hib : 1 / (b : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hbr
    have hib0 : 0 ≤ 1 / (b : ℝ) := by positivity
    refine (Ewin3_upper hD hb0 _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)).trans (le_of_lt ?_)
    convert hb using 1
    ring

lemma block3_lower (hD : 1 ≤ D) (x2 y2 x3 y3 : ℝ) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3)
    (hx2 : -(2 * (D : ℝ) - 1) + 1 ≤ x2) (hy2 : y2 + 1 ≤ 2 * D - 1)
    (hx3 : -(2 * (D : ℝ) - 1) + 1 ≤ x3) (hy3 : y3 + 1 ≤ 2 * D - 1) :
    ∀ ε > 0, ∀ᶠ m in atTop, (2 * (y2 - x2) * (y3 - x3) - ε) * m ≤ ∑ n ∈ range m,
      (T3 (Set.Ioo x2 y2) (Set.Ioo x3 y3) (blockPts n) (win D n) : ℝ) := by
  apply block_avg_lower _ (4 * (4 * (2 * D + 1)) * (4 * (2 * D + 1))) _ D
    (fun b t => F3bin D (Set.Ioo (x2 + 1 / b) (y2 - 1 / b)) (Set.Ioo (x3 + 1 / b) (y3 - 1 / b)) b t)
  · intro n; positivity
  · intro n; exact a3_bound _ _ n
  · intro b l q p hb hl hq hp1 hp2
    rw [a3_window _ _ hb hl hq hp1 hp2]
    exact F3bin_le_rel hb _ _ _ _ _
  · intro ε hε
    have hT := ((tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := y2 - x2)).sub tendsto_inv_b)).const_mul 2 |>.mul
      ((tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := y3 - x3)).sub
        tendsto_inv_b))
    rw [sub_zero, sub_zero, max_eq_right (by linarith), max_eq_right (by linarith)] at hT
    filter_upwards [hT.eventually (lt_mem_nhds (show 2 * (y2 - x2) * (y3 - x3) - ε <
      2 * (y2 - x2) * (y3 - x3) by linarith)), eventually_ge_atTop 1] with b hb hb1
    have hb0 : 0 < b := by omega
    have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hib : 1 / (b : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hbr
    have hib0 : 0 ≤ 1 / (b : ℝ) := by positivity
    refine le_trans (le_of_lt ?_) (Ewin3_lower hD hb0 _ _ _ _ (by linarith) (by linarith)
      (by linarith) (by linarith))
    convert hb using 2
    · congr 2; ring
    · congr 1; ring

lemma block2_upper (hD : 1 ≤ D) (x y : ℝ) (h : x ≤ y)
    (hx : -(2 * (D : ℝ) - 1) + 1 ≤ x) (hy : y + 1 ≤ 2 * D - 1) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∑ n ∈ range m, (T2 (Set.Icc x y) (blockPts n) (win D n) : ℝ) ≤
        (2 * (y - x) + ε) * m := by
  apply block_avg_upper _ _ _ D (fun b t => F2bin D (Set.Icc (x - 1 / b) (y + 1 / b)) b t)
  · intro n; positivity
  · intro n; exact a2_bound _ n
  · intro b l q p hb hl hq hp1 hp2
    dsimp only
    rw [a2_window _ hb hl hq hp1 hp2]
    exact F2rel_le_bin hb _ _ _
  · intro ε hε
    have hT := ((tendsto_const_nhds (x := y - x)).add tendsto_inv_b).const_mul 2
    rw [add_zero] at hT
    filter_upwards [hT.eventually (gt_mem_nhds (show 2 * (y - x) < 2 * (y - x) + ε by linarith)),
      eventually_ge_atTop 1] with b hb hb1
    have hb0 : 0 < b := by omega
    have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hib : 1 / (b : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hbr
    have hib0 : 0 ≤ 1 / (b : ℝ) := by positivity
    refine (Ewin2_upper hD hb0 _ _ (by linarith) (by linarith) (by linarith)).trans (le_of_lt ?_)
    convert hb using 1
    ring

lemma block2_lower (hD : 1 ≤ D) (x y : ℝ) (h : x ≤ y)
    (hx : -(2 * (D : ℝ) - 1) + 1 ≤ x) (hy : y + 1 ≤ 2 * D - 1) :
    ∀ ε > 0, ∀ᶠ m in atTop, (2 * (y - x) - ε) * m ≤
      ∑ n ∈ range m, (T2 (Set.Ioo x y) (blockPts n) (win D n) : ℝ) := by
  apply block_avg_lower _ (4 * (4 * (2 * D + 1))) _ D
    (fun b t => F2bin D (Set.Ioo (x + 1 / b) (y - 1 / b)) b t)
  · intro n; positivity
  · intro n; exact a2_bound _ n
  · intro b l q p hb hl hq hp1 hp2
    rw [a2_window _ hb hl hq hp1 hp2]
    exact F2bin_le_rel hb _ _ _
  · intro ε hε
    have hT := ((tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := y - x)).sub tendsto_inv_b)).const_mul 2
    rw [sub_zero, max_eq_right (by linarith)] at hT
    filter_upwards [hT.eventually (lt_mem_nhds (show 2 * (y - x) - ε < 2 * (y - x) by linarith)),
      eventually_ge_atTop 1] with b hb hb1
    have hb0 : 0 < b := by omega
    have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hib : 1 / (b : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hbr
    have hib0 : 0 ≤ 1 / (b : ℝ) := by positivity
    refine le_trans (le_of_lt ?_) (Ewin2_lower hD hb0 _ _ (by linarith) (by linarith))
    convert hb using 2
    congr 1; ring


lemma T3_eq_sum (J2 J3 : Set ℝ) (X S : Finset ℝ) : T3 J2 J3 X S = ∑ x ∈ X,
    ((S ×ˢ S).filter (fun yz : ℝ × ℝ => x ≠ yz.1 ∧ x ≠ yz.2 ∧ yz.1 ≠ yz.2 ∧
      yz.1 - x ∈ J2 ∧ yz.2 - x ∈ J3)).card := by
  unfold T3
  rw [card_filter, sum_product]
  exact sum_congr rfl (fun x _ => (card_filter _ _).symm)

lemma T2_eq_sum (J : Set ℝ) (X S : Finset ℝ) : T2 J X S = ∑ x ∈ X,
    (S.filter (fun y : ℝ => x ≠ y ∧ y - x ∈ J)).card := by
  unfold T2
  rw [card_filter, sum_product]
  exact sum_congr rfl (fun x _ => (card_filter _ _).symm)

lemma blockPts_disj (m : ℕ) : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint blockPts := by
  intro n _ n' _ hne
  rw [Function.onFun, disjoint_left]
  intro x hx hx'
  have h := blockPts_bounds hx
  have h' := blockPts_bounds hx'
  exact hne (block_eq_of_bounds h.1 h.2 h'.1 h'.2)

lemma T3_biUnion (J2 J3 : Set ℝ) (m : ℕ) (S : Finset ℝ) :
    T3 J2 J3 ((range m).biUnion blockPts) S = ∑ n ∈ range m, T3 J2 J3 (blockPts n) S := by
  rw [T3_eq_sum, sum_biUnion (blockPts_disj m)]
  exact sum_congr rfl (fun n _ => (T3_eq_sum _ _ _ _).symm)

lemma T2_biUnion (J : Set ℝ) (m : ℕ) (S : Finset ℝ) :
    T2 J ((range m).biUnion blockPts) S = ∑ n ∈ range m, T2 J (blockPts n) S := by
  rw [T2_eq_sum, sum_biUnion (blockPts_disj m)]
  exact sum_congr rfl (fun n _ => (T2_eq_sum _ _ _).symm)

lemma T3_mono {J2 J3 J2' J3' : Set ℝ} {X X' S S' : Finset ℝ} (h2 : J2 ⊆ J2') (h3 : J3 ⊆ J3')
    (hX : X ⊆ X') (hS : S ⊆ S') : T3 J2 J3 X S ≤ T3 J2' J3' X' S' := by
  unfold T3
  apply card_le_card
  intro w hw
  rw [mem_filter] at hw ⊢
  obtain ⟨x, y, z⟩ := w
  simp only [mem_product] at hw ⊢
  obtain ⟨⟨hx, hy, hz⟩, a, b, c, d, e⟩ := hw
  exact ⟨⟨hX hx, hS hy, hS hz⟩, a, b, c, h2 d, h3 e⟩

lemma T2_mono {J J' : Set ℝ} {X X' S S' : Finset ℝ} (h : J ⊆ J') (hX : X ⊆ X') (hS : S ⊆ S') :
    T2 J X S ≤ T2 J' X' S' := by
  unfold T2
  apply card_le_card
  intro w hw
  rw [mem_filter] at hw ⊢
  obtain ⟨x, y⟩ := w
  simp only [mem_product] at hw ⊢
  obtain ⟨⟨hx, hy⟩, a, d⟩ := hw
  exact ⟨⟨hX hx, hS hy⟩, a, h d⟩

lemma near_win {R : ℝ} (hR : R + 2 ≤ 2 * D) {n m' : ℕ} {x y : ℝ} (hx : x ∈ blockPts n)
    (hy : y ∈ blockPts m') (h : y - x ∈ Set.Icc (-R) R) : y ∈ win D n := by
  have bx := blockPts_bounds hx
  have bys := blockPts_bounds hy
  have h1 : (m' : ℝ) < n + D + 1 := by linarith [h.2]
  have h2 : (n : ℝ) < m' + D + 1 := by linarith [h.1]
  have h1' : m' < n + D + 1 := by exact_mod_cast h1
  have h2' : n < m' + D + 1 := by exact_mod_cast h2
  unfold win
  rw [mem_biUnion]
  exact ⟨m', by simp only [mem_filter, mem_range]; omega, hy⟩

lemma T3_local {R : ℝ} (hR : R + 2 ≤ 2 * D) {J2 J3 : Set ℝ} (h2 : J2 ⊆ Set.Icc (-R) R)
    (h3 : J3 ⊆ Set.Icc (-R) R) (n m : ℕ) :
    T3 J2 J3 (blockPts n) ((range m).biUnion blockPts) ≤ T3 J2 J3 (blockPts n) (win D n) := by
  unfold T3
  apply card_le_card
  intro w hw
  rw [mem_filter] at hw ⊢
  obtain ⟨x, y, z⟩ := w
  simp only [mem_product, mem_biUnion] at hw ⊢
  obtain ⟨⟨hx, ⟨my, _, hy⟩, ⟨mz, _, hz⟩⟩, a, b, c, d, e⟩ := hw
  exact ⟨⟨hx, near_win hR hx hy (h2 d), near_win hR hx hz (h3 e)⟩, a, b, c, d, e⟩

lemma T2_local {R : ℝ} (hR : R + 2 ≤ 2 * D) {J : Set ℝ} (h : J ⊆ Set.Icc (-R) R) (n m : ℕ) :
    T2 J (blockPts n) ((range m).biUnion blockPts) ≤ T2 J (blockPts n) (win D n) := by
  unfold T2
  apply card_le_card
  intro w hw
  rw [mem_filter] at hw ⊢
  obtain ⟨x, y⟩ := w
  simp only [mem_product, mem_biUnion] at hw ⊢
  obtain ⟨⟨hx, ⟨my, _, hy⟩⟩, a, d⟩ := hw
  exact ⟨⟨hx, near_win hR hx hy (h d)⟩, a, d⟩

lemma win_sub {n m : ℕ} (h : n + D < m) : win D n ⊆ (range m).biUnion blockPts := by
  intro y hy
  unfold win at hy
  rw [mem_biUnion] at hy ⊢
  obtain ⟨m', hm', hy⟩ := hy
  simp only [mem_filter, mem_range] at hm'
  exact ⟨m', mem_range.2 (by omega), hy⟩

end Bridge


/-! ## Correlations of the sequence -/

section Correlations

open Classical

/-- Number of ordered triples of pairwise distinct indices `i, j, k < N` with
`seq j - seq i ∈ I₂` and `seq k - seq i ∈ I₃` (the first `N` terms are `seq 0, …, seq (N-1)`). -/
noncomputable def tripleCount (I₂ I₃ : Set ℝ) (N : ℕ) : ℕ :=
  ((range N ×ˢ range N ×ˢ range N).filter (fun p : ℕ × ℕ × ℕ =>
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      seq p.2.1 - seq p.1 ∈ I₂ ∧ seq p.2.2 - seq p.1 ∈ I₃)).card

/-- Number of ordered pairs of distinct indices `i, j < N` with `seq j - seq i ∈ I`. -/
noncomputable def pairCount (I : Set ℝ) (N : ℕ) : ℕ :=
  ((range N ×ˢ range N).filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ seq p.2 - seq p.1 ∈ I)).card

/-- The normalized triple correlation `T₃(I₂, I₃; N)`. -/
noncomputable def tripleCorr (I₂ I₃ : Set ℝ) (N : ℕ) : ℝ := tripleCount I₂ I₃ N / N

/-- The normalized pair correlation `T₂(I; N)`. -/
noncomputable def pairCorr (I : Set ℝ) (N : ℕ) : ℝ := pairCount I N / N

lemma tripleCount_eq (I₂ I₃ : Set ℝ) (N : ℕ) :
    tripleCount I₂ I₃ N = T3 I₂ I₃ ((range N).image seq) ((range N).image seq) := by
  unfold tripleCount T3
  apply Finset.card_bij (fun p _ => (seq p.1, seq p.2.1, seq p.2.2))
  · intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨i, j, k⟩ := p
    simp only [mem_product, mem_image] at hp ⊢
    obtain ⟨⟨hi, hj, hk⟩, a, b, c, d, e⟩ := hp
    exact ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩⟩, fun h => a (seq_strictMono.injective h),
      fun h => b (seq_strictMono.injective h), fun h => c (seq_strictMono.injective h), d, e⟩
  · intro p _ p' _ h
    obtain ⟨i, j, k⟩ := p
    obtain ⟨i', j', k'⟩ := p'
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨seq_strictMono.injective h.1, seq_strictMono.injective h.2.1,
      seq_strictMono.injective h.2.2⟩
  · intro w hw
    rw [mem_filter] at hw
    obtain ⟨x, y, z⟩ := w
    simp only [mem_product, mem_image] at hw
    obtain ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩⟩, a, b, c, d, e⟩ := hw
    refine ⟨(i, j, k), ?_, rfl⟩
    rw [mem_filter]
    simp only [mem_product]
    exact ⟨⟨hi, hj, hk⟩, fun h => a (by rw [h]), fun h => b (by rw [h]), fun h => c (by rw [h]),
      d, e⟩

lemma pairCount_eq (I : Set ℝ) (N : ℕ) :
    pairCount I N = T2 I ((range N).image seq) ((range N).image seq) := by
  unfold pairCount T2
  apply Finset.card_bij (fun p _ => (seq p.1, seq p.2))
  · intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨i, j⟩ := p
    simp only [mem_product, mem_image] at hp ⊢
    obtain ⟨⟨hi, hj⟩, a, d⟩ := hp
    exact ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, fun h => a (seq_strictMono.injective h), d⟩
  · intro p _ p' _ h
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := p'
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨seq_strictMono.injective h.1, seq_strictMono.injective h.2⟩
  · intro w hw
    rw [mem_filter] at hw
    obtain ⟨x, y⟩ := w
    simp only [mem_product, mem_image] at hw
    obtain ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, a, d⟩ := hw
    refine ⟨(i, j), ?_, rfl⟩
    rw [mem_filter]
    simp only [mem_product]
    exact ⟨⟨hi, hj⟩, fun h => a (by rw [h]), d⟩

lemma image_mono {N N' : ℕ} (h : N ≤ N') : (range N).image seq ⊆ (range N').image seq :=
  image_subset_image (range_subset_range.2 h)

lemma tripleCount_mono (I₂ I₃ : Set ℝ) : Monotone (fun N => (tripleCount I₂ I₃ N : ℝ)) := by
  intro N N' h
  simp only [tripleCount_eq]
  exact_mod_cast T3_mono subset_rfl subset_rfl (image_mono h) (image_mono h)

lemma pairCount_mono (I : Set ℝ) : Monotone (fun N => (pairCount I N : ℝ)) := by
  intro N N' h
  simp only [pairCount_eq]
  exact_mod_cast T2_mono subset_rfl (image_mono h) (image_mono h)

lemma tripleCount_sub {I₂ I₃ I₂' I₃' : Set ℝ} (h2 : I₂ ⊆ I₂') (h3 : I₃ ⊆ I₃') (N : ℕ) :
    tripleCount I₂ I₃ N ≤ tripleCount I₂' I₃' N := by
  rw [tripleCount_eq, tripleCount_eq]; exact T3_mono h2 h3 subset_rfl subset_rfl

lemma pairCount_sub {I I' : Set ℝ} (h : I ⊆ I') (N : ℕ) : pairCount I N ≤ pairCount I' N := by
  rw [pairCount_eq, pairCount_eq]; exact T2_mono h subset_rfl subset_rfl

lemma tripleCount_K_upper {D : ℕ} {R : ℝ} (hR : R + 2 ≤ 2 * D) {J2 J3 : Set ℝ}
    (h2 : J2 ⊆ Set.Icc (-R) R) (h3 : J3 ⊆ Set.Icc (-R) R) (m : ℕ) :
    (tripleCount J2 J3 (K m) : ℝ) ≤ ∑ n ∈ range m, (T3 J2 J3 (blockPts n) (win D n) : ℝ) := by
  rw [tripleCount_eq, seq_image, T3_biUnion]
  push_cast
  exact sum_le_sum (fun n _ => by exact_mod_cast T3_local hR h2 h3 n m)

lemma tripleCount_K_lower (D : ℕ) (J2 J3 : Set ℝ) (m : ℕ) :
    ∑ n ∈ range (m - D), (T3 J2 J3 (blockPts n) (win D n) : ℝ) ≤ (tripleCount J2 J3 (K m) : ℝ) := by
  rw [tripleCount_eq, seq_image, T3_biUnion]
  push_cast
  calc ∑ n ∈ range (m - D), (T3 J2 J3 (blockPts n) (win D n) : ℝ)
      ≤ ∑ n ∈ range (m - D), (T3 J2 J3 (blockPts n) ((range m).biUnion blockPts) : ℝ) :=
        sum_le_sum (fun n hn => by
          have : n + D < m := by simp at hn; omega
          exact_mod_cast T3_mono subset_rfl subset_rfl subset_rfl (win_sub this))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
        (fun _ _ _ => by positivity)

lemma pairCount_K_upper {D : ℕ} {R : ℝ} (hR : R + 2 ≤ 2 * D) {J : Set ℝ}
    (h : J ⊆ Set.Icc (-R) R) (m : ℕ) :
    (pairCount J (K m) : ℝ) ≤ ∑ n ∈ range m, (T2 J (blockPts n) (win D n) : ℝ) := by
  rw [pairCount_eq, seq_image, T2_biUnion]
  push_cast
  exact sum_le_sum (fun n _ => by exact_mod_cast T2_local hR h n m)

lemma pairCount_K_lower (D : ℕ) (J : Set ℝ) (m : ℕ) :
    ∑ n ∈ range (m - D), (T2 J (blockPts n) (win D n) : ℝ) ≤ (pairCount J (K m) : ℝ) := by
  rw [pairCount_eq, seq_image, T2_biUnion]
  push_cast
  calc ∑ n ∈ range (m - D), (T2 J (blockPts n) (win D n) : ℝ)
      ≤ ∑ n ∈ range (m - D), (T2 J (blockPts n) ((range m).biUnion blockPts) : ℝ) :=
        sum_le_sum (fun n hn => by
          have : n + D < m := by simp at hn; omega
          exact_mod_cast T2_mono subset_rfl subset_rfl (win_sub this))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
        (fun _ _ _ => by positivity)


lemma K_tendsto : Tendsto (fun m : ℕ => (K m : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp K_strictMono.tendsto_atTop

lemma ratio0 : Tendsto (fun m : ℕ => (m : ℝ) / K m) atTop (𝓝 (1 / 2)) := by
  have := K_avg.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
  simp only [inv_div] at this
  rwa [one_div]

lemma ratio1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / K m) atTop (𝓝 (1 / 2)) := by
  have h := ratio0.add (tendsto_inv_atTop_zero.comp K_tendsto)
  rw [add_zero] at h
  refine h.congr (fun m => ?_)
  simp only [Function.comp, add_div, one_div]

lemma ratio2 (D : ℕ) : Tendsto (fun m : ℕ => ((m : ℝ) - D) / K (m + 1)) atTop (𝓝 (1 / 2)) := by
  have h1 := ratio0.comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_inv_atTop_zero.comp (K_tendsto.comp (tendsto_add_atTop_nat 1))).const_mul
    ((D : ℝ) + 1)
  rw [mul_zero] at h2
  have h := h1.sub h2
  rw [sub_zero] at h
  refine h.congr (fun m => ?_)
  simp only [Function.comp]
  push_cast
  ring

lemma squeeze_up (Cnt a : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hmono : Monotone Cnt)
    (hup : ∀ m, Cnt (K m) ≤ ∑ n ∈ range m, a n)
    (hU : ∀ ε > 0, ∀ᶠ m in atTop, ∑ n ∈ range m, a n ≤ (2 * L + ε) * m) :
    ∀ ε > 0, ∀ᶠ N in atTop, Cnt N ≤ (L + ε) * N := by
  intro ε hε
  have hr := ratio1.const_mul (2 * L + ε)
  have hlt : (2 * L + ε) * (1 / 2) < L + ε := by linarith
  have ev : ∀ᶠ m in atTop, Cnt (K (m + 1)) ≤ (L + ε) * K m := by
    filter_upwards [hr.eventually (gt_mem_nhds hlt),
      (tendsto_add_atTop_nat 1).eventually (hU ε hε), eventually_ge_atTop 1] with m h1 h2 h3
    have hK : (0 : ℝ) < K m := by
      have := le_K m; exact_mod_cast (show 0 < K m by omega)
    have h1' : (2 * L + ε) * ((m : ℝ) + 1) < (L + ε) * K m := by
      rw [← mul_div_assoc, div_lt_iff₀ hK] at h1; exact h1
    calc Cnt (K (m + 1)) ≤ ∑ n ∈ range (m + 1), a n := hup _
      _ ≤ (2 * L + ε) * ((m + 1 : ℕ) : ℝ) := h2
      _ ≤ (L + ε) * K m := by push_cast; exact h1'.le
  filter_upwards [blockOf_tendsto.eventually ev] with N hN
  calc Cnt N ≤ Cnt (K (blockOf N + 1)) := hmono (lt_K_blockOf N).le
    _ ≤ (L + ε) * K (blockOf N) := hN
    _ ≤ (L + ε) * N := mul_le_mul_of_nonneg_left (by exact_mod_cast K_blockOf_le N)
        (by linarith)

lemma squeeze_lo (Cnt a : ℕ → ℝ) (L : ℝ) (D : ℕ) (hmono : Monotone Cnt) (hC0 : ∀ N, 0 ≤ Cnt N)
    (hlo : ∀ m, ∑ n ∈ range (m - D), a n ≤ Cnt (K m))
    (hLo : ∀ ε > 0, ∀ᶠ m in atTop, (2 * L - ε) * m ≤ ∑ n ∈ range m, a n) :
    ∀ ε > 0, ∀ᶠ N in atTop, (L - ε) * N ≤ Cnt N := by
  intro ε hε
  by_cases hLe : L - ε ≤ 0
  · exact Eventually.of_forall (fun N => (mul_nonpos_of_nonpos_of_nonneg hLe (by positivity)).trans
      (hC0 N))
  push Not at hLe
  have hr := (ratio2 D).const_mul (2 * L - ε)
  have hlt : L - ε < (2 * L - ε) * (1 / 2) := by linarith
  have ev : ∀ᶠ m in atTop, (L - ε) * K (m + 1) ≤ Cnt (K m) := by
    filter_upwards [hr.eventually (lt_mem_nhds hlt),
      (tendsto_sub_atTop_nat D).eventually (hLo ε hε), eventually_ge_atTop D] with m h1 h2 h3
    have hK : (0 : ℝ) < K (m + 1) := by
      have := le_K (m + 1); exact_mod_cast (show 0 < K (m + 1) by omega)
    have h1' : (L - ε) * K (m + 1) < (2 * L - ε) * ((m : ℝ) - D) := by
      rw [← mul_div_assoc, lt_div_iff₀ hK] at h1; exact h1
    have hc : ((m - D : ℕ) : ℝ) = (m : ℝ) - D := by rw [Nat.cast_sub h3]
    calc (L - ε) * K (m + 1) ≤ (2 * L - ε) * ((m : ℝ) - D) := h1'.le
      _ = (2 * L - ε) * ((m - D : ℕ) : ℝ) := by rw [hc]
      _ ≤ ∑ n ∈ range (m - D), a n := h2
      _ ≤ Cnt (K m) := hlo m
  filter_upwards [blockOf_tendsto.eventually ev] with N hN
  calc (L - ε) * N ≤ (L - ε) * K (blockOf N + 1) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (lt_K_blockOf N).le) hLe.le
    _ ≤ Cnt (K (blockOf N)) := hN
    _ ≤ Cnt N := hmono (K_blockOf_le N)


/-- A bounded interval of `ℝ` (open, closed, half-open, degenerate or empty): a bounded
order-connected set. Its length is `(volume I).toReal`. -/
def IsBoundedInterval (I : Set ℝ) : Prop := Bornology.IsBounded I ∧ I.OrdConnected

lemma interval_sandwich (I : Set ℝ) (h : IsBoundedInterval I) :
    ∃ x y : ℝ, x ≤ y ∧ Set.Ioo x y ⊆ I ∧ I ⊆ Set.Icc x y ∧
      (MeasureTheory.volume I).toReal = y - x := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp⟩
  have hbb := h.1.bddBelow
  have hba := h.1.bddAbove
  have hle : sInf I ≤ sSup I := (csInf_le hbb hne.some_mem).trans (le_csSup hba hne.some_mem)
  have hsub : Set.Ioo (sInf I) (sSup I) ⊆ I := by
    intro z hz
    obtain ⟨a, ha, haz⟩ := exists_lt_of_csInf_lt hne hz.1
    obtain ⟨c, hc, hzc⟩ := exists_lt_of_lt_csSup hne hz.2
    exact h.2.out ha hc ⟨haz.le, hzc.le⟩
  have hsup : I ⊆ Set.Icc (sInf I) (sSup I) := fun z hz => ⟨csInf_le hbb hz, le_csSup hba hz⟩
  refine ⟨sInf I, sSup I, hle, hsub, hsup, ?_⟩
  have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  have h2 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsup
  rw [Real.volume_Ioo] at h1
  rw [Real.volume_Icc] at h2
  rw [le_antisymm h2 h1, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]

/-- Parameters for an interval pair: a radius `D` large enough for both endpoints. -/
lemma radius_choice (z : ℝ) : ∃ D : ℕ, 1 ≤ D ∧ z + 2 ≤ (D : ℝ) := by
  refine ⟨⌈z⌉₊ + 2, by omega, ?_⟩
  have := Nat.le_ceil z
  push_cast
  linarith

theorem tripleCorr_tendsto (I₂ I₃ : Set ℝ) (h₂ : IsBoundedInterval I₂)
    (h₃ : IsBoundedInterval I₃) :
    Tendsto (tripleCorr I₂ I₃) atTop
      (𝓝 ((MeasureTheory.volume I₂).toReal * (MeasureTheory.volume I₃).toReal)) := by
  obtain ⟨x2, y2, hle2, hsub2, hsup2, hv2⟩ := interval_sandwich I₂ h₂
  obtain ⟨x3, y3, hle3, hsub3, hsup3, hv3⟩ := interval_sandwich I₃ h₃
  rw [hv2, hv3]
  obtain ⟨D, hD, hRD⟩ := radius_choice (|x2| + |y2| + |x3| + |y3|)
  have a1 := le_abs_self x2; have a2 := neg_abs_le x2
  have a3 := le_abs_self y2; have a4 := neg_abs_le y2
  have a5 := le_abs_self x3; have a6 := neg_abs_le x3
  have a7 := le_abs_self y3; have a8 := neg_abs_le y3
  have p1 := abs_nonneg x2; have p2 := abs_nonneg y2
  have p3 := abs_nonneg x3; have p4 := abs_nonneg y3
  set R := |x2| + |y2| + |x3| + |y3| with hR
  have hR2 : R + 2 ≤ 2 * (D : ℝ) := by linarith
  have s2 : Set.Icc x2 y2 ⊆ Set.Icc (-R) R := Set.Icc_subset_Icc (by linarith) (by linarith)
  have s3 : Set.Icc x3 y3 ⊆ Set.Icc (-R) R := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hL : 0 ≤ (y2 - x2) * (y3 - x3) := mul_nonneg (by linarith) (by linarith)
  have hU := squeeze_up (fun N => (tripleCount (Set.Icc x2 y2) (Set.Icc x3 y3) N : ℝ))
    (fun n => (T3 (Set.Icc x2 y2) (Set.Icc x3 y3) (blockPts n) (win D n) : ℝ))
    ((y2 - x2) * (y3 - x3)) hL (tripleCount_mono _ _) (tripleCount_K_upper hR2 s2 s3)
    (by
      intro ε hε
      filter_upwards [block3_upper hD x2 y2 x3 y3 hle2 hle3 (by linarith) (by linarith)
        (by linarith) (by linarith) ε hε] with m hm
      convert hm using 2; ring)
  have hLo := squeeze_lo (fun N => (tripleCount (Set.Ioo x2 y2) (Set.Ioo x3 y3) N : ℝ))
    (fun n => (T3 (Set.Ioo x2 y2) (Set.Ioo x3 y3) (blockPts n) (win D n) : ℝ))
    ((y2 - x2) * (y3 - x3)) D (tripleCount_mono _ _) (fun N => by positivity)
    (tripleCount_K_lower D _ _)
    (by
      intro ε hε
      filter_upwards [block3_lower hD x2 y2 x3 y3 hle2 hle3 (by linarith) (by linarith)
        (by linarith) (by linarith) ε hε] with m hm
      convert hm using 3; ring)
  show Tendsto (fun N : ℕ => (tripleCount I₂ I₃ N : ℝ) / N) atTop _
  apply tendsto_of_bounds
  · intro ε hε
    filter_upwards [hU ε hε] with N hN
    exact le_trans (by exact_mod_cast tripleCount_sub hsup2 hsup3 N) hN
  · intro ε hε
    filter_upwards [hLo ε hε] with N hN
    exact le_trans hN (by exact_mod_cast tripleCount_sub hsub2 hsub3 N)

theorem pairCorr_tendsto (I : Set ℝ) (h : IsBoundedInterval I) :
    Tendsto (pairCorr I) atTop (𝓝 (MeasureTheory.volume I).toReal) := by
  obtain ⟨x, y, hle, hsub, hsup, hv⟩ := interval_sandwich I h
  rw [hv]
  obtain ⟨D, hD, hRD⟩ := radius_choice (|x| + |y|)
  have a1 := le_abs_self x; have a2 := neg_abs_le x
  have a3 := le_abs_self y; have a4 := neg_abs_le y
  have p1 := abs_nonneg x; have p2 := abs_nonneg y
  set R := |x| + |y| with hR
  have hR2 : R + 2 ≤ 2 * (D : ℝ) := by linarith
  have s : Set.Icc x y ⊆ Set.Icc (-R) R := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hU := squeeze_up (fun N => (pairCount (Set.Icc x y) N : ℝ))
    (fun n => (T2 (Set.Icc x y) (blockPts n) (win D n) : ℝ))
    (y - x) (by linarith) (pairCount_mono _) (pairCount_K_upper hR2 s)
    (block2_upper hD x y hle (by linarith) (by linarith))
  have hLo := squeeze_lo (fun N => (pairCount (Set.Ioo x y) N : ℝ))
    (fun n => (T2 (Set.Ioo x y) (blockPts n) (win D n) : ℝ))
    (y - x) D (pairCount_mono _) (fun N => by positivity) (pairCount_K_lower D _)
    (block2_lower hD x y hle (by linarith) (by linarith))
  show Tendsto (fun N : ℕ => (pairCount I N : ℝ) / N) atTop _
  apply tendsto_of_bounds
  · intro ε hε
    filter_upwards [hU ε hε] with N hN
    exact le_trans (by exact_mod_cast pairCount_sub hsup N) hN
  · intro ε hε
    filter_upwards [hLo ε hε] with N hN
    exact le_trans hN (by exact_mod_cast pairCount_sub hsub N)

end Correlations


/-! ## Main theorem -/

section Main

open Classical

/-- The normalized pair statistic `T₂(I; N)` of a sequence `γ` (terms `γ 0, …, γ (N-1)`):
`(1/N) · #{(i, j) : i ≠ j, γ j - γ i ∈ I}`. -/
noncomputable def pairStat (γ : ℕ → ℝ) (I : Set ℝ) (N : ℕ) : ℝ :=
  ((range N ×ˢ range N).filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ γ p.2 - γ p.1 ∈ I)).card / N

/-- The normalized triple statistic `T₃(I₂, I₃; N)` of a sequence `γ`:
`(1/N) · #{(i, j, k) pairwise distinct : γ j - γ i ∈ I₂, γ k - γ i ∈ I₃}`. -/
noncomputable def tripleStat (γ : ℕ → ℝ) (I₂ I₃ : Set ℝ) (N : ℕ) : ℝ :=
  ((range N ×ˢ range N ×ˢ range N).filter (fun p : ℕ × ℕ × ℕ =>
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      γ p.2.1 - γ p.1 ∈ I₂ ∧ γ p.2.2 - γ p.1 ∈ I₃)).card / N

lemma pairStat_seq (I : Set ℝ) : pairStat seq I = pairCorr I := rfl

lemma tripleStat_seq (I₂ I₃ : Set ℝ) : tripleStat seq I₂ I₃ = tripleCorr I₂ I₃ := rfl

/-- **Main theorem.** The explicit sequence `seq` is strictly increasing and nonnegative, has
mean spacing one (`γ_N / N → 1` in one-based indexing), all consecutive gaps are `< 3`, the
limsup of the gaps is `3`, and its ordered distinct-index pair and triple statistics converge to
`|I|` and `|I₂| |I₃|` for all bounded intervals. -/
theorem main_theorem :
    StrictMono seq ∧ 0 ≤ seq 0 ∧
    Tendsto (fun N : ℕ => seq N / ((N : ℝ) + 1)) atTop (𝓝 1) ∧
    (∀ i, seq (i + 1) - seq i < 3) ∧
    limsup (fun i => seq (i + 1) - seq i) atTop = 3 ∧
    (∀ I : Set ℝ, IsBoundedInterval I →
      Tendsto (pairStat seq I) atTop (𝓝 (MeasureTheory.volume I).toReal)) ∧
    (∀ I₂ I₃ : Set ℝ, IsBoundedInterval I₂ → IsBoundedInterval I₃ →
      Tendsto (tripleStat seq I₂ I₃) atTop
        (𝓝 ((MeasureTheory.volume I₂).toReal * (MeasureTheory.volume I₃).toReal))) :=
  ⟨seq_strictMono, seq_nonneg, seq_mean_spacing, seq_gap_lt, seq_limsup_gap,
    fun I h => pairCorr_tendsto I h, fun I₂ I₃ h₂ h₃ => tripleCorr_tendsto I₂ I₃ h₂ h₃⟩

/-- Existence form: a strictly increasing sequence with mean spacing one, Poissonian pair and
triple correlations, all gaps below `3` and limsup of gaps equal to `3`. -/
theorem exists_bounded_gaps_poisson_pair_triple :
    ∃ γ : ℕ → ℝ, StrictMono γ ∧ 0 ≤ γ 0 ∧
      Tendsto (fun N : ℕ => γ N / ((N : ℝ) + 1)) atTop (𝓝 1) ∧
      (∀ i, γ (i + 1) - γ i < 3) ∧
      limsup (fun i => γ (i + 1) - γ i) atTop = 3 ∧
      (∀ I : Set ℝ, IsBoundedInterval I →
        Tendsto (pairStat γ I) atTop (𝓝 (MeasureTheory.volume I).toReal)) ∧
      (∀ I₂ I₃ : Set ℝ, IsBoundedInterval I₂ → IsBoundedInterval I₃ →
        Tendsto (tripleStat γ I₂ I₃) atTop
          (𝓝 ((MeasureTheory.volume I₂).toReal * (MeasureTheory.volume I₃).toReal))) :=
  ⟨seq, main_theorem⟩

end Main

end PoissonCorrelationsBoundedGaps

