import Conjectures.ConstantWeightStrongWom.Labeling

/-!
# Correctness of the encoder and the decoder

For every state with `S` available positions and every message of `messageBits n S W` bits, the
encoder writes exactly `W` available positions and the decoder recovers the message from the
written mask.
-/

namespace ConstantWeightStrongWom

/-! ### Lists -/

lemma flatMap_slices {β : Type} (l : List β) (a : ℕ → ℕ) (k : ℕ) :
    ((List.range k).flatMap fun i => (l.drop ((List.range i).map a).sum).take (a i)) =
      l.take ((List.range k).map a).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.map_append, List.sum_append, List.take_add]
    simp

lemma headD_filter_mem {β : Type} {p : β → Bool} {l : List β} {x : β} (hx : x ∈ l) (hp : p x)
    (d : β) : (l.filter p).headD d ∈ l ∧ p ((l.filter p).headD d) = true := by
  have h : x ∈ l.filter p := List.mem_filter.2 ⟨hx, hp⟩
  have h2 : (l.filter p).headD d ∈ l.filter p := by
    revert h
    cases l.filter p <;> simp
  exact List.mem_filter.1 h2

lemma headD_filter_range {p : ℕ → Bool} {k s : ℕ} (hs : s < k) (hp : p s) :
    ((List.range k).filter p).headD 0 ≤ s ∧ p (((List.range k).filter p).headD 0) = true := by
  refine ⟨?_, (headD_filter_mem (List.mem_range.2 hs) hp 0).2⟩
  have h : s ∈ (List.range k).filter p := List.mem_filter.2 ⟨List.mem_range.2 hs, hp⟩
  have h2 : ((List.range k).filter p).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  revert h h2
  cases (List.range k).filter p with
  | nil => simp
  | cons a l =>
    intro h h2
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact ((List.pairwise_cons.1 h2).1 s h).le

lemma minList_le_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) (big : ℕ) : minList big l ≤ x := by
  unfold minList
  induction l generalizing big with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact (foldl_min_le l (min big x)).trans (min_le_right _ _)
    · exact ih h _

lemma subm_append {x y x' y' : List Bool} (h : x.length = y.length) :
    subm (x ++ x') (y ++ y') = (subm x y && subm x' y') := by
  induction x generalizing y with
  | nil => simp [List.length_eq_zero_iff.1 h.symm]
  | cons a x ih =>
    obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_eq_add_one h.symm
    simp only [List.cons_append, subm_cons, ih (by simpa using h.symm.symm), Bool.and_assoc]

lemma getD_map_range (f : ℕ → ℕ) {k t : ℕ} (ht : t < k) :
    ((List.range k).map f).getD t 0 = f t := by
  simp [List.getD_eq_getElem?_getD, ht]

/-! ### Blocks -/

lemma blockLen_pos (n : ℕ) : 1 ≤ blockLen n := le_max_left _ _

lemma two_pow_blockLen (n : ℕ) : 2 ^ blockLen n ≤ n + 2 := by
  unfold blockLen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases le_total 1 (Nat.log 2 n) with h | h
  · rw [max_eq_right h]
    exact (Nat.pow_log_le_self 2 hn.ne').trans (by omega)
  · rw [max_eq_left h]; omega

lemma blockSize_le (n i : ℕ) : blockSize n i ≤ blockLen n := min_le_left _ _

lemma le_numBlocks_mul (n : ℕ) : n ≤ numBlocks n * blockLen n := by
  have := Nat.lt_div_mul_add (a := n) (b := blockLen n) (blockLen_pos n)
  rw [numBlocks, add_one_mul]; omega

lemma mul_le_of_lt_numBlocks {n i : ℕ} (h : i < numBlocks n) : i * blockLen n ≤ n :=
  (Nat.le_div_iff_mul_le (blockLen_pos n)).1 (Nat.lt_succ_iff.1 h)

/-- Number of available positions before block `i`. -/
def before (n : ℕ) (A : List Bool) (i : ℕ) : ℕ := (A.take (i * blockLen n)).count true

section Block
variable {n S W : ℕ} {A : List Bool}

lemma block_length (hA : A.length = n) (i : ℕ) : (block n A i).length = blockSize n i := by
  simp [block, blockSize, hA]

lemma before_succ (n : ℕ) (A : List Bool) (i : ℕ) :
    before n A (i + 1) = before n A i + (block n A i).count true := by
  rw [before, before, add_one_mul, List.take_add, List.count_append, block]

lemma before_le (n : ℕ) (A : List Bool) (i : ℕ) : before n A i ≤ A.count true :=
  (List.take_sublist _ _).count_le _

lemma before_last (hA : A.length = n) : before n A (numBlocks n) = A.count true := by
  rw [before, List.take_of_length_le (hA ▸ le_numBlocks_mul _)]

lemma blockWeight_eq (n S W : ℕ) (A : List Bool) (i : ℕ) :
    blockWeight n S W A i = W * before n A (i + 1) / S - W * before n A i / S := rfl

lemma round_le (n S W : ℕ) (A : List Bool) (i : ℕ) :
    W * before n A i / S ≤ W * before n A (i + 1) / S :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by rw [before_succ]; omega))

lemma allowed_iff {S W s w : ℕ} : allowed S W s w = true ↔ w * S < W * s + S ∧ W * s < w * S + S := by
  simp [allowed]

/-- The output weight of a block is a rounding of `W s / S`. -/
lemma blockWeight_allowed (hS : 0 < S) (i : ℕ) :
    allowed S W ((block n A i).count true) (blockWeight n S W A i) = true := by
  rw [allowed_iff, blockWeight_eq]
  have h1 := round_le n S W A i
  have h2 := before_succ n A i
  have h3 := Nat.div_add_mod (W * before n A i) S
  have h4 := Nat.div_add_mod (W * before n A (i + 1)) S
  have h5 := Nat.mod_lt (W * before n A i) hS
  have h6 := Nat.mod_lt (W * before n A (i + 1)) hS
  have h7 : W * before n A (i + 1) = W * before n A i + W * (block n A i).count true := by
    rw [h2, mul_add]
  rw [Nat.sub_mul, mul_comm _ S, mul_comm _ S]
  have h8 := Nat.mul_le_mul_left S h1
  omega

/-- The rounding rule from the source: the allowed weights are the rounding down and the rounding
up of `W s / S`. -/
lemma allowed_iff_floor_ceil (hS : 0 < S) (s w : ℕ) :
    allowed S W s w = true ↔ w = ⌊(W * s : ℝ) / S⌋₊ ∨ w = ⌈(W * s : ℝ) / S⌉₊ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h0 : (0 : ℝ) ≤ (W * s : ℝ) / S := by positivity
  have h1 : allowed S W s w = true ↔ (w : ℝ) < (W * s : ℝ) / S + 1 ∧ (W * s : ℝ) / S < w + 1 := by
    rw [allowed_iff, div_lt_iff₀ hS', ← sub_lt_iff_lt_add, lt_div_iff₀ hS', add_one_mul,
      sub_one_mul, sub_lt_iff_lt_add]
    norm_cast
  rw [h1]
  have h2 := Nat.floor_le h0
  have h3 := Nat.lt_floor_add_one ((W * s : ℝ) / S)
  have h4 := Nat.le_ceil ((W * s : ℝ) / S)
  have h5 := Nat.ceil_lt_add_one h0
  constructor
  · rintro ⟨h6, h7⟩
    have h8 : w ≤ ⌈(W * s : ℝ) / S⌉₊ := by
      have : (w : ℝ) < ⌈(W * s : ℝ) / S⌉₊ + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have h9 : ⌊(W * s : ℝ) / S⌋₊ ≤ w := by
      have : (⌊(W * s : ℝ) / S⌋₊ : ℝ) < w + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have := Nat.ceil_le_floor_add_one ((W * s : ℝ) / S)
    omega
  · rintro (rfl | rfl) <;> constructor <;> linarith

lemma leastState_spec {b s w : ℕ} (hWS : W ≤ S) (hs : s ≤ b)
    (h : allowed S W s w = true) :
    leastState S W b w ≤ s ∧ allowed S W (leastState S W b w) w = true ∧
      w ≤ leastState S W b w := by
  obtain ⟨h1, h2⟩ := headD_filter_range (p := fun s => allowed S W s w) (k := b + 1)
    (by omega) h
  refine ⟨h1, h2, ?_⟩
  change allowed S W (leastState S W b w) w = true at h2
  rw [allowed_iff] at h2
  have h3 := Nat.mul_le_mul_right (leastState S W b w) hWS
  have h4 : w * S < (leastState S W b w + 1) * S := by nlinarith
  exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right h4)

lemma leastState_block (hA : A.length = n) (hc : A.count true = S) (hWS : W ≤ S) (i : ℕ) :
    leastState S W (blockSize n i) (blockWeight n S W A i) ≤ (block n A i).count true ∧
      blockWeight n S W A i ≤ leastState S W (blockSize n i) (blockWeight n S W A i) := by
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · subst h0
    have h1 : blockWeight n 0 W A i = 0 := by simp [blockWeight]
    have h2 : leastState 0 W (blockSize n i) 0 = 0 := by simp [leastState, allowed]
    rw [h1, h2]; simp
  · have h := leastState_spec (b := blockSize n i) hWS
      (block_length hA i ▸ List.count_le_length) (blockWeight_allowed (n := n) (A := A) hS i)
    exact ⟨h.1, h.2.2⟩

/-! ### The words written in the blocks -/

lemma offset_succ (n S W : ℕ) (A : List Bool) (i : ℕ) :
    offset n S W A (i + 1) = offset n S W A i + pieceLen n S W A i := by
  simp [offset, List.range_succ]

lemma offset_mono (n S W : ℕ) (A : List Bool) : Monotone (offset n S W A) :=
  monotone_nat_of_le_succ fun i => by rw [offset_succ]; omega

lemma piece_length (n S W : ℕ) (A m : List Bool) {i : ℕ} (hi : i < numBlocks n) :
    (piece n S W A m i).length = pieceLen n S W A i := by
  have h1 := offset_mono n S W A (Nat.succ_le_iff.2 hi)
  rw [Nat.succ_eq_add_one, offset_succ] at h1
  simp only [piece, List.length_take, List.length_drop, List.length_append, List.length_replicate]
  omega

lemma blockWord_spec (hA : A.length = n) (hc : A.count true = S) (hWS : W ≤ S) (m : List Bool)
    {i : ℕ} (hi : i < numBlocks n) :
    (blockWord n S W A m i).length = blockSize n i ∧
      (blockWord n S W A m i).count true = blockWeight n S W A i ∧
      subm (blockWord n S W A m i) (block n A i) = true ∧
      label n S W (blockSize n i) (blockWeight n S W A i) (blockWord n S W A m i) =
        piece n S W A m i := by
  obtain ⟨h1, h2⟩ := leastState_block (n := n) hA hc hWS i
  have hbl := block_length hA i
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := layer_surjective (blockLen_pos n) (two_pow_blockLen n)
    (blockSize_le n i) (h1.trans (hbl ▸ List.count_le_length)) h2 hbl h1
    (piece_length n S W A m hi)
  have hN : 2 ^ blockSize n i ≤ n + 2 :=
    (Nat.pow_le_pow_right (by norm_num) (blockSize_le n i)).trans (two_pow_blockLen n)
  have h := headD_filter_mem (l := words (n + 2) (blockSize n i)) (p := fun x =>
    decide (x.count true = blockWeight n S W A i) && (subm x (block n A i) &&
      decide (label n S W (blockSize n i) (blockWeight n S W A i) x = piece n S W A m i)))
    ((mem_words hN).2 hx1) (by
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hx2, hx3, hx4⟩) []
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact ⟨length_of_mem_words h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The first `k` blocks of a concatenation of words of the right lengths. -/
lemma flatMap_length {z : ℕ → List Bool} {K : ℕ} (hz : ∀ i < K, (z i).length = blockSize n i)
    {k : ℕ} (hk : k ≤ K) : ((List.range k).flatMap z).length = min (k * blockLen n) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hz k (by omega), blockSize,
      add_one_mul]
    omega

lemma block_flatMap {z : ℕ → List Bool} (hz : ∀ i < numBlocks n, (z i).length = blockSize n i)
    {i : ℕ} (hi : i < numBlocks n) : block n ((List.range (numBlocks n)).flatMap z) i = z i := by
  have hin := mul_le_of_lt_numBlocks hi
  suffices h : ∀ k, i + 1 ≤ k → k ≤ numBlocks n → block n ((List.range k).flatMap z) i = z i from
    h _ hi le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have h1 := flatMap_length hz (k := i) hi.le
    have h2 := (hz i hi).le.trans (blockSize_le n i)
    rw [min_eq_left hin] at h1
    rw [block, List.range_succ, List.flatMap_append, List.drop_append_of_le_length h1.ge,
      List.drop_of_length_le h1.le]
    simpa using List.take_of_length_le h2
  | succ k hk ih =>
    intro hk2
    have h1 := flatMap_length hz (k := k) (by omega)
    have h2 : i * blockLen n + blockLen n ≤ k * blockLen n := by
      rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hk
    have h3 := hz k (by omega)
    rw [← ih (by omega), block, block, List.range_succ, List.flatMap_append,
      List.drop_append_of_le_length (by omega), List.take_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_drop, h1]
    rcases le_total (k * blockLen n) n with h | h
    · rw [min_eq_left h, show blockLen n - (k * blockLen n - i * blockLen n) = 0 by omega]; simp
    · have : z k = [] := List.length_eq_zero_iff.1 (by rw [h3, blockSize]; omega)
      simp [this]

/-! ### The number of message bits -/

lemma messageBits_le_offset (hA : A.length = n) (hc : A.count true = S) (hWS : W ≤ S) :
    messageBits n S W ≤ offset n S W A (numBlocks n) := by
  unfold messageBits
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · simp [show W = 0 by omega]
  cases decide (W = 0) || decide (W = S)
  · suffices h : ∀ i, (row n S W i).getD (before n A i) 0 ≤ offset n S W A i by
      have := h (numBlocks n)
      rwa [before_last hA, hc] at this
    intro i
    induction i with
    | zero => simp [row, before, offset]
    | succ i ih =>
      have h1 := before_le n A (i + 1)
      have h2 := before_succ n A i
      have h3 : (block n A i).count true ≤ blockSize n i :=
        block_length hA i ▸ List.count_le_length
      have h4 := blockWeight_allowed (n := n) (W := W) (A := A) hS i
      rw [row, getD_map_range _ (by omega), offset_succ]
      refine (minList_le_of_mem (List.mem_map.2 ⟨(block n A i).count true, ?_, rfl⟩) _).trans ?_
      · rw [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, h3⟩
      · rw [show before n A (i + 1) - (block n A i).count true = before n A i by omega]
        refine Nat.add_le_add ih (minList_le_of_mem (List.mem_map.2
          ⟨blockWeight n S W A i, ?_, rfl⟩) _)
        rw [List.mem_filter, List.mem_range]
        have h5 := leastState_block (n := n) hA hc hWS i
        exact ⟨by omega, h4⟩
  · simp

/-- **Correctness on masks.** -/
theorem encode_spec (hA : A.length = n) (hc : A.count true = S) (hWS : W ≤ S) {m : List Bool}
    (hm : m.length = messageBits n S W) :
    (encode n S W A m).length = n ∧ (encode n S W A m).count true = W ∧
      subm (encode n S W A m) A = true ∧ decode n S W (encode n S W A m) = m := by
  have hz := fun i hi => blockWord_spec (n := n) hA hc hWS m (i := i) hi
  have hz1 := fun i hi => (hz i hi).1
  have hlen := flatMap_length hz1 le_rfl
  rw [min_eq_right (le_numBlocks_mul n)] at hlen
  refine ⟨hlen, ?_, ?_, ?_⟩
  · have h : ∀ k ≤ numBlocks n, ((List.range k).flatMap (blockWord n S W A m)).count true =
        W * before n A k / S := by
      intro k
      induction k with
      | zero => simp [before]
      | succ k ih =>
        intro hk
        have h1 := round_le n S W A k
        rw [List.range_succ, List.flatMap_append, List.count_append, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, (hz k (by omega)).2.1,
          blockWeight_eq]
        omega
    refine (h _ le_rfl).trans ?_
    rw [before_last hA, hc]
    rcases Nat.eq_zero_or_pos S with rfl | hS
    · simp; omega
    · exact Nat.mul_div_cancel _ hS
  · have h : ∀ k ≤ numBlocks n, subm ((List.range k).flatMap (blockWord n S W A m))
        (A.take (k * blockLen n)) = true := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, add_one_mul, List.take_add, subm_append,
          ih (by omega)]
        · simpa [block] using (hz k (by omega)).2.2.1
        · rw [flatMap_length hz1 (by omega), List.length_take, hA]
    have := h _ le_rfl
    rwa [List.take_of_length_le (hA ▸ le_numBlocks_mul _)] at this
  · have h1 : ((List.range (numBlocks n)).flatMap fun i => label n S W (blockSize n i)
        ((block n (encode n S W A m) i).count true) (block n (encode n S W A m) i)) =
        (List.range (numBlocks n)).flatMap fun i => piece n S W A m i := by
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      rw [encode, block_flatMap hz1 hi, (hz i hi).2.1, (hz i hi).2.2.2]
    have h2 : messageBits n S W ≤ ((List.range (numBlocks n)).map (pieceLen n S W A)).sum :=
      messageBits_le_offset hA hc hWS
    rw [decode, h1]
    unfold piece
    unfold offset
    rw [flatMap_slices, List.take_append_of_le_length, List.take_take, min_eq_left h2,
      List.take_append_of_le_length hm.ge, List.take_of_length_le hm.le]
    simp only [List.length_take, List.length_append, List.length_replicate]
    omega

end Block

end ConstantWeightStrongWom
