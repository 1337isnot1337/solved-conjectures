import Conjectures.ConstantWeightStrongWom.PolyTime

/-!
# The algorithms and their running time

This file contains the code construction, the encoder and the decoder as ordinary recursive
definitions, together with proofs that all of them are `PolyTime`.  Masks are lists of Booleans.
-/

namespace ConstantWeightStrongWom

/-! ### Local tables -/

/-- All binary words of length `b`, provided that there are at most `N` of them.  The list is cut
off after `N` words. -/
def words (N : ℕ) : ℕ → List (List Bool)
  | 0 => [[]]
  | b + 1 => ((words N b).flatMap fun x => [false :: x, true :: x]).take N

/-- Boolean test for `x ⊆ y` on masks. -/
def subm (x y : List Bool) : Bool :=
  (List.range x.length).all fun i => !(x.getD i false) || y.getD i false

/-- Number of words of length `u` and weight `w`, computed by enumeration. -/
def volume (N u w : ℕ) : ℕ := ((words N u).filter fun x => decide (x.count true = w)).length

/-- Number `j` of label bits when every `u`-set must see all labels on its `w`-subsets. -/
def labelBits (N L u w : ℕ) : ℕ := Nat.log 2 (volume N u w / (4 * L))

/-- Integer upper bound for `D (1 - 1/Q)^a`. -/
def phi (Q D : ℕ) : ℕ → ℕ
  | 0 => D
  | a + 1 => phi Q D a - phi Q D a / Q

/-- A partial labeling, listed as pairs (word, label). -/
abbrev Table := List (List Bool × List Bool)

/-- Some word below the state `U` already has the label `c`. -/
def witnessed (T : Table) (U c : List Bool) : Bool :=
  T.any fun p => subm p.1 U && decide (p.2 = c)

/-- The potential of the partial labeling `T` when the words in `r` are still unlabeled: the sum
over the states `U` and the labels `c` missing at `U` of `phi`, evaluated at the number of
unlabeled words below `U`. -/
def potential (colors states : List (List Bool)) (D : ℕ) (T : Table) (r : List (List Bool)) : ℕ :=
  (states.map fun U => (colors.map fun c =>
    bif witnessed T U c then 0
    else phi colors.length D (r.filter fun x => subm x U).length).sum).sum

/-- The first label for `x` that does not increase the potential. -/
def pick (colors states : List (List Bool)) (D : ℕ) (T : Table) (r : List (List Bool))
    (x : List Bool) : List Bool :=
  (colors.filter fun c =>
    decide (potential colors states D (T ++ [(x, c)]) r.tail ≤
      potential colors states D T r)).headD []

/-- Label one more word. -/
def labelStep (colors states : List (List Bool)) (D : ℕ) (s : Table × List (List Bool))
    (x : List Bool) : Table × List (List Bool) :=
  (s.1 ++ [(x, pick colors states D s.1 s.2 x)], s.2.tail)

/-- The label table for the words of length `b` and weight `w`, with respect to all states of
weight `u`. -/
def layer (N L b u w : ℕ) : Table :=
  (((words N b).filter fun x => decide (x.count true = w)).foldl
    (labelStep (words N (labelBits N L u w))
      ((words N b).filter fun x => decide (x.count true = u)) (2 * (N * N * N)))
    ([], (words N b).filter fun x => decide (x.count true = w))).1

/-- Read a label from a table. -/
def lookup (T : Table) (x : List Bool) : List Bool :=
  ((T.filter fun p => decide (p.1 = x)).headD ([], [])).2

/-! ### The global code -/

/-- `w` is the rounding down or the rounding up of `W s / S`. -/
def allowed (S W s w : ℕ) : Bool := decide (w * S < W * s + S) && decide (W * s < w * S + S)

/-- The least `s ≤ b` for which the output weight `w` is allowed. -/
def leastState (S W b w : ℕ) : ℕ := ((List.range (b + 1)).filter fun s => allowed S W s w).headD 0

/-- Length of the blocks. -/
def blockLen (n : ℕ) : ℕ := max 1 (Nat.log 2 n)

/-- Number of blocks; the last one can be empty. -/
def numBlocks (n : ℕ) : ℕ := n / blockLen n + 1

/-- Length of block `i`. -/
def blockSize (n i : ℕ) : ℕ := min (blockLen n) (n - i * blockLen n)

/-- Block `i` of a mask. -/
def block (n : ℕ) (x : List Bool) (i : ℕ) : List Bool := (x.drop (i * blockLen n)).take (blockLen n)

/-- The number of label bits of a block of length `b` with output weight `w`. -/
def bits (n S W b w : ℕ) : ℕ := labelBits (n + 2) (blockLen n) (leastState S W b w) w

/-- The label of a block with output weight `w`. -/
def label (n S W b w : ℕ) (x : List Bool) : List Bool :=
  lookup (layer (n + 2) (blockLen n) b (leastState S W b w) w) x

/-- Minimum of the list and `big`. -/
def minList (big : ℕ) (l : List ℕ) : ℕ := l.foldl (fun s x => min s x) big

/-- The least number of label bits of a block of length `b` with `s` available positions, over the
allowed output weights.  The minimum is cut off at `n`. -/
def cost (n S W b s : ℕ) : ℕ :=
  minList n (((List.range (b + 1)).filter fun w => allowed S W s w).map fun w => bits n S W b w)

/-- Dynamic program: entry `t` of row `i` is the least total cost of the first `i` blocks when they
contain `t` available positions.  All values are cut off at `n`, which also stands for infinity. -/
def row (n S W : ℕ) : ℕ → List ℕ
  | 0 => (List.range (S + 1)).map fun t => bif decide (t = 0) then 0 else n
  | i + 1 => (List.range (S + 1)).map fun t => minList n
      (((List.range (t + 1)).filter fun s => decide (s ≤ blockSize n i)).map fun s =>
        (row n S W i).getD (t - s) 0 + cost n S W (blockSize n i) s)

/-- The number of message bits. -/
def messageBits (n S W : ℕ) : ℕ :=
  bif decide (W = 0) || decide (W = S) then 0 else (row n S W (numBlocks n)).getD S 0

/-- Output weight of block `i`: successive differences of `⌊W σ / S⌋`, where `σ` counts the
available positions in the initial blocks. -/
def blockWeight (n S W : ℕ) (A : List Bool) (i : ℕ) : ℕ :=
  W * (A.take ((i + 1) * blockLen n)).count true / S -
    W * (A.take (i * blockLen n)).count true / S

/-- Number of label bits of block `i`. -/
def pieceLen (n S W : ℕ) (A : List Bool) (i : ℕ) : ℕ :=
  bits n S W (blockSize n i) (blockWeight n S W A i)

/-- Number of label bits before block `i`. -/
def offset (n S W : ℕ) (A : List Bool) (i : ℕ) : ℕ :=
  ((List.range i).map fun k => pieceLen n S W A k).sum

/-- The part of the zero-padded message assigned to block `i`. -/
def piece (n S W : ℕ) (A m : List Bool) (i : ℕ) : List Bool :=
  ((m ++ List.replicate (offset n S W A (numBlocks n)) false).drop (offset n S W A i)).take
    (pieceLen n S W A i)

/-- The word written in block `i`: the first available word of the right weight and label. -/
def blockWord (n S W : ℕ) (A m : List Bool) (i : ℕ) : List Bool :=
  ((words (n + 2) (blockSize n i)).filter fun x =>
    decide (x.count true = blockWeight n S W A i) && (subm x (block n A i) &&
      decide (label n S W (blockSize n i) (blockWeight n S W A i) x = piece n S W A m i))).headD []

/-- The encoder: `A` is the mask of the available positions and `m` the message. -/
def encode (n S W : ℕ) (A m : List Bool) : List Bool :=
  (List.range (numBlocks n)).flatMap fun i => blockWord n S W A m i

/-- The decoder: it sees the parameters and the written mask only. -/
def decode (n S W : ℕ) (y : List Bool) : List Bool :=
  (((List.range (numBlocks n)).flatMap fun i =>
    label n S W (blockSize n i) ((block n y i).count true) (block n y i)) ++
      List.replicate (messageBits n S W) false).take (messageBits n S W)

/-! ### Sizes -/

lemma words_length_le (N b : ℕ) : (words N b).length ≤ N + 1 := by
  cases b with
  | zero => simp [words]
  | succ b => simp only [words, List.length_take]; omega

lemma length_of_mem_words {N b : ℕ} {x : List Bool} (h : x ∈ words N b) : x.length = b := by
  induction b generalizing x with
  | zero => simp [words] at h; simp [h]
  | succ b ih =>
    have h := List.mem_of_mem_take h
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨y, hy, rfl | rfl⟩ := h <;> simp [ih hy]

lemma phi_le (Q D a : ℕ) : phi Q D a ≤ D := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => exact (Nat.sub_le _ _).trans ih

lemma foldl_min_le (l : List ℕ) (s : ℕ) : l.foldl (fun s x => min s x) s ≤ s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons x l ih => exact (ih _).trans (min_le_left _ _)

lemma minList_le (big : ℕ) (l : List ℕ) : minList big l ≤ big := foldl_min_le _ _

lemma pick_mem (colors states : List (List Bool)) (D : ℕ) (T : Table) (r : List (List Bool))
    (x : List Bool) : pick colors states D T r x ∈ [] :: colors := by
  unfold pick
  rw [List.headD_eq_head?_getD]
  cases h : (colors.filter fun c => decide (potential colors states D (T ++ [(x, c)]) r.tail ≤
      potential colors states D T r)).head? with
  | none => simp
  | some c =>
    have := (List.mem_filter.1 (List.mem_of_mem_head? h)).1
    simp [this]

lemma labelStep_size (colors states : List (List Bool)) (D : ℕ) (m ws : List (List Bool)) :
    let s := m.foldl (labelStep colors states D) (([], ws) : Table × List (List Bool))
    s.1.length = m.length ∧ (∀ p ∈ s.1, p.1 ∈ m ∧ p.2 ∈ [] :: colors) ∧ s.2.Sublist ws := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m x ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, labelStep]
    refine ⟨by simp [h1], fun p hp => ?_, (List.tail_sublist _).trans h3⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨by simp [(h2 p hp).1], (h2 p hp).2⟩
    · rw [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, pick_mem _ _ _ _ _ _⟩

/-! ### Running time -/

section Time
variable {α : Type} [Enc α]

@[fun_prop]
lemma PolyTime.words {N b : α → ℕ} (hN : PolyTime N) (hb : PolyTime b) :
    PolyTime fun a => words (N a) (b a) := by
  have h := PolyTime.natRec (α := ℕ × ℕ) (F := fun a k => ConstantWeightStrongWom.words a.1 k)
    (n := fun a => a.2) (i := fun _ => [[]])
    (g := fun x => (x.2.2.flatMap fun y => [false :: y, true :: y]).take x.1.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ _ => rfl)
    ((((PolyBound.esize).add (PolyBound.const 1)).mul (((PolyBound.const 4).mul
      PolyBound.esize).add (PolyBound.const 2))).add (PolyBound.const 1)) (fun a k hk => by
      refine (esize_list_le (M := 4 * esize a + 1) fun x hx => ?_).trans ?_
      · have := esize_bits_le x
        rw [length_of_mem_words hx] at this
        simp only [esize_prod, esize_nat]; omega
      · have : (ConstantWeightStrongWom.words a.1 k).length ≤ esize a + 1 := by
          have := words_length_le a.1 k
          simp only [esize_prod, esize_nat]; omega
        gcongr)
  exact h.comp (hN.prodMk hb)

@[fun_prop]
lemma PolyTime.subm {x y : α → List Bool} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => subm (x a) (y a) := by
  unfold ConstantWeightStrongWom.subm; fun_prop

@[fun_prop]
lemma PolyTime.volume {N u w : α → ℕ} (hN : PolyTime N) (hu : PolyTime u) (hw : PolyTime w) :
    PolyTime fun a => volume (N a) (u a) (w a) := by
  unfold ConstantWeightStrongWom.volume; fun_prop

@[fun_prop]
lemma PolyTime.labelBits {N L u w : α → ℕ} (hN : PolyTime N) (hL : PolyTime L) (hu : PolyTime u)
    (hw : PolyTime w) : PolyTime fun a => labelBits (N a) (L a) (u a) (w a) := by
  unfold ConstantWeightStrongWom.labelBits; fun_prop

@[fun_prop]
lemma PolyTime.phi {Q D k : α → ℕ} (hQ : PolyTime Q) (hD : PolyTime D) (hk : PolyTime k) :
    PolyTime fun a => phi (Q a) (D a) (k a) := by
  have h := PolyTime.natRec (α := (ℕ × ℕ) × ℕ)
    (F := fun a k => ConstantWeightStrongWom.phi a.1.1 a.1.2 k)
    (n := fun a => a.2) (i := fun a => a.1.2)
    (g := fun x => x.2.2 - x.2.2 / x.1.1.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ _ => rfl)
    PolyBound.esize (fun a k hk => by
      have := phi_le a.1.1 a.1.2 k
      simp only [esize_prod, esize_nat]; omega)
  exact h.comp ((hQ.prodMk hD).prodMk hk)

@[fun_prop]
lemma PolyTime.witnessed {T : α → Table} {U c : α → List Bool} (hT : PolyTime T) (hU : PolyTime U)
    (hc : PolyTime c) : PolyTime fun a => witnessed (T a) (U a) (c a) := by
  unfold ConstantWeightStrongWom.witnessed; fun_prop

@[fun_prop]
lemma PolyTime.potential {colors states : α → List (List Bool)} {D : α → ℕ} {T : α → Table}
    {r : α → List (List Bool)} (hc : PolyTime colors) (hs : PolyTime states) (hD : PolyTime D)
    (hT : PolyTime T) (hr : PolyTime r) :
    PolyTime fun a => potential (colors a) (states a) (D a) (T a) (r a) := by
  unfold ConstantWeightStrongWom.potential; fun_prop

@[fun_prop]
lemma PolyTime.pick {colors states : α → List (List Bool)} {D : α → ℕ} {T : α → Table}
    {r : α → List (List Bool)} {x : α → List Bool} (hc : PolyTime colors) (hs : PolyTime states)
    (hD : PolyTime D) (hT : PolyTime T) (hr : PolyTime r) (hx : PolyTime x) :
    PolyTime fun a => pick (colors a) (states a) (D a) (T a) (r a) (x a) := by
  unfold ConstantWeightStrongWom.pick; fun_prop

@[fun_prop]
lemma PolyTime.lookup {T : α → Table} {x : α → List Bool} (hT : PolyTime T) (hx : PolyTime x) :
    PolyTime fun a => lookup (T a) (x a) := by
  unfold ConstantWeightStrongWom.lookup; fun_prop

lemma PolyTime.labelFold {colors states ws : α → List (List Bool)} {D : α → ℕ}
    (hc : PolyTime colors) (hs : PolyTime states) (hw : PolyTime ws) (hD : PolyTime D) :
    PolyTime fun a => (ws a).foldl (labelStep (colors a) (states a) (D a)) ([], ws a) := by
  have hb := ((hw.bound.mul (((hw.bound.add hc.bound).add (PolyBound.const 4)))).add
    hw.bound).add (PolyBound.const 2)
  refine PolyTime.foldl (l := ws) (i := fun a => (([], ws a) : Table × List (List Bool)))
    (g := fun x => (x.2.1.1 ++ [(x.2.2, ConstantWeightStrongWom.pick (colors x.1) (states x.1)
      (D x.1) x.2.1.1 x.2.1.2 x.2.2)], x.2.1.2.tail)) hw (by fun_prop) (by fun_prop) hb ?_
  intro a m hm
  obtain ⟨h1, h2, h3⟩ := labelStep_size (colors a) (states a) (D a) m (ws a)
  change esize (m.foldl (labelStep (colors a) (states a) (D a)) ([], ws a)) ≤ _
  have h4 := esize_sublist h3
  have h5 := esize_list_le (M := esize (ws a) + esize (colors a) + 3) (l := (m.foldl
    (labelStep (colors a) (states a) (D a)) (([], ws a) : Table × List (List Bool))).1) (by
      intro p hp
      have h6 := esize_le_of_mem (hm.subset (h2 p hp).1)
      have h7 := esize_le_of_mem (h2 p hp).2
      simp only [esize_cons, esize_nil] at h7
      simp only [esize_prod]; omega)
  rw [h1] at h5
  change _ ≤ m.length * (esize (ws a) + esize (colors a) + 4) + 1 at h5
  have h6 := Nat.mul_le_mul_right (esize (ws a) + esize (colors a) + 4)
    (hm.length_le.trans (length_le_esize (ws a)))
  simp only [esize_prod]
  omega

@[fun_prop]
lemma PolyTime.layer {N L b u w : α → ℕ} (hN : PolyTime N) (hL : PolyTime L) (hb : PolyTime b)
    (hu : PolyTime u) (hw : PolyTime w) :
    PolyTime fun a => layer (N a) (L a) (b a) (u a) (w a) := by
  unfold ConstantWeightStrongWom.layer
  exact (PolyTime.labelFold (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).fst'

@[fun_prop]
lemma PolyTime.allowed {S W s w : α → ℕ} (hS : PolyTime S) (hW : PolyTime W) (hs : PolyTime s)
    (hw : PolyTime w) : PolyTime fun a => allowed (S a) (W a) (s a) (w a) := by
  unfold ConstantWeightStrongWom.allowed; fun_prop

@[fun_prop]
lemma PolyTime.leastState {S W b w : α → ℕ} (hS : PolyTime S) (hW : PolyTime W) (hb : PolyTime b)
    (hw : PolyTime w) : PolyTime fun a => leastState (S a) (W a) (b a) (w a) := by
  unfold ConstantWeightStrongWom.leastState; fun_prop

@[fun_prop]
lemma PolyTime.blockLen {n : α → ℕ} (hn : PolyTime n) : PolyTime fun a => blockLen (n a) := by
  unfold ConstantWeightStrongWom.blockLen; fun_prop

@[fun_prop]
lemma PolyTime.numBlocks {n : α → ℕ} (hn : PolyTime n) : PolyTime fun a => numBlocks (n a) := by
  unfold ConstantWeightStrongWom.numBlocks; fun_prop

@[fun_prop]
lemma PolyTime.blockSize {n i : α → ℕ} (hn : PolyTime n) (hi : PolyTime i) :
    PolyTime fun a => blockSize (n a) (i a) := by
  unfold ConstantWeightStrongWom.blockSize; fun_prop

@[fun_prop]
lemma PolyTime.block {n i : α → ℕ} {x : α → List Bool} (hn : PolyTime n) (hx : PolyTime x)
    (hi : PolyTime i) : PolyTime fun a => block (n a) (x a) (i a) := by
  unfold ConstantWeightStrongWom.block; fun_prop

@[fun_prop]
lemma PolyTime.bits {n S W b w : α → ℕ} (hn : PolyTime n) (hS : PolyTime S) (hW : PolyTime W)
    (hb : PolyTime b) (hw : PolyTime w) :
    PolyTime fun a => bits (n a) (S a) (W a) (b a) (w a) := by
  unfold ConstantWeightStrongWom.bits; fun_prop

@[fun_prop]
lemma PolyTime.label {n S W b w : α → ℕ} {x : α → List Bool} (hn : PolyTime n) (hS : PolyTime S)
    (hW : PolyTime W) (hb : PolyTime b) (hw : PolyTime w) (hx : PolyTime x) :
    PolyTime fun a => label (n a) (S a) (W a) (b a) (w a) (x a) := by
  unfold ConstantWeightStrongWom.label; fun_prop

@[fun_prop]
lemma PolyTime.minList {big : α → ℕ} {l : α → List ℕ} (hb : PolyTime big) (hl : PolyTime l) :
    PolyTime fun a => minList (big a) (l a) := by
  unfold ConstantWeightStrongWom.minList
  exact PolyTime.foldl (l := l) (i := big) (g := fun x => min x.2.1 x.2.2) hl hb (by fun_prop)
    hb.bound (fun a m _ => by
      have := foldl_min_le m (big a)
      simp only [esize_nat]; omega)

@[fun_prop]
lemma PolyTime.cost {n S W b s : α → ℕ} (hn : PolyTime n) (hS : PolyTime S) (hW : PolyTime W)
    (hb : PolyTime b) (hs : PolyTime s) :
    PolyTime fun a => cost (n a) (S a) (W a) (b a) (s a) := by
  unfold ConstantWeightStrongWom.cost; fun_prop

lemma row_length (n S W i : ℕ) : (row n S W i).length = S + 1 := by cases i <;> simp [row]

lemma row_le {n S W i x : ℕ} (h : x ∈ row n S W i) : x ≤ n := by
  cases i with
  | zero =>
    simp only [row, List.mem_map] at h
    obtain ⟨t, _, rfl⟩ := h
    cases decide (t = 0) <;> simp
  | succ i =>
    simp only [row, List.mem_map] at h
    obtain ⟨t, _, rfl⟩ := h
    exact minList_le _ _

@[fun_prop]
lemma PolyTime.row {n S W i : α → ℕ} (hn : PolyTime n) (hS : PolyTime S) (hW : PolyTime W)
    (hi : PolyTime i) : PolyTime fun a => row (n a) (S a) (W a) (i a) := by
  have h := PolyTime.natRec (α := (ℕ × ℕ × ℕ) × ℕ)
    (F := fun a k => ConstantWeightStrongWom.row a.1.1 a.1.2.1 a.1.2.2 k)
    (n := fun a => a.2)
    (i := fun a => (List.range (a.1.2.1 + 1)).map fun t => bif decide (t = 0) then 0 else a.1.1)
    (g := fun x => (List.range (x.1.1.2.1 + 1)).map fun t =>
      ConstantWeightStrongWom.minList x.1.1.1
        (((List.range (t + 1)).filter fun s => decide
          (s ≤ ConstantWeightStrongWom.blockSize x.1.1.1 x.2.1)).map fun s =>
          x.2.2.getD (t - s) 0 +
            ConstantWeightStrongWom.cost x.1.1.1 x.1.1.2.1 x.1.1.2.2
              (ConstantWeightStrongWom.blockSize x.1.1.1 x.2.1) s))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ _ => rfl)
    ((PolyBound.esize.mul (PolyBound.esize.add (PolyBound.const 1))).add (PolyBound.const 1))
    (fun a k _ => by
      refine (esize_list_le (M := esize a) fun x hx => ?_).trans ?_
      · have := row_le hx
        simp only [esize_prod, esize_nat]; omega
      · rw [row_length]
        have : a.1.2.1 + 1 ≤ esize a := by simp only [esize_prod, esize_nat]; omega
        gcongr)
  exact h.comp ((hn.prodMk (hS.prodMk hW)).prodMk hi)

@[fun_prop]
lemma PolyTime.messageBits {n S W : α → ℕ} (hn : PolyTime n) (hS : PolyTime S)
    (hW : PolyTime W) : PolyTime fun a => messageBits (n a) (S a) (W a) := by
  unfold ConstantWeightStrongWom.messageBits; fun_prop

@[fun_prop]
lemma PolyTime.blockWeight {n S W i : α → ℕ} {A : α → List Bool} (hn : PolyTime n)
    (hS : PolyTime S) (hW : PolyTime W) (hA : PolyTime A) (hi : PolyTime i) :
    PolyTime fun a => blockWeight (n a) (S a) (W a) (A a) (i a) := by
  unfold ConstantWeightStrongWom.blockWeight; fun_prop

@[fun_prop]
lemma PolyTime.pieceLen {n S W i : α → ℕ} {A : α → List Bool} (hn : PolyTime n)
    (hS : PolyTime S) (hW : PolyTime W) (hA : PolyTime A) (hi : PolyTime i) :
    PolyTime fun a => pieceLen (n a) (S a) (W a) (A a) (i a) := by
  unfold ConstantWeightStrongWom.pieceLen; fun_prop

@[fun_prop]
lemma PolyTime.offset {n S W i : α → ℕ} {A : α → List Bool} (hn : PolyTime n)
    (hS : PolyTime S) (hW : PolyTime W) (hA : PolyTime A) (hi : PolyTime i) :
    PolyTime fun a => offset (n a) (S a) (W a) (A a) (i a) := by
  unfold ConstantWeightStrongWom.offset; fun_prop

@[fun_prop]
lemma PolyTime.piece {n S W i : α → ℕ} {A m : α → List Bool} (hn : PolyTime n)
    (hS : PolyTime S) (hW : PolyTime W) (hA : PolyTime A) (hm : PolyTime m) (hi : PolyTime i) :
    PolyTime fun a => piece (n a) (S a) (W a) (A a) (m a) (i a) := by
  unfold ConstantWeightStrongWom.piece; fun_prop

@[fun_prop]
lemma PolyTime.blockWord {n S W i : α → ℕ} {A m : α → List Bool} (hn : PolyTime n)
    (hS : PolyTime S) (hW : PolyTime W) (hA : PolyTime A) (hm : PolyTime m) (hi : PolyTime i) :
    PolyTime fun a => blockWord (n a) (S a) (W a) (A a) (m a) (i a) := by
  unfold ConstantWeightStrongWom.blockWord; fun_prop

@[fun_prop]
lemma PolyTime.encode {n S W : α → ℕ} {A m : α → List Bool} (hn : PolyTime n)
    (hS : PolyTime S) (hW : PolyTime W) (hA : PolyTime A) (hm : PolyTime m) :
    PolyTime fun a => encode (n a) (S a) (W a) (A a) (m a) := by
  unfold ConstantWeightStrongWom.encode; fun_prop

@[fun_prop]
lemma PolyTime.decode {n S W : α → ℕ} {y : α → List Bool} (hn : PolyTime n)
    (hS : PolyTime S) (hW : PolyTime W) (hy : PolyTime y) :
    PolyTime fun a => decode (n a) (S a) (W a) (y a) := by
  unfold ConstantWeightStrongWom.decode; fun_prop

end Time

end ConstantWeightStrongWom
