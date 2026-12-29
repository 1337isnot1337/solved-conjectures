import Conjectures.ConstantWeightStrongWom.Rate

/-!
# Efficient constant-weight strong write-once memory codes

En Gad, Yaakobi, Jiang and Bruck define constant-weight strong write-once memory codes: the state is
an arbitrary set of `S` available positions among `n`, the encoder writes exactly `W` of them, and
the decoder recovers the message from the written set alone.  This file states the results for the
uniform code with `messageBits n S W` message bits, encoder `encode` and decoder `decode`:

* `efficient_code`: correctness, and programs whose running time is polynomial in `n`;
* `messageBits_bounds`: the lower bound with error term `O(n log log n / log n)` and the upper
  bound `log₂ (S.choose W)`;
* `rate_tendsto` and `rate_optimal`: the limiting rate, and its optimality among all codes;
* `local_labeling`: the labeling of one weight layer of a short block, in time `2 ^ O(L)`;
* `efficient_cooling_code`, `cooling_rate_tendsto` and `cooling_rate_optimal`: the consequences for
  low-power cooling codes.

The programs belong to the language `Prog` in `ConstantWeightStrongWom.PolyTime`, whose cost
function charges every instruction for the full size of its input and its output.
-/

namespace ConstantWeightStrongWom

open Real Filter Topology Finset
open Enc (enc)

/-! ### Codes as maps on sets -/

/-- A constant-weight strong write-once memory code with message set `M`: for every state `A` of `S`
available positions and every message, exactly `W` positions of `A` are written, and the written set
determines the message. -/
def IsStrongCode (n S W : ℕ) {M : Type} (e : Finset (Fin n) → M → Finset (Fin n))
    (d : Finset (Fin n) → M) : Prop :=
  ∀ A : Finset (Fin n), A.card = S → ∀ m : M, e A m ⊆ A ∧ (e A m).card = W ∧ d (e A m) = m

/-- A low-power cooling code with message set `M`: for every set `F` of `t` forbidden positions and
every message, at most `w` positions are written, all of them outside `F`, and the written set
determines the message. -/
def IsCoolingCode (n t w : ℕ) {M : Type} (e : Finset (Fin n) → M → Finset (Fin n))
    (d : Finset (Fin n) → M) : Prop :=
  ∀ F : Finset (Fin n), F.card = t → ∀ m : M,
    Disjoint (e F m) F ∧ (e F m).card ≤ w ∧ d (e F m) = m

/-- The mask of a set. -/
def maskOf {n : ℕ} (A : Finset (Fin n)) : List Bool := List.ofFn fun i => decide (i ∈ A)

/-- The set with a given mask. -/
def setOf (n : ℕ) (x : List Bool) : Finset (Fin n) := univ.filter fun i => x.getD i false = true

lemma maskOf_length {n : ℕ} (A : Finset (Fin n)) : (maskOf A).length = n := by simp [maskOf]

lemma maskOf_getD {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (maskOf A).getD i false = decide (i ∈ A) := by
  simp [maskOf, List.getD_eq_getElem?_getD]

lemma mem_setOf {n : ℕ} {x : List Bool} {i : Fin n} : i ∈ setOf n x ↔ x.getD i false = true := by
  simp [setOf]

lemma maskOf_setOf {n : ℕ} {x : List Bool} (hx : x.length = n) : maskOf (setOf n x) = x := by
  subst hx
  refine List.ext_getElem (maskOf_length _) fun i h1 h2 => ?_
  simp [maskOf, setOf, List.getD_eq_getElem?_getD]

lemma card_eq_count {n : ℕ} (A : Finset (Fin n)) : (maskOf A).count true = A.card := by
  have h : ∀ l : List Bool, l.count true = (l.map fun b => if b = true then 1 else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [ih]; omega
  rw [h, maskOf, List.map_ofFn, List.sum_ofFn]
  simp

/-- The encoder on sets. -/
def setEncode (n S W : ℕ) (A : Finset (Fin n)) (m : Fin (messageBits n S W) → Bool) :
    Finset (Fin n) := setOf n (encode n S W (maskOf A) (List.ofFn m))

/-- The decoder on sets. -/
def setDecode (n S W : ℕ) (X : Finset (Fin n)) : Fin (messageBits n S W) → Bool :=
  fun i => (decode n S W (maskOf X)).getD i false

/-- The code of this file is a constant-weight strong write-once memory code. -/
theorem isStrongCode {n S W : ℕ} (hWS : W ≤ S) :
    IsStrongCode n S W (setEncode n S W) (setDecode n S W) := by
  intro A hA m
  obtain ⟨h1, h2, h3, h4⟩ := encode_spec (m := List.ofFn m) (maskOf_length A)
    ((card_eq_count A).trans hA) hWS (by simp)
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · have := subm_iff.1 h3 i (mem_setOf.1 hi)
    rw [maskOf_getD] at this
    simpa using this
  · rw [← card_eq_count, setEncode, maskOf_setOf h1, h2]
  · funext i
    rw [setDecode, setEncode, maskOf_setOf h1, h4]
    simp [List.getD_eq_getElem?_getD]

/-- **Converse.**  One state allows only `S.choose W` different outputs. -/
theorem card_message_le {n S W : ℕ} (hSn : S ≤ n) {M : Type} [Fintype M]
    {e : Finset (Fin n) → M → Finset (Fin n)} {d : Finset (Fin n) → M}
    (h : IsStrongCode n S W e d) : Fintype.card M ≤ S.choose W := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := S) (by simpa)
  rw [← hA, ← card_powersetCard, ← card_univ]
  refine card_le_card_of_injOn (e A) (fun m _ => ?_) fun m _ m' _ hm => ?_
  · exact mem_coe.2 (mem_powersetCard.2 ⟨(h A hA m).1, (h A hA m).2.1⟩)
  · rw [← (h A hA m).2.2, ← (h A hA m').2.2]
    exact congrArg d hm

/-- The number of message bits is at most `log₂ (S.choose W)`. -/
theorem messageBits_upper {n S W : ℕ} (hWS : W ≤ S) (hSn : S ≤ n) :
    (messageBits n S W : ℝ) ≤ logb 2 (S.choose W) := by
  have h := card_message_le hSn (isStrongCode (n := n) hWS)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast Nat.choose_pos hWS), rpow_natCast]
  exact_mod_cast h

/-! ### Running time -/

/-- All label tables used by the code: entry `w` of entry `b` is the table for the words of length
`b` and weight `w`. -/
def tables (n S W : ℕ) : List (List Table) :=
  (List.range (blockLen n + 1)).map fun b => (List.range (b + 1)).map fun w =>
    layer (n + 2) (blockLen n) b (leastState S W b w) w

/-- The labels used by the encoder and the decoder are read from `tables`. -/
lemma label_eq_tables {n S W b w : ℕ} (hb : b ≤ blockLen n) (hw : w ≤ b) (x : List Bool) :
    label n S W b w x = lookup (((tables n S W).getD b []).getD w []) x := by
  have h1 : b < blockLen n + 1 := by omega
  have h2 : w < b + 1 := by omega
  simp [label, tables, List.getD_eq_getElem?_getD, h1, h2]

lemma decode_length (n S W : ℕ) (y : List Bool) :
    (decode n S W y).length = messageBits n S W := by simp [decode]

lemma messageBits_le (n S W : ℕ) : messageBits n S W ≤ n := by
  unfold messageBits
  cases decide (W = 0) || decide (W = S)
  · rw [Bool.cond_false, List.getD_eq_getElem?_getD]
    cases h : (row n S W (numBlocks n))[S]? with
    | none => simp
    | some x => exact row_le (List.mem_of_getElem? h)
  · simp

/-- A polynomial-time function, on arguments whose encoding has size `O(X + 1)`. -/
lemma PolyTime.exists_prog {α β : Type} [Enc α] [Enc β] {f : α → β} (h : PolyTime f) :
    ∃ p : Prog, ∃ C k : ℕ, ∀ (a : α) (X : ℕ), esize a ≤ 18 * X + 18 →
      p.eval (enc a) = enc (f a) ∧ p.time (enc a) ≤ C * (X + 1) ^ k := by
  obtain ⟨p, hp, C, d, hC⟩ := h
  refine ⟨p, C * 19 ^ d, d, fun a X hX => ⟨hp a, (hC a).trans ?_⟩⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  omega

/-- **Main theorem, algorithms.**  Three fixed programs construct the code (its message length and
all label tables), encode and decode.  Their running times are at most `C (n + 1) ^ k`, with
constants independent of `n`, `S`, `W`, the state and the message.  The encoder writes exactly `W`
available positions, and the decoder recovers the message from the parameters and the written
mask. -/
theorem efficient_code :
    ∃ construct encoder decoder : Prog, ∃ C k : ℕ, ∀ n S W : ℕ, W ≤ S → S ≤ n →
      construct.eval (enc (n, S, W)) = enc (messageBits n S W, tables n S W) ∧
      construct.time (enc (n, S, W)) ≤ C * (n + 1) ^ k ∧
      (∀ A m : List Bool, A.length = n → A.count true = S → m.length = messageBits n S W →
        encoder.eval (enc (n, S, W, A, m)) = enc (encode n S W A m) ∧
        encoder.time (enc (n, S, W, A, m)) ≤ C * (n + 1) ^ k ∧
        (encode n S W A m).length = n ∧ (encode n S W A m).count true = W ∧
        (∀ i, (encode n S W A m).getD i false = true → A.getD i false = true) ∧
        decode n S W (encode n S W A m) = m) ∧
      (∀ y : List Bool, y.length = n →
        decoder.eval (enc (n, S, W, y)) = enc (decode n S W y) ∧
        decoder.time (enc (n, S, W, y)) ≤ C * (n + 1) ^ k ∧
        (decode n S W y).length = messageBits n S W) := by
  have h1 : PolyTime fun x : ℕ × ℕ × ℕ =>
      (messageBits x.1 x.2.1 x.2.2, tables x.1 x.2.1 x.2.2) := by
    unfold tables; fun_prop
  have h2 : PolyTime fun x : ℕ × ℕ × ℕ × List Bool × List Bool =>
      encode x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by fun_prop
  have h3 : PolyTime fun x : ℕ × ℕ × ℕ × List Bool =>
      decode x.1 x.2.1 x.2.2.1 x.2.2.2 := by fun_prop
  obtain ⟨p, C₁, k₁, hp⟩ := h1.exists_prog
  obtain ⟨q, C₂, k₂, hq⟩ := h2.exists_prog
  obtain ⟨r, C₃, k₃, hr⟩ := h3.exists_prog
  have hle : ∀ n, C₁ * (n + 1) ^ k₁ ≤ (C₁ + C₂ + C₃) * (n + 1) ^ (k₁ + k₂ + k₃) ∧
      C₂ * (n + 1) ^ k₂ ≤ (C₁ + C₂ + C₃) * (n + 1) ^ (k₁ + k₂ + k₃) ∧
      C₃ * (n + 1) ^ k₃ ≤ (C₁ + C₂ + C₃) * (n + 1) ^ (k₁ + k₂ + k₃) := fun n =>
    ⟨Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)),
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)),
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  refine ⟨p, q, r, C₁ + C₂ + C₃, k₁ + k₂ + k₃, fun n S W hWS hSn => ?_⟩
  obtain ⟨l1, l2, l3⟩ := hle n
  obtain ⟨p1, p2⟩ := hp (n, S, W) n (by simp only [esize_prod, esize_nat]; omega)
  refine ⟨p1, p2.trans l1, fun A m hA hc hm => ?_, fun y hy => ?_⟩
  · have hAs := esize_bits_le A
    have hms := esize_bits_le m
    have hK := messageBits_le n S W
    obtain ⟨q1, q2⟩ := hq (n, S, W, A, m) n (by simp only [esize_prod, esize_nat]; omega)
    obtain ⟨e1, e2, e3, e4⟩ := encode_spec hA hc hWS hm
    exact ⟨q1, q2.trans l2, e1, e2, subm_iff.1 e3, e4⟩
  · have hys := esize_bits_le y
    obtain ⟨r1, r2⟩ := hr (n, S, W, y) n (by simp only [esize_prod, esize_nat]; omega)
    exact ⟨r1, r2.trans l3, decode_length _ _ _ _⟩

/-- **The local labeling.**  For `w ≤ u ≤ b ≤ L` one program, running for at most `C 2 ^ (k L)`
steps, labels all words of length `b` and weight `w` by `j = ⌊log₂ (u.choose w / (4 L))⌋` bits
(`j = 0` when the quotient is less than one) so that every state with at least `u` available
positions contains words with all `2 ^ j` labels. -/
theorem local_labeling :
    ∃ p : Prog, ∃ C k : ℕ, ∀ L b u w : ℕ, 1 ≤ L → b ≤ L → u ≤ b → w ≤ u →
      p.eval (enc (2 ^ L, L, b, u, w)) = enc (layer (2 ^ L) L b u w) ∧
      p.time (enc (2 ^ L, L, b, u, w)) ≤ C * 2 ^ (k * L) ∧
      (∀ x : List Bool, x.length = b → x.count true = w →
        (lookup (layer (2 ^ L) L b u w) x).length = Nat.log 2 (u.choose w / (4 * L))) ∧
      ∀ A c : List Bool, A.length = b → u ≤ A.count true →
        c.length = Nat.log 2 (u.choose w / (4 * L)) →
        ∃ x : List Bool, x.length = b ∧ x.count true = w ∧
          (∀ i, x.getD i false = true → A.getD i false = true) ∧
          lookup (layer (2 ^ L) L b u w) x = c := by
  have h : PolyTime fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      layer x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by fun_prop
  obtain ⟨p, C, k, hp⟩ := h.exists_prog
  refine ⟨p, C * 2 ^ k, k, fun L b u w hL hb hu hw => ?_⟩
  have h1 : L < 2 ^ L := Nat.lt_two_pow_self
  have hu2 : 2 ^ u ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (hu.trans hb)
  have hj := labelBits_eq (L := L) hu2 w
  obtain ⟨p1, p2⟩ := hp (2 ^ L, L, b, u, w) (2 ^ L) (by
    simp only [esize_prod, esize_nat]; omega)
  refine ⟨p1, p2.trans ?_, fun x hx hxw => ?_, fun A c hA hAu hc => ?_⟩
  · rw [mul_assoc, mul_comm k L, pow_mul, ← mul_pow]
    gcongr
    omega
  · rw [← hj]
    refine layer_label_length (Nat.pow_le_pow_right (by norm_num) hb) ?_ hx hxw
    rw [hj]
    refine le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right
      (Nat.div_le_self (u.choose w) (4 * L)))) ?_
    exact (Nat.pow_log_le_self 2 (Nat.choose_pos hw).ne').trans
      ((Nat.choose_le_two_pow _ _).trans hu2)
  · obtain ⟨x, h1, h2, h3, h4⟩ := layer_surjective hL le_rfl hb hu hw hA hAu (hc.trans hj.symm)
    exact ⟨x, h1, h2, subm_iff.1 h3, h4⟩

/-! ### The rate -/

lemma tendsto_floor_div {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊a * n⌋₊ : ℝ) / n) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

lemma floor_le_floor {a b : ℝ} (hab : a ≤ b) (n : ℕ) : ⌊a * n⌋₊ ≤ ⌊b * n⌋₊ :=
  Nat.floor_le_floor (by gcongr)

lemma floor_le_self {b : ℝ} (hb : b ≤ 1) (n : ℕ) : ⌊b * n⌋₊ ≤ n :=
  Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- **Main theorem, number of message bits.**  For fixed `0 < wₓ < wₛ ≤ 1` the message length for
`S = ⌊wₛ n⌋` and `W = ⌊wₓ n⌋` lies between `S H₂(W/S) - O(n log log n / log n)` and
`log₂ (S.choose W)`.  The upper bound holds for all `n`. -/
theorem messageBits_bounds {wₛ wₓ : ℝ} (h0 : 0 < wₓ) (h1 : wₓ < wₛ) (h2 : wₛ ≤ 1) :
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (⌊wₛ * n⌋₊ : ℝ) * H₂ (⌊wₓ * n⌋₊ / ⌊wₛ * n⌋₊) - C * (n * logb 2 (logb 2 n) / logb 2 n) ≤
        messageBits n ⌊wₛ * n⌋₊ ⌊wₓ * n⌋₊) ∧
    ∀ n : ℕ, (messageBits n ⌊wₛ * n⌋₊ ⌊wₓ * n⌋₊ : ℝ) ≤ logb 2 (⌊wₛ * n⌋₊.choose ⌊wₓ * n⌋₊) := by
  have hs : 0 < wₛ := h0.trans h1
  refine ⟨?_, fun n => messageBits_upper (floor_le_floor h1.le n) (floor_le_self h2 n)⟩
  obtain ⟨C, hC, h⟩ := messageBits_asymptotic (δ := wₓ / (2 * wₛ)) (by positivity)
  refine ⟨C, hC, max 4 ⌈2 / wₓ⌉₊, fun n hn => h n _ _ ((le_max_left _ _).trans hn)
    (floor_le_floor h1.le n) (floor_le_self h2 n) ?_⟩
  have h3 : 2 / wₓ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [div_le_iff₀ h0] at h3
  have h4 := Nat.lt_floor_add_one (wₓ * n)
  have h5 := Nat.floor_le (by positivity : 0 ≤ wₛ * n)
  calc wₓ / (2 * wₛ) * ⌊wₛ * n⌋₊ ≤ wₓ / (2 * wₛ) * (wₛ * n) := by gcongr
    _ = wₓ * n / 2 := by field_simp
    _ ≤ ⌊wₓ * n⌋₊ := by linarith

/-- The limiting rate of the code is `wₛ H₂(wₓ / wₛ)`. -/
theorem rate_tendsto {wₛ wₓ : ℝ} (h0 : 0 < wₓ) (h1 : wₓ < wₛ) (h2 : wₛ ≤ 1) :
    Tendsto (fun n : ℕ => (messageBits n ⌊wₛ * n⌋₊ ⌊wₓ * n⌋₊ : ℝ) / n) atTop
      (𝓝 (wₛ * H₂ (wₓ / wₛ))) :=
  tendsto_messageBits h0 h1.le (.of_forall (floor_le_floor h1.le)) (.of_forall (floor_le_self h2))
    (tendsto_floor_div (h0.trans h1).le) (tendsto_floor_div h0.le)
    (.of_forall fun n => messageBits_upper (floor_le_floor h1.le n) (floor_le_self h2 n))

/-- No family of codes has a larger limiting rate: the rate `log₂ |M| / n` of every
constant-weight strong code is at most `wₛ H₂(wₓ / wₛ) + ε` once `n` is large. -/
theorem rate_optimal {wₛ wₓ : ℝ} (h0 : 0 < wₓ) (h1 : wₓ < wₛ) (h2 : wₛ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Type) [Fintype M] (e : Finset (Fin n) → M → Finset (Fin n))
      (d : Finset (Fin n) → M), IsStrongCode n ⌊wₛ * n⌋₊ ⌊wₓ * n⌋₊ e d →
        logb 2 (Fintype.card M) / n ≤ wₛ * H₂ (wₓ / wₛ) + ε := by
  have h := tendsto_logb_choose h0 h1.le (.of_forall (floor_le_floor h1.le))
    (.of_forall (floor_le_self h2)) (tendsto_floor_div (h0.trans h1).le) (tendsto_floor_div h0.le)
    (.of_forall fun n => messageBits_upper (floor_le_floor h1.le n) (floor_le_self h2 n))
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn M _ e d hc
  refine le_trans ?_ hn.le
  have hle := card_message_le (floor_le_self h2 n) hc
  have hpos : (0 : ℝ) < ⌊wₛ * n⌋₊.choose ⌊wₓ * n⌋₊ := by
    exact_mod_cast Nat.choose_pos (floor_le_floor h1.le n)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases Nat.eq_zero_or_pos (Fintype.card M) with h3 | h3
  · rw [h3, Nat.cast_zero, logb_zero]
    exact logb_nonneg (by norm_num)
      (by exact_mod_cast Nat.choose_pos (floor_le_floor h1.le n))
  · exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast h3) (by exact_mod_cast hle)

/-! ### Low-power cooling codes -/

/-- The output weight used for a cooling code. -/
def coolingWeight (n t w : ℕ) : ℕ := min w ((n - t) / 2)

/-- The number of message bits of the cooling code. -/
def coolingBits (n t w : ℕ) : ℕ := messageBits n (n - t) (coolingWeight n t w)

/-- The cooling encoder; `F` is the mask of the forbidden positions. -/
def coolingEncode (n t w : ℕ) (F m : List Bool) : List Bool :=
  encode n (n - t) (coolingWeight n t w) (F.map fun b => !b) m

/-- The cooling decoder. -/
def coolingDecode (n t w : ℕ) (y : List Bool) : List Bool :=
  decode n (n - t) (coolingWeight n t w) y

lemma coolingWeight_le (n t w : ℕ) : coolingWeight n t w ≤ n - t := by
  unfold coolingWeight; omega

/-- **Cooling codes, algorithms.**  Fixed programs encode and decode in time at most
`C (n + 1) ^ k`.  For every set of `t` forbidden positions the encoder writes zero there and has at
most `w` ones; the decoder does not see the forbidden set. -/
theorem efficient_cooling_code :
    ∃ construct encoder decoder : Prog, ∃ C k : ℕ, ∀ n t w : ℕ, t ≤ n → w ≤ n →
      construct.eval (enc (n, t, w)) = enc (coolingBits n t w) ∧
      construct.time (enc (n, t, w)) ≤ C * (n + 1) ^ k ∧
      ∀ F m : List Bool, F.length = n → F.count true = t → m.length = coolingBits n t w →
        encoder.eval (enc (n, t, w, F, m)) = enc (coolingEncode n t w F m) ∧
        encoder.time (enc (n, t, w, F, m)) ≤ C * (n + 1) ^ k ∧
        (coolingEncode n t w F m).length = n ∧ (coolingEncode n t w F m).count true ≤ w ∧
        (∀ i, F.getD i false = true → (coolingEncode n t w F m).getD i false = false) ∧
        decoder.eval (enc (n, t, w, coolingEncode n t w F m)) = enc m ∧
        decoder.time (enc (n, t, w, coolingEncode n t w F m)) ≤ C * (n + 1) ^ k := by
  have h1 : PolyTime fun x : ℕ × ℕ × ℕ => coolingBits x.1 x.2.1 x.2.2 := by
    have h2 : PolyTime fun _ : ℕ × ℕ × ℕ => 2 := PolyTime.const 2
    unfold coolingBits coolingWeight; fun_prop
  have h2 : PolyTime fun x : ℕ × ℕ × ℕ × List Bool × List Bool =>
      coolingEncode x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    unfold coolingEncode coolingWeight; fun_prop
  have h3 : PolyTime fun x : ℕ × ℕ × ℕ × List Bool =>
      coolingDecode x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    unfold coolingDecode coolingWeight; fun_prop
  obtain ⟨p, C₁, k₁, hp⟩ := h1.exists_prog
  obtain ⟨q, C₂, k₂, hq⟩ := h2.exists_prog
  obtain ⟨r, C₃, k₃, hr⟩ := h3.exists_prog
  have hle : ∀ n, C₁ * (n + 1) ^ k₁ ≤ (C₁ + C₂ + C₃) * (n + 1) ^ (k₁ + k₂ + k₃) ∧
      C₂ * (n + 1) ^ k₂ ≤ (C₁ + C₂ + C₃) * (n + 1) ^ (k₁ + k₂ + k₃) ∧
      C₃ * (n + 1) ^ k₃ ≤ (C₁ + C₂ + C₃) * (n + 1) ^ (k₁ + k₂ + k₃) := fun n =>
    ⟨Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)),
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)),
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  refine ⟨p, q, r, C₁ + C₂ + C₃, k₁ + k₂ + k₃, fun n t w ht hw => ?_⟩
  obtain ⟨l1, l2, l3⟩ := hle n
  obtain ⟨p1, p2⟩ := hp (n, t, w) n (by simp only [esize_prod, esize_nat]; omega)
  refine ⟨p1, p2.trans l1, fun F m hF hc hm => ?_⟩
  have hFs := esize_bits_le F
  have hms := esize_bits_le m
  have hK : m.length ≤ n := hm.le.trans (messageBits_le _ _ _)
  obtain ⟨q1, q2⟩ := hq (n, t, w, F, m) n (by simp only [esize_prod, esize_nat]; omega)
  have hcount : ∀ l : List Bool, (l.map fun b => !b).count true + l.count true = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp <;> omega
  have hcF := hcount F
  obtain ⟨e1, e2, e3, e4⟩ := encode_spec (n := n) (S := n - t) (W := coolingWeight n t w)
    (A := F.map fun b => !b) (m := m) (by simpa using hF) (by omega) (coolingWeight_le n t w) hm
  have hys := esize_bits_le (coolingEncode n t w F m)
  have e1' : (coolingEncode n t w F m).length = n := e1
  obtain ⟨r1, r2⟩ := hr (n, t, w, coolingEncode n t w F m) n (by
    simp only [esize_prod, esize_nat]; omega)
  refine ⟨q1, q2.trans l2, e1, ?_, fun i hi => ?_, r1.trans (congrArg enc e4), r2.trans l3⟩
  · exact e2.le.trans (min_le_left _ _)
  · by_contra h
    rw [Bool.not_eq_false] at h
    have h4 := subm_iff.1 e3 i h
    have hiF : i < F.length := by
      by_contra hl
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hl)] at hi
    simp [List.getD_eq_getElem?_getD, hiF] at h4 hi
    rw [hi] at h4; simp at h4

/-- **Converse for cooling codes.** -/
theorem card_cooling_message_le {n t w : ℕ} (ht : t ≤ n) {M : Type} [Fintype M]
    {e : Finset (Fin n) → M → Finset (Fin n)} {d : Finset (Fin n) → M}
    (h : IsCoolingCode n t w e d) :
    Fintype.card M ≤ ∑ j ∈ range (min w (n - t) + 1), (n - t).choose j ∧
      ∑ j ∈ range (min w (n - t) + 1), (n - t).choose j ≤
        (n - t + 1) * (n - t).choose (coolingWeight n t w) := by
  constructor
  · obtain ⟨F, -, hF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t) (by simpa)
    have hFc : Fᶜ.card = n - t := by rw [card_compl, hF, Fintype.card_fin]
    have h1 : Fintype.card M ≤
        ((range (min w (n - t) + 1)).biUnion fun j => Fᶜ.powersetCard j).card := by
      rw [← card_univ]
      refine card_le_card_of_injOn (e F) (fun m _ => ?_) fun m _ m' _ hm => ?_
      · obtain ⟨h2, h3, -⟩ := h F hF m
        have h4 : e F m ⊆ Fᶜ := subset_compl_iff_disjoint_right.2 h2
        have h5 := card_le_card h4
        refine mem_coe.2 (mem_biUnion.2 ⟨(e F m).card, ?_, mem_powersetCard.2 ⟨h4, rfl⟩⟩)
        rw [mem_range]; omega
      · rw [← (h F hF m).2.2, ← (h F hF m').2.2]
        exact congrArg d hm
    refine h1.trans (card_biUnion_le.trans (le_of_eq ?_))
    exact sum_congr rfl fun j _ => by rw [card_powersetCard, hFc]
  · have h1 : ∀ j ∈ range (min w (n - t) + 1),
        (n - t).choose j ≤ (n - t).choose (coolingWeight n t w) := by
      intro j hj
      rw [mem_range] at hj
      unfold coolingWeight
      rcases le_total w ((n - t) / 2) with h2 | h2
      · rw [min_eq_left h2]
        have h3 : ∀ k, j ≤ k → k ≤ (n - t) / 2 → (n - t).choose j ≤ (n - t).choose k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact fun _ => le_rfl
          | succ k hk ih =>
            exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
        exact h3 w (by omega) h2
      · rw [min_eq_right h2]; exact Nat.choose_le_middle _ _
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)

section CoolingRate
variable {t w : ℕ → ℕ} {τ ω : ℝ}

lemma cooling_limits (h1 : τ < 1)
    (ht : Tendsto (fun n => (t n : ℝ) / n) atTop (𝓝 τ))
    (hw : Tendsto (fun n => (w n : ℝ) / n) atTop (𝓝 ω)) :
    (∀ᶠ n in atTop, t n ≤ n) ∧
    Tendsto (fun n => ((n - t n : ℕ) : ℝ) / n) atTop (𝓝 (1 - τ)) ∧
    Tendsto (fun n => (coolingWeight n (t n) (w n) : ℝ) / n) atTop
      (𝓝 (min ω ((1 - τ) / 2))) := by
  have e1 : ∀ᶠ n in atTop, t n ≤ n := by
    filter_upwards [ht.eventually (gt_mem_nhds h1), eventually_gt_atTop 0] with n hn hn0
    rw [div_lt_one (by exact_mod_cast hn0)] at hn
    exact_mod_cast hn.le
  have e2 : Tendsto (fun n => ((n - t n : ℕ) : ℝ) / n) atTop (𝓝 (1 - τ)) := by
    refine (tendsto_const_nhds.sub ht).congr' ?_
    filter_upwards [e1, eventually_gt_atTop 0] with n hn hn0
    have : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hn, sub_div, div_self this]
  have e3 : Tendsto (fun n => (((n - t n) / 2 : ℕ) : ℝ) / n) atTop (𝓝 ((1 - τ) / 2)) := by
    have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h4 := (e2.div_const 2).sub h3
    rw [sub_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 (e2.div_const 2) (fun n => ?_) fun n => ?_
    · have : ((n - t n : ℕ) : ℝ) / 2 - 1 ≤ ((n - t n) / 2 : ℕ) := by
        have : n - t n ≤ 2 * ((n - t n) / 2) + 1 := by omega
        have : ((n - t n : ℕ) : ℝ) ≤ 2 * ((n - t n) / 2 : ℕ) + 1 := by exact_mod_cast this
        linarith
      have := div_le_div_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) n)
      refine le_trans (le_of_eq ?_) this
      ring
    · have : (((n - t n) / 2 : ℕ) : ℝ) ≤ ((n - t n : ℕ) : ℝ) / 2 := Nat.cast_div_le
      have := div_le_div_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) n)
      refine this.trans (le_of_eq ?_)
      ring
  refine ⟨e1, e2, (hw.min e3).congr fun n => ?_⟩
  rw [coolingWeight, Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]

lemma cooling_ratio (h1 : τ < 1) :
    min ω ((1 - τ) / 2) / (1 - τ) = min (ω / (1 - τ)) (1 / 2) := by
  have h : 0 < 1 - τ := by linarith
  rw [← min_div_div_right h.le]
  congr 1
  field_simp

/-- **Cooling codes, attained rate.** -/
theorem cooling_rate_tendsto (h1 : τ < 1) (hω : 0 < ω)
    (ht : Tendsto (fun n => (t n : ℝ) / n) atTop (𝓝 τ))
    (hw : Tendsto (fun n => (w n : ℝ) / n) atTop (𝓝 ω)) :
    Tendsto (fun n => (coolingBits n (t n) (w n) : ℝ) / n) atTop
      (𝓝 ((1 - τ) * H₂ (min (ω / (1 - τ)) (1 / 2)))) := by
  obtain ⟨e1, e2, e3⟩ := cooling_limits h1 ht hw
  have h := tendsto_messageBits (lt_min hω (by linarith)) ((min_le_right _ _).trans (by linarith))
    (.of_forall fun n => coolingWeight_le n (t n) (w n)) (.of_forall fun n => Nat.sub_le n (t n))
    e2 e3 (.of_forall fun n => messageBits_upper (coolingWeight_le _ _ _) (Nat.sub_le _ _))
  rwa [cooling_ratio h1] at h

/-- **Cooling codes, optimality.**  The rate `log₂ |M| / n` of every low-power cooling code is at
most `(1 - τ) H₂(min(ω / (1 - τ), 1/2)) + ε` once `n` is large. -/
theorem cooling_rate_optimal (h1 : τ < 1) (hω : 0 < ω)
    (ht : Tendsto (fun n => (t n : ℝ) / n) atTop (𝓝 τ))
    (hw : Tendsto (fun n => (w n : ℝ) / n) atTop (𝓝 ω)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Type) [Fintype M] (e : Finset (Fin n) → M → Finset (Fin n))
      (d : Finset (Fin n) → M), IsCoolingCode n (t n) (w n) e d →
        logb 2 (Fintype.card M) / n ≤ (1 - τ) * H₂ (min (ω / (1 - τ)) (1 / 2)) + ε := by
  obtain ⟨e1, e2, e3⟩ := cooling_limits h1 ht hw
  have h := tendsto_logb_choose (lt_min hω (by linarith)) ((min_le_right _ _).trans (by linarith))
    (.of_forall fun n => coolingWeight_le n (t n) (w n)) (.of_forall fun n => Nat.sub_le n (t n))
    e2 e3 (.of_forall fun n => messageBits_upper (coolingWeight_le _ _ _) (Nat.sub_le _ _))
  rw [cooling_ratio h1] at h
  have hlog : Tendsto (fun n : ℕ => logb 2 ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_id_atTop).tendsto_div_nhds_zero
    have h4 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h5 : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    have h6 := ((h3.comp h4).mul h5).div_const (log 2)
    simp only [zero_mul, zero_div] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp, logb]
    field_simp
  have hsum := hlog.add h
  rw [zero_add] at hsum
  filter_upwards [hsum.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), e1]
    with n hn htn M _ e d hc
  refine le_trans ?_ hn.le
  obtain ⟨c1, c2⟩ := card_cooling_message_le htn hc
  have hC : 0 < (n - t n).choose (coolingWeight n (t n) (w n)) :=
    Nat.choose_pos (coolingWeight_le _ _ _)
  have hle : Fintype.card M ≤ (n + 1) * (n - t n).choose (coolingWeight n (t n) (w n)) :=
    (c1.trans c2).trans (Nat.mul_le_mul_right _ (by omega))
  have hCr : (0 : ℝ) < (n - t n).choose (coolingWeight n (t n) (w n)) := by exact_mod_cast hC
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← logb_mul (by positivity) hCr.ne']
  rcases Nat.eq_zero_or_pos (Fintype.card M) with h3 | h3
  · rw [h3, Nat.cast_zero, logb_zero]
    refine logb_nonneg (by norm_num) ?_
    have : 1 ≤ (n + 1) * (n - t n).choose (coolingWeight n (t n) (w n)) :=
      Nat.mul_pos (Nat.succ_pos _) hC
    exact_mod_cast this
  · exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast h3) (by exact_mod_cast hle)

end CoolingRate

open Finset

/-! ### Cooling codes as maps on sets -/

/-- The cooling encoder on sets. -/
def setCoolingEncode (n t w : ℕ) (F : Finset (Fin n)) (m : Fin (coolingBits n t w) → Bool) :
    Finset (Fin n) := setEncode n (n - t) (coolingWeight n t w) Fᶜ m

/-- The cooling decoder on sets. -/
def setCoolingDecode (n t w : ℕ) (X : Finset (Fin n)) : Fin (coolingBits n t w) → Bool :=
  setDecode n (n - t) (coolingWeight n t w) X

/-- The code obtained from the constant-weight code satisfies the definition of a low-power cooling
code, for every weight bound `w`. -/
theorem isCoolingCode (n t w : ℕ) :
    IsCoolingCode n t w (setCoolingEncode n t w) (setCoolingDecode n t w) := by
  intro F hF m
  obtain ⟨h1, h2, h3⟩ := isStrongCode (coolingWeight_le n t w) Fᶜ
    (by rw [card_compl, hF, Fintype.card_fin]) m
  exact ⟨subset_compl_iff_disjoint_right.1 h1, h2.trans_le (min_le_left _ _), h3⟩

/-- The set-level cooling encoder is the mask encoder `coolingEncode` used in
`efficient_cooling_code`. -/
theorem setCoolingEncode_eq (n t w : ℕ) (F : Finset (Fin n))
    (m : Fin (coolingBits n t w) → Bool) :
    setCoolingEncode n t w F m = setOf n (coolingEncode n t w (maskOf F) (List.ofFn m)) := by
  have h : maskOf Fᶜ = (maskOf F).map fun b => !b := by
    simp [maskOf, List.map_ofFn, Function.comp_def]
  rw [coolingEncode, ← h]
  rfl

/-- Weight bounds above `n` give nothing new, so the hypothesis `w ≤ n` in
`efficient_cooling_code` only bounds the size of the unary input: replace `w` by `min w n`. -/
theorem coolingWeight_min (n t w : ℕ) : coolingWeight n t (min w n) = coolingWeight n t w := by
  unfold coolingWeight; omega

end ConstantWeightStrongWom
