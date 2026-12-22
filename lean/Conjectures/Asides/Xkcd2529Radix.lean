import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic for the finite certificate

Store one value every 14 bits. A mask uses only the bottom bit of each
field, so its residue modulo 16383 gives its population when there are at
most 10000 fields. No conversion to native code is used for proofs.
-/

namespace MarbleWalk.Radix

variable {α β : Type}

def encode (r : ℕ) (s : List α) (f : α → ℕ) : ℕ :=
  s.foldr (fun x v => f x + r * v) 0

def pack (s : List α) (f : α → ℕ) := encode 16384 s f

def bits (s : List α) (f : α → Bool) := pack s (fun x => (f x).toNat)

@[simp] theorem encode_nil (r : ℕ) (f : α → ℕ) : encode r [] f = 0 := rfl

theorem encode_cons (r : ℕ) (a : α) (s : List α) (f : α → ℕ) :
    encode r (a :: s) f = f a + r * encode r s f := rfl

theorem encode_congr {r : ℕ} {s : List α} {f g : α → ℕ}
    (h : ∀ x ∈ s, f x = g x) : encode r s f = encode r s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [encode_cons, encode_cons, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem encode_append (r : ℕ) (s t : List α) (f : α → ℕ) :
    encode r (s ++ t) f = encode r s f + r ^ s.length * encode r t f := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.cons_append, encode_cons, ih, List.length_cons, pow_succ]
    ring

theorem encode_mul (r : ℕ) (s : List α) (c : ℕ) (f : α → ℕ) :
    c * encode r s f = encode r s (fun x => c * f x) := by
  induction s with
  | nil => simp
  | cons a s ih => rw [encode_cons, encode_cons, ← ih]; ring

theorem encode_add (r : ℕ) (s : List α) (f g : α → ℕ) :
    encode r s f + encode r s g = encode r s (fun x => f x + g x) := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [encode_cons, encode_cons, encode_cons, ← ih]; ring

theorem encode_map (r : ℕ) (s : List α) (f : α → β) (g : β → ℕ) :
    encode r (s.map f) g = encode r s (fun x => g (f x)) := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.map_cons, encode_cons, encode_cons, ih]

/-- Multiplying two differently spaced vectors computes their outer product. -/
theorem encode_product (r : ℕ) (s : List α) (t : List β) (f : α → ℕ) (g : β → ℕ) :
    encode (r ^ t.length) s f * encode r t g =
      encode r (s.product t) (fun p => f p.1 * g p.2) := by
  induction s with
  | nil => simp [List.product]
  | cons a s ih =>
    have prod : (a :: s).product t = t.map (Prod.mk a) ++ s.product t := rfl
    rw [encode_cons, prod, encode_append, List.length_map, encode_map, ← ih]
    dsimp only
    rw [← encode_mul]
    ring

private theorem op_encode (op : ℕ → ℕ → ℕ) (zero : op 0 0 = 0)
    (lo : ∀ x y, op x y % 16384 = op (x % 16384) (y % 16384))
    (hi : ∀ x y, op x y / 16384 = op (x / 16384) (y / 16384))
    {s : List α} {f g : α → ℕ}
    (hf : ∀ x ∈ s, f x < 16384) (hg : ∀ x ∈ s, g x < 16384) :
    op (pack s f) (pack s g) = pack s (fun x => op (f x) (g x)) := by
  unfold pack
  induction s with
  | nil => exact zero
  | cons a s ih =>
    rw [encode_cons, encode_cons, encode_cons]
    have fa := hf a (by simp)
    have ga := hg a (by simp)
    have top := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x hx => hg x (List.mem_cons_of_mem a hx))
    refine (Nat.mod_add_div _ 16384).symm.trans ?_
    rw [lo, hi]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fa,
      Nat.mod_eq_of_lt ga, Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt fa, Nat.div_eq_of_lt ga,
      Nat.zero_add, Nat.zero_add, top]

theorem pack_and {s : List α} {f g : α → ℕ}
    (hf : ∀ x ∈ s, f x < 16384) (hg : ∀ x ∈ s, g x < 16384) :
    pack s f &&& pack s g = pack s (fun x => f x &&& g x) :=
  op_encode (· &&& ·) rfl (fun _ _ => Nat.and_mod_two_pow (n := 14))
    (fun _ _ => Nat.and_div_two_pow (n := 14)) hf hg

private theorem bit_lt (b : Bool) : b.toNat < 16384 := by cases b <;> decide

theorem bits_and (s : List α) (f g : α → Bool) :
    bits s f &&& bits s g = bits s (fun x => f x && g x) := by
  unfold bits
  rw [pack_and (fun x _ => bit_lt _) (fun x _ => bit_lt _)]
  apply encode_congr
  intro x _
  dsimp only
  cases f x <;> cases g x <;> rfl

theorem bits_or (s : List α) (f g : α → Bool) :
    bits s f ||| bits s g = bits s (fun x => f x || g x) := by
  unfold bits
  rw [op_encode (· ||| ·) rfl (fun _ _ => Nat.or_mod_two_pow (n := 14))
    (fun _ _ => Nat.or_div_two_pow (n := 14)) (fun x _ => bit_lt _) (fun x _ => bit_lt _)]
  apply encode_congr
  intro x _
  dsimp only
  cases f x <;> cases g x <;> rfl

theorem bits_not (s : List α) (f : α → Bool) :
    pack s (fun _ => 1) - bits s f = bits s (fun x => !(f x)) := by
  apply Nat.sub_eq_of_eq_add
  unfold bits pack
  rw [encode_add]
  apply encode_congr
  intro x _
  dsimp only
  cases f x <;> rfl

/-- Test every pair of fields in parallel. The high bit is available
because each input to the test is strictly less than 8192. -/
def unequal (ones a b : ℕ) := (((a ^^^ b) + ones * 8191) &&& (ones * 8192)) / 8192

private theorem high_bit {a b : ℕ} (ha : a < 8192) (hb : b < 8192) :
    ((a ^^^ b) + 8191) &&& 8192 = 8192 * (a != b).toNat := by
  by_cases eq : a = b
  · subst b
    rw [Nat.xor_self, bne_self_eq_false]
    rfl
  have cancel : a ^^^ b ≠ 0 := by
    intro h
    have := congrArg (fun t => t ^^^ b) h
    simp [Nat.xor_assoc] at this
    exact eq this
  have hxor : a ^^^ b < 8192 := Nat.xor_lt_two_pow (n := 13) ha hb
  have hn : a != b := by simpa using eq
  rw [hn, Bool.toNat_true, Nat.mul_one]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  change (_ && (2 ^ 13 : ℕ).testBit j) = (2 ^ 13 : ℕ).testBit j
  by_cases hj : 13 = j
  · subst j
    have t : ((a ^^^ b) + 8191).testBit 13 = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
    rw [t, Bool.true_and]
  · rw [Nat.testBit_two_pow, decide_eq_false hj, Bool.and_false]

theorem unequal_pack {s : List α} {f g : α → ℕ}
    (hf : ∀ x ∈ s, f x < 8192) (hg : ∀ x ∈ s, g x < 8192) :
    unequal (pack s fun _ => 1) (pack s f) (pack s g) = bits s (fun x => f x != g x) := by
  have xor := op_encode (· ^^^ ·) rfl (fun _ _ => Nat.xor_mod_two_pow (n := 14))
    (fun _ _ => Nat.xor_div_two_pow (n := 14))
    (fun x hx => lt_trans (hf x hx) (show 8192 < 16384 by decide))
    (fun x hx => lt_trans (hg x hx) (show 8192 < 16384 by decide))
  have h : ∀ x ∈ s, (f x ^^^ g x) + 8191 < 16384 := by
    intro x hx
    have hu : f x ^^^ g x < 8192 := Nat.xor_lt_two_pow (n := 13) (hf x hx) (hg x hx)
    omega
  rw [unequal, xor, Nat.mul_comm _ 8191, Nat.mul_comm _ 8192]
  unfold pack
  rw [encode_mul, encode_mul, encode_add]
  simp only [Nat.mul_one]
  change (pack s (fun x => (f x ^^^ g x) + 8191) &&& pack s (fun _ => 8192)) / 8192 = _
  rw [pack_and h (g := fun _ => 8192) (fun _ _ => by decide)]
  have e : pack s (fun x => ((f x ^^^ g x) + 8191) &&& 8192) =
      8192 * bits s (fun x => f x != g x) := by
    unfold bits pack
    rw [encode_mul]
    exact encode_congr fun x hx => high_bit (hf x hx) (hg x hx)
  rw [e, Nat.mul_div_cancel_left _ (by decide)]

theorem bits_mod (s : List α) (f : α → Bool) :
    bits s f % 16383 = ((s.filter f).length % 16383) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change ((f a).toNat + 16384 * bits s f) % 16383 = _
    rw [Nat.add_mod, Nat.mul_mod, ih]
    cases h : f a <;> simp [h, Nat.add_mod, Nat.add_comm]

theorem population {s : List α} (hs : s.length < 16383) (f : α → Bool) :
    bits s f % 16383 = (s.filter f).length := by
  rw [bits_mod, Nat.mod_eq_of_lt ((List.length_filter_le _ _).trans_lt hs)]

end MarbleWalk.Radix
