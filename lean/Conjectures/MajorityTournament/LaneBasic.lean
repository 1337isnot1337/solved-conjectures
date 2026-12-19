module

public import Conjectures.MajorityTournament.Lanes
public import Mathlib.Data.Nat.Basic

/-!
# Arithmetic of packed fields

Reason in radix 2³². The executable definitions use natural-number shifts,
so field extraction and insertion need no list traversals.
-/

@[expose] public section

namespace MajorityTournament.Lane
variable {n a b i j u v : ℕ}

theorem base_pos : 0 < base := by decide

theorem modulus_eq (n : ℕ) : modulus n = base^n := by
  rw [modulus,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
  rfl

theorem modulus_pos (n : ℕ) : 0 < modulus n := by
  rw [modulus_eq]
  exact Nat.pow_pos base_pos

theorem modulus_succ (n : ℕ) : modulus (n+1) = modulus n * base := by
  rw [modulus_eq,modulus_eq,Nat.pow_succ]

theorem modulus_mono (h : i ≤ j) : modulus i ≤ modulus j := by
  rw [modulus_eq,modulus_eq]
  exact Nat.pow_le_pow_right base_pos h

theorem drop_eq (a j : ℕ) : drop a j = a / modulus j := by
  rw [drop,Nat.shiftRight_eq_div_pow,modulus,Nat.shiftLeft_eq,Nat.one_mul]

theorem digit_eq (a i : ℕ) : digit a i = a / modulus i % base := by
  exact congrArg (· % base) (drop_eq a i)

theorem digit_lt (a i : ℕ) : digit a i < base := Nat.mod_lt _ base_pos

theorem digit_zero (a : ℕ) : digit a 0 = a % base := by
  rw [digit_eq,modulus_eq,Nat.pow_zero,Nat.div_one]

theorem digit_succ (a i : ℕ) : digit a (i+1) = digit (a/base) i := by
  rw [digit_eq,digit_eq,modulus_succ,Nat.mul_comm _ base,Nat.div_div_eq_div_mul]

theorem no_high_digit (ha : a < modulus n) (hi : n ≤ i) : digit a i = 0 := by
  rw [digit_eq,Nat.div_eq_of_lt (lt_of_lt_of_le ha (modulus_mono hi)),Nat.zero_mod]

theorem lt_modulus_succ : a < modulus (n+1) ↔ a/base < modulus n := by
  rw [modulus_succ,Nat.div_lt_iff_lt_mul base_pos]

theorem zero_digit (i : ℕ) : digit 0 i = 0 := no_high_digit (modulus_pos 0) (Nat.zero_le _)

theorem zero_bound (n : ℕ) (hu : 0 < u) : bound n 0 u :=
  ⟨modulus_pos _,fun i _ => by rw [zero_digit]; exact hu⟩

theorem bound.tail (ha : bound (n+1) a u) : bound n (a/base) u :=
  ⟨lt_modulus_succ.mp ha.1,fun i hi => by rw [← digit_succ]; exact ha.2 _ (by omega)⟩

theorem rep_succ (n v : ℕ) : rep (n+1) v = v + base * rep n v := by
  let q := fun i => (modulus i - 1) / (base - 1)
  have step : ∀ i, q (i+1) = q i + modulus i := by
    intro i
    have h := modulus_pos i
    have eq : modulus (i+1) - 1 = modulus i - 1 + (base-1)*modulus i := by
      rw [modulus_succ]
      unfold base
      omega
    unfold q
    rw [eq,Nat.add_mul_div_left _ _ (by decide : 0 < base-1)]
  have val : ∀ i, (base-1)*q i + 1 = modulus i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [step,modulus_succ]
      unfold base at ih ⊢
      omega
  have qsucc : q (n+1) = 1 + base*q n := by
    rw [step]
    have := val n
    unfold base at this ⊢
    omega
  change q (n+1)*v = v + base*(q n*v)
  rw [qsucc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

theorem rep_parts (n : ℕ) (hv : v < base) :
    rep (n+1) v / base = rep n v ∧ rep (n+1) v % base = v := by
  rw [rep_succ,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt hv,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨rfl,rfl⟩

theorem rep_digit (hv : v < base) (hi : i < n) : digit (rep n v) i = v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [digit_zero,(rep_parts n hv).2]
    | succ i => rw [digit_succ,(rep_parts n hv).1,ih (by omega : i < n)]

theorem rep_lt (n : ℕ) (hv : v < base) : rep n v < modulus n := by
  induction n with
  | zero => simp [rep,modulus_eq]
  | succ n ih => rwa [lt_modulus_succ,(rep_parts n hv).1]

theorem rep_bound (n : ℕ) (hv : v < u) (hu : u ≤ base) : bound n (rep n v) u :=
  ⟨rep_lt _ (lt_of_lt_of_le hv hu), fun i hi => by
    rw [rep_digit (lt_of_lt_of_le hv hu) hi]; exact hv⟩

/-- Addition is componentwise whenever no field generates a carry. -/
theorem add_parts (ha : a < modulus n) (hb : b < modulus n)
    (ok : ∀ i < n, digit a i + digit b i < base) :
    a+b < modulus n ∧ ∀ i < n, digit (a+b) i = digit a i + digit b i := by
  induction n generalizing a b with
  | zero =>
    rw [modulus_eq,Nat.pow_zero] at ha hb ⊢
    constructor <;> omega
  | succ n ih =>
    have h0 := ok 0 (by omega)
    rw [digit_zero,digit_zero] at h0
    have eq : (a+b)/base = a/base + b/base ∧ (a+b)%base = a%base + b%base := by
      apply (Nat.div_mod_unique base_pos).mpr
      refine ⟨?_,h0⟩
      rw [Nat.mul_add]
      have h1 := Nat.mod_add_div a base
      have h2 := Nat.mod_add_div b base
      omega
    obtain ⟨lt,fields⟩ := ih (lt_modulus_succ.mp ha) (lt_modulus_succ.mp hb)
      (fun i hi => by rw [← digit_succ,← digit_succ]; exact ok _ (by omega))
    rw [lt_modulus_succ,eq.1]
    refine ⟨lt,?_⟩
    intro i hi
    cases i with
    | zero => simp only [digit_zero,eq.2]
    | succ i => rw [digit_succ,eq.1,digit_succ,digit_succ]; exact fields _ (by omega)

theorem add_digit (ha : bound n a u) (hb : bound n b v) (huv : u+v ≤ base) (hi : i < n) :
    digit (a+b) i = digit a i + digit b i :=
  (add_parts ha.1 hb.1 (fun k hk => by have := ha.2 k hk; have := hb.2 k hk; omega)).2 i hi

theorem add_bound (ha : bound n a u) (hb : bound n b v) (huv : u+v ≤ base) :
    bound n (a+b) (u+v) := by
  have ok : ∀ k < n, digit a k + digit b k < u+v :=
    fun k hk => Nat.add_lt_add (ha.2 _ hk) (hb.2 _ hk)
  refine ⟨(add_parts ha.1 hb.1 (fun k hk => lt_of_lt_of_le (ok k hk) huv)).1,?_⟩
  intro k hk
  rw [add_digit ha hb huv hk]
  exact ok k hk

theorem lower_digit (a : ℕ) (hi : i < j) : digit (lower a j) i = digit a i := by
  rw [lower,digit_eq,digit_eq,modulus_eq,modulus_eq]
  have e : base^j = base^i * base^(j-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hi)]
  rw [e,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (by
    simpa only [Nat.pow_one] using Nat.pow_dvd_pow base (by omega : 1 ≤ j-i))

theorem lower_bound (ha : bound n a u) (hu : 0 < u) (j : ℕ) : bound n (lower a j) u := by
  refine ⟨lt_of_le_of_lt (Nat.mod_le _ _) ha.1,?_⟩
  intro i hi
  by_cases h : i < j
  · rw [lower_digit _ h]; exact ha.2 i hi
  rw [no_high_digit (a := lower a j) (Nat.mod_lt _ (modulus_pos j)) (le_of_not_gt h)]
  exact hu

theorem mul_digit (a : ℕ) (hj : j ≤ i) :
    digit (a * modulus j) i = digit a (i-j) := by
  have eq : modulus i = modulus j * modulus (i-j) := by
    rw [modulus_eq,modulus_eq,modulus_eq,← Nat.pow_add,Nat.add_sub_of_le hj]
  rw [digit_eq,digit_eq,eq,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (modulus_pos j)]

theorem mul_digit_zero (a : ℕ) (hj : i < j) : digit (a * modulus j) i = 0 := by
  rw [← lower_digit _ hj,lower,Nat.mul_mod_left,zero_digit]

theorem shift_eq (n a j : ℕ) : shift n a j = lower (a * modulus j) n := by
  simp only [shift,lower,modulus,Nat.shiftLeft_eq,Nat.one_mul]

theorem shift_digit (a : ℕ) (hi : i < n) (hj : j ≤ i) :
    digit (shift n a j) i = digit a (i-j) := by
  rw [shift_eq,lower_digit _ hi,mul_digit _ hj]

theorem shift_bound (ha : bound n a u) (hu : 0 < u) (j : ℕ) : bound n (shift n a j) u := by
  refine ⟨Nat.mod_lt _ (modulus_pos _),?_⟩
  intro i hi
  by_cases hj : j ≤ i
  · rw [shift_digit _ hi hj]; exact ha.2 _ (by omega)
  rw [shift_eq,lower_digit _ hi,mul_digit_zero _ (by omega : i < j)]
  exact hu

theorem drop_digit (a j i : ℕ) : digit (drop a j) i = digit a (j+i) := by
  rw [drop_eq,digit_eq,digit_eq,Nat.div_div_eq_div_mul,modulus_eq,modulus_eq,modulus_eq,Nat.pow_add]

theorem sub_digit (a j : ℕ) (hi : i < n) :
    digit (sub n a j) i = digit a (j+i) := by
  change digit (lower (drop a j) n) i = _
  rw [lower_digit _ hi,drop_digit]

theorem sub_bound {l : ℕ} (ha : bound l a u) (hj : j+n ≤ l) : bound n (sub n a j) u := by
  refine ⟨Nat.mod_lt _ (modulus_pos _),?_⟩
  intro i hi
  rw [sub_digit _ _ hi]
  exact ha.2 _ (by omega)

theorem upper_eq (a j : ℕ) : upper a j = drop a j * modulus j := by
  rw [upper,lower,drop_eq]
  exact (Nat.sub_eq_of_eq_add (Nat.div_add_mod a (modulus j)).symm).trans (Nat.mul_comm _ _)

theorem upper_digit (a : ℕ) (hi : j ≤ i) : digit (upper a j) i = digit a i := by
  rw [upper_eq,mul_digit _ hi,drop_digit,Nat.add_sub_of_le hi]

theorem upper_bound (ha : bound n a u) (hu : 0 < u) (j : ℕ) : bound n (upper a j) u := by
  refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) ha.1,?_⟩
  intro i hi
  by_cases h : j ≤ i
  · rw [upper_digit _ h]; exact ha.2 _ hi
  rw [upper_eq,mul_digit_zero _ (by omega : i < j)]
  exact hu

end MajorityTournament.Lane
