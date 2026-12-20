import Conjectures.APNInverseDistance.SmallCase
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Concrete models of `𝔽_{2^n}` for the finite certificates

A field element is encoded by the binary coefficients of a polynomial in a root `α` of a fixed
modulus, with the constant term in the low bit (the convention of `check.py`).  Multiplication
uses packed exponential and logarithm tables for the generator `α`; the tables, the trace-mask
and the counts are checked by kernel evaluation (`decide +kernel`) in the table files.

This file proves, for **every** field `F` of characteristic two with `2^n` elements, that the
encoding map `φ : ℕ → F` (sending bit `i` to `α^i`, for a root `α ∈ F` of the modulus) is a
bijection from `[0, 2^n)` onto `F` that carries the table arithmetic to field arithmetic,
provided the Boolean table checks succeed.  The root `α` exists because the exponential table
shows that the modulus divides `X^(2^n) - X`.
-/

set_option linter.unusedSectionVars false

namespace APNInverseDistance

open Finset Polynomial

/-! ## The encoding map over an arbitrary commutative ring -/

section Phi

variable {R : Type*} [CommRing R]

/-- `phi α x = ∑_i bit_i(x) α^i`. -/
def phi (α : R) (x : ℕ) : R :=
  if x = 0 then 0 else (if x % 2 = 1 then 1 else 0) + α * phi α (x / 2)
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by norm_num)

theorem phi_zero (α : R) : phi α 0 = 0 := by rw [phi]; simp

theorem phi_rec (α : R) (x : ℕ) :
    phi α x = (if x % 2 = 1 then 1 else 0) + α * phi α (x / 2) := by
  by_cases hx : x = 0
  · subst hx; simp [phi_zero]
  · rw [phi]; simp [hx]

theorem phi_one (α : R) : phi α 1 = 1 := by
  rw [phi_rec]; simp [phi_zero]

theorem phi_xor (h2 : (2 : R) = 0) (α : R) (a b : ℕ) :
    phi α (a ^^^ b) = phi α a + phi α b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    by_cases hab : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb; simp [phi_zero]
    have hlt : a / 2 + b / 2 < k := by omega
    rw [phi_rec α (a ^^^ b), phi_rec α a, phi_rec α b, Nat.xor_div_two,
      ih _ hlt (a / 2) (b / 2) rfl]
    have hmod := Nat.xor_mod_two_eq_one (a := a) (b := b)
    have h11 : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two, h2]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have : ¬ (a ^^^ b) % 2 = 1 := by rw [hmod]; omega
      simp only [this, ha, hb]; simp; ring
    · have : (a ^^^ b) % 2 = 1 := by rw [hmod]; omega
      simp only [this, ha, hb]; simp; ring
    · have : (a ^^^ b) % 2 = 1 := by rw [hmod]; omega
      simp only [this, ha, hb]; simp; ring
    · have : ¬ (a ^^^ b) % 2 = 1 := by rw [hmod]; omega
      simp only [this, ha, hb]; simp
      linear_combination (-1 : R) * h11

theorem phi_two_mul (α : R) (x : ℕ) : phi α (2 * x) = α * phi α x := by
  rw [phi_rec]; simp [Nat.mul_mod_right]

theorem map_phi {S : Type*} [CommRing S] (ψ : R →+* S) (α : R) (x : ℕ) :
    ψ (phi α x) = phi (ψ α) x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx : x = 0
    · subst hx; simp [phi_zero]
    rw [phi_rec α x, phi_rec (ψ α) x, map_add, map_mul, ih _ (Nat.div_lt_self
      (Nat.pos_of_ne_zero hx) (by norm_num))]
    split_ifs <;> simp

end Phi

/-! ## Concrete table arithmetic -/

/-- The data of a concrete model: dimension `n`, modulus `m` (with its top bit `2^n`), packed
exponential table `ex`, packed logarithm table `lg` and the packed mask `gm` of the
criterion `Good`. -/
structure Data where
  n : ℕ
  m : ℕ
  ex : ℕ
  lg : ℕ
  gm : ℕ

namespace Data

variable (D : Data)

def Q : ℕ := 2 ^ D.n
def fld (t i : ℕ) : ℕ := (t >>> (D.n * i)) % D.Q
def cexp (k : ℕ) : ℕ := D.fld D.ex k
def clog (x : ℕ) : ℕ := D.fld D.lg x
def cmul (a b : ℕ) : ℕ :=
  if a = 0 then 0 else if b = 0 then 0 else D.cexp ((D.clog a + D.clog b) % (D.Q - 1))
def cinv (a : ℕ) : ℕ := if a = 0 then 0 else D.cexp ((D.Q - 1 - D.clog a) % (D.Q - 1))
def xtime (x : ℕ) : ℕ := if 2 * x < D.Q then 2 * x else (2 * x) ^^^ D.m
def sqIter : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => sqIter k (D.cmul y y)
def ctr (y : ℕ) : ℕ := (List.range D.n).foldl (fun acc i => acc ^^^ D.sqIter i y) 0
def goodFn (p : ℕ) : Bool := p == 1 || (p != 0 && D.ctr (D.cinv p) == 0)
def gbit (p : ℕ) : Bool := (D.gm >>> p) % 2 == 1
/-- Concrete membership `z ∈ E(x, g)` via the criterion. -/
def memC (x g z : ℕ) : Bool := D.gbit (D.cmul (x ^^^ z) (g ^^^ D.cinv z))
/-- Concrete `|E(x, g)|`. -/
def cnt (x g : ℕ) : ℕ := (List.range D.Q).countP (D.memC x g)
def chiC (y : ℕ) : ℤ := if D.ctr y = 0 then 1 else -1
/-- Concrete Kloosterman sum. -/
def klC (v : ℕ) : ℤ := ∑ z ∈ (Finset.range D.Q).erase 0, D.chiC (D.cmul v z ^^^ D.cinv z)

def checkExp : Bool :=
  D.cexp 0 == 1 && (List.range (D.Q - 2)).all (fun k => D.cexp (k + 1) == D.xtime (D.cexp k)) &&
    D.xtime (D.cexp (D.Q - 2)) == 1
def checkLog : Bool :=
  (List.range D.Q).all (fun x => x == 0 || (D.clog x < D.Q - 1 && D.cexp (D.clog x) == x))
def checkGood : Bool := (List.range D.Q).all (fun p => D.gbit p == D.goodFn p)
def checkMod : Bool := 1 ≤ D.n && D.m.testBit D.n && 2 ≤ D.Q

/-- All table checks. -/
def valid : Bool := D.checkExp && D.checkLog && D.checkGood && D.checkMod

end Data

namespace Data

variable (D : Data)

theorem checkExp_spec (h : D.checkExp = true) :
    D.cexp 0 = 1 ∧ (∀ k < D.Q - 2, D.cexp (k + 1) = D.xtime (D.cexp k)) ∧
      D.xtime (D.cexp (D.Q - 2)) = 1 := by
  simp only [checkExp, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem checkLog_spec (h : D.checkLog = true) :
    ∀ x, 0 < x → x < D.Q → D.clog x < D.Q - 1 ∧ D.cexp (D.clog x) = x := by
  simp only [checkLog, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  intro x hx hxQ
  rcases h x hxQ with h | h
  · omega
  · exact h

theorem checkGood_spec (h : D.checkGood = true) : ∀ p < D.Q, D.gbit p = D.goodFn p := by
  simp only [checkGood, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

theorem checkMod_spec (h : D.checkMod = true) : 1 ≤ D.n ∧ D.m.testBit D.n = true ∧ 2 ≤ D.Q := by
  simp only [checkMod, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem valid_spec (h : D.valid = true) :
    D.checkExp = true ∧ D.checkLog = true ∧ D.checkGood = true ∧ D.checkMod = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem fld_lt (hQ : 0 < D.Q) (t i : ℕ) : D.fld t i < D.Q := Nat.mod_lt _ hQ

theorem cexp_lt (hQ : 0 < D.Q) (k : ℕ) : D.cexp k < D.Q := D.fld_lt hQ _ _

theorem cmul_lt (hQ : 0 < D.Q) (a b : ℕ) : D.cmul a b < D.Q := by
  unfold cmul; split_ifs <;> first | exact hQ | exact D.cexp_lt hQ _

theorem cinv_lt (hQ : 0 < D.Q) (a : ℕ) : D.cinv a < D.Q := by
  unfold cinv; split_ifs <;> first | exact hQ | exact D.cexp_lt hQ _

theorem xor_lt {a b : ℕ} (ha : a < D.Q) (hb : b < D.Q) : a ^^^ b < D.Q :=
  Nat.xor_lt_two_pow ha hb

theorem sqIter_lt (hQ : 0 < D.Q) (k y : ℕ) (hy : y < D.Q) : D.sqIter k y < D.Q := by
  induction k generalizing y with
  | zero => exact hy
  | succ k ih => exact ih _ (D.cmul_lt hQ _ _)

theorem foldl_xor_lt (f : ℕ → ℕ) (hf : ∀ i, f i < D.Q) (l : List ℕ) (a : ℕ) (ha : a < D.Q) :
    l.foldl (fun acc i => acc ^^^ f i) a < D.Q := by
  induction l generalizing a with
  | nil => exact ha
  | cons i l ih => exact ih _ (D.xor_lt ha (hf i))

theorem ctr_lt (hQ : 0 < D.Q) (y : ℕ) (hy : y < D.Q) : D.ctr y < D.Q :=
  D.foldl_xor_lt _ (fun i => D.sqIter_lt hQ i y hy) _ 0 hQ

end Data

section Generic

variable {R : Type*} [CommRing R] (D : Data)

theorem phi_xtime (h2 : (2 : R) = 0) {α : R} (hm : phi α D.m = 0) (x : ℕ) :
    phi α (D.xtime x) = α * phi α x := by
  unfold Data.xtime
  split_ifs
  · exact phi_two_mul α x
  · rw [phi_xor h2, hm, add_zero, phi_two_mul]

theorem phi_cexp (h2 : (2 : R) = 0) {α : R} (hm : phi α D.m = 0) (hE : D.checkExp = true) :
    ∀ k, k ≤ D.Q - 2 → phi α (D.cexp k) = α ^ k := by
  obtain ⟨h0, hstep, -⟩ := D.checkExp_spec hE
  intro k
  induction k with
  | zero => intro _; rw [h0, phi_one, pow_zero]
  | succ k ih =>
    intro hk
    rw [hstep k (by omega), phi_xtime D h2 hm, ih (by omega), pow_succ, mul_comm]

theorem pow_Q_sub_one (h2 : (2 : R) = 0) {α : R} (hm : phi α D.m = 0) (hE : D.checkExp = true)
    (hQ : 2 ≤ D.Q) : α ^ (D.Q - 1) = 1 := by
  obtain ⟨-, -, hlast⟩ := D.checkExp_spec hE
  have := congrArg (phi α) hlast
  rw [phi_xtime D h2 hm, phi_cexp D h2 hm hE _ le_rfl, phi_one] at this
  rw [show D.Q - 1 = D.Q - 2 + 1 by omega, pow_succ, mul_comm]
  exact this

end Generic

/-! ## The modulus has a root in every field of order `2^n` -/

section Root

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (D : Data)

theorem coeff_phi_X (x i : ℕ) :
    (phi (X : F[X]) x).coeff i = if x.testBit i then 1 else 0 := by
  induction x using Nat.strong_induction_on generalizing i with
  | _ x ih =>
    by_cases hx : x = 0
    · subst hx; simp [phi_zero]
    rw [phi_rec]
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by norm_num : 1 < 2)
    rcases i with _ | i
    · rw [coeff_add, coeff_X_mul_zero, add_zero, Nat.testBit_zero]
      split_ifs <;> simp_all
    · rw [coeff_add, coeff_X_mul, ih _ hlt i, Nat.testBit_succ]
      split_ifs <;> simp_all [coeff_one]

theorem exists_root (hcard : Fintype.card F = D.Q) (hv : D.valid = true) :
    ∃ α : F, phi α D.m = 0 := by
  obtain ⟨hE, -, -, hMod⟩ := D.valid_spec hv
  obtain ⟨hn1, hbit, hQ2⟩ := D.checkMod_spec hMod
  set f : F[X] := phi X D.m with hf
  have hcoeff : f.coeff D.n = 1 := by rw [hf, coeff_phi_X, hbit]; rfl
  have hf0 : f ≠ 0 := by intro h; rw [h, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hdeg : f.degree ≠ 0 := by
    intro h
    have := eq_C_of_degree_eq_zero h
    have h' := congrArg (fun p => p.coeff D.n) this
    simp only [coeff_C, show D.n ≠ 0 by omega, ite_false] at h'
    rw [hcoeff] at h'; exact one_ne_zero h'
  -- the root of `f` in `AdjoinRoot f` satisfies `β^Q = β`
  have hdvd : f ∣ X ^ D.Q - X := by
    rw [← AdjoinRoot.mk_eq_zero]
    have h2 : (2 : AdjoinRoot f) = 0 := by
      have : (AdjoinRoot.of f) (2 : F) = 2 := map_ofNat _ 2
      rw [← this, CharTwo.two_eq_zero, map_zero]
    have hm : phi (AdjoinRoot.root f) D.m = 0 := by
      rw [← AdjoinRoot.mk_X, ← map_phi, ← hf, AdjoinRoot.mk_self]
    have hpow := pow_Q_sub_one D h2 hm hE hQ2
    rw [map_sub, map_pow, AdjoinRoot.mk_X, show D.Q = D.Q - 1 + 1 by omega, pow_succ, hpow,
      one_mul, sub_self]
  have hsplit : (X ^ D.Q - X : F[X]).Splits := by
    have := Polynomial.splits_X_pow_nat_card_sub_X (K := F)
    rwa [Nat.card_eq_fintype_card, hcard] at this
  have hne : (X ^ D.Q - X : F[X]) ≠ 0 := by
    rw [← hcard]; exact FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  obtain ⟨α, hα⟩ := (hsplit.of_dvd hne hdvd).exists_eval_eq_zero hdeg
  refine ⟨α, ?_⟩
  have := map_phi (evalRingHom α) (X : F[X]) D.m
  rw [coe_evalRingHom, eval_X] at this
  rw [← this, ← hf]; exact hα

end Root

/-! ## The encoding is a bijection carrying table arithmetic to field arithmetic -/

section ModelF

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (D : Data)

/-- The properties of the encoding map used by the certificates. -/
structure IsModel (φ : ℕ → F) : Prop where
  inj : ∀ a b, a < D.Q → b < D.Q → φ a = φ b → a = b
  surj : ∀ y : F, ∃ a < D.Q, φ a = y
  zero : φ 0 = 0
  one : φ 1 = 1
  xor : ∀ a b, φ (a ^^^ b) = φ a + φ b
  mul : ∀ a b, a < D.Q → b < D.Q → φ (D.cmul a b) = φ a * φ b
  inv : ∀ a, a < D.Q → φ (D.cinv a) = (φ a)⁻¹
  Qpos : 2 ≤ D.Q

theorem pow_mod_Q {α : F} (hα : α ^ (D.Q - 1) = 1) (k : ℕ) : α ^ (k % (D.Q - 1)) = α ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k (D.Q - 1), pow_add, pow_mul, hα, one_pow, one_mul]

theorem isModel_phi (hcard : Fintype.card F = D.Q) (hv : D.valid = true) {α : F}
    (hm : phi α D.m = 0) : IsModel D (phi α) := by
  obtain ⟨hE, hL, -, hMod⟩ := D.valid_spec hv
  obtain ⟨-, -, hQ2⟩ := D.checkMod_spec hMod
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hQ0 : 0 < D.Q := by omega
  have hα := pow_Q_sub_one D h2 hm hE hQ2
  have hlog := D.checkLog_spec hL
  have hexp := phi_cexp D h2 hm hE
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hα; exact zero_ne_one hα
  -- nonzero codes are powers of `α`
  have hpow : ∀ x, 0 < x → x < D.Q → phi α x = α ^ D.clog x := by
    intro x hx hxQ
    obtain ⟨hl, he⟩ := hlog x hx hxQ
    rw [← hexp _ (by omega), he]
  have hne : ∀ x, 0 < x → x < D.Q → phi α x ≠ 0 := by
    intro x hx hxQ; rw [hpow x hx hxQ]; exact pow_ne_zero _ hα0
  have hxor := phi_xor h2 α
  have hinj : ∀ a b, a < D.Q → b < D.Q → phi α a = phi α b → a = b := by
    intro a b ha hb hab
    have h0 : phi α (a ^^^ b) = 0 := by rw [hxor, hab, two_add_self]
    by_contra hne'
    have hpos : 0 < a ^^^ b := by
      rcases Nat.eq_zero_or_pos (a ^^^ b) with h | h
      · exact absurd (calc a = a ^^^ (b ^^^ b) := by rw [Nat.xor_self, Nat.xor_zero]
          _ = (a ^^^ b) ^^^ b := by rw [Nat.xor_assoc]
          _ = b := by rw [h, Nat.zero_xor]) hne'
      · exact h
    exact hne _ hpos (D.xor_lt ha hb) h0
  refine ⟨hinj, ?_, phi_zero α, phi_one α, hxor, ?_, ?_, hQ2⟩
  · -- surjectivity by counting
    have himg : (range D.Q).image (phi α) = univ := by
      refine eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_univ, hcard, card_image_of_injOn (fun a ha b hb hab =>
        hinj a b (mem_range.mp ha) (mem_range.mp hb) hab), card_range]
    intro y
    have : y ∈ (range D.Q).image (phi α) := himg ▸ mem_univ y
    obtain ⟨a, ha, rfl⟩ := mem_image.mp this
    exact ⟨a, mem_range.mp ha, rfl⟩
  · intro a b ha hb
    unfold Data.cmul
    by_cases ha0 : a = 0
    · subst ha0; simp [phi_zero]
    by_cases hb0 : b = 0
    · subst hb0; simp [phi_zero]
    have hk := Nat.mod_lt (D.clog a + D.clog b) (show 0 < D.Q - 1 by omega)
    simp only [ha0, hb0, ite_false]
    rw [hexp _ (by omega), pow_mod_Q D hα, pow_add,
      ← hpow a (by omega) ha, ← hpow b (by omega) hb]
  · intro a ha
    unfold Data.cinv
    by_cases ha0 : a = 0
    · subst ha0; simp [phi_zero]
    have hk := Nat.mod_lt (D.Q - 1 - D.clog a) (show 0 < D.Q - 1 by omega)
    simp only [ha0, ite_false]
    rw [hexp _ (by omega), pow_mod_Q D hα]
    have hl := (hlog a (by omega) ha).1
    rw [hpow a (by omega) ha]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, show D.Q - 1 - D.clog a + D.clog a = D.Q - 1 by omega, hα]

theorem exists_model (hcard : Fintype.card F = D.Q) (hv : D.valid = true) :
    ∃ φ : ℕ → F, IsModel D φ := by
  obtain ⟨α, hα⟩ := exists_root D hcard hv
  exact ⟨phi α, isModel_phi D hcard hv hα⟩

theorem countP_range_eq_card (Q : ℕ) (f : ℕ → Bool) :
    (List.range Q).countP f = ((range Q).filter (fun z => f z = true)).card := by
  induction Q with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, range_add_one, filter_insert]
    by_cases hk : f k = true
    · simp only [hk, ite_true]
      rw [card_insert_of_notMem (by simp)]; simp [hk]
    · simp only [hk, Bool.false_eq_true, ite_false]; simp [hk]

variable {D} {φ : ℕ → F}

theorem IsModel.image_range (hM : IsModel D φ) : (range D.Q).image φ = univ := by
  ext y
  simp only [mem_image, mem_range, mem_univ, iff_true]
  exact hM.surj y

theorem IsModel.injOn (hM : IsModel D φ) : Set.InjOn φ (range D.Q : Set ℕ) :=
  fun a ha b hb hab => hM.inj a b (mem_range.mp ha) (mem_range.mp hb) hab

theorem IsModel.sum_univ {β : Type*} [AddCommMonoid β] (hM : IsModel D φ) (f : F → β) :
    ∑ y : F, f y = ∑ a ∈ range D.Q, f (φ a) := by
  rw [← hM.image_range, sum_image hM.injOn]

theorem IsModel.sum_erase_zero {β : Type*} [AddCommMonoid β] (hM : IsModel D φ) (f : F → β) :
    ∑ y ∈ univ.erase (0 : F), f y = ∑ a ∈ (range D.Q).erase 0, f (φ a) := by
  have : univ.erase (0 : F) = ((range D.Q).erase 0).image φ := by
    have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
    ext y
    simp only [mem_erase, mem_univ, and_true, mem_image, mem_range]
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := hM.surj y
      refine ⟨a, ⟨?_, ha⟩, rfl⟩
      rintro rfl; exact hy hM.zero
    · rintro ⟨a, ⟨ha0, ha⟩, rfl⟩ h
      exact ha0 (hM.inj a 0 ha hQ0 (h.trans hM.zero.symm))
  rw [this, sum_image (fun a ha b hb hab => hM.injOn (mem_of_mem_erase ha)
    (mem_of_mem_erase hb) hab)]

theorem IsModel.card_filter (hM : IsModel D φ) (p : F → Prop) [DecidablePred p] :
    (univ.filter p).card = ((range D.Q).filter (fun a => p (φ a))).card := by
  rw [← hM.image_range, filter_image, card_image_of_injOn]
  exact fun a ha b hb hab => hM.injOn (mem_of_mem_filter a ha) (mem_of_mem_filter b hb) hab

theorem IsModel.xor_eq (hM : IsModel D φ) {a b : ℕ} : φ (a ^^^ b) = φ a + φ b := hM.xor a b

theorem IsModel.phi_sqIter (hM : IsModel D φ) (k y : ℕ) (hy : y < D.Q) :
    φ (D.sqIter k y) = φ y ^ (2 ^ k) := by
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  induction k generalizing y with
  | zero => simp [Data.sqIter]
  | succ k ih =>
    rw [Data.sqIter, ih _ (D.cmul_lt hQ0 _ _), hM.mul _ _ hy hy, ← sq, ← pow_mul, pow_succ,
      mul_comm 2]

theorem IsModel.phi_ctr (hM : IsModel D φ) (y : ℕ) (hy : y < D.Q) :
    φ (D.ctr y) = absTrace D.n (φ y) := by
  unfold Data.ctr absTrace
  have key : ∀ (N a : ℕ), φ ((List.range N).foldl (fun acc i => acc ^^^ D.sqIter i y) a) =
      φ a + ∑ i ∈ range N, φ y ^ (2 ^ i) := by
    intro N
    induction N with
    | zero => intro a; simp
    | succ N ih =>
      intro a
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hM.xor, ih,
        sum_range_succ, hM.phi_sqIter N y hy, add_assoc]
  rw [key, hM.zero, zero_add]

theorem IsModel.gbit_iff (hM : IsModel D φ) (hgood : D.checkGood = true) {p : ℕ}
    (hp : p < D.Q) : D.gbit p = true ↔ Good D.n (φ p) := by
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  rw [D.checkGood_spec hgood p hp]
  unfold Data.goodFn Good
  have h1 : φ p = 1 ↔ p = 1 := by
    constructor
    · intro h; exact hM.inj p 1 hp (by have := hM.Qpos; omega) (h.trans hM.one.symm)
    · rintro rfl; exact hM.one
  have h0 : φ p ≠ 0 ↔ p ≠ 0 := by
    constructor
    · rintro h rfl; exact h hM.zero
    · intro h h'; exact h (hM.inj p 0 hp hQ0 (h'.trans hM.zero.symm))
  have htr : absTrace D.n (φ p)⁻¹ = 0 ↔ D.ctr (D.cinv p) = 0 := by
    rw [← hM.inv p hp, ← hM.phi_ctr _ (D.cinv_lt hQ0 p)]
    constructor
    · intro h; exact hM.inj _ 0 (D.ctr_lt hQ0 _ (D.cinv_lt hQ0 p)) hQ0 (h.trans hM.zero.symm)
    · intro h; rw [h, hM.zero]
  rw [h1, h0, htr]
  simp [bne_iff_ne]

theorem IsModel.chi_eq (hM : IsModel D φ) {y : ℕ} (hy : y < D.Q) :
    chi D.n (φ y) = D.chiC y := by
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  unfold chi Data.chiC
  rw [← hM.phi_ctr y hy]
  have : φ (D.ctr y) = 0 ↔ D.ctr y = 0 := by
    constructor
    · intro h; exact hM.inj _ 0 (D.ctr_lt hQ0 y hy) hQ0 (h.trans hM.zero.symm)
    · intro h; rw [h, hM.zero]
  simp only [this]

theorem IsModel.memC_iff (hM : IsModel D φ) (hgood : D.checkGood = true)
    (hcard : Fintype.card F = 2 ^ D.n) (hn : Odd D.n) {x g z : ℕ} (hx : x < D.Q)
    (hg : g < D.Q) (hz : z < D.Q) (hoff : φ g ≠ (φ x)⁻¹) :
    D.memC x g z = true ↔ φ z ∈ E (φ x) (φ g) := by
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  rw [mem_E_iff hcard hn hoff, Data.memC, hM.gbit_iff hgood (D.cmul_lt hQ0 _ _),
    hM.mul _ _ (D.xor_lt hx hz) (D.xor_lt hg (D.cinv_lt hQ0 z)), hM.xor, hM.xor, hM.inv z hz]

theorem IsModel.card_E_eq (hM : IsModel D φ) (hgood : D.checkGood = true)
    (hcard : Fintype.card F = 2 ^ D.n) (hn : Odd D.n) {x g : ℕ} (hx : x < D.Q)
    (hg : g < D.Q) (hoff : φ g ≠ (φ x)⁻¹) : (E (φ x) (φ g)).card = D.cnt x g := by
  have : E (φ x) (φ g) = univ.filter (fun y => y ∈ E (φ x) (φ g)) := by
    ext y; simp
  rw [this, hM.card_filter, Data.cnt, countP_range_eq_card]
  congr 1
  refine filter_congr fun z hz => ?_
  exact (hM.memC_iff hgood hcard hn hx hg (mem_range.mp hz) hoff).symm

theorem IsModel.kloosterman_eq (hM : IsModel D φ) {v : ℕ} (hv : v < D.Q) :
    kloosterman D.n (φ v) = D.klC v := by
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  unfold kloosterman Data.klC
  rw [hM.sum_erase_zero]
  refine sum_congr rfl fun z hz => ?_
  have hz' := mem_range.mp (mem_of_mem_erase hz)
  rw [← hM.chi_eq (D.xor_lt (D.cmul_lt hQ0 _ _) (D.cinv_lt hQ0 z)), hM.xor,
    hM.mul _ _ hv hz', hM.inv z hz']

end ModelF

end APNInverseDistance
