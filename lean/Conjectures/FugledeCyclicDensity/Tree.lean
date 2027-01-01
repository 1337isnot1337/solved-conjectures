import Conjectures.FugledeCyclicDensity.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Prescribed digits, divisibility of Fourier coefficients and packings

Selections that retain one child at each prefix, Fourier inversion for integer functions on
`ZMod h` modulo a prime, splitting levels, and the packing bound.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

/-! ### Selections -/

/-- The elements of `B` whose digit at each position `l ∈ P` is the one prescribed by `c` at
the prefix below `l`. -/
def sel (B : Finset (G p n h)) (P : Finset ℕ) (c : ℕ → ℕ → ℕ) : Finset (G p n h) :=
  B.filter fun b => ∀ l ∈ P, dig p l b.1.val = c l (pre p l b.1.val)

lemma mem_sel {B : Finset (G p n h)} {P : Finset ℕ} {c : ℕ → ℕ → ℕ} {b : G p n h} :
    b ∈ sel B P c ↔ b ∈ B ∧ ∀ l ∈ P, dig p l b.1.val = c l (pre p l b.1.val) := mem_filter

lemma sel_step {B : Finset (G p n h)} {φ : G p n h → ℂ} {m : ℕ} {P : Finset ℕ} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) (hm : ∀ l ∈ P, l < m) (H : Spl B φ m) :
    (p : ℂ) * ∑ b ∈ sel B (insert m P) c, φ b = ∑ b ∈ sel B P c, φ b := by
  classical
  have hQ : ∀ w, (∀ l ∈ P, dig p l (pre p m w) = c l (pre p l (pre p m w))) ↔
      ∀ l ∈ P, dig p l w = c l (pre p l w) := by
    intro w
    refine forall₂_congr fun l hl => ?_
    rw [dig_pre (hm l hl), pre_pre (hm l hl).le]
  have := H.peel (fun w => ∀ l ∈ P, dig p l w = c l (pre p l w)) (c m) (hc m)
  simp only [hQ] at this
  rw [sel, sel, ← this]
  congr 2
  refine filter_congr fun b _ => ?_
  rw [forall_mem_insert, and_comm]

lemma sel_empty (B : Finset (G p n h)) (c : ℕ → ℕ → ℕ) : sel B ∅ c = B := by simp [sel]

/-- Each splitting position divides the weight of a selection by `p`. -/
lemma sel_all {B : Finset (G p n h)} {φ : G p n h → ℂ} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) (P : Finset ℕ) (H : ∀ l ∈ P, Spl B φ l) :
    (p : ℂ) ^ P.card * ∑ b ∈ sel B P c, φ b = ∑ b ∈ B, φ b := by
  induction P using Finset.induction_on_max with
  | empty => simp [sel_empty]
  | insert m P hm ih =>
    rw [card_insert_of_notMem (fun h => lt_irrefl _ (hm m h)), pow_succ, mul_assoc,
      sel_step hc hm (H m (mem_insert_self _ _)), ih fun l hl => H l (mem_insert_of_mem hl)]

/-- A free splitting position makes the weight of a selection a multiple of `p`. -/
lemma sel_free {B : Finset (G p n h)} {φ : G p n h → ℂ} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) (q : ℕ) (hq : Spl B φ q) (P : Finset ℕ) (hqP : q ∉ P)
    (H : ∀ l ∈ P, q < l → Spl B φ l) :
    ∑ b ∈ sel B P c, φ b = (p : ℂ) * ∑ b ∈ sel B (insert q P) c, φ b := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction P using Finset.induction_on_max with
  | empty => rw [sel_step hc (by simp) hq]
  | insert m P hm ih =>
    rcases lt_or_gt_of_ne (show q ≠ m from fun h => hqP (h ▸ mem_insert_self _ _)) with h1 | h1
    · apply mul_left_cancel₀ hp0
      have hqP' : q ∉ P := fun h => hqP (mem_insert_of_mem h)
      have hS := H m (mem_insert_self _ _) h1
      rw [sel_step hc hm hS, ih hqP' fun l hl => H l (mem_insert_of_mem hl), insert_comm,
        sel_step hc (fun l hl => ?_) hS]
      rcases mem_insert.1 hl with rfl | hl
      · exact h1
      · exact hm l hl
    · rw [sel_step hc (fun l hl => ?_) hq]
      rcases mem_insert.1 hl with rfl | hl
      · exact h1
      · exact (hm l hl).trans h1

/-! ### Divisibility by `p` in the algebraic integers -/

/-- `z` is `p` times an algebraic integer. -/
def Dv (p : ℕ) (z : ℂ) : Prop := ∃ w : ℂ, IsIntegral ℤ w ∧ z = p * w

lemma Dv.zero : Dv p 0 := ⟨0, isIntegral_zero, by simp⟩

lemma Dv.add {z z' : ℂ} (H : Dv p z) (H' : Dv p z') : Dv p (z + z') := by
  obtain ⟨w, h1, rfl⟩ := H
  obtain ⟨w', h2, rfl⟩ := H'
  exact ⟨w + w', h1.add h2, by ring⟩

lemma Dv.neg {z : ℂ} (H : Dv p z) : Dv p (-z) := by
  obtain ⟨w, h1, rfl⟩ := H
  exact ⟨-w, h1.neg, by ring⟩

lemma Dv.sub {z z' : ℂ} (H : Dv p z) (H' : Dv p z') : Dv p (z - z') := by
  rw [sub_eq_add_neg]; exact H.add H'.neg

lemma Dv.mul {z z' : ℂ} (H : Dv p z) (H' : IsIntegral ℤ z') : Dv p (z * z') := by
  obtain ⟨w, h1, rfl⟩ := H
  exact ⟨w * z', h1.mul H', by ring⟩

lemma Dv.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (H : ∀ i ∈ s, Dv p (f i)) :
    Dv p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dv.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (H a (mem_insert_self _ _)).add (ih fun i hi => H i (mem_insert_of_mem hi))

lemma isIntegral_int (m : ℤ) : IsIntegral ℤ (m : ℂ) := isIntegral_algebraMap (R := ℤ) (x := m)

lemma Dv.int {m : ℤ} (H : (p : ℤ) ∣ m) : Dv p (m : ℂ) := by
  obtain ⟨k, rfl⟩ := H
  exact ⟨k, isIntegral_int k, by push_cast; rfl⟩

lemma Dv.int_iff {m : ℤ} : Dv p (m : ℂ) ↔ (p : ℤ) ∣ m := by
  refine ⟨?_, Dv.int⟩
  rintro ⟨w, hw, h1⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h2 : w = ((m / p : ℚ) : ℂ) := by
    push_cast; rw [h1]; field_simp
  have h3 : IsIntegral ℤ ((m : ℚ) / p) := by
    rw [h2] at hw
    exact (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 hw
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  refine ⟨k, ?_⟩
  have h4 : (k : ℚ) = m / p := hk
  rw [eq_div_iff hp1] at h4
  have : k * p = m := by exact_mod_cast h4
  rw [← this, mul_comm]

/-- A multiplier coprime to `p` can be cancelled. -/
lemma Dv.cancel {k : ℕ} (hk : p.Coprime k) {z : ℂ} (hz : IsIntegral ℤ z) (H : Dv p (k * z)) :
    Dv p z := by
  have h1 := Int.gcd_eq_gcd_ab p k
  rw [show Int.gcd p k = 1 from by simpa using hk] at h1
  have h2 : z = p * ((Int.gcdA p k : ℤ) * z) + k * z * ((Int.gcdB p k : ℤ) : ℂ) := by
    have h3 : (1 : ℂ) = p * (Int.gcdA p k : ℤ) + k * (Int.gcdB p k : ℤ) := by exact_mod_cast h1
    linear_combination z * h3
  rw [h2]
  exact Dv.add ⟨_, (isIntegral_int _).mul hz, rfl⟩ (H.mul (isIntegral_int _))

/-! ### Fourier transform of integer functions on `ZMod h` -/

/-- The Fourier transform on the label group. -/
noncomputable def ft (f : ZMod h → ℤ) (x : ZMod h) : ℂ := ∑ y, (f y : ℂ) * ZMod.stdAddChar (x * y)

lemma isIntegral_char (x : ZMod h) : IsIntegral ℤ (ZMod.stdAddChar x : ℂ) := by
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero (NeZero.ne h)) ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp [isIntegral_one]

lemma isIntegral_ft (f : ZMod h → ℤ) (x : ZMod h) : IsIntegral ℤ (ft f x) :=
  IsIntegral.sum _ fun _ _ => (isIntegral_int _).mul (isIntegral_char _)

lemma ft_add (f g : ZMod h → ℤ) (x : ZMod h) : ft (f + g) x = ft f x + ft g x := by
  simp [ft, add_mul, sum_add_distrib]

lemma ft_sub (f g : ZMod h → ℤ) (x : ZMod h) : ft (f - g) x = ft f x - ft g x := by
  simp [ft, sub_mul, sum_sub_distrib]

lemma ft_neg (f : ZMod h → ℤ) (x : ZMod h) : ft (-f) x = - ft f x := by
  simp [ft]

lemma ft_one (x : ZMod h) : ft (1 : ZMod h → ℤ) x = if x = 0 then (h : ℂ) else 0 := by
  simp only [ft, Pi.one_apply, Int.cast_one, one_mul, mul_comm x]
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  split_ifs <;> simp

lemma sum_char (x : ZMod h) :
    ∑ y : ZMod h, (ZMod.stdAddChar (y * x) : ℂ) = if x = 0 then (h : ℂ) else 0 := by
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  split_ifs <;> simp

lemma ft_inv (f : ZMod h → ℤ) (y : ZMod h) :
    ∑ x, ft f x * ZMod.stdAddChar (-(x * y)) = h * f y := by
  simp only [ft, sum_mul]
  rw [sum_comm]
  have : ∀ y', ∑ x : ZMod h, (f y' : ℂ) * ZMod.stdAddChar (x * y') * ZMod.stdAddChar (-(x * y)) =
      f y' * if y' - y = 0 then (h : ℂ) else 0 := by
    intro y'
    rw [← sum_char, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp only [this, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- If all Fourier coefficients are divisible by `p`, so are all values. -/
lemma dvd_of_ft (hph : p.Coprime h) (f : ZMod h → ℤ) (H : ∀ x, Dv p (ft f x)) (y : ZMod h) :
    (p : ℤ) ∣ f y := by
  rw [← Dv.int_iff]
  refine Dv.cancel hph (isIntegral_int _) ?_
  rw [← ft_inv]
  exact Dv.sum _ _ fun x _ => (H x).mul (isIntegral_char _)

lemma ft_mul (f g : ZMod h → ℤ) (z : ZMod h) :
    h * ft (f * g) z = ∑ x, ft f x * ft g (z - x) := by
  have h1 : ∀ x, ft f x * ft g (z - x) =
      ∑ y, ∑ y', (f y * g y' : ℂ) * ZMod.stdAddChar (z * y') * ZMod.stdAddChar (x * (y - y')) := by
    intro x
    rw [ft, ft, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, mul_assoc ((f y : ℂ) * g y'),
      ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp only [h1]
  rw [sum_comm]
  rw [ft, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_char, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [Pi.mul_apply, Int.cast_mul]; ring

/-- The support of the Fourier transform of a product modulo `p` lies in the sumset. -/
lemma dv_ft_mul (hph : p.Coprime h) (f g : ZMod h → ℤ) (z : ZMod h)
    (H : ∀ x, Dv p (ft f x) ∨ Dv p (ft g (z - x))) : Dv p (ft (f * g) z) := by
  refine Dv.cancel hph (isIntegral_ft _ _) ?_
  rw [ft_mul]
  refine Dv.sum _ _ fun x _ => ?_
  rcases H x with h1 | h1
  · exact h1.mul (isIntegral_ft _ _)
  · rw [mul_comm]; exact h1.mul (isIntegral_ft _ _)

/-- The number of elements of `X` over each label. -/
def cnt (X : Finset (G p n h)) (y : ZMod h) : ℤ := (X.filter fun b => b.2 = y).card

lemma ft_cnt (X : Finset (G p n h)) (x : ZMod h) : ft (cnt X) x = ∑ b ∈ X, E (0, x) b := by
  rw [← sum_fiberwise X (fun b => b.2), ft]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (g := fun _ => (ZMod.stdAddChar (x * y) : ℂ))]
  · simp [cnt]
  · intro b hb
    rw [← (mem_filter.1 hb).2]; simp [E]

/-! ### Splitting levels -/

/-- The character test at column position `l` with label frequency `x`. -/
def F (B : Finset (G p n h)) (l : ℕ) (x : ZMod h) : Prop :=
  hat B ((p : ZMod (p ^ n)) ^ (n - 1 - l), x) ≠ 0

open Classical in
/-- The positions at which the unweighted counts of `B` split. -/
noncomputable def lev (B : Finset (G p n h)) : Finset ℕ := (range n).filter fun l => ¬ F B l 0

lemma mem_lev {B : Finset (G p n h)} {l : ℕ} : l ∈ lev B ↔ l < n ∧ ¬ F B l 0 := by
  classical simp [lev]

/-- The mirror images in `range n` of the positions at which `A` splits. -/
noncomputable def dual (A : Finset (G p n h)) : Finset ℕ :=
  (range n).filter fun l => n - 1 - l ∈ lev A

lemma mem_dual {A : Finset (G p n h)} {l : ℕ} : l ∈ dual A ↔ l < n ∧ n - 1 - l ∈ lev A := by
  simp [dual]

lemma card_dual (A : Finset (G p n h)) : (dual A).card = (lev A).card := by
  refine card_bij' (fun l _ => n - 1 - l) (fun l _ => n - 1 - l) ?_ ?_ ?_ ?_
  · intro l hl; exact (mem_dual.1 hl).2
  · intro l hl
    have := (mem_lev.1 hl).1
    exact mem_dual.2 ⟨by omega, by rwa [show n - 1 - (n - 1 - l) = l by omega]⟩
  · intro l hl; have := (mem_dual.1 hl).1; omega
  · intro l hl; have := (mem_lev.1 hl).1; omega

lemma spl_of_not_F (hph : p.Coprime h) {B : Finset (G p n h)} {l : ℕ} {x : ZMod h} (hl : l < n)
    (H : ¬ F B l x) : Spl B (E (0, x)) l := spl_of_hat hph hl (not_not.1 H)

lemma E_zero_zero : (E (0, 0) : G p n h → ℂ) = fun _ => 1 := funext fun b => E_zero_left b

lemma spl_of_lev (hph : p.Coprime h) {B : Finset (G p n h)} {l : ℕ} (H : l ∈ lev B) :
    Spl B (fun _ => 1) l := by
  rw [← E_zero_zero]; exact spl_of_not_F hph (mem_lev.1 H).1 (mem_lev.1 H).2

/-- The character sum at a difference with first differing digit `i`. -/
lemma hat_sub_iff (hph : p.Coprime h) {B : Finset (G p n h)} {i : ℕ} (hi : i < n)
    {z z' : ZMod (p ^ n)} {x : ZMod h}
    (h1 : pre p i z.val = pre p i z'.val ∧ dig p i z.val ≠ dig p i z'.val) :
    hat B (z - z', x) ≠ 0 ↔ F B (n - 1 - i) x := by
  obtain ⟨u, hu⟩ := sub_eq_unit_mul h1.1 h1.2
  rw [F, show n - 1 - (n - 1 - i) = i by omega, hu, not_iff_not]
  constructor
  · intro H
    have := hat_unit hph B _ u⁻¹ 1 H
    simpa using this
  · intro H
    have := hat_unit hph B _ u 1 H
    simpa using this

lemma F_unit (hph : p.Coprime h) {B : Finset (G p n h)} {l : ℕ} {x : ZMod h} (w : (ZMod h)ˣ)
    (H : F B l x) : F B l (w * x) := by
  intro h0
  have := hat_unit hph B _ 1 w⁻¹ h0
  exact H (by simpa using this)

lemma ne_first {b b' : G p n h} (h2 : b.2 = b'.2) (hne : b ≠ b') :
    ∃ l < n, pre p l b.1.val = pre p l b'.1.val ∧ dig p l b.1.val ≠ dig p l b'.1.val := by
  apply exists_first
  rw [pre_val, pre_val]
  exact fun H => hne (Prod.ext (ZMod.val_injective _ H) h2)

/-- Two elements of `A` with the same label first differ at the mirror of a splitting position
of `B`. -/
lemma Pair.first (hph : p.Coprime h) {A B : Finset (G p n h)} (H : Pair A B) {a a' : G p n h}
    (ha : a ∈ A) (ha' : a' ∈ A) (h2 : a.2 = a'.2) {l : ℕ} (hl : l < n)
    (h1 : pre p l a.1.val = pre p l a'.1.val ∧ dig p l a.1.val ≠ dig p l a'.1.val) :
    l ∈ dual B := by
  refine mem_dual.2 ⟨hl, mem_lev.2 ⟨by omega, ?_⟩⟩
  rw [← hat_sub_iff hph hl h1, not_not]
  have := H.2 a ha a' ha' (fun h => h1.2 (by rw [h]))
  rwa [show a - a' = (a.1 - a'.1, 0) from Prod.ext rfl (by simp [h2])] at this

/-- A set whose elements are pairwise separated by digits in `P` has size at most `p ^ |P|`. -/
lemma card_le_digits (X : Finset (G p n h)) (P : Finset ℕ)
    (H : ∀ a ∈ X, ∀ a' ∈ X, a ≠ a' → ∃ l ∈ P, dig p l a.1.val ≠ dig p l a'.1.val) :
    X.card ≤ p ^ P.card := by
  classical
  have : X.card ≤ Fintype.card (P → Fin p) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun a l => ⟨dig p l.1 a.1.val, dig_lt _ _⟩)
      (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro a ha a' ha' he
    by_contra hne
    obtain ⟨l, hl, h1⟩ := H a ha a' ha' hne
    exact h1 (congrArg Fin.val (congrFun he ⟨l, hl⟩))
  simpa using this

/-! ### Packings -/

/-- The character sum of `B` does not vanish at any nonzero difference of `T`. -/
def NZ (B T : Finset (G p n h)) : Prop := ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → hat B (t - t') ≠ 0

lemma card_mul_le {A T : Finset (G p n h)}
    (H : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ t ∈ T, ∀ t' ∈ T, a + t ≠ a' + t') :
    T.card * A.card ≤ p ^ n * h := by
  classical
  have : (A ×ˢ T).card ≤ Fintype.card (G p n h) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun q => q.1 + q.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    rintro ⟨a, t⟩ h1 ⟨a', t'⟩ h2 he
    rw [mem_coe, mem_product] at h1 h2
    by_cases haa : a = a'
    · subst haa; exact Prod.ext rfl (add_left_cancel he)
    · exact absurd he (H a h1.1 a' h2.1 haa t h1.2 t' h2.2)
  rwa [card_product, mul_comm, Fintype.card_prod, ZMod.card, ZMod.card] at this

/-- A set of frequencies without zero differences packs each partner. -/
lemma NZ.disjoint {A B T : Finset (G p n h)} (H : Pair A B) (hT : NZ B T) :
    ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ t ∈ T, ∀ t' ∈ T, a + t ≠ a' + t' := by
  intro a ha a' ha' hne t ht t' ht' he
  have h1 : a - a' = t' - t := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
  refine hT t' ht' t ht (fun h => hne ?_) (h1 ▸ H.2 a ha a' ha' hne)
  rwa [h, sub_self, sub_eq_zero] at h1

lemma NZ.card_le {A B T : Finset (G p n h)} (H : Pair A B) (hT : NZ B T) :
    T.card * B.card ≤ p ^ n * h := by
  rw [← H.1]; exact card_mul_le (hT.disjoint H)

end FugledeCyclicDensity
