import Conjectures.FugledeCyclicDensity.Cuts

/-!
# Packings with prescribed words and the four-point construction

Usable positions, packings of several labels with words of prescribed digits, and four labels
whose differences realize the three elements of a zero-sum triple up to units, twice each.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

/-- A position, or infinity for `none`, is usable for the frequency `x` when the test holds
there and at every free position that comes earlier in the row order. -/
def Us (B : Finset (G p n h)) : Option ℕ → ZMod h → Prop
  | some l, x => l ∈ lev B ∧ F B l x ∧ ∀ j < n, j ∉ lev B → l < j → F B j x
  | none, x => hat B (0, x) ≠ 0 ∧ ∀ j < n, j ∉ lev B → F B j x

/-- Nonzero frequencies with a usable position. -/
def W (B : Finset (G p n h)) (x : ZMod h) : Prop := x ≠ 0 ∧ ∃ u, Us B u x

lemma Us.unit (hph : p.Coprime h) {B : Finset (G p n h)} {u : Option ℕ} {x : ZMod h}
    (H : Us B u x) (w : (ZMod h)ˣ) : Us B u (w * x) := by
  cases u with
  | some l => exact ⟨H.1, F_unit hph w H.2.1, fun j h1 h2 h3 => F_unit hph w (H.2.2 j h1 h2 h3)⟩
  | none =>
    refine ⟨fun h0 => H.1 ?_, fun j h1 h2 => F_unit hph w (H.2 j h1 h2)⟩
    have := hat_unit hph B _ 1 w⁻¹ h0
    simpa using this

/-- The first difference of two words is usable for the label difference `y`. -/
def Sep (B : Finset (G p n h)) (y : ZMod h) (w w' : ℕ → ℕ) : Prop :=
  (∃ l, Us B (some l) y ∧ w l ≠ w' l ∧ ∀ l' ∈ lev B, l < l' → w l' = w' l') ∨
    (Us B none y ∧ ∀ l' ∈ lev B, w l' = w' l')

/-- There are `k` labels with words whose first differences are usable. -/
def Pk (B : Finset (G p n h)) (k : ℕ) : Prop :=
  ∃ (lab : Fin k → ZMod h) (word : Fin k → ℕ → ℕ), (∀ i l, word i l < p) ∧
    ∀ i j, i < j → lab i ≠ lab j ∧ Sep B (lab i - lab j) (word i) (word j)

lemma Sep.symm (hph : p.Coprime h) {B : Finset (G p n h)} {y y' : ZMod h} {w w' : ℕ → ℕ}
    (H : Sep B (y - y') w w') : Sep B (y' - y) w' w := by
  have h1 : y' - y = ((-1 : (ZMod h)ˣ) : ZMod h) * (y - y') := by simp
  rw [h1]
  rcases H with ⟨l, a, b, c⟩ | ⟨a, b⟩
  · exact Or.inl ⟨l, a.unit hph _, b.symm, fun l' h1 h2 => (c l' h1 h2).symm⟩
  · exact Or.inr ⟨a.unit hph _, fun l' h1 => (b l' h1).symm⟩

/-- The full column over a label. -/
def col (y : ZMod h) : Finset (G p n h) := univ.filter fun b => b.2 = y

lemma col_eq (y : ZMod h) : (col y : Finset (G p n h)) = univ ×ˢ {y} := by
  ext ⟨a, b⟩; simp [col, eq_comm]

lemma card_col (y : ZMod h) : (col y : Finset (G p n h)).card = p ^ n := by
  rw [col_eq, card_product, card_univ, ZMod.card, card_singleton, mul_one]

lemma spl_col (hph : p.Coprime h) (y : ZMod h) {j : ℕ} (hj : j < n) :
    Spl (col y : Finset (G p n h)) (fun _ => 1) j := by
  rw [← E_zero_zero]
  refine spl_of_hat hph hj ?_
  rw [hat, col_eq, sum_product]
  simp only [sum_singleton, E, zero_mul, AddChar.map_zero_eq_one, mul_one]
  have h1 := AddChar.sum_mulShift ((p : ZMod (p ^ n)) ^ (n - 1 - j))
    (ZMod.isPrimitive_stdAddChar (p ^ n))
  rw [ite_eq_right] at h1
  · simpa [mul_comm] using h1
  · intro h2
    have h2 : ((p ^ (n - 1 - j) : ℕ) : ZMod (p ^ n)) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at h2
    omega

/-- Separated words give a packing with free digits at all positions that do not split. -/
lemma Pk.exists_set (hph : p.Coprime h) {B : Finset (G p n h)} {k : ℕ} (H : Pk B k) :
    ∃ T : Finset (G p n h), NZ B T ∧ T.card * p ^ (lev B).card = k * p ^ n := by
  classical
  obtain ⟨lab, word, hw, H⟩ := H
  have H' : ∀ i j, i ≠ j → lab i ≠ lab j ∧ Sep B (lab i - lab j) (word i) (word j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact H i j h1
    · exact ⟨(H j i h1).1.symm, (H j i h1).2.symm hph⟩
  let T : Fin k → Finset (G p n h) := fun i =>
    sel (col (lab i)) (dual B) fun l _ => word i (n - 1 - l)
  have hT : ∀ {i t}, t ∈ T i → t.2 = lab i ∧
      ∀ l ∈ lev B, dig p (n - 1 - l) t.1.val = word i l := by
    intro i t ht
    obtain ⟨h1, h2⟩ := mem_sel.1 ht
    refine ⟨(mem_filter.1 h1).2, fun l hl => ?_⟩
    have hln := (mem_lev.1 hl).1
    have e : n - 1 - (n - 1 - l) = l := by omega
    have := h2 (n - 1 - l) (mem_dual.2 ⟨by omega, by rwa [e]⟩)
    rwa [e] at this
  refine ⟨univ.biUnion T, ?_, ?_⟩
  · intro t ht t' ht' hne
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 ht
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 ht'
    obtain ⟨e1, d1⟩ := hT hi
    obtain ⟨e2, d2⟩ := hT hj
    change hat B (t.1 - t'.1, t.2 - t'.2) ≠ 0
    by_cases hij : i = j
    · subst hij
      obtain ⟨l, hl, h1⟩ := ne_first (e1.trans e2.symm) hne
      rw [hat_sub_iff hph hl h1, e1, e2, sub_self]
      by_contra h2
      have h3 : n - 1 - l ∈ lev B := mem_lev.2 ⟨by omega, h2⟩
      have h4 := (d1 _ h3).trans (d2 _ h3).symm
      rw [show n - 1 - (n - 1 - l) = l by omega] at h4
      exact h1.2 h4
    · rw [e1, e2]
      obtain ⟨-, hs⟩ := H' i j hij
      by_cases hz : t.1 = t'.1
      · rw [hz, sub_self]
        rcases hs with ⟨l, a, b, -⟩ | ⟨a, -⟩
        · exact absurd (by rw [← d1 l a.1, ← d2 l a.1, hz]) b
        · exact a.1
      · obtain ⟨m, hm, h1⟩ := exists_first (p := p) (m := n) (w := t.1.val) (w' := t'.1.val)
          (by rw [pre_val, pre_val]; exact fun h => hz (ZMod.val_injective _ h))
        rw [hat_sub_iff hph hm h1]
        set q := n - 1 - m with hq
        have hqm : n - 1 - q = m := by omega
        have agree : ∀ l ∈ lev B, q < l → word i l = word j l := by
          intro l hl hql
          have := (mem_lev.1 hl).1
          rw [← d1 l hl, ← d2 l hl]
          exact dig_eq_of_pre (by omega) h1.1
        by_cases hqB : q ∈ lev B
        · have hne : word i q ≠ word j q := by
            rw [← d1 q hqB, ← d2 q hqB, hqm]; exact h1.2
          rcases hs with ⟨l, a, b, c⟩ | ⟨-, b⟩
          · have : l = q := by
              rcases lt_trichotomy l q with h3 | h3 | h3
              · exact absurd (c q hqB h3) hne
              · exact h3
              · exact absurd (agree l a.1 h3) b
            exact this ▸ a.2.1
          · exact absurd (b q hqB) hne
        · rcases hs with ⟨l, a, b, -⟩ | ⟨a, -⟩
          · refine a.2.2 q (by omega) hqB ?_
            rcases lt_trichotomy l q with h3 | h3 | h3
            · exact h3
            · exact absurd (h3 ▸ a.1) hqB
            · exact absurd (agree l a.1 h3) b
          · exact a.2 q (by omega) hqB
  · rw [card_biUnion, sum_mul, sum_congr rfl (g := fun _ => p ^ n)]
    · simp
    · intro i _
      have := sel_all (B := (col (lab i) : Finset (G p n h))) (φ := fun _ => 1)
        (c := fun l _ => word i (n - 1 - l)) (fun _ _ => hw _ _) (dual B)
        (fun l hl => spl_col hph _ (mem_dual.1 hl).1)
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      rw [card_dual, card_col, mul_comm] at this
      exact_mod_cast this
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro t h1 h2
      exact (H' i j hij).1 ((hT h1).1.symm.trans (hT h2).1)

/-- The size bound for a packing of `k` labels. -/
lemma Pk.bound (hph : p.Coprime h) {A B : Finset (G p n h)} (H : Pair A B) {k v s : ℕ}
    (hB : B.card = p ^ v * s) (hs : ¬ p ∣ s) (hk : Pk B k) :
    k * p ^ (v - (lev B).card) * s ≤ h := by
  obtain ⟨T, h1, h2⟩ := hk.exists_set hph
  have h3 := h1.card_le H
  have h4 := card_lev_le hph hB hs
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.out.pos (n + (lev B).card))
  calc p ^ (n + (lev B).card) * (k * p ^ (v - (lev B).card) * s)
      = k * p ^ n * (p ^ ((lev B).card + (v - (lev B).card)) * s) := by
        rw [pow_add, pow_add]; ring
    _ = T.card * B.card * p ^ (lev B).card := by
        rw [Nat.add_sub_cancel' h4, ← hB, ← h2]; ring
    _ ≤ p ^ n * h * p ^ (lev B).card := Nat.mul_le_mul_right _ h3
    _ = p ^ (n + (lev B).card) * h := by rw [pow_add]; ring

lemma pk_one (B : Finset (G p n h)) : Pk B 1 :=
  ⟨fun _ => 0, fun _ _ => 0, fun _ _ => hp.out.pos, fun i j hij => by omega⟩

/-! ### Four labels from a triangle -/

/-- `y` is a unit multiple of `x`. -/
def Rel {R : Type*} [CommRing R] (x y : R) : Prop := ∃ u : Rˣ, y = u * x

/-- Each triple of sum zero is realized, up to units, on the three perfect matchings of four
labels. -/
def Real4 (R : Type*) [CommRing R] : Prop := ∀ x y z : R, x + y + z = 0 → ∃ a b c d : R,
  Rel x (a - b) ∧ Rel x (c - d) ∧ Rel y (a - c) ∧ Rel y (b - d) ∧ Rel z (a - d) ∧ Rel z (b - c)

lemma Rel.neg {R : Type*} [CommRing R] {x y : R} (H : Rel x y) : Rel x (-y) := by
  obtain ⟨u, rfl⟩ := H
  exact ⟨-u, by simp⟩

lemma Rel.of_unit {R : Type*} [CommRing R] {x y c : R} (hc : IsUnit c) (H : y = c * x) :
    Rel x y := ⟨hc.unit, H⟩

lemma Real4.prod {R R' : Type*} [CommRing R] [CommRing R'] (H : Real4 R) (H' : Real4 R') :
    Real4 (R × R') := by
  have comb : ∀ {x y : R} {x' y' : R'}, Rel x y → Rel x' y' → Rel (x, x') (y, y') := by
    rintro x y x' y' ⟨u, rfl⟩ ⟨u', rfl⟩
    exact ⟨MulEquiv.prodUnits.symm (u, u'), rfl⟩
  rintro ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩ h0
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩ := H x y z (congrArg Prod.fst h0)
  obtain ⟨a', b', c', d', h1', h2', h3', h4', h5', h6'⟩ := H' x' y' z' (congrArg Prod.snd h0)
  exact ⟨(a, a'), (b, b'), (c, c'), (d, d'), comb h1 h1', comb h2 h2', comb h3 h3', comb h4 h4',
    comb h5 h5', comb h6 h6'⟩

lemma Real4.equiv {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R') (H : Real4 R) :
    Real4 R' := by
  have tr : ∀ {x : R'} {a b : R}, Rel (e.symm x) (a - b) → Rel x (e a - e b) := by
    rintro x a b ⟨u, hu⟩
    exact ⟨Units.map e.toMonoidHom u, by rw [← map_sub, hu]; simp⟩
  intro x y z h0
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩ := H (e.symm x) (e.symm y) (e.symm z)
    (by rw [← map_add, ← map_add, h0, map_zero])
  exact ⟨e a, e b, e c, e d, tr h1, tr h2, tr h3, tr h4, tr h5, tr h6⟩

/-- The local construction when the second element is a multiple of the first. -/
lemma real4_dvd {R : Type*} [CommRing R] (hR : ∀ q : R, IsUnit q ∨ IsNilpotent q)
    (h2 : (IsUnit (2 : R) ∧ IsUnit (3 : R)) ∨ ∀ q : R, IsUnit q → IsUnit (1 + q) → (1 : R) = 0)
    (x q z : R) (h0 : x + x * q + z = 0) : ∃ a b c d : R,
    Rel x (a - b) ∧ Rel x (c - d) ∧ Rel (x * q) (a - c) ∧ Rel (x * q) (b - d) ∧
      Rel z (a - d) ∧ Rel z (b - c) := by
  have hz : z = -(1 + q) * x := by linear_combination h0
  rcases hR q with hq | hq
  · rcases hR (1 + q) with hq' | hq'
    · rcases h2 with ⟨h2, h3⟩ | h2
      · refine ⟨0, x, 2 * x, 3 * x, .of_unit isUnit_one.neg (by ring),
          .of_unit isUnit_one.neg (by ring), .of_unit (c := -2 * ↑hq.unit⁻¹) ?_ ?_,
          .of_unit (c := -2 * ↑hq.unit⁻¹) ?_ ?_, .of_unit (c := 3 * ↑hq'.unit⁻¹) ?_ ?_,
          .of_unit (c := ↑hq'.unit⁻¹) (Units.isUnit _) ?_⟩
        · exact h2.neg.mul (Units.isUnit _)
        · linear_combination (2 * x) * hq.val_inv_mul
        · exact h2.neg.mul (Units.isUnit _)
        · linear_combination (2 * x) * hq.val_inv_mul
        · exact h3.mul (Units.isUnit _)
        · rw [hz]; linear_combination (3 * x) * hq'.val_inv_mul
        · rw [hz]; linear_combination x * hq'.val_inv_mul
      · have hs : ∀ a : R, a = 0 := fun a => by rw [← mul_one a, h2 q hq hq', mul_zero]
        have hr : ∀ a b : R, Rel a b := fun a b => ⟨1, by rw [hs a, hs b, mul_zero]⟩
        exact ⟨0, 0, 0, 0, hr _ _, hr _ _, hr _ _, hr _ _, hr _ _, hr _ _⟩
    · refine ⟨0, x, x + z, z, .of_unit isUnit_one.neg (by ring), .of_unit isUnit_one (by ring),
        .of_unit (c := 1) isUnit_one ?_, .of_unit (c := (2 + q) * ↑hq.unit⁻¹) ?_ ?_,
        .of_unit isUnit_one.neg (by ring), .of_unit isUnit_one.neg (by ring)⟩
      · linear_combination -h0
      · refine IsUnit.mul ?_ (Units.isUnit _)
        have := hq'.isUnit_one_add
        rwa [show 1 + (1 + q) = 2 + q by ring] at this
      · rw [hz]; linear_combination (-(2 + q) * x) * hq.val_inv_mul
  · have u1 : IsUnit (1 + q) := hq.isUnit_one_add
    have u2 : IsUnit (1 - q) := hq.isUnit_one_sub
    refine ⟨0, x, x * q, x + x * q, .of_unit isUnit_one.neg (by ring),
      .of_unit isUnit_one.neg (by ring), .of_unit isUnit_one.neg (by ring),
      .of_unit isUnit_one.neg (by ring), .of_unit isUnit_one (by linear_combination -h0),
      .of_unit (c := -(1 - q) * ↑u1.unit⁻¹) (u2.neg.mul (Units.isUnit _)) ?_⟩
    rw [hz]; linear_combination (-(1 - q) * x) * u1.val_inv_mul

lemma zmod_eq_unit_mul {ℓ k : ℕ} [Fact ℓ.Prime] (a : ZMod (ℓ ^ k)) :
    a = 0 ∨ ∃ i < k, ∃ u : (ZMod (ℓ ^ k))ˣ, a = u * (ℓ : ZMod (ℓ ^ k)) ^ i := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    obtain ⟨i, hi, h1⟩ := exists_first (p := ℓ) (m := k) (w := a.val)
      (w' := (0 : ZMod (ℓ ^ k)).val)
      (by rw [pre_val, pre_val]; exact fun h => ha (ZMod.val_injective _ h))
    obtain ⟨u, hu⟩ := sub_eq_unit_mul h1.1 h1.2
    exact ⟨i, hi, u, by rwa [sub_zero] at hu⟩

lemma zmod_two_aux : ∀ w : ZMod 2, w ≠ 0 → 1 + w ≠ 0 → False := by decide

lemma real4_prime_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (h3 : ¬ 3 ∣ ℓ ^ k) : Real4 (ZMod (ℓ ^ k)) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro x y z _
    have hs : ∀ a b : ZMod (ℓ ^ 0), a = b := by rw [pow_zero]; exact fun a b => Subsingleton.elim a b
    have hr : ∀ a b : ZMod (ℓ ^ 0), Rel a b := fun a b => ⟨1, hs _ _⟩
    exact ⟨0, 0, 0, 0, hr _ _, hr _ _, hr _ _, hr _ _, hr _ _, hr _ _⟩
  have hl3 : ℓ ≠ 3 := by rintro rfl; exact h3 (dvd_pow_self _ hk.ne')
  have hnil : IsNilpotent (ℓ : ZMod (ℓ ^ k)) := ⟨k, by exact_mod_cast ZMod.natCast_self (ℓ ^ k)⟩
  have hR : ∀ q : ZMod (ℓ ^ k), IsUnit q ∨ IsNilpotent q := by
    intro q
    rcases zmod_eq_unit_mul q with rfl | ⟨i, -, u, rfl⟩
    · exact Or.inr IsNilpotent.zero
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · left; simp
      · right
        exact (Commute.all _ _).isNilpotent_mul_left (hnil.pow_of_pos hi.ne')
  have h2 : (IsUnit (2 : ZMod (ℓ ^ k)) ∧ IsUnit (3 : ZMod (ℓ ^ k))) ∨
      ∀ q : ZMod (ℓ ^ k), IsUnit q → IsUnit (1 + q) → (1 : ZMod (ℓ ^ k)) = 0 := by
    by_cases hl2 : ℓ = 2
    · right
      intro q h1 h2
      subst hl2
      exfalso
      let f := ZMod.castHom (dvd_pow_self 2 hk.ne') (ZMod 2)
      have h1' := h1.map f
      have h2' := h2.map f
      rw [map_add, map_one] at h2'
      exact zmod_two_aux _ (isUnit_iff_ne_zero.1 h1') (isUnit_iff_ne_zero.1 h2')
    · left
      constructor
      · have : IsUnit ((2 : ℕ) : ZMod (ℓ ^ k)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact ((Nat.coprime_primes Nat.prime_two hℓ).2 (Ne.symm hl2)).pow_right _
        exact_mod_cast this
      · have : IsUnit ((3 : ℕ) : ZMod (ℓ ^ k)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact ((Nat.coprime_primes Nat.prime_three hℓ).2 (Ne.symm hl3)).pow_right _
        exact_mod_cast this
  have hdvd : ∀ x y : ZMod (ℓ ^ k), x ∣ y ∨ y ∣ x := by
    intro x y
    rcases zmod_eq_unit_mul x with rfl | ⟨i, -, u, rfl⟩
    · exact Or.inr (dvd_zero _)
    rcases zmod_eq_unit_mul y with rfl | ⟨j, -, w, rfl⟩
    · exact Or.inl (dvd_zero _)
    rcases le_total i j with hij | hij
    · left; rw [Units.mul_left_dvd, Units.dvd_mul_left]; exact pow_dvd_pow _ hij
    · right; rw [Units.mul_left_dvd, Units.dvd_mul_left]; exact pow_dvd_pow _ hij
  intro x y z h0
  rcases hdvd x y with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact real4_dvd hR h2 x q z h0
  · obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩ := real4_dvd hR h2 y q z (by rw [← h0]; ring)
    exact ⟨a, c, b, d, h3, h4, h1, h2, h5, by simpa using h6.neg⟩

/-- The four-point construction in `ZMod h` for `h` prime to three. -/
lemma real4_zmod (h : ℕ) (h0 : h ≠ 0) (h3 : ¬ 3 ∣ h) : Real4 (ZMod h) := by
  induction h using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl h0
  | one =>
    have := real4_prime_pow (k := 0) Nat.prime_two (by norm_num)
    rwa [pow_zero] at this
  | prime_pow ℓ k hℓ _ => exact real4_prime_pow hℓ h3
  | coprime a b ha hb hab iha ihb =>
    exact ((iha (by omega) fun h => h3 (h.mul_right _)).prod
      (ihb (by omega) fun h => h3 (h.mul_left _))).equiv (ZMod.chineseRemainder hab).symm

end FugledeCyclicDensity
