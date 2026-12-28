import Conjectures.AbelianMinimumCovers.SmallCases
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The group `G_q` of order `2 ^ (q + 3)`

For `q ≥ 3` the group `Gq q hq` consists of the triples `(b, a, c)` with `b` and `a` in `ℤ/2^q`,
`a ^ 2 = 1`, `c ∈ ℤ/4` and `b ≡ c` modulo `2`. The product is
`(b, a, c) (b', a', c') = (b + a b', a a', c + c')`. The solutions of `a ^ 2 = 1` are `1`, `-1`,
`1 + 2^(q-1)` and `-1 - 2^(q-1)` (`sq_eq_one_iff`).
-/

namespace AbelianMinimumCovers

open Subgroup

/-- Reduction modulo `2`. -/
def parity (q : ℕ) (hq : 3 ≤ q) : ZMod (2 ^ q) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)

/-- Reduction of `ℤ/4` modulo `2`. -/
def parityFour : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)

/-- The group `G_q` of the written proof. -/
@[ext]
structure Gq (q : ℕ) (hq : 3 ≤ q) where
  /-- The translation part. -/
  b : ZMod (2 ^ q)
  /-- The multiplier. -/
  a : ZMod (2 ^ q)
  /-- The additional coordinate. -/
  c : ZMod 4
  sq : a * a = 1
  par : parity q hq b = parityFour c

variable {q : ℕ} {hq : 3 ≤ q}

lemma parity_of_sq {a : ZMod (2 ^ q)} (h : a * a = 1) : parity q hq a = 1 := by
  have h1 := congrArg (parity q hq) h
  rw [map_mul, map_one] at h1
  generalize parity q hq a = t at h1
  revert t; decide

namespace Gq

instance : Mul (Gq q hq) := ⟨fun g g' => ⟨g.b + g.a * g'.b, g.a * g'.a, g.c + g'.c, by
    linear_combination (g'.a * g'.a) * g.sq + g'.sq, by
    rw [map_add, map_mul, parity_of_sq g.sq, one_mul, map_add, g.par, g'.par]⟩⟩

instance : One (Gq q hq) := ⟨⟨0, 1, 0, by ring, by rw [map_zero, map_zero]⟩⟩

instance : Inv (Gq q hq) := ⟨fun g => ⟨-(g.a * g.b), g.a, -g.c, g.sq, by
    rw [map_neg, map_mul, parity_of_sq g.sq, one_mul, map_neg, g.par]⟩⟩

@[simp] lemma mul_b (g g' : Gq q hq) : (g * g').b = g.b + g.a * g'.b := rfl
@[simp] lemma mul_a (g g' : Gq q hq) : (g * g').a = g.a * g'.a := rfl
@[simp] lemma mul_c (g g' : Gq q hq) : (g * g').c = g.c + g'.c := rfl
@[simp] lemma one_b : (1 : Gq q hq).b = 0 := rfl
@[simp] lemma one_a : (1 : Gq q hq).a = 1 := rfl
@[simp] lemma one_c : (1 : Gq q hq).c = 0 := rfl
@[simp] lemma inv_b (g : Gq q hq) : (g⁻¹).b = -(g.a * g.b) := rfl
@[simp] lemma inv_a (g : Gq q hq) : (g⁻¹).a = g.a := rfl
@[simp] lemma inv_c (g : Gq q hq) : (g⁻¹).c = -g.c := rfl

instance : Group (Gq q hq) where
  mul_assoc g g' g'' := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext
    · simp
    · simpa using g.sq
    · simp

instance : Finite (Gq q hq) := by
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  refine Finite.of_injective (fun g : Gq q hq => (g.b, g.a, g.c)) fun g g' h => ?_
  simp only [Prod.mk.injEq] at h
  exact Gq.ext h.1 h.2.1 h.2.2

/-- The multiplier as a homomorphism. -/
def toA (q : ℕ) (hq : 3 ≤ q) : Gq q hq →* ZMod (2 ^ q) where
  toFun := Gq.a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The coordinate in `ℤ/4` as a homomorphism. -/
def toC (q : ℕ) (hq : 3 ≤ q) : Gq q hq →* C 4 where
  toFun g := Multiplicative.ofAdd g.c
  map_one' := rfl
  map_mul' _ _ := rfl

lemma mem_ker_toA {g : Gq q hq} : g ∈ (toA q hq).ker ↔ g.a = 1 := Iff.rfl
lemma mem_ker_toC {g : Gq q hq} : g ∈ (toC q hq).ker ↔ g.c = 0 := Iff.rfl

end Gq

section Arithmetic

/-- The element `2 ^ (q - 3)`. All constants of the construction are multiples of it. -/
def el (q : ℕ) : ZMod (2 ^ q) := ((2 ^ (q - 3) : ℕ) : ZMod (2 ^ q))

lemma eight_el (hq : 3 ≤ q) : 8 * el q = 0 := by
  have : ((8 * 2 ^ (q - 3) : ℕ) : ZMod (2 ^ q)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, show 8 = 2 ^ 3 by rfl, ← pow_add]
    exact pow_dvd_pow 2 (by omega)
  rw [el]
  exact_mod_cast this

lemma four_el_ne (hq : 3 ≤ q) : 4 * el q ≠ 0 := by
  intro h
  have h1 : ((4 * 2 ^ (q - 3) : ℕ) : ZMod (2 ^ q)) = 0 := by
    rw [el] at h
    exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff, show 4 = 2 ^ 2 by rfl, ← pow_add,
    Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h1
  omega

/-- `4 * el q` is the element `h = 2 ^ (q - 1)` of the written proof. -/
lemma four_el_eq (hq : 3 ≤ q) : 4 * el q = 2 ^ (q - 1) := by
  rw [el, show q - 1 = 2 + (q - 3) by omega, pow_add]
  push_cast
  norm_num

lemma four_cast_ne (hq : 3 ≤ q) (z : ZMod (2 ^ q)) : 2 + 4 * z ≠ 0 := by
  intro h
  have h1 := congrArg (ZMod.castHom (show 4 ∣ 2 ^ q from
    (show 4 = 2 ^ 2 by rfl) ▸ pow_dvd_pow 2 (by omega)) (ZMod 4)) h
  rw [map_add, map_mul, map_zero, map_ofNat, map_ofNat] at h1
  generalize (ZMod.castHom _ (ZMod 4)) z = t at h1
  revert t; decide

/-- The solutions of `a ^ 2 = 1` modulo `2 ^ q`. -/
lemma sq_eq_one_iff (hq : 3 ≤ q) (a : ZMod (2 ^ q)) :
    a * a = 1 ↔ a = 1 ∨ a = -1 ∨ a = 1 + 2 ^ (q - 1) ∨ a = -1 - 2 ^ (q - 1) := by
  rw [← four_el_eq hq]
  have h8 := eight_el hq
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    have h1 : ((2 : ℤ) ^ q) ∣ (n - 1) * (n + 1) := by
      have h2 : (((n - 1) * (n + 1) : ℤ) : ZMod (2 ^ q)) = 0 := by
        push_cast; linear_combination h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      exact_mod_cast h2
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hodd : n % 2 = 1 := by
      have h2 : (2 : ℤ) ∣ (n - 1) * (n + 1) := (dvd_pow_self 2 (by omega)).trans h1
      rcases Int.emod_two_eq_zero_or_one n with h3 | h3
      · obtain ⟨c, hc⟩ : ∃ c, n = 2 * c := ⟨n / 2, by omega⟩
        rw [hc] at h2
        have : (2 * c - 1) * (2 * c + 1) = 2 * (2 * c * c) - 1 := by ring
        rw [this] at h2
        omega
      · exact h3
    -- one of the two factors is `2` times an odd number
    have key : ∀ x y : ℤ, (2 : ℤ) ^ (r + 1) ∣ x * y → (∃ c, y = 2 * c ∧ c % 2 = 1) →
        (2 : ℤ) ^ r ∣ x := by
      rintro x y hxy ⟨c, rfl, hc⟩
      have h3 : (2 : ℤ) ^ r * 2 ∣ x * c * 2 := by
        rw [← pow_succ]; convert hxy using 1; ring
      have h4 := Int.dvd_of_mul_dvd_mul_right (by norm_num) h3
      refine IsCoprime.dvd_of_dvd_mul_right (IsCoprime.pow_left ?_) h4
      exact ⟨-(c / 2), 1, by omega⟩
    have hel : ((2 ^ r : ℤ) : ZMod (2 ^ (r + 1))) = 4 * el (r + 1) := by
      rw [four_el_eq hq]; push_cast; rfl
    have htwo : ∀ d : ℤ, ((2 ^ r * d : ℤ) : ZMod (2 ^ (r + 1))) = 0 ∨
        ((2 ^ r * d : ℤ) : ZMod (2 ^ (r + 1))) = 4 * el (r + 1) := by
      intro d
      rcases Int.emod_two_eq_zero_or_one d with h3 | h3
      · obtain ⟨c, hc⟩ : ∃ c, d = 2 * c := ⟨d / 2, by omega⟩
        left
        rw [Int.cast_mul, hel, hc]; push_cast; linear_combination (c : ZMod (2 ^ (r + 1))) * h8
      · obtain ⟨c, hc⟩ : ∃ c, d = 2 * c + 1 := ⟨d / 2, by omega⟩
        right
        rw [Int.cast_mul, hel, hc]; push_cast; linear_combination (c : ZMod (2 ^ (r + 1))) * h8
    by_cases h4 : n % 4 = 1
    · obtain ⟨d, hd⟩ := key (n - 1) (n + 1) h1 ⟨(n + 1) / 2, by omega, by omega⟩
      have hn : (n : ZMod (2 ^ (r + 1))) = 1 + ((2 ^ r * d : ℤ) : ZMod (2 ^ (r + 1))) := by
        rw [← hd]; push_cast; ring
      rcases htwo d with h5 | h5
      · left; rw [hn, h5, add_zero]
      · right; right; left; rw [hn, h5]
    · obtain ⟨d, hd⟩ := key (n + 1) (n - 1) (by rwa [mul_comm]) ⟨(n - 1) / 2, by omega, by omega⟩
      have hn : (n : ZMod (2 ^ (r + 1))) = -1 + ((2 ^ r * d : ℤ) : ZMod (2 ^ (r + 1))) := by
        rw [← hd]; push_cast; ring
      rcases htwo d with h5 | h5
      · right; left; rw [hn, h5, add_zero]
      · right; right; right; rw [hn, h5]; linear_combination h8
  · rintro (rfl | rfl | rfl | rfl)
    · ring
    · ring
    · linear_combination (1 + 2 * el q) * h8
    · linear_combination (1 + 2 * el q) * h8

end Arithmetic

lemma card_Gq_le (q : ℕ) (hq : 3 ≤ q) : Nat.card (Gq q hq) ≤ 2 ^ (q + 3) := by
  classical
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  let S : Finset (ZMod (2 ^ q)) := {1, -1, 1 + 2 ^ (q - 1), -1 - 2 ^ (q - 1)}
  have hS : S.card ≤ 4 := Finset.card_le_four
  let φ : Gq q hq → ZMod (2 ^ q) × S × Fin 2 := fun g =>
    (g.b, ⟨g.a, by simpa [S] using (sq_eq_one_iff hq g.a).1 g.sq⟩, ⟨g.c.val / 2, by
      have := g.c.val_lt; omega⟩)
  have hφ : Function.Injective φ := by
    intro g g' h
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at h
    refine Gq.ext h.1 h.2.1 ?_
    have h1 : parityFour g.c = parityFour g'.c := by rw [← g.par, ← g'.par, h.1]
    have h3 : ∀ u v : ZMod 4, parityFour u = parityFour v → u.val / 2 = v.val / 2 → u = v := by
      decide
    exact h3 _ _ h1 h.2.2
  have h1 := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at h1
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin] at h1
  rw [pow_add]
  nlinarith [pow_pos (show 0 < 2 by norm_num) q]

/-! ### Subgroups of `G_q` -/

/-- `A` embeds in `G` with image generated by `T`. -/
def EmbedsClosure (A : Type) [Group A] {G : Type} [Group G] (T : Set G) : Prop :=
  ∃ φ : A →* G, Function.Injective φ ∧ φ.range = closure T

lemma EmbedsClosure.embeds {A : Type} [Group A] {G : Type} [Group G] {T : Set G}
    (h : EmbedsClosure A T) : Embeds A G := by
  obtain ⟨φ, hφ, -⟩ := h
  exact ⟨φ, hφ⟩

lemma embedsClosure_cyclic {G : Type} [Group G] {g : G} {n : ℕ} (hg : orderOf g = n) :
    EmbedsClosure (C n) {g} := by
  have e := zmodCyclicMulEquiv (G := zpowers g) inferInstance
  rw [Nat.card_zpowers, hg] at e
  refine ⟨(zpowers g).subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective, ?_⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map,
    range_subtype, zpowers_eq_closure]

/-- Adjoin a commuting element whose powers meet a subgroup `S` that contains `T` trivially. -/
lemma EmbedsClosure.adjoin {A : Type} [Group A] {G : Type} [Group G] [Finite G] {T : Set G}
    (h : EmbedsClosure A T) {g : G} {n : ℕ} (hg : orderOf g = n) (hc : ∀ t ∈ T, Commute t g)
    (S : Subgroup G) (hTS : ∀ t ∈ T, t ∈ S) (hS : ∀ k : ℕ, g ^ k ∈ S → g ^ k = 1) :
    EmbedsClosure (A × C n) (insert g T) := by
  obtain ⟨φ, hφ, hr⟩ := h
  obtain ⟨ψ, hψ, hr'⟩ := embedsClosure_cyclic hg
  have hcomm : ∀ a b, Commute (φ a) (ψ b) := by
    intro a b
    have ha : φ a ∈ closure T := hr ▸ ⟨a, rfl⟩
    have hb : ψ b ∈ closure {g} := hr' ▸ ⟨b, rfl⟩
    have h1 : closure T ≤ centralizer {g} := (closure_le _).2 fun t ht =>
      mem_centralizer_singleton_iff.2 (hc t ht).eq
    rw [← zpowers_eq_closure] at hb
    obtain ⟨k, hk⟩ := hb
    rw [← hk]
    have h2 : Commute (φ a) g := mem_centralizer_singleton_iff.1 (h1 ha)
    exact h2.zpow_right k
  refine ⟨φ.noncommCoprod ψ hcomm, (MonoidHom.noncommCoprod_injective φ ψ hcomm).2 ⟨hφ, hψ, ?_⟩, ?_⟩
  · rw [hr, hr', ← zpowers_eq_closure, disjoint_def]
    intro x hx hx'
    obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 hx'
    exact hS k ((closure_le S).2 hTS hx)
  · rw [MonoidHom.noncommCoprod_range, hr, hr', ← closure_union, Set.union_comm]
    rfl

namespace Gq

lemma parity_two_mul (hq : 3 ≤ q) (z : ZMod (2 ^ q)) : parity q hq (2 * z) = 0 := by
  rw [map_mul, map_ofNat]
  generalize parity q hq z = t
  revert t; decide

variable (q hq)

/-- `x = (1, 1, 1)`. In this and the following elements `h = 4 * el q = 2 ^ (q - 1)`. -/
def x : Gq q hq := ⟨1, 1, 1, by ring, by rw [map_one, map_one]⟩
/-- `s = (0, -1, 0)`. -/
def s : Gq q hq := ⟨0, -1, 0, by ring, by rw [map_zero, map_zero]⟩
/-- `w = (0, 1 + h, 0)`. -/
def w : Gq q hq := ⟨0, 1 + 4 * el q, 0, by linear_combination (1 + 2 * el q) * eight_el hq, by
  rw [map_zero, map_zero]⟩
/-- `z = (h, 1, 0)`. -/
def z : Gq q hq := ⟨4 * el q, 1, 0, by ring, by
  rw [show 4 * el q = 2 * (2 * el q) by ring, parity_two_mul, map_zero]⟩
/-- `u = (0, 1, 2)`. -/
def u : Gq q hq := ⟨0, 1, 2, by ring, by rw [map_zero]; decide⟩
/-- `r = (2 ^ (q - 2), 1 + h, 0)`. -/
def r : Gq q hq := ⟨2 * el q, 1 + 4 * el q, 0, by linear_combination (1 + 2 * el q) * eight_el hq, by
  rw [parity_two_mul, map_zero]⟩
/-- `y = (1, -1, 1)`. -/
def y : Gq q hq := ⟨1, -1, 1, by ring, by rw [map_one, map_one]⟩
/-- `t = (2 ^ (q - 2), 1, 0)`. -/
def t : Gq q hq := ⟨2 * el q, 1, 0, by ring, by rw [parity_two_mul, map_zero]⟩

variable {q hq}

lemma pow_c (g : Gq q hq) (k : ℕ) : (g ^ k).c = k * g.c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_c, ih]; push_cast; ring

lemma x_pow (k : ℕ) : (x q hq ^ k).b = k := by
  have h : (x q hq ^ k).b = k ∧ (x q hq ^ k).a = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_b, mul_a, ih.1, ih.2]; simp [x]
  exact h.1

lemma orderOf_x : orderOf (x q hq) = 2 ^ q := by
  have h1 : ∀ k : ℕ, x q hq ^ k = 1 → 2 ^ q ∣ k := fun k hk => by
    rw [← ZMod.natCast_eq_zero_iff, ← x_pow (hq := hq) k, hk, one_b]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (h1 _ (pow_orderOf_eq_one _))
  have ha : ∀ k : ℕ, (x q hq ^ k).a = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_a, ih]; simp [x]
  ext
  · rw [x_pow, one_b, ZMod.natCast_self]
  · rw [ha, one_a]
  · rw [pow_c, one_c]
    have : ((2 ^ q : ℕ) : ZMod 4) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, show 4 = 2 ^ 2 by rfl]
      exact pow_dvd_pow 2 (by omega)
    rw [this, zero_mul]

lemma orderOf_two {g : Gq q hq} (h : g * g = 1) (h1 : g ≠ 1) : orderOf g = 2 :=
  orderOf_eq_prime (by rw [pow_two, h]) h1

lemma orderOf_four {g : Gq q hq} (h : (g * g) * (g * g) = 1) (h1 : g * g ≠ 1) :
    orderOf g = 2 ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow (n := 1) ?_ ?_
  · rwa [pow_one, pow_two]
  · rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, pow_two, pow_two, h]

/-- For an involution it is enough to know that it does not lie in `S`. -/
lemma pow_of_two {G : Type} [Group G] {g : G} (h : g * g = 1) (S : Subgroup G) (hS : g ∉ S) (k : ℕ)
    (hk : g ^ k ∈ S) : g ^ k = 1 := by
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · rw [pow_mul, pow_two, h, one_pow]
  · rw [pow_succ, pow_mul, pow_two, h, one_pow, one_mul] at hk
    exact absurd hk hS

lemma two_ne : (2 : ZMod 4) ≠ 0 := by decide

lemma u_sq : u q hq * u q hq = 1 := by
  ext
  · simp [u]
  · simp [u]
  · simp only [u, mul_c, one_c]; decide

lemma u_notMem : u q hq ∉ (toC q hq).ker := fun h => two_ne (mem_ker_toC.1 h)

lemma commute_u (g : Gq q hq) : Commute g (u q hq) := by
  show g * u q hq = u q hq * g
  ext <;> simp [u, add_comm]

lemma w_sq : w q hq * w q hq = 1 := by
  ext
  · simp [w]
  · simp only [w, mul_a, one_a]; linear_combination (1 + 2 * el q) * eight_el hq
  · simp [w]

lemma w_notMem : w q hq ∉ (toA q hq).ker := fun h => four_el_ne hq (by
  have h1 : (1 : ZMod (2 ^ q)) + 4 * el q = 1 := mem_ker_toA.1 h
  linear_combination h1)

theorem embeds_xu : Embeds (C (2 ^ q) × C (2 ^ 1)) (Gq q hq) := by
  refine ((embedsClosure_cyclic orderOf_x).adjoin (g := u q hq) (n := 2 ^ 1) ?_ ?_ (zpowers (x q hq))
    ?_ (pow_of_two u_sq _ ?_)).embeds
  · rw [pow_one]
    exact orderOf_two u_sq fun h => two_ne (congrArg Gq.c h)
  · exact fun t _ => commute_u t
  · rintro _ rfl; exact mem_zpowers _
  · intro h
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 h
    have h1 : (k : ZMod (2 ^ q)) = 0 := by
      rw [← x_pow (hq := hq) k]; exact congrArg Gq.b hk
    have h2 := congrArg Gq.c hk
    simp only at h2
    rw [pow_c] at h2
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h3 : (k : ZMod 4) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact (pow_dvd_pow 2 (by omega) : 2 ^ 2 ∣ 2 ^ q).trans h1
    rw [h3, zero_mul] at h2
    exact two_ne h2.symm

theorem embeds_ry : Embeds (C (2 ^ 2) × C (2 ^ 2)) (Gq q hq) := by
  have h8 := eight_el hq
  refine ((embedsClosure_cyclic (g := r q hq) (orderOf_four ?_ ?_)).adjoin (g := y q hq)
    (n := 2 ^ 2) (orderOf_four ?_ ?_) ?_ (toC q hq).ker ?_ ?_).embeds
  · ext
    · simp only [r, mul_b, mul_a, one_b]; linear_combination
        (1 + 2 * el q) * (1 + 4 * el q + 8 * el q ^ 2) * h8
    · simp only [r, mul_a, one_a]; linear_combination
        ((1 + 4 * el q) ^ 2 + 1) * (1 + 2 * el q) * h8
    · simp [r]
  · intro h
    have h1 := congrArg Gq.b h
    simp only [r, mul_b, one_b] at h1
    exact four_el_ne hq (by linear_combination h1 - el q * h8)
  · ext
    · simp [y]
    · simp [y]
    · simp only [y, mul_c, one_c]; decide
  · intro h
    exact two_ne (by have := congrArg Gq.c h; simpa [y, one_add_one_eq_two] using this)
  · rintro _ rfl
    show r q hq * y q hq = y q hq * r q hq
    ext
    · simp only [r, y, mul_b]; linear_combination h8
    · simp only [r, y, mul_a]; ring
    · simp [r, y]
  · rintro _ rfl; exact mem_ker_toC.2 rfl
  · intro k hk
    have h1 : (y q hq ^ k).c = 0 := mem_ker_toC.1 hk
    rw [pow_c] at h1
    have h2 : (k : ZMod 4) = 0 := by simpa [y] using h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    obtain ⟨c, rfl⟩ := h2
    have h3 : y q hq ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, pow_two, pow_two]
      ext
      · simp [y]
      · simp [y]
      · simp only [y, mul_c, one_c]; decide
    rw [pow_mul, h3, one_pow]

theorem embeds_twu : Embeds ((C (2 ^ 2) × C (2 ^ 1)) × C (2 ^ 1)) (Gq q hq) := by
  have h8 := eight_el hq
  refine (((embedsClosure_cyclic (g := t q hq) (orderOf_four ?_ ?_)).adjoin (g := w q hq)
    (n := 2 ^ 1) ?_ ?_ (toA q hq).ker ?_ (pow_of_two w_sq _ w_notMem)).adjoin (g := u q hq)
    (n := 2 ^ 1) ?_ (fun t _ => commute_u t) (toC q hq).ker ?_ (pow_of_two u_sq _ u_notMem)).embeds
  · ext
    · simp only [t, mul_b, mul_a, one_b]; linear_combination h8
    · simp [t]
    · simp [t]
  · intro h
    have h1 := congrArg Gq.b h
    simp only [t, mul_b, one_b] at h1
    exact four_el_ne hq (by linear_combination h1)
  · rw [pow_one]
    exact orderOf_two w_sq fun h => w_notMem (h ▸ one_mem _)
  · rintro _ rfl
    show t q hq * w q hq = w q hq * t q hq
    ext
    · simp only [t, w, mul_b]; linear_combination (-el q) * h8
    · simp only [t, w, mul_a]; ring
    · simp [t, w]
  · rintro _ rfl; exact mem_ker_toA.2 rfl
  · rw [pow_one]
    exact orderOf_two u_sq fun h => two_ne (congrArg Gq.c h)
  · rintro _ (rfl | rfl) <;> exact mem_ker_toC.2 rfl

/-- The elements with multiplier `1` or `1 + h`. -/
def multSubgroup (q : ℕ) (hq : 3 ≤ q) : Subgroup (Gq q hq) where
  carrier := {g | g.a = 1 ∨ g.a = 1 + 4 * el q}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g g' (h | h) (h' | h')
    · exact Or.inl (by rw [mul_a, h, h', one_mul])
    · exact Or.inr (by rw [mul_a, h, h', one_mul])
    · exact Or.inr (by rw [mul_a, h, h', mul_one])
    · refine Or.inl ?_
      rw [mul_a, h, h']; linear_combination (1 + 2 * el q) * eight_el hq
  inv_mem' := fun h => h

theorem embeds_swzu : Embeds (((C (2 ^ 1) × C (2 ^ 1)) × C (2 ^ 1)) × C (2 ^ 1)) (Gq q hq) := by
  have h8 := eight_el hq
  have hz : z q hq * z q hq = 1 := by
    ext
    · simp only [z, mul_b, one_b]; linear_combination h8
    · simp [z]
    · simp [z]
  have hs : s q hq * s q hq = 1 := by ext <;> simp [s]
  have hsn : s q hq ∉ multSubgroup q hq := by
    rintro (h | h)
    · have h1 : (-1 : ZMod (2 ^ q)) = 1 := h
      exact four_cast_ne hq 0 (by linear_combination -h1)
    · have h1 : (-1 : ZMod (2 ^ q)) = 1 + 4 * el q := h
      exact four_cast_ne hq (el q) (by linear_combination -h1)
  refine ((((embedsClosure_cyclic (g := z q hq) (n := 2 ^ 1) ?_).adjoin (g := w q hq)
    (n := 2 ^ 1) ?_ ?_ (toA q hq).ker ?_ (pow_of_two w_sq _ w_notMem)).adjoin (g := s q hq)
    (n := 2 ^ 1) ?_ ?_ (multSubgroup q hq) ?_ (pow_of_two hs _ hsn)).adjoin (g := u q hq)
    (n := 2 ^ 1) ?_ (fun t _ => commute_u t) (toC q hq).ker ?_ (pow_of_two u_sq _ u_notMem)).embeds
  · rw [pow_one]
    exact orderOf_two hz fun h => four_el_ne hq (congrArg Gq.b h)
  · rw [pow_one]
    exact orderOf_two w_sq fun h => w_notMem (h ▸ one_mem _)
  · rintro _ rfl
    show z q hq * w q hq = w q hq * z q hq
    ext
    · simp only [z, w, mul_b]; linear_combination (-2 * el q) * h8
    · simp only [z, w, mul_a]; ring
    · simp [z, w]
  · rintro _ rfl; exact mem_ker_toA.2 rfl
  · rw [pow_one]
    exact orderOf_two hs fun h => hsn (h ▸ one_mem _)
  · rintro _ (rfl | rfl)
    · show w q hq * s q hq = s q hq * w q hq
      ext <;> simp [w, s]
    · show z q hq * s q hq = s q hq * z q hq
      ext
      · simp only [z, s, mul_b]; linear_combination h8
      · simp [z, s]
      · simp [z, s]
  · rintro _ (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [pow_one]
    exact orderOf_two u_sq fun h => two_ne (congrArg Gq.c h)
  · rintro _ (rfl | rfl | rfl) <;> exact mem_ker_toC.2 rfl

end Gq

end AbelianMinimumCovers
