import Conjectures.AbelianPlanarDifferenceSets.GeneralBound
import Conjectures.AbelianPlanarDifferenceSets.Generators
import Conjectures.AbelianPlanarDifferenceSets.LeastOrder
import Conjectures.AbelianPlanarDifferenceSets.Identity

/-!
# Numerical multipliers of abelian planar difference sets

A planar difference set of order `n` in a finite abelian group `G` is a set of `n + 1` elements such
that every nonzero element of `G` is a difference of two of them in exactly one way
(`IsPlanarDifferenceSet`). Its numerical multipliers are the units modulo the exponent of `G` taking
it to a translate (`multiplierGroup`).

* `prime_mem_multiplierGroup`, `exists_normalized_translate`: the multiplier theorem for prime
  divisors of the order, and the common translate fixed by all numerical multipliers.
* `countUpTo_noncyclic_le`: the number of orders up to `X` with a noncyclic numerical multiplier
  group is at most `C X ^ (3 / 5 + ε)`.
* `countUpTo_three_le`: the number of orders up to `X` with a noncyclic Sylow 3-subgroup of
  numerical multipliers is at most `C X ^ (1 / 3) log X`.
* `cubeGroup_card_le`, `closure_eq_closure_pair`: at most nine numerical multipliers have cube one,
  and numerical multipliers of 3-power order generate a group on at most two generators.
* `exists_subgroup_not_isPrimePow`, `isCyclic_sylow_of_least_counterexample`: the descent for orders
  not congruent to one modulo three.
* `exists_three_axes`, `two_coordinate_identity`: the three smaller planar difference sets for a
  noncyclic Sylow 3-subgroup and the exact count of differences with two nonzero coordinates.
* `odd_card_of_not_isCyclic_sylow`, `prime_factor_mod_three`, `order_ne_sq`: such a multiplier group
  has odd order, and consequences for the order `n`.
* `least_order_axes`, `card_multiplierGroup_dvd_of_least`: restrictions on a least order.

The last results are stated in this file for an arbitrary noncyclic Sylow 3-subgroup.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u

section Sylow
variable {G : Type u} [AddCommGroup G] [Finite G] {D : Finset G} {n : ℕ}

theorem rank2_of_sylow (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P) : Rank2 3 D := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (not_isCyclic_sylow_iff P).1 hP

/-- The three axes. If the numerical multiplier group has a noncyclic Sylow 3-subgroup, then for
some translate `E` of the planar difference set and some scalar `t`, the order `n` and `t` are
independent scalars of order three preserving `E`. The subgroups fixed by `t`, `n t` and `n ^ 2 t`
have orders `v (m i) = g h i`, where `g = gcd 3 (v n)`, the `h i` are greater than one and pairwise
coprime, and `v n = g h 0 h 1 h 2`. They meet pairwise in the subgroup of order `g` fixed by `n`,
which contains `(n + 1) % 3` points of `E`. Each carries a planar difference set of order `m i`,
with `2 ≤ m i`, `m i ^ 2 ≤ n` and `m i ≡ n` modulo three. No point of `E` lies in the sum of
two of the subgroups without lying in one of them, and the number of points of `E` in none of the
three is divisible by nine. -/
theorem exists_three_axes (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P) :
    ∃ (E : Finset G) (x : G) (t : ℕ) (h m : Fin 3 → ℕ), E = D.image (fun y => y + x) ∧
      Pair 3 E n t ∧
      Nat.card (Fix G n) = Nat.gcd 3 (v n) ∧
      (∀ i, Nat.card (axis G n t i) = v (m i)) ∧
      (∀ i, v (m i) = Nat.gcd 3 (v n) * h i) ∧
      v n = Nat.gcd 3 (v n) * (h 0 * h 1 * h 2) ∧
      (∀ i, 1 < h i) ∧
      (∀ i j, i ≠ j → (h i).Coprime (h j) ∧ m i ≠ m j ∧
        axis G n t i ⊓ axis G n t j = Fix G n) ∧
      (∀ i, 2 ≤ m i ∧ m i ^ 2 ≤ n ∧ m i % 3 = n % 3) ∧
      (∀ i, IsPlanarDifferenceSet (res (axis G n t i) E) (m i)) ∧
      #(common E n) = (n + 1) % 3 ∧
      (∀ i j, ∀ y ∈ E, y ∈ axis G n t i ⊔ axis G n t j → y ∈ axis G n t i ∨ y ∈ axis G n t j) ∧
      9 ∣ #(offAxes E n t) := by
  obtain ⟨x, hE, hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := (rank2_of_sylow P hP).pair hall
  obtain ⟨t, hp⟩ := hp.with_order hE hn hinv
  obtain ⟨h, m, h1, h2, h3, h4, h5, h6⟩ := axes_orders hE hp
  refine ⟨_, x, t, h, m, rfl, hp, card_fix_order hE, h1, h2, h3, h5, fun i j hij =>
    ⟨h4 i j hij, fun e => ?_, le_antisymm (axis_inf hp hij)
      (le_inf (fix_le_axis hE hp i) (fix_le_axis hE hp j))⟩, h6, fun i => ?_,
    card_common hE hp, fun i j y hy hs => mem_axis_of_mem_sup hE.diff hp hy hs,
    nine_dvd_offAxes hE hp⟩
  · have e1 : h i = h j := Nat.eq_of_mul_eq_mul_left
      (Nat.gcd_pos_of_pos_left (v n) (by norm_num : 0 < 3)) (by rw [← h2, ← h2, e])
    have e2 := h4 i j hij
    rw [e1, Nat.coprime_self] at e2
    have := h5 j
    omega
  · exact res_planar hE.diff (closed_axis hE.diff hp i) (by have := (h6 i).1; omega) (h1 i)

/-- A numerical multiplier group with noncyclic Sylow 3-subgroup has odd order. -/
theorem odd_card_of_not_isCyclic_sylow (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P) :
    Odd (Nat.card (multiplierGroup D)) :=
  odd_card_multiplierGroup hn hD (rank2_of_sylow P hP)

/-- Then, if `n` is one modulo three, so is each of its prime factors. -/
theorem prime_factor_mod_three (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P) (h1 : n % 3 = 1) {p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) : p % 3 = 1 :=
  prime_mod_three hn hD (rank2_of_sylow P hP) h1 hp hpn

/-- Also the order is not a square. -/
theorem order_ne_sq (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P) (m : ℕ) : n ≠ m ^ 2 := fun h =>
  not_square hn hD (rank2_of_sylow P hP) ⟨m, h⟩

end Sylow

section Least
variable {G : Type} [AddCommGroup G] [Finite G] {D : Finset G} {n : ℕ}

theorem least_hypothesis
    (hmin : ∀ m ∈ ordersNoncyclicThree, Nat.gcd 3 (v m) = Nat.gcd 3 (v n) → n ≤ m) :
    ∀ m < n, (m % 3 = 1 ↔ n % 3 = 1) → m ∉ ordersNoncyclicThree := by
  intro m hm h hmem
  refine absurd (hmin m hmem ?_) (not_le.2 hm)
  rw [← three_dvd_v, ← three_dvd_v] at h
  by_cases h3 : 3 ∣ v n
  · rw [Nat.gcd_eq_left h3, Nat.gcd_eq_left (h.2 h3)]
  · rw [(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3,
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (fun e => h3 (h.1 e))]

/-- Arithmetic conditions on the least order with a given value of `gcd 3 (v n)`. There are `a, b, c`
satisfying the numerical conditions on the three axis orders (`AxisData`) and the orientation
formulas, and nine divides `c`, `c + 1` or `c - 1` if `n` is zero, two or one modulo three,
respectively. In the last case `A B = C (A + B + 1)` for `a = 3 A + 1`, `b = 3 B + 1`,
`c = 3 C + 1`, and one of `a, b` is one modulo nine. -/
theorem least_order_axes (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P)
    (hmin : ∀ m ∈ ordersNoncyclicThree, Nat.gcd 3 (v m) = Nat.gcd 3 (v n) → n ≤ m) :
    ∃ a b c ha hb hc, AxisData n (Nat.gcd 3 (v n)) a b c ha hb hc ∧
      Oriented n (Nat.gcd 3 (v n)) a b c ∧
      ((n % 3 = 0 ∧ 9 ∣ c) ∨ (n % 3 = 2 ∧ 9 ∣ c + 1) ∨
        (n % 3 = 1 ∧ ∃ A B C, a = 3 * A + 1 ∧ b = 3 * B + 1 ∧ c = 3 * C + 1 ∧
          A * B = C * (A + B + 1) ∧ 3 ∣ C ∧ (a % 9 = 1 ∨ b % 9 = 1))) :=
  least_order_conditions hn hD (rank2_of_sylow P hP) (least_hypothesis hmin)

/-- For the least order with a given value of `gcd 3 (v n)`, the order of the numerical multiplier
group divides `c + 1 - s`, where `c` is the order of the axis of opposite orientation and `s` is the
number of points common to the axes, for a normalized translate. -/
theorem card_multiplierGroup_dvd_of_least (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P)
    (hmin : ∀ m ∈ ordersNoncyclicThree, Nat.gcd 3 (v m) = Nat.gcd 3 (v n) → n ≤ m) :
    ∃ (x : G) (t : ℕ) (m : Fin 3 → ℕ) (i j k : Fin 3),
      Pair 3 (D.image (fun y => y + x)) n t ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ l, Nat.card (axis G n t l) = v (m l)) ∧
      Oriented n (Nat.gcd 3 (v n)) (m i) (m j) (m k) ∧
      Nat.card (multiplierGroup D) ∣ m k + 1 - #(common (D.image (fun y => y + x)) n) :=
  card_multiplierGroup_dvd hn hD (rank2_of_sylow P hP) (least_hypothesis hmin)

end Least

end AbelianPlanarDifferenceSets


namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u

section Transport
variable {G : Type u} {H : Type} [AddCommGroup G] [AddCommGroup H]

/-- An isomorphism takes a planar difference set to a planar difference set. -/
theorem IsPlanarDifferenceSet.map_equiv {D : Finset G} {n : ℕ} (hD : IsPlanarDifferenceSet D n)
    (e : G ≃+ H) : IsPlanarDifferenceSet (D.image e) n := by
  refine ⟨by rw [card_image_of_injective _ e.injective, hD.card_eq], fun g hg => ?_⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hu⟩ := hD.diff (e.symm g) (by simpa using hg)
  refine ⟨(e a, e b), ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, ?_⟩, ?_⟩
  · simp only at hab
    rw [← map_sub, hab, e.apply_symm_apply]
  · rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
    obtain ⟨d, hd', rfl⟩ := mem_image.1 hd
    have := hu (c, d) ⟨hc', hd', by simp only at hcd ⊢; rw [← hcd, ← map_sub, e.symm_apply_apply]⟩
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]

theorem Pair.map_equiv {ℓ s t : ℕ} {D : Finset G} (h : Pair ℓ D s t) (e : G ≃+ H) :
    Pair ℓ (D.image e) s t := by
  have inv : ∀ k, Inv D k → Inv (D.image e) k := by
    rintro k hk y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← map_nsmul]; exact mem_image_of_mem _ (hk x hx)
  have pow : ∀ k : ℕ, (∀ x : G, k • x = x) → ∀ y : H, k • y = y := fun k hk y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_nsmul, hk]
  refine ⟨inv _ h.inv_s, inv _ h.inv_t, pow _ h.pow_s, pow _ h.pow_t, ?_, fun i => ?_⟩
  · obtain ⟨x, hx⟩ := h.ne_one
    exact ⟨e x, fun h => hx (e.injective (by rw [map_nsmul, h]))⟩
  · obtain ⟨x, hx⟩ := h.indep i
    exact ⟨e x, fun h => hx (e.injective (by rw [map_nsmul, map_nsmul, h]))⟩

end Transport

section Universe
variable {G : Type u} [AddCommGroup G] [Finite G] {D : Finset G} {n : ℕ}

/-- The lowest universe is no restriction: a copy of the group and the difference set there. -/
theorem exists_lowest_copy (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (E : Finset H), IsPlanarDifferenceSet E n ∧
      ∀ ℓ : ℕ, ℓ ≠ 0 → Rank2 ℓ D → Rank2 ℓ E := by
  obtain ⟨x, hD', -, hall⟩ := exists_normal hD (by omega)
  have : Finite (Shrink.{0} G) := Finite.of_equiv G (equivShrink.{0} G)
  refine ⟨Shrink.{0} G, inferInstance, inferInstance, _,
    hD'.map_equiv (Shrink.addEquiv.{0} (α := G)).symm, fun ℓ hℓ hR => ?_⟩
  obtain ⟨s, t, hp⟩ := hR.pair hall
  exact (hp.map_equiv _).rank2 hℓ

/-- Groups in every universe contribute to `ordersNoncyclicThree`. -/
theorem mem_ordersNoncyclicThree_of_universe (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P) : n ∈ ordersNoncyclicThree := by
  obtain ⟨H, i1, i2, E, hE, h⟩ := exists_lowest_copy hn hD
  exact mem_ordersNoncyclicThree.2 ⟨hn, H, i1, i2, E, hE, h 3 (by norm_num) (rank2_of_sylow P hP)⟩

/-- Groups in every universe contribute to `ordersNoncyclic`. -/
theorem mem_ordersNoncyclic_of_universe (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (h : ¬ IsCyclic (multiplierGroup D)) : n ∈ ordersNoncyclic := by
  obtain ⟨ℓ, hℓ, hR⟩ := exists_rank2_of_not_isCyclic h
  obtain ⟨H, i1, i2, E, hE, h⟩ := exists_lowest_copy hn hD
  refine ⟨hn, H, i1, i2, E, hE, fun hc => ?_⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have := units_finite (G := H)
  obtain ⟨P⟩ : Nonempty (Sylow ℓ (multiplierGroup E)) := inferInstance
  exact (not_isCyclic_sylow_iff P).2 (h ℓ hℓ.ne_zero hR) inferInstance

/-- The theorem on a smallest counterexample, for a group in any universe. -/
theorem isCyclic_sylow_of_least_counterexample_universe (hleast : IsLeast counterexampleOrders n)
    (hn : n % 3 ≠ 1) (hD : IsPlanarDifferenceSet D n) (P : Sylow 3 (multiplierGroup D)) :
    IsCyclic P := by
  by_contra hP
  obtain ⟨H, i1, i2, E, hE, h⟩ := exists_lowest_copy hleast.1.1 hD
  have := units_finite (G := H)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q⟩ : Nonempty (Sylow 3 (multiplierGroup E)) := inferInstance
  exact (not_isCyclic_sylow_iff Q).2 (h 3 (by norm_num) (rank2_of_sylow P hP))
    (isCyclic_sylow_of_least_counterexample hleast hn hE Q)

end Universe

section Least
variable {G : Type} [AddCommGroup G] [Finite G] {D : Finset G} {n : ℕ}

/-- The orientation and the congruences for the actual axes. For the least order with a given value
of `gcd 3 (v n)`, the orders `m i, m j, m k` of the planar difference sets on the three axes of a
normalized translate satisfy the orientation formulas and `n ≡ m l` or `n ≡ -1 - m l` modulo
`v (m l)`. Nine divides `m k`, `m k + 1` or `m k - 1` if `n` is zero, two or one modulo three. -/
theorem least_order_axes_geometric (hn : 2 ≤ n) (hD : IsPlanarDifferenceSet D n)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P)
    (hmin : ∀ m ∈ ordersNoncyclicThree, Nat.gcd 3 (v m) = Nat.gcd 3 (v n) → n ≤ m) :
    ∃ (x : G) (t : ℕ) (m : Fin 3 → ℕ) (i j k : Fin 3),
      Pair 3 (D.image (fun y => y + x)) n t ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ l, Nat.card (axis G n t l) = v (m l) ∧ 2 ≤ m l ∧ Orient n (m l) ∧
        IsPlanarDifferenceSet (res (axis G n t l) (D.image (fun y => y + x))) (m l)) ∧
      Oriented n (Nat.gcd 3 (v n)) (m i) (m j) (m k) ∧ m k < m i ∧ m k < m j ∧
      ((n % 3 = 0 ∧ 9 ∣ m k) ∨ (n % 3 = 2 ∧ 9 ∣ m k + 1) ∨ (n % 3 = 1 ∧ m k % 9 = 1)) := by
  have hmin' := least_hypothesis hmin
  obtain ⟨x, hD', hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := (rank2_of_sylow P hP).pair hall
  obtain ⟨t, hp⟩ := hp.with_order hD' hn hinv
  obtain ⟨f, m, h1, i, j, k, hij, hik, hjk, h2, h3⟩ := oriented_of_least hD' hp hmin'
  obtain ⟨f', m', h1', h2', h3'⟩ := axes_data hD' hp
  have hmm : ∀ l, m' l = m l := fun l =>
    v_strictMono.injective ((h1' l).symm.trans (h1 l))
  have hm2 : ∀ l, 2 ≤ m l ∧ m l ^ 2 ≤ n ∧ m l % 3 = n % 3 := by
    intro l
    rcases eq_of_distinct i j k l hij hik hjk with rfl | rfl | rfl
    · exact ⟨h2.a2, h2.an, h2.am⟩
    · exact ⟨h2.b2, h2.bn, h2.bm⟩
    · exact ⟨h2.c2, h2.cn, h2.cm⟩
  have h5 := nine_dvd_factor h2 h3 (card_common hD' hp)
    (card_offAxes_eq hD' hp (fun l => by have := (hm2 l).1; omega) h1 hij hik hjk)
    (nine_dvd_offAxes hD' hp)
  have hs := card_common hD' hp
  have hg : ((Nat.gcd 3 (v n) : ℕ) : ℤ) ≤ 3 := by
    exact_mod_cast Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 3 (v n))
  have ho := h3.1
  have a2 : (2 : ℤ) ≤ m i := by exact_mod_cast (hm2 i).1
  have b2 : (2 : ℤ) ≤ m j := by exact_mod_cast (hm2 j).1
  have c2 : (2 : ℤ) ≤ m k := by exact_mod_cast (hm2 k).1
  refine ⟨x, t, m, i, j, k, hp, hij, hik, hjk, fun l => ⟨h1 l, (hm2 l).1, ?_, ?_⟩, h3, ?_, ?_, ?_⟩
  · have hlt : m l < n := by have := hm2 l; nlinarith
    have := (h3' l).resolve_left (hmm l ▸ hmin' _ hlt (by rw [(hm2 l).2.2]))
    rwa [hmm] at this
  · exact res_planar hD'.diff (closed_axis hD'.diff hp l) (by have := (hm2 l).1; omega) (h1 l)
  · by_contra hcon
    have : (m i : ℤ) ≤ m k := by exact_mod_cast not_lt.1 hcon
    nlinarith
  · by_contra hcon
    have : (m j : ℤ) ≤ m k := by exact_mod_cast not_lt.1 hcon
    nlinarith
  · rcases h5 with ⟨-, h6, -, h7⟩ | ⟨-, h6, -, h7⟩ | ⟨-, h6, -, h7⟩
    · exact Or.inl ⟨by omega, h7⟩
    · exact Or.inr (Or.inl ⟨by omega, h7⟩)
    · exact Or.inr (Or.inr ⟨by omega, h7⟩)

end Least

end AbelianPlanarDifferenceSets
