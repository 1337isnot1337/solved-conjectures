import Conjectures.AbelianPlanarDifferenceSets.Descent
import Conjectures.AbelianPlanarDifferenceSets.OddOrder

/-!
# Restrictions on an order of least size

Among the orders with noncyclic Sylow 3-subgroup of numerical multipliers and a fixed value of
`gcd 3 (v n)`, take the least. Then every nontrivial multiplier has its fixed points on one axis,
and the order of the multiplier group divides `c + 1 - s`, where `c` is the order of the axis of
opposite orientation and `s` is the number of points common to the axes.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

/-- The divisibility deduced from the free actions. -/
theorem dvd_of_products {n g a b c fa fb fc s w ra rb rc N : ℕ}
    (h : AxisData n g a b c fa fb fc) (ho : Oriented n g a b c) (hs : s = (n + 1) % 3)
    (hw : (w : ℤ) = n - a - b - c - 2 + 2 * s) (h9 : 9 ∣ w) (ha : s + ra = a + 1)
    (hb : s + rb = b + 1) (hc : s + rc = c + 1) (d1 : N ∣ ra * rb) (d2 : N ∣ ra * rc)
    (d3 : N ∣ rb * rc) (d4 : N ∣ w) : N ∣ c + 1 - s := by
  have h1 := ho.1
  have hsg : (s : ℤ) * (s - 1) = g - 1 := by
    rcases h.hmod with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
    · have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    · have : s = 2 := by omega
      subst this; norm_num
  have ea : (ra : ℤ) = a + 1 - s := by have : (s : ℤ) + ra = a + 1 := by exact_mod_cast ha
                                       linarith
  have eb : (rb : ℤ) = b + 1 - s := by have : (s : ℤ) + rb = b + 1 := by exact_mod_cast hb
                                       linarith
  have ec : (rc : ℤ) = c + 1 - s := by have : (s : ℤ) + rc = c + 1 := by exact_mod_cast hc
                                       linarith
  have d1' : (N : ℤ) ∣ ra * rb := by exact_mod_cast d1
  have d2' : (N : ℤ) ∣ ra * rc := by exact_mod_cast d2
  have d3' : (N : ℤ) ∣ rb * rc := by exact_mod_cast d3
  have d4' : (N : ℤ) ∣ w := by exact_mod_cast d4
  have e1 : (ra : ℤ) * rb = rc * (a + b + 1) := by
    rw [ea, eb, ec]; linear_combination h1 + hsg
  have d5 : (N : ℤ) ∣ rc * (2 * s - 1) := by
    have e2 : (rc : ℤ) * (2 * s - 1) = ra * rb - (ra * rc + rb * rc) := by
      rw [e1, ea, eb]; ring
    rw [e2]; exact dvd_sub d1' (dvd_add d2' d3')
  have d6 : (N : ℤ) ∣ rc := by
    rcases nine_dvd_factor h ho hs hw h9 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, h3, h4⟩
    · rw [h2] at d5; norm_num at d5; exact d5
    · rw [h2] at d5; norm_num at d5; exact d5
    · rw [h2] at d5 ec
      push_cast at d5 ec
      obtain ⟨x, hx⟩ : ∃ x : ℤ, (c : ℤ) + 2 = 3 * x := ⟨(c + 2) / 3, by omega⟩
      have h5 : (w : ℤ) = rc * (x * (a + b + 1) - 2) := by
        rw [hx] at h3
        have : (c : ℤ) - 1 = rc := by rw [ec]; ring
        rw [this] at h3
        have : (3 : ℤ) * w = 3 * (rc * (x * (a + b + 1) - 2)) := by rw [h3]; ring
        linarith
      obtain ⟨y, hy⟩ : ∃ y : ℤ, (a : ℤ) + b + 1 = 3 * y := ⟨(a + b + 1) / 3, by
        have := h.am
        have := h.bm
        have := h.cm
        omega⟩
      have e3 : (rc : ℤ) = (1 - x * y) * (rc * (2 * 2 - 1)) + w := by rw [h5, hy]; ring
      rw [e3]
      exact dvd_add (d5.mul_left _) d4'
  have e4 : c + 1 - s = rc := by omega
  rw [e4]; exact_mod_cast d6

section Geometry
variable {G : Type} [AddCommGroup G]

theorem common_eq [Finite G] {D : Finset G} {n : ℕ} (hD : IsPlanarDifferenceSet D n)
    {F : AddSubgroup G} {m : ℕ} (hC : Fix G n ≤ F) (hm : Nat.card F = v m) (hm1 : m ≤ 1) :
    F ≤ Fix G n := by
  have h1 : Nat.card F ∣ Nat.gcd 3 (v n) := by
    apply Nat.dvd_gcd
    · rw [hm]; interval_cases m <;> decide
    · rw [← hD.card_group]; exact AddSubgroup.card_addSubgroup_dvd_card F
  rw [← card_fix_order hD] at h1
  exact (AddSubgroup.eq_of_le_of_card_ge hC (Nat.le_of_dvd Nat.card_pos h1)).ge

/-- In the least-order case a nontrivial multiplier has all its fixed points on one axis. -/
theorem fix_le_one_axis [Finite G] {D : Finset G} {n t k : ℕ} (hD : IsPlanarDifferenceSet D n)
    (h : Pair 3 D n t)
    (hmin : ∀ m < n, (m % 3 = 1 ↔ n % 3 = 1) → m ∉ ordersNoncyclicThree) (hk : Inv D k)
    (hkC : Fix G n ≤ Fix G k) (hk1 : ∃ x : G, k • x ≠ x) : ∃ i, Fix G k ≤ axis G n t i := by
  by_contra hcon
  push Not at hcon
  have hout : ∀ i, ∃ x ∈ Fix G k, x ∉ axis G n t i := fun i =>
    IsConcreteLE.not_le_iff_exists.1 (hcon i)
  have hcl := closed_Fix hD.diff hk
  obtain ⟨m, hm⟩ := exists_order hD.diff hcl
  have hm2 : 2 ≤ m := by
    by_contra h2
    obtain ⟨x, hx, hx0⟩ := hout 0
    exact hx0 (fix_le_axis hD h 0 (common_eq hD hkC hm (by omega) hx))
  have hmn : m < n := by
    rw [← v_strictMono.lt_iff_lt, ← hm, ← hD.card_group]
    refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_addSubgroup_dvd_card _))
      fun e => ?_
    obtain ⟨x, hx⟩ := hk1
    exact hx (show x ∈ Fix G k from (AddSubgroup.card_eq_iff_eq_top _).1 e ▸ AddSubgroup.mem_top x)
  have hE := res_planar hD.diff hcl (by omega) hm
  have hpair : Pair 3 (res (Fix G k) D) n t := by
    refine ⟨h.inv_s.res _, h.inv_t.res _, fun x => Subtype.ext (by simpa using h.pow_s (x : G)),
      fun x => Subtype.ext (by simpa using h.pow_t (x : G)), exists_moved hD hm2 hm, fun i => ?_⟩
    obtain ⟨x, hx, hx0⟩ := hout ⟨2 * i % 3, Nat.mod_lt _ (by norm_num)⟩
    refine ⟨⟨x, hx⟩, fun e => hx0 ?_⟩
    have e1 : t • x = n ^ i • x := by simpa using congrArg Subtype.val e
    change (n ^ (2 * i % 3) * t) • x = x
    rw [mul_smul, e1, ← mul_smul, mul_comm, mul_smul, ← pow_mod_three (h.pow_s x), ← mul_smul,
      ← pow_add, show i + 2 * i = 3 * i by ring, pow_mul, smul_pow_of_fix (h.pow_s x)]
  refine hmin m hmn ?_ (mem_ordersNoncyclicThree.2 ⟨hm2, Fix G k, inferInstance, inferInstance, _,
    hE, hpair.rank2 (by norm_num)⟩)
  rw [order_mod_three hD h.inv_s hcl hkC (by omega) hm]

/-- In the least-order case the order of the numerical multiplier group divides `c + 1 - s`. -/
theorem card_multiplierGroup_dvd [Finite G] {D : Finset G} {n : ℕ} (hn2 : 2 ≤ n)
    (hD : IsPlanarDifferenceSet D n) (hR : Rank2 3 D)
    (hmin : ∀ m < n, (m % 3 = 1 ↔ n % 3 = 1) → m ∉ ordersNoncyclicThree) :
    ∃ (x : G) (t : ℕ) (m : Fin 3 → ℕ) (i j k : Fin 3),
      Pair 3 (D.image (fun y => y + x)) n t ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ l, Nat.card (axis G n t l) = v (m l)) ∧
      Oriented n (Nat.gcd 3 (v n)) (m i) (m j) (m k) ∧
      Nat.card (multiplierGroup D) ∣ m k + 1 - #(common (D.image (fun y => y + x)) n) := by
  have := units_finite (G := G)
  have := exponent_neZero (G := G)
  obtain ⟨x, hD', hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := hR.pair hall
  obtain ⟨t, hp⟩ := hp.with_order hD' hn2 hinv
  obtain ⟨f, m, h1, i, j, k, hij, hik, hjk, h2, h3⟩ := oriented_of_least hD' hp hmin
  refine ⟨x, t, m, i, j, k, hp, hij, hik, hjk, h1, h3, ?_⟩
  set E := D.image (fun y => y + x) with hE
  have hm1 : ∀ l, 1 ≤ m l := by
    intro l
    have := h2.a2
    have := h2.b2
    have := h2.c2
    rcases eq_of_distinct i j k l hij hik hjk with rfl | rfl | rfl <;> omega
  -- the action of the multipliers
  let act : multiplierGroup D → G → G := fun w y =>
    ((w : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val • y
  have act1 : ∀ y, act 1 y = y := val_one_smul
  have actm : ∀ w w' y, act (w * w') y = act w (act w' y) := fun w w' y => val_mul_smul _ _ y
  have hinvw : ∀ w : multiplierGroup D, Inv E
      ((w : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val := fun w =>
    hall w w.2
  have hinj : ∀ w y y', act w y = act w y' → y = y' := by
    intro w y y' e
    have := congrArg (act w⁻¹) e
    rwa [← actm, ← actm, inv_mul_cancel, act1, act1] at this
  have hone : ∀ w, w ≠ 1 → ∃ l, ∀ y, act w y = y → y ∈ axis G n t l := by
    intro w hw
    refine fix_le_one_axis hD' hp hmin (hinvw w) (fun y hy => ?_) ?_
    · exact multiplier_fix_common hn2 hD hR w.2 (three_smul_of_fix hD' hy)
    · by_contra hcon
      push Not at hcon
      apply hw
      apply Subtype.ext
      apply Units.ext
      have h7 := smul_eq_iff (G := G)
        (a := ((w : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val)
        (b := 1) |>.1 (fun x => by rw [hcon, one_smul])
      rw [ZMod.natCast_zmod_val] at h7
      simpa using h7
  have hfixinv : ∀ w (q : ℕ) y, q • act w y = act w y ↔ q • y = y := by
    intro w q y
    constructor
    · intro e
      apply hinj w
      rw [← e]; exact smul_comm _ _ _
    · intro e
      change q • _ • y = _ • y
      rw [smul_comm, e]
  have hpair : ∀ a b, a ≠ b →
      Nat.card (multiplierGroup D) ∣ #(onAxis E n t a) * #(onAxis E n t b) := by
    intro a b hab
    rw [← card_product]
    refine card_dvd_of_free (fun w p => (act w p.1, act w p.2))
      (fun p => Prod.ext (act1 _) (act1 _)) (fun w w' p => Prod.ext (actm _ _ _) (actm _ _ _)) _
      ?_ ?_
    · intro w p hpS
      obtain ⟨p1, p2⟩ := mem_product.1 hpS
      have key : ∀ c, ∀ y ∈ onAxis E n t c, act w y ∈ onAxis E n t c := by
        intro c y hy
        obtain ⟨q1, q2, q3⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨hinvw w y q1, (hfixinv w _ y).2 q2, fun q => q3 ((hfixinv w _ y).1 q)⟩
      exact mem_product.2 ⟨key a _ p1, key b _ p2⟩
    · intro w hw p hpS e
      obtain ⟨p1, p2⟩ := mem_product.1 hpS
      obtain ⟨l, hl⟩ := hone w hw
      have e1 := hl p.1 (congrArg Prod.fst e)
      have e2 := hl p.2 (congrArg Prod.snd e)
      by_cases hal : a = l
      · subst hal
        exact (mem_filter.1 p2).2.2 (axis_inf hp hab ⟨e2, (mem_filter.1 p2).2.1⟩)
      · exact (mem_filter.1 p1).2.2 (axis_inf hp hal ⟨(mem_filter.1 p1).2.1, e1⟩)
  have hoff : Nat.card (multiplierGroup D) ∣ #(offAxes E n t) := by
    refine card_dvd_of_free act act1 actm _ (fun w => offAxes_inv (hinvw w) (hinj w)) ?_
    intro w hw y hy e
    obtain ⟨l, hl⟩ := hone w hw
    exact (mem_filter.1 hy).2 l (hl y e)
  exact dvd_of_products h2 h3 (card_common hD' hp)
    (card_offAxes_eq hD' hp hm1 h1 hij hik hjk) (nine_dvd_offAxes hD' hp)
    (card_axis hD' hp i (hm1 i) (h1 i)) (card_axis hD' hp j (hm1 j) (h1 j))
    (card_axis hD' hp k (hm1 k) (h1 k)) (hpair i j hij) (hpair i k hik) (hpair j k hjk) hoff

/-- The necessary conditions on the three axis orders in the least-order case, including the case
of orders one modulo three. -/
theorem least_order_conditions [Finite G] {D : Finset G} {n : ℕ} (hn2 : 2 ≤ n)
    (hD : IsPlanarDifferenceSet D n) (hR : Rank2 3 D)
    (hmin : ∀ m < n, (m % 3 = 1 ↔ n % 3 = 1) → m ∉ ordersNoncyclicThree) :
    ∃ a b c fa fb fc, AxisData n (Nat.gcd 3 (v n)) a b c fa fb fc ∧
      Oriented n (Nat.gcd 3 (v n)) a b c ∧
      ((n % 3 = 0 ∧ 9 ∣ c) ∨ (n % 3 = 2 ∧ 9 ∣ c + 1) ∨
        (n % 3 = 1 ∧ ∃ A B C, a = 3 * A + 1 ∧ b = 3 * B + 1 ∧ c = 3 * C + 1 ∧
          A * B = C * (A + B + 1) ∧ 3 ∣ C ∧ (a % 9 = 1 ∨ b % 9 = 1))) := by
  obtain ⟨x, hD', hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := hR.pair hall
  obtain ⟨t, hp⟩ := hp.with_order hD' hn2 hinv
  obtain ⟨f, m, h1, i, j, k, hij, hik, hjk, h2, h3⟩ := oriented_of_least hD' hp hmin
  have hm1 : ∀ l, 1 ≤ m l := by
    intro l
    have := h2.a2
    have := h2.b2
    have := h2.c2
    rcases eq_of_distinct i j k l hij hik hjk with rfl | rfl | rfl <;> omega
  have h5 := nine_dvd_factor h2 h3 (card_common hD' hp)
    (card_offAxes_eq hD' hp hm1 h1 hij hik hjk) (nine_dvd_offAxes hD' hp)
  refine ⟨_, _, _, _, _, _, h2, h3, ?_⟩
  have hs := card_common hD' hp
  rcases h5 with ⟨-, h6, -, h7⟩ | ⟨-, h6, -, h7⟩ | ⟨h8, h6, -, h7⟩
  · exact Or.inl ⟨by omega, h7⟩
  · exact Or.inr (Or.inl ⟨by omega, h7⟩)
  · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    have hn : n % 3 = 1 := by omega
    have ha := h2.am
    have hb := h2.bm
    have e := h3.1
    rw [h8] at e
    obtain ⟨A, hA⟩ : ∃ A, m i = 3 * A + 1 := ⟨m i / 3, by omega⟩
    obtain ⟨B, hB⟩ : ∃ B, m j = 3 * B + 1 := ⟨m j / 3, by omega⟩
    obtain ⟨C, hC⟩ : ∃ C, m k = 3 * C + 1 := ⟨m k / 3, by omega⟩
    have h9 : A * B = C * (A + B + 1) := by
      rw [hA, hB, hC] at e
      push_cast at e
      have : (A : ℤ) * B = C * (A + B + 1) := by linarith
      exact_mod_cast this
    have h10 : 3 ∣ C := by omega
    refine ⟨A, B, C, hA, hB, hC, h9, h10, ?_⟩
    have h11 : 3 ∣ A * B := by rw [h9]; exact h10.mul_right _
    rcases Nat.prime_three.dvd_mul.1 h11 with h | h
    · left; omega
    · right; omega

end Geometry

end AbelianPlanarDifferenceSets
