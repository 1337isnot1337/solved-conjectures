import Conjectures.AbelianPlanarDifferenceSets.Axes
import Mathlib.Algebra.BigOperators.Fin

/-!
# The three axes of a noncyclic Sylow 3-subgroup

If two independent scalars of order three preserve a planar difference set of order `n`, then one of
them can be taken to be `n`. The common fixed subgroup has order `g = gcd 3 (v n)` and the point
group is a product of three larger fixed subgroups over it, each carrying a planar set.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u

/-- The orders `n ≥ 2` of planar difference sets in finite abelian groups whose numerical
multiplier group has a noncyclic Sylow 3-subgroup. -/
def ordersNoncyclicThree : Set ℕ :=
  {n | 2 ≤ n ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (D : Finset G),
    IsPlanarDifferenceSet D n ∧ ∃ P : Sylow 3 (multiplierGroup D), ¬ IsCyclic P}

/-- The orders `n ≥ 2` of planar difference sets in finite abelian groups whose numerical
multiplier group is noncyclic. -/
def ordersNoncyclic : Set ℕ :=
  {n | 2 ≤ n ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (D : Finset G),
    IsPlanarDifferenceSet D n ∧ ¬ IsCyclic (multiplierGroup D)}

theorem mem_ordersNoncyclicThree {n : ℕ} : n ∈ ordersNoncyclicThree ↔
    2 ≤ n ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (D : Finset G),
      IsPlanarDifferenceSet D n ∧ Rank2 3 D := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · rintro ⟨h2, G, i1, i2, D, hD, P, hP⟩
    exact ⟨h2, G, i1, i2, D, hD, (not_isCyclic_sylow_iff P).1 hP⟩
  · rintro ⟨h2, G, i1, i2, D, hD, hR⟩
    have := units_finite (G := G)
    obtain ⟨P⟩ : Nonempty (Sylow 3 (multiplierGroup D)) := inferInstance
    exact ⟨h2, G, i1, i2, D, hD, P, (not_isCyclic_sylow_iff P).2 hR⟩

variable {G : Type u} [AddCommGroup G]

theorem inv_of_val {D : Finset G} {k : ℕ}
    (h : Inv D ((k : ZMod (AddMonoid.exponent G))).val) : Inv D k := fun d hd => by
  rw [← val_natCast_smul]; exact h d hd

/-- A translate preserved by all numerical multipliers of `D` and by the order. -/
theorem exists_normal [Finite G] {D : Finset G} {n : ℕ} (h : IsPlanarDifferenceSet D n)
    (hn : n ≠ 0) : ∃ g : G, IsPlanarDifferenceSet (D.image (fun x => x + g)) n ∧
      Inv (D.image (fun x => x + g)) n ∧
      ∀ t ∈ multiplierGroup D,
        Inv (D.image (fun x => x + g)) (t : ZMod (AddMonoid.exponent G)).val := by
  obtain ⟨g, hg⟩ := exists_normalized_translate h.diff
  obtain ⟨hc, hm⟩ := order_mem_multiplierGroup hn h
  exact ⟨g, h.translate g, inv_of_val (hg _ hm), hg⟩

theorem pow_mod_three {n : ℕ} {x : G} (h : n ^ 3 • x = x) (i : ℕ) :
    n ^ i • x = n ^ (i % 3) • x := by
  conv_lhs => rw [← Nat.div_add_mod i 3, pow_add, mul_comm, mul_smul, pow_mul]
  rw [smul_pow_of_fix h]

/-- One of the two independent scalars of order three can be taken to be the order `n`. -/
theorem Pair.with_order [Finite G] {D : Finset G} {n s t : ℕ} (h : Pair 3 D s t)
    (hD : IsPlanarDifferenceSet D n) (h2 : 2 ≤ n) (hn : Inv D n) : ∃ t', Pair 3 D n t' := by
  have h3 := cube_smul hD
  have hne : ∃ x : G, n • x ≠ x := by
    obtain ⟨x, hx⟩ := exists_moved hD (F := ⊤) h2 (by rw [AddSubgroup.card_top, hD.card_group])
    exact ⟨x, fun e => hx (Subtype.ext (by simpa using e))⟩
  by_cases hs : ∀ i : ℕ, ∃ x : G, s • x ≠ n ^ i • x
  · exact ⟨s, hn, h.inv_s, h3, h.pow_s, hne, hs⟩
  by_cases ht : ∀ i : ℕ, ∃ x : G, t • x ≠ n ^ i • x
  · exact ⟨t, hn, h.inv_t, h3, h.pow_t, hne, ht⟩
  exfalso
  push Not at hs ht
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := ht
  have hpow : ∀ (k : ℕ) (x : G), s ^ k • x = n ^ (i * k) • x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, mul_smul, ih, hi, smul_smul, ← pow_add, mul_add, mul_one]
  have hi3 : i % 3 ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := h.ne_one
    apply hx
    rw [hi, pow_mod_three (h3 x), h0, pow_zero, one_smul]
  obtain ⟨x, hx⟩ := h.indep (i * j)
  apply hx
  rw [hj, hpow, pow_mod_three (h3 x) (i * (i * j)), pow_mod_three (h3 x) j]
  congr 2
  rw [← mul_assoc, Nat.mul_mod, Nat.mul_mod i i]
  have : i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases this with h4 | h4 <;> rw [h4] <;> omega

theorem gcd_three (n : ℕ) : Nat.gcd 3 (v n) = 1 ∨ Nat.gcd 3 (v n) = 3 :=
  (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_left _ _)

theorem three_dvd_v {n : ℕ} : 3 ∣ v n ↔ n % 3 = 1 := by
  have h1 : (v n) % 3 = (v (n % 3)) % 3 := by
    unfold v
    simp [Nat.pow_mod, Nat.add_mod]
  rw [Nat.dvd_iff_mod_eq_zero, h1]
  have h2 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold v
  interval_cases n % 3 <;> simp

/-- The points fixed by multiplication by `n` form the subgroup of order `gcd 3 (v n)`. -/
theorem card_fix_order [Finite G] {D : Finset G} {n : ℕ} (hD : IsPlanarDifferenceSet D n) :
    Nat.card (Fix G n) = Nat.gcd 3 (v n) := by
  have hdvd : Nat.card (Fix G n) ∣ v n := by
    rw [← hD.card_group]; exact AddSubgroup.card_addSubgroup_dvd_card _
  have h1 := card_le_three (G := Fix G n) hdvd (fun x => Subtype.ext (by
    simpa using three_smul_of_fix hD x.2))
  by_cases h3 : 3 ∣ v n
  · rw [Nat.gcd_eq_left h3]
    rcases h1 with h1 | h1
    · exfalso
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := G) 3 (hD.card_group ▸ h3)
      have h4 : n • x = x := by
        have h5 : n ≡ 1 [MOD addOrderOf x] := by rw [hx]; exact three_dvd_v.1 h3
        have := nsmul_eq_nsmul_iff_modEq.2 h5
        rwa [one_smul] at this
      have h6 : (⟨x, h4⟩ : Fix G n) = 0 := by
        have := (Nat.card_eq_one_iff_unique.1 h1).1
        exact Subsingleton.elim _ _
      have h7 : x = 0 := congrArg Subtype.val h6
      rw [h7, addOrderOf_zero] at hx
      omega
    · exact h1
  · rcases h1 with h1 | h1
    · rw [h1]
      exact Eq.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
    · exact absurd (h1 ▸ hdvd) h3

/-- Scalars of order dividing three act trivially on the subgroup fixed by `n`. -/
theorem fix_order_le [Finite G] {D : Finset G} {n t : ℕ} (hD : IsPlanarDifferenceSet D n)
    (ht : ∀ x : G, t ^ 3 • x = x) : Fix G n ≤ Fix G t := by
  intro x hx
  have h3 := three_smul_of_fix hD hx
  have h4 : addOrderOf x ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3
  have h5 : ∀ a b : ℕ, a % 3 = b % 3 → a • x = b • x := fun a b hab =>
    nsmul_eq_nsmul_iff_modEq.2 (Nat.ModEq.of_dvd h4 hab)
  have h6 := ht x
  have h7 : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h8 : t ^ 3 % 3 = (t % 3) ^ 3 % 3 := Nat.pow_mod _ _ _
  rw [mem_Fix]
  have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases this with h | h | h
  · rw [h] at h8
    rw [h5 (t ^ 3) 0 h8, zero_smul] at h6
    rw [← h6, smul_zero]
  · rw [h5 t 1 h, one_smul]
  · rw [h] at h8
    rw [h5 (t ^ 3) 2 h8] at h6
    rw [h5 t 2 h, h6]

/-- The three axes: fixed subgroups of `n ^ i * t`, `i = 0, 1, 2`. -/
def axis (G : Type u) [AddCommGroup G] (n t : ℕ) (i : Fin 3) : AddSubgroup G :=
  Fix G (n ^ (i : ℕ) * t)

theorem three_axes [Finite G] {D : Finset G} {n t : ℕ} (hD : IsPlanarDifferenceSet D n)
    (h : Pair 3 D n t) :
    ∃ f : Fin 3 → ℕ, (∀ i, Nat.card (axis G n t i) = Nat.gcd 3 (v n) * f i) ∧
      v n = Nat.gcd 3 (v n) * (f 0 * f 1 * f 2) ∧
      (∀ i j, i ≠ j → (f i).Coprime (f j)) ∧ ∀ i, 1 < f i := by
  have hodd : ¬ 2 ∣ Nat.card G := by rw [hD.card_group]; exact v_odd n
  obtain ⟨f, h1, h2, h3, h4⟩ := h.lattice hodd Nat.prime_three hD.diff
  have hC : Fix G n ⊓ Fix G t = Fix G n := inf_eq_left.2 (fix_order_le hD h.pow_t)
  rw [hC, card_fix_order hD] at h1 h2
  have hg : 0 < Nat.gcd 3 (v n) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h5 : f none = 1 := by
    have := h1 none
    change Nat.card (Fix G n) = _ at this
    rw [card_fix_order hD] at this
    exact (Nat.eq_of_mul_eq_mul_left hg (by rw [mul_one]; exact this)).symm
  have h6 : univ.filter (fun i => f i ≠ 1) = univ.image some := by
    apply eq_of_subset_of_card_le
    · intro i hi
      cases i with
      | none => exact absurd h5 (mem_filter.1 hi).2
      | some i => exact mem_image_of_mem _ (mem_univ i)
    · rw [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin]
      exact h4
  refine ⟨fun i => f (some i), fun i => h1 (some i), ?_, fun i j hij => h3 _ _ (by simpa using hij),
    fun i => ?_⟩
  · rw [hD.card_group, Fintype.prod_option, h5, one_mul, Fin.prod_univ_three] at h2
    exact h2
  · have h7 : some i ∈ univ.filter (fun i => f i ≠ 1) := by
      rw [h6]; exact mem_image_of_mem _ (mem_univ i)
    have h8 := (mem_filter.1 h7).2
    have h9 : f (some i) ≠ 0 := by
      intro h0
      have := h1 (some i)
      rw [h0, mul_zero] at this
      exact Nat.card_pos.ne' this
    change 1 < f (some i)
    omega

/-- The order carried by a closed subgroup containing the points fixed by `n` is `n` modulo
three. -/
theorem order_mod_three [Finite G] {D : Finset G} {n m : ℕ} (hD : IsPlanarDifferenceSet D n)
    (hn : Inv D n) {F : AddSubgroup G} (hF : Closed D F) (hC : Fix G n ≤ F) (hm1 : 1 ≤ m)
    (hm : Nat.card F = v m) : m % 3 = n % 3 := by
  have hE := res_planar hD.diff hF hm1 hm
  have a1 := card_modEq_fixed Nat.prime_three (cube_smul hD) D hn
  have a2 := card_modEq_fixed Nat.prime_three (cube_smul hD) (D.filter (· ∈ F))
    (fun x hx => by
      obtain ⟨b1, b2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hn x b1, AddSubgroup.nsmul_mem _ b2 _⟩)
  rw [filter_filter] at a2
  have a3 : D.filter (fun x => x ∈ F ∧ n • x = x) = D.filter (fun x => n • x = x) := by
    apply filter_congr
    intro x _
    exact ⟨fun h => h.2, fun hx => ⟨hC hx, hx⟩⟩
  rw [a3] at a2
  have a4 := a2.trans a1.symm
  rw [← card_res, hE.card_eq, hD.card_eq] at a4
  unfold Nat.ModEq at a4
  omega

/-- The three planar orders on the axes. -/
theorem axes_orders [Finite G] {D : Finset G} {n t : ℕ} (hD : IsPlanarDifferenceSet D n)
    (h : Pair 3 D n t) :
    ∃ f m : Fin 3 → ℕ, (∀ i, Nat.card (axis G n t i) = v (m i)) ∧
      (∀ i, v (m i) = Nat.gcd 3 (v n) * f i) ∧
      v n = Nat.gcd 3 (v n) * (f 0 * f 1 * f 2) ∧
      (∀ i j, i ≠ j → (f i).Coprime (f j)) ∧ (∀ i, 1 < f i) ∧
      (∀ i, 2 ≤ m i ∧ m i ^ 2 ≤ n ∧ m i % 3 = n % 3) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := three_axes hD h
  have hcl : ∀ i, Closed D (axis G n t i) := fun i => h.closed_sc hD.diff (some i)
  choose m hm using fun i => exists_order hD.diff (hcl i)
  have hg := gcd_three n
  have h5 : ∀ i, v (m i) = Nat.gcd 3 (v n) * f i := fun i => (hm i).symm.trans (h1 i)
  have h6 : ∀ i, 2 ≤ m i := by
    intro i
    have h7 := h5 i
    have h8 := h4 i
    by_contra hcon
    have : m i = 0 ∨ m i = 1 := by omega
    rcases this with h9 | h9
    · rw [h9] at h7
      change 1 = _ at h7
      rcases hg with h10 | h10 <;> rw [h10] at h7 <;> omega
    · have h10 : ¬ Nat.gcd 3 (v n) = 3 := by
        intro h10
        rw [h9, h10] at h7
        change 3 = _ at h7
        omega
      have h11 : Nat.gcd 3 (v n) = 1 := by tauto
      rw [h9, h11, one_mul] at h7
      have h12 : 3 ∣ v n := by
        rw [h2]
        have : 3 ∣ f i := by rw [← h7]; exact ⟨1, rfl⟩
        fin_cases i
        · exact (this.mul_right _).mul_right _ |>.mul_left _
        · exact (this.mul_left _).mul_right _ |>.mul_left _
        · exact (this.mul_left _).mul_left _
      rw [Nat.gcd_eq_left h12] at h11
      omega
  have hlt : ∀ i, v (m i) < v n := by
    intro i
    rw [h5 i]
    conv_rhs => rw [h2]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by norm_num))
    have a0 := h4 0
    have a1 := h4 1
    have a2 := h4 2
    fin_cases i
    · change f 0 < _
      have : 1 < f 1 * f 2 := by nlinarith
      rw [mul_assoc]; nlinarith
    · change f 1 < _
      have : 1 < f 0 * f 2 := by nlinarith
      rw [mul_comm (f 0), mul_assoc]; nlinarith
    · change f 2 < _
      have : 1 < f 0 * f 1 := by nlinarith
      nlinarith
  refine ⟨f, m, hm, h5, h2, h3, h4, fun i => ⟨h6 i, ?_, ?_⟩⟩
  · exact sq_le_of_closed hD (hcl i) (by have := h6 i; omega) (hm i)
      (v_strictMono.lt_iff_lt.1 (hlt i)).ne
  · exact order_mod_three hD h.inv_s (hcl i) (fun x hx =>
      Pair.le_sc (some i) ⟨hx, fix_order_le hD h.pow_t hx⟩) (by have := h6 i; omega) (hm i)

/-- Numerical consequences for an order with noncyclic Sylow 3-subgroup. -/
theorem numeric_axes {n : ℕ} (hn : n ∈ ordersNoncyclicThree) :
    ∃ f m : Fin 3 → ℕ,
      (∀ i, v (m i) = Nat.gcd 3 (v n) * f i) ∧
      v n = Nat.gcd 3 (v n) * (f 0 * f 1 * f 2) ∧
      (∀ i j, i ≠ j → (f i).Coprime (f j)) ∧ (∀ i, 1 < f i) ∧
      (∀ i, 2 ≤ m i ∧ m i ^ 2 ≤ n ∧ m i % 3 = n % 3) ∧
      ∀ i, m i ∈ ordersNoncyclicThree ∨ Orient n (m i) := by
  obtain ⟨h2, G, _, _, D, hD, hR⟩ := mem_ordersNoncyclicThree.1 hn
  obtain ⟨g, hD', hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := hR.pair hall
  obtain ⟨t, hp⟩ := hp.with_order hD' h2 hinv
  obtain ⟨f, m, h1, h3, h4, h5, h6, h7⟩ := axes_orders hD' hp
  refine ⟨f, m, h3, h4, h5, h6, h7, fun i => ?_⟩
  have hcl : Closed (D.image (fun x => x + g)) (axis G n t i) := hp.closed_sc hD'.diff (some i)
  rcases rank2_or_orient hD' hinv hcl (h7 i).1 (h1 i) with h8 | h8
  · left
    exact mem_ordersNoncyclicThree.2 ⟨(h7 i).1, axis G n t i, inferInstance, inferInstance, _,
      res_planar hD'.diff hcl (by have := (h7 i).1; omega) (h1 i), h8⟩
  · exact Or.inr h8

end AbelianPlanarDifferenceSets
