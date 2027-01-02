import Conjectures.AbelianPlanarDifferenceSets.Plane
import Conjectures.AbelianPlanarDifferenceSets.Pencil
import Mathlib.Data.Fin.VecNotation

/-!
# At most nine multipliers have cube one

In a counterexample of least order the nine parts give four lines through the smallest part. The
minimality orients the planar order on each line, and the pencil computation gives a contradiction.
-/

namespace AbelianPlanarDifferenceSets

open Finset

/-- Coefficients of the four directions of lines. -/
def dirB : Fin 4 → ℕ := ![1, 0, 1, 1]

/-- Coefficients of the four directions of lines. -/
def dirC : Fin 4 → ℕ := ![0, 1, 1, 2]

/-- A second scalar, independent of the order on the line. -/
def secB : Fin 4 → ℕ := ![0, 1, 1, 1]

/-- A second scalar, independent of the order on the line. -/
def secC : Fin 4 → ℕ := ![1, 0, 0, 0]

/-- The four lines through a point. -/
def lineAt (x : Pt) (k : Fin 4) : Finset Pt :=
  line (x.1 * dirB k + x.2 * dirC k) (dirB k) (dirC k)

theorem self_mem_lineAt : ∀ x k, x ∈ lineAt x k := by decide

theorem card_lineAt : ∀ x k, #((lineAt x k).erase x) = 2 := by decide

theorem disjoint_lineAt : ∀ x k k', k ≠ k' →
    Disjoint ((lineAt x k).erase x) ((lineAt x k').erase x) := by decide

theorem union_lineAt : ∀ x : Pt, univ.erase x =
    (univ : Finset (Fin 4)).biUnion (fun k => (lineAt x k).erase x) := by decide

theorem second_ne : ∀ (x : Pt) (k : Fin 4) (i : Fin 3), ∃ q ∈ lineAt x k,
    ex (2 * i) (secB k) (secC k) q % 3 ≠ 0 := by decide

theorem second_zero : ∀ (x : Pt) (k : Fin 4) (i j : Fin 3), j ≠ 0 → ∃ q ∈ lineAt x k,
    ex i (secB k * j) (secC k * j) q % 3 = 0 := by decide

open scoped Classical

universe u

section Core
variable {G : Type u} [AddCommGroup G] [Finite G] {D : Finset G} {n t r : ℕ}

theorem PartOrders.exists_order {f : Pt → ℕ} (hD : IsPlanarDifferenceSet D n)
    (h : Triple D n t r) (hf : PartOrders G n t r f) (p : Pt) :
    ∃ m, 2 ≤ m ∧ v m = Nat.gcd 3 (v n) * f p ∧ Nat.card (part G n t r p) = v m ∧
      m % 3 = n % 3 := by
  obtain ⟨m, hm⟩ := AbelianPlanarDifferenceSets.exists_order hD.diff (h.closed_part hD p)
  have h1 : v m = Nat.gcd 3 (v n) * f p := hm.symm.trans (hf.card_part p)
  have h2 := hf.ne_one hD h p
  have hg := gcd_three n
  have h3 : f p ∣ v n := by
    rw [hf.all]; exact (dvd_prod_of_mem f (mem_univ p)).mul_left _
  have hm2 : 2 ≤ m := by
    by_contra hcon
    have h4 : m = 0 ∨ m = 1 := by omega
    rcases h4 with rfl | rfl
    · have e : v 0 = 1 := rfl
      rw [e] at h1
      exact h2 (Nat.eq_one_of_mul_eq_one_left h1.symm)
    · have e : v 1 = 3 := rfl
      rw [e] at h1
      rcases hg with h5 | h5
      · rw [h5, one_mul] at h1
        rw [← h1] at h3
        rw [Nat.gcd_eq_left h3] at h5
        omega
      · rw [h5] at h1; omega
  exact ⟨m, hm2, h1, hm, order_mod_three hD h.pair.inv_s (h.closed_part hD p)
    (h.fix_le_part hD p) (by omega) hm⟩

/-- On each line the planar order satisfies the orientation dichotomy, if the smaller orders
satisfy the rank bound. -/
theorem line_orient {f : Pt → ℕ} (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r)
    (hf : PartOrders G n t r f)
    (hmin : ∀ m, 2 ≤ m → m < n → ∀ (F : AddSubgroup G) (E : Finset F),
      IsPlanarDifferenceSet E m → Nat.card (cubeGroup E) ≤ 9) (x : Pt) (k : Fin 4) :
    ∃ m, v m = Nat.gcd 3 (v n) * ∏ p ∈ lineAt x k, f p ∧ Orient n m := by
  set δ := (x.1 : ℕ) * dirB k + x.2 * dirC k with hδ
  set F := Fix G (wt n t r δ (dirB k) (dirC k)) with hF
  have hcard : Nat.card F = Nat.gcd 3 (v n) * ∏ p ∈ lineAt x k, f p :=
    hf.card_line _ _ _ ⟨x, self_mem_lineAt x k⟩
  have hcl : Closed D F := h.closed_wt hD _ _ _
  obtain ⟨m, hm⟩ := AbelianPlanarDifferenceSets.exists_order hD.diff hcl
  have hg0 : 0 < Nat.gcd 3 (v n) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hfpos : ∀ p, 0 < f p := by
    intro p
    obtain ⟨y, -, h1, -⟩ := hf.exists_order hD h p
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at h1; exact (v_pos y).ne' h1
  have hpartF : ∀ q ∈ lineAt x k, part G n t r q ≤ F := fun q hq => h.fixes_part (mem_line.1 hq)
  have hm2 : 2 ≤ m := by
    obtain ⟨y, h1, -, h2, -⟩ := hf.exists_order hD h x
    have h3 := AddSubgroup.card_le_of_le (hpartF x (self_mem_lineAt x k))
    rw [h2, hm, v_strictMono.le_iff_le] at h3
    omega
  have hmn : m < n := by
    rw [← v_strictMono.lt_iff_lt, ← hm, hcard, hf.all]
    conv_lhs => rw [← hf.all]
    apply Nat.mul_lt_mul_of_pos_left _ hg0
    obtain ⟨y, hy⟩ : ∃ y, y ∉ lineAt x k := by
      by_contra hcon
      push Not at hcon
      have h1 := card_lineAt x k
      rw [eq_univ_of_forall hcon, card_erase_of_mem (mem_univ x)] at h1
      simp at h1
    have h1 : ∏ p ∈ insert y (lineAt x k), f p ≤ ∏ p, f p :=
      Nat.le_of_dvd (prod_pos fun p _ => hfpos p) (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
    rw [prod_insert hy] at h1
    have h2 := hf.ne_one hD h y
    have h3 := hfpos y
    have h4 : 0 < ∏ p ∈ lineAt x k, f p := prod_pos fun p _ => hfpos p
    have h5 := Nat.mul_le_mul_right (∏ p ∈ lineAt x k, f p) (show 2 ≤ f y by omega)
    omega
  refine ⟨m, hm.symm.trans hcard, ?_⟩
  have hE := res_planar hD.diff hcl (by omega) hm
  set s := wt n t r 0 (secB k) (secC k) with hs
  have hsI := h.inv_wt 0 (secB k) (secC k)
  have hs3 := h.pow_wt 0 (secB k) (secC k)
  have hn3 := h.pair.pow_s
  have hsw : ∀ i j : ℕ, n ^ i * s ^ j = wt n t r i (secB k * j) (secC k * j) := by
    intro i j
    rw [hs]; unfold wt
    rw [pow_zero, one_mul, mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
  have hpair : Pair 3 (res F D) n s := by
    refine ⟨h.pair.inv_s.res F, hsI.res F, fun y => Subtype.ext (by simpa using hn3 (y : G)),
      fun y => Subtype.ext (by simpa using hs3 (y : G)),
      AbelianPlanarDifferenceSets.exists_moved hD hm2 hm, fun i => ?_⟩
    obtain ⟨q, hq, hq3⟩ := second_ne x k ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨y, hy, hyn⟩ := hf.exists_moved hD h (hf.ne_one hD h q)
    refine ⟨⟨y, hpartF q hq hy⟩, fun e => hyn (h.fix_of_part hq3 hy ?_)⟩
    have e1 : s • y = n ^ i • y := by simpa using congrArg Subtype.val e
    have e2 : wt n t r (2 * (i % 3)) (secB k) (secC k) = n ^ (2 * (i % 3)) * s := by
      have := hsw (2 * (i % 3)) 1
      rw [pow_one, mul_one, mul_one] at this
      exact this.symm
    change wt n t r (2 * (i % 3)) (secB k) (secC k) • y = y
    rw [e2, mul_smul, e1, pow_mod_three (hn3 y) i, ← mul_smul, ← pow_add,
      show 2 * (i % 3) + i % 3 = 3 * (i % 3) by ring, pow_mul, smul_pow_of_fix (hn3 y)]
  obtain ⟨i, j, hij⟩ : ∃ i j : ℕ, ∀ y : F, m • y = (n ^ i * s ^ j) • y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g, h1, h2, h3⟩ := exists_normal hE (by omega)
    have hcn := coprime_of_pow_smul (by norm_num) hpair.pow_s
    have hcs := coprime_of_pow_smul (by norm_num) hpair.pow_t
    have h4 := (Triple.mk ⟨inv_of_val (h3 _ (mem_of_inv hcn hpair.inv_s)),
      inv_of_val (h3 _ (mem_of_inv hcs hpair.inv_t)), hpair.pow_s, hpair.pow_t, hpair.ne_one,
      hpair.indep⟩ h2 (cube_smul hE) hcon).card
    have h5 := hmin m hm2 hmn F _ h1
    omega
  have hj : j % 3 = 0 := by
    by_contra hj0
    obtain ⟨q, hq, hq3⟩ := second_zero x k ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩
      ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩ (fun e => hj0 (congrArg Fin.val e))
    obtain ⟨y, h1, -, h2, -⟩ := hf.exists_order hD h q
    obtain ⟨z, hz⟩ := AbelianPlanarDifferenceSets.exists_moved hE
      (F := (part G n t r q).addSubgroupOf F) h1
      (by rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (hpartF q hq)).toEquiv, h2])
    apply hz
    apply Subtype.ext
    apply Subtype.ext
    have hzq : ((z : F) : G) ∈ part G n t r q := z.2
    have h3 := congrArg Subtype.val (hij (z : F))
    have h4 := mem_Fix.1 (h.fixes_part hq3 hzq)
    change wt n t r (i % 3) (secB k * (j % 3)) (secC k * (j % 3)) • ((z : F) : G) = _ at h4
    rw [← hsw, mul_smul] at h4
    have h5 : m • ((z : F) : G) = ((z : F) : G) := by
      rw [show m • ((z : F) : G) = (n ^ i * s ^ j) • ((z : F) : G) by simpa using h3, mul_smul,
        pow_mod_three (hs3 _) j, smul_comm, pow_mod_three (hn3 _) i, smul_comm]
      exact h4
    simpa using h5
  refine orient_of_pow (i := i) hm2 hE ?_ (fun y => Subtype.ext (by
    simpa using v_smul hD (y : G))) fun y => ?_
  · rw [← hm, ← hD.card_group]; exact AddSubgroup.card_addSubgroup_dvd_card F
  · rw [hij y, mul_smul]
    congr 1
    apply Subtype.ext
    have h1 : s ^ j • (y : G) = y := by rw [pow_mod_three (hs3 _) j, hj, pow_zero, one_smul]
    simpa using h1

/-- No counterexample to the rank bound has all smaller orders satisfying it. -/
theorem triple_false (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r)
    (hmin : ∀ m, 2 ≤ m → m < n → ∀ (F : AddSubgroup G) (E : Finset F),
      IsPlanarDifferenceSet E m → Nat.card (cubeGroup E) ≤ 9) : False := by
  obtain ⟨f, hf⟩ := exists_partOrders hD h
  choose μ hμ2 hμ hμc hμ3 using hf.exists_order hD h
  obtain ⟨x, -, hx⟩ := exists_min_image univ f ⟨(0, 0), mem_univ _⟩
  have hx' : ∀ p, f x ≤ f p := fun p => hx p (mem_univ p)
  choose m hm hmo using line_orient hD h hf hmin x
  have hcoprod : ∀ (p : Pt) (S : Finset Pt), p ∉ S → (f p).Coprime (∏ q ∈ S, f q) :=
    fun p S hp => Nat.Coprime.prod_right fun q hq => hf.cop p q fun e => hp (e ▸ hq)
  have hsq : ∀ (B : ℕ) (k : Fin 4), (∀ q, q ≠ x → B ≤ f q) →
      B ^ 2 ≤ ∏ p ∈ (lineAt x k).erase x, f p := by
    intro B k hB
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (card_lineAt x k)
    rw [he, prod_pair hab, sq]
    have ha : a ∈ (lineAt x k).erase x := by rw [he]; exact mem_insert_self _ _
    have hb : b ∈ (lineAt x k).erase x := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact Nat.mul_le_mul (hB a (ne_of_mem_erase ha)) (hB b (ne_of_mem_erase hb))
  refine pencil_false (n := n) (h := f x) (μ := μ x) (m := m)
    (P := fun k => ∏ p ∈ (lineAt x k).erase x, f p) rfl (hμ2 x) (hμ x)
    (fun k => hsq _ k fun q _ => hx' q) (fun k => ?_) ?_
    (fun k => hcoprod x _ (notMem_erase x _)) (fun k k' hk => ?_) hmo fun hg hμx k => ?_
  · rw [hm, mul_prod_erase _ _ (self_mem_lineAt x k)]
  · conv_lhs => rw [hf.all]
    congr 1
    rw [← mul_prod_erase univ f (mem_univ x), union_lineAt x,
      prod_biUnion (fun k _ k' _ hk => disjoint_lineAt x k k' hk), Fin.prod_univ_four]
  · apply Nat.Coprime.prod_left
    intro p hp
    exact hcoprod p _ fun hp' => disjoint_left.1 (disjoint_lineAt x k k' hk) hp hp'
  · apply hsq 31 k
    intro q hq
    have h1 := hμ q
    have h2 := hμ x
    rw [hg, one_mul] at h1 h2
    have h3 : μ q ≠ 2 := by
      intro h3
      have h4 := hf.cop q x hq
      rw [← h1, ← h2, h3, hμx] at h4
      exact absurd h4 (by decide)
    have h4 := hμ3 q
    have h5 := hμ3 x
    have h6 := hμ2 q
    rw [hμx] at h5
    have h7 := v_strictMono.monotone (show 5 ≤ μ q by omega)
    rw [h1] at h7
    exact h7

end Core

theorem cubeGroup_card_le_aux : ∀ n : ℕ, 2 ≤ n → ∀ (G : Type u) [AddCommGroup G] [Finite G]
    (D : Finset G), IsPlanarDifferenceSet D n → Nat.card (cubeGroup D) ≤ 9 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn2 G _ _ D hD
    by_contra hcon
    obtain ⟨D', hD', t, r, h⟩ := exists_triple hD hn2 (not_le.1 hcon)
    exact triple_false hD' h fun m hm2 hmn F E hE => ih m hmn hm2 F E hE

/-- At most nine numerical multipliers of a planar difference set have cube one. -/
theorem cubeGroup_card_le {G : Type u} [AddCommGroup G] [Finite G] {D : Finset G} {n : ℕ}
    (hD : IsPlanarDifferenceSet D n) : Nat.card (cubeGroup D) ≤ 9 := by
  by_cases hn : 2 ≤ n
  · exact cubeGroup_card_le_aux n hn G D hD
  · have hc := hD.card_group
    have h3 : Nat.card G ≤ 3 := by
      rw [hc]
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have := exponent_neZero (G := G)
    have h4 : AddMonoid.exponent G ≤ 3 :=
      (Nat.le_of_dvd Nat.card_pos AddGroup.exponent_dvd_nat_card).trans h3
    have := units_finite (G := G)
    calc Nat.card (cubeGroup D) ≤ Nat.card (ZMod (AddMonoid.exponent G))ˣ :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ Nat.card (ZMod (AddMonoid.exponent G)) :=
          Nat.card_le_card_of_injective _ Units.val_injective
      _ ≤ 9 := by rw [Nat.card_zmod]; omega

end AbelianPlanarDifferenceSets
