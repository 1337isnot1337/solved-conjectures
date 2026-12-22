import Conjectures.LeQiuOrderRatio
import Conjectures.PlagneExactOrder
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# The exact order ratio of Lê and Qiu

`LeQiuOrderRatio` defines the strong order, the weak order and the maximum ratio `g G` for a finite
abelian group. This file proves the full theorem of the written proof, with no hypothesis. Let
`D n` be the least weak order among the pairs `{a, a+1}` in `ℤ/nℤ`.

* `ratio_le`, `ratio_eq_iff`: if `G` is a finite abelian group of order `n ≥ 10` and `A` has strong
  order `t` and weak order `h`, then `t / h ≤ (n - 1) / D n`. Equality holds exactly when `A` has
  two elements whose difference generates `G` and `h = D n`.
* `g_eq`: `g (ZMod n) = (n - 1) / D n` for `n ≥ 10`.
* `g_lt_of_not_isAddCyclic`: `g G < g (ZMod n)` for every noncyclic `G` of order `n ≥ 10`.
* `g_two`, `g_small`: `g (ZMod 2) = 1`, and `g (ZMod n) = max 2 ((n - 1) / D n)` for `3 ≤ n ≤ 9`.
* `g_asymptotic`, `g_isBigO`: `|g (ZMod n) - √(n/3)| ≤ 7 n^{1/4}` for `n ≥ 100000`.

The main step is `large_set_bound`: a set with at least three elements satisfies `2t ≤ n` and
`2t ≤ (h+1)²`. It uses Kneser's theorem, proved in `PlagneExactOrder`, and the Wong–Coppersmith
bound from `LeQiuOrderRatio`. The comparison with pairs differs from the written proof. For
`n ≥ 10000` an explicit choice of parameters in `cover_consec` replaces Rødseth's theorem. For
`10 ≤ n < 10000` the kernel evaluates a search over the same parameters, with explicit pairs for
`n = 15, 35, 49, 143`. The orders 17 and 25 need a check of all three-element subsets of `ℤ/nℤ`,
and the noncyclic group of order 25 is treated by hand. No enumeration is used for `n ≤ 9`.
-/

open Finset LeQiuOrderRatio
open scoped Pointwise

namespace LeQiuExactRatio

/-! ## Sets of size at least three -/

/-- Superadditivity below `T` and a cover by `h` layers bound `T`. -/
theorem chain_bound (f : ℕ → ℤ) (m : ℤ) (T h : ℕ)
    (hsup : ∀ i j, i + j ≤ T → f i + f j ≤ f (i + j)) (hnn : ∀ k, 0 ≤ f k)
    (htop : f T + 2 ≤ m) (hcov : m ≤ ∑ i ∈ range (h + 1), (f i + 1)) (h1 : 2 ≤ f 1) :
    2 * (T + 1) ≤ (h + 1) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ : ∃ r, r = (h + 1) / 2 := ⟨_, rfl⟩
  have hs : (∑ i ∈ range (h + 1), i) * 2 = (h + 1) * h := by
    simpa using Finset.sum_range_id_mul_two (h + 1)
  have e1 : (h + 1) ^ 2 = (h + 1) * h + (h + 1) := by ring
  have hT : (∑ i ∈ range (h + 1), i) + r ≤ T := by omega
  have chain : ∀ k, (∑ i ∈ range k, i) ≤ T →
      ∑ i ∈ range k, f i ≤ f (∑ i ∈ range k, i) := by
    intro k
    induction k with
    | zero => intro _; simpa using hnn 0
    | succ k ih =>
      intro hk
      rw [sum_range_succ] at hk ⊢
      rw [sum_range_succ (fun i => i)]
      have := ih (by omega)
      have := hsup _ k hk
      linarith
  have more : ∀ j s, s + j ≤ T → f s + 2 * j ≤ f (s + j) := by
    intro j s
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have a1 := ih (by omega)
      have a2 := hsup (s + j) 1 (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  have b1 := chain (h + 1) (by omega)
  have b2 := more r _ hT
  have b3 := hsup ((∑ i ∈ range (h + 1), i) + r) (T - ((∑ i ∈ range (h + 1), i) + r)) (by omega)
  rw [show (∑ i ∈ range (h + 1), i) + r + (T - ((∑ i ∈ range (h + 1), i) + r)) = T by omega] at b3
  have b4 := hnn (T - ((∑ i ∈ range (h + 1), i) + r))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hcov
  push_cast at hcov
  omega

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem kfold_one (A : Finset G) : kfold A 1 = A := by
  rw [kfold_succ, kfold_zero]; ext x; simp [mem_add]

theorem kfold_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (f : G →+ Q) (A : Finset G)
    (k : ℕ) : kfold (A.image f) k = (kfold A k).image f := by
  induction k with
  | zero => simp [kfold_zero]
  | succ k ih => rw [kfold_succ, ih, kfold_succ, Finset.image_add]

/-- A set of finite strong order is nonempty. -/
theorem nonempty_of_strong {A : Finset G} {t : ℕ} (ht : IsStrongOrder A t) : A.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := ht.1; omega⟩
  have := ht.2.1 0
  rw [kfold_succ, add_empty] at this
  simp at this

theorem kfold_singleton (a : G) (k : ℕ) : kfold ({a} : Finset G) k = {k • a} := by
  induction k with
  | zero => simp [kfold_zero]
  | succ k ih => rw [kfold_succ, ih, singleton_add_singleton, succ_nsmul]

variable [Fintype G]

/-- The aperiodic case. If `TB` is a proper subset with trivial stabilizer, `(T+1)B` is the whole
group and at most `h` terms cover it, then `T(|B|-1) ≤ |G| - 2`, and
`2(T+1) ≤ (h+1)²` once `|B| ≥ 3`. -/
theorem aperiodic_bound {B : Finset G} {T h : ℕ} (hB : B.Nonempty)
    (hprop : ∃ x, x ∉ kfold B T) (hfull : ∀ x, x ∈ kfold B (T + 1)) (hw : ∀ x, x ∈ upTo B h)
    (haper : ∀ g : G, (∀ x ∈ kfold B T, g + x ∈ kfold B T) → g = 0) :
    2 ≤ B.card ∧ T * (B.card - 1) + 2 ≤ Fintype.card G ∧
      (3 ≤ B.card → 2 * (T + 1) ≤ (h + 1) ^ 2) := by
  have hne := fun k => kfold_nonempty hB k
  have hpos : ∀ k, 1 ≤ (kfold B k).card := fun k => card_pos.2 (hne k)
  have hstab : ∀ k ≤ T, PlagneExactOrder.stabG (kfold B k) = {0} := by
    intro k hk
    ext g
    rw [PlagneExactOrder.mem_stabG (hne k), mem_singleton]
    constructor
    · intro hg
      apply haper
      intro x hx
      rw [show T = k + (T - k) by omega, kfold_add] at hx ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
      rw [← add_assoc]
      exact add_mem_add (hg y hy) hz
    · rintro rfl x hx; simpa using hx
  have hsup : ∀ i j, i + j ≤ T →
      (kfold B i).card + (kfold B j).card ≤ (kfold B (i + j)).card + 1 := by
    intro i j hij
    have := PlagneExactOrder.kneser_general _ G _ _ (hne i) (hne j) rfl
    unfold PlagneExactOrder.KneserIneq at this
    rw [← kfold_add, hstab _ hij] at this
    simpa using this
  have htop : (kfold B T).card + 1 ≤ Fintype.card G := by
    obtain ⟨x, hx⟩ := hprop
    exact card_lt_univ_of_notMem hx
  have hc2 : 2 ≤ B.card := by
    by_contra hlt
    obtain ⟨a, rfl⟩ := card_eq_one.1 (show B.card = 1 by have := card_pos.2 hB; omega)
    obtain ⟨x, hx⟩ := hprop
    apply hx
    rw [kfold_singleton, mem_singleton]
    have h1 := hfull (x + a)
    rw [kfold_singleton, mem_singleton, succ_nsmul] at h1
    exact add_right_cancel h1
  refine ⟨hc2, ?_, fun hc3 => ?_⟩
  · have lin : ∀ k ≤ T, k * (B.card - 1) + 1 ≤ (kfold B k).card := by
      intro k
      induction k with
      | zero => intro _; simpa using hpos 0
      | succ k ih =>
        intro hk
        have a1 := ih (by omega)
        have a2 := hsup k 1 hk
        rw [kfold_one] at a2
        rw [add_mul, one_mul]
        omega
    have := lin T le_rfl
    omega
  · refine chain_bound (fun k => ((kfold B k).card : ℤ) - 1) (Fintype.card G) T h ?_ ?_ ?_ ?_ ?_
    · intro i j hij; have := hsup i j hij; omega
    · intro k; have := hpos k; omega
    · omega
    · simp only [sub_add_cancel]
      have : Fintype.card G ≤ ∑ i ∈ range (h + 1), (kfold B i).card := by
        rw [← card_univ]
        calc (univ : Finset G).card ≤ (upTo B h).card := card_le_card fun x _ => hw x
          _ ≤ _ := card_biUnion_le
      exact_mod_cast this
    · rw [kfold_one]; omega

/-- Passage to the quotient by the stabilizer of `(t-1)A`. In the proof `m` is the order of the
quotient and `c` is the number of cosets which `A` meets. -/
theorem quotient_data {A : Finset G} {t h : ℕ} (ht : IsStrongOrder A t) (hw : IsWeakOrder A h)
    (ht2 : 2 ≤ t) : ∃ m c : ℕ, m ∣ Fintype.card G ∧ 2 ≤ c ∧ (t - 1) * (c - 1) + 2 ≤ m ∧
      (3 ≤ c → 2 * t ≤ (h + 1) ^ 2) ∧ (c = 2 → 3 * m ≤ (h + 2) ^ 2) ∧
      (m = Fintype.card G → c = A.card) := by
  classical
  have hA := nonempty_of_strong ht
  obtain ⟨T, rfl⟩ : ∃ T, t = T + 1 := ⟨t - 1, by omega⟩
  have hE := kfold_nonempty hA T
  have hS := PlagneExactOrder.stabG_isSubgrp hE
  set K := hS.toAddSubgroup with hK
  have memK : ∀ g, g ∈ K ↔ ∀ x ∈ kfold A T, g + x ∈ kfold A T := fun g =>
    PlagneExactOrder.mem_stabG hE
  set π := QuotientAddGroup.mk' K with hπ
  have hsurj : Function.Surjective π := QuotientAddGroup.mk'_surjective K
  have hback : ∀ x, π x ∈ kfold (A.image π) T → x ∈ kfold A T := by
    intro x hx
    rw [kfold_image, mem_image] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have : x - y ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
      exact sub_eq_zero.2 hxy.symm
    simpa using (memK _).1 this y hy
  have hcard : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
    simpa [Nat.card_eq_fintype_card] using K.card_eq_card_quotient_mul_card_addSubgroup
  have hup : ∀ x, x ∈ upTo (A.image π) h := by
    intro q
    obtain ⟨x, rfl⟩ := hsurj q
    obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hw.1 x)
    exact mem_upTo.2 ⟨k, hk, by rw [kfold_image]; exact mem_image_of_mem _ hx⟩
  obtain ⟨c2, hlin, hc3⟩ := aperiodic_bound (B := A.image π) (T := T) (h := h) (hA.image _)
    (by
      obtain ⟨x, hx⟩ := ht.2.2 T (by omega) (by omega)
      exact ⟨π x, fun hx' => hx (hback x hx')⟩)
    (fun q => by
      obtain ⟨x, rfl⟩ := hsurj q
      rw [kfold_image]; exact mem_image_of_mem _ (ht.2.1 x))
    hup
    (fun q hq => by
      obtain ⟨g, rfl⟩ := hsurj q
      refine (QuotientAddGroup.eq_zero_iff g).2 ((memK g).2 fun x hx => hback _ ?_)
      rw [map_add]
      exact hq _ (by rw [kfold_image]; exact mem_image_of_mem _ hx))
  refine ⟨Fintype.card (G ⧸ K), (A.image π).card, ⟨_, hcard⟩, c2, by simpa using hlin, hc3, ?_, ?_⟩
  · intro hc
    obtain ⟨a, b, -, hab⟩ := card_eq_two.1 hc
    refine wong_coppersmith (a := a) (b := b) h fun x => ?_
    obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hup x)
    rw [hab] at hx
    obtain ⟨i, j, hij, rfl⟩ := (mem_kfold_pair a b k x).1 hx
    exact ⟨i, j, by omega, rfl⟩
  · intro hm
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    have h1 : Nat.card K = 1 := by
      rw [hm] at hcard
      exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
    have hbot : K = ⊥ := AddSubgroup.card_eq_one.1 h1
    apply card_image_of_injective
    intro x y hxy
    have : x - y ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
      exact sub_eq_zero.2 hxy
    rw [hbot, AddSubgroup.mem_bot] at this
    exact sub_eq_zero.1 this

theorem weakOrder_pos' {A : Finset G} {h : ℕ} (hw : IsWeakOrder A h)
    (hn : 2 ≤ Fintype.card G) : 1 ≤ h := by
  by_contra h0
  obtain rfl : h = 0 := by omega
  have : (univ : Finset G).card ≤ ({0} : Finset G).card := by
    apply card_le_card
    intro x _
    obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hw.1 x)
    obtain rfl : k = 0 := by omega
    simpa [kfold_zero] using hx
  rw [card_univ, card_singleton] at this
  omega

/-- **Larger sets.** In a finite abelian group of order `n`, a set with at least three elements,
strong order `t` and weak order `h` satisfies `t ≤ min(⌊n/2⌋, ⌊(h+1)²/2⌋)`. -/
theorem large_set_bound {A : Finset G} (hA : 3 ≤ A.card) {t h : ℕ} (ht : IsStrongOrder A t)
    (hw : IsWeakOrder A h) :
    2 * t ≤ Fintype.card G ∧ 2 * t ≤ (h + 1) ^ 2 := by
  have hn : 3 ≤ Fintype.card G := hA.trans (card_le_univ A)
  have h1 := weakOrder_pos' hw (by omega)
  have ht1 := ht.1
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · have : 2 ^ 2 ≤ (h + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · obtain ⟨m, c, ⟨k, hk⟩, hc2, hlin, hc3, hcw, hmc⟩ := quotient_data ht hw ht2
    rcases Nat.eq_or_lt_of_le hc2 with hc | hc
    · subst hc
      have hw2 := hcw rfl
      have hk2 : 2 ≤ k := by
        by_contra hlt
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · omega
        · have := hmc (by omega); omega
      have : m * 2 ≤ m * k := Nat.mul_le_mul_left m hk2
      refine ⟨by omega, ?_⟩
      have h3 : 3 * (t + 1) ≤ (h + 2) ^ 2 := by omega
      zify at h3 ⊢
      nlinarith [sq_nonneg ((h : ℤ) - 1)]
    · refine ⟨?_, hc3 hc⟩
      have : (t - 1) * 2 ≤ (t - 1) * (c - 1) := Nat.mul_le_mul_left _ (by omega)
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · omega
        · exact h0
      have : m * 1 ≤ m * k := Nat.mul_le_mul_left m hk1
      omega

end Group

/-! ## Two points -/

section Pairs

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem mem_upTo_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q) (A : Finset G)
    (h : ℕ) (x : G) : e x ∈ upTo (A.image e) h ↔ x ∈ upTo A h := by
  simp only [mem_upTo]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  have := kfold_image e.toAddMonoidHom A k
  simp only [AddEquiv.coe_toAddMonoidHom] at this
  rw [this, e.injective.mem_finset_image]

theorem mem_kfold_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q) (A : Finset G)
    (k : ℕ) (x : G) : e x ∈ kfold (A.image e) k ↔ x ∈ kfold A k := by
  have := kfold_image e.toAddMonoidHom A k
  simp only [AddEquiv.coe_toAddMonoidHom] at this
  rw [this, e.injective.mem_finset_image]

theorem isStrongOrder_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q)
    (A : Finset G) (t : ℕ) : IsStrongOrder (A.image e) t ↔ IsStrongOrder A t := by
  simp only [IsStrongOrder, e.surjective.forall, e.surjective.exists, mem_kfold_image]

theorem isWeakOrder_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q)
    (A : Finset G) (h : ℕ) : IsWeakOrder (A.image e) h ↔ IsWeakOrder A h := by
  simp only [IsWeakOrder, e.surjective.forall, e.surjective.exists, mem_upTo_image]

/-- If a pair has finite strong order, its difference generates the group. -/
theorem pair_generates {a b : G} {t : ℕ} (ht : IsStrongOrder ({a, b} : Finset G) t) :
    AddSubgroup.zmultiples (b - a) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  obtain ⟨i, j, hij, hx⟩ := (mem_kfold_pair a b t _).1 (ht.2.1 (x + t • a))
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨j, ?_⟩
  rw [← hij] at hx
  have : x = j • (b - a) := by
    apply add_right_cancel (b := (i + j) • a)
    rw [hx, add_nsmul, nsmul_sub]; abel
  rw [this, natCast_zsmul]

/-- A pair whose difference generates is the image of a consecutive pair in `ZMod n` under an
isomorphism, so it has the same orders. -/
theorem pair_transport [Finite G] {n : ℕ} (hn : Nat.card G = n) {a b : G}
    (hgen : AddSubgroup.zmultiples (b - a) = ⊤) :
    ∃ a' : ZMod n, (∀ t, IsStrongOrder ({a, b} : Finset G) t ↔ IsStrongOrder {a', a' + 1} t) ∧
      ∀ h, IsWeakOrder ({a, b} : Finset G) h ↔ IsWeakOrder {a', a' + 1} h := by
  have hg : ∀ x, x ∈ AddSubgroup.zmultiples (b - a) := fun x => by rw [hgen]; trivial
  set e := zmodAddEquivOfGenerator hg hn
  have he : e 1 = b - a := zmodAddEquivOfGenerator_apply_one hg hn
  have himg : ({a, b} : Finset G) = ({e.symm a, e.symm a + 1} : Finset (ZMod n)).image e := by
    rw [image_insert, image_singleton, map_add, e.apply_symm_apply, he, add_sub_cancel]
  refine ⟨e.symm a, fun t => ?_, fun h => ?_⟩
  · rw [himg, isStrongOrder_image]
  · rw [himg, isWeakOrder_image]

end Pairs

/-- `D n` is the least weak order of a pair `{a, a+1}` in `ℤ/nℤ`. -/
noncomputable def D (n : ℕ) : ℕ :=
  sInf {h | ∃ a : ZMod n, IsWeakOrder ({a, a + 1} : Finset (ZMod n)) h}

/-- The minimum in the definition of `D n` is attained. -/
theorem D_attained {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ZMod n, IsWeakOrder ({a, a + 1} : Finset (ZMod n)) (D n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h, hh⟩ := exists_weakOrder_of_strong (consec_strong (0 : ZMod n) hn)
  exact Nat.sInf_mem (s := {h | ∃ a : ZMod n, IsWeakOrder ({a, a + 1} : Finset (ZMod n)) h})
    ⟨h, 0, hh⟩

theorem D_le {n h : ℕ} {a : ZMod n} (hh : IsWeakOrder ({a, a + 1} : Finset (ZMod n)) h) :
    D n ≤ h := Nat.sInf_le ⟨a, hh⟩

theorem D_le_of_cover {n d : ℕ} (a : ZMod n)
    (hc : ∀ x, x ∈ upTo ({a, a + 1} : Finset (ZMod n)) d) : D n ≤ d := by
  obtain ⟨h, hh⟩ := exists_weakOrder ⟨d, hc⟩
  exact (D_le hh).trans (weakOrder_le hh hc)

theorem D_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ D n := by
  obtain ⟨a, ha⟩ := D_attained hn
  exact weakOrder_pos ha hn

/-- **Two points.** A pair of finite strong order in an abelian group of order `n` has strong order
`n - 1` and weak order at least `D n`. -/
theorem pair_orders {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] {n : ℕ}
    (hn : Nat.card G = n) (hn2 : 2 ≤ n) {a b : G}
    (hgen : AddSubgroup.zmultiples (b - a) = ⊤) :
    IsStrongOrder ({a, b} : Finset G) (n - 1) ∧
      ∀ h, IsWeakOrder ({a, b} : Finset G) h → D n ≤ h := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a', h1, h2⟩ := pair_transport hn hgen
  exact ⟨(h1 _).2 (consec_strong a' hn2), fun h hh => D_le ((h2 h).1 hh)⟩

/-! ## The best pair for large orders -/

/-- `cover_consec` as an upper bound for `D n`. -/
theorem D_le_of_params {n : ℕ} (hn : 1 ≤ n) (p x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxp : x < p + y) (hyp : y < p + 1 + x) (h : (n : ℤ) = p * (p + 1) + p * x + (p + 1) * y) :
    (D n : ℤ) ≤ 2 * p - 1 + max x y := by
  have : NeZero n := ⟨by omega⟩
  have h0 : 0 ≤ 2 * p - 1 + max x y := by
    have := le_max_left x y
    have := le_max_right x y
    omega
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hd]
  norm_cast
  refine D_le_of_cover (((-(p + 1 + x + y) : ℤ) : ZMod n)) fun r => ?_
  obtain ⟨u, v, huv, hr⟩ := cover_consec n p x y hx hy hxp hyp h r
  rw [hd] at huv
  exact mem_upTo.2 ⟨u + v, by exact_mod_cast huv, (mem_kfold_consec _ _ _).2 ⟨v, by omega, hr⟩⟩

/-- The same bound in terms of `s = x + y` and `e = y - x`. -/
theorem D_le_of_sum_diff {n : ℕ} (hn : 1 ≤ n) (p s e B : ℤ) (h1 : -p < e) (h2 : e ≤ p)
    (h3 : |e| ≤ s) (h : 2 * (n : ℤ) = 2 * (p * (p + 1)) + (2 * p + 1) * s + e)
    (hB : 4 * p - 2 + s + |e| ≤ 2 * B) : (D n : ℤ) ≤ B := by
  obtain ⟨y, hy⟩ : ∃ y, s + e = 2 * y := by
    refine ⟨n - p * (p + 1) - p * s, ?_⟩
    linear_combination -h
  obtain ⟨a1, a2⟩ := abs_le.1 h3
  have a3 := le_abs_self e
  have a4 := neg_abs_le e
  have := D_le_of_params hn p (s - y) y (by omega) (by omega) (by omega) (by omega) (by
    have hs : s = 2 * y - e := by omega
    have : 2 * (n : ℤ) = 2 * (p * (p + 1) + p * (s - y) + (p + 1) * y) := by
      rw [h]; linear_combination hy
    omega)
  have : max (s - y) y ≤ B - (2 * p - 1) := max_le (by omega) (by omega)
  omega

/-- For `n ≥ 10000` with `n < (r + 1)²` some pair has weak order at most `2r - 3`. -/
theorem D_le_large {n r : ℕ} (hn : 10000 ≤ n) (hr : n < (r + 1) ^ 2) :
    D n + 3 ≤ 2 * r := by
  obtain ⟨p, hp⟩ : ∃ p, p = Nat.sqrt (2 * n / 7) := ⟨_, rfl⟩
  have p1 : p * p ≤ 2 * n / 7 := hp ▸ Nat.sqrt_le _
  have p2 : 2 * n / 7 < (p + 1) * (p + 1) := hp ▸ Nat.lt_succ_sqrt _
  have hp53 : 53 ≤ p := by
    by_contra hlt
    have : (p + 1) * (p + 1) ≤ 53 * 53 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have p1' : 7 * (p * p) ≤ 2 * n := by omega
  have p2' : 2 * n < 7 * ((p + 1) * (p + 1)) := by omega
  zify at hr p1' p2' hp53 ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = p := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = r := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = n := ⟨_, rfl⟩
  rw [← hP] at p1' p2' hp53
  rw [← hR] at hr ⊢
  rw [← hN] at hr p1' p2'
  have hR0 : 0 ≤ R := by omega
  have hRP : 187 * P ≤ 100 * (R + 1) := by
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = (2 * (N - P * (P + 1)) + P) / (2 * P + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (N - P * (P + 1)) - (2 * P + 1) * s := ⟨_, rfl⟩
  have hdm := Int.mul_ediv_add_emod (2 * (N - P * (P + 1)) + P) (2 * P + 1)
  have hm0 := Int.emod_nonneg (2 * (N - P * (P + 1)) + P) (by omega : 2 * P + 1 ≠ 0)
  have hm1 := Int.emod_lt_of_pos (2 * (N - P * (P + 1)) + P) (by omega : 0 < 2 * P + 1)
  rw [← hs] at hdm
  have e1 : -P ≤ e := by linarith
  have e2 : e ≤ P := by linarith
  have s1 : 5 * P - 6 ≤ 2 * s := by
    by_contra hcon
    push Not at hcon
    have : (2 * P + 1) * (2 * s) ≤ (2 * P + 1) * (5 * P - 7) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  have s2 : 2 * s ≤ 5 * P + 11 := by
    by_contra hcon
    push Not at hcon
    have : (2 * P + 1) * (5 * P + 12) ≤ (2 * P + 1) * (2 * s) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  have key : ∀ p' s' e' : ℤ, -p' < e' → e' ≤ p' → |e'| ≤ s' →
      2 * N = 2 * (p' * (p' + 1)) + (2 * p' + 1) * s' + e' → 4 * p' + s' + |e'| + 4 ≤ 4 * R →
      (D n : ℤ) + 3 ≤ 2 * R := by
    intro p' s' e' h1 h2 h3 h4 h5
    have := D_le_of_sum_diff (n := n) (by omega) p' s' e' (2 * R - 3) h1 h2 h3
      (by rw [← hN]; exact h4)
      (by omega)
    omega
  rcases lt_or_ge (3 * P) (5 * e) with c1 | c1
  · have hab : |e - 2 * s + 4 * P + 8| ≤ s - 4 := abs_le.2 ⟨by omega, by omega⟩
    refine key (P + 1) (s - 4) (e - 2 * s + 4 * P + 8) (by omega) (by omega) hab
      (by rw [he]; ring) ?_
    rcases abs_cases (e - 2 * s + 4 * P + 8) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  rcases lt_or_ge (5 * e) (-3 * P) with c2 | c2
  · have hab : |e - 2 * s + 6 * P + 11| ≤ s - 5 := abs_le.2 ⟨by omega, by omega⟩
    refine key (P + 1) (s - 5) (e - 2 * s + 6 * P + 11) (by omega) (by omega) hab
      (by rw [he]; ring) ?_
    rcases abs_cases (e - 2 * s + 6 * P + 11) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  · refine key P s e (by omega) (by omega) (abs_le.2 ⟨by omega, by omega⟩) (by rw [he]; ring) ?_
    rcases abs_cases e with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

/-! ## Comparison of a pair with all larger sets -/

/-- The strict test: a pair of weak order `d` and strong order `n - 1` has a larger ratio than any
orders allowed by `large_set_bound`. -/
def Beats (n d : ℕ) : Prop :=
  ∀ h T : ℕ, 1 ≤ h → 2 * T ≤ n → 2 * T ≤ (h + 1) ^ 2 → T * d < (n - 1) * h

theorem Beats.mono {n d d' : ℕ} (hd : Beats n d) (h : d' ≤ d) : Beats n d' :=
  fun k T h1 h2 h3 => (Nat.mul_le_mul_left T h).trans_lt (hd k T h1 h2 h3)

theorem beats_of_sqrt {n r d : ℕ} (hr3 : 3 ≤ r) (hr : r ^ 2 ≤ n) (hd : d + 3 ≤ 2 * r) :
    Beats n d := by
  suffices hB : Beats n (2 * r - 3) from hB.mono (by omega)
  intro h T h1 h2 h3
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := by
    refine ⟨n - 1, ?_⟩
    have := Nat.pow_le_pow_left hr3 2
    omega
  rw [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge h r with hlt | hge
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, r = k + l + 2 := ⟨r - k - 2, by omega⟩
    rw [show 2 * (k + l + 2) - 3 = 2 * (k + l) + 1 by omega]
    have e : (k + 1 + 1) ^ 2 * (2 * (k + l) + 1) + (k ^ 2 + 2 * k + 2 + 2 * l * k * (k + 2) +
        2 * l ^ 2 * (k + 1)) + 2 * (k + 1) = 2 * ((k + l + 2) ^ 2 * (k + 1)) := by ring
    have a1 := Nat.mul_le_mul_right (2 * (k + l) + 1) h3
    have a2 := Nat.mul_le_mul_right (k + 1) hr
    rw [mul_assoc] at a1
    rw [add_mul N, one_mul] at a2
    generalize (k + 1 + 1) ^ 2 * (2 * (k + l) + 1) = X at *
    generalize 2 * l * k * (k + 2) + 2 * l ^ 2 * (k + 1) = Y at *
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, r = u + 3 := ⟨r - 3, by omega⟩
    rw [show 2 * (u + 3) - 3 = 2 * u + 3 by omega]
    have a1 := Nat.mul_le_mul_right (2 * u + 3) h2
    have a2 := Nat.mul_le_mul_left N hge
    have a3 : 2 * u + 9 ≤ (u + 3) ^ 2 := by nlinarith
    rw [mul_assoc] at a1
    have e1 : (N + 1) * (2 * u + 3) = 2 * (N * u) + 3 * N + 2 * u + 3 := by ring
    have e2 : N * (u + 3) = N * u + 3 * N := by ring
    omega

/-! ## The finite range -/

/-- The bound `2p - 1 + max x y` of `D_le_of_params` for the choice of `x + y` nearest to
`2(n - p(p+1))/(2p+1)`, or `n` if the side conditions fail. -/
def pairBound (n p : ℕ) : ℕ :=
  let m := n - p * (p + 1)
  let s := (2 * m + p) / (2 * p + 1)
  let y := m - p * s
  let x := s - y
  bif Nat.ble 1 p && Nat.beq n (p * (p + 1) + p * x + (p + 1) * y) && Nat.blt x (p + y) &&
      Nat.blt y (p + 1 + x) then
    2 * p - 1 + (bif Nat.ble x y then y else x) else n

theorem D_le_pairBound {n : ℕ} (hn : 2 ≤ n) (p : ℕ) : D n ≤ pairBound n p := by
  unfold pairBound
  dsimp only
  generalize n - p * (p + 1) - p * ((2 * (n - p * (p + 1)) + p) / (2 * p + 1)) = y
  generalize (2 * (n - p * (p + 1)) + p) / (2 * p + 1) - y = x
  cases hc : (Nat.ble 1 p && Nat.beq n (p * (p + 1) + p * x + (p + 1) * y) && Nat.blt x (p + y) &&
      Nat.blt y (p + 1 + x))
  rotate_left
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hmax : (bif Nat.ble x y then y else x) = max x y := by
      rcases Nat.lt_or_ge y x with hxy | hxy
      · have : Nat.ble x y = false := by
          rw [← Bool.not_eq_true, Nat.ble_eq]; omega
        rw [this, max_eq_left hxy.le, Bool.cond_false]
      · rw [Nat.ble_eq_true_of_le hxy, max_eq_right hxy, Bool.cond_true]
    rw [Bool.cond_true, hmax]
    have := D_le_of_params (n := n) (by omega) p x y (by omega) (by omega) (by omega) (by omega)
      (by exact_mod_cast h2)
    zify [show 1 ≤ 2 * p by omega]
    exact this
  · have : NeZero n := ⟨by omega⟩
    refine D_le_of_cover (0 : ZMod n) fun x => ?_
    exact kfold_subset_upTo (Nat.sub_le n 1) ((consec_strong (0 : ZMod n) hn).2.1 x)

/-- An executable test which implies `Beats n d`. It is used with `r = ⌊√n⌋`. -/
def beatsTest (n r d : ℕ) : Bool :=
  Nat.blt (n / 2 * d) ((n - 1) * r) &&
    (List.range r).all fun h => h == 0 || Nat.blt ((h + 1) ^ 2 / 2 * d) ((n - 1) * h)

theorem beats_of_test {n r d : ℕ} (h : beatsTest n r d = true) : Beats n d := by
  simp only [beatsTest, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro k T hk a1 a2
  rcases Nat.lt_or_ge k r with hlt | hge
  · rcases h2 k hlt with h0 | h0
    · omega
    · exact (Nat.mul_le_mul_right d (by omega)).trans_lt h0
  · exact (Nat.mul_le_mul_right d (by omega : T ≤ n / 2)).trans_lt
      (h1.trans_le (Nat.mul_le_mul_left _ hge))

/-- The orders `n ≥ 10` which the search over `pairBound` leaves open. -/
def exceptional : List ℕ := [15, 17, 25, 35, 49, 143]

/-- For `n ≥ 10` outside `exceptional`, some `p` gives a bound at most `2r - 3`, or one that
passes the strict test. -/
def orderTest (r n : ℕ) : Bool :=
  Nat.blt n 10 || exceptional.contains n || (List.range r).any fun i =>
    let d := pairBound n (r / 2 + i)
    Nat.ble (d + 3) (2 * r) || beatsTest n r d

/-- `orderTest` for all `n` with `r² ≤ n ≤ r² + 2r`. -/
def rowTest (r : ℕ) : Bool := (List.range (2 * r + 1)).all fun j => orderTest r (r ^ 2 + j)

theorem rows_ok₁ : ((List.range' 3 47).all rowTest) = true := by decide +kernel

theorem rows_ok₂ : ((List.range' 50 20).all rowTest) = true := by decide +kernel

theorem rows_ok₃ : ((List.range' 70 15).all rowTest) = true := by decide +kernel

theorem rows_ok₄ : ((List.range' 85 15).all rowTest) = true := by decide +kernel

theorem rowTest_ok {r : ℕ} (h3 : 3 ≤ r) (h : r < 100) : rowTest r = true := by
  rcases Nat.lt_or_ge r 50 with h1 | h1
  · exact List.all_eq_true.1 rows_ok₁ r (List.mem_range'_1.2 (by omega))
  rcases Nat.lt_or_ge r 70 with h2 | h2
  · exact List.all_eq_true.1 rows_ok₂ r (List.mem_range'_1.2 (by omega))
  rcases Nat.lt_or_ge r 85 with h4 | h4
  · exact List.all_eq_true.1 rows_ok₃ r (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 rows_ok₄ r (List.mem_range'_1.2 (by omega))

/-- Executable test that at most `d` terms from `{a, a+1}` cover `ZMod n`. -/
def coverTest (n a d : ℕ) : Bool :=
  (List.range n).all fun x => (List.range (d + 1)).any fun k => Nat.ble ((x + k * (n - a)) % n) k

theorem D_le_of_coverTest {n a d : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) (h : coverTest n a d = true) :
    D n ≤ d := by
  have : NeZero n := ⟨by omega⟩
  simp only [coverTest, List.all_eq_true, List.any_eq_true, List.mem_range, Nat.ble_eq] at h
  refine D_le_of_cover (a : ZMod n) fun x => ?_
  obtain ⟨k, hk, hj⟩ := h x.val (ZMod.val_lt x)
  refine mem_upTo.2 ⟨k, by omega, (mem_kfold_consec _ _ _).2 ⟨_, hj, ?_⟩⟩
  rw [ZMod.natCast_mod]
  push_cast [Nat.cast_sub ha]
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, nsmul_eq_mul]
  ring

/-- For every `n ≥ 10` other than 17 and 25 the best pair passes the strict test. -/
theorem beats_D {n : ℕ} (hn : 10 ≤ n) (h17 : n ≠ 17) (h25 : n ≠ 25) : Beats n (D n) := by
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt n := ⟨_, rfl⟩
  have r1 : r * r ≤ n := hr ▸ Nat.sqrt_le n
  have r2 : n < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt n
  have r3 : 3 ≤ r := by
    by_contra hlt
    have hr3 : r + 1 ≤ 3 := by omega
    have := Nat.mul_le_mul hr3 hr3
    omega
  rcases Nat.lt_or_ge n 10000 with hlt | hge
  · have r4 : r < 100 := by
      by_contra hcon
      have := Nat.mul_le_mul (not_lt.1 hcon) (not_lt.1 hcon); omega
    have e1 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    have hrow := rowTest_ok r3 r4
    have htest := List.all_eq_true.1 hrow (n - r * r) (List.mem_range.2 (by omega))
    rw [sq, show r * r + (n - r * r) = n by omega] at htest
    simp only [orderTest, Bool.or_eq_true, List.any_eq_true, Nat.ble_eq, Nat.blt_eq] at htest
    rcases htest with (h10 | hex) | ⟨i, -, h | h⟩
    · omega
    · simp only [exceptional, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hex
      rcases hex with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (beats_of_test (r := 3) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 3) (d := 5) (by omega) (by omega) (by decide +kernel))
      · omega
      · omega
      · exact (beats_of_test (r := 5) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 5) (d := 9) (by omega) (by omega) (by decide +kernel))
      · exact (beats_of_test (r := 7) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 18) (d := 11) (by omega) (by omega) (by decide +kernel))
      · exact (beats_of_test (r := 11) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 30) (d := 19) (by omega) (by omega) (by decide +kernel))
    · exact beats_of_sqrt r3 (by rw [sq]; exact r1)
        ((Nat.add_le_add_right (D_le_pairBound (by omega) _) 3).trans h)
    · exact (beats_of_test h).mono (D_le_pairBound (by omega) _)
  · exact beats_of_sqrt r3 (by rw [sq]; exact r1) (D_le_large hge (by rw [sq]; exact r2))

/-! ## Three-element sets in `ZMod 17` and `ZMod 25`

Subsets of `ZMod n` are stored as `n`-bit natural numbers, as in the written verifier. -/

/-- Cyclic shift of an `n`-bit set by `a < n`. -/
def rot (n a S : ℕ) : ℕ := (S <<< a ||| (S <<< a) >>> n) % 2 ^ n

/-- The bits of `kfold {a, b, c} k`. -/
def layer (n a b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => rot n a (layer n a b c k) ||| (rot n b (layer n a b c k) ||| rot n c (layer n a b c k))

/-- The bits of `upTo {a, b, c} k`. -/
def layers (n a b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => layers n a b c k ||| layer n a b c (k + 1)

/-- `S` is the bit pattern of `X`. -/
def Codes (n S : ℕ) (X : Finset (ZMod n)) : Prop :=
  S < 2 ^ n ∧ ∀ i < n, S.testBit i = true ↔ (i : ZMod n) ∈ X

theorem Codes.union {n S S' : ℕ} {X X' : Finset (ZMod n)} (h : Codes n S X) (h' : Codes n S' X') :
    Codes n (S ||| S') (X ∪ X') := by
  refine ⟨Nat.or_lt_two_pow h.1 h'.1, fun i hi => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true, h.2 i hi, h'.2 i hi, mem_union]

theorem Codes.rot {n S a : ℕ} {X : Finset (ZMod n)} (h : Codes n S X) (ha : a < n) :
    Codes n (rot n a S) (X + {(a : ZMod n)}) := by
  refine ⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩
  have hmem : (i : ZMod n) ∈ X + {(a : ZMod n)} ↔ (i : ZMod n) - a ∈ X := by
    rw [mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, hyz⟩
      rw [mem_singleton] at hz
      rw [← hyz, hz, add_sub_cancel_right]; exact hy
    · intro hx; exact ⟨_, hx, a, mem_singleton_self _, sub_add_cancel _ _⟩
  rw [hmem, LeQiuExactRatio.rot, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  simp only [hi, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases Nat.lt_or_ge i a with hia | hia
  · have e : ((n + i - a : ℕ) : ZMod n) = (i : ZMod n) - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    rw [← e, ← h.2 _ (by omega)]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · omega
      · exact h2
    · intro h2; exact Or.inr ⟨by omega, h2⟩
  · rw [← Nat.cast_sub hia, ← h.2 _ (by omega)]
    constructor
    · rintro (⟨-, h1⟩ | ⟨-, h2⟩)
      · exact h1
      · rw [Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at h2
        exact absurd h2 (by simp)
    · intro h1; exact Or.inl ⟨hia, h1⟩

theorem codes_zero {n : ℕ} (hn : 2 ≤ n) : Codes n 1 ({0} : Finset (ZMod n)) := by
  refine ⟨Nat.one_lt_two_pow (by omega), fun i hi => ?_⟩
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero, mem_singleton, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => h ▸ dvd_zero n, fun h => Nat.eq_zero_of_dvd_of_lt h hi⟩

theorem codes_layer {n a b c : ℕ} (hn : 2 ≤ n) (ha : a < n) (hb : b < n) (hc : c < n) (k : ℕ) :
    Codes n (layer n a b c k) (kfold {(a : ZMod n), (b : ZMod n), (c : ZMod n)} k) := by
  induction k with
  | zero => exact codes_zero hn
  | succ k ih =>
    have := (ih.rot ha).union ((ih.rot hb).union (ih.rot hc))
    rwa [← add_union, ← add_union, ← insert_eq, ← insert_eq] at this

theorem codes_layers {n a b c : ℕ} (hn : 2 ≤ n) (ha : a < n) (hb : b < n) (hc : c < n) (k : ℕ) :
    Codes n (layers n a b c k) (upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} k) := by
  induction k with
  | zero =>
    have e : upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} 0 = {0} := by simp [upTo, kfold_zero]
    rw [e]; exact codes_zero hn
  | succ k ih =>
    have := ih.union (codes_layer hn ha hb hc (k + 1))
    have e : upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} (k + 1) =
        upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} k ∪
          kfold {(a : ZMod n), (b : ZMod n), (c : ZMod n)} (k + 1) := by
      rw [upTo, range_add_one, biUnion_insert, union_comm]; rfl
    rw [e]; exact this

theorem Codes.full_iff {n S : ℕ} [NeZero n] {X : Finset (ZMod n)} (h : Codes n S X) :
    S = 2 ^ n - 1 ↔ ∀ x, x ∈ X := by
  constructor
  · rintro rfl x
    have := (h.2 x.val (ZMod.val_lt x)).1 (by
      rw [Nat.testBit_two_pow_sub_one]; simpa using ZMod.val_lt x)
    rwa [ZMod.natCast_zmod_val] at this
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [(h.2 i hi).2 (hall _)]; simpa using hi
    · rw [Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by omega) hi))]
      simpa using hi

/-- No triple `a < b < c` whose sums of at most `w` terms cover `ZMod n` misses an element with
exactly `s` terms. -/
def tripleTest (n w s : ℕ) : Bool :=
  (List.range n).all fun c => (List.range c).all fun b => (List.range b).all fun a =>
    !Nat.beq (layers n a b c w) (2 ^ n - 1) || Nat.beq (layer n a b c s) (2 ^ n - 1)

theorem triples_17 : tripleTest 17 3 7 = true := by decide +kernel

theorem triples_25 : tripleTest 25 4 11 = true := by decide +kernel

theorem exists_sorted {n : ℕ} [NeZero n] {A : Finset (ZMod n)} (hA : A.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < n ∧ A = {(a : ZMod n), (b : ZMod n), (c : ZMod n)} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hA
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have ex := ZMod.natCast_zmod_val x
  have ey := ZMod.natCast_zmod_val y
  have ez := ZMod.natCast_zmod_val z
  have nxy : x.val ≠ y.val := fun h => hxy (ZMod.val_injective n h)
  have nxz : x.val ≠ z.val := fun h => hxz (ZMod.val_injective n h)
  have nyz : y.val ≠ z.val := fun h => hyz (ZMod.val_injective n h)
  rcases Nat.lt_or_gt_of_ne nxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne nxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne nyz with h3 | h3
  · exact ⟨_, _, _, h1, h3, hz, by rw [ex, ey, ez]⟩
  · exact ⟨_, _, _, h2, h3, hy, by rw [ex, ey, ez, pair_comm]⟩
  · omega
  · exact ⟨_, _, _, h2, h1, hy, by rw [ex, ey, ez]; ext; simp; tauto⟩
  · exact ⟨_, _, _, h1, h2, hz, by rw [ex, ey, ez]; ext; simp; tauto⟩
  · omega
  · exact ⟨_, _, _, h3, h2, hx, by rw [ex, ey, ez]; ext; simp; tauto⟩
  · exact ⟨_, _, _, h3, h1, hx, by rw [ex, ey, ez]; ext; simp; tauto⟩

theorem no_triple {n w s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (htest : tripleTest n w s = true)
    {A : Finset (ZMod n)} (hA : A.card = 3) (ht : IsStrongOrder A (s + 1))
    (hw : IsWeakOrder A w) : False := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, b, c, hab, hbc, hc, rfl⟩ := exists_sorted hA
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 htest c
    (List.mem_range.2 hc)) b (List.mem_range.2 hbc)) a (List.mem_range.2 hab)
  rw [(codes_layers hn (by omega) (by omega) hc w).full_iff.2 hw.1] at h
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.beq_eq] at h
  obtain ⟨x, hx⟩ := ht.2.2 s (by omega) (by omega)
  exact hx ((codes_layer hn (by omega) (by omega) hc s).full_iff.1 h x)

theorem no_triple_cyclic {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] {n w s : ℕ}
    (hcard : Nat.card G = n) (hcyc : IsAddCyclic G) (hn : 2 ≤ n) (hs : 1 ≤ s)
    (htest : tripleTest n w s = true) {A : Finset G} (hA : A.card = 3)
    (ht : IsStrongOrder A (s + 1)) (hw : IsWeakOrder A w) : False := by
  subst hcard
  let e := (zmodAddCyclicAddEquiv hcyc).symm
  exact no_triple hn hs htest (A := A.image e)
    (by rw [card_image_of_injective _ e.injective, hA])
    ((isStrongOrder_image e A _).2 ht) ((isWeakOrder_image e A _).2 hw)

section Exponent

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem nsmul_mem_kfold {A : Finset G} {a : G} (ha : a ∈ A) (k : ℕ) : k • a ∈ kfold A k := by
  induction k with
  | zero => simp [kfold_zero]
  | succ k ih => rw [kfold_succ, succ_nsmul]; exact add_mem_add ih ha

/-- In a group of exponent dividing five, a triple of finite strong order has strong order at
most eight. -/
theorem triple_exponent_five (h5 : ∀ x : G, 5 • x = 0) {A : Finset G} (hA : A.card = 3) {t : ℕ}
    (ht : IsStrongOrder A t) : t ≤ 8 := by
  obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 hA
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := ht.2.2 8 (by omega) hlt
  apply hx
  have rep : ∀ k y, y ∈ kfold {a, b, c} k → ∃ i j : ℕ, y = k • a + i • (b - a) + j • (c - a) := by
    intro k
    induction k with
    | zero => intro y hy; exact ⟨0, 0, by simpa [kfold_zero] using hy⟩
    | succ k ih =>
      intro y hy
      rw [kfold_succ] at hy
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hy
      obtain ⟨i, j, rfl⟩ := ih u hu
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨i, j, by rw [succ_nsmul]; abel⟩
      · exact ⟨i + 1, j, by rw [succ_nsmul, succ_nsmul]; abel⟩
      · exact ⟨i, j + 1, by rw [succ_nsmul, succ_nsmul]; abel⟩
  have red : ∀ (i : ℕ) (z : G), i • z = (i % 5) • z := by
    intro i z
    conv_lhs => rw [← Nat.div_add_mod i 5, add_nsmul, mul_comm, mul_nsmul', h5, nsmul_zero,
      zero_add]
  obtain ⟨i, j, hij⟩ := rep t _ (ht.2.1 (x - 8 • a + t • a))
  rw [red i, red j] at hij
  have hi := Nat.mod_lt i (by omega : 0 < 5)
  have hj := Nat.mod_lt j (by omega : 0 < 5)
  generalize i % 5 = i' at *
  generalize j % 5 = j' at *
  have e : x = (8 - i' - j') • a + i' • b + j' • c := by
    have h8 : 8 • a = (8 - i' - j') • a + i' • a + j' • a := by
      rw [← add_nsmul, ← add_nsmul]; congr 1; omega
    have : x = 8 • a + i' • (b - a) + j' • (c - a) := by
      calc x = (x - 8 • a + t • a) + 8 • a - t • a := by abel
        _ = _ := by rw [hij]; abel
    rw [this, h8, nsmul_sub, nsmul_sub]; abel
  rw [e, show 8 = (8 - i' - j') + i' + j' by omega, kfold_add, kfold_add]
  refine add_mem_add (add_mem_add ?_ (nsmul_mem_kfold (by simp) _)) (nsmul_mem_kfold (by simp) _)
  rw [show 8 - i' - j' + i' + j' - i' - j' = 8 - i' - j' by omega]
  exact nsmul_mem_kfold (by simp) _

end Exponent

/-! ## The classification for orders at least ten -/

section Main

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- For `|G| ≥ 10` a set with at least three elements has ratio below `(|G| - 1) / D |G|`. -/
theorem large_lt [Finite G] {A : Finset G} (hA : 3 ≤ A.card) {t h : ℕ} (hn : 10 ≤ Nat.card G)
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    t * D (Nat.card G) < (Nat.card G - 1) * h := by
  have := Fintype.ofFinite G
  have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  obtain ⟨b1, b2⟩ := large_set_bound hA ht hw
  have h1 := weakOrder_pos' hw (by omega)
  have ht1 := ht.1
  by_cases h17 : Nat.card G = 17
  · have hD : D 17 ≤ 6 :=
      D_le_of_coverTest (a := 2) (d := 6) (by omega) (by omega) (by decide +kernel)
    have htie : ¬ (h = 3 ∧ t = 8) := by
      rintro ⟨rfl, rfl⟩
      obtain ⟨m, c, hm, hc2, hlin, -, -, hmc⟩ := quotient_data ht hw (by omega)
      have hm17 : m = 17 := by
        rw [← hcard, h17] at hm
        rcases (Nat.dvd_prime (by norm_num)).1 hm with h | h <;> omega
      have := hmc (by omega)
      have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
      exact no_triple_cyclic h17 (isAddCyclic_of_prime_card h17) (by omega) (by omega) triples_17
        (by omega) ht hw
    rw [h17]
    refine (Nat.mul_le_mul_left t hD).trans_lt ?_
    rcases (show h = 1 ∨ h = 2 ∨ h = 3 ∨ 4 ≤ h by omega) with rfl | rfl | rfl | h4 <;> omega
  by_cases h25 : Nat.card G = 25
  · have hD : D 25 ≤ 8 :=
      D_le_of_coverTest (a := 3) (d := 8) (by omega) (by omega) (by decide +kernel)
    have htie : ¬ (h = 4 ∧ t = 12) := by
      rintro ⟨rfl, rfl⟩
      obtain ⟨m, c, hm, hc2, hlin, -, -, hmc⟩ := quotient_data ht hw (by omega)
      have hdiv : ∀ m : ℕ, m ∣ 25 → m = 1 ∨ m = 5 ∨ m = 25 := by
        intro m hm
        have := Nat.le_of_dvd (by omega) hm
        interval_cases m <;> omega
      have hm25 : m = 25 := by
        rw [← hcard, h25] at hm
        rcases hdiv m hm with h | h | h <;> omega
      have := hmc (by omega)
      have hA3 : A.card = 3 := by omega
      by_cases hcyc : IsAddCyclic G
      · exact no_triple_cyclic h25 hcyc (by omega) (by omega) triples_25 hA3 ht hw
      · have := triple_exponent_five (fun x => ?_) hA3 ht
        · omega
        · have hx := addOrderOf_dvd_natCard x
          rw [h25] at hx
          rcases hdiv _ hx with h | h | h
          · rw [AddMonoid.addOrderOf_eq_one_iff.1 h, nsmul_zero]
          · rw [← h]; exact addOrderOf_nsmul_eq_zero x
          · exact absurd (isAddCyclic_of_addOrderOf_eq_card x (h.trans h25.symm)) hcyc
    rw [h25]
    refine (Nat.mul_le_mul_left t hD).trans_lt ?_
    rcases (show h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ 5 ≤ h by omega) with
      rfl | rfl | rfl | rfl | h5 <;> omega
  · exact beats_D hn h17 h25 h t h1 (by omega) b2

/-- A set of finite strong order in a nontrivial group has at least two elements. -/
theorem two_le_card [Finite G] (hn : 2 ≤ Nat.card G) {A : Finset G} {t : ℕ}
    (ht : IsStrongOrder A t) : 2 ≤ A.card := by
  have h0 := card_pos.2 (nonempty_of_strong ht)
  by_contra hlt
  obtain ⟨a, rfl⟩ := card_eq_one.1 (show A.card = 1 by omega)
  have h1 := pair_generates (a := a) (b := a) (t := t) (by rwa [pair_eq_singleton])
  have h2 : Nat.card (⊤ : AddSubgroup G) = 1 := by
    rw [← h1, sub_self, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.card_bot]
  rw [AddSubgroup.card_top] at h2
  omega

theorem ratio_mul_le [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    t * D (Nat.card G) ≤ (Nat.card G - 1) * h ∧
      (t * D (Nat.card G) = (Nat.card G - 1) * h ↔
        (∃ a b : G, a ≠ b ∧ A = {a, b} ∧ AddSubgroup.zmultiples (b - a) = ⊤) ∧
          h = D (Nat.card G)) := by
  rcases Nat.eq_or_lt_of_le (two_le_card (by omega) ht) with hc | hc
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc.symm
    have hgen := pair_generates ht
    obtain ⟨hs, hD⟩ := pair_orders rfl (by omega) hgen
    obtain rfl := strongOrder_unique ht hs
    refine ⟨Nat.mul_le_mul_left _ (hD h hw), fun he => ⟨⟨a, b, hab, rfl, hgen⟩, ?_⟩, ?_⟩
    · exact (Nat.eq_of_mul_eq_mul_left (by omega) he).symm
    · rintro ⟨-, he⟩; rw [he]
  · have hlt := large_lt hc hn ht hw
    refine ⟨hlt.le, fun he => absurd he hlt.ne, ?_⟩
    rintro ⟨⟨a, b, hab, rfl, -⟩, -⟩
    rw [card_pair hab] at hc
    omega

theorem div_facts [Finite G] (hn : 2 ≤ Nat.card G) {A : Finset G} {h : ℕ}
    (hw : IsWeakOrder A h) : (0 : ℝ) < h ∧ (0 : ℝ) < D (Nat.card G) ∧
      ((Nat.card G - 1 : ℕ) : ℝ) = (Nat.card G : ℝ) - 1 := by
  have := Fintype.ofFinite G
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast weakOrder_pos' hw (by rwa [← Nat.card_eq_fintype_card])
  · exact_mod_cast D_pos hn
  · rw [Nat.cast_sub (by omega), Nat.cast_one]

/-- **The ratio bound.** In every finite abelian group `G` of order `n ≥ 10`, every set with strong
order `t` and weak order `h` satisfies `t / h ≤ (n - 1) / D n`. -/
theorem ratio_le [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    (t : ℝ) / h ≤ ((Nat.card G : ℝ) - 1) / D (Nat.card G) := by
  obtain ⟨h1, h2, h3⟩ := div_facts (by omega) hw
  rw [div_le_div_iff₀ h1 h2, ← h3]
  exact_mod_cast (ratio_mul_le hn ht hw).1

/-- **The equality case.** For `n ≥ 10` equality holds in `ratio_le` exactly when `A` has two
elements whose difference generates `G` and its weak order is `D n`. -/
theorem ratio_eq_iff [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    (t : ℝ) / h = ((Nat.card G : ℝ) - 1) / D (Nat.card G) ↔
      (∃ a b : G, a ≠ b ∧ A = {a, b} ∧ AddSubgroup.zmultiples (b - a) = ⊤) ∧
        h = D (Nat.card G) := by
  obtain ⟨h1, h2, h3⟩ := div_facts (by omega) hw
  rw [← (ratio_mul_le hn ht hw).2, div_eq_div_iff h1.ne' h2.ne', ← h3]
  exact_mod_cast Iff.rfl

variable (G) in
/-- In a finite group the supremum `g G` is a maximum. -/
theorem g_mem_ratioSet [Finite G] : g G ∈ ratioSet G := by
  have := Fintype.ofFinite G
  have ht : IsStrongOrder (univ : Finset G) 1 :=
    ⟨by omega, fun x => by rw [kfold_one]; exact mem_univ x, fun s h1 h2 => by omega⟩
  obtain ⟨h, hw⟩ := exists_weakOrder_of_strong ht
  exact Set.Nonempty.csSup_mem ⟨_, univ, 1, h, ht, hw, rfl⟩ ratioSet_finite

theorem le_g_of_orders [Finite G] {A : Finset G} {t h : ℕ} (ht : IsStrongOrder A t)
    (hw : IsWeakOrder A h) : (t : ℝ) / h ≤ g G := by
  have := Fintype.ofFinite G
  exact le_csSup ratioSet_finite.bddAbove ⟨A, t, h, ht, hw, rfl⟩

/-- The best consecutive pair has ratio `(n - 1) / D n`. -/
theorem pair_ratio_le_g {n : ℕ} (hn : 2 ≤ n) : ((n : ℝ) - 1) / D n ≤ g (ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha⟩ := D_attained hn
  have := le_g_of_orders (consec_strong a hn) ha
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at this

/-- **The exact maximum.** `g (ℤ/nℤ) = (n - 1) / D n` for every `n ≥ 10`. -/
theorem g_eq {n : ℕ} (hn : 10 ≤ n) : g (ZMod n) = ((n : ℝ) - 1) / D n := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (pair_ratio_le_g (by omega))
  obtain ⟨A, t, h, ht, hw, he⟩ := g_mem_ratioSet (ZMod n)
  rw [he]
  simpa [Nat.card_zmod] using ratio_le (by rwa [Nat.card_zmod]) ht hw

/-- **Noncyclic groups.** For `n ≥ 10` every noncyclic abelian group of order `n` has a strictly
smaller maximum than `ℤ/nℤ`. -/
theorem g_lt_of_not_isAddCyclic [Finite G] {n : ℕ} (hcard : Nat.card G = n) (hn : 10 ≤ n)
    (hG : ¬ IsAddCyclic G) : g G < g (ZMod n) := by
  subst hcard
  obtain ⟨A, t, h, ht, hw, he⟩ := g_mem_ratioSet G
  rw [g_eq hn, he]
  refine lt_of_le_of_ne (ratio_le hn ht hw) fun heq => hG ?_
  obtain ⟨⟨a, b, -, -, hgen⟩, -⟩ := (ratio_eq_iff hn ht hw).1 heq
  exact ⟨b - a, fun x => (AddSubgroup.eq_top_iff' _).1 hgen x⟩

/-! ## Orders two to nine -/

/-- In a group of order at least three the nonzero elements have strong order two and weak order
one. -/
theorem two_le_g [Finite G] (hn : 3 ≤ Nat.card G) : 2 ≤ g G := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hn
  have hw : IsWeakOrder ((univ : Finset G).erase 0) 1 := by
    refine ⟨fun x => ?_, fun s hs => ?_⟩
    · rw [mem_upTo]
      by_cases hx : x = 0
      · exact ⟨0, by omega, by rw [hx, kfold_zero]; exact mem_singleton_self _⟩
      · exact ⟨1, le_rfl, by rw [kfold_one]; exact mem_erase.2 ⟨hx, mem_univ x⟩⟩
    · obtain rfl : s = 0 := by omega
      by_contra hall
      push Not at hall
      have := weakOrder_pos' (A := (univ : Finset G).erase 0) (h := 0)
        ⟨hall, fun s hs => by omega⟩ (by omega)
      omega
  have ht : IsStrongOrder ((univ : Finset G).erase 0) 2 := by
    refine ⟨by omega, fun x => ?_, fun s h1 h2 => ?_⟩
    · obtain ⟨y, hy⟩ : ∃ y, y ∉ ({0, x} : Finset G) := by
        by_contra hall
        push Not at hall
        have := card_le_card (fun y _ => hall y : (univ : Finset G) ⊆ {0, x})
        have := card_le_two (a := (0 : G)) (b := x)
        rw [card_univ] at *
        omega
      simp only [mem_insert, mem_singleton, not_or] at hy
      rw [kfold_succ, kfold_one]
      exact mem_add.2 ⟨y, mem_erase.2 ⟨hy.1, mem_univ _⟩, x - y,
        mem_erase.2 ⟨sub_ne_zero.2 (Ne.symm hy.2), mem_univ _⟩, add_sub_cancel _ _⟩
    · obtain rfl : s = 1 := by omega
      exact ⟨0, by rw [kfold_one]; exact notMem_erase _ _⟩
  simpa using le_g_of_orders ht hw

/-- **Small orders.** `g (ℤ/nℤ) = max 2 ((n - 1) / D n)` for `3 ≤ n ≤ 9`. -/
theorem g_small {n : ℕ} (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    g (ZMod n) = max 2 (((n : ℝ) - 1) / D n) := by
  have : NeZero n := ⟨by omega⟩
  have hcard := Nat.card_zmod n
  refine le_antisymm ?_ (max_le (two_le_g (by omega)) (pair_ratio_le_g (by omega)))
  obtain ⟨A, t, h, ht, hw, he⟩ := g_mem_ratioSet (ZMod n)
  have hf := div_facts (by omega) hw
  rw [hcard] at hf
  obtain ⟨f1, f2, f3⟩ := hf
  rw [he]
  rcases Nat.eq_or_lt_of_le (two_le_card (by omega) ht) with hc | hc
  · apply le_max_of_le_right
    obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 hc.symm
    obtain ⟨hs, hD⟩ := pair_orders hcard (by omega) (pair_generates ht)
    rw [strongOrder_unique ht hs, ← f3, div_le_div_iff₀ f1 f2]
    exact_mod_cast Nat.mul_le_mul_left _ (hD h hw)
  · apply le_max_of_le_left
    obtain ⟨b1, b2⟩ := large_set_bound hc ht hw
    rw [ZMod.card] at b1
    have h1 : 1 ≤ h := weakOrder_pos hw (by omega)
    have : t ≤ 2 * h := by
      rcases Nat.eq_or_lt_of_le h1 with rfl | h2 <;> omega
    rw [div_le_iff₀ f1]
    exact_mod_cast this

/-- `g (ℤ/2ℤ) = 1`. -/
theorem g_two : g (ZMod 2) = 1 := by
  have hcard := Nat.card_zmod 2
  obtain ⟨A, t, h, ht, hw, he⟩ := g_mem_ratioSet (ZMod 2)
  have hA := two_le_card (by omega) ht
  have hu : A = univ := eq_univ_of_card _ (by
    have := card_le_univ A
    rw [ZMod.card] at *
    omega)
  subst hu
  have ht1 : IsStrongOrder (univ : Finset (ZMod 2)) 1 :=
    ⟨by omega, fun x => by rw [kfold_one]; exact mem_univ x, fun s h1 h2 => by omega⟩
  have h1 : 1 ≤ h := weakOrder_pos hw (by omega)
  have h2 : h ≤ 1 := weakOrder_le hw fun x => kfold_subset_upTo le_rfl (ht1.2.1 x)
  rw [he, strongOrder_unique ht ht1, le_antisymm h2 h1]
  simp

end Main

/-! ## The asymptotic without a hypothesis -/

/-- The hypothesis of `LeQiuOrderRatio` follows from `PlagneExactOrder.kneser_general`. -/
theorem kneserHypothesis_holds : LeQiuOrderRatio.KneserHypothesis := by
  intro n _ A B hA hB
  have hs : ∀ E : Finset (ZMod n), E.Nonempty →
      LeQiuOrderRatio.stab E = PlagneExactOrder.stabG E := by
    intro E hE
    ext g
    rw [PlagneExactOrder.mem_stabG hE]
    constructor
    · intro hg x hx
      rw [add_comm]; exact add_mem_of_stab hg hx
    · intro hg
      rw [mem_stab]
      refine eq_of_subset_of_card_le (fun x hx => ?_) (card_add_singleton _ _).ge
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
      rw [mem_singleton] at hz
      rw [hz, add_comm]; exact hg y hy
  rw [hs _ (hA.add hB)]
  exact PlagneExactOrder.kneser_general _ (ZMod n) A B hA hB rfl

/-- **The asymptotic with an explicit constant.** -/
theorem g_asymptotic (n : ℕ) (hn : 100000 ≤ n) :
    |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ 7 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
  LeQiuOrderRatio.g_asymptotic kneserHypothesis_holds n hn

/-- **The asymptotic**: `g (ℤ/nℤ) = √(n/3) + O(n^{1/4})`. -/
theorem g_isBigO :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4) :=
  LeQiuOrderRatio.g_isBigO kneserHypothesis_holds

end LeQiuExactRatio
