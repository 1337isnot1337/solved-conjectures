/-
Packing trees with nested interval labellings, after
`results/gyarfas-lehel-nested-label-packing/PROOF.md`. Translated labellings of orders
`2, …, n` pack into `Kₙ` exactly when their comparison bits form a transitive tournament,
which with reflections is a parity system; a largest tree packs with smaller paths exactly
when its word alternates before its final constant run.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace NestedLabelPacking

open Finset

/-- A nested profile: `a i d` is the smaller end of the edge of difference `d` in the
labelled tree of order `i`. The longest edge starts at `0`, and each shorter interval is
obtained by removing one end. -/
structure Profile (n : ℕ) (a : ℕ → ℕ → ℕ) : Prop where
  top : ∀ i, 2 ≤ i → i ≤ n → a i (i - 1) = 0
  step : ∀ i d, i ≤ n → 1 ≤ d → d + 1 < i → a i d = a i (d + 1) ∨ a i d = a i (d + 1) + 1

/-- The comparison bit of rows `j < i`. -/
def bit (a : ℕ → ℕ → ℕ) (i j : ℕ) : Bool := decide (a i (j - 1) = a i j + 1)

variable {n : ℕ} {a : ℕ → ℕ → ℕ}

theorem Profile.step_bit (P : Profile n a) {i j : ℕ} (hi : i ≤ n) (hj : 2 ≤ j) (hji : j < i) :
    a i (j - 1) = a i j + if bit a i j then 1 else 0 := by
  have := P.step i (j - 1) hi (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
  unfold bit
  rcases this with h | h
  · rw [decide_eq_false (by omega), h]; simp
  · rw [decide_eq_true h, h]; simp

/-- The interval of difference `d` stays inside the labels of the tree. -/
theorem Profile.le (P : Profile n a) {i d : ℕ} (hi : i ≤ n) (hd : 1 ≤ d) (hdi : d < i) :
    a i d + d ≤ i - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, d + k = i - 1 := ⟨i - 1 - d, by omega⟩
  induction k generalizing d with
  | zero =>
    rw [add_zero] at hk
    rw [hk, P.top i (by omega) hi]
    omega
  | succ k ih =>
    have := ih (d := d + 1) (by omega) (by omega) (by omega)
    rcases P.step i d hi hd (by omega) with h | h <;> omega

/-! ### The labelled trees -/

/-- The labelled tree of order `i` on the labels `0, …, i - 1`. -/
def tree (a : ℕ → ℕ → ℕ) (i : ℕ) : SimpleGraph (Fin i) :=
  SimpleGraph.fromRel fun u v => ∃ d, 1 ≤ d ∧ d < i ∧ (u : ℕ) = a i d ∧ (v : ℕ) = a i d + d

/-- Every profile row really is a tree. -/
theorem Profile.isTree (P : Profile n a) {i : ℕ} (hi : i ≤ n) (h2 : 2 ≤ i) :
    (tree a i).IsTree := by
  classical
  have : NeZero i := ⟨by omega⟩
  have edge : ∀ d (hd : 1 ≤ d) (hdi : d < i), (tree a i).Adj
      ⟨a i d, by have := P.le hi hd hdi; omega⟩
      ⟨a i d + d, by have := P.le hi hd hdi; omega⟩ := by
    intro d hd hdi
    refine ⟨fun h => ?_, Or.inl ⟨d, hd, hdi, rfl, rfl⟩⟩
    have := congrArg Fin.val h
    simp only at this
    omega
  -- the labels of the interval of difference `d` are joined to each other
  have joined : ∀ d, 1 ≤ d → d < i → ∀ u v : Fin i, a i d ≤ u → (u : ℕ) ≤ a i d + d →
      a i d ≤ v → (v : ℕ) ≤ a i d + d → (tree a i).Reachable u v := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      intro hdi u v u1 u2 v1 v2
      have e := edge 1 le_rfl hdi
      have two : ∀ w : Fin i, a i 1 ≤ w → (w : ℕ) ≤ a i 1 + 1 →
          (tree a i).Reachable ⟨a i 1, by have := P.le hi le_rfl hdi; omega⟩ w := by
        intro w w1 w2
        rcases (by omega : (w : ℕ) = a i 1 ∨ (w : ℕ) = a i 1 + 1) with h | h
        · rw [show w = ⟨a i 1, h ▸ w.2⟩ from Fin.ext h]
        · rw [show w = ⟨a i 1 + 1, h ▸ w.2⟩ from Fin.ext h]
          exact e.reachable
      exact (two u u1 u2).symm.trans (two v v1 v2)
    | succ d hd ih =>
      intro hdi u v u1 u2 v1 v2
      have hs := P.step i d hi hd hdi
      have hle := P.le hi (by omega : 1 ≤ d + 1) hdi
      have e := edge (d + 1) (by omega) hdi
      have small := ih (by omega)
      have all : ∀ w : Fin i, a i (d + 1) ≤ w → (w : ℕ) ≤ a i (d + 1) + (d + 1) →
          (tree a i).Reachable ⟨a i (d + 1), by omega⟩ w := by
        intro w w1 w2
        rcases hs with h | h
        · by_cases hw : (w : ℕ) ≤ a i (d + 1) + d
          · exact small _ _ (by simp [h]) (by simp [h]) (by omega) (by omega)
          · rw [show w = ⟨a i (d + 1) + (d + 1), by omega⟩ from Fin.ext (by simp; omega)]
            exact e.reachable
        · by_cases hw : (w : ℕ) = a i (d + 1)
          · rw [show w = ⟨a i (d + 1), by omega⟩ from Fin.ext hw]
          · refine e.reachable.trans (small _ _ (by simp; omega) (by simp; omega)
              (by omega) (by omega))
      exact (all u u1 u2).symm.trans (all v v1 v2)
  have connected : (tree a i).Connected := by
    refine ⟨fun u v => ?_⟩
    have top := P.top i h2 hi
    have u2 := u.2
    have v2 := v.2
    exact joined (i - 1) (by omega) (by omega) u v (by omega) (by omega) (by omega) (by omega)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected, ?_⟩
  let f : Fin (i - 1) → (tree a i).edgeSet := fun k =>
    ⟨s(⟨a i (k + 1), by have := P.le hi (d := k + 1) (by omega) (by omega); omega⟩,
      ⟨a i (k + 1) + (k + 1), by have := P.le hi (d := k + 1) (by omega) (by omega); omega⟩),
      edge (k + 1) (by omega) (by omega)⟩
  have bij : f.Bijective := by
    constructor
    · intro k l h
      have h := congrArg Subtype.val h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1 := congrArg Fin.val h1
        have h2 := congrArg Fin.val h2
        simp only at h1 h2
        exact Fin.ext (by omega)
      · have h1 := congrArg Fin.val h1
        have h2 := congrArg Fin.val h2
        simp only at h1 h2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨_, h⟩ := he
        rcases h with ⟨d, hd, hdi, h1, h2⟩ | ⟨d, hd, hdi, h1, h2⟩
        · refine ⟨⟨d - 1, by omega⟩, Subtype.ext (Sym2.eq_iff.2 (Or.inl ?_))⟩
          have e : d - 1 + 1 = d := by omega
          exact ⟨Fin.ext (by simp only [e]; exact h1.symm), Fin.ext (by simp only [e]; exact h2.symm)⟩
        · refine ⟨⟨d - 1, by omega⟩, Subtype.ext (Sym2.eq_iff.2 (Or.inr ?_))⟩
          have e : d - 1 + 1 = d := by omega
          exact ⟨Fin.ext (by simp only [e]; exact h1.symm), Fin.ext (by simp only [e]; exact h2.symm)⟩
  rw [← Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-! ### Packings -/

/-- Translating the tree of order `i` by `s i`, for every `2 ≤ i ≤ n`, packs the trees
into the complete graph on `0, …, n - 1`: every tree stays inside and no edge is used
twice. -/
structure Packs (n : ℕ) (a : ℕ → ℕ → ℕ) (s : ℕ → ℕ) : Prop where
  fits : ∀ i, 2 ≤ i → i ≤ n → s i + i ≤ n
  disjoint : ∀ i j d e, 2 ≤ i → i ≤ n → 2 ≤ j → j ≤ n → 1 ≤ d → d < i → 1 ≤ e → e < j →
    s(a i d + s i, a i d + s i + d) = s(a j e + s j, a j e + s j + e) → i = j ∧ d = e

/-- The tournament of the comparison bits: `Before a j i` says that row `j` is to the left
of row `i`. -/
def Before (a : ℕ → ℕ → ℕ) (j i : ℕ) : Prop :=
  if j < i then bit a i j = true else i < j ∧ bit a j i = false

/-- The tournament is transitive on the rows `2, …, n`. -/
def Transitive (n : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i j k, i ∈ Icc 2 n → j ∈ Icc 2 n → k ∈ Icc 2 n → R i j → R j k → R i k

theorem before_lt {j i : ℕ} (h : j < i) : Before a j i ↔ bit a i j = true := by
  rw [Before, ite_eq_left h]

theorem before_gt {j i : ℕ} (h : i < j) : Before a j i ↔ bit a j i = false := by
  rw [Before, ite_eq_right (by omega)]; exact and_iff_right h

theorem before_irrefl (i : ℕ) : ¬ Before a i i := by
  unfold Before
  rw [ite_eq_right (lt_irrefl _)]
  exact fun h => lt_irrefl _ h.1

theorem before_total {i j : ℕ} (h : i ≠ j) : Before a j i ↔ ¬ Before a i j := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [before_gt h, before_lt h, Bool.not_eq_true]
  · rw [before_lt h, before_gt h, Bool.not_eq_false]

/-- A function on a finite set which takes distinct values below the size of the set counts,
at each point, the points with smaller value. -/
theorem card_below {S : Finset ℕ} {f : ℕ → ℕ} (inj : Set.InjOn f S) (lt : ∀ x ∈ S, f x < #S)
    {y : ℕ} (hy : y ∈ S) : #(S.filter fun x => f x < f y) = f y := by
  have image : S.image f = range #S := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      exact mem_range.2 (lt x hx)
    · rw [card_range, card_image_of_injOn inj]
  have : (S.filter fun x => f x < f y).image f = range (f y) := by
    ext v
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨x, ⟨_, h⟩, rfl⟩; exact h
    · intro hv
      have : v ∈ S.image f := by
        rw [image, mem_range]; exact hv.trans (lt y hy)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 this
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
  rw [← card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ S))), this, card_range]

/-- In a packing the positions in each column are distinct. -/
theorem Packs.column {s : ℕ → ℕ} (Q : Packs n a s) {d i j : ℕ} (hd : 1 ≤ d)
    (hi : i ∈ Ioc d n) (hj : j ∈ Ioc d n) (e : a i d + s i = a j d + s j) : i = j := by
  rw [mem_Ioc] at hi hj
  exact (Q.disjoint i j d d (by omega) hi.2 (by omega) hj.2 hd hi.1 hd hj.1 (by rw [e])).1

theorem Packs.column_lt (P : Profile n a) {s : ℕ → ℕ} (Q : Packs n a s) {d i : ℕ} (hd : 1 ≤ d)
    (hi : i ∈ Ioc d n) : a i d + s i < #(Ioc d n) := by
  rw [mem_Ioc] at hi
  have := P.le hi.2 hd hi.1
  have := Q.fits i (by omega) hi.2
  rw [Nat.card_Ioc]
  omega

/-- A packing orders the rows as the tournament of bits does. -/
theorem Packs.before_iff (P : Profile n a) {s : ℕ → ℕ} (Q : Packs n a s) {i j : ℕ}
    (hj : 2 ≤ j) (hji : j < i) (hi : i ≤ n) : a j 1 + s j < a i 1 + s i ↔ bit a i j = true := by
  -- the order of two rows is the same in every column containing both
  have persist : ∀ d, 1 ≤ d → d ≤ j - 1 →
      (a j d + s j < a i d + s i ↔ a j (j - 1) + s j < a i (j - 1) + s i) := by
    intro d hd hdj
    obtain ⟨k, hk⟩ : ∃ k, d + k = j - 1 := ⟨j - 1 - d, by omega⟩
    induction k generalizing d with
    | zero => rw [show d = j - 1 by omega]
    | succ k ih =>
      rw [← ih (d + 1) (by omega) (by omega) (by omega)]
      have ne : ∀ e, 1 ≤ e → e < j → a j e + s j ≠ a i e + s i := by
        intro e he hej h
        have := Q.column (d := e) (i := j) (j := i) he (mem_Ioc.2 ⟨hej, by omega⟩)
          (mem_Ioc.2 ⟨by omega, hi⟩) h
        omega
      have n1 := ne d hd (by omega)
      have n2 := ne (d + 1) (by omega) (by omega)
      have h1 := P.step j d (by omega) hd (by omega)
      have h2 := P.step i d hi hd (by omega)
      omega
  rw [persist 1 le_rfl (by omega)]
  -- count the rows left of `i` in the columns `j - 1` and `j`
  have old : ∀ x ∈ Ioc j n, ∀ y ∈ Ioc j n,
      (a x (j - 1) + s x < a y (j - 1) + s y ↔ a x j + s x < a y j + s y) := by
    intro x hx y hy
    have hx' := mem_Ioc.1 hx
    have hy' := mem_Ioc.1 hy
    by_cases hxy : x = y
    · subst hxy; simp
    have n1 : a x (j - 1) + s x ≠ a y (j - 1) + s y := fun h =>
      hxy (Q.column (d := j - 1) (by omega) (mem_Ioc.2 ⟨by omega, hx'.2⟩)
        (mem_Ioc.2 ⟨by omega, hy'.2⟩) h)
    have n2 : a x j + s x ≠ a y j + s y := fun h => hxy (Q.column (d := j) (by omega) hx hy h)
    have h1 := P.step_bit (j := j) hx'.2 hj hx'.1
    have h2 := P.step_bit (j := j) hy'.2 hj hy'.1
    split_ifs at h1 h2 <;> omega
  have hiS : i ∈ Ioc j n := mem_Ioc.2 ⟨hji, hi⟩
  have hiT : i ∈ Ioc (j - 1) n := mem_Ioc.2 ⟨by omega, hi⟩
  have c1 := card_below (S := Ioc j n) (f := fun x => a x j + s x)
    (fun x hx y hy e => Q.column (by omega) hx hy e)
    (fun x hx => Q.column_lt P (by omega) hx) hiS
  have c2 := card_below (S := Ioc (j - 1) n) (f := fun x => a x (j - 1) + s x)
    (fun x hx y hy e => Q.column (by omega) hx hy e)
    (fun x hx => Q.column_lt P (by omega) hx) hiT
  have split : Ioc (j - 1) n = insert j (Ioc j n) := by
    ext x; simp only [mem_Ioc, mem_insert]; omega
  rw [split, filter_insert] at c2
  have same : ((Ioc j n).filter fun x => a x (j - 1) + s x < a i (j - 1) + s i) =
      (Ioc j n).filter fun x => a x j + s x < a i j + s i :=
    filter_congr fun x hx => old x hx i hiS
  have h := P.step_bit (j := j) hi hj hji
  split_ifs at c2 with hlt
  · rw [card_insert_of_notMem (by simp), same, c1] at c2
    refine ⟨fun _ => ?_, fun _ => hlt⟩
    by_contra hb
    rw [ite_eq_right hb] at h
    omega
  · rw [same, c1] at c2
    refine ⟨fun h' => absurd h' hlt, fun hb => ?_⟩
    rw [ite_eq_left hb] at h
    omega

/-- A packing uses every edge of the complete graph. -/
theorem Packs.covers (P : Profile n a) {s : ℕ → ℕ} (Q : Packs n a s) {v d : ℕ} (hd : 1 ≤ d)
    (hv : v + d < n) : ∃ i ∈ Ioc d n, a i d + s i = v := by
  have image : (Ioc d n).image (fun i => a i d + s i) = range #(Ioc d n) := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      exact mem_range.2 (Q.column_lt P hd hx)
    · rw [card_range, card_image_of_injOn fun x hx y hy e => Q.column hd hx hy e]
  have : v ∈ (Ioc d n).image (fun i => a i d + s i) := by
    rw [image, mem_range, Nat.card_Ioc]; omega
  exact mem_image.1 this

/-- The translation which puts the rows in the order of the tournament. -/
noncomputable def shift (n : ℕ) (a : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  open Classical in #((Ioc i n).filter fun k => Before a k i)

open Classical in
/-- Under these translations the position of row `i` in column `d` is its rank among the
rows present in that column. -/
theorem Profile.position (P : Profile n a) {i d : ℕ} (hi : i ≤ n) (hd : 1 ≤ d) (hdi : d < i) :
    a i d + shift n a i = #((Ioc d n).filter fun k => Before a k i) := by
  obtain ⟨m, hm⟩ : ∃ m, d + m = i - 1 := ⟨i - 1 - d, by omega⟩
  induction m generalizing d with
  | zero =>
    have e : Ioc d n = insert i (Ioc i n) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [show d = i - 1 by omega, P.top i (by omega) hi, zero_add,
      show Ioc (i - 1) n = insert i (Ioc i n) by rwa [show i - 1 = d by omega],
      filter_insert, ite_eq_right (before_irrefl i)]
    rfl
  | succ m ih =>
    have e : Ioc d n = insert (d + 1) (Ioc (d + 1) n) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have prev := ih (d := d + 1) (by omega) (by omega) (by omega)
    have h := P.step_bit (j := d + 1) hi (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    rw [e, filter_insert]
    split_ifs with hb
    · rw [card_insert_of_notMem (by simp), ← prev]
      rw [before_lt (by omega)] at hb
      rw [ite_eq_left hb] at h
      omega
    · rw [← prev]
      rw [before_lt (by omega)] at hb
      rw [ite_eq_right hb] at h
      omega

/-- The trees can be packed by translations exactly when the tournament of bits is
transitive. -/
theorem Profile.packs_iff (P : Profile n a) : (∃ s, Packs n a s) ↔ Transitive n (Before a) := by
  classical
  constructor
  · rintro ⟨s, Q⟩
    have order : ∀ x y, x ∈ Icc 2 n → y ∈ Icc 2 n → x ≠ y →
        (Before a x y ↔ a x 1 + s x < a y 1 + s y) := by
      intro x y hx hy hxy
      rw [mem_Icc] at hx hy
      have ne : a x 1 + s x ≠ a y 1 + s y := fun h =>
        hxy (Q.column (d := 1) le_rfl (mem_Ioc.2 ⟨by omega, hx.2⟩)
          (mem_Ioc.2 ⟨by omega, hy.2⟩) h)
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · rw [before_lt h]
        exact (Q.before_iff P hx.1 h hy.2).symm
      · have := Q.before_iff P hy.1 h hx.2
        rw [before_gt h, ← Bool.not_eq_true, ← this]
        omega
    intro i j k hi hj hk hij hjk
    have hij' : i ≠ j := fun h => before_irrefl j (h ▸ hij)
    have hjk' : j ≠ k := fun h => before_irrefl k (h ▸ hjk)
    have hik : i ≠ k := fun h => (before_total hij').1 (h ▸ hjk) hij
    rw [order i k hi hk hik]
    exact ((order i j hi hj hij').1 hij).trans ((order j k hj hk hjk').1 hjk)
  · intro T
    have mono : ∀ d x y, 1 ≤ d → x ∈ Ioc d n → y ∈ Ioc d n → Before a x y →
        a x d + shift n a x < a y d + shift n a y := by
      intro d x y hd hx hy hxy
      rw [mem_Ioc] at hx hy
      rw [P.position hx.2 hd hx.1, P.position hy.2 hd hy.1]
      have mem : ∀ z, d < z → z ≤ n → z ∈ Icc 2 n := fun z h1 h2 => mem_Icc.2 ⟨by omega, h2⟩
      refine card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
      · rw [mem_filter, mem_Ioc] at hk ⊢
        exact ⟨hk.1, T k x y (mem k hk.1.1 hk.1.2) (mem x hx.1 hx.2) (mem y hy.1 hy.2) hk.2 hxy⟩
      · have : x ∈ (Ioc d n).filter fun k => Before a k y :=
          mem_filter.2 ⟨mem_Ioc.2 hx, hxy⟩
        exact before_irrefl x (mem_filter.1 (h this)).2
    refine ⟨shift n a, fun i h2 hi => ?_, fun i j d e h2 hi h2' hj hd hdi he hej h => ?_⟩
    · have := card_filter_le (Ioc i n) (fun k => Before a k i)
      rw [Nat.card_Ioc] at this
      unfold shift
      omega
    · have key : a i d + shift n a i = a j e + shift n a j ∧ d = e := by
        rcases Sym2.eq_iff.1 h with h | h <;> omega
      obtain ⟨hp, rfl⟩ := key
      refine ⟨?_, rfl⟩
      by_contra hij
      have hiS : i ∈ Ioc d n := mem_Ioc.2 ⟨hdi, hi⟩
      have hjS : j ∈ Ioc d n := mem_Ioc.2 ⟨hej, hj⟩
      rcases em (Before a i j) with hb | hb
      · have := mono d i j hd hiS hjS hb; omega
      · have := mono d j i hd hjS hiS ((before_total hij).2 hb); omega

/-! ### Reflections -/

/-- Reflect the rows with `x i = true` about their label intervals. -/
def reflect (x : ℕ → Bool) (a : ℕ → ℕ → ℕ) (i d : ℕ) : ℕ :=
  if x i then i - 1 - d - a i d else a i d

theorem Profile.reflect (P : Profile n a) (x : ℕ → Bool) : Profile n (reflect x a) := by
  constructor
  · intro i h2 hi
    unfold NestedLabelPacking.reflect
    split_ifs
    · omega
    · exact P.top i h2 hi
  · intro i d hi hd hdi
    have h1 := P.le hi hd (by omega : d < i)
    have h2 := P.le hi (by omega : 1 ≤ d + 1) hdi
    have := P.step i d hi hd hdi
    unfold NestedLabelPacking.reflect
    split_ifs <;> omega

theorem bit_reflect (P : Profile n a) (x : ℕ → Bool) {i j : ℕ} (hi : i ≤ n) (hj : 2 ≤ j)
    (hji : j < i) : bit (reflect x a) i j = (x i ^^ bit a i j) := by
  have h := P.step_bit hi hj hji
  have h1 := P.le hi (by omega : 1 ≤ j - 1) (by omega : j - 1 < i)
  have h2 := P.le hi (by omega : 1 ≤ j) hji
  unfold bit reflect at *
  cases x i
  · simp
  · simp only [ite_true, Bool.true_xor, ← decide_not, decide_eq_decide]
    split_ifs at h with hb <;> simp only [decide_eq_true_eq] at hb <;> omega

/-- The tournament is transitive exactly when every triple of rows is. -/
theorem transitive_iff : Transitive n (Before a) ↔
    ∀ i j k, 2 ≤ j → j < k → k < i → i ≤ n → bit a i j ≠ bit a i k → bit a k j = bit a i j := by
  constructor
  · intro T i j k hj hjk hki hi hne
    have mi : i ∈ Icc 2 n := mem_Icc.2 ⟨by omega, hi⟩
    have mj : j ∈ Icc 2 n := mem_Icc.2 ⟨hj, by omega⟩
    have mk : k ∈ Icc 2 n := mem_Icc.2 ⟨by omega, by omega⟩
    cases hij : bit a i j
    · have hik : bit a i k = true := by
        rw [hij] at hne; exact Bool.eq_true_of_not_eq_false hne.symm
      by_contra hkj
      rw [Bool.not_eq_false] at hkj
      have := T j k i mj mk mi ((before_lt hjk).2 hkj) ((before_lt hki).2 hik)
      rw [before_lt (by omega : j < i), hij] at this
      exact Bool.false_ne_true this
    · have hik : bit a i k = false := by
        rw [hij] at hne; exact Bool.eq_false_of_not_eq_true hne.symm
      by_contra hkj
      rw [Bool.not_eq_true] at hkj
      have := T k j i mk mj mi ((before_gt hjk).2 hkj) ((before_lt (by omega)).2 hij)
      rw [before_lt hki, hik] at this
      exact Bool.false_ne_true this
  · intro H x y z hx hy hz hxy hyz
    rw [mem_Icc] at hx hy hz
    have nxy : x ≠ y := fun h => before_irrefl y (h ▸ hxy)
    have nyz : y ≠ z := fun h => before_irrefl z (h ▸ hyz)
    have nxz : x ≠ z := fun h => (before_total nxy).1 (h ▸ hyz) hxy
    have triple : ∀ j k i, 2 ≤ j → j < k → k < i → i ≤ n →
        (bit a i j = bit a i k ∨ bit a k j = bit a i j) := by
      intro j k i h1 h2 h3 h4
      by_cases h : bit a i j = bit a i k
      · exact Or.inl h
      · exact Or.inr (H i j k h1 h2 h3 h4 h)
    rcases Nat.lt_or_gt_of_ne nxy with h1 | h1 <;>
      rcases Nat.lt_or_gt_of_ne nyz with h2 | h2 <;>
      rcases Nat.lt_or_gt_of_ne nxz with h3 | h3 <;>
      try omega
    all_goals
      first
        | rw [before_lt h1] at hxy
        | rw [before_gt h1] at hxy
      first
        | rw [before_lt h2] at hyz
        | rw [before_gt h2] at hyz
      first
        | rw [before_lt h3]
        | rw [before_gt h3]
    · have := triple x y z (by omega) h1 h2 (by omega); revert this hxy hyz
      cases bit a z x <;> cases bit a z y <;> cases bit a y x <;> simp
    · have := triple x z y (by omega) h3 h2 (by omega); revert this hxy hyz
      cases bit a y x <;> cases bit a y z <;> cases bit a z x <;> simp
    · have := triple z x y (by omega) h3 h1 (by omega); revert this hxy hyz
      cases bit a y z <;> cases bit a y x <;> cases bit a x z <;> simp
    · have := triple y x z (by omega) h1 h3 (by omega); revert this hxy hyz
      cases bit a z y <;> cases bit a z x <;> cases bit a x y <;> simp
    · have := triple y z x (by omega) h2 h3 (by omega); revert this hxy hyz
      cases bit a x y <;> cases bit a x z <;> cases bit a z y <;> simp
    · have := triple z y x (by omega) h2 h1 (by omega); revert this hxy hyz
      cases bit a x z <;> cases bit a x y <;> cases bit a y z <;> simp

/-- The exact criterion: the trees, reflected as `x` says, can be packed by translations if
and only if `x` solves the parity equations of the triples. -/
theorem Profile.packs_reflect_iff (P : Profile n a) (x : ℕ → Bool) :
    (∃ s, Packs n (NestedLabelPacking.reflect x a) s) ↔
      ∀ i j k, 2 ≤ j → j < k → k < i → i ≤ n → bit a i j ≠ bit a i k →
        (x i ^^ x k) = (bit a i j ^^ bit a k j) := by
  rw [(P.reflect x).packs_iff, transitive_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
    forall_congr' fun hj => forall_congr' fun hjk => forall_congr' fun hki =>
    forall_congr' fun hi => ?_
  rw [bit_reflect P x hi hj (by omega), bit_reflect P x hi (by omega) hki,
    bit_reflect P x (by omega) hj hjk]
  cases x i <;> cases x k <;> cases bit a i j <;> cases bit a i k <;> cases bit a k j <;> simp

/-! ### A largest tree and smaller paths -/

/-- The parity of an index. -/
def par (j : ℕ) : Bool := decide (j % 2 = 1)

theorem par_succ (j : ℕ) : par (j + 1) = !par j := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [h, show (j + 1) % 2 = 1 by omega]; rfl
  · rw [h, show (j + 1) % 2 = 0 by omega]; rfl

/-- When every tree of order below `n` has an alternating word, as paths do, some choice of
reflections packs all the trees if and only if the word of the largest tree alternates
before its final constant run. -/
theorem Profile.paths_iff (P : Profile n a) (u : ℕ → Bool)
    (paths : ∀ i j, 2 ≤ j → j < i → i < n → bit a i j = (par j ^^ u i)) :
    (∃ x s, Packs n (NestedLabelPacking.reflect x a) s) ↔
      ∀ j k j' k', 2 ≤ j → j < k → k < n → 2 ≤ j' → j' < k' → k' < n →
        bit a n j ≠ bit a n k → bit a n j' ≠ bit a n k' →
        (bit a n j ^^ par j) = (bit a n j' ^^ par j') := by
  simp only [P.packs_reflect_iff]
  constructor
  · rintro ⟨x, hx⟩
    -- all the path rows from `3` on have the same phase
    have phase : ∀ k i, 3 ≤ k → k < i → i < n → (x i ^^ u i) = (x k ^^ u k) := by
      intro k i hk hki hi
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e1 := paths i j (by omega) (by omega) hi
      have e2 := paths i (j + 1) (by omega) hki hi
      have e3 := paths (j + 1) j (by omega) (by omega) (by omega)
      have := hx i j (j + 1) (by omega) (by omega) hki (by omega)
        (by rw [e1, e2, par_succ]; cases par j <;> cases u i <;> simp)
      rw [e1, e3] at this
      revert this
      cases x i <;> cases x (j + 1) <;> cases u i <;> cases u (j + 1) <;> cases par j <;> simp
    have same : ∀ k k', 3 ≤ k → k < n → 3 ≤ k' → k' < n → (x k ^^ u k) = (x k' ^^ u k') := by
      intro k k' h1 h2 h3 h4
      rcases lt_trichotomy k k' with h | rfl | h
      · exact (phase k k' h1 h h4).symm
      · rfl
      · exact phase k' k h3 h h2
    have value : ∀ j k, 2 ≤ j → j < k → k < n → bit a n j ≠ bit a n k →
        (x n ^^ (x k ^^ u k)) = (bit a n j ^^ par j) := by
      intro j k hj hjk hk hne
      have := hx n j k hj hjk hk le_rfl hne
      rw [paths k j hj hjk hk] at this
      revert this
      cases x n <;> cases x k <;> cases u k <;> cases par j <;> cases bit a n j <;> simp
    intro j k j' k' hj hjk hk hj' hjk' hk' hne hne'
    rw [← value j k hj hjk hk hne, ← value j' k' hj' hjk' hk' hne',
      same k k' (by omega) hk (by omega) hk']
  · intro H
    obtain ⟨c, hc⟩ : ∃ c, ∀ j k, 2 ≤ j → j < k → k < n → bit a n j ≠ bit a n k →
        (bit a n j ^^ par j) = c := by
      by_cases h : ∃ j k, 2 ≤ j ∧ j < k ∧ k < n ∧ bit a n j ≠ bit a n k
      · obtain ⟨j₀, k₀, h1, h2, h3, h4⟩ := h
        exact ⟨_, fun j k hj hjk hk hne => H j k j₀ k₀ hj hjk hk h1 h2 h3 hne h4⟩
      · exact ⟨false, fun j k hj hjk hk hne => absurd ⟨j, k, hj, hjk, hk, hne⟩ h⟩
    refine ⟨fun i => if i = n then c else u i, fun i j k hj hjk hki hi hne => ?_⟩
    have hkn : k ≠ n := by omega
    simp only [ite_eq_right hkn]
    by_cases hin : i = n
    · subst hin
      rw [ite_eq_left rfl, ← hc j k hj hjk hki hne, paths k j hj hjk hki]
      cases bit a i j <;> cases par j <;> cases u k <;> rfl
    · rw [ite_eq_right hin, paths i j hj (by omega) (by omega), paths k j hj hjk (by omega)]
      cases u i <;> cases u k <;> cases par j <;> rfl

/-- The limit of the method: these two words admit no reflections and translations, for any
number of trees. -/
theorem Profile.obstruction (P : Profile n a) (hn : 5 ≤ n)
    (h42 : bit a 4 2 = false) (h43 : bit a 4 3 = true) (h52 : bit a 5 2 = false)
    (h53 : bit a 5 3 = false) (h54 : bit a 5 4 = true) :
    ¬ ∃ x s, Packs n (NestedLabelPacking.reflect x a) s := by
  rintro ⟨x, hx⟩
  rw [P.packs_reflect_iff] at hx
  have e1 := hx 5 2 4 le_rfl (by omega) (by omega) hn (by rw [h52, h54]; decide)
  have e2 := hx 5 3 4 (by omega) (by omega) (by omega) hn (by rw [h53, h54]; decide)
  rw [h52, h42] at e1
  rw [h53, h43, e1] at e2
  exact Bool.false_ne_true e2

end NestedLabelPacking
