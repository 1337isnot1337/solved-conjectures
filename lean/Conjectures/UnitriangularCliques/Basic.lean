import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Pairwise noncommuting sets and strictly upper triangular matrices

This file contains the notion of a largest pairwise noncommuting subset, a lemma which computes it
from blocks of equal size, and entry formulas for powers of strictly upper triangular matrices.
-/

namespace UnitriangularCliques

open Finset

/-! ### Largest pairwise noncommuting subsets -/

/-- The elements of `s` are pairwise noncommuting. -/
def Noncomm {G : Type*} [Mul G] (s : Set G) : Prop :=
  s.Pairwise fun a b => ¬ Commute a b

/-- The largest size of a finite pairwise noncommuting subset of `S`. -/
noncomputable def ncMax {G : Type*} [Mul G] (S : Set G) : ℕ :=
  sSup {m | ∃ I : Finset G, (I : Set G) ⊆ S ∧ Noncomm (I : Set G) ∧ I.card = m}

/-- The number `m` is attained, and is an upper bound. -/
def IsNcMax {G : Type*} [Mul G] (S : Set G) (m : ℕ) : Prop :=
  (∀ I : Finset G, (I : Set G) ⊆ S → Noncomm (I : Set G) → I.card ≤ m) ∧
    ∃ I : Finset G, (I : Set G) ⊆ S ∧ Noncomm (I : Set G) ∧ I.card = m

section ncMax

variable {G : Type*} [Mul G]

theorem Noncomm.mono {s t : Set G} (h : Noncomm t) (hs : s ⊆ t) : Noncomm s :=
  Set.Pairwise.mono hs h

theorem noncomm_empty : Noncomm (∅ : Set G) := Set.pairwise_empty _

theorem IsNcMax.ncMax_eq {S : Set G} {m : ℕ} (h : IsNcMax S m) : ncMax S = m := by
  apply le_antisymm
  · refine csSup_le ⟨m, h.2⟩ ?_
    rintro _ ⟨I, hI, hn, rfl⟩
    exact h.1 I hI hn
  · refine le_csSup ⟨m, ?_⟩ h.2
    rintro _ ⟨I, hI, hn, rfl⟩
    exact h.1 I hI hn

theorem isNcMax_ncMax [Finite G] (S : Set G) : IsNcMax S (ncMax S) := by
  classical
  have := Fintype.ofFinite G
  have hb : BddAbove {m | ∃ I : Finset G, (I : Set G) ⊆ S ∧ Noncomm (I : Set G) ∧ I.card = m} := by
    refine ⟨Fintype.card G, ?_⟩
    rintro _ ⟨I, -, -, rfl⟩
    exact card_le_univ I
  refine ⟨fun I hI hn => le_csSup hb ⟨I, hI, hn, rfl⟩, ?_⟩
  have hne : {m | ∃ I : Finset G, (I : Set G) ⊆ S ∧ Noncomm (I : Set G) ∧ I.card = m}.Nonempty :=
    ⟨0, ∅, by simp, by simpa using noncomm_empty, rfl⟩
  exact Nat.sSup_mem hne hb

theorem ncMax_mono [Finite G] {S T : Set G} (h : S ⊆ T) : ncMax S ≤ ncMax T := by
  obtain ⟨I, hI, hn, hc⟩ := (isNcMax_ncMax S).2
  exact hc ▸ (isNcMax_ncMax T).1 I (hI.trans h) hn

theorem ncMax_union_le [Finite G] (S T : Set G) : ncMax (S ∪ T) ≤ ncMax S + ncMax T := by
  classical
  obtain ⟨I, hI, hn, hc⟩ := (isNcMax_ncMax (S ∪ T)).2
  rw [← hc, ← card_filter_add_card_filter_not (s := I) (· ∈ S)]
  refine Nat.add_le_add ((isNcMax_ncMax S).1 _ ?_ (hn.mono ?_))
    ((isNcMax_ncMax T).1 _ ?_ (hn.mono ?_))
  · intro x hx; exact (mem_filter.1 (mem_coe.1 hx)).2
  · intro x hx; exact (mem_filter.1 (mem_coe.1 hx)).1
  · intro x hx
    have := mem_filter.1 (mem_coe.1 hx)
    exact (hI this.1).resolve_left this.2
  · intro x hx; exact (mem_filter.1 (mem_coe.1 hx)).1

/-- If no element of `S` commutes with an element of `T`, the maxima add up. -/
theorem ncMax_union_eq [Finite G] {S T : Set G} (hd : Disjoint S T)
    (h : ∀ x ∈ S, ∀ y ∈ T, ¬ Commute x y) : ncMax (S ∪ T) = ncMax S + ncMax T := by
  classical
  refine le_antisymm (ncMax_union_le S T) ?_
  obtain ⟨I, hI, hIn, hIc⟩ := (isNcMax_ncMax S).2
  obtain ⟨J, hJ, hJn, hJc⟩ := (isNcMax_ncMax T).2
  have hIJ : Disjoint I J := by
    rw [← disjoint_coe]; exact hd.mono hI hJ
  rw [← hIc, ← hJc, ← card_union_of_disjoint hIJ]
  refine (isNcMax_ncMax _).1 _ ?_ ?_
  · rw [coe_union]; exact Set.union_subset_union hI hJ
  · rw [coe_union]
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hIn hx hy hxy
    · exact h x (hI hx) y (hJ hy)
    · exact fun hc => h y (hI hy) x (hJ hx) hc.symm
    · exact hJn hx hy hxy

/-- Transport of `ncMax` along an injective map which preserves and reflects commutation. -/
theorem ncMax_image {H : Type*} [Mul H] (f : G → H) (hf : Function.Injective f)
    (hc : ∀ x y, Commute (f x) (f y) ↔ Commute x y) (S : Set G) :
    ncMax (f '' S) = ncMax S := by
  classical
  unfold ncMax
  congr 1
  ext m
  constructor
  · rintro ⟨I, hI, hn, rfl⟩
    obtain ⟨J, hJ, rfl⟩ := Finset.subset_set_image_iff.1 hI
    refine ⟨J, hJ, ?_, (card_image_of_injective _ hf).symm⟩
    intro x hx y hy hxy h
    exact hn (by simpa using ⟨x, hx, rfl⟩) (by simpa using ⟨y, hy, rfl⟩) (hf.ne hxy) ((hc x y).2 h)
  · rintro ⟨I, hI, hn, rfl⟩
    refine ⟨I.image f, by simpa using Set.image_mono hI, ?_, card_image_of_injective _ hf⟩
    rw [coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy h
    exact hn hx hy (fun e => hxy (e ▸ rfl)) ((hc x y).1 h)

/-- Let an equivalence relation on `S` contain the commutation relation. If all its classes have
`s` elements and largest noncommuting sets of size `a`, then `S` has a largest noncommuting set
of size `a * |S| / s`. -/
theorem isNcMax_blocks [Finite G] (S : Finset G) (r : G → G → Prop) (s a : ℕ)
    (hrefl : ∀ x ∈ S, r x x) (hsymm : ∀ x ∈ S, ∀ y ∈ S, r x y → r y x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, Commute x y → r x y)
    (hcard : ∀ x ∈ S, {y | y ∈ S ∧ r x y}.ncard = s)
    (hmax : ∀ x ∈ S, IsNcMax {y | y ∈ S ∧ r x y} a) :
    ncMax (S : Set G) * s = a * S.card := by
  classical
  let cl : G → Finset G := fun x => S.filter (r x)
  have hclset : ∀ x, ((cl x : Finset G) : Set G) = {y | y ∈ S ∧ r x y} := by
    intro x; ext y; simp [cl]
  have hcl : ∀ x ∈ S, ∀ y ∈ S, cl x = cl y ↔ r x y := by
    intro x hx y hy
    constructor
    · intro h
      have : y ∈ cl x := h ▸ mem_filter.2 ⟨hy, hrefl y hy⟩
      exact (mem_filter.1 this).2
    · intro h
      ext z
      simp only [cl, mem_filter, and_congr_right_iff]
      exact fun hz => ⟨fun h' => htrans y hy x hx z hz (hsymm x hx y hy h) h',
        fun h' => htrans x hx y hy z hz h h'⟩
  let Q := S.image cl
  have hS : S.card = Q.card * s := by
    rw [card_eq_sum_card_fiberwise (f := cl) (t := Q) (fun x hx => mem_image_of_mem _ hx)]
    refine sum_const_nat ?_
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    rw [← hcard x hx, ← hclset, Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [mem_filter, cl, and_congr_right_iff]
    exact fun hy => ⟨fun h => (hcl x hx y hy).1 h.symm, fun h => ((hcl x hx y hy).2 h).symm⟩
  have hmain : IsNcMax (S : Set G) (a * Q.card) := by
    constructor
    · intro I hI hn
      refine (?_ : I.card ≤ a * (S.image cl).card)
      refine (card_le_mul_card_image_of_maps_to (f := cl) (t := S.image cl)
        (fun x hx => mem_image_of_mem _ (hI hx)) a ?_)
      intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
      refine (hmax x hx).1 _ ?_ (hn.mono ?_)
      · intro y hy
        obtain ⟨hy, h⟩ := mem_filter.1 (mem_coe.1 hy)
        exact ⟨hI hy, (hcl x hx y (hI hy)).1 h.symm⟩
      · intro y hy; exact (mem_filter.1 (mem_coe.1 hy)).1
    · have hex : ∀ c ∈ Q, ∃ I : Finset G, I ⊆ c ∧ Noncomm (I : Set G) ∧ I.card = a := by
        intro c hc
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
        obtain ⟨I, hI, h⟩ := (hmax x hx).2
        exact ⟨I, by rw [← coe_subset, hclset]; exact hI, h⟩
      choose! J hJs hJn hJc using hex
      have hJS : ∀ c ∈ Q, ∀ y ∈ J c, y ∈ S ∧ cl y = c := by
        intro c hc y hy
        have h1 := hJs c hc hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
        obtain ⟨hyS, h⟩ := mem_filter.1 h1
        exact ⟨hyS, ((hcl x hx y hyS).2 h).symm⟩
      refine ⟨Q.biUnion J, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨c, hc, hy⟩ := mem_biUnion.1 (mem_coe.1 hy)
        exact (hJS c hc y hy).1
      · intro y hy z hz hyz h
        obtain ⟨c, hc, hy⟩ := mem_biUnion.1 (mem_coe.1 hy)
        obtain ⟨d, hd, hz⟩ := mem_biUnion.1 (mem_coe.1 hz)
        have h1 := hJS c hc y hy
        have h2 := hJS d hd z hz
        have : c = d := by
          rw [← h1.2, ← h2.2, hcl y h1.1 z h2.1]
          exact hcomm y h1.1 z h2.1 h
        subst this
        exact hJn c hc hy hz hyz h
      · rw [card_biUnion]
        · rw [sum_const_nat (fun c hc => hJc c hc), mul_comm]
        · intro c hc d hd hcd
          rw [Function.onFun, disjoint_left]
          intro y hy hy'
          exact hcd ((hJS c hc y hy).2.symm.trans (hJS d hd y hy').2)
  rw [hmain.ncMax_eq, hS]
  ring

end ncMax

/-! ### Strictly upper triangular matrices -/

variable {F : Type*} [Field F] {n : ℕ}

/-- The matrix vanishes on and below the diagonal. -/
def StrictUpper (X : Matrix (Fin n) (Fin n) F) : Prop := ∀ i j, j ≤ i → X i j = 0

namespace StrictUpper

variable {X Y : Matrix (Fin n) (Fin n) F}

theorem zero : StrictUpper (0 : Matrix (Fin n) (Fin n) F) := fun _ _ _ => rfl

theorem add (hX : StrictUpper X) (hY : StrictUpper Y) : StrictUpper (X + Y) := by
  intro i j h; simp [hX i j h, hY i j h]

theorem neg (hX : StrictUpper X) : StrictUpper (-X) := by
  intro i j h; simp [hX i j h]

theorem sub (hX : StrictUpper X) (hY : StrictUpper Y) : StrictUpper (X - Y) := by
  intro i j h; simp [hX i j h, hY i j h]

theorem smul (c : F) (hX : StrictUpper X) : StrictUpper (c • X) := by
  intro i j h; simp [hX i j h]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) F)
    (h : ∀ i ∈ s, StrictUpper (f i)) : StrictUpper (∑ i ∈ s, f i) := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact sum_eq_zero fun t ht => h t ht i j hij

theorem mul (hX : StrictUpper X) (hY : StrictUpper Y) : StrictUpper (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun m _ => ?_
  rcases le_or_gt m i with hm | hm
  · rw [hX i m hm, zero_mul]
  · rw [hY m j (h.trans hm.le), mul_zero]

theorem pow (hX : StrictUpper X) {r : ℕ} (hr : r ≠ 0) : StrictUpper (X ^ r) := by
  induction r with
  | zero => exact absurd rfl hr
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | h
    · simpa using hX
    · rw [pow_succ]; exact (ih h).mul hX

end StrictUpper

/-- Entries indexed by natural numbers, extended by zero. -/
def ent (X : Matrix (Fin n) (Fin n) F) (i j : ℕ) : F :=
  if h : i < n ∧ j < n then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem ent_val (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) : ent X i j = X i j := by
  simp [ent]

theorem ent_of_lt (X : Matrix (Fin n) (Fin n) F) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ent X i j = X ⟨i, hi⟩ ⟨j, hj⟩ := by simp [ent, hi, hj]

theorem ent_mul (X Y : Matrix (Fin n) (Fin n) F) (i j : ℕ) :
    ent (X * Y) i j = ∑ m ∈ range n, ent X i m * ent Y m j := by
  by_cases h : i < n ∧ j < n
  · rw [ent_of_lt _ h.1 h.2, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range
      (fun m => ent X i m * ent Y m j) n]
    refine sum_congr rfl fun m _ => ?_
    simp [ent, h.1, h.2]
  · have h1 : ent (X * Y) i j = 0 := by simp [ent, h]
    rw [h1]
    refine (sum_eq_zero fun m _ => ?_).symm
    by_cases hi : i < n
    · have hj : ¬ j < n := fun hj => h ⟨hi, hj⟩
      simp [ent, hj]
    · simp [ent, hi]

theorem ent_strict {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X) {i j : ℕ} (h : j ≤ i) :
    ent X i j = 0 := by
  unfold ent
  split_ifs with h'
  · exact hX _ _ h
  · rfl

/-- Each factor of a strictly upper triangular product raises the index by at least one. -/
theorem ent_pow_eq_zero {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X) (r : ℕ) {i j : ℕ}
    (h : j < i + r) : ent (X ^ r) i j = 0 := by
  induction r generalizing j with
  | zero =>
    unfold ent
    split_ifs with h'
    · rw [pow_zero, Matrix.one_apply_ne]
      intro e
      have := congrArg Fin.val e
      simp at this; omega
    · rfl
  | succ r ih =>
    rw [pow_succ, ent_mul]
    refine sum_eq_zero fun m _ => ?_
    rcases lt_or_ge m (i + r) with hm | hm
    · rw [ih hm, zero_mul]
    · rw [ent_strict hX (by omega), mul_zero]

theorem pow_eq_zero_of_le {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X) {r : ℕ}
    (hr : n ≤ r) : X ^ r = 0 := by
  refine Matrix.ext fun i j => (ent_val (X ^ r) i j).symm.trans ?_
  rw [ent_pow_eq_zero hX r (by omega)]
  rfl

/-- The first possibly nonzero diagonal of a power. -/
theorem ent_pow_diag {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X) (r : ℕ) {i : ℕ}
    (h : i + r < n) :
    ent (X ^ r) i (i + r) = ∏ l ∈ range r, ent X (i + l) (i + l + 1) := by
  induction r with
  | zero =>
    rw [add_zero] at h ⊢
    rw [ent_of_lt _ h h]; simp
  | succ r ih =>
    rw [pow_succ, ent_mul, prod_range_succ, ← ih (by omega),
      sum_eq_single_of_mem (i + r) (mem_range.2 (by omega))]
    · rw [add_assoc]
    · intro m _ hm
      rcases lt_or_ge m (i + r) with h1 | h1
      · rw [ent_pow_eq_zero hX r h1, zero_mul]
      · rw [ent_strict hX (by omega), mul_zero]

/-- The next diagonal of a power: exactly one step has length two. -/
theorem ent_pow_diag_succ {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X) (r : ℕ) {i : ℕ}
    (h : i + r + 1 < n) :
    ent (X ^ r) i (i + r + 1) = ∑ t ∈ range r, ent X (i + t) (i + t + 2) *
      ((∏ l ∈ range t, ent X (i + l) (i + l + 1)) *
        ∏ l ∈ Ico (t + 1) r, ent X (i + l + 1) (i + l + 2)) := by
  induction r with
  | zero =>
    simp only [pow_zero, range_zero, sum_empty, add_zero]
    rw [ent_of_lt _ (by omega) (by omega), Matrix.one_apply_ne]
    intro e
    have := congrArg Fin.val e
    simp at this
  | succ r ih =>
    have hsub : ({i + r, i + r + 1} : Finset ℕ) ⊆ range n := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]; omega
    rw [pow_succ, ent_mul, ← sum_subset hsub, sum_pair (by omega), ent_pow_diag hX r (by omega),
      ih (by omega), sum_range_succ, Ico_self, prod_empty, mul_one, add_comm, sum_mul]
    · congr 1
      · refine sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        rw [prod_Ico_succ_top (by omega : t + 1 ≤ r),
          show i + (r + 1) + 1 = i + r + 2 by omega]
        ring
      · rw [mul_comm]; congr 2
    · intro m _ hm
      simp only [mem_insert, mem_singleton, not_or] at hm
      rcases lt_or_ge m (i + r) with h1 | h1
      · rw [ent_pow_eq_zero hX r h1, zero_mul]
      · rw [ent_strict hX (by omega), mul_zero]

end UnitriangularCliques
