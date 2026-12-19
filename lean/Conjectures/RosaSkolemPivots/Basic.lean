import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Skolem pivots and Rosa's triangular cacti

Formalization of parts of `results/rosa-skolem-pivots/`.

* Triangular cacti of order `n` are presented by attachment: triangle `k`
  (for `k < n`) has vertices `par k`, `2k+1`, `2k+2`, where `par k ≤ 2k`
  is an already existing vertex.  Every triangular cactus arises this way.
* Skolem sequences (ordinary or hooked) are given by their left positions
  `a i`, the right position of index `i` being `a i + i`.
* A pivot labelling uses, for every triangle, a distinct index `i` and one of
  the two base triples of Dyer–Payne–Shalaby–Wicks or its pivot (the
  translate by `i`).
-/

namespace RosaSkolemPivots

open Finset

/-! ## Skolem sequences -/

/-- Allowed positions of an ordinary (`1..2n`) or hooked (`1..2n-1, 2n+1`)
Skolem sequence of order `n`. -/
def Allowed (n : ℕ) (hooked : Bool) (p : ℕ) : Prop :=
  if hooked then (1 ≤ p ∧ p + 1 ≤ 2 * n) ∨ p = 2 * n + 1 else 1 ≤ p ∧ p ≤ 2 * n

/-- An ordinary or hooked Skolem sequence of order `n`: for each index
`1 ≤ i ≤ n` a pair of allowed positions `a i < a i + i`, all `2n` positions
distinct. -/
structure SkolemSeq (n : ℕ) where
  hooked : Bool
  a : ℕ → ℕ
  left_ok : ∀ i ∈ Icc 1 n, Allowed n hooked (a i)
  right_ok : ∀ i ∈ Icc 1 n, Allowed n hooked (a i + i)
  left_inj : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, a i = a j → i = j
  right_inj : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, a i + i = a j + j → i = j
  left_ne_right : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, a i ≠ a j + j

/-- The four permitted triples for an index: the two base forms
`{0, n+a, n+b}`, `{0, i, n+b}` and their pivots (translates by `i`). -/
inductive Form
  | u1 | u2 | p1 | p2
  deriving DecidableEq

namespace SkolemSeq

variable {n : ℕ} (S : SkolemSeq n)

/-- The label triple of index `i` in form `φ`. -/
def triple (i : ℕ) : Form → Set ℕ
  | .u1 => {0, n + S.a i, n + S.a i + i}
  | .u2 => {0, i, n + S.a i + i}
  | .p1 => {i, n + S.a i + i, n + S.a i + 2 * i}
  | .p2 => {i, 2 * i, n + S.a i + 2 * i}

/-- The bound on the shifted right position `b_i + i = a_i + 2i` of a pivot:
`≤ 2n` for an ordinary sequence and `≤ 2n+1` for a hooked one.  This is exactly
the bound forced by gracefulness (the top label `n + a_i + 2i` must be at most
`3n`, respectively `3n+1`); no further compatibility condition is imposed. -/
def PivotTop (n : ℕ) (hooked : Bool) (p : ℕ) : Prop :=
  p ≤ 2 * n + (if hooked then 1 else 0)

/-- A pivot of index `i` is permitted exactly when its top label `n + a_i + 2i`
stays within the graceful (ordinary) or near-graceful (hooked) label range. -/
def FormValid (i : ℕ) (φ : Form) : Prop :=
  (φ = .p1 ∨ φ = .p2) → PivotTop n S.hooked (S.a i + 2 * i)

lemma allowed_bounds {h : Bool} {p : ℕ} (hp : Allowed n h p) : 1 ≤ p ∧ p ≤ 2 * n + 1 := by
  unfold Allowed at hp; split at hp <;> omega

lemma allowed_ord {p : ℕ} (hp : Allowed n false p) : 1 ≤ p ∧ p ≤ 2 * n := by
  simpa [Allowed] using hp

lemma a_pos {i : ℕ} (hi : i ∈ Icc 1 n) : 1 ≤ S.a i := (allowed_bounds (S.left_ok i hi)).1

lemma mem_triple {i v : ℕ} {φ : Form} (h : v ∈ S.triple i φ) :
    v = 0 ∨ v = i ∨ v = 2 * i ∨ v = n + S.a i ∨ v = n + S.a i + i ∨
      v = n + S.a i + 2 * i := by
  cases φ <;> simp [triple] at h <;> omega

lemma zero_mem_iff {i : ℕ} (hi : 1 ≤ i) {φ : Form} :
    0 ∈ S.triple i φ ↔ (φ = .u1 ∨ φ = .u2) := by
  cases φ <;> simp [triple] <;> omega

lemma idx_mem_of_pivot {i : ℕ} {φ : Form} (h : ¬ (φ = .u1 ∨ φ = .u2)) : i ∈ S.triple i φ := by
  cases φ <;> simp_all [triple]

/-- A small positive label `v ≤ n` lies only on triples of index `v` or `v/2`. -/
lemma small_mem {i v : ℕ} {φ : Form} (hi : i ∈ Icc 1 n) (hv : 1 ≤ v) (hvn : v ≤ n)
    (h : v ∈ S.triple i φ) : i = v ∨ 2 * i = v := by
  have := S.a_pos hi
  rcases S.mem_triple h with h | h | h | h | h | h <;> omega

/-! ### Parity: which orders admit which kind of sequence -/

lemma sum_Icc_id_mul_two (K : ℕ) : (∑ i ∈ Icc 1 K, i) * 2 = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring

lemma mod_four_of_eq {X n h : ℕ} (hX : 4 * X + n * (n + 1) = 2 * n * (2 * n + 1) + 2 * h)
    (hh : h ≤ 1) : (h = 0 → n % 4 = 0 ∨ n % 4 = 1) ∧ (h = 1 → n % 4 = 2 ∨ n % 4 = 3) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by omega),
    (Nat.div_add_mod n 4).symm⟩
  have e : (4 * q + r) % 4 = r := by omega
  rw [e]
  interval_cases r <;> ring_nf at hX <;> generalize q ^ 2 = Q at hX <;> omega

/-- Sum of positions: `4 Σ a + n(n+1) = 2n(2n+1) + 2·[hooked]`. -/
lemma position_sum (hn : 1 ≤ n) :
    4 * (∑ i ∈ Icc 1 n, S.a i) + n * (n + 1) =
      2 * n * (2 * n + 1) + 2 * (if S.hooked then 1 else 0) := by
  set A : Finset ℕ := if S.hooked then Icc 1 (2 * n - 1) ∪ {2 * n + 1} else Icc 1 (2 * n) with hA
  have hAcard : A.card = 2 * n := by
    rw [hA]; split
    · rw [card_union_of_disjoint (by simp)]; simp; omega
    · simp
  have memA : ∀ p, Allowed n S.hooked p → p ∈ A := by
    intro p hp
    rw [hA]; unfold Allowed at hp
    split
    · simp_all; omega
    · simp_all
  set L := (Icc 1 n).image S.a
  set R := (Icc 1 n).image (fun i => S.a i + i)
  have hL : L.card = n := by
    rw [card_image_of_injOn (fun i hi j hj h => S.left_inj i hi j hj h)]; simp
  have hR : R.card = n := by
    rw [card_image_of_injOn (fun i hi j hj h => S.right_inj i hi j hj h)]; simp
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [L, R, mem_image] at hpL hpR
    obtain ⟨i, hi, rfl⟩ := hpL
    obtain ⟨j, hj, hji⟩ := hpR
    exact S.left_ne_right i hi j hj hji.symm
  have hsub : L ∪ R ⊆ A := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · simp only [L, mem_image] at hp; obtain ⟨i, hi, rfl⟩ := hp; exact memA _ (S.left_ok i hi)
    · simp only [R, mem_image] at hp; obtain ⟨i, hi, rfl⟩ := hp; exact memA _ (S.right_ok i hi)
  have heq : L ∪ R = A := eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)
  have hsumLR : ∑ p ∈ L ∪ R, p = 2 * (∑ i ∈ Icc 1 n, S.a i) + ∑ i ∈ Icc 1 n, i := by
    rw [sum_union hdisj, sum_image (fun i hi j hj h => S.left_inj i hi j hj h),
      sum_image (fun i hi j hj h => S.right_inj i hi j hj h), sum_add_distrib]; ring
  have hsumA : (∑ p ∈ A, p) * 2 = 2 * n * (2 * n + 1) + 2 * (if S.hooked then 1 else 0) := by
    rw [hA]; split
    · rw [sum_union (by simp), add_mul, sum_Icc_id_mul_two]; simp
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; ring
    · rw [sum_Icc_id_mul_two]; simp
  have h2 := sum_Icc_id_mul_two n
  rw [← heq, hsumLR] at hsumA
  linarith

lemma ordinary_mod (hn : 1 ≤ n) (h : S.hooked = false) : n % 4 = 0 ∨ n % 4 = 1 := by
  have := S.position_sum hn
  simp only [h] at this
  exact (mod_four_of_eq (h := 0) (by simpa using this) (by omega)).1 rfl

lemma hooked_mod (hn : 1 ≤ n) (h : S.hooked = true) : n % 4 = 2 ∨ n % 4 = 3 := by
  have := S.position_sum hn
  simp only [h] at this
  exact (mod_four_of_eq (h := 1) (by simpa using this) (by omega)).2 rfl

end SkolemSeq

/-! ## Triangular cacti and pivot labellings -/

/-- Triangle `k` of the cactus with attachment map `par`. -/
def tri (par : ℕ → ℕ) (k : ℕ) : Set ℕ := {par k, 2 * k + 1, 2 * k + 2}

/-- `par` presents a triangular cactus of order `n` on vertices `0..2n`:
triangle `k` is attached at an earlier vertex `par k ≤ 2k` and brings the
two new vertices `2k+1`, `2k+2`. -/
def IsTriCactus (n : ℕ) (par : ℕ → ℕ) : Prop := ∀ k < n, par k ≤ 2 * k

/-- A pivot labelling of the cactus `par` of order `n` from the Skolem sequence
`S`: injective vertex labels `f`, distinct indices `σ k ∈ [1,n]` for the
triangles, and for each triangle a permitted form `φ k` such that its labels
are exactly the corresponding triple. -/
structure PivotLabelling (n : ℕ) (par : ℕ → ℕ) (S : SkolemSeq n) (σ : ℕ → ℕ) (φ : ℕ → Form)
    (f : ℕ → ℕ) : Prop where
  f_inj : Set.InjOn f (Set.Iic (2 * n))
  σ_inj : Set.InjOn σ (Set.Iio n)
  σ_range : ∀ k < n, σ k ∈ Icc 1 n
  valid : ∀ k < n, S.FormValid (σ k) (φ k)
  labels : ∀ k < n, f '' tri par k = S.triple (σ k) (φ k)

/-- The cactus can be labelled by some (ordinary or hooked) Skolem sequence
and its pivots. -/
def PivotLabelable (n : ℕ) (par : ℕ → ℕ) : Prop :=
  ∃ (S : SkolemSeq n) (σ : ℕ → ℕ) (φ : ℕ → Form) (f : ℕ → ℕ), PivotLabelling n par S σ φ f

lemma mem_tri {par : ℕ → ℕ} {k w : ℕ} : w ∈ tri par k ↔ w = par k ∨ w = 2 * k + 1 ∨ w = 2 * k + 2 := by
  simp [tri]

instance (par : ℕ → ℕ) (k w : ℕ) : Decidable (w ∈ tri par k) := decidable_of_iff _ mem_tri.symm


/-! ## Counting occurrences of a label -/

/-- If `J ⊆ [1,N]` never contains both `j` and `2j`, and `E` is a family of
pairwise disjoint pairs `{e, 2e}` inside `[1,N]`, then `|J| + |E| ≤ N`. -/
lemma card_add_card_le_of_no_double (J E : Finset ℕ) (N : ℕ) (hJ : J ⊆ Icc 1 N)
    (hno : ∀ j ∈ J, 2 * j ∉ J) (hE : ∀ e ∈ E, 1 ≤ e ∧ 2 * e ≤ N)
    (hEd : ∀ e ∈ E, ∀ e' ∈ E, e ≠ 2 * e') : J.card + E.card ≤ N := by
  classical
  have h1 : E.card ≤ (Icc 1 N \ J).card := by
    refine card_le_card_of_injOn (fun e => if e ∈ J then 2 * e else e) ?_ ?_
    · intro e he
      have := hE e he
      by_cases h : e ∈ J
      · simp only [h, ↓reduceIte, coe_sdiff, Set.mem_sdiff, mem_coe, mem_Icc]
        exact ⟨⟨by omega, this.2⟩, hno e h⟩
      · simp only [h, ↓reduceIte, coe_sdiff, Set.mem_sdiff, mem_coe, mem_Icc, not_false_eq_true,
          and_true]
        constructor <;> omega
    · intro e he e' he' heq
      simp only [mem_coe] at he he'
      have h1 := hEd e he e' he'
      have h2 := hEd e' he' e he
      by_cases h : e ∈ J <;> by_cases h' : e' ∈ J <;> simp only [h, h', ↓reduceIte] at heq
        <;> omega
  rw [card_sdiff_of_subset hJ, Nat.card_Icc] at h1
  have := card_le_card hJ
  rw [Nat.card_Icc] at this
  omega

namespace SkolemSeq

variable {n : ℕ} (S : SkolemSeq n)

lemma mem_triple_valid {i v : ℕ} {φ : Form} (h : v ∈ S.triple i φ) (hv : S.FormValid i φ) :
    v = 0 ∨ v = i ∨ v = 2 * i ∨ v = n + S.a i ∨ v = n + S.a i + i ∨
      (v = n + S.a i + 2 * i ∧ PivotTop n S.hooked (S.a i + 2 * i)) := by
  cases φ <;> simp [triple] at h
  · omega
  · omega
  · rcases h with h | h | h
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hv (Or.inl rfl)⟩))))
  · rcases h with h | h | h
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hv (Or.inr rfl)⟩))))

/-- At most one index uses a given original position. -/
lemma card_pos_source_le_one (I : Finset ℕ) (hI : I ⊆ Icc 1 n) (v : ℕ) :
    (I.filter (fun i => v = n + S.a i ∨ v = n + S.a i + i)).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_filter] at hi hj
  have hi' := hI hi.1
  have hj' := hI hj.1
  rcases hi.2 with h1 | h1 <;> rcases hj.2 with h2 | h2
  · exact S.left_inj i hi' j hj' (by omega)
  · exact absurd (by omega) (S.left_ne_right i hi' j hj')
  · exact absurd (by omega) (S.left_ne_right j hj' i hi')
  · exact S.right_inj i hi' j hj' (by omega)

/-- **Occurrence bound (large hub lemma).** For a Skolem sequence of order
`n ≥ 12` and `4m ≤ n`, a nonzero label lies on the permitted triples of at most
`n - m - 1` distinct indices. -/
lemma occ_bound (hn12 : 12 ≤ n) {m : ℕ} (hm : 4 * m ≤ n) (v : ℕ)
    (hv0 : v ≠ 0) (I : Finset ℕ) (hI : I ⊆ Icc 1 n)
    (hmem : ∀ i ∈ I, ∃ φ, S.FormValid i φ ∧ v ∈ S.triple i φ) : I.card ≤ n - m - 1 := by
  classical
  have hval : ∀ i, PivotTop n S.hooked (S.a i + 2 * i) →
      S.a i + 2 * i ≤ 2 * n + 1 ∧ (S.hooked = false → S.a i + 2 * i ≤ 2 * n) := by
    intro i h
    unfold PivotTop at h
    split at h
    · next hh => exact ⟨by omega, fun h2 => by simp_all⟩
    · next hh => exact ⟨by omega, fun _ => by omega⟩
  have key : ∀ i ∈ I, v = i ∨ v = 2 * i ∨ v = n + S.a i ∨ v = n + S.a i + i ∨
      (v = n + S.a i + 2 * i ∧ PivotTop n S.hooked (S.a i + 2 * i)) := by
    intro i hi
    obtain ⟨φ, hφ, hv⟩ := hmem i hi
    rcases S.mem_triple_valid hv hφ with h | h
    · exact absurd h hv0
    · exact h
  by_cases hvn : v ≤ n
  · have hsub : I ⊆ {v, v / 2} := by
      intro i hi
      have := S.a_pos (hI hi)
      simp only [mem_insert, mem_singleton]
      rcases key i hi with h | h | h | h | ⟨h, _⟩ <;> omega
    calc I.card ≤ ({v, v / 2} : Finset ℕ).card := card_le_card hsub
      _ ≤ 2 := card_le_two
      _ ≤ n - m - 1 := by omega
  · set I1 := I.filter (fun i => v = 2 * i)
    set I2 := I.filter (fun i => v = n + S.a i ∨ v = n + S.a i + i)
    set J := I.filter (fun i => v = n + S.a i + 2 * i ∧ PivotTop n S.hooked (S.a i + 2 * i))
    have hsub : I ⊆ I1 ∪ I2 ∪ J := by
      intro i hi
      simp only [I1, I2, J, mem_union, mem_filter]
      have := hI hi
      simp only [mem_Icc] at this
      rcases key i hi with h | h | h | h | h
      · omega
      · exact Or.inl (Or.inl ⟨hi, h⟩)
      · exact Or.inl (Or.inr ⟨hi, Or.inl h⟩)
      · exact Or.inl (Or.inr ⟨hi, Or.inr h⟩)
      · exact Or.inr ⟨hi, h⟩
    have hcard : I.card ≤ I1.card + I2.card + J.card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (by
        have := card_union_le I1 I2; omega))
    have hI1 : I1.card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      simp only [I1, mem_filter] at hi hj
      omega
    have hI2 : I2.card ≤ 1 := S.card_pos_source_le_one I hI v
    have hJsub : ∀ j ∈ J, j ∈ I ∧ 1 ≤ S.a j ∧ v = n + S.a j + 2 * j ∧
        S.a j + 2 * j ≤ 2 * n + 1 ∧ (S.hooked = false → S.a j + 2 * j ≤ 2 * n) := by
      intro j hj
      simp only [J, mem_filter] at hj
      have := hval j hj.2.2
      exact ⟨hj.1, S.a_pos (hI hj.1), hj.2.1, this.1, this.2⟩
    by_cases hv2 : v ≤ 2 * n
    · have : J ⊆ Icc 1 ((n - 1) / 2) := by
        intro j hj
        obtain ⟨hjI, ha, h1, h2⟩ := hJsub j hj
        have := hI hjI
        simp only [mem_Icc] at this ⊢
        omega
      have hJ : J.card ≤ (n - 1) / 2 := (card_le_card this).trans (by simp)
      omega
    · have hI1' : I1.card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i hi
        have := hI hi
        simp only [mem_Icc] at this
        omega
      have hno : ∀ j ∈ J, 2 * j ∉ J := by
        intro j hj h2j
        obtain ⟨hjI, _, h1, _⟩ := hJsub j hj
        obtain ⟨h2I, _, h2, _⟩ := hJsub (2 * j) h2j
        exact S.left_ne_right j (hI hjI) (2 * j) (hI h2I) (by omega)
      set q := (n + 2) / 4
      set E : Finset ℕ := (range q).image (fun u => 2 * u + 1) ∪ {4}
      have hEcard : E.card = q + 1 := by
        simp only [E]
        rw [card_union_of_disjoint]
        · rw [card_image_of_injective _ (fun x y h => by simpa using h)]; simp
        · simp only [disjoint_singleton_right, mem_image, mem_range, not_exists, not_and]
          intro x _; omega
      have hEd : ∀ e ∈ E, ∀ e' ∈ E, e ≠ 2 * e' := by
        intro e he e' he'
        simp only [E, mem_union, mem_image, mem_range, mem_singleton] at he he'
        rcases he with ⟨u, hu, rfl⟩ | rfl <;> rcases he' with ⟨u', hu', rfl⟩ | rfl <;> omega
      cases hh : S.hooked
      · have hmod := S.ordinary_mod (by omega) hh
        have hJ : J ⊆ Icc 1 (n - 1) := by
          intro j hj
          obtain ⟨hjI, ha, h1, h2, h3⟩ := hJsub j hj
          have h4 := hI hjI
          have h5 := h3 hh
          simp only [mem_Icc] at h4 ⊢
          omega
        have hE : ∀ e ∈ E, 1 ≤ e ∧ 2 * e ≤ n - 1 := by
          intro e he
          simp only [E, mem_union, mem_image, mem_range, mem_singleton] at he
          rcases he with ⟨u, hu, rfl⟩ | rfl <;> omega
        have := card_add_card_le_of_no_double J E (n - 1) hJ hno hE hEd
        omega
      · have hmod := S.hooked_mod (by omega) hh
        have hJ : J ⊆ Icc 1 n := fun j hj => hI (hJsub j hj).1
        have hE : ∀ e ∈ E, 1 ≤ e ∧ 2 * e ≤ n := by
          intro e he
          simp only [E, mem_union, mem_image, mem_range, mem_singleton] at he
          rcases he with ⟨u, hu, rfl⟩ | rfl <;> omega
        have := card_add_card_le_of_no_double J E n hJ hno hE hEd
        omega

end SkolemSeq

/-! ## Question 2: a windmill of order `4m` with `m` pendants beyond pivots -/

/-- The obstruction cactus of order `4m`: `3m` vanes at the hub `0`; a new
triangle at the corner `1` of the first vane; two triangles at each of its
fresh vertices `6m+1`, `6m+2`; and the remaining `m-5` triangles at the corner
`3` of the second vane. -/
def wpar (m k : ℕ) : ℕ :=
  if k < 3 * m then 0 else if k = 3 * m then 1 else if k ≤ 3 * m + 2 then 6 * m + 1
  else if k ≤ 3 * m + 4 then 6 * m + 2 else 3

lemma wpar_cactus (m : ℕ) : IsTriCactus (4 * m) (wpar m) := by
  intro k _
  unfold wpar
  split_ifs <;> omega

/-- The hub lies exactly on the first `3m` triangles. -/
lemma zero_mem_wtri_iff (m k : ℕ) : 0 ∈ tri (wpar m) k ↔ k < 3 * m := by
  rw [mem_tri]
  unfold wpar
  split_ifs <;> simp <;> omega

lemma hub_incidence (m : ℕ) :
    ((range (4 * m)).filter (fun k => 0 ∈ tri (wpar m) k)).card = 3 * m := by
  have : (range (4 * m)).filter (fun k => 0 ∈ tri (wpar m) k) = range (3 * m) := by
    ext k; simp only [mem_filter, mem_range, zero_mem_wtri_iff]; constructor <;> intro hh <;> omega
  rw [this, card_range]

lemma pendant_count (m : ℕ) :
    ((range (4 * m)).filter (fun k => 0 ∉ tri (wpar m) k)).card = m := by
  have : (range (4 * m)).filter (fun k => 0 ∉ tri (wpar m) k) = Ico (3 * m) (4 * m) := by
    ext k; simp only [mem_filter, mem_range, zero_mem_wtri_iff, mem_Ico]; constructor <;> intro hh <;> omega
  rw [this, Nat.card_Ico]; omega

/-- **Question 2 (negative answer).** For every `m ≥ 5` the windmill cactus
`wpar m` of order `4m` (with `3m` vanes and exactly `m` pendant triangles) has
no labelling by any ordinary or hooked Skolem sequence and its pivots, with any
number of pivots and either base form at every index. -/
theorem windmill_not_pivot_labelable_aux (n m : ℕ) (hn : n = 4 * m) (hm : 5 ≤ m) :
    ¬ PivotLabelable n (wpar m) := by
  classical
  rintro ⟨S, σ, φ, f, L⟩
  have hS : S.hooked = false := by
    cases h : S.hooked
    · rfl
    · have := S.hooked_mod (by omega) h; omega
  have tri_lab : ∀ k < n, ∀ w ∈ tri (wpar m) k, f w ∈ S.triple (σ k) (φ k) := by
    intro k hk w hw
    rw [← L.labels k hk]; exact Set.mem_image_of_mem f hw
  -- Step 1: the hub gets label zero.
  have hub : f 0 = 0 := by
    by_contra h0
    set I := (range (3 * m)).image σ
    have hIcard : I.card = 3 * m := by
      rw [card_image_of_injOn]; · simp
      intro x hx y hy hxy
      exact L.σ_inj (by simp at hx; simp; omega) (by simp at hy; simp; omega) hxy
    have hIsub : I ⊆ Icc 1 n := by
      intro i hi
      simp only [I, mem_image, mem_range] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      exact L.σ_range k (by omega)
    have := S.occ_bound (by omega) (m := m) (by omega) (f 0) h0 I hIsub (by
      intro i hi
      simp only [I, mem_image, mem_range] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      exact ⟨φ k, L.valid k (by omega), tri_lab k (by omega) 0 ((zero_mem_wtri_iff m k).2 hk)⟩)
    omega
  -- Step 2: the new triangle `3m` is pivoted and its index has nowhere to go.
  have hk0 : 3 * m < n := by omega
  have hσ0 := L.σ_range (3 * m) hk0
  have hi1 : 1 ≤ σ (3 * m) := (mem_Icc.1 hσ0).1
  have hin : σ (3 * m) ≤ n := (mem_Icc.1 hσ0).2
  have hpiv : ¬ (φ (3 * m) = .u1 ∨ φ (3 * m) = .u2) := by
    intro h
    have h0 := (S.zero_mem_iff hi1).2 h
    rw [← L.labels _ hk0] at h0
    obtain ⟨w, hw, hfw⟩ := h0
    have hw' : w ∈ Set.Iic (2 * n) := by
      rw [mem_tri] at hw; simp only [Set.mem_Iic]; unfold wpar at hw; split_ifs at hw <;> omega
    have := L.f_inj hw' (by simp) (hfw.trans hub.symm)
    rw [mem_tri] at hw; unfold wpar at hw; split_ifs at hw <;> omega
  have hmem := S.idx_mem_of_pivot (i := σ (3 * m)) hpiv
  rw [← L.labels _ hk0] at hmem
  obtain ⟨w, hw, hfw⟩ := hmem
  have hwp : wpar m (3 * m) = 1 := by unfold wpar; split_ifs <;> omega
  rw [mem_tri, hwp] at hw
  -- the index label `i` lies on another triangle through `w`
  have other : ∀ k < n, k ≠ 3 * m → w ∈ tri (wpar m) k → 2 * σ k = σ (3 * m) := by
    intro k hk hne hwk
    have := tri_lab k hk w hwk
    rw [hfw] at this
    rcases S.small_mem (L.σ_range k hk) hi1 hin this with h | h
    · exact absurd (L.σ_inj (by simp; omega) (by simp; omega) h) hne
    · exact h
  rcases hw with rfl | rfl | rfl
  · -- `w = 1` lies on the first vane, which carries the hub label `0`.
    have h0 : (0 : ℕ) < n := by omega
    have hσ := L.σ_range 0 h0
    have hz := tri_lab 0 h0 0 ((zero_mem_wtri_iff m 0).2 (by omega))
    rw [hub, S.zero_mem_iff (mem_Icc.1 hσ).1] at hz
    have h1 := tri_lab 0 h0 1 (by rw [mem_tri]; omega)
    rw [hfw] at h1
    have ha := S.a_pos hσ
    have hne : σ 0 ≠ σ (3 * m) := fun h => by
      have := L.σ_inj (by simp; omega) (by simp; omega) h; omega
    rcases hz with hz | hz <;> rw [hz] at h1 <;> simp [SkolemSeq.triple] at h1 <;> omega
  · have e1 := other (3 * m + 1) (by omega) (by omega) (by
      rw [mem_tri]; left; unfold wpar; split_ifs <;> omega)
    have e2 := other (3 * m + 2) (by omega) (by omega) (by
      rw [mem_tri]; left; unfold wpar; split_ifs <;> omega)
    have := L.σ_inj (by simp; omega) (by simp; omega) (show σ (3 * m + 1) = σ (3 * m + 2) by omega)
    omega
  · have e1 := other (3 * m + 3) (by omega) (by omega) (by
      rw [mem_tri]; left; unfold wpar; split_ifs <;> omega)
    have e2 := other (3 * m + 4) (by omega) (by omega) (by
      rw [mem_tri]; left; unfold wpar; split_ifs <;> omega)
    have := L.σ_inj (by simp; omega) (by simp; omega) (show σ (3 * m + 3) = σ (3 * m + 4) by omega)
    omega

/-- **Question 2 (negative answer).** For every `m ≥ 5` the windmill cactus
`wpar m` of order `4m` (with `3m` vanes and exactly `m` pendant triangles) has
no labelling by any ordinary or hooked Skolem sequence and its pivots, with any
number of pivots and either base form at every index. -/
theorem windmill_not_pivot_labelable (m : ℕ) (hm : 5 ≤ m) :
    ¬ PivotLabelable (4 * m) (wpar m) :=
  windmill_not_pivot_labelable_aux _ m rfl hm

/-! ## The large hub gets label zero -/

/-- Number of triangles (among the first `n`) containing the vertex `w`. -/
def incidence (n : ℕ) (par : ℕ → ℕ) (w : ℕ) : ℕ := ((range n).filter (fun k => w ∈ tri par k)).card

/-- **Large hub lemma.** In any pivot labelling of a cactus of order `n ≥ 12`, a
vertex lying on at least `n - m` triangles, where `4m ≤ n`, has label `0`. -/
theorem hub_label_zero {n : ℕ} {par : ℕ → ℕ} {S : SkolemSeq n} {σ : ℕ → ℕ} {φ : ℕ → Form}
    {f : ℕ → ℕ} (L : PivotLabelling n par S σ φ f) (hn : 12 ≤ n) {m : ℕ} (hm : 4 * m ≤ n)
    (w : ℕ) (hw : n - m ≤ incidence n par w) : f w = 0 := by
  classical
  by_contra h0
  set K := (range n).filter (fun k => w ∈ tri par k)
  have hKcard : (K.image σ).card = K.card := by
    rw [card_image_of_injOn]
    intro x hx y hy hxy
    simp only [K, coe_filter, mem_range] at hx hy
    exact L.σ_inj (by simpa using hx.1) (by simpa using hy.1) hxy
  have hsub : K.image σ ⊆ Icc 1 n := by
    intro i hi
    simp only [K, mem_image, mem_filter, mem_range] at hi
    obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hi
    exact L.σ_range k hk
  have := S.occ_bound hn hm (f w) h0 (K.image σ) hsub (by
    intro i hi
    simp only [K, mem_image, mem_filter, mem_range] at hi
    obtain ⟨k, ⟨hk, hwk⟩, rfl⟩ := hi
    refine ⟨φ k, L.valid k hk, ?_⟩
    rw [← L.labels k hk]; exact Set.mem_image_of_mem f hwk)
  have : incidence n par w = K.card := rfl
  omega

/-! ## Local obstructions with exceptional triangles (Question 1, combinatorial core) -/

/-- Pivot labelling in which the triangles in `E` are exceptional: they may carry
arbitrary labels, while all other triangles obey the pivot rules with distinct
indices. -/
structure PivotLabellingExc (n : ℕ) (par : ℕ → ℕ) (E : Finset ℕ) (S : SkolemSeq n)
    (σ : ℕ → ℕ) (φ : ℕ → Form) (f : ℕ → ℕ) : Prop where
  f_inj : Set.InjOn f (Set.Iic (2 * n))
  σ_inj : Set.InjOn σ {k | k < n ∧ k ∉ E}
  σ_range : ∀ k < n, k ∉ E → σ k ∈ Icc 1 n
  labels : ∀ k < n, k ∉ E → f '' tri par k = S.triple (σ k) (φ k)

lemma PivotLabelling.toExc {n : ℕ} {par : ℕ → ℕ} {S : SkolemSeq n} {σ : ℕ → ℕ} {φ : ℕ → Form}
    {f : ℕ → ℕ} (L : PivotLabelling n par S σ φ f) : PivotLabellingExc n par ∅ S σ φ f where
  f_inj := L.f_inj
  σ_inj := fun x hx y hy h => L.σ_inj (by simpa using hx.1) (by simpa using hy.1) h
  σ_range := fun k hk _ => L.σ_range k hk
  labels := fun k hk _ => L.labels k hk

/-- A triangle is heavy if each of its three vertices lies on at least three triangles. -/
def IsHeavy (n : ℕ) (par : ℕ → ℕ) (k : ℕ) : Prop := ∀ w ∈ tri par k, 3 ≤ incidence n par w

/-- **Heavy triangles.** In a pivot labelling with exceptional set `E`, every
heavy triangle contains the vertex labelled `0` or meets an exceptional
triangle. -/
theorem heavy_meets {n : ℕ} {par : ℕ → ℕ} {E : Finset ℕ} {S : SkolemSeq n} {σ : ℕ → ℕ}
    {φ : ℕ → Form} {f : ℕ → ℕ} (L : PivotLabellingExc n par E S σ φ f)
    (k : ℕ) (hk : k < n) (hh : IsHeavy n par k) :
    (∃ w ∈ tri par k, f w = 0) ∨ ∃ e ∈ E, e < n ∧ ∃ w, w ∈ tri par k ∧ w ∈ tri par e := by
  classical
  by_cases hkE : k ∈ E
  · exact Or.inr ⟨k, hkE, hk, par k, by rw [mem_tri]; left; rfl, by rw [mem_tri]; left; rfl⟩
  have hσ := L.σ_range k hk hkE
  have hi1 : 1 ≤ σ k := (mem_Icc.1 hσ).1
  have hin : σ k ≤ n := (mem_Icc.1 hσ).2
  by_cases h0 : (σ k = σ k ∧ (φ k = .u1 ∨ φ k = .u2))
  · left
    have := (S.zero_mem_iff hi1).2 h0.2
    rw [← L.labels k hk hkE] at this
    obtain ⟨w, hw, hfw⟩ := this
    exact ⟨w, hw, hfw⟩
  have hpiv : ¬ (φ k = .u1 ∨ φ k = .u2) := fun h => h0 ⟨rfl, h⟩
  have hmem := S.idx_mem_of_pivot (i := σ k) hpiv
  rw [← L.labels k hk hkE] at hmem
  obtain ⟨w, hw, hfw⟩ := hmem
  have h3 := hh w hw
  unfold incidence at h3
  set K := (range n).filter (fun k' => w ∈ tri par k')
  have hK2 : 1 < (K.erase k).card := by
    have := card_erase_le (s := K) (a := k)
    have := pred_card_le_card_erase (s := K) (a := k)
    omega
  obtain ⟨k1, hk1, k2, hk2, hne⟩ := one_lt_card.1 hK2
  simp only [K, mem_erase, mem_filter, mem_range] at hk1 hk2
  by_cases he1 : k1 ∈ E
  · exact Or.inr ⟨k1, he1, hk1.2.1, w, hw, hk1.2.2⟩
  by_cases he2 : k2 ∈ E
  · exact Or.inr ⟨k2, he2, hk2.2.1, w, hw, hk2.2.2⟩
  exfalso
  have step : ∀ k', k' < n → k' ∉ E → k' ≠ k → w ∈ tri par k' → 2 * σ k' = σ k := by
    intro k' hk' hk'E hne' hwk'
    have := L.labels k' hk' hk'E ▸ Set.mem_image_of_mem f hwk'
    rw [hfw] at this
    rcases S.small_mem (L.σ_range k' hk' hk'E) hi1 hin this with h | h
    · exact absurd (L.σ_inj ⟨hk', hk'E⟩ ⟨hk, hkE⟩ h) hne'
    · exact h
  have e1 := step k1 hk1.2.1 he1 hk1.1 hk1.2.2
  have e2 := step k2 hk2.2.1 he2 hk2.1 hk2.2.2
  exact hne (L.σ_inj ⟨hk1.2.1, he1⟩ ⟨hk2.2.1, he2⟩ (by omega))

/-- Triangle `k` as a finset. -/
def triF (par : ℕ → ℕ) (k : ℕ) : Finset ℕ := {par k, 2 * k + 1, 2 * k + 2}

lemma mem_triF {par : ℕ → ℕ} {k w : ℕ} : w ∈ triF par k ↔ w ∈ tri par k := by
  simp [triF, tri]

lemma card_triF_le (par : ℕ → ℕ) (k : ℕ) : (triF par k).card ≤ 3 :=
  (card_insert_le _ _).trans (by have := card_insert_le (2 * k + 1) {2 * k + 2}; simp at this ⊢)

/-- **Bound (1).** In a pivot labelling with `e = |E|` exceptional triangles, a
vertex-disjoint family of heavy triangles has at most `1 + 3e` members. -/
theorem disjoint_heavy_card_le {n : ℕ} {par : ℕ → ℕ} {E : Finset ℕ} {S : SkolemSeq n}
    {σ : ℕ → ℕ} {φ : ℕ → Form} {f : ℕ → ℕ} (hc : IsTriCactus n par)
    (L : PivotLabellingExc n par E S σ φ f) (D : Finset ℕ)
    (hD : D ⊆ range n) (hheavy : ∀ k ∈ D, IsHeavy n par k)
    (hdisj : ∀ k ∈ D, ∀ k' ∈ D, k ≠ k' → ∀ w, w ∈ tri par k → w ∉ tri par k') :
    D.card ≤ 1 + 3 * (E.filter (· < n)).card := by
  classical
  have hex : ∀ k ∈ D, ∃ w, w ∈ tri par k ∧
      (f w = 0 ∨ ∃ e ∈ E.filter (· < n), w ∈ tri par e) := by
    intro k hk
    rcases heavy_meets L k (mem_range.1 (hD hk)) (hheavy k hk) with
      ⟨w, hw, h⟩ | ⟨e, he, hen, w, hw, h⟩
    · exact ⟨w, hw, Or.inl h⟩
    · exact ⟨w, hw, Or.inr ⟨e, mem_filter.2 ⟨he, hen⟩, h⟩⟩
  choose! g hg1 hg2 using hex
  set T := ((range (2 * n + 1)).filter (fun w => f w = 0)) ∪
    (E.filter (· < n)).biUnion (triF par)
  have hmaps : Set.MapsTo g D T := by
    intro k hk
    have hk' := mem_range.1 (hD (mem_coe.1 hk))
    have hgk := hg1 k hk
    have hle : g k ≤ 2 * n := by
      rw [mem_tri] at hgk; have := hc k hk'; omega
    simp only [T, mem_coe, mem_union, mem_filter, mem_range, mem_biUnion, mem_triF]
    rcases hg2 k hk with h | ⟨e, he, h⟩
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨e, mem_filter.1 he, h⟩
  have hinj : Set.InjOn g D := by
    intro k hk k' hk' h
    by_contra hne
    exact hdisj k hk k' hk' hne (g k) (hg1 k hk) (h ▸ hg1 k' hk')
  have h1 := card_le_card_of_injOn g hmaps hinj
  have h2 : ((range (2 * n + 1)).filter (fun w => f w = 0)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    exact L.f_inj (show a ≤ 2 * n by omega) (show b ≤ 2 * n by omega) (ha.2.trans hb.2.symm)
  have h3 : ((E.filter (· < n)).biUnion (triF par)).card ≤ 3 * (E.filter (· < n)).card := by
    have := card_biUnion_le_card_mul (E.filter (· < n)) (triF par) 3
      (fun e _ => card_triF_le par e)
    omega
  have h4 : T.card ≤ _ := card_union_le ((range (2 * n + 1)).filter (fun w => f w = 0))
    ((E.filter (· < n)).biUnion (triF par))
  omega

/-- A label at most `n` on a first-form triple (unshifted or pivoted) is its index. -/
lemma SkolemSeq.small_mem_first {n : ℕ} (S : SkolemSeq n) {i v : ℕ} {φ : Form}
    (hφ : φ = .u1 ∨ φ = .p1) (hi : i ∈ Icc 1 n) (hv : 1 ≤ v) (hvn : v ≤ n)
    (h : v ∈ S.triple i φ) : i = v := by
  have := S.a_pos hi
  rcases hφ with rfl | rfl <;> simp [SkolemSeq.triple] at h <;> omega

/-- **Standard form: private corners.** If a pivot labelling uses only the first
base form and its pivots, every triangle avoiding the vertex labelled `0` has a
corner lying on no other triangle. -/
theorem first_form_private {n : ℕ} {par : ℕ → ℕ} {S : SkolemSeq n} {σ : ℕ → ℕ}
    {φ : ℕ → Form} {f : ℕ → ℕ} (L : PivotLabelling n par S σ φ f)
    (hφ : ∀ k < n, φ k = .u1 ∨ φ k = .p1) (k : ℕ) (hk : k < n)
    (h0 : ∀ w ∈ tri par k, f w ≠ 0) : ∃ w ∈ tri par k, ∀ k' < n, w ∈ tri par k' → k' = k := by
  have hσ := L.σ_range k hk
  have hi1 : 1 ≤ σ k := (mem_Icc.1 hσ).1
  have hin : σ k ≤ n := (mem_Icc.1 hσ).2
  have hpiv : ¬ (φ k = .u1 ∨ φ k = .u2) := by
    intro h
    have := (S.zero_mem_iff hi1).2 h
    rw [← L.labels k hk] at this
    obtain ⟨w, hw, hfw⟩ := this
    exact h0 w hw hfw
  have hmem := S.idx_mem_of_pivot (i := σ k) hpiv
  rw [← L.labels k hk] at hmem
  obtain ⟨w, hw, hfw⟩ := hmem
  refine ⟨w, hw, fun k' hk' hwk' => ?_⟩
  have := L.labels k' hk' ▸ Set.mem_image_of_mem f hwk'
  rw [hfw] at this
  have := S.small_mem_first (hφ k' hk') (L.σ_range k' hk') hi1 hin this
  exact L.σ_inj hk' hk this

/-! ## The path criterion is necessary (both forms) -/

/-- **Path criterion** for the triangles avoiding the hub `z`: they are partitioned
into directed paths (`next` is injective and strictly decreases `rank`);
consecutive triangles meet at a corner lying on exactly those two triangles; and
the last triangle of each path has a private corner. -/
def PathCriterion (n : ℕ) (par : ℕ → ℕ) (z : ℕ) : Prop :=
  ∃ (next : ℕ → Option ℕ) (rank : ℕ → ℕ),
    (∀ k < n, z ∉ tri par k →
      (next k = none → ∃ w ∈ tri par k, ∀ k'' < n, w ∈ tri par k'' → k'' = k) ∧
      (∀ k', next k = some k' → k' < n ∧ z ∉ tri par k' ∧ rank k' < rank k ∧
        ∃ w ∈ tri par k, w ∈ tri par k' ∧ ∀ k'' < n, w ∈ tri par k'' → k'' = k ∨ k'' = k')) ∧
    (∀ k₁ < n, ∀ k₂ < n, ∀ k', next k₁ = some k' → next k₂ = some k' → k₁ = k₂)

/-- **Necessity of the path criterion.** If a pivot labelling (with either base
form at each index) gives the vertex `z` the label `0`, then the triangles
avoiding `z` satisfy the path criterion. -/
theorem path_criterion_of_labelling {n : ℕ} {par : ℕ → ℕ} {S : SkolemSeq n} {σ : ℕ → ℕ}
    {φ : ℕ → Form} {f : ℕ → ℕ} (L : PivotLabelling n par S σ φ f) (z : ℕ) (hz : z ≤ 2 * n)
    (hc : IsTriCactus n par) (hfz : f z = 0) : PathCriterion n par z := by
  classical
  have hvle : ∀ k < n, ∀ w ∈ tri par k, w ≤ 2 * n := by
    intro k hk w hw; rw [mem_tri] at hw; have := hc k hk; omega
  -- labels avoiding zero force pivots
  have piv : ∀ k < n, z ∉ tri par k → ∃ w ∈ tri par k, f w = σ k := by
    intro k hk hzk
    have hi1 : 1 ≤ σ k := (mem_Icc.1 (L.σ_range k hk)).1
    have hpiv : ¬ (φ k = .u1 ∨ φ k = .u2) := by
      intro h
      have := (S.zero_mem_iff hi1).2 h
      rw [← L.labels k hk] at this
      obtain ⟨w, hw, hfw⟩ := this
      have := L.f_inj (hvle k hk w hw) hz (hfw.trans hfz.symm)
      exact hzk (this ▸ hw)
    have hmem := S.idx_mem_of_pivot (i := σ k) hpiv
    rw [← L.labels k hk] at hmem
    obtain ⟨w, hw, hfw⟩ := hmem
    exact ⟨w, hw, hfw⟩
  let P : ℕ → ℕ → Prop := fun k k' => k' < n ∧ z ∉ tri par k' ∧ 2 * σ k' = σ k ∧
    ∃ w ∈ tri par k, w ∈ tri par k' ∧ f w = σ k
  let next : ℕ → Option ℕ := fun k => if h : ∃ k', P k k' then some (Classical.choose h) else none
  -- the only triangles through a vertex labelled `σ k`
  have only : ∀ k < n, ∀ w, f w = σ k → ∀ k'' < n, w ∈ tri par k'' → k'' = k ∨ 2 * σ k'' = σ k := by
    intro k hk w hfw k'' hk'' hwk''
    have := L.labels k'' hk'' ▸ Set.mem_image_of_mem f hwk''
    rw [hfw] at this
    have hσ := L.σ_range k hk
    rcases S.small_mem (L.σ_range k'' hk'') (mem_Icc.1 hσ).1 (mem_Icc.1 hσ).2 this with h | h
    · exact Or.inl (L.σ_inj hk'' hk h)
    · exact Or.inr h
  refine ⟨next, σ, fun k hk hzk => ⟨fun hnone => ?_, fun k' hk' => ?_⟩, ?_⟩
  · obtain ⟨w, hw, hfw⟩ := piv k hk hzk
    refine ⟨w, hw, fun k'' hk'' hwk'' => ?_⟩
    rcases only k hk w hfw k'' hk'' hwk'' with h | h
    · exact h
    exfalso
    -- `k''` avoids `z`: otherwise it is unshifted and cannot carry `σ k`
    have hzk'' : z ∉ tri par k'' := by
      intro hz''
      have h0 := L.labels k'' hk'' ▸ Set.mem_image_of_mem f hz''
      rw [hfz] at h0
      have hi1'' := (mem_Icc.1 (L.σ_range k'' hk'')).1
      have hu := (S.zero_mem_iff hi1'').1 h0
      have hw' := L.labels k'' hk'' ▸ Set.mem_image_of_mem f hwk''
      rw [hfw] at hw'
      have ha := S.a_pos (L.σ_range k'' hk'')
      have hin := (mem_Icc.1 (L.σ_range k hk)).2
      rcases hu with hu | hu <;> rw [hu] at hw' <;> simp [SkolemSeq.triple] at hw' <;> omega
    have : ∃ k', P k k' := ⟨k'', hk'', hzk'', h, w, hw, hwk'', hfw⟩
    simp only [next, this, dite_true] at hnone
    exact absurd hnone (by simp)
  · simp only [next] at hk'
    split at hk'
    · next h =>
      have hk'eq := Option.some.inj hk'
      have spec := Classical.choose_spec h
      rw [hk'eq] at spec
      obtain ⟨h1, h2, h3, w, hw, hw', hfw⟩ := spec
      have hi1 := (mem_Icc.1 (L.σ_range k' h1)).1
      refine ⟨h1, h2, by omega, w, hw, hw', fun k'' hk'' hwk'' => ?_⟩
      rcases only k hk w hfw k'' hk'' hwk'' with h | h
      · exact Or.inl h
      · exact Or.inr (L.σ_inj hk'' h1 (by omega))
    · exact absurd hk' (by simp)
  · intro k₁ hk₁ k₂ hk₂ k' h1 h2
    simp only [next] at h1 h2
    split at h1
    · split at h2
      · next e1 e2 =>
        have s1 := Classical.choose_spec e1
        have s2 := Classical.choose_spec e2
        rw [Option.some.inj h1] at s1
        rw [Option.some.inj h2] at s2
        exact L.σ_inj hk₁ hk₂ (s1.2.2.1.symm.trans s2.2.2.1)
      · exact absurd h2 (by simp)
    · exact absurd h1 (by simp)

/-- **Necessity (both forms).** If a cactus of order `n ≥ 12` with a vertex `z`
on at least `n - m` triangles (`4m ≤ n`) is pivot labelable, then the pendant
triangles satisfy the path criterion. -/
theorem path_criterion_necessary {n : ℕ} {par : ℕ → ℕ} (hc : IsTriCactus n par) (hn : 12 ≤ n)
    {m : ℕ} (hm : 4 * m ≤ n) (z : ℕ) (hz : z ≤ 2 * n) (hzw : n - m ≤ incidence n par z)
    (h : PivotLabelable n par) : PathCriterion n par z := by
  obtain ⟨S, σ, φ, f, L⟩ := h
  exact path_criterion_of_labelling L z hz hc (hub_label_zero L hn hm z hzw)

/-- **Necessity (standard form).** If such a cactus has a pivot labelling using only
the first base form and its pivots, every triangle avoiding `z` has a private
corner. -/
theorem private_corner_necessary {n : ℕ} {par : ℕ → ℕ} (hc : IsTriCactus n par) (hn : 12 ≤ n)
    {m : ℕ} (hm : 4 * m ≤ n) (z : ℕ) (hz : z ≤ 2 * n) (hzw : n - m ≤ incidence n par z)
    {S : SkolemSeq n} {σ : ℕ → ℕ} {φ : ℕ → Form} {f : ℕ → ℕ}
    (L : PivotLabelling n par S σ φ f) (hφ : ∀ k < n, φ k = .u1 ∨ φ k = .p1) :
    ∀ k < n, z ∉ tri par k → ∃ w ∈ tri par k, ∀ k' < n, w ∈ tri par k' → k' = k := by
  intro k hk hzk
  have hfz := hub_label_zero L hn hm z hzw
  refine first_form_private L hφ k hk (fun w hw hfw => hzk ?_)
  have hwle : w ≤ 2 * n := by rw [mem_tri] at hw; have := hc k hk; omega
  exact (L.f_inj hwle hz (hfw.trans hfz.symm)) ▸ hw

end RosaSkolemPivots
