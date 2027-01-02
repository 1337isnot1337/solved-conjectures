import Mathlib.Data.Finset.Sym
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sets without uniquely represented sums: definitions and rational rigidity

An *admissible* set is a nonempty finite set `A` in an additive group such that every unordered
pair `{a, b}` of elements of `A` (repetition allowed) has a different unordered pair `{c, d}` of
elements of `A` with `c + d = a + b`.  The quantity `m p` is the least cardinality of an
admissible subset of `ZMod p` with at least two elements (Green's Problem 27).

A *row system* chooses, for every unordered pair `q` of elements of `A`, a different pair `μ q`
of elements of `A` with the same sum.  The written proof uses a sum-preserving fixed-point-free
bijection; every statement below holds for an arbitrary row system, so in particular for those.

The main result of this file is the rigidity fact of Section 1 of the written proof: on an
inclusion-minimal admissible set, every solution with values in an ordered field (in particular `ℚ` or `ℝ`) of the row equations
`z a + z b = z c + z d` is constant, because the set where a solution is maximal is admissible.
-/

open Finset

namespace Green27NoUniqueSums

section Pairs

variable {G : Type*}

/-- The sum `a + b` of an unordered pair `s(a, b)`. -/
def pairSum [AddCommMagma G] (q : Sym2 G) : G :=
  Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩ q

@[simp] theorem pairSum_mk [AddCommMagma G] (a b : G) : pairSum s(a, b) = a + b := rfl

/-- The value `z a + z b` of a function on an unordered pair `s(a, b)`. -/
def zsum {R : Type*} [AddCommMonoid R] (z : G → R) (q : Sym2 G) : R :=
  Sym2.lift ⟨fun a b => z a + z b, fun _ _ => add_comm _ _⟩ q

@[simp] theorem zsum_mk {R : Type*} [AddCommMonoid R] (z : G → R) (a b : G) :
    zsum z s(a, b) = z a + z b := rfl

/-- The multiplicity of `x` in the unordered pair `q` (`0`, `1` or `2`). -/
def cnt [DecidableEq G] (q : Sym2 G) (x : G) : ℤ :=
  Sym2.lift ⟨fun a b => (if a = x then 1 else 0) + (if b = x then 1 else 0),
    fun _ _ => add_comm _ _⟩ q

@[simp] theorem cnt_mk [DecidableEq G] (a b x : G) :
    cnt s(a, b) x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := rfl

theorem sym2_exists_mk (q : Sym2 G) : ∃ a b : G, q = s(a, b) :=
  Sym2.ind (f := fun q => ∃ a b : G, q = s(a, b)) (fun a b => ⟨a, b, rfl⟩) q

theorem cnt_nonneg [DecidableEq G] (q : Sym2 G) (x : G) : 0 ≤ cnt q x := by
  obtain ⟨a, b, rfl⟩ := sym2_exists_mk q
  simp only [cnt_mk]; split_ifs <;> norm_num

/-- Summing the multiplicities against `z` over a set containing the pair gives `zsum`. -/
theorem sum_cnt_mul [DecidableEq G] {R : Type*} [CommRing R] (s : Finset G) (z : G → R) (a b : G)
    (ha : a ∈ s) (hb : b ∈ s) :
    ∑ x ∈ s, (cnt s(a, b) x : R) * z x = z a + z b := by
  simp only [cnt_mk, Int.cast_add, add_mul, sum_add_distrib]
  simp [ha, hb]

theorem sum_cnt_le_two [DecidableEq G] (q : Sym2 G) (s : Finset G) : ∑ x ∈ s, cnt q x ≤ 2 := by
  obtain ⟨a, b, rfl⟩ := sym2_exists_mk q
  simp only [cnt_mk, sum_add_distrib]
  have h1 : ∑ x ∈ s, (if a = x then (1 : ℤ) else 0) ≤ 1 := by
    rw [sum_ite_eq]; split_ifs <;> norm_num
  have h2 : ∑ x ∈ s, (if b = x then (1 : ℤ) else 0) ≤ 1 := by
    rw [sum_ite_eq]; split_ifs <;> norm_num
  linarith

theorem cnt_le_one_of_ne [DecidableEq G] {a b : G} (hab : a ≠ b) (x : G) : cnt s(a, b) x ≤ 1 := by
  simp only [cnt_mk]
  by_cases h1 : a = x
  · have h2 : ¬ b = x := fun h2 => hab (h1.trans h2.symm)
    simp [h1, h2]
  · split_ifs <;> norm_num

end Pairs

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Admissible sets: nonempty, and every unordered pair has a different unordered pair with the
same sum (a pair may repeat an element). -/
def Admissible (A : Finset G) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c + d = a + b ∧ s(c, d) ≠ s(a, b)

/-- Inclusion-minimal admissible sets. -/
def IsMinimalAdmissible (A : Finset G) : Prop :=
  Admissible A ∧ ∀ B ⊆ A, Admissible B → B = A

/-- A row system on `A`: for every unordered pair of elements of `A` a different unordered pair
of elements of `A` with the same sum. -/
structure RowSystem (A : Finset G) where
  /-- The chosen partner of each pair. -/
  μ : Sym2 G → Sym2 G
  mapsTo : ∀ q ∈ A.sym2, μ q ∈ A.sym2
  sum_eq : ∀ q ∈ A.sym2, pairSum (μ q) = pairSum q
  ne_self : ∀ q ∈ A.sym2, μ q ≠ q

omit [DecidableEq G] in
theorem exists_rowSystem {A : Finset G} (hA : Admissible A) : Nonempty (RowSystem A) := by
  classical
  have key : ∀ q ∈ A.sym2, ∃ q' ∈ A.sym2, pairSum q' = pairSum q ∧ q' ≠ q := by
    intro q hq
    obtain ⟨a, b, rfl⟩ := sym2_exists_mk q
    rw [mk_mem_sym2_iff] at hq
    obtain ⟨c, hc, d, hd, hsum, hne⟩ := hA.2 a hq.1 b hq.2
    exact ⟨s(c, d), mk_mem_sym2_iff.2 ⟨hc, hd⟩, by simpa using hsum, hne⟩
  choose! μ hμA hμs hμne using key
  exact ⟨⟨μ, hμA, hμs, hμne⟩⟩

/-- An admissible set has an element different from any given element. -/
theorem Admissible.exists_ne {A : Finset G} (hA : Admissible A) (x : G) : ∃ a ∈ A, a ≠ x := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hA.1
  obtain ⟨c, hc, d, hd, -, hne⟩ := hA.2 a ha a ha
  exact hne (by rw [h c hc, h d hd, h a ha])

theorem Admissible.two_le_card {A : Finset G} (hA : Admissible A) : 2 ≤ A.card := by
  obtain ⟨a, ha⟩ := hA.1
  obtain ⟨b, hb, hba⟩ := hA.exists_ne a
  have : ({a, b} : Finset G) ⊆ A := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have h2 : ({a, b} : Finset G).card = 2 := card_pair (Ne.symm hba)
  exact h2 ▸ card_le_card this

/-- Admissibility is invariant under translation. -/
theorem Admissible.image_add {A : Finset G} (hA : Admissible A) (t : G) :
    Admissible (A.image (· + t)) := by
  refine ⟨hA.1.image _, ?_⟩
  simp only [mem_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, d, hd, hsum, hne⟩ := hA.2 a ha b hb
  refine ⟨c + t, ⟨c, hc, rfl⟩, d + t, ⟨d, hd, rfl⟩, by rw [add_add_add_comm, hsum,
    add_add_add_comm], fun h => hne ?_⟩
  have hinj : Function.Injective (· + t : G → G) := add_left_injective t
  apply Sym2.map.injective hinj
  simpa [Sym2.map_mk] using h

theorem image_add_image_add (A : Finset G) (t : G) :
    (A.image (· + t)).image (· + -t) = A := by
  rw [image_image]; convert image_id (s := A) using 2; ext x; simp

theorem IsMinimalAdmissible.image_add {A : Finset G} (hA : IsMinimalAdmissible A) (t : G) :
    IsMinimalAdmissible (A.image (· + t)) := by
  refine ⟨hA.1.image_add t, fun B hB hBad => ?_⟩
  have h1 : B.image (· + -t) ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (hB hy)
    simpa using ha
  have h2 := hA.2 _ h1 (hBad.image_add (-t))
  rw [← h2, image_image]; convert (image_id (s := B)).symm using 2; ext x; simp

theorem card_image_add (A : Finset G) (t : G) : (A.image (· + t)).card = A.card :=
  card_image_of_injective _ (add_left_injective t)

/-- Translating an admissible set so that it contains `0`. -/
theorem IsMinimalAdmissible.exists_translate_zero {A : Finset G} (hA : IsMinimalAdmissible A) :
    ∃ A' : Finset G, IsMinimalAdmissible A' ∧ (0 : G) ∈ A' ∧ A'.card = A.card := by
  obtain ⟨a, ha⟩ := hA.1.1
  exact ⟨A.image (· + -a), hA.image_add (-a), mem_image.2 ⟨a, ha, by simp⟩, card_image_add _ _⟩

omit [DecidableEq G] in
/-- An admissible set of least cardinality is inclusion-minimal. -/
theorem isMinimalAdmissible_of_card_le {A : Finset G} (hA : Admissible A)
    (hmin : ∀ B : Finset G, Admissible B → A.card ≤ B.card) : IsMinimalAdmissible A :=
  ⟨hA, fun B hB hBad => eq_of_subset_of_card_le hB (hmin B hBad)⟩

/-! ### Rational rigidity -/

section Rigidity

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq G] in
/-- **Rigidity (Section 1).**  On an inclusion-minimal admissible set, every solution of the row
equations with values in an ordered field is constant. -/
theorem rigidity {A : Finset G} (hA : IsMinimalAdmissible A) (R : RowSystem A) (z : G → K)
    (hz : ∀ q ∈ A.sym2, zsum z (R.μ q) = zsum z q) : ∀ a ∈ A, ∀ b ∈ A, z a = z b := by
  classical
  have hne := hA.1.1
  set mx := A.sup' hne z with hmx
  set M := A.filter (fun x => z x = mx) with hM
  have hle : ∀ x ∈ A, z x ≤ mx := fun x hx => le_sup' z hx
  have hMne : M.Nonempty := by
    obtain ⟨x, hx, hxm⟩ := exists_mem_eq_sup' hne z
    exact ⟨x, mem_filter.2 ⟨hx, hxm.symm⟩⟩
  have hMad : Admissible M := by
    refine ⟨hMne, fun a ha b hb => ?_⟩
    rw [mem_filter] at ha hb
    have hq : s(a, b) ∈ A.sym2 := mk_mem_sym2_iff.2 ⟨ha.1, hb.1⟩
    obtain ⟨c, d, hcd⟩ := sym2_exists_mk (R.μ s(a, b))
    have hmem := R.mapsTo _ hq
    have hs := R.sum_eq _ hq
    have hzz := hz _ hq
    have hn := R.ne_self _ hq
    rw [hcd] at hmem hs hzz hn
    rw [mk_mem_sym2_iff] at hmem
    simp only [zsum_mk, pairSum_mk] at hzz hs
    have hc := hle c hmem.1
    have hd := hle d hmem.2
    refine ⟨c, mem_filter.2 ⟨hmem.1, ?_⟩, d, mem_filter.2 ⟨hmem.2, ?_⟩, hs, hn⟩
    · linarith [ha.2, hb.2]
    · linarith [ha.2, hb.2]
  have hMA : M = A := hA.2 M (filter_subset _ _) hMad
  intro a ha b hb
  have ha' : a ∈ M := hMA ▸ ha
  have hb' : b ∈ M := hMA ▸ hb
  rw [mem_filter] at ha' hb'
  rw [ha'.2, hb'.2]

end Rigidity

/-! ### The quantity `m p` -/

/-- Green's `m(p)`: the least cardinality of an admissible subset of `ZMod p` with at least two
elements (`0` if there is none; for odd primes the whole group is admissible, see
`admissible_univ`). -/
noncomputable def m (p : ℕ) : ℕ :=
  sInf {k | ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ Admissible A ∧ A.card = k}

theorem two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- For an odd prime `p` the whole group `ZMod p` is admissible. -/
theorem admissible_univ {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    Admissible (Finset.univ : Finset (ZMod p)) := by
  refine ⟨univ_nonempty, fun a _ b _ => ?_⟩
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2' := two_ne_zero_zmod h2
  by_cases h : b = a + 1
  · refine ⟨a + 2, mem_univ _, b - 2, mem_univ _, by ring, fun he => ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨he1, -⟩ | ⟨he1, -⟩
    · exact h2' (by simpa using he1)
    · rw [h] at he1
      exact h1 (by linear_combination he1)
  · refine ⟨a + 1, mem_univ _, b - 1, mem_univ _, by ring, fun he => ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨he1, -⟩ | ⟨he1, -⟩
    · exact h1 (by simp at he1)
    · exact h he1.symm

/-- For an odd prime, `m p` is attained by an admissible set, and it is at most the size of every
admissible set. -/
theorem exists_admissible_card_eq_m {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ A : Finset (ZMod p), Admissible A ∧ A.card = m p ∧
      ∀ B : Finset (ZMod p), Admissible B → m p ≤ B.card := by
  have hne : {k | ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ Admissible A ∧ A.card = k}.Nonempty :=
    ⟨_, univ, (admissible_univ h2).two_le_card, admissible_univ h2, rfl⟩
  obtain ⟨A, -, hA, hcard⟩ := Nat.sInf_mem hne
  exact ⟨A, hA, hcard, fun B hB => Nat.sInf_le ⟨B, hB.two_le_card, hB, rfl⟩⟩

/-- For an odd prime, some inclusion-minimal admissible subset of `ZMod p` containing `0` has
exactly `m p` elements. -/
theorem exists_minimal_card_eq_m {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ A : Finset (ZMod p), IsMinimalAdmissible A ∧ (0 : ZMod p) ∈ A ∧ A.card = m p := by
  obtain ⟨A, hA, hcard, hmin⟩ := exists_admissible_card_eq_m h2
  obtain ⟨A', hA', h0, hc⟩ :=
    (isMinimalAdmissible_of_card_le hA (fun B hB => hcard ▸ hmin B hB)).exists_translate_zero
  exact ⟨A', hA', h0, hc.trans hcard⟩

end Green27NoUniqueSums
