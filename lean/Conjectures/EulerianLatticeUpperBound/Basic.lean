import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Eulerian lattices

An Eulerian lattice is a finite graded lattice in which every interval `[x, y]` with `x < y`
has as many elements of even rank as of odd rank.  This file contains the definition, the
numbers `f_k`, a constructor from finite meet-semilattices with a top, and Lemma 8.
-/

namespace EulerianLatticeUpperBound

open Finset

universe u

/-- A finite graded lattice in which every interval with more than one element has as many
elements of even rank as of odd rank. -/
structure EulerianLattice where
  /-- the elements -/
  carrier : Type u
  [lattice : Lattice carrier]
  [boundedOrder : BoundedOrder carrier]
  [fintype : Fintype carrier]
  /-- the rank function -/
  rank : carrier → ℕ
  rank_bot : rank ⊥ = 0
  rank_covBy : ∀ x y, x ⋖ y → rank y = rank x + 1
  eulerian : ∀ x y, x < y →
    Nat.card {z // x ≤ z ∧ z ≤ y ∧ Even (rank z)} = Nat.card {z // x ≤ z ∧ z ≤ y ∧ Odd (rank z)}

attribute [instance] EulerianLattice.lattice EulerianLattice.boundedOrder EulerianLattice.fintype

namespace EulerianLattice

/-- The rank of the lattice, i.e. the rank of its top element. -/
def topRank (L : EulerianLattice.{u}) : ℕ := L.rank ⊤

/-- `f_k(L)` is the number of elements of rank `k + 1`. -/
noncomputable def f (L : EulerianLattice.{u}) (k : ℕ) : ℕ := Nat.card {x : L.carrier // L.rank x = k + 1}

end EulerianLattice

/-! ### Signs and sums -/

/-- The sign `(-1)^n`. -/
def sg (n : ℕ) : ℤ := (-1) ^ n

lemma sg_succ (n : ℕ) : sg (n + 1) = -sg n := by simp [sg, pow_succ]
lemma sg_add (m n : ℕ) : sg (m + n) = sg m * sg n := by simp [sg, pow_add]
lemma sg_ne (n : ℕ) : sg n ≠ 0 := by simp [sg]

lemma sum_sg {α : Type*} (s : Finset α) (r : α → ℕ) :
    ∑ z ∈ s, sg (r z) = (#{z ∈ s | Even (r z)} : ℤ) - #{z ∈ s | Odd (r z)} := by
  classical
  have h : ∀ z ∈ s, sg (r z) = (if Even (r z) then (1 : ℤ) else 0) - (if Odd (r z) then 1 else 0) := by
    intro z _
    rcases Nat.even_or_odd (r z) with h | h
    · simp [sg, h, Nat.not_odd_iff_even.2 h]
    · simp [sg, h, Nat.not_even_iff_odd.2 h]
  rw [sum_congr rfl h, sum_sub_distrib]
  simp

lemma card_even_odd_iff {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (r : α → ℕ) :
    Nat.card {z // p z ∧ Even (r z)} = Nat.card {z // p z ∧ Odd (r z)} ↔
      ∑ z with p z, sg (r z) = 0 := by
  classical
  rw [sum_sg, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, filter_filter, filter_filter]
  omega

/-! ### Construction from a meet-semilattice -/

section mk'

variable {α : Type u} [SemilatticeInf α] [BoundedOrder α] [Fintype α]

/-- A finite meet-semilattice with a top is a lattice. -/
noncomputable abbrev latticeOfInf (α : Type u) [SemilatticeInf α] [BoundedOrder α] [Fintype α] :
    Lattice α := by
  classical
  exact
  { ‹SemilatticeInf α› with
    sup := fun a b => (univ.filter fun c : α => a ≤ c ∧ b ≤ c).inf id
    le_sup_left := fun a b => by
      refine Finset.le_inf (f := id) fun c hc => ?_
      exact (mem_filter.1 hc).2.1
    le_sup_right := fun a b => by
      refine Finset.le_inf (f := id) fun c hc => ?_
      exact (mem_filter.1 hc).2.2
    sup_le := fun a b c h1 h2 =>
      Finset.inf_le (s := univ.filter fun c : α => a ≤ c ∧ b ≤ c) (f := id)
        (mem_filter.2 ⟨mem_univ c, h1, h2⟩) }

/-- Constructor: a strictly monotone rank function without gaps on a finite meet-semilattice
with a top, such that all alternating interval sums vanish. -/
noncomputable def EulerianLattice.ofInf (α : Type u) [SemilatticeInf α] [BoundedOrder α]
    [Fintype α] [DecidableLE α] (rank : α → ℕ) (h0 : rank ⊥ = 0) (hs : StrictMono rank)
    (hgap : ∀ x y, x < y → rank x + 1 < rank y → ∃ z, x < z ∧ z < y)
    (he : ∀ x y, x < y → ∑ z with x ≤ z ∧ z ≤ y, sg (rank z) = 0) : EulerianLattice.{u} :=
  letI := latticeOfInf α
  { carrier := α
    rank := rank
    rank_bot := h0
    rank_covBy := by
      intro x y h
      have h1 := hs h.lt
      by_contra h2
      obtain ⟨z, hz, hz'⟩ := hgap x y h.lt (by omega)
      exact h.2 hz hz'
    eulerian := by
      intro x y h
      have := (card_even_odd_iff (fun z => x ≤ z ∧ z ≤ y) rank).2 (he x y h)
      simpa only [and_assoc] using this }

end mk'

/-! ### First properties -/

namespace EulerianLattice

variable (L : EulerianLattice.{u})

lemma rank_strictMono : StrictMono L.rank := by
  classical
  have key : ∀ n : ℕ, ∀ x y : L.carrier, #{z | x ≤ z ∧ z ≤ y} = n → x < y →
      L.rank x < L.rank y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hn h
      by_cases hc : x ⋖ y
      · rw [L.rank_covBy x y hc]; omega
      · obtain ⟨z, h1, h2⟩ := exists_lt_lt_of_not_covBy h hc
        have c1 : #{w | x ≤ w ∧ w ≤ z} < n := by
          rw [← hn]
          apply card_lt_card
          refine ⟨fun w hw => ?_, fun hh => ?_⟩
          · simp only [mem_filter, mem_univ, true_and] at hw ⊢
            exact ⟨hw.1, hw.2.trans h2.le⟩
          · have := hh (mem_filter.2 ⟨mem_univ y, h.le, le_rfl⟩)
            simp only [mem_filter, mem_univ, true_and] at this
            exact absurd this.2 h2.not_ge
        have c2 : #{w | z ≤ w ∧ w ≤ y} < n := by
          rw [← hn]
          apply card_lt_card
          refine ⟨fun w hw => ?_, fun hh => ?_⟩
          · simp only [mem_filter, mem_univ, true_and] at hw ⊢
            exact ⟨h1.le.trans hw.1, hw.2⟩
          · have := hh (mem_filter.2 ⟨mem_univ x, le_rfl, h.le⟩)
            simp only [mem_filter, mem_univ, true_and] at this
            exact absurd this.1 h1.not_ge
        exact (ih _ c1 x z rfl h1).trans (ih _ c2 z y rfl h2)
  exact fun x y h => key _ x y rfl h

lemma rank_le {x y : L.carrier} (h : x ≤ y) : L.rank x ≤ L.rank y := L.rank_strictMono.monotone h

lemma eq_of_le_of_rank {x y : L.carrier} (h : x ≤ y) (hr : L.rank y ≤ L.rank x) : x = y := by
  rcases h.eq_or_lt with h | h
  · exact h
  · exact absurd (L.rank_strictMono h) (by omega)

lemma exists_covBy {x y : L.carrier} (h : x < y) : ∃ z, x ⋖ z ∧ z ≤ y := by
  classical
  obtain ⟨z, hz, hm⟩ := exists_min_image (univ.filter fun z => x < z ∧ z ≤ y) L.rank
    ⟨y, by simp [h]⟩
  simp only [mem_filter, mem_univ, true_and] at hz hm
  refine ⟨z, ⟨hz.1, fun w h1 h2 => ?_⟩, hz.2⟩
  exact absurd (L.rank_strictMono h2) (by have := hm w ⟨h1, h2.le.trans hz.2⟩; omega)

lemma sum_interval [DecidableLE L.carrier] {x y : L.carrier} (h : x < y) :
    ∑ z with x ≤ z ∧ z ≤ y, sg (L.rank z) = 0 := by
  refine (card_even_odd_iff (fun z => x ≤ z ∧ z ≤ y) L.rank).1 ?_
  simpa only [and_assoc] using L.eulerian x y h

/-- An interval of length two has exactly two elements in the middle. -/
lemma card_middle [DecidableLE L.carrier] {x y : L.carrier} (h : x ≤ y)
    (hr : L.rank y = L.rank x + 2) :
    #{z | x ≤ z ∧ z ≤ y ∧ L.rank z = L.rank x + 1} = 2 := by
  classical
  have hxy : x < y := lt_of_le_of_ne h (by rintro rfl; omega)
  have e : (univ.filter fun z => x ≤ z ∧ z ≤ y) =
      insert x (insert y (univ.filter fun z => x ≤ z ∧ z ≤ y ∧ L.rank z = L.rank x + 1)) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      have r1 := L.rank_le h1
      have r2 := L.rank_le h2
      by_cases hz : L.rank z = L.rank x + 1
      · exact Or.inr (Or.inr ⟨h1, h2, hz⟩)
      · by_cases hz' : L.rank z = L.rank x
        · exact Or.inl (L.eq_of_le_of_rank h1 hz'.le).symm
        · exact Or.inr (Or.inl (L.eq_of_le_of_rank h2 (by omega)))
    · rintro (rfl | rfl | ⟨h1, h2, -⟩)
      exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩, ⟨h1, h2⟩]
  have s := L.sum_interval hxy
  rw [e, sum_insert, sum_insert, sum_congr rfl
    (g := fun _ => - sg (L.rank x)), sum_const, hr] at s
  · have : sg (L.rank x + 2) = sg (L.rank x) := by rw [sg_add]; simp [sg]
    rw [this, nsmul_eq_mul] at s
    have h3 : sg (L.rank x) * (2 - (#{z | x ≤ z ∧ z ≤ y ∧ L.rank z = L.rank x + 1} : ℤ)) = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (sg_ne _)
    · omega
  · intro z hz
    rw [(mem_filter.1 hz).2.2.2, sg_succ]
  · simp [hr]
  · simp [hxy.ne]

/-! ### Lemma 8 -/

/-- The elements of corank one in `[x, y]`. -/
def coatoms [DecidableLE L.carrier] (y x : L.carrier) : Finset L.carrier :=
  {z | x ≤ z ∧ z ≤ y ∧ L.rank z + 1 = L.rank y}

lemma coatoms_ssubset [DecidableLE L.carrier] (y : L.carrier) :
    ∀ n : ℕ, ∀ x x' : L.carrier, L.rank y = L.rank x + n → x ⋖ x' → x' ≤ y →
      L.coatoms y x' ⊂ L.coatoms y x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x x' hn hc hy
    have hsub : L.coatoms y x' ⊆ L.coatoms y x := by
      intro z hz
      simp only [coatoms, mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hc.le.trans hz.1, hz.2⟩
    refine lt_of_le_of_ne hsub fun heq => ?_
    have r1 := L.rank_covBy x x' hc
    rcases hy.eq_or_lt with rfl | hlt
    · have : x ∈ L.coatoms x' x := by simp [coatoms, r1, hc.le]
      rw [← heq] at this
      simp only [coatoms, mem_filter, mem_univ, true_and] at this
      exact absurd this.1 hc.lt.not_ge
    · obtain ⟨w, hw, hwy⟩ := L.exists_covBy hlt
      have r2 := L.rank_covBy x' w hw
      have r3 := L.rank_le hwy
      have hcard := L.card_middle (hc.le.trans hw.le) (by omega : L.rank w = L.rank x + 2)
      obtain ⟨z, hz, hzx⟩ := exists_mem_ne (by omega : 1 < #{z | x ≤ z ∧ z ≤ w ∧
        L.rank z = L.rank x + 1}) x'
      simp only [mem_filter, mem_univ, true_and] at hz
      obtain ⟨z1, z2, z3⟩ := hz
      have hxz : x ⋖ z := ⟨lt_of_le_of_ne z1 (by rintro rfl; omega), fun v h1 h2 => by
        have := L.rank_strictMono h1; have := L.rank_strictMono h2; omega⟩
      have hzw : z ⋖ w := ⟨lt_of_le_of_ne z2 (by rintro rfl; omega), fun v h1 h2 => by
        have := L.rank_strictMono h1; have := L.rank_strictMono h2; omega⟩
      have hsup : x' ⊔ z = w := by
        refine L.eq_of_le_of_rank (sup_le hw.le z2) ?_
        have h1 : x' < x' ⊔ z := by
          refine lt_of_le_of_ne le_sup_left fun h => hzx ?_
          exact L.eq_of_le_of_rank (by rw [h]; exact le_sup_right) (by omega)
        have := L.rank_strictMono h1
        omega
      have hlt' := ih (n - 1) (by omega) z w (by omega) hzw hwy
      refine hlt'.2 fun v hv => ?_
      have hv' : v ∈ L.coatoms y x := by
        simp only [coatoms, mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨z1.trans hv.1, hv.2⟩
      rw [← heq] at hv'
      simp only [coatoms, mem_filter, mem_univ, true_and] at hv hv' ⊢
      exact ⟨hsup ▸ sup_le hv'.1 hv.1, hv.2⟩

lemma card_coatoms [DecidableLE L.carrier] (y : L.carrier) :
    ∀ n : ℕ, ∀ x : L.carrier, L.rank y = L.rank x + n → x ≤ y → n ≤ #(L.coatoms y x) := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro x hr hxy
    have hlt : x < y := lt_of_le_of_ne hxy (by rintro rfl; omega)
    obtain ⟨z, hz, hzy⟩ := L.exists_covBy hlt
    have h1 := L.rank_covBy x z hz
    have h2 := ih z (by omega) hzy
    have h3 := card_lt_card (L.coatoms_ssubset y _ x z hr hz hzy)
    omega

/-- Lemma 8 for the interval below `y`: at least `rank y` elements of rank `rank y - 1`. -/
lemma rank_le_card_below [DecidableLE L.carrier] (y : L.carrier) :
    L.rank y ≤ #{z | z ≤ y ∧ L.rank z + 1 = L.rank y} := by
  have := L.card_coatoms y (L.rank y) ⊥ (by rw [L.rank_bot]; omega) bot_le
  simpa [coatoms] using this

/-- **Lemma 8.** An Eulerian lattice of rank `r ≥ 1` has at least `r` elements of
rank `r - 1`. -/
theorem lemma_8 (r : ℕ) (hr : 1 ≤ r) (h : L.topRank = r) :
    r ≤ Nat.card {x : L.carrier // L.rank x = r - 1} := by
  classical
  have := L.rank_le_card_below ⊤
  unfold topRank at h
  rw [h] at this
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine this.trans (card_le_card fun z hz => ?_)
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  omega

lemma f_eq_card (k : ℕ) : L.f k = #{x : L.carrier | L.rank x = k + 1} := by
  rw [f, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma rank_le_topRank (x : L.carrier) : L.rank x ≤ L.topRank := L.rank_le le_top

lemma eq_top_iff_rank (x : L.carrier) : x = ⊤ ↔ L.rank x = L.topRank :=
  ⟨fun h => by rw [h]; rfl, fun h => L.eq_of_le_of_rank le_top h.ge⟩

end EulerianLattice

end EulerianLatticeUpperBound
