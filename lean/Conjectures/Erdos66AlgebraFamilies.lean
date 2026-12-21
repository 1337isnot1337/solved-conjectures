module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraFamilies.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraOrder
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Section 2. A finite family of radicals can be dependent. We adjoin only a
maximal independent subfamily, and clear integer denominators for the rest.
-/

@[expose] public section

namespace Erdos66.Radicals

open Finset

def SquareMod (p n : ℕ) : Prop :=
  ∃ r : ZMod p, r ≠ 0 ∧ r ^ 2 = (n : ZMod p)

theorem Model.extend_split {M : Model} {p n : ℕ} [Fact p.Prime]
    (hn : NoSquare M.R n) (hp : 2 < p) (hs : M.Splits p) (hr : SquareMod p n) :
    (M.extend n hn).Splits p := by
  obtain ⟨r, hr0, hr2⟩ := hr
  obtain ⟨ev, he⟩ := hs
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  let ev' : Bool × M.J → Adjoin M.R n →+* ZMod p :=
    fun j ↦ if j.1 then qEval (ev j.2) r hr2
      else qEval (ev j.2) (-r) (by rw [neg_sq, hr2])
  refine ⟨ev', ?_⟩
  change ∀ x : Adjoin M.R n, (∀ j, ev' j x = 0) →
    ∀ b, (M.quadCoords n x b : ZMod p) = 0
  intro x hx
  have hh (j : M.J) : ev j x.re = 0 ∧ ev j x.im = 0 := by
    have ha : ev j x.re + r * ev j x.im = 0 := hx (true, j)
    have hb : ev j x.re + -r * ev j x.im = 0 := hx (false, j)
    rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hb
    rw [hb, ← two_mul] at ha
    have hi := (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h2)).resolve_left hr0
    exact ⟨by rw [hb, hi, mul_zero], hi⟩
  rintro ⟨a, b⟩
  cases a
  · exact he x.re (fun j ↦ (hh j).1) b
  · exact he x.im (fun j ↦ (hh j).2) b

variable {I : Type} (n : I → ℕ)

def Indep (s : Finset I) : Prop :=
  ∀ t ⊆ s, t.Nonempty → NoSquare ℤ (∏ i ∈ t, n i)

theorem family_tower {S : Finset I} (hS : Indep n S) (s : Finset I) (hs : s ⊆ S) :
    ∃ M : Model, ∃ v : I → M.R,
      (∀ i ∈ s, (v i) ^ 2 = (n i : M.R)) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → (∀ i ∈ s, SquareMod p (n i)) → M.Splits p) ∧
      ∀ t ⊆ S, Disjoint t s → t.Nonempty → NoSquare M.R (∏ i ∈ t, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Model.integers, fun _ ↦ 0, by simp, fun p _ _ _ ↦ Model.integers_split p,
      fun t ht _ hne ↦ hS t ht hne⟩
  | @insert i s hi ih =>
    obtain ⟨hiS, hsS⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨M, v, hv, hsplit, hns⟩ := ih hsS
    have hni : NoSquare M.R (n i) := by
      simpa using hns {i} (singleton_subset_iff.mpr hiS)
        (disjoint_singleton_left.mpr hi) (singleton_nonempty _)
    let v' : I → Adjoin M.R (n i) := fun j ↦
      if j = i then QuadraticAlgebra.omega else algebraMap M.R _ (v j)
    have hve : ∀ j ∈ insert i s, v' j ^ 2 = (n j : Adjoin M.R (n i)) := by
      intro j hj'
      rcases mem_insert.mp hj' with rfl | hj
      · simp [v', generator_sq]
      · have hji : j ≠ i := by rintro rfl; exact hi hj
        rw [show v' j = algebraMap M.R _ (v j) by simp [v', hji], ← map_pow, hv _ hj,
          map_natCast]
    refine ⟨M.extend (n i) hni, v', hve, ?_, ?_⟩
    · intro p h hp hr
      exact Model.extend_split hni hp (hsplit p hp (fun j hj ↦ hr j (mem_insert_of_mem hj)))
        (hr i (mem_insert_self _ _))
    · intro t ht hd hne
      obtain ⟨hi', hd'⟩ := disjoint_insert_right.mp hd
      have hn := hns (insert i t) (insert_subset hiS ht)
        (disjoint_insert_left.mpr ⟨hi, hd'⟩) (insert_nonempty _ _)
      rw [prod_insert hi'] at hn
      exact descend hni (hns t ht hd' hne) hn

theorem maximal_indep [Fintype I] [DecidableEq I] :
    ∃ S : Finset I, Indep n S ∧ ∀ i ∉ S, ¬Indep n (insert i S) := by
  classical
  let U := (univ : Finset I).powerset.filter (Indep n)
  have memU (s : Finset I) : s ∈ U ↔ Indep n s := by simp [U]
  have hU : U.Nonempty := by
    refine ⟨∅, (memU _).mpr ?_⟩
    intro t ht hne
    exact (hne.ne_empty (Finset.subset_empty.mp ht)).elim
  obtain ⟨S, hS, hmax⟩ := U.exists_max_image Finset.card hU
  refine ⟨S, (memU _).mp hS, ?_⟩
  intro i hi hs
  have hh := hmax _ ((memU _).mpr hs)
  rw [card_insert_of_notMem hi] at hh
  omega

theorem related [DecidableEq I] {S : Finset I} (hS : Indep n S) {i : I}
    (h : ¬Indep n (insert i S)) :
    ∃ t ⊆ S, ∃ x y : ℤ, y ≠ 0 ∧ x ^ 2 = ((n i * ∏ j ∈ t, n j : ℕ) : ℤ) * y ^ 2 := by
  unfold Indep NoSquare at h
  push Not at h
  obtain ⟨t, ht, hne, x, y, hy, he⟩ := h
  have hi : i ∈ t := by
    by_contra hh
    apply hS t (fun j hj ↦ (mem_insert.mp (ht hj)).resolve_left
      (by rintro rfl; exact hh hj)) hne x y hy he
  refine ⟨t.erase i, ?_, x, y, hy, ?_⟩
  · intro j hj
    exact (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  · rwa [mul_prod_erase t n hi]

theorem family [Fintype I] (hpos : ∀ i, 0 < n i) :
    ∃ M : Model, ∃ β : I → M.R, ∃ b : I → ℤ,
      (∀ i, b i ≠ 0 ∧ β i ^ 2 = (n i : M.R) * (b i : M.R) ^ 2) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → (∀ i, SquareMod p (n i)) → M.Splits p) := by
  classical
  obtain ⟨S, hS, hmax⟩ := maximal_indep n
  obtain ⟨M, v, hv, hsplit, _⟩ := family_tower n hS S (Subset.refl _)
  have hs (i : I) :
      ∃ β : M.R, ∃ b : ℤ, b ≠ 0 ∧ β ^ 2 = (n i : M.R) * (b : M.R) ^ 2 := by
    by_cases hi : i ∈ S
    · exact ⟨v i, 1, one_ne_zero, by simpa using hv i hi⟩
    obtain ⟨t, ht, x, y, hy, he⟩ := related n hS (hmax i hi)
    let N := ∏ j ∈ t, n j
    have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ (hpos j).ne')
    have hprod : (∏ j ∈ t, v j) ^ 2 = (N : M.R) := by
      unfold N
      rw [← prod_pow, Nat.cast_prod]
      exact prod_congr rfl fun j hj ↦ hv j (ht hj)
    have hx : (x : M.R) ^ 2 = (n i : M.R) * (N : M.R) * (y : M.R) ^ 2 := by
      change x ^ 2 = ((n i * N : ℕ) : ℤ) * y ^ 2 at he
      simpa only [Int.cast_pow, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        using congrArg (Int.cast : ℤ → M.R) he
    refine ⟨(x : M.R) * ∏ j ∈ t, v j, y * (N : ℤ),
      mul_ne_zero hy (Int.ofNat_ne_zero.mpr hn), ?_⟩
    rw [mul_pow, hx, hprod, Int.cast_mul, Int.cast_natCast]
    ring
  choose β b hb using hs
  exact ⟨M, β, b, hb, fun p _ hp h ↦ hsplit p hp (fun i _ ↦ h i)⟩

end Erdos66.Radicals
