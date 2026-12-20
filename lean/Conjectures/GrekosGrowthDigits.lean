import Conjectures.GrekosGrowthBlock
import Mathlib.Data.Int.ModEq

/-! Digits in a block with place values X, XM, … . Strict prefixes
have no exceptions. The actual restriction permits two exceptions in
the whole block. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

namespace Block
variable {P : Set ℕ} {h m n R X M L i j a b V : ℕ} {B : Finset ℕ}

structure Alphabet (h M : ℕ) (B : Finset ℕ) : Prop where
  large : 8*h < M
  lt : ∀ β ∈ B, β < M
  zero : 0 ∈ B
  full : ∀ t : ℕ, ∃ β : Fin (h-1) → ℕ, (∀ k, β k ∈ B) ∧ (∑ k, β k) ≡ t [MOD M]
  exclude : ∀ x y : Fin (h-2) → ℕ, (∀ k, x k ∈ B) → (∀ k, y k ∈ B) → ∀ t : ℤ,
    2*h ≤ t → t ≤ 6*h → ¬ ((∑ k, (x k : ℤ)) - ∑ k, (y k : ℤ) ≡ t [ZMOD M])

theorem Alphabet.pos (s : Alphabet h M B) : 0 < M := s.lt 0 s.zero

def place (X M j : ℕ) := X*M^j

def digit (X M j x : ℕ) := x / place X M j % M

def strict (P : Set ℕ) (X M : ℕ) (B : Finset ℕ) (i : ℕ) :=
  {x | x ∈ P ∧ ∀ j < i, digit X M j x ∈ B}

def bad (X M : ℕ) (B : Finset ℕ) (L x : ℕ) :=
  (range L).filter (fun j => digit X M j x ∉ B)

def ordinary (P : Set ℕ) (X M : ℕ) (B : Finset ℕ) (L : ℕ) :=
  {x | x ∈ P ∧ (bad X M B L x).card ≤ 2}

@[simp] theorem place_zero (X M : ℕ) : place X M 0 = X := by simp [place]

theorem place_succ (X M i : ℕ) : place X M (i+1) = place X M i * M := by
  rw [place,place,pow_succ,mul_assoc]

theorem place_pos (hx : 0 < X) (hm : 0 < M) (i : ℕ) : 0 < place X M i :=
  Nat.mul_pos hx (Nat.pow_pos hm)

theorem place_dvd (hij : i ≤ j) : place X M i ∣ place X M j :=
  Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hij)

theorem place_le (hm : 0 < M) (hij : i ≤ j) : place X M i ≤ place X M j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hij)

theorem start_le (hm : 0 < M) (i : ℕ) : X ≤ place X M i := by
  simpa only [place_zero] using place_le (X:=X) hm (Nat.zero_le i)

theorem start_dvd (i : ℕ) : X ∣ place X M i := dvd_mul_right X _

theorem quotient_congruent (e : a ≡ b [MOD V*M]) : a/V ≡ b/V [MOD M] := by
  rw [Nat.ModEq,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  exact congrArg (· / V) e

theorem digit_congruent (hij : j < i) (e : a ≡ b [MOD place X M i]) :
    digit X M j a = digit X M j b :=
  quotient_congruent (e.of_dvd (by rw [← place_succ]; exact place_dvd hij))

theorem digit_small (hx : n < place X M j) : digit X M j n = 0 := by
  simp [digit,Nat.div_eq_of_lt hx]

theorem digit_add (hv : 0 < place X M i) (ha : a < place X M i) (hb : b < M) :
    digit X M i (a + place X M i*b) = b := by
  rw [digit,Nat.add_mul_div_left _ _ hv,Nat.div_eq_of_lt ha,zero_add,Nat.mod_eq_of_lt hb]

theorem bad_periodic (e : a ≡ b [MOD place X M L]) :
    bad X M B L a = bad X M B L b := by
  refine filter_congr fun j hj => ?_
  rw [digit_congruent (mem_range.mp hj) e]

theorem bad_small (s : Alphabet h M B) (hn : n < X) (L : ℕ) :
    bad X M B L n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  exact (mem_filter.mp hj).2 (by rw [digit_small (hn.trans_le (start_le s.pos j))];exact s.zero)

theorem strict_subset (P : Set ℕ) (X M : ℕ) (B : Finset ℕ) (L : ℕ) :
    strict P X M B L ⊆ ordinary P X M B L := by
  intro x hx
  refine ⟨hx.1,?_⟩
  have e : bad X M B L x = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
    (mem_filter.mp hj).2 (hx.2 j (mem_range.mp (mem_filter.mp hj).1))
  simp [e]

theorem two_extra (s : Alphabet h M B) (hs : n ∈ strict P X M B i)
    (hn : n < place X M (i+2)) (L : ℕ) : n ∈ ordinary P X M B L := by
  refine ⟨hs.1,?_⟩
  have sub : bad X M B L n ⊆ {i,i+1} := by
    intro j hj
    have ne := (mem_filter.mp hj).2
    have lo := le_of_not_gt (fun e => ne (hs.2 j e))
    have hi : j < i+2 := by
      by_contra! u
      exact ne (by rw [digit_small (hn.trans_le (place_le s.pos u))];exact s.zero)
    rw [mem_insert,mem_singleton]
    omega
  exact (card_le_card sub).trans (by simp)

end Block
end
end GrekosOrderGrowth
