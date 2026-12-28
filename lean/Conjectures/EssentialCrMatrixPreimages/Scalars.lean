import Conjectures.EssentialCrMatrixPreimages.Ideal
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integers and the positive integers together

`Scalar` treats the two domains `ℤ` and `ℕ+` at the same time through their inclusion in `ℤ`.
The file also has the pigeonhole lemma for consecutive sums, common denominators, and the fact that
an idempotent ultrafilter contains the multiples of each positive integer.
-/

open Finset Filter Matrix

namespace EssentialCrMatrixPreimages

/-- An additive semigroup of integers that contains all positive integers. -/
class Scalar (S : Type*) [AddCommSemigroup S] where
  /-- The inclusion in the integers. -/
  toInt : S → ℤ
  toInt_add : ∀ a b, toInt (a + b) = toInt a + toInt b
  toInt_injective : Function.Injective toInt
  exists_toInt : ∀ n : ℤ, 0 < n → ∃ s, toInt s = n

open Scalar (toInt toInt_add toInt_injective exists_toInt)

instance : Scalar ℤ where
  toInt := id
  toInt_add _ _ := rfl
  toInt_injective := Function.injective_id
  exists_toInt n _ := ⟨n, rfl⟩

instance : Scalar ℕ+ where
  toInt n := ((n : ℕ) : ℤ)
  toInt_add _ _ := by push_cast; rfl
  toInt_injective _ _ h := PNat.coe_injective (Nat.cast_injective h)
  exists_toInt n hn := ⟨⟨n.toNat, by omega⟩, by simp [hn.le]⟩

section Pigeonhole

/-- Among sufficiently many terms some consecutive ones have a sum that is the difference of two
elements of the same colour. -/
theorem exists_sum_eq_sub {M F : Type*} [AddCommGroup M] [Finite F] (c : M → F) :
    ∃ n, 1 ≤ n ∧ ∀ f : Fin n → M, ∃ H : Finset (Fin n), H.Nonempty ∧
      ∃ a b, c a = c b ∧ ∑ t ∈ H, f t = b - a := by
  have := Fintype.ofFinite F
  have hF : 0 < Fintype.card F := Fintype.card_pos_iff.2 ⟨c 0⟩
  refine ⟨Fintype.card F, hF, fun f => ?_⟩
  let s : Fin (Fintype.card F + 1) → M := fun i =>
    ∑ t ∈ univ.filter (fun t : Fin (Fintype.card F) => (t : ℕ) < i), f t
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (s i)) (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  refine ⟨univ.filter fun t => (i : ℕ) ≤ t ∧ (t : ℕ) < j, ?_, s i, s j, h, ?_⟩
  · exact ⟨⟨i, by omega⟩, by simpa using hlt⟩
  · rw [eq_sub_iff_add_eq, add_comm]
    simp only [s]
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [mem_union, mem_filter, mem_univ, true_and]
      have : (i : ℕ) < j := hlt
      omega
    · rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [mem_filter, mem_univ, true_and] at ht ht'
      omega

/-- Among sufficiently many integer vectors some have a sum divisible by `N`. -/
theorem exists_dvd_sum (N : ℕ) (hN : 0 < N) (β : Type*) [Finite β] :
    ∃ n, 1 ≤ n ∧ ∀ f : Fin n → β → ℤ, ∃ H : Finset (Fin n), H.Nonempty ∧
      ∀ b, (N : ℤ) ∣ ∑ t ∈ H, f t b := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨n, hn, h⟩ := exists_sum_eq_sub (M := β → ℤ) fun v b => (v b : ZMod N)
  refine ⟨n, hn, fun f => ?_⟩
  obtain ⟨H, hH, a, b, hab, hs⟩ := h f
  refine ⟨H, hH, fun i => ?_⟩
  rw [← Finset.sum_apply, hs, Pi.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : ((a i : ℤ) : ZMod N) = b i := congrFun hab i
  push_cast
  rw [this, sub_self]

/-- Finitely many rational numbers have a common denominator. -/
theorem exists_denominator {α : Type*} [Finite α] (q : α → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ a, ∃ m : ℤ, (d : ℚ) * q a = m := by
  classical
  have := Fintype.ofFinite α
  refine ⟨∏ a, (q a).den, prod_pos fun a _ => (q a).den_pos, fun a => ?_⟩
  refine ⟨(∏ b ∈ univ.erase a, ((q b).den : ℤ)) * (q a).num, ?_⟩
  rw [← mul_prod_erase univ _ (mem_univ a)]
  push_cast
  have := Rat.den_mul_eq_num (q a)
  rw [← this]
  ring

end Pigeonhole

section Ultrafilter

attribute [local instance] Ultrafilter.add

variable {S : Type*} [AddCommSemigroup S] [Scalar S]

/-- An idempotent ultrafilter contains the multiples of each positive integer. -/
theorem multiples_mem {p : Ultrafilter S} (hp : p + p = p) (N : ℕ) (hN : 0 < N) :
    {s : S | (N : ℤ) ∣ toInt s} ∈ p := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨r, hr⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (p : Filter S)) (p := fun s => ∃ r : ZMod N, (toInt s : ZMod N) = r)
      fun s => ⟨_, rfl⟩)
  obtain ⟨s, hs, hs'⟩ := (p : Filter S).nonempty_of_mem (star_mem hp hr)
  obtain ⟨t, ht, ht'⟩ := (p : Filter S).nonempty_of_mem (inter_mem hr hs')
  have hr0 : r = 0 := by
    have h1 : (toInt s : ZMod N) = r := hs
    have h2 : (toInt t : ZMod N) = r := ht
    have h3 : (toInt (s + t) : ZMod N) = r := ht'
    rw [toInt_add, Int.cast_add, h1, h2] at h3
    simpa using h3
  filter_upwards [hr] with u hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hu, hr0]

end Ultrafilter

section Image

variable {ι κ : Type*} [Fintype κ]

/-- The map `z ↦ A z` on integer vectors. -/
def im (A : Matrix ι κ ℚ) : (κ → ℤ) →+ (ι → ℚ) where
  toFun z := A *ᵥ fun j => (z j : ℚ)
  map_zero' := by
    have : (fun _ : κ => ((0 : ℤ) : ℚ)) = 0 := by ext; simp
    simp only [Pi.zero_apply, this, mulVec_zero]
  map_add' z w := by
    rw [← mulVec_add]
    congr 1
    ext j
    simp

theorem im_apply (A : Matrix ι κ ℚ) (z : κ → ℤ) : im A z = A *ᵥ fun j => (z j : ℚ) := rfl

theorem im_of_cast (A : Matrix ι κ ℚ) {z : κ → ℤ} {g : κ → ℚ} {t : ℚ}
    (h : ∀ j, (z j : ℚ) = t * g j) (i : ι) : im A z i = t * (A *ᵥ g) i := by
  have : (fun j => (z j : ℚ)) = t • g := funext h
  rw [im_apply, this, mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- For a suitable `d`, inputs divisible by `d N` have integral outputs divisible by `N`. -/
theorem exists_clear [Finite ι] (A : Matrix ι κ ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ (N : ℕ) (z : κ → ℤ),
    (∀ j, ((d * N : ℕ) : ℤ) ∣ z j) → ∀ i, ∃ m : ℤ, im A z i = m ∧ (N : ℤ) ∣ m := by
  obtain ⟨d, hd, h⟩ := exists_denominator fun q : ι × κ => A q.1 q.2
  refine ⟨d, hd, fun N z hz i => ?_⟩
  choose m hm using fun j => h (i, j)
  choose w hw using hz
  refine ⟨N * ∑ j, m j * w j, ?_, dvd_mul_right _ _⟩
  rw [im_apply, mulVec, dotProduct]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← hm, hw]
  push_cast
  ring

variable {S : Type*} [AddCommSemigroup S] [Scalar S]

/-- All entries of `A z` belong to `C`. -/
def Hits (A : Matrix ι κ ℚ) (C : Set S) (z : κ → ℤ) : Prop :=
  ∀ i, ∃ c ∈ C, im A z i = (toInt c : ℚ)

/-- The input vectors over `S` for which all outputs belong to `C`. -/
def sol (A : Matrix ι κ ℚ) (C : Set S) : Set (κ → S) := {x | Hits A C fun j => toInt (x j)}

theorem solPNat_eq (A : Matrix ι κ ℚ) (C : Set ℕ+) : solPNat A C = sol A C := by
  ext x
  simp only [solPNat, sol, Hits, im_apply, toInt, Set.mem_ofPred_eq, Int.cast_natCast]

theorem sol_mono (A : Matrix ι κ ℚ) {C D : Set S} (h : C ⊆ D) :
    (sol A C : Set (κ → S)) ⊆ sol A D := fun _ hx i =>
  let ⟨c, hc, h1⟩ := hx i
  ⟨c, h hc, h1⟩

theorem toInt_shiftSum {α : Type*} (a : S) (f : α → S) (H : Finset α) :
    toInt (shiftSum a f H) = toInt a + ∑ t ∈ H, toInt (f t) := map_shiftSum toInt toInt_add a f H

omit [Fintype κ] in
theorem toInt_shiftSum_pi {α : Type*} (a : κ → S) (f : α → κ → S) (H : Finset α) :
    (fun j => toInt (shiftSum a f H j)) = (fun j => toInt (a j)) +
      ∑ t ∈ H, fun j => toInt (f t j) :=
  map_shiftSum (fun (x : κ → S) j => toInt (x j)) (fun _ _ => funext fun _ => toInt_add _ _) a f H

end Image

end EssentialCrMatrixPreimages
