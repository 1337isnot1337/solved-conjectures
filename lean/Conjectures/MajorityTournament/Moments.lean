module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

/-!
# Recovering an integer tail count from a generating function

A large integer base encodes all coefficients. Division discards low
degrees and reduction modulo one less than the base adds the rest.
Only a bound for the total mass of the *unscaled* polynomial is needed.
-/

@[expose] public section

namespace MajorityTournament.Moment
open Finset

def packed (p B k : ℕ) : ℕ := (p / B^k) % (B-1)

def Poly (f : ℕ → ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w e : ι → ℕ), ∀ z, f z = ∑ i ∈ s, w i * z ^ e i

theorem Poly.term (a b : ℕ) : Poly (fun z => a * z ^ b) :=
  ⟨Unit, {()}, fun _ => a, fun _ => b, by simp⟩

theorem Poly.linear (a b : ℕ) : Poly (fun z => a + b * z) :=
  ⟨Bool, {false,true}, fun i => if i then b else a, fun i => if i then 1 else 0, by simp⟩

theorem Poly.mul {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun z => f z * g z) := by
  obtain ⟨ι,s,w,e,h⟩ := hf
  obtain ⟨κ,t,v,d,k⟩ := hg
  refine ⟨ι × κ, s ×ˢ t, fun p => w p.1 * v p.2, fun p => e p.1 + d p.2, ?_⟩
  intro z
  dsimp only
  rw [h, k, sum_product, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [pow_add]
  ring

theorem Poly.pow {f : ℕ → ℕ} (hf : Poly f) (a : ℕ) : Poly (fun z => (f z)^a) := by
  induction a with
  | zero => simpa using Poly.term 1 0
  | succ a ih => simpa only [pow_succ] using ih.mul hf

variable {ι : Type} {s : Finset ι} {w e : ι → ℕ} {B : ℕ}

private theorem lo_lt (h : (∑ i ∈ s, w i) + 1 < B) (k : ℕ) :
    (∑ i ∈ s, if k ≤ e i then 0 else w i * B ^ e i) < B^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hp : 0 < B := by omega
    calc
      _ ≤ ∑ i ∈ s, w i * B ^ k := by
        refine sum_le_sum fun i _ => ?_
        split
        · exact Nat.zero_le _
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
      _ = (∑ i ∈ s, w i) * B ^ k := (sum_mul _ _ _).symm
      _ < B ^ (k+1) := by
        rw [Nat.pow_succ, Nat.mul_comm (B^k)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hp)

private theorem mod_hi (s : Finset ι) (w e : ι → ℕ) (hp : 1 ≤ B) (k : ℕ) :
    (∑ i ∈ s, if k ≤ e i then w i * B ^ (e i-k) else 0) ≡
      (∑ i ∈ s, if k ≤ e i then w i else 0) [MOD B-1] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine Nat.ModEq.add ?_ ih
    split
    · simpa using ((Nat.modEq_sub hp).pow (e i-k)).mul_left (w i)
    · exact Nat.ModEq.refl _

theorem read_tail (s : Finset ι) (w e : ι → ℕ) (h : (∑ i ∈ s, w i) + 1 < B) (k : ℕ) :
    packed (∑ i ∈ s, w i * B ^ e i) B k =
      ∑ i ∈ s, if k ≤ e i then w i else 0 := by
  have hp : 0 < B := by omega
  have he : (∑ i ∈ s, w i * B ^ e i) =
      (∑ i ∈ s, if k ≤ e i then 0 else w i * B ^ e i) +
      B ^ k * ∑ i ∈ s, if k ≤ e i then w i * B ^ (e i-k) else 0 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split
    · next hk =>
      conv_lhs => rw [← Nat.add_sub_of_le hk, Nat.pow_add]
      ring
    · simp
  have hlt : (∑ i ∈ s, if k ≤ e i then w i else 0) < B-1 := by
    refine lt_of_le_of_lt (b := ∑ i ∈ s, w i) (sum_le_sum ?_) (by omega)
    intro i _
    split <;> omega
  unfold packed
  rw [he, Nat.add_mul_div_left _ _ (Nat.pow_pos hp),
    Nat.div_eq_of_lt (lo_lt (e := e) h k), Nat.zero_add]
  exact Eq.trans (mod_hi s w e hp k) (Nat.mod_eq_of_lt hlt)

theorem scaled_tail (s : Finset ι) (w e : ι → ℕ) {M : ℕ} {P : ℕ → ℕ}
    (hp : Poly P) (h : ∀ z, (∑ i ∈ s, w i * z^e i) = M * P z)
    (hB : P 1 + 1 < B) (k : ℕ) :
    (∑ i ∈ s, if k ≤ e i then w i else 0) = M * packed (P B) B k := by
  obtain ⟨κ,t,v,d,he⟩ := hp
  have hB' : (∑ i ∈ t, v i) + 1 < B := by simpa [he] using hB
  let D := (∑ i ∈ s, w i) + (∑ j ∈ t, M * v j) + 2
  have hD : (∑ i ∈ s, w i) + 1 < D := by unfold D; omega
  have hD' : (∑ j ∈ t, M * v j) + 1 < D := by unfold D; omega
  have hf : (∑ i ∈ s, w i * D ^ e i) = (∑ j ∈ t, (M*v j) * D ^ d j) := by
    rw [h, he, mul_sum]
    simp only [Nat.mul_assoc]
  rw [← read_tail s w e hD k, hf, read_tail t (fun j => M*v j) d hD' k, he,
    read_tail t v d hB' k, mul_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

end MajorityTournament.Moment
