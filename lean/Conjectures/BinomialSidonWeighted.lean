import Conjectures.BinomialSidonGcd
import Conjectures.BinomialSidonInterpolation
import Conjectures.BinomialSidonExponents

/-!
# Signed coefficients, order, and quantitative bounds on all intervals

Swapping two entries **between the two tuples** at a negative
coefficient keeps every input in the original set. The complete
ordered product is essential to this argument.
-/
namespace BinomialSidon
open Finset Filter

variable {h N : ℕ} {A : Finset ℕ}

def value (c : Fin h → ℤ) (x : Fin h → ℕ) : ℤ := ∑ i, c i * x i

def Weighted (c : Fin h → ℤ) (A : Finset ℕ) :=
  ∀ x y, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) → value c x = value c y → x = y

def mag (c : Fin h → ℤ) (i : Fin h) := (c i).natAbs

private def side (c : Fin h → ℤ) (x y : Fin h → ℕ) (i : Fin h) :=
  if 0 ≤ c i then x i else y i

private theorem switched (c : Fin h → ℤ) (x y : Fin h → ℕ) :
    value c x = value c y ↔ form (mag c) (side c x y) = form (mag c) (side c y x) := by
  have e : value c x - value c y =
      (form (mag c) (side c x y) : ℤ) - form (mag c) (side c y x) := by
    unfold form value
    push_cast
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases pos : 0 ≤ c i
    · simp only [mag,side,ite_eq_left pos,Int.natAbs_of_nonneg pos]
    · have n : (↑(c i).natAbs : ℤ) = -(c i) := by omega
      simp only [mag,side,ite_eq_right pos,n]
      ring
  rw [← sub_eq_zero,e,sub_eq_zero,Int.ofNat_inj]

private theorem side_mem (c : Fin h → ℤ) {x y : Fin h → ℕ}
    (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A) (i) : side c x y i ∈ A := by
  unfold side
  split
  · exact hx _
  · exact hy _

theorem sign_iff (c : Fin h → ℤ) : Weighted c A ↔ UniqueOn (mag c) A := by
  constructor
  · intro ok x y hx hy eq
    have undo (x y) : side c (side c x y) (side c y x) = x := by
      funext i
      unfold side
      split <;> simp
    have e := ok _ _ (side_mem c hx hy) (side_mem c hy hx)
      ((switched c _ _).mpr (by rw [undo,undo,eq]))
    funext i
    have hi := congrFun e i
    unfold side at hi
    split at hi
    · exact hi
    · exact hi.symm
  · intro ok x y hx hy eq
    have e := ok _ _ (side_mem c hx hy) (side_mem c hy hx) ((switched c x y).mp eq)
    funext i
    have hi := congrFun e i
    unfold side at hi
    split at hi
    · exact hi
    · exact hi.symm

theorem order_iff (c : Fin h → ℤ) (σ : Equiv.Perm (Fin h)) :
    Weighted c A ↔ UniqueOn (mag c ∘ σ) A := by
  rw [sign_iff]
  have perm (a x : Fin h → ℕ) (τ : Equiv.Perm (Fin h)) :
      form (a ∘ τ) (x ∘ τ) = form a x := Equiv.sum_comp τ (fun i => a i * x i)
  have flip (x : Fin h → ℕ) :
      form (mag c) (x ∘ σ.symm) = form (mag c ∘ σ) x := by
    simpa [Function.comp_def] using perm (mag c ∘ σ) x σ.symm
  constructor
  · intro ok x y hx hy e
    have eq := ok (x ∘ σ.symm) (y ∘ σ.symm) (fun _ => hx _) (fun _ => hy _)
      (by rw [flip,flip,e])
    exact funext fun i => by simpa using congrFun eq (σ i)
  · intro ok x y hx hy e
    have eq := ok (x ∘ σ) (y ∘ σ) (fun _ => hx _) (fun _ => hy _)
      (by rw [perm,perm,e])
    exact funext fun i => by simpa using congrFun eq (σ.symm i)

theorem weighted_upper (c : Fin h → ℤ) (b : A ⊆ Icc 1 N) (g : Weighted c A) (np : 0 < N) :
    A.card^h ≤ pad (mag c)*N := count b ((sign_iff c).mp g) np

theorem weighted_lower (c : Fin h → ℤ) (hh : 2 ≤ h) (σ : Equiv.Perm (Fin h))
    (inc : Increasing (mag c ∘ σ)) (r : ℝ) (hr : r*h < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Icc 1 N, Weighted c A ∧ (N:ℝ)^r ≤ A.card := by
  filter_upwards [lower hh (efficient_of_increasing hh inc) _ hr] with N hN
  obtain ⟨A,b,g,size⟩ := hN
  exact ⟨A,b,(order_iff c σ).mpr g,size⟩

/-- The sharp quantitative error in integer form. The set has 2^(n^(h-1))
elements, and the binary logarithm of N exceeds h times the binary logarithm
of the size by at most C n^(h-2), with C independent of N. -/
theorem weighted_quantitative (c : Fin h → ℤ) (hh : 2 ≤ h) (σ : Equiv.Perm (Fin h))
    (inc : Increasing (mag c ∘ σ)) :
    ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, 1 ≤ n ∧ ∃ A ⊆ Icc 1 N,
      Weighted c A ∧ A.card = 2^(n^(h-1)) ∧ N ≤ A.card^h * 2^(C*n^(h-2)) := by
  obtain ⟨K,g⟩ := efficient_of_increasing hh inc
  let C := h*3^(h-1) + K*2^(h-1)
  refine ⟨C,?_⟩
  filter_upwards [bracket hh K 1] with N hN
  obtain ⟨n,hn,lo,hi⟩ := hN
  obtain ⟨A,b,sz,ok⟩ := from_code (g n hn) (by omega) lo
  refine ⟨n,hn,A,b,(order_iff c σ).mpr ok,sz,?_⟩
  apply hi.le.trans
  rw [sz,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_right _ hn
  apply (next_cost (K := K) hh hn).trans
  change (h*n + C)*n^(h-1) ≤ _
  have key : n^(h-1) = n^(h-2)*n := by rw [← pow_succ,show h-2+1=h-1 by omega]
  rw [key]
  exact le_of_eq (by ring)

end BinomialSidon
