import WildTransferRows
import WildTransferCapacity

/-! # Counting qualifying extensions -/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  {F : Factorization V C} {z : V} {U X : Finset V}
  {d : ℕ} {r : Row} {f : ℕ → V} {a b : C}

private theorem missing (nv : Fintype.card V = 16) (size : U.card = 6)
    (nt : F.NoTriple U) (m : Model F z U d r f a b) : (F.missing U).card = d := by
  have nc : (univ : Finset C).card = (pool z).card := by
    refine card_bij (fun c _ => F.mate c z) ?_ ?_ ?_
    · exact fun c _ => mem_erase.mpr ⟨F.ne _ _,mem_univ _⟩
    · exact fun _ _ _ _ e => F.colour_mate_inj z e
    intro x hx
    exact ⟨F.colour z x,mem_univ _,(F.edge _ _ _ (mem_erase.mp hx).1.symm).mp rfl⟩
  rw [card_univ, pool_size z nv] at nc
  have eq := F.relation nt
  rw [size, nc, m.size] at eq
  omega

private theorem costly_bound (nv : Fintype.card V = 16) (size : U.card = 6)
    (nt : F.NoTriple U) (m : Model F z U d r f a b) (sub : X ⊆ valid F U)
    (es : V → List ℕ)
    (blank : ∀ x ∈ X, blanks (es x) = ((F.missing U).filter fun c => F.mate c x ∈ U).card)
    (unique : ∀ x ∈ X, ∀ y ∈ X, ∀ i e : ℕ, e ≠ 0 →
      (es x)[i]?.getD 0 = e → (es y)[i]?.getD 0 = e → x = y)
    (high : ∀ x ∈ X, ¬ Cheap r (mode d) (es x)) :
    X.card ≤ budget d r / target d r := by
  have miss := missing nv size nt m
  have expensive (x) (hx : x ∈ X) : target d r ≤ cost d r (es x) := by
    have few : blanks (es x) ≤ d := by
      rw [blank x hx, ← miss]
      apply card_filter_le
    exact le_of_not_gt fun lt => high x hx (cheap_of_lt m.standard few lt)
  rw [Nat.le_div_iff_mul_le (target_pos m.standard), ← Nat.nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum expensive) ?_
  have unused := unused_bound F nv size sub es blank
  rw [miss] at unused
  by_cases h : d ≤ 1
  · simpa only [cost, budget, ite_eq_left h] using unused
  simp only [cost, budget, ite_eq_right h, sum_add_distrib, ← sum_mul]
  exact Nat.add_le_add (price_bound X r es (nonblank m.standard) unique)
    (Nat.mul_le_mul_right _ unused)

/-- Every valid extension counted by the local price test is either
qualifying or charged at least the row threshold. -/
theorem transfer_of_cheap (nv : Fintype.card V = 16) (size : U.card = 6)
    (nt : F.NoTriple U) (m : Model F z U d r f a b)
    (es : V → List ℕ)
    (blank : ∀ x ∈ valid F U,
      blanks (es x) = ((F.missing U).filter fun c => F.mate c x ∈ U).card)
    (unique : ∀ x ∈ valid F U, ∀ y ∈ valid F U, ∀ i e : ℕ, e ≠ 0 →
      (es x)[i]?.getD 0 = e → (es y)[i]?.getD 0 = e → x = y)
    (localTest : ∀ x ∈ valid F U, Cheap r (mode d) (es x) → insert x U ∈ qualifying F z) :
    surplus F z U ≤
      ∑ x ∈ univ \ U, if insert x U ∈ qualifying F z then fee F z (insert x U) x else 0 := by
  classical
  let good := (valid F U).filter fun x => insert x U ∈ qualifying F z
  let high := (valid F U).filter fun x => insert x U ∉ qualifying F z
  have sub : high ⊆ valid F U := filter_subset ..
  have count := costly_bound nv size nt m sub es (fun x hx => blank x (sub hx))
    (fun x hx y hy => unique x (sub hx) y (sub hy))
    (fun x hx cheap => (mem_filter.mp hx).2 (localTest x (sub hx) cheap))
  have n := valid_bound F nv size nt
  rw [m.size] at n
  have eq : good.card + high.card = (valid F U).card :=
    card_filter_add_card_filter_not (fun x => insert x U ∈ qualifying F z)
  have enough : 10 - 2*d - budget d r / target d r ≤ good.card := by omega
  obtain ⟨w,hw,cover⟩ := table m.standard
  have inside : good ⊆ univ \ U := (filter_subset ..).trans (filter_subset ..)
  refine le_trans (surplus_le m size) (le_trans cover ?_)
  refine le_trans (Nat.mul_le_mul_right w enough) ?_
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset inside)
  refine sum_le_sum fun x hx => ?_
  rw [ite_eq_left (mem_filter.mp hx).2]
  have out := (mem_sdiff.mp (inside hx)).2
  rcases hw with rfl | ⟨rfl,rfl,rfl⟩
  · apply fee_two _ out
    rw [m.size]
    rcases m.standard with h|h|h <;> omega
  exact fee_three m out (mem_filter.mp (mem_filter.mp hx).1).2

end WildFour.Factorization.Rooted.Transfer
