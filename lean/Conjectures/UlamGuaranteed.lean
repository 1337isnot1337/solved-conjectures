import Conjectures.UlamManyHigh

/-! A nonconcentrated host loses fewer than one quarter of its triples when vertices above the degree threshold are deleted. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section


open Function Real
variable {n m k : ℕ}

theorem not_concentrated (_hk : 4 ≤ k) (A : System (Fin n)) (tr : Triple A)
    (mass : A.card = m) (hm : 0 < m) (hn : 1 < (n:ℝ))
    (c : ¬ Concentrated k n m A) :
    ∃ R ⊆ A, 5*m ≤ 8*R.card ∧
      ∀ x, (degree R x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k := by
  let d := 4*(n:ℝ)^2*p n m*(n:ℝ)^b k
  let T := univ.filter fun v => d < (degree A v:ℝ)
  have pn : 0 < (n:ℝ) := by linarith
  have pd : 0 < d := by unfold d p; positivity
  have high : (T.card:ℝ)*d ≤ 3*m := by
    calc
      _ = ∑ _ ∈ T, d := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, (degree A x:ℝ) :=
        sum_le_sum (fun x hx => (show d < (degree A x:ℝ) from (mem_filter.mp hx).2).le)
      _ ≤ ∑ x, (degree A x:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = _ := by rw [← Nat.cast_sum,triple_degrees tr,mass]; push_cast; rfl
  have eq : (n:ℝ)^(1-b k)*d = 4*m := by
    unfold d p
    rw [rpow_sub pn,rpow_one]
    field_simp
  have small : T.card ≤ ⌈(n:ℝ)^(1-b k)⌉₊ := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    apply (mul_le_mul_iff_left₀ pd).mp
    linarith only [high,eq,Nat.cast_nonneg (α:=ℝ) m]
  let P := fun e : Finset (Fin n) => ∃ x ∈ e, x ∈ T
  have lost : 4*(A.filter P).card < m := lt_of_not_ge (fun h => c ⟨T,small,h⟩)
  let R := A.filter fun e => ¬ P e
  have size : (A.filter P).card + R.card = m :=
    (card_filter_add_card_filter_not (s:=A) P).trans mass
  refine ⟨R,filter_subset _ _,by omega,?_⟩
  intro x
  change ((R.filter fun e => x ∈ e).card:ℝ) ≤ d
  rcases eq_empty_or_nonempty (R.filter fun e => x ∈ e) with empty | ⟨e,he⟩
  · rw [empty,card_empty,Nat.cast_zero]
    exact pd.le
  obtain ⟨er,xe⟩ := mem_filter.mp he
  have top : (degree A x:ℝ) ≤ d :=
    le_of_not_gt (fun h => (mem_filter.mp er).2 ⟨x,xe,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans top

end
end Ulam.Many
