import Conjectures.CliqueFreePacking
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Fractional flow for correspondence packing

Eliminate one capacitated edge at a time. A cut separating the two endpoints
gives a lower or an upper bound on the flow through that edge. Taking unions
and intersections of two cuts shows that every lower bound fits every upper
bound. This works for real capacities without a rounding step.
-/

namespace CliqueFreePacking
open Finset
open scoped Classical
noncomputable section

variable {I J : Type*} {R : Finset I} {C : Finset J}
  {w : I → J → ℝ} {E : Finset (I × J)} {r : I → ℝ} {c : J → ℝ}

private def capacity (E : Finset (I × J)) (w : I → J → ℝ)
    (X : Finset I) (Y : Finset J) :=
  ∑ e ∈ E, if e.1 ∈ X ∧ e.2 ∉ Y then w e.1 e.2 else 0

private def slack (E : Finset (I × J)) (w : I → J → ℝ) (r : I → ℝ) (c : J → ℝ)
    (X : Finset I) (Y : Finset J) :=
  capacity E w X Y + (∑ j ∈ Y, c j) - ∑ i ∈ X, r i

private def Cuts (R : Finset I) (C : Finset J) (E : Finset (I × J))
    (w : I → J → ℝ) (r : I → ℝ) (c : J → ℝ) :=
  ∀ X ⊆ R, ∀ Y ⊆ C, 0 ≤ slack E w r c X Y

private theorem uncross (hw : ∀ e ∈ E, 0 ≤ w e.1 e.2) (r : I → ℝ) (c : J → ℝ)
    (X U : Finset I) (Y V : Finset J) :
    slack E w r c (X ∪ U) (Y ∪ V) + slack E w r c (X ∩ U) (Y ∩ V) ≤
      slack E w r c X Y + slack E w r c U V := by
  have hp : capacity E w (X ∪ U) (Y ∪ V) + capacity E w (X ∩ U) (Y ∩ V) ≤
      capacity E w X Y + capacity E w U V := by
    unfold capacity
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have hn := hw e he
    by_cases hx : e.1 ∈ X <;> by_cases hu : e.1 ∈ U <;>
      by_cases hy : e.2 ∈ Y <;> by_cases hv : e.2 ∈ V <;> simp [hx,hu,hy,hv,hn]
  unfold slack
  linarith only [hp, sum_union_inter (f:=r) (s₁:=X) (s₂:=U),
    sum_union_inter (f:=c) (s₁:=Y) (s₂:=V)]

private def reduceAt {A : Type*} (f : A → ℝ) (z : A) (a : ℝ) :=
  fun x => f x - if z = x then a else 0

private theorem eliminate {i : I} {j : J} (he : (i,j) ∉ E)
    (hw : ∀ e ∈ insert (i,j) E, 0 ≤ w e.1 e.2)
    (h : Cuts R C (insert (i,j) E) w r c) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ w i j ∧ Cuts R C E w (reduceAt r i a) (reduceAt c j a) := by
  have h₀ (X) (hx : X ⊆ R) (Y) (hy : Y ⊆ C) :
      0 ≤ slack E w r c X Y + if i ∈ X ∧ j ∉ Y then w i j else 0 := by
    have t := h X hx Y hy
    unfold slack capacity at *
    rw [sum_insert he] at t
    exact t.trans_eq (by simp only; ring)
  let L : Set ℝ := {z | z = 0 ∨ ∃ X ⊆ R, ∃ Y ⊆ C,
    i ∈ X ∧ j ∉ Y ∧ z = -slack E w r c X Y}
  have hz : (0:ℝ) ∈ L := Or.inl rfl
  have hn : L.Nonempty := ⟨0,hz⟩
  have hmax : ∀ z ∈ L, z ≤ w i j := by
    rintro z (rfl|⟨X,hx,Y,hy,hi,hj,rfl⟩)
    · exact hw _ (mem_insert_self _ _)
    have t := h₀ X hx Y hy
    rw [ite_eq_left ⟨hi,hj⟩] at t
    linarith
  have hb : BddAbove L := ⟨_,hmax⟩
  refine ⟨sSup L, le_csSup hb hz, csSup_le hn hmax, ?_⟩
  intro X hx Y hy
  have ho := h₀ X hx Y hy
  have heq : slack E w (reduceAt r i (sSup L)) (reduceAt c j (sSup L)) X Y =
      slack E w r c X Y + (if i ∈ X then sSup L else 0) -
        (if j ∈ Y then sSup L else 0) := by
    unfold slack reduceAt
    rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq]
    ring
  rw [heq]
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ Y <;> simp [hi,hj] at ho ⊢
  · exact ho
  · have hm : -slack E w r c X Y ∈ L := Or.inr ⟨X,hx,Y,hy,hi,hj,rfl⟩
    linarith [le_csSup hb hm]
  · apply csSup_le hn
    rintro z (rfl|⟨U,hu,V,hv,hi',hj',rfl⟩)
    · exact ho
    have hu' := h₀ (X ∪ U) (union_subset hx hu) (Y ∪ V) (union_subset hy hv)
    have hv' := h₀ (X ∩ U) (inter_subset_left.trans hx) (Y ∩ V) (inter_subset_left.trans hy)
    simp [hi,hj] at hu' hv'
    have hw' : ∀ e ∈ E, 0 ≤ w e.1 e.2 := fun e h => hw e (mem_insert_of_mem h)
    linarith only [hu', hv', uncross hw' r c X U Y V]
  · exact ho

private theorem has_flow (sub : E ⊆ R ×ˢ C) (hw : ∀ e ∈ E, 0 ≤ w e.1 e.2)
    (h : Cuts R C E w r c) :
    ∃ f : I → J → ℝ,
      (∀ i j, 0 ≤ f i j) ∧ (∀ i j, (i,j) ∈ E → f i j ≤ w i j) ∧
      (∀ i j, (i,j) ∉ E → f i j = 0) ∧
      (∀ i ∈ R, r i ≤ ∑ j ∈ C, f i j) ∧
      (∀ j ∈ C, (∑ i ∈ R, f i j) ≤ c j) := by
  induction E using Finset.induction_on generalizing r c with
  | empty =>
    refine ⟨fun _ _ => 0, by simp, by simp, by simp, ?_, ?_⟩
    · intro i hi
      simpa [slack,capacity] using h {i} (singleton_subset_iff.mpr hi) ∅ (empty_subset _)
    · intro j hj
      simpa [slack,capacity] using h ∅ (empty_subset _) {j} (singleton_subset_iff.mpr hj)
  | @insert p E he ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨hi,hj⟩ := mem_product.mp (sub (mem_insert_self _ _))
    change i ∈ R at hi
    change j ∈ C at hj
    obtain ⟨a,ha,hb,hh⟩ := eliminate he hw h
    obtain ⟨f,pos,bound,supp,rows,cols⟩ := ih
      (fun _ hx => sub (mem_insert_of_mem hx)) (fun _ hx => hw _ (mem_insert_of_mem hx)) hh
    let bump (x : I) (y : J) := if i = x then (if j = y then a else 0) else 0
    refine ⟨fun x y => f x y + bump x y,?_,?_,?_,?_,?_⟩
    · intro x y
      refine add_nonneg (pos x y) ?_
      unfold bump
      split_ifs <;> first | exact ha | exact le_rfl
    · intro x y hxy
      rcases mem_insert.mp hxy with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        simpa [bump,supp _ _ he] using hb
      · have hz : bump x y = 0 := by
          unfold bump
          split_ifs with hx hy
          · subst x; subst y; exact (he e).elim
          · rfl
          · rfl
        simp only [hz,add_zero]
        exact bound x y e
    · intro x y hxy
      have hz : bump x y = 0 := by
        unfold bump
        split_ifs with hx hy
        · subst x; subst y; exact (hxy (mem_insert_self _ _)).elim
        · rfl
        · rfl
      simp only [hz,add_zero]
      exact supp x y (fun h' => hxy (mem_insert_of_mem h'))
    · intro x hx
      change r x ≤ ∑ y ∈ C, (f x y + bump x y)
      have hm := rows x hx
      rw [sum_add_distrib]
      by_cases hix : i = x <;> simp [reduceAt,bump,hix,hj] at hm ⊢ <;> linarith
    · intro y hy
      change (∑ x ∈ R, (f x y + bump x y)) ≤ c y
      have hm := cols y hy
      rw [sum_add_distrib]
      by_cases hjy : j = y <;> simp [reduceAt,bump,hjy,hi] at hm ⊢ <;> linarith

private theorem product_cut (w : I → J → ℝ) {X : Finset I} (hx : X ⊆ R)
    (C Y : Finset J) :
    capacity (R ×ˢ C) w X Y = mass w X (C \ Y) := by
  unfold capacity mass
  rw [sum_product]
  refine (sum_subset hx ?_).symm.trans ?_
  · intro x _ hnx
    simp [hnx]
  apply sum_congr rfl
  intro i hi
  simp only [hi, true_and]
  rw [← sum_filter]
  congr 1
  ext j
  simp

/-- The real-capacity, equal-demand form of the bipartite flow criterion.
The capacity of every cut must cover the unmatched demand across it. -/
theorem flow_of_cuts {d : ℝ} (hsq : R.card = C.card) (hd : 0 < d)
    (hw : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ w i j)
    (cuts : ∀ X ⊆ R, ∀ Y ⊆ C, R.card < X.card + Y.card →
      d*((X.card:ℝ)+Y.card-R.card) ≤ mass w X Y) :
    ∃ P : I → J → ℝ, (∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j ∧ d * P i j ≤ w i j) ∧
      (∀ i ∈ R, ∑ j ∈ C, P i j = 1) ∧ (∀ j ∈ C, ∑ i ∈ R, P i j = 1) := by
  have h : Cuts R C (R ×ˢ C) w (fun _ => d) (fun _ => d) := by
    intro X hx Y hy
    rw [slack, product_cut w hx, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    by_cases hs : Y.card < X.card
    · have hc := cuts X hx (C \ Y) sdiff_subset (by
        rw [card_sdiff_of_subset hy]
        have := card_le_card hy
        omega)
      rw [card_sdiff_of_subset hy, Nat.cast_sub (card_le_card hy), hsq] at hc
      linarith
    · have hn : 0 ≤ mass w X (C \ Y) := sum_nonneg fun i hi =>
        sum_nonneg fun j hj => hw i (hx hi) j (mem_sdiff.mp hj).1
      exact sub_nonneg.mpr (le_add_of_nonneg_of_le hn
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt hs)) hd.le))
  obtain ⟨f,hf,hcap,_,hr,hc⟩ := has_flow (Subset.refl _) (fun e he =>
    hw e.1 (mem_product.mp he).1 e.2 (mem_product.mp he).2) h
  have he : ∑ _i ∈ R, d = ∑ _j ∈ C, d := by simp only [sum_const, hsq]
  have h₁ := sum_le_sum hr
  have h₂ := sum_le_sum hc
  have eqr := (sum_eq_sum_iff_of_le hr).mp
    (h₁.antisymm (by rw [sum_comm, he]; exact h₂))
  have eqc := (sum_eq_sum_iff_of_le hc).mp
    (h₂.antisymm (by rw [sum_comm, ← he]; exact h₁))
  refine ⟨fun i j => f i j / d,?_,?_,?_⟩
  · intro i hi j hj
    refine ⟨div_nonneg (hf i j) hd.le,?_⟩
    change d * (f i j / d) ≤ w i j
    rw [mul_div_cancel₀ _ hd.ne']
    exact hcap i j (mem_product.mpr ⟨hi,hj⟩)
  · intro i hi
    rw [← sum_div, ← eqr i hi, div_self hd.ne']
  · intro j hj
    rw [← sum_div, eqc j hj, div_self hd.ne']

/-- A square board satisfying the two resource bounds and all the rectangle
upper bounds dominates a doubly stochastic matrix scaled by 1 − 2(τ + ξ). -/
theorem fractional_matching {τ ξ : ℝ} (hsq : R.card = C.card)
    (hτ : 0 ≤ τ + ξ) (hδ : τ + ξ < 1/2)
    (hw : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ w i j)
    (rows : ∀ i ∈ R, 1-τ ≤ ∑ j ∈ C, w i j)
    (cols : ∀ j ∈ C, 1-τ ≤ ∑ i ∈ R, w i j)
    (upper : ∀ S ⊆ R, ∀ T ⊆ C, mass w S T ≤
      (S.card:ℝ)*T.card/R.card + ξ * max (S.card:ℝ) T.card) :
    ∃ P : I → J → ℝ,
      (∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j ∧ (1-2*(τ+ξ)) * P i j ≤ w i j) ∧
      (∀ i ∈ R, ∑ j ∈ C, P i j = 1) ∧ (∀ j ∈ C, ∑ i ∈ R, P i j = 1) :=
  flow_of_cuts (d := 1-2*(τ+ξ)) hsq (by linarith) hw fun _ hx _ hy h =>
    (rectangle_bounds w hsq hτ hδ.le rows cols upper hx hy h).1

end
end CliqueFreePacking
