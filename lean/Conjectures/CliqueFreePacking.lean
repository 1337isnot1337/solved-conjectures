import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# Deterministic steps in correspondence packing

The cut and rectangle inequalities are shared by the clique-free and
triangle-free arguments. Once the sampling step leaves a cell in each
critical rectangle, Hall's theorem completes every partial matching.
The maintained cells must be compatible in each row across boards.

These steps leave the probabilistic estimates and the construction of
the weights and retained cells to be proved.
-/

namespace CliqueFreePacking
open Finset
open scoped Classical
noncomputable section

section Weights
variable {I J : Type*} {R X : Finset I} {C Y : Finset J} {τ ξ : ℝ}

/-- Sum of the weights on a rectangle of a single residual board. -/
def mass (w : I → J → ℝ) (X : Finset I) (Y : Finset J) :=
  ∑ i ∈ X, ∑ j ∈ Y, w i j

private theorem transpose (w : I → J → ℝ) (X : Finset I) (Y : Finset J) :
    mass (fun j i => w i j) Y X = mass w X Y := sum_comm

private theorem cut_bound {m x y δ z : ℝ} (hm : 0 < m) (hx : x ≤ m)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hs : x + y ≤ m)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hz : x - x*y/m - δ*x ≤ z) :
    (1-2*δ)*(x-y) ≤ z ∧ (1/2-δ)*x ≤ z := by
  have h₁ : x*y/m ≤ y := by
    rw [div_le_iff₀ hm, mul_comm y]
    exact mul_le_mul_of_nonneg_right hx hy
  have h₂ : 2*(x*y/m) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*y ≤ m by linarith) (hy.trans hyx)]
  constructor
  · refine (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ x)
      (show 0 ≤ 1-2*δ by linarith)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h₂ hd]
  · linarith

private theorem by_rows (w : I → J → ℝ) (hsq : R.card = C.card)
    (hτ : 0 ≤ τ + ξ) (hδ : τ + ξ ≤ 1/2)
    (rows : ∀ i ∈ R, 1-τ ≤ ∑ j ∈ C, w i j)
    (upper : ∀ S ⊆ R, ∀ T ⊆ C, mass w S T ≤
      (S.card:ℝ)*T.card/R.card + ξ * max (S.card:ℝ) T.card)
    (hX : X ⊆ R) (hY : Y ⊆ C) (big : R.card < X.card + Y.card)
    (short : X.card ≤ Y.card) :
    (1-2*(τ+ξ))*((X.card:ℝ)+Y.card-R.card) ≤ mass w X Y ∧
      (1/2-(τ+ξ))*(X.card:ℝ) ≤ mass w X Y := by
  have hx := card_le_card hX
  have hy := card_le_card hY
  have hs : (C \ Y).card + X.card ≤ R.card := by rw [card_sdiff_of_subset hY]; omega
  have ht : (C \ Y).card ≤ X.card := by rw [card_sdiff_of_subset hY]; omega
  have hu := upper X hX (C \ Y) sdiff_subset
  rw [max_eq_left (Nat.cast_le.mpr ht)] at hu
  have ht' : (X.card:ℝ)*(1-τ) ≤ mass w X C := by
    simpa only [mass, sum_const, nsmul_eq_mul] using sum_le_sum (s:=X) (fun i hi => rows i (hX hi))
  have he : mass w X (C \ Y) + mass w X Y = mass w X C := by
    unfold mass
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => sum_sdiff hY)
  have hxy : (X.card:ℝ)+Y.card-R.card = X.card - ((C \ Y).card:ℝ) := by
    rw [card_sdiff_of_subset hY, Nat.cast_sub hy, hsq]
    ring
  rw [hxy]
  apply cut_bound (m := R.card) (by exact_mod_cast (show 0 < R.card by omega))
    (Nat.cast_le.mpr hx) (Nat.cast_nonneg _) (Nat.cast_le.mpr ht)
    (by rw [add_comm]; exact_mod_cast hs) hτ hδ
  linarith

/-- The full flow cut inequality and the lower bound used by the sampling step.
The latter gives weight at least one quarter per member of the smaller side
when the total slack is at most one quarter. -/
theorem rectangle_bounds (w : I → J → ℝ) (hsq : R.card = C.card)
    (hτ : 0 ≤ τ + ξ) (hδ : τ + ξ ≤ 1/2)
    (rows : ∀ i ∈ R, 1-τ ≤ ∑ j ∈ C, w i j)
    (cols : ∀ j ∈ C, 1-τ ≤ ∑ i ∈ R, w i j)
    (upper : ∀ S ⊆ R, ∀ T ⊆ C, mass w S T ≤
      (S.card:ℝ)*T.card/R.card + ξ * max (S.card:ℝ) T.card)
    (hX : X ⊆ R) (hY : Y ⊆ C) (big : R.card < X.card + Y.card) :
    (1-2*(τ+ξ))*((X.card:ℝ)+Y.card-R.card) ≤ mass w X Y ∧
      (1/2-(τ+ξ))*min (X.card:ℝ) Y.card ≤ mass w X Y := by
  rcases le_total X.card Y.card with h|h
  · rw [min_eq_left (Nat.cast_le.mpr h)]
    exact by_rows w hsq hτ hδ rows upper hX hY big h
  · rw [min_eq_right (Nat.cast_le.mpr h), add_comm (X.card:ℝ), hsq, ← transpose w]
    apply by_rows _ hsq.symm hτ hδ cols _ hY hX (by omega) h
    intro T ht S hs
    rw [transpose w, mul_comm (T.card:ℝ), max_comm, ← hsq]
    exact upper S hs T ht
end Weights

section Completion
variable {V B : Type*} {k : ℕ}

/-- At a single board, the unused rows and columns have the same size.
The other rows already have distinct choices, disjoint from the unused
columns. The retained cells belong to the final sampling round. -/
structure Board (k : ℕ) (V : Type*) where
  part : Finset V
  size : part.card = k
  rows : Finset (Fin k)
  cols : Finset V
  inside : cols ⊆ part
  square : cols.card = rows.card
  old : {i : Fin k // i ∉ rows} ↪ V
  prior : ∀ i, old i ∈ part ∧ old i ∉ cols
  retained : Fin k → V → Prop

namespace Board

variable (D : Board k V)

def Allowed (i : Fin k) (v : V) : Prop :=
  if h : i ∈ D.rows then v ∈ D.cols ∧ D.retained i v else v = D.old ⟨i,h⟩

def Hits : Prop :=
  ∀ X ⊆ D.rows, ∀ Y ⊆ D.cols, X.card + Y.card = D.rows.card + 1 →
    ∃ i ∈ X, ∃ v ∈ Y, D.retained i v

/-- The critical rectangles are precisely the obstructions to Hall's
condition. This includes a board with no remaining rows. -/
theorem match_rows (hh : D.Hits) :
    ∃ g : D.rows ↪ V, ∀ i, g i ∈ D.cols ∧ D.retained i.val (g i) := by
  let choices (i : D.rows) := D.cols.filter (D.retained i.val)
  have hall : ∀ U : Finset D.rows, U.card ≤ (U.biUnion choices).card := by
    intro U
    by_contra! h
    let X := U.image (fun i => i.val)
    have hx : X ⊆ D.rows := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    have he : X.card = U.card := card_image_of_injective _ Subtype.val_injective
    have hy : U.biUnion choices ⊆ D.cols := by
      intro v hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hi).1
    have hn : D.rows.card + 1 - X.card ≤ (D.cols \ U.biUnion choices).card := by
      rw [card_sdiff_of_subset hy, D.square]
      omega
    obtain ⟨Y,hY,hy'⟩ := exists_subset_card_eq hn
    have hs := card_le_card hx
    obtain ⟨i,hi,v,hv,hit⟩ := hh X hx Y (Subset.trans hY sdiff_subset) (by omega)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hc,hnc⟩ := mem_sdiff.mp (hY hv)
    exact hnc (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hc,hit⟩⟩)
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  exact ⟨⟨g,hg⟩, fun i => mem_filter.mp (hg' i)⟩

/-- Extend the old choices and use every column of the part exactly once. -/
theorem complete (hh : D.Hits) :
    ∃ f : Fin k ↪ V, (∀ i, D.Allowed i (f i)) ∧
      (∀ i : {i : Fin k // i ∉ D.rows}, f i.val = D.old i) ∧ (∀ v, v ∈ D.part ↔ ∃ i, f i = v) := by
  obtain ⟨g,hg⟩ := D.match_rows hh
  let f (i : Fin k) := if h : i ∈ D.rows then g ⟨i,h⟩ else D.old ⟨i,h⟩
  have hf : Function.Injective f := by
    intro i j he
    unfold f at he
    by_cases hi : i ∈ D.rows <;> by_cases hj : j ∈ D.rows
    · rw [dite_eq_left hi, dite_eq_left hj] at he
      exact congrArg Subtype.val (g.injective he)
    · rw [dite_eq_left hi, dite_eq_right hj] at he
      exact ((D.prior ⟨j,hj⟩).2 (he ▸ (hg ⟨i,hi⟩).1)).elim
    · rw [dite_eq_right hi, dite_eq_left hj] at he
      exact ((D.prior ⟨i,hi⟩).2 (he.symm ▸ (hg ⟨j,hj⟩).1)).elim
    · rw [dite_eq_right hi, dite_eq_right hj] at he
      exact congrArg Subtype.val (D.old.injective he)
  have covers : univ.image f = D.part := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      unfold f
      split
      · exact D.inside (hg _).1
      · exact (D.prior _).1
    · rw [card_image_of_injective _ hf, D.size, card_univ, Fintype.card_fin]
  refine ⟨⟨f,hf⟩,?_,?_,?_⟩
  · intro i
    change D.Allowed i (f i)
    by_cases hi : i ∈ D.rows
    · rw [Allowed, dite_eq_left hi, show f i = g ⟨i,hi⟩ from dite_eq_left hi]
      exact hg _
    · rw [Allowed, dite_eq_right hi]
      exact dite_eq_right hi
  · intro i
    exact dite_eq_right i.property
  · intro v
    change v ∈ D.part ↔ ∃ i, f i = v
    rw [← covers]
    simp

end Board

/-- Compatible cells in equal rows never give adjacent vertices across
parts. This is the deterministic completion step for both packing theorems.
The initial partial matchings may have different sizes in different parts. -/
theorem independent_transversals (G : SimpleGraph V) (D : B → Board k V)
    (parts : ∀ v, ∃! b, v ∈ (D b).part)
    (hits : ∀ b, (D b).Hits)
    (compatible : ∀ b c, b ≠ c → ∀ i v u, (D b).Allowed i v → (D c).Allowed i u →
      ¬ G.Adj v u) :
    ∃ T : Fin k → Set V, (∀ v, ∃! i, v ∈ T i) ∧
      (∀ i b, ∃! v, v ∈ T i ∧ v ∈ (D b).part) ∧
      (∀ i, (T i).Pairwise fun v u => ¬ G.Adj v u) ∧
      ∀ b i, (D b).old i ∈ T i.val := by
  choose f ok prior covers using fun b => (D b).complete (hits b)
  have inside (b : B) (i : Fin k) : f b i ∈ (D b).part :=
    (covers b _).mpr ⟨i,rfl⟩
  refine ⟨fun i => Set.range (fun b => f b i),?_,?_,?_,?_⟩
  · intro v
    obtain ⟨b,hb,uniq⟩ := parts v
    obtain ⟨i,hi⟩ := (covers b _).mp hb
    refine ⟨i,⟨b,hi⟩,?_⟩
    rintro j ⟨c,hc⟩
    have eq := uniq c (hc ▸ inside c j)
    subst c
    exact (f b).injective (hc.trans hi.symm)
  · intro i b
    refine ⟨f b i,⟨⟨b,rfl⟩,inside b i⟩,?_⟩
    rintro v ⟨⟨c,rfl⟩,hb⟩
    have eq := (parts _).unique (inside c i) hb
    rw [eq]
  · rintro i _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ hne
    exact compatible b c (fun e => hne (congrArg (fun a => f a i) e)) i _ _ (ok b i) (ok c i)
  · exact fun b i => ⟨b,prior b i⟩

end Completion
end
end CliqueFreePacking
