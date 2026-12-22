import Conjectures.ErdosFaudreeOrdmanTransfer
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Order.Filter.Finite

/-! Each template applies to all empirical frequency vectors in an
open box. A finite subcover of the probability simplex provides a
single threshold valid for every graph with the given type system. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Filter Finset ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

variable {I : Type}

def Template (R : I → I → Prop) (z : ℝ) (x : I → ℝ) : Prop :=
  ∃ (d : ℕ) (m : I → ℕ), (∀ i, x i * d < (m i:ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (f : Fin n → I),
      (∀ i j, i ≠ j → (G.Adj i j ↔ R (f i) (f j))) →
      (∀ i, d * (bucket f i).card ≤ n * m i) → (cp G:ℝ) < z*n^2

variable [Fintype I]

def laws (I : Type) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem compact_laws (I : Type) [Fintype I] : IsCompact (laws I) := by
  apply (isCompact_Icc (a := (0:I → ℝ)) (b := 1)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  rintro x ⟨hx,h⟩
  exact ⟨hx,fun i => (single_le_sum (fun j _ => hx j) (mem_univ i)).trans_eq h⟩

theorem empirical {n : ℕ} (hn : 0 < n) (f : Fin n → I) :
    (fun i => ((bucket f i).card:ℝ)/n) ∈ laws I := by
  refine ⟨fun _ => by positivity,?_⟩
  have size : ∑ i, ((bucket f i).card:ℝ) = n := by
    simp only [bucket,← sum_boole]
    rw [sum_comm]
    simp
  simp only [div_eq_mul_inv,← sum_mul,size,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)]

theorem uniform (R : I → I → Prop) (z : ℝ)
    (plans : ∀ x ∈ laws I, Template R z x) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (f : Fin n → I),
      (∀ i j, i ≠ j → (G.Adj i j ↔ R (f i) (f j))) → (cp G:ℝ) < z*n^2 := by
  let S := laws I
  choose d m room cost using (fun x : ↥S => plans x x.property)
  let U (x : ↥S) := {y : I → ℝ | ∀ i, y i * d x < (m x i:ℝ)}
  have op (x : ↥S) : IsOpen (U x) := by
    rw [show U x = ⋂ i, {y : I → ℝ | y i * d x < (m x i:ℝ)} from
      by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).mul continuous_const) continuous_const
  have cover : S ⊆ ⋃ x, U x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,room ⟨y,hy⟩⟩
  obtain ⟨T,sub⟩ := (compact_laws I).elim_finite_subcover U op cover
  have all := (eventually_all_finset T).mpr (fun x _ => cost x)
  filter_upwards [all,eventually_gt_atTop 0] with n h hn
  intro G f adj
  obtain ⟨x,hx,inU⟩ := Set.mem_iUnion₂.mp (sub (empirical hn f))
  apply h x hx G f adj
  intro i
  have b : ((bucket f i).card:ℝ)/n * d x < m x i := inU i
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm,mul_comm (m x i:ℝ)] at b
  exact_mod_cast b.le

end
end ErdosFaudreeOrdmanRectangle.Lift
