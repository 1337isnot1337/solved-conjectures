import Conjectures.RohrbachMeasureSample
import Conjectures.RohrbachMeasureNet
import Conjectures.RohrbachPairMass

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

open Postage.Place

def scalePoint (h : BasisAt n A) (x : A) : Point :=
  ⟨(x.val:ℝ)/n,by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (h.1 x.property)
    have hl' : 0 ≤ (x.val:ℝ) := by exact_mod_cast hl
    have hu' : (x.val:ℝ) ≤ n := by exact_mod_cast hu
    by_cases hn : 0 < n
    · exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by simpa using hu')⟩
    simp [show n=0 by omega]⟩

theorem basis_pos (h : BasisAt n A) : 0 < A.card := card_pos.mpr ⟨0,h.zero⟩

def empirical (h : BasisAt n A) : Dist :=
  sample (scalePoint h) (by rw [Fintype.card_coe];exact basis_pos h)

theorem empirical_bound (h : BasisAt n A) {S : Set ℝ} (hs : MeasurableSet S) :
    (2:ℝ)*(net n S).card ≤ (sums (empirical h)).real S * (A.card:ℝ)^2 + A.card := by
  let P := fun p : A × A => addPair (scalePoint h p.1,scalePoint h p.2) ∈ S
  have ha : ∀ i ∈ net n S, i ≤ n := fun i hi =>
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
  have hh : ∀ i ∈ net n S, ∀ p, pairSum A p = i → P p := by
    intro i hi p he
    have he' : (p.1.val:ℝ) + (p.2.val:ℝ) = (i:ℝ) := by
      unfold pairSum at he
      exact_mod_cast he
    change (p.1.val:ℝ)/n + (p.2.val:ℝ)/n ∈ S
    rw [← add_div,he']
    exact (mem_filter.mp hi).2
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast basis_pos h
  rw [empirical,sample_prod _ _ hs,Fintype.card_coe,div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast pair_count h P ha hh

end
end Rohrbach
