import Conjectures.UlamManyHubs
import Conjectures.UlamManyDensity

/-! Two incident high-codegree pairs in many triples of every nonexceptional system. Align the nonexceptional links first and attach the exceptional link at the end. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo

theorem large_corner (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
    Inputs H m → 0 < m → Window k n m → ∀ (i : Fin k) (R : Fin k → System (Fin n)),
    (∀ j, R j ⊆ H j) → m ≤ 2*(R i).card → ((Duo.supp (R i)).card:ℝ) ≤ 3*s m*log n →
    (∀ j, j ≠ i → ∀ v, (degree (R j) v:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) →
    (∀ j, j ≠ i → m ≤ 8*((R j).filter (corner (R j) (B n m*(n:ℝ)^(-a k)))).card) →
    ∃ F, Piece H F ∧ c*s m*log n ≤ F.card := by
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [corner_scales hk,log_large,eventually_gt_atTop 1] with n scale hl hn
  intro m H h hm win i R sub many small deg high
  obtain ⟨room,cost⟩ := scale win
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by positivity
  have pl := log_pos nn
  have ps := s_pos hm
  have pb := B_pos nn hm
  have tr (j : Fin k) : Triple (R j) := fun e he => (h j).1 e (sub j he)
  have targets (j : Fin k) (ne : j ≠ i) :
      ∃ x, ∃ Q ⊆ link (H j) x, Duo.Pairs Q ∧
        ((supp Q).card:ℝ) ≤ width k n m ∧ width k n m^2*discount k n ≤ Q.card := by
    obtain ⟨x,Q,qs,good,few⟩ := typical (tr j) nn hm (deg j ne) (high j ne)
    refine ⟨x,Q,qs.trans (link_mono (sub j) x),fun _ he => (tr j).pair (qs he),few,?_⟩
    rw [disc nn]
    exact good
  have ex : ∃ x, ∃ Q ⊆ link (H i) x, Duo.Pairs Q ∧
      ((supp Q).card:ℝ) ≤ 3*s m*log n ∧
      (3*s m*log n)^2*(1/(54*(log n)^3)) ≤ Q.card := by
    obtain ⟨x,big,few⟩ := exceptional (tr i) (by omega) hm hl many small
    refine ⟨x,_,link_mono (sub i) x,link_pairs (tr i) _,few,le_trans ?_ big⟩
    exact le_of_eq (by field_simp; ring)
  obtain ⟨F,g,cnt⟩ := hubs hk (by unfold width; positivity) (by positivity) room
    (by unfold discount; positivity) targets ex (by positivity)
  rw [disc nn] at cnt
  exact ⟨F,g,by rw [one_mul]; exact cost.trans cnt⟩

end
end Ulam.Many
