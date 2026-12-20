import Conjectures.UlamManyQuantity
import Conjectures.UlamManyCompletions

/-! Many high-codegree pairs in each nonexceptional host yield enough common triples. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem large_pairs (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
    Inputs H m → 0 < m → Window k n m → ∀ (i : Fin k) (R : Fin k → System (Fin n)),
    (∀ j, R j ⊆ H j) → m ≤ 2*(R i).card → ((Duo.supp (R i)).card:ℝ) ≤ 3*s m*log n →
    (∀ j, j ≠ i → ∀ v, (degree (R j) v:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) →
    (∀ j, j ≠ i → m ≤ 8*((R j).filter (largePair (R j) ((n:ℝ)^(1-a k)))).card) →
    ∃ F, Piece H F ∧ c*s m*log n ≤ F.card := by
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [quantity hk,log_large,eventually_gt_atTop 1] with n get hl hn
  intro m H h _ win i R sub many small _ high
  have pV : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let _ : NeZero n := ⟨by omega⟩
  have pn : 0 < (n:ℝ) := by positivity
  obtain ⟨q,room,source,other,cost⟩ := get win
  have tr (j : Fin k) : Triple (R j) := fun e he => (h j).1 e (sub j he)
  rw [← Fintype.card_fin n] at room
  obtain ⟨f,left⟩ := select_bases (tr i) pV (source_large (tr i) many hl small) room source
  have right (j : Fin k) (ne : j ≠ i) : ∃ g : Fin q × Fin 2 ↪ Fin n,
      ∀ u, (n:ℝ)^(-a k)/2*n ≤ (leaves (R j) g u).card := by
    obtain ⟨g,dense⟩ := select_bases (tr j) pV (high j ne) room other
    refine ⟨g,fun u => le_trans ?_ (dense u)⟩
    rw [sub_eq_add_neg,rpow_add pn,rpow_one]
    exact le_of_eq (by ring)
  obtain ⟨F,g,cnt⟩ := aligned_piece sub left right (by positivity)
  exact ⟨F,g,by rw [one_mul]; exact cost.trans cnt⟩

end
end Ulam.Many
