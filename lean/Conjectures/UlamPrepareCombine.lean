import Conjectures.UlamPrepareAligned
import Conjectures.UlamPrepareRemove
import Conjectures.UlamManyLargePairs
import Conjectures.UlamManyLargeCorner

/-! Combine the two large codegree alternatives with simultaneous row alignment. -/

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

variable {H R : Fin k → System (Fin n)}

private theorem weaken {x d : ℝ} (hd : 0 < d) (le : d ≤ x)
    (hl : 1 ≤ log n) (hm : 0 < m) (hw : 1 ≤ W k n m)
    (large : ∃ F, Piece H F ∧ x*s m*log n ≤ F.card) :
    ∃ F, Piece H F ∧ d*s m*log n/W k n m ≤ F.card := by
  obtain ⟨F,h,g⟩ := large
  have ps := s_pos hm
  have pl : 0 < log n := by linarith
  exact ⟨F,h,(div_le_self (by positivity) hw).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le ps.le) pl.le).trans g)⟩

theorem supported (hk : 4 ≤ k) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
      Inputs H m → 0 < m → Window k n m →
      ∀ (i : Fin k) (R : Fin k → System (Fin n)), (∀ j, R j ⊆ H j) →
      m ≤ 2*(R i).card → ((Duo.supp (R i)).card:ℝ) ≤ 3*s m*log n →
      (∀ j, j ≠ i → ∀ v, (degree (R j) v:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) →
      (∀ j, j ≠ i → 5*m ≤ 8*(R j).card) →
      ∃ F, Piece H F ∧ d*s m*log n/W k n m ≤ F.card := by
  obtain ⟨dx,hx,px⟩ := large_pairs hk
  obtain ⟨dy,hy,py⟩ := large_corner hk
  obtain ⟨dz,hz,pz⟩ := aligned hk
  let d := min dx (min dy dz)
  have dp : 0 < d := lt_min hx (lt_min hy hz)
  refine ⟨d,dp,?_⟩
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [px,py,pz,lim.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1]
    with n pairs corners align hl hn
  intro m H inp hm win i R sub mass size cap many
  have hw := win.weight hk (by exact_mod_cast hn) hl hm
  by_cases allp : ∀ j, j ≠ i → m ≤ 8*((R j).filter (largePair (R j) ((n:ℝ)^(1-a k)))).card
  · exact weaken dp (min_le_left _ _) hl hm hw (pairs inp hm win i R sub mass size cap allp)
  obtain ⟨j,t⟩ := not_forall.mp allp
  obtain ⟨ne,small⟩ := not_imp.mp t
  obtain ⟨T,hT,eq,cnt,rare⟩ := remove_pairs i j ne mass many (lt_of_not_ge small) (by positivity)
  have ss (l) := (hT l).trans (sub l)
  have sz : ((Duo.supp (T i)).card:ℝ) ≤ 3*s m*log n := eq.symm ▸ size
  have deg : ∀ l, l ≠ i → ∀ v, (degree (T l) v:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k := by
    intro l li v
    refine le_trans (Nat.cast_le.mpr ?_) (cap l li v)
    exact card_le_card (filter_subset_filter _ (hT l))
  by_cases allc : ∀ l, l ≠ i →
      m ≤ 8*((T l).filter (corner (T l) (B n m*(n:ℝ)^(-a k)))).card
  · exact weaken dp ((min_le_right _ _).trans (min_le_left _ _)) hl hm hw
      (corners inp hm win i T ss (cnt i) sz deg allc)
  obtain ⟨l,o⟩ := not_forall.mp allc
  obtain ⟨li,few⟩ := not_imp.mp o
  obtain ⟨F,piece,g⟩ := align inp hm win i T ss cnt sz deg ⟨j,ne,rare⟩
    ⟨l,li,lt_of_not_ge few⟩
  have ps := s_pos hm
  have pl : 0 < log n := by linarith
  have pw : 0 < W k n m := by linarith
  have le : d ≤ dz := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨F,piece,(div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le ps.le) pl.le) pw.le).trans g⟩

end
end Ulam.Moment
