import Conjectures.YanPengCoreLoss
import Conjectures.YanPengCoreAvoid

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

theorem rich_classes (hr : 3 ≤ r) (hq : 2*r ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] {G : Graph V}
      {W : Finset V} {x : V} (c : V → Fin q), N ≤ W.card → x ∉ W →
      On G (insert x W) → IsUniform r G →
      ((r:ℝ)*level r q-δ)*(W.card:ℝ)^(r-1) ≤ (degree G x:ℝ) →
      (∀ i, ((part c W i).card:ℝ) ≤ (1/(q:ℝ)+δ)*W.card) →
      (∀ e ∈ star G x, Set.InjOn c ↑(e.erase x)) →
      ∃ j, ∀ i, i ≠ j → (W.card:ℝ)/((K r:ℝ)*q) ≤
        (((part c W i).filter fun y => Strong r (q+1) (W.card+1) G x y).card:ℝ) := by
  obtain ⟨δ,hδ,gap⟩ := gap_loss hr hq
  refine ⟨δ,hδ,1 + space r (q+1)*2^(r-3)*(K r*q),?_⟩
  intro V inst G W x c size hx onW u deg b cross
  have pos : 0 < W.card := by omega
  have pos' : 0 < (W.card:ℝ) := by exact_mod_cast pos
  let Rich (i : Fin q) := (W.card:ℝ)/((K r:ℝ)*q) ≤
    (((part c W i).filter fun y => Strong r (q+1) (W.card+1) G x y).card:ℝ)
  have small (i : Fin q) (h : ¬Rich i) :
      ((hitClass G x c i).card:ℝ) ≤ 2/((K r:ℝ)*q)*(W.card:ℝ)^(r-1) :=
    (Nat.cast_le.mpr (hitClass_bound u onW hx c i)).trans
      (small_class_loss hr hq (by omega) pos (le_of_not_ge h))
  by_cases good : ∀ i, Rich i
  · exact ⟨⟨0,by omega⟩,fun i _ => good i⟩
  obtain ⟨i,hi⟩ := not_forall.mp good
  refine ⟨i,?_⟩
  intro j ne
  change Rich j
  by_contra hj
  have low := mul_lt_mul_of_pos_right gap (pow_pos pos' (r-1))
  have high := avoid_two ne u onW cross b
  rw [mul_pow] at high
  have up := high.trans (add_le_add (add_le_add (small j hj) (small i hi)) le_rfl)
  apply (not_le.mpr low)
  refine (deg.trans up).trans_eq ?_
  ring

end
end YanPengSparsePerfection.Turan
