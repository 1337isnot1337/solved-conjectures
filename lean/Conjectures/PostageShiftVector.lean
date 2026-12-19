import Conjectures.PostageReplace

namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

variable {z : Fin h → ℤ}

omit [Fintype T] [DecidableEq T] in
theorem nonzero (hr : Regular (replace W a j)) (hd : 0 < D)
    (hz : ∀ i, act (minor W a) z i = D) : z j ≠ 0 := by
  intro hj
  obtain ⟨U,d,hi⟩ := hr
  let w := Function.update z j (-(D:ℤ))
  have hw : act (replace W a j) w = 0 := by
    funext i
    have hh : ∀ k ∈ univ.erase j, replace W a j i k * w k = minor W a i k * z k := by
      intro k hk
      simp [replace,w,minor,(mem_erase.mp hk).1]
    have hu := hz i
    rw [act,← add_sum_erase _ _ (mem_univ j),hj,mul_zero,zero_add] at hu
    rw [act,← add_sum_erase _ _ (mem_univ j),sum_congr rfl hh,hu]
    simp [replace,w]
  have hx : ran (replace W a j) (re w) = ran (replace W a j) (0 : Fin h → ℝ) := by
    rw [ran_int,hw]
    ext k
    simp [re,ran]
  have ht := congrFun (hi.injective hx) j
  simp [re,w] at ht
  omega

omit [DecidableEq T] in
theorem vectors (hs : Safe (minor W) D H) (hr : ∀ a j, Regular (replace W a j)) :
    ∃ K : ℕ, ∀ a : Fin h ↪ T, ∃ z : Fin h → ℤ, (∀ i, act (minor W a) z i = D) ∧
      (∀ j, z j ≠ 0) ∧ ∀ j, (z j).natAbs ≤ K := by
  have ex (a : Fin h ↪ T) : ∃ z, ∀ i, act (minor W a) z i = (D:ℤ) := by
    obtain ⟨U,d,hi,hd,_⟩ := hs.2.2.2 a
    obtain ⟨x,hx⟩ := hi.integral (fun _ => (D:ℤ)) (fun _ => by exact_mod_cast hd)
    rw [ran_int] at hx
    exact ⟨x,fun i => Int.cast_injective (α:=ℝ) (congrFun hx i)⟩
  choose z hz using ex
  refine ⟨∑ a : Fin h ↪ T, ∑ i, (z a i).natAbs,fun a =>
    ⟨z a,hz a,fun j => nonzero (hr a j) hs.1 (hz a),fun j => ?_⟩⟩
  exact (single_le_sum (f:=fun i => (z a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ i, (z a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ a))

omit [Fintype T] [DecidableEq T] in
theorem adjust (hz : ∀ i, act (minor W a) z i = (D:ℤ)) (x : Fin h → ℤ)
    (δ : ℤ) (i : Fin h) :
    act (minor W a) (fun j => x j + δ*z j) i =
      act (minor W a) x i + δ*D := by
  rw [← hz i]
  simp only [act,mul_add,sum_add_distrib,mul_sum,mul_left_comm δ]

end
end Postage.Low
