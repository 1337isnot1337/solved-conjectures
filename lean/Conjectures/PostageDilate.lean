import Conjectures.PostageShiftVector

namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

theorem unit (hc : Cluster M p D) : IsCoprime (M.volume:ℤ) (M.pack (fun _ => D)) := by
  rw [Moduli.volume,Nat.cast_prod]
  apply IsCoprime.prod_left
  intro i _
  obtain ⟨b,hb⟩ := (hc i).2.2
  have hd : IsCoprime (M.m i:ℤ) (D:ℤ) := by
    exact ⟨1,-b,by linarith⟩
  obtain ⟨k,hk⟩ := M.isolate i (fun _ => D)
  rw [show M.pack (fun _ => D) = (M.co i:ℤ)*D + M.m i*k by linarith]
  exact ((M.unit i).mul_right hd).add_mul_left_right _

theorem dilation (hc : Cluster M p D) :
    ∃ u : ℤ, ∀ x δ : ℤ, u*x ≡ δ [ZMOD (M.volume:ℤ)] →
      (M.volume:ℤ) ∣ x - δ * M.pack (fun _ => D) := by
  obtain ⟨b,u,hu⟩ := unit hc
  refine ⟨u,fun x δ he => ?_⟩
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  exact ⟨b*x-k*M.pack (fun _ => D),by
    linear_combination -x * hu - M.pack (fun _ => D) * hk⟩

omit [Fintype T] [DecidableEq T] in
theorem shift_dvd {δ : ℤ} {x y z : Fin h → ℤ}
    (hz : ∀ i, act (minor W a) z i = D)
    (he : (M.volume:ℤ) ∣ (∑ i, weight M W (a i)*x i) - (∑ i, weight M W (a i)*y i) -
      δ * M.pack (fun _ => D)) (i : Fin h) :
    (M.m i:ℤ) ∣ act (minor W a) x i -
      act (minor W a) (fun j => y j + δ*z j) i := by
  rw [expand] at he
  have h : (M.volume:ℤ) ∣ M.pack
      (fun j => act (minor W a) x j - (act (minor W a) y j + δ*D)) := by
    simp only [Moduli.pack,mul_sum,← sum_sub_distrib,Pi.sub_apply] at he
    unfold Moduli.pack
    convert he using 1
    exact sum_congr rfl fun _ _ => by ring
  rw [adjust hz y δ i]
  exact M.unpack _ h i

end
end Postage.Low
