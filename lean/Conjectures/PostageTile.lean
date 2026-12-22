import Conjectures.PostageDilate

namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

/-- The low digit separates words at a fixed set of main labels when
their sums are close and one auxiliary label agrees. -/
structure Tile (h : ℕ) (T : Type) (n B : ℕ) where
  q : ℕ
  mark : T → Fin n → ℤ
  pos : 0 < n
  lower : n^h ≤ q
  separate : ∀ (a : Fin h ↪ T) (x y : Fin h → Fin n) (δ : ℤ),
    δ.natAbs ≤ B →
    ((∑ i, mark (a i) (x i)) - (∑ i, mark (a i) (y i))) ≡ δ [ZMOD (q:ℤ)] →
    (δ = 0 ∨ ∃ j, x j = y j) → x = y ∧ δ = 0

omit [Fintype T] [DecidableEq T] in
theorem positive (A : Tile h T n B) : 0 < A.q := (pow_pos A.pos _).trans_le A.lower

variable {K : ℕ} {δ : ℤ} {x y : Fin h → Fin n}

theorem interval {z : ℤ} (hk : z.natAbs ≤ K) (hd : δ.natAbs ≤ B) (x y : Fin n) :
    tight (n+B*K) x.val ((y.val:ℤ)+δ*z) := by
  have hb : (δ*z).natAbs ≤ B*K := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hd hk
  unfold tight
  omega

omit [Fintype T] [DecidableEq T] in
theorem apart (hs : Safe (minor W) D H) (hc : Cluster M p D)
    (hn : n+B*K+H ≤ p) {z : Fin h → ℤ}
    (hz : ∀ i, act (minor W a) z i = D) (hu : ∀ j, z j ≠ 0)
    (hk : ∀ j, (z j).natAbs ≤ K) (hd : δ.natAbs ≤ B)
    (he : (M.volume:ℤ) ∣ ((∑ i, weight M W (a i)*(x i).val) -
      (∑ i, weight M W (a i)*(y i).val)) - δ * M.pack (fun _ => D))
    (hδ : δ = 0 ∨ ∃ j, x j = y j) : x = y ∧ δ = 0 := by
  have hh := hs.solve hc hn a
    (x:=fun j => (x j).val) (y:=fun j => (y j).val + δ*z j)
    (fun j => interval (hk j) hd _ _) (shift_dvd hz he)
  have h0 : δ = 0 := by
    rcases hδ with h|⟨j,hj⟩
    · exact h
    have ht := congrFun hh j
    have ho : δ*z j = 0 := by simpa [hj] using ht.symm
    exact (mul_eq_zero.mp ho).resolve_right (hu j)
  refine ⟨?_,h0⟩
  funext j
  apply Fin.ext
  simpa [h0] using congrFun hh j

end
end Postage.Low
