import Conjectures.CagePrimeResult
import Conjectures.CagePrimeMatrix

/-! Translate the arithmetic conjugacy statement for the characteristic
polynomial to counts of normalized spectral indices. -/

namespace MooreGap.Cage.Prime
open Finset Spectrum
noncomputable section

variable {V : Type} [Fintype V]

private theorem count_eq (x : V → ℝ) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    (univ.filter (fun v => x v/t = b)).card = (univ.val.map x).count (t*b) := by
  rw [Multiset.count_map,← Finset.filter_val,← Finset.card_def]
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and,div_eq_iff ht.ne',mul_comm b,eq_comm (a := x v)]

variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem paired (h : (G.adjMatrix ℝ).IsHermitian) {d : ℕ} (hd : 3 ≤ d)
    {t : ℝ} (ht : 0 < t) (et : t = Real.sqrt ((d:ℝ)-1)) (i j : Fin 256) :
    (univ.filter (fun v => h.eigenvalues v/t = Roots.alpha i)).card +
      (univ.filter (fun v => h.eigenvalues v/t = -Roots.alpha i)).card =
    (univ.filter (fun v => h.eigenvalues v/t = Roots.alpha j)).card +
      (univ.filter (fun v => h.eigenvalues v/t = -Roots.alpha j)).card := by
  have integ (u v : V) : ∃ n : ℤ, G.adjMatrix ℝ u v = (n:ℝ) :=
    ⟨G.adjMatrix ℤ u v,by simp⟩
  obtain ⟨p,mon,sp,roots⟩ := Joint.charpoly h (eigen h) integ
  have eq : t = Real.sqrt (↑(d-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,et]
  simp only [count_eq _ ht,mul_neg]
  rw [eq]
  exact exact_hits mon sp roots (by omega : 2 ≤ d-1) i j

end
end MooreGap.Cage.Prime
