import Conjectures.YanPengVertexStrong
import Conjectures.YanPengStableDefs

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {N M : ℕ} {δ ζ η : ℝ}

theorem Plan.recover (p : Plan F a b r q N δ ζ) (h : η ≤ ζ) (hm : N ≤ M) :
    Recover r q M F ((r:ℝ)*level r q - η) := by
  intro V inst fi G P U W ug onU free sub onW _ hsize large high partite
  obtain ⟨c,cro⟩ := partite
  have u : IsUniform r P := fun e he => ug e (sub he)
  have high' : MinDegree P W (((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1)) :=
    fun z hz => le_trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left h _) (by positivity)) (high z hz)
  have supply := (p.prepare c (hm.trans large) hsize sub onW u cro high').1
  exact ⟨c,supply.recover p.ctrl ug onU free⟩

end Place

end
end YanPengSparsePerfection.Turan
