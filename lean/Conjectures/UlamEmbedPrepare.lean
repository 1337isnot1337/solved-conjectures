import Conjectures.UlamEmbedChoose
import Conjectures.UlamEmbedQuality
import Conjectures.UlamEmbedRectangle
import Conjectures.UlamConcentratedTarget

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {Q R : System V} {l : Finset V → Finset V}
    {N t L z W b a A : ℝ}

theorem prepare (s : Scale V N t L z W b) (hl : L = log (Fintype.card V))
    (ha : 0 < a) (hA : 0 < A)
    (ab : b ≤ a/100) (ab' : b ≤ a/(100*A)) (ba : b ≤ 1/(100*A))
    (q : Pairs Q) (supp : ((Q.biUnion id).card:ℝ) ≤ A*t*L)
    (size : a*t^2 ≤ Q.card) (r : Pairs R)
    (mass : a*Fintype.card V*t^2/z^2 ≤ R.card) (lab : Labels R l N) :
    Found Q R l (goal t L W b) := by
  have hn := s.pos
  have hv : (0:ℝ) < Fintype.card V := by rw [s.card]; positivity
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hv)
  rcases rectangle s r mass ab with ⟨S,hS,rs,H,lo,hi,meet⟩|⟨S,hS,d,U,many,big⟩
  · have qs : N^662 ≤ (Q.card:ℝ) :=
      (s.pow (by decide : 662 ≤ 663)).trans (s.small.trans
        ((mul_le_mul_of_nonneg_right (by linarith only [ab,ha] : b ≤ a) (sq_nonneg t)).trans size))
    exact (concentrated s.big s.card q (r.mono hS) (lab.mono hS)
      (Q_sup s supp hA ba) qs rs H lo hi meet).mono (Subset.refl _) hS s.price_le
  obtain ⟨T,Y,B,st,sy,rows,total⟩ := quality s q size supp ha hA ab ab' ba
  have w : Spread S U N t z b := ⟨r.mono hS,d,many,big⟩
  exact (w.choose s hl q (lab.mono hS) st sy B rows total).mono (Subset.refl _) hS le_rfl

end
end Ulam.Embed
