import Conjectures.UlamTwoLinks
import Conjectures.UlamCenter

/-! When the accumulated piece is small, a maximal choice of centres has many vertices in reserve in the second host. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m s h j : ℕ} {A B F : System (Fin n)} {C S T : Finset (Fin n)}
  {x y : Fin n} {p : Equiv.Perm (Fin n)} {t c u z : ℝ}


theorem selection (u : Big n m t) (a : Triple A) (b : Triple B) (cb : B.card = m)
    (deg : ∀ y, (degree B y:ℝ) ≤ n*(log n)^2)
    (miss : ¬ Hit A B z) (cap : z ≤ t*log n) (C : Finset (Fin n)) (w : ℝ) :
    ∃ S ⊆ C, ∃ F : System (Fin n), ∃ Q : System (Fin n), Pairs Q ∧ t^2/2 ≤ Q.card ∧
    w*S.card < z ∧ ((supp F).card:ℝ) ≤ 3*t*log n ∧
    ∀ x ∈ C, x ∉ S → x ∉ supp F ∧ ¬ Hit (link (free A C F x) x) Q w := by
  obtain ⟨S,sc,F,fs,p,hp,size,stop⟩ := stopped a B C w
  have few : (F.card:ℝ) < z := lt_of_not_ge (fun l => miss ⟨F,fs,p,hp,l⟩)
  have sf : ((supp F).card:ℝ) ≤ 3*t*log n := by
    have k : ((supp F).card:ℝ) ≤ F.card*3 := by
      exact_mod_cast (support_bound (F:=F) (r:=3) (fun _ he => a _ (fs he)))
    linarith only [k,few,cap]
  let T := (supp F).map p.toEmbedding
  obtain ⟨y,hy⟩ := residual (T:=T) u b cb deg (by rw [show T.card = (supp F).card from card_map _]; exact sf)
  refine ⟨S,sc,F,link (avoid B T) y,?_,hy,size.trans_lt few,sf,?_⟩
  · exact link_pairs (fun _ he => b _ (avoid_sub _ _ he)) _
  exact fun x hx nx => ⟨(stop x hx nx).1,(stop x hx nx).2 y⟩

theorem first_stop (u : Big n m t) (a : Triple A) (b : Triple B) (cb : B.card = m)
    (deg : ∀ y, (degree B y:ℝ) ≤ n*(log n)^2)
    (miss : ¬ Hit A B z) (cap : z ≤ t*log n/200) (C : Finset (Fin n)) :
    ∃ S ⊆ C, ∃ F : System (Fin n), (S.card:ℝ) ≤ (log n)^2 ∧
      ((supp F).card:ℝ) ≤ 3*t*log n ∧
      ∀ x ∈ C, x ∉ S → x ∉ supp F ∧
        ((link (free A C F x) x).card:ℝ) ≤ n*t/(50*log n) := by
  have pt := u.pt
  have pl := u.pl
  obtain ⟨h,lo,hi,cnt⟩ := u.threshold
  obtain ⟨S,sc,F,Q,q,many,size,sf,stop⟩ := selection u a b cb deg miss
    (by linarith only [cap,u.unit]) C h
  refine ⟨S,sc,F,?_,sf,?_⟩
  · apply (mul_le_mul_iff_right₀ pt).mp
    linarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_lt_mul_of_pos_right (size.trans_le cap) pl]
  intro x hx nx
  obtain ⟨xf,no⟩ := stop x hx nx
  have d : (link (free A C F x) x).card < 2*Fintype.card (Fin n)*h := by
    apply lt_of_not_ge
    intro dense
    have small : 2*h*h ≤ Q.card := by exact_mod_cast cnt.trans many
    let _ : Nonempty (Fin n) := ⟨x⟩
    exact no (link_piece (link_pairs (fun _ he => a _ (avoid_sub _ _ he)) _) q dense small)
  rw [Fintype.card_fin] at d
  refine ⟨xf,le_trans (by exact_mod_cast d.le : ((link (free A C F x) x).card:ℝ) ≤ 2*n*h) ?_⟩
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) n)]

end
end Ulam.Duo
