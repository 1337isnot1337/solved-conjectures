import Conjectures.CoverProductTwice
import Conjectures.CoverProductStar

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
/-- A bad system of positive excess must be on the boundary. -/
theorem Bad.limit (g : Bad V E r q d h) : h ≤ 1 := by
  induction q generalizing V E h with
  | zero => have := g.pos; omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact g.first_limit
    by_contra! hh
    apply g.full_absurd (m:=m) hh
    intro A ha
    obtain ⟨R,P,M,i,u⟩ := g.cut (g.sys.one ha) (g.sys.inside ha) (Nat.add_comm 1 m)
      (by omega)
    have hi := ih u.rest
    have he : i = 0 := by
      by_contra h
      have h' : i = 1 := by omega
      subst i
      exact u.no_one hh
    subst i
    exact ⟨R,P,M,u⟩

theorem interior (g : Parameters V E r k t) (hr : 3 ≤ r) (hn : V.card = q*r+d+h)
    (hk : k+r = q*r+d+1) (hq : 1 ≤ q) (hd : d < r) (hh : 2 ≤ h) : t ≤ q+h := by
  have hc := g.1.density g.2.1 (by omega : V.card+1 = k+(r+h))
  apply g.2.2.2
  by_contra hb
  have hu : Bad V E r q d h := ⟨g.1,hn,hc,hb,hr,hq,hd⟩
  have := hu.limit
  omega

theorem interior_exact (hr : 3 ≤ r) (hn : V.card = q*r+d+h)
    (hk : k+r = q*r+d+1) (hq : 1 ≤ q) (hd : d < r) (hh : 2 ≤ h) :
    (∃ E, Parameters V E r k (q+h)) ∧ ∀ E t, Parameters V E r k t → t ≤ q+h :=
  ⟨attain_ordinary hr hn hk hq hd (by omega),fun _ _ g => interior g hr hn hk hq hd hh⟩

end
end CoverProduct
