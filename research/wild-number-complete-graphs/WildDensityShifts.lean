import WildColumnLayout

/-!
# A class on three teams without a repeated rooted triple

Reuse the ordinary columns with the origin in the next team
set to zero. The last origin then gives the translation.
-/

namespace WildExchange.Double.Density.Shifts
open Finset WildFour Cyclic Pairs

def part (i : Layer) : List Block :=
  if i = 0 then [0,2,4,7,9] else if i = 1 then [0,1,2,6,7] else [1,4,7,9,10]

def fits (a : Port) (u : Block) :=
  (part a.2).contains (u-a.1) && !(part (a.2-1)).contains (0-u-a.1)

def partner (a : Port) (u : Block) : Point → Point :=
  basic a.2 (tab fun k => if k = a.2 then a.1 else if k = a.2+1 then 0 else u)

private theorem root (a : Port) (u : Block) : partner a u none = some a := by
  simp [partner,basic]

set_option maxHeartbeats 20000000 in
private theorem check : ∀ a u, fits a u = true → ∀ b v, fits b v = true →
    partner a u (some b) = partner b v (some a) → a = b := by decide +kernel

variable {C : Type*} (F : Factorization Point C)

def allowed := ∀ c, ∃ a u, fits a u = true ∧ F.mate c = partner a u

theorem square_free (hyp : allowed F) (c d : C)
    (e : F.mate c (F.mate d none) = F.mate d (F.mate c none)) : c = d := by
  obtain ⟨a,u,p,h⟩ := hyp c
  obtain ⟨b,v,q,k⟩ := hyp d
  rw [h,k,root,root] at e
  have eq : F.mate c none = F.mate d none := by rw [h,k,root,root,check a u p b v q e]
  exact (F.mate_colour c none).symm.trans
    ((congrArg (F.colour none) eq).trans (F.mate_colour d none))

end WildExchange.Double.Density.Shifts
