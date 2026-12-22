import Conjectures.ABSSConcentrate
import Conjectures.ABSSMixBound

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

def strength (b : Bool) (x : V) : Trial V V where
  T := S.line b x
  c i := pot A.K (A.clip (cell b x i))
  E i := lineTest G b (cell b x i)
  scale := A.B

def gram (i j : V) : Trial V V where
  T := S.line true i
  c x := A.clip (x,i)*A.clip (x,j)
  E x := sameTest G (x,i) (x,j)
  scale := A.B

theorem pot_bounds_clip {a : Cell V} (v : S.allowed a) :
    0 ≤ pot A.K (A.clip a) ∧ pot A.K (A.clip a) ≤ A.K^2 := by
  have h := pot_bounds A.k1 (A.bounds v).1 (A.bounds v).2
  have k : A.K ≤ A.K^2 := by nlinarith [A.k1]
  exact ⟨h.1,h.2.trans ((A.bounds v).2.trans k)⟩

theorem clip_product {a c : Cell V} (va : S.allowed a) (vc : S.allowed c) :
    0 ≤ A.clip a * A.clip c ∧ A.clip a * A.clip c ≤ A.K^2 := by
  exact ⟨mul_nonneg (A.between va).1 (A.between vc).1,
    (mul_le_mul (A.bounds va).2 (A.bounds vc).2 (A.between vc).1 A.pk.le).trans_eq
      (sq A.K).symm⟩

end Round

namespace State
variable (S : State G)

def energy (K : ℝ) (b : Bool) (x : V) :=
  ∑ i ∈ S.line b x, pot K (S.w (cell b x i))

def correlation (i j : V) := ∑ x ∈ S.line true i, S.w (x,i)*S.w (x,j)

theorem cols {i j x : V} (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i))
    (hx : x ∈ S.line true i) : S.allowed (x,i) ∧ S.allowed (x,j) := by
  have y := S.mem_line.mp hx
  have z := G.mem_pool.mp hj
  exact ⟨⟨y.1,hi,y.2⟩,y.1,z.1,y.2.trans z.2.symm⟩

end State
namespace Round

end Round

end
end ABSS
