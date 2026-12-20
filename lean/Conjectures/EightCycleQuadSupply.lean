import Conjectures.EightCycleQuadPlane
import Conjectures.EightCycleQuadThin
import Conjectures.EightCyclePlaneSupply

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n : ℕ}

theorem sparse_constant {m j : ℕ} (hk : 0 < k) (hj : j ≤ k)
    (hv : 4*(3^k)^4 ≤ n*3^j) (hm : 8*m ≤ n*3^k) :
    AtMost n m ((2*3^j)^4) := by
  obtain ⟨A,B,fa,fb,R,ha,hb,reg,g⟩ := Plane.supply k j hk hj
  refine tune (T:=R) ha hb hv hm (Nat.succ_le_of_lt (by positivity)) ?_ (fun S sub c => c.constant g sub)
  rw [arcs_count R reg]
  omega

theorem sparse_thin {m j : ℕ} (hk : 0 < k) (hj : j ≤ k)
    (hv : 4*(3^k)^4 ≤ n*3^j) (hm : 8*m ≤ n*3^k) :
    AtMost n m (32*3^j+16*(80*k)^2+(80*k)^4) := by
  obtain ⟨A,B,fa,fb,R,ha,hb,reg,g⟩ := Plane.supply k j hk hj
  obtain ⟨T,sub,den,left,right⟩ :=
    thinning g (by omega : 4 ≤ 80*k) (size_cap hk ha hb)
  rw [arcs_count R reg] at den
  refine tune (T:=T) ha hb hv hm (Nat.succ_le_of_lt (by positivity)) den ?_
  intro S s cl
  exact (large_bound g sub left right (by omega) S s cl).trans_eq (by ring)

end
end EightCycle.Quad
