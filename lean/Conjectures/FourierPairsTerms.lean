import Conjectures.FourierPairsNonzero

/-! On the translated pair sums, the six ordered terms give twice the matching score. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]
variable {L Q : Finset G} {a b c d x y z : G}

def Represented (L : Finset G) (z x : G) := ∃ i ∈ L, ∃ j ∈ L, x = z+i+j

def weight (f : G → ℝ) (z a b : G) := f (z+a+b)

theorem in_six_of_pair (st : Stable L Q) (four : Q.card = 4)
    (eq : Q = {a,b,c,d}) (hx : Represented L z x) (hy : Represented L z y)
    (sum : x+y = ∑ i ∈ Q, i) : x ∈ six z a b c d := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hx
  obtain ⟨i,hi,j,hj,rfl⟩ := hy
  rw [difference] at sum
  have uv : u ≠ v := by
    rintro rfl
    exact no_pair st four hi hj (by simpa only [twice,zero_add] using sum)
  have ij : i ≠ j := by
    rintro rfl
    exact no_pair st four hu hv (by simpa only [flip] using sum)
  have all := (representation st four hu hv hi hj uv ij sum).trans eq
  exact in_six (by rw [← all]; simp) (by rw [← all]; simp) uv z

omit [DecidableEq G] in
private theorem across {t : G} (z : G) (h : a+b+c+d = t) :
    z+a+b+t = z+c+d ∧ z+c+d+t = z+a+b := by
  rw [← h,← difference z a b c d,drop_two,add_comm (z+a+b) (z+c+d),drop_two]
  exact ⟨rfl,rfl⟩

theorem sum_terms (f : G → ℝ) (z : G) (sep : separate (a,b,c,d)) {t : G}
    (h : a+b+c+d = t) (nt : t ≠ 0) :
    (∑ i ∈ six z a b c d, f i * f (i+t)) = 2*matching (weight f z) a b c d := by
  have one := across z h
  have two := across z (show a+c+b+d = t by rwa [swap a c b])
  have three := across z (show a+d+b+c = t by rwa [swap a d b,swap (a+b) d c])
  rw [sum_six z sep (h ▸ nt),one.1,one.2,two.1,two.2,three.1,three.2]
  unfold matching weight
  ring

end
end FourierDim.Pairs
