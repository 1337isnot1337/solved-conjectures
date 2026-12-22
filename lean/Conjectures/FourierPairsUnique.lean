import Conjectures.FourierPairsGood

/-! Any two pairs realizing a stable four-sum are disjoint and exhaust the four-set. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]
variable {L Q : Finset G} {a b c d u v x y z : G}

theorem representation (st : Stable L Q) (four : Q.card = 4)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) (ab : a ≠ b) (cd : c ≠ d)
    (sum : a+b+c+d = ∑ i ∈ Q, i) : ({a,b,c,d} : Finset G) = Q := by
  have ac : a ≠ c := by
    rintro rfl
    exact no_pair st four hb hd ((congrArg (· + d) ((swap a b a).trans
      (by rw [twice,zero_add]))).symm.trans sum)
  have ad : a ≠ d := by
    rintro rfl
    exact no_pair st four hb hc ((by rw [show a+b+c+a = a+a+(b+c) by ac_rfl,twice,zero_add] :
      a+b+c+a = b+c).symm.trans sum)
  have bc : b ≠ c := by
    rintro rfl
    exact no_pair st four ha hd (by simpa only [flip] using sum)
  have bd : b ≠ d := by
    rintro rfl
    exact no_pair st four ha hc (by rwa [swap (a+b) c b,flip] at sum)
  have sep : separate (a,b,c,d) := ⟨ab,ac,ad,bc,bd,cd⟩
  exact st _ (by simp [insert_subset_iff,ha,hb,hc,hd]) (underlying_card sep).le
    ((quad_sum sep).trans sum)

def six (z a b c d : G) : Finset G := {z+a+b,z+a+c,z+a+d,z+b+c,z+b+d,z+c+d}

omit [Module (ZMod 2) G] in
theorem in_six (hu : u ∈ ({a,b,c,d} : Finset G)) (hv : v ∈ ({a,b,c,d} : Finset G))
    (uv : u ≠ v) (z : G) : z+u+v ∈ six z a b c d := by
  simp only [mem_insert,mem_singleton] at hu hv
  simp only [six,mem_insert,mem_singleton]
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
    first | exact (uv rfl).elim | solve_by_elim (maxDepth := 8) [Or.inl,Or.inr,swap]

end
end FourierDim.Pairs
