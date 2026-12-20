import Conjectures.ABSSLoadPair

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem pairs_sparse {τ : ℝ} (pb : 0 < A.B) (pd : 0 < A.d) (pq : 0 < A.Q)
    (small : (A.d+A.Q+1)*(A.d*A.Q) + (A.d*A.Q)*(A.d+A.Q) + 2*A.B*(A.d+A.Q)
      ≤ τ * (A.B*A.d*A.Q)) {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (A.pairsTest b x).Sparse A τ := by
  refine ⟨mul_pos (mul_pos pb pd) pq, State.size_arcs A.sh hx, ?_, ?_,
    fun _ h => (A.pairs_load hx h).trans small⟩
  · intro u hu
    obtain ⟨hi,v,_⟩ := S.arc.mp (show u ∈ S.arcs b x from hu)
    exact A.clip_product (S.valid.mpr ⟨hx,hi⟩) v
  · intro u hu
    obtain ⟨hi,v,e⟩ := S.arc.mp (show u ∈ S.arcs b x from hu)
    have vv := (S.valid (b:=b) (x:=x) (i:=u.1)).mpr ⟨hx,hi⟩
    exact (A.edge_test vv v e b).2.trans (by linarith [A.hz_le vv,A.hz_le v,A.h1])

theorem thin {τ : ℝ} (pb : 0 < A.B) (pd : 0 < A.d) (pq : 0 < A.Q)
    (wide : 4*(A.d+A.Q+1) ≤ τ*A.B) (sd : 8 ≤ τ*A.d) (sq : 8 ≤ τ*A.Q) :
    A.Thin τ := by
  refine ⟨fun b _ h => A.strength_sparse pb (by linarith) b h,
    fun _ _ h => A.pairs_sparse pb pd pq ?_ h,fun _ h _ r => A.gram_sparse pb (by linarith) h r⟩
  have e1 := mul_le_mul_of_nonneg_right wide (mul_pos pd pq).le
  have e2 := mul_le_mul_of_nonneg_right sd (mul_pos pb pq).le
  have e3 := mul_le_mul_of_nonneg_right sq (mul_pos pb pd).le
  linarith only [e1,e2,e3, mul_pos pd pq,mul_pos (mul_pos pd pq) pd,mul_pos (mul_pos pd pq) pq]

end Round

end
end ABSS
