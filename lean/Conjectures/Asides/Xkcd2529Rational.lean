import Conjectures.Asides.Xkcd2529A3
import Conjectures.Asides.Xkcd2529B3
import Conjectures.Asides.Xkcd2529C4
import Conjectures.Asides.Xkcd2529D4
import Conjectures.Asides.Xkcd2529E4

/-! # The exact rational series at spacings three and four -/

namespace MarbleWalk.Sweep
open PowerSeries Perfect Finset
noncomputable section

def seq (d : Axis) (n : ℕ) := portion d.N d.v (n+2)

theorem unique_series {F G : PowerSeries ℤ} {q : Poly}
    (hq : atDeg q 0 = 1) (h : poly q * F = poly q * G) : F = G := by
  have hz : poly q * (F-G) = 0 := by rw [mul_sub,h,sub_self]
  suffices ∀ n, coeff n (F-G) = 0 from sub_eq_zero.mp
    (PowerSeries.ext (fun n => (this n).trans (map_zero _).symm))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (fun f : PowerSeries ℤ => coeff n f) hz
    change coeff n _ = coeff n _ at e
    rw [coeff_mul,map_zero,sum_eq_single (0,n)] at e
    · simpa [poly_at,hq] using e
    · intro i hi hn
      have := mem_antidiagonal.mp hi
      have lt : i.2 < n := by
        by_contra! h
        exact hn (Prod.ext (by dsimp;omega) (by dsimp;omega))
      rw [ih _ lt,mul_zero]
    · exact fun hn => (hn (by simp)).elim

theorem eq_seq {d d' : Axis} {q a : Poly} (hq : atDeg q 0 = 1)
    (h : poly q * directional d = poly a) (h' : poly q * directional d' = poly a) :
    seq d = seq d' := by
  funext n
  have e := unique_series hq (h.trans h'.symm)
  exact Int.ofNat_injective ((directional_at d n).symm.trans
    ((congrArg (coeff n) e).trans (directional_at d' n)))

def A3.rep : Axis := ⟨3,(1,0),by decide,by decide⟩
theorem A3.identity : poly A3.denom * directional A3.rep = poly A3.numer :=
  A3.equation rfl rfl

def B3.rep : Axis := ⟨3,(2,1),by decide,by decide⟩
theorem B3.identity : poly B3.denom * directional B3.rep = poly B3.numer :=
  B3.equation rfl rfl

def C4.rep : Axis := ⟨4,(2,0),by decide,by decide⟩
theorem C4.identity : poly C4.denom * directional C4.rep = poly C4.numer :=
  C4.equation rfl rfl

def D4.rep : Axis := ⟨4,(1,1),by decide,by decide⟩
theorem D4.identity : poly D4.denom * directional D4.rep = poly D4.numer :=
  D4.equation rfl rfl

def E4.rep : Axis := ⟨4,(3,1),by decide,by decide⟩
theorem E4.identity : poly E4.denom * directional E4.rep = poly E4.numer :=
  E4.equation rfl rfl

theorem three (n : ℕ) : H 3 (n+2) =
    2*seq A3.rep n + 4*seq B3.rep n := by
  have h1 : portion 3 (0,1) (n+2) = seq A3.rep n :=
    congrFun (eq_seq (d := ⟨3,(0,1),by decide,by decide⟩) rfl (A3.equation rfl rfl) A3.identity) n
  have h3 : portion 3 (2,-1) (n+2) = seq B3.rep n :=
    congrFun (eq_seq (d := ⟨3,(2,-1),by decide,by decide⟩) rfl (B3.equation rfl rfl) B3.identity) n
  have h4 : portion 3 (1,2) (n+2) = seq B3.rep n :=
    congrFun (eq_seq (d := ⟨3,(1,2),by decide,by decide⟩) rfl (B3.equation rfl rfl) B3.identity) n
  have h5 : portion 3 (1,-2) (n+2) = seq B3.rep n :=
    congrFun (eq_seq (d := ⟨3,(1,-2),by decide,by decide⟩) rfl (B3.equation rfl rfl) B3.identity) n
  rw [by_direction (by decide),List.sum_toFinset _ (show (vectors 3).Nodup by decide)]
  simp only [vectors,ite_true,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [show portion 3 (1,0) (n+2) = seq A3.rep n from rfl,
    h1,
    show portion 3 (2,1) (n+2) = seq B3.rep n from rfl,
    h3,
    h4,
    h5]
  ring

theorem four (n : ℕ) : H 4 (n+2) =
    2*seq C4.rep n + 2*seq D4.rep n + 4*seq E4.rep n := by
  have h1 : portion 4 (0,2) (n+2) = seq C4.rep n :=
    congrFun (eq_seq (d := ⟨4,(0,2),by decide,by decide⟩) rfl (C4.equation rfl rfl) C4.identity) n
  have h3 : portion 4 (1,-1) (n+2) = seq D4.rep n :=
    congrFun (eq_seq (d := ⟨4,(1,-1),by decide,by decide⟩) rfl (D4.equation rfl rfl) D4.identity) n
  have h5 : portion 4 (3,-1) (n+2) = seq E4.rep n :=
    congrFun (eq_seq (d := ⟨4,(3,-1),by decide,by decide⟩) rfl (E4.equation rfl rfl) E4.identity) n
  have h6 : portion 4 (1,3) (n+2) = seq E4.rep n :=
    congrFun (eq_seq (d := ⟨4,(1,3),by decide,by decide⟩) rfl (E4.equation rfl rfl) E4.identity) n
  have h7 : portion 4 (1,-3) (n+2) = seq E4.rep n :=
    congrFun (eq_seq (d := ⟨4,(1,-3),by decide,by decide⟩) rfl (E4.equation rfl rfl) E4.identity) n
  rw [by_direction (by decide),List.sum_toFinset _ (show (vectors 4).Nodup by decide)]
  simp only [vectors,ite_eq_right (show (4:ℕ) ≠ 3 by decide),
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [show portion 4 (2,0) (n+2) = seq C4.rep n from rfl,
    h1,
    show portion 4 (1,1) (n+2) = seq D4.rep n from rfl,
    h3,
    show portion 4 (3,1) (n+2) = seq E4.rep n from rfl,
    h5,
    h6,
    h7]
  ring

end
end MarbleWalk.Sweep
