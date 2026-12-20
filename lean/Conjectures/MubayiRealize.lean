import Conjectures.MubayiModel
import Conjectures.MubayiConvert
import Conjectures.MubayiConeUpper
import Conjectures.MubayiCrossing

/-! Exact realization of a maximizing profile by its finite 3-graph. -/

namespace LiuMubayiNonjump.Canopy

variable {b a d : ℕ} {T : Tree} {R : Rooted} {s : Profile b a d}

theorem Profile.Optimal.bound (j : s.Optimal T) (h : Realizes T R)
    {z : ℝ} {x : Axes b a d → ℝ} {w : ∀ i, (blocks R b a d i).V → ℝ}
    (hw : Valid (blocks R b a d) z x w) :
    Objective (blocks R b a d) z x w ≤ s.score := by
  obtain ⟨q,ok,le⟩ := to_profile h hw
  exact le.trans (j.best q ok)

theorem Profile.Optimal.weights (j : s.Optimal T) (h : Realizes T R) :
    ∃ w, Valid (blocks R b a d) s.z s.massAt w ∧
      Objective (blocks R b a d) s.z s.massAt w = s.score := by
  obtain ⟨w,hw,le⟩ := j.toOK.convert h
  exact ⟨w,hw,le_antisymm (j.bound h hw) le⟩

theorem Profile.Optimal.realized (j : s.Optimal T) : Realized s.score := by
  obtain ⟨R,h⟩ := model T
  obtain ⟨w,hw,eq⟩ := j.weights h
  refine ⟨cone (blocks R b a d), (cone_exact _ _).mpr ⟨_,_,w,hw,eq⟩, ?_⟩
  intro y hy
  obtain ⟨_,_,_,h',eq'⟩ := (cone_exact (blocks R b a d) _).mp ⟨y,hy,rfl⟩
  exact eq'.symm.trans_le (j.bound h h')

theorem profile_opt (T : Tree) (b a d : ℕ) :
    ∃ s : Profile b a d, s.Optimal T ∧ Realized s.score := by
  obtain ⟨R,h⟩ := model T
  obtain ⟨z,x,w,hw,best⟩ := cone_max (blocks R b a d)
  obtain ⟨s,ok,le⟩ := to_profile h hw
  have j : s.Optimal T := by
    refine ⟨ok, fun q hq => ?_⟩
    obtain ⟨v,hv,up⟩ := hq.convert h
    exact up.trans ((best _ _ v hv).trans le)
  exact ⟨s,j,j.realized⟩

end LiuMubayiNonjump.Canopy
