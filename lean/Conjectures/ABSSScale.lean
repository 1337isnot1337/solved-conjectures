import Conjectures.ABSSRiskSame

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

def scale (a : Cell V) := S.w a * (1 + A.θ*A.hz a)

def clip (a : Cell V) := if A.scale a ≤ A.K then A.scale a else 0

def delta := A.θ * A.H

theorem dpos : 0 < A.delta := mul_pos A.ht A.ph

theorem cost {a : Cell V} (v : S.allowed a) :
    0 ≤ A.θ*A.hz a ∧ A.θ*A.hz a ≤ A.delta :=
  ⟨mul_nonneg A.ht.le (A.hz0 _),mul_le_mul_of_nonneg_left (A.hz_le v) A.ht.le⟩

theorem growth {a : Cell V} (v : S.allowed a) : S.w a ≤ A.scale a :=
  le_mul_of_one_le_right (A.weight v).1 (le_add_of_nonneg_right (A.cost v).1)

theorem bounds {a : Cell V} (v : S.allowed a) :
    (A.clip a = 0 ∨ 1 ≤ A.clip a) ∧ A.clip a ≤ A.K := by
  have k := A.pk.le
  unfold clip
  split
  next h =>
    refine ⟨?_,h⟩
    rcases (A.entry a v).1 with z|p
    · exact Or.inl (by simp [scale,z])
    · exact Or.inr (p.trans (A.growth v))
  exact ⟨Or.inl rfl,k⟩

theorem between {a : Cell V} (v : S.allowed a) :
    0 ≤ A.clip a ∧ A.clip a ≤ A.scale a := by
  have h := (A.weight v).1.trans (A.growth v)
  unfold clip
  split <;> simp [h]

theorem clip_pos {a : Cell V} (p : 0 < A.clip a) : 0 < S.w a := by
  have n : 0 < 1 + A.θ*A.hz a :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg A.ht.le (A.hz0 _))
  unfold clip at p
  split at p
  · exact pos_of_mul_pos_left p n.le
  · exact False.elim (lt_irrefl _ p)

end Round

end
end ABSS
