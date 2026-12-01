import Mathlib

namespace Prove2MeGrowingRectanglePartitions

structure Block where
  x : ℝ
  y : ℝ
  height : ℕ
  width : ℕ

def closed (B : Block) : Set (ℝ × ℝ) :=
  Set.Icc B.x (B.x+(B.height : ℝ)) ×ˢ Set.Icc B.y (B.y+(B.width : ℝ))

def inside (B : Block) : Set (ℝ × ℝ) :=
  Set.Ioo B.x (B.x+(B.height : ℝ)) ×ˢ Set.Ioo B.y (B.y+(B.width : ℝ))

def HasTiling (h w : ℕ) (parts : Multiset (ℕ × ℕ)) : Prop :=
  ∃ m : ℕ, ∃ B : Fin m → Block,
    (∀ i, 0 < (B i).height ∧ 0 < (B i).width) ∧
    (∀ i j, i ≠ j → Disjoint (inside (B i)) (inside (B j))) ∧
    (⋃ i, closed (B i))=Set.Icc (0 : ℝ) (h : ℝ) ×ˢ Set.Icc (0 : ℝ) (w : ℝ) ∧
    (↑(List.ofFn (fun i => (min (B i).height (B i).width,max (B i).height (B i).width))) :
      Multiset (ℕ × ℕ))=parts

noncomputable def rectangleCount (h w : ℕ) : ℕ := Set.ncard {P | HasTiling h w P}

noncomputable def scale (h w : ℕ) : ℝ :=
  let area := (h : ℝ)*w
  Real.sqrt (area*Real.log (min (h : ℝ) (area^((1 : ℝ)/4))))

end Prove2MeGrowingRectanglePartitions
