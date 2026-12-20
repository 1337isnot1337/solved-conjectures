import Conjectures.MubayiAttachCross

/-! Two explicit windows for non-jumps of simple 3-graphs. Attaching
the tree to sixteen singletons proves the numerical conclusion of the
separate cut construction by the same interval argument. -/
namespace LiuMubayiNonjump.Canopy

variable {δ : ℝ}

theorem interval_low (hd : 0 < δ) (hf : Flexible δ) :
    ∃ a b : ℝ, 2/5 < a ∧ a < b ∧ b < 81/200 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x := by
  obtain ⟨a,b,lo,le,hi,h⟩ := attach_cross hd hf (n := 8) (Or.inl rfl)
  norm_num [attachLo,attachHi] at lo hi
  exact ⟨a,b,by linarith,le,by linarith,h⟩

theorem interval_mid (hd : 0 < δ) (hf : Flexible δ) :
    ∃ a b : ℝ, 5/12 < a ∧ a < b ∧ b < 3/7 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x := by
  obtain ⟨a,b,lo,le,hi,h⟩ := attach_cross hd hf (n := 16) (Or.inr rfl)
  norm_num [attachLo,attachHi] at lo hi
  exact ⟨a,b,by linarith,le,by linarith,h⟩

theorem infinite_mid (hd : 0 < δ) (hf : Flexible δ) :
    {x : ℝ | 5/12 < x ∧ x < 3/7 ∧ ¬ IsJump 3 x}.Infinite := by
  obtain ⟨a,b,lo,le,hi,h⟩ := interval_mid hd hf
  apply (Set.Ioo_infinite le).mono
  rintro x ⟨ha,hb⟩
  exact ⟨lo.trans ha,hb.trans hi,h x ⟨ha.le,hb.le⟩⟩

end LiuMubayiNonjump.Canopy
