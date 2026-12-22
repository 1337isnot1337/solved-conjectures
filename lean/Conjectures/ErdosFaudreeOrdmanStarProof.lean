import Conjectures.ErdosFaudreeOrdmanStarCertified

/-! Exhaust all nonempty unary masks and all ordered, distinct,
intersecting mask patterns up to permutation. Only the singleton to
full-mask edge can omit the below-one-half check. -/

namespace ErdosFaudreeOrdmanRectangle.Star
noncomputable section

abbrev UnaryTable := ℕ → Solution
abbrev PairTable := ℕ → ℕ → ℕ → Bool → List Group

def inspect (B : Box) (g : ℕ → ℕ → ℕ → ℕ) (u : UnaryTable) (v : PairTable) : Bool :=
  let r := List.range (B.q+1)
  (r.all fun a => if 1 ≤ a then unary B ⟨a,0,0⟩ (u a) else true) &&
    (r.all fun a => r.all fun b => r.all fun d =>
      if 1 ≤ a ∧ a ≤ b ∧ 1 ≤ d ∧ d ≤ a ∧ a+b ≤ B.q+d ∧ (a ≠ b ∨ d ≠ a) then
        group B ⟨a,b,d⟩ (g a b d) false (v a b d false) &&
          (if a = 1 ∧ b = B.q then true else group B ⟨a,b,d⟩ (g a b d) true (v a b d true))
      else true)

theorem complete (B : Box) (g : ℕ → ℕ → ℕ → ℕ) (u : UnaryTable) (v : PairTable)
    (h : inspect B g u v) : Certificates B g := by
  obtain ⟨hu,hv⟩ := (Bool.and_eq_true _ _).mp h
  constructor
  · intro a ha hq
    exact ⟨u a,by simpa only [ite_eq_left ha] using
      List.all_eq_true.mp hu a (List.mem_range.mpr (by omega))⟩
  intro a b d ha hab hb hd hda hsum hne
  have h₁ := List.all_eq_true.mp hv a (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ b (List.mem_range.mpr (by omega))
  have h₃ := List.all_eq_true.mp h₂ d (List.mem_range.mpr (by omega))
  rw [ite_eq_left ⟨ha,hab,hd,hda,hsum,hne⟩,Bool.and_eq_true] at h₃
  refine ⟨⟨_,h₃.1⟩,fun he => ⟨v a b d true,?_⟩⟩
  simpa only [ite_eq_right he] using h₃.2

end
end ErdosFaudreeOrdmanRectangle.Star
