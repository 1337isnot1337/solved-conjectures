module

public import Conjectures.SobolewskiUlasExceptionBlockDefs

@[expose] public section
namespace SobolewskiUlasException

/-- A finite gap kernel gives two fixed indices with equal blocks at every scale. -/
theorem kernel_repeats (m : ℕ) (hf : (kernelSequences m gapWord).Finite) :
    ∃ a b : ℕ, a < b ∧ ∀ k i : ℕ, i < m^k → gapWord (m^k*a+i) = gapWord (m^k*b+i) := by
  classical
  let _ := hf.fintype
  have bound (g : ↥(kernelSequences m gapWord)) (n : ℕ) :
      1 ≤ g.val n ∧ g.val n ≤ 12 := by
    obtain ⟨g, hg⟩ := g
    obtain ⟨k, i, _, rfl⟩ := hg
    exact gapWord_values (m^k*n+i)
  let state (n : ℕ) (g : ↥(kernelSequences m gapWord)) : Fin 13 :=
    ⟨(g.val n).toNat, by have h := bound g n; omega⟩
  have hinj : ¬ Function.Injective state := by
    intro h
    let _ : Finite ℕ := Finite.of_injective state h
    exact not_finite ℕ
  obtain ⟨a, b, hab, he⟩ : ∃ a b : ℕ, a < b ∧ state a = state b := by
    obtain ⟨a, b, he, hn⟩ := Function.not_injective_iff.mp hinj
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  refine ⟨a, b, hab, ?_⟩
  intro k i hi
  let g : ↥(kernelSequences m gapWord) :=
    ⟨sectionMap (m^k) i gapWord, ⟨k, i, hi, rfl⟩⟩
  have hs := congrArg Fin.val (congrFun he g)
  change (g.val a).toNat = (g.val b).toNat at hs
  have ha := bound g a
  have hb := bound g b
  change g.val a = g.val b
  omega

end SobolewskiUlasException
