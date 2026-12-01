import Definitions.Def_Prove2MeCurrieMorphicWords

open Prove2MeCurrieMorphicWords

open scoped BigOperators

theorem Prove2MeCurrieMorphicWords.all_source_images (lam : ℝ) (_hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    (∀ h ∈ forwardImages, HasProperties h gamma 0 (2+1/(lam^2-1))) ∧
    (∀ h ∈ reverseImages, HasProperties h gammaReverse 2 (2+1/(lam^2-1))) := by sorry
