import Conjectures.CillerueloQuasiSidon.StageMarks
import Mathlib.Tactic

/-!
# A stage whose lower digits depend on the label only through a type

`Stage.reDig w F`: the stage `w` in which the digits of the positions `0, 1, 2` of the label `i`
are those of the label `F i` of `w`. Nothing else changes (marks, values, offsets, directions), so
a stage which is periodic in the label, as needed before a consolidation (`F i` depends on
`i % k`), is obtained from a stage whose labels `0, ..., nT - 1` have pairwise decodable digits.
The proportion `η` of incompatible labels is replaced by a larger `η'`: the labels `j` with
`F j = F i` are the only incompatible ones.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The pairs of labels of `w` whose lower digits can be decoded from their sum. -/
def DecPair (w : Stage) (a b : ℕ) : Prop :=
  ∀ k < w.T, k ≠ w.jL → k ≠ w.jA → k ≠ w.jS →
    ∀ c₁ < w.b k, ∀ c₂ < w.b k, ∀ c₁' < w.b k, ∀ c₂' < w.b k,
      w.dg k a c₁ + w.dg k b c₂ = w.dg k a c₁' + w.dg k b c₂' →
        w.dg k a c₁ = w.dg k a c₁' ∧ w.dg k b c₂ = w.dg k b c₂'

/-- **The stage with periodic digits.** -/
noncomputable def reDig (w : Stage) (F : ℕ → ℕ) (η' : ℝ) (hη' : 0 ≤ η')
    (hF : ∀ i < w.n, F i < w.n) (hk3 : ∀ k < w.T, k ≠ w.jL → k ≠ w.jA → k ≠ w.jS → k < 3)
    (hdec : ∀ i < w.n, ∀ j < w.n, F i ≠ F j → w.DecPair (F i) (F j))
    (hfib : ∀ i < w.n, (Nat.card {j : ℕ // j < w.n ∧ F j = F i} : ℝ) ≤ η' * w.n) : Stage :=
  { w with
    dg := fun k i c => if k < 3 then w.dg k (F i) c else w.dg k i c
    η := η'
    hη := hη'
    hdg := fun k hk h1 h2 h3 i hi c hc => by
      have := hk3 k hk h1 h2 h3
      simp only [this, ite_true]
      exact w.hdg k hk h1 h2 h3 (F i) (hF i hi) c hc
    hdg_inj := fun k hk h1 h2 h3 i hi c hc c' hc' h => by
      have := hk3 k hk h1 h2 h3
      simp only [this, ite_true] at h
      exact w.hdg_inj k hk h1 h2 h3 (F i) (hF i hi) c hc c' hc' h
    hincompat := fun i hi => by
      refine le_trans ?_ (hfib i hi)
      have : ∀ Q : ℕ → Prop, Finite {j : ℕ // j < w.n ∧ Q j} := fun Q =>
        Finite.of_injective (fun a => (⟨a.1, a.2.1⟩ : Fin w.n)) fun a b h =>
          Subtype.ext (by simpa using congrArg Fin.val h)
      have hmap : ∀ j : ℕ, (j < w.n ∧ ¬ ∀ k < w.T, k ≠ w.jL → k ≠ w.jA → k ≠ w.jS →
          ∀ c₁ < w.b k, ∀ c₂ < w.b k, ∀ c₁' < w.b k, ∀ c₂' < w.b k,
          (if k < 3 then w.dg k (F i) c₁ else w.dg k i c₁) + (if k < 3 then w.dg k (F j) c₂
            else w.dg k j c₂) = (if k < 3 then w.dg k (F i) c₁' else w.dg k i c₁') +
            (if k < 3 then w.dg k (F j) c₂' else w.dg k j c₂') →
          (if k < 3 then w.dg k (F i) c₁ else w.dg k i c₁) =
            (if k < 3 then w.dg k (F i) c₁' else w.dg k i c₁') ∧
          (if k < 3 then w.dg k (F j) c₂ else w.dg k j c₂) =
            (if k < 3 then w.dg k (F j) c₂' else w.dg k j c₂')) →
          j < w.n ∧ F j = F i := by
        intro j hj
        refine ⟨hj.1, ?_⟩
        by_contra hne
        refine hj.2 fun k hk h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h => ?_
        have hk' := hk3 k hk h1 h2 h3
        simp only [hk', ite_true] at h ⊢
        exact hdec i hi j hj.1 (Ne.symm hne) k hk h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
      refine Nat.cast_le.2 (Nat.card_le_card_of_injective (fun a => ⟨a.1, hmap a.1 a.2⟩) ?_)
      intro a b h
      exact Subtype.ext (by simpa using congrArg Subtype.val h) }

end Stage

end CillerueloQuasiSidon
