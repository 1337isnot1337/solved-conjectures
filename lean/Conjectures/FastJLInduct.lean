import Conjectures.FastJLForest

/-! Passing from level 2ℓ to level ℓ. Independence is used in two
different orders. Neither estimate is conditional on a good circuit. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {b p l : ℕ}

attribute [local irreducible] Layer.chain Layer.suffix Rotation.seq

theorem stage_logic (hb : 1 < b) (L : Layer I (capSize b p l) (damping b l))
    (P Q U W : Rotation I) (a : PairDice I 64)
    (h : L.PairTest (child (b^1024) p l) (width (b^1024) p l) 64 P Q U W
      (bound 64 b (2*l)) (bound 64 b l) a)
    (h₁ : Demand b p (2*l) ((P.seq (L.chain (64+64) a.1)).seq U)
      ((Q.seq (L.chain (64+64) a.2)).seq W))
    (h₂ : Demand b p (2*l) ((L.suffix 64 64 a.1).seq U)
      ((L.suffix 64 64 a.2).seq W)) :
    Demand b p l (P.seq ((L.chain (64+64) a.1).seq U))
      (Q.seq ((L.chain (64+64) a.2).seq W)) := by
  rw [← Rotation.assoc,← Rotation.assoc Q]
  exact h₁.join hb (h (h₂.child hb))

namespace Ensemble

theorem meets.attach {F : Ensemble I} (h : F.meets b p (2*l))
    (hb : 1 < b) (hf : floorSize 64 ≤ (b:ℝ))
    (hI : Fintype.card I = (b^1024)^p) (hp : 0 < l) (hl : l ≤ p)
    (L : Layer I (capSize b p l) (damping b l)) :
    (attach L 64 F).meets b p l := by
  intro P Q
  let C (a : PairDice I 64) (z : F.Ω) := L.PairTest (child (b^1024) p l)
    (width (b^1024) p l) 64 P Q (F.left z) (F.right z)
    (bound 64 b (2*l)) (bound 64 b l) a
  let D (a : PairDice I 64) (z : F.Ω) := Demand b p (2*l)
    ((P.seq (L.chain (64+64) a.1)).seq (F.left z))
    ((Q.seq (L.chain (64+64) a.2)).seq (F.right z))
  let E (a : PairDice I 64) (z : F.Ω) := Demand b p (2*l)
    ((L.suffix 64 64 a.1).seq (F.left z)) ((L.suffix 64 64 a.2).seq (F.right z))
  have h₁ (z : F.Ω) : risk (fun a => C a z) ≤ damping b l/2 :=
    scale_pair hb hf hI hp hl L P Q (F.left z) (F.right z)
  have h₂ (a : PairDice I 64) : risk (D a) ≤ damping b (2*l) :=
    h (P.seq (L.chain (64+64) a.1)) (Q.seq (L.chain (64+64) a.2))
  have h₃ (a : PairDice I 64) : risk (E a) ≤ damping b (2*l) :=
    h (L.suffix 64 64 a.1) (L.suffix 64 64 a.2)
  refine le_trans (risk.join C D E _ h₁ h₂ h₃ ?_) ?_
  · intro a z
    exact stage_logic hb L P Q (F.left z) (F.right z) a
  rw [damp_double]
  exact risk_step (damp_pos hb l).le (damp_small hb hp hf)

end Ensemble
end
end FastJL
