import Conjectures.EightCycleBoundaryEstimate

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {t C D K E F : ℕ}

/-- The extra test only needs a probability bound on the event that
the degree caps hold. All the conditions use the same random graph. -/
theorem sample (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (hp : 1 ≤ C) (hc : C ≤ t) (hd : 8*C ≤ D)
    (hk : 8*D^2*C^2 ≤ K) (hf : 768*(E+2) ≤ F) (good : (A → B → Prop) → Prop)
    (hgood : prob (fun w : A × B → Fin ((t^64)^2) => Degrees (draw C t w) t D ∧
      Degrees (flip (draw C t w)) t D ∧ ¬good (draw C t w)) ≤ 1/32) :
    ∃ R : A → B → Prop, C*t^256 ≤ 2*(arcs R).card ∧ good R ∧
      Degrees R t D ∧ Degrees (flip R) t D ∧ Sparse R t ∧ Sparse (flip R) t ∧
      Middles R t K ∧ Middles (flip R) t K ∧ Hits R t E F ∧ Hits (flip R) t E F := by
  let _ : NeZero t := ⟨by omega⟩
  let G := fun w : A × B → Fin ((t^64)^2) => draw C t w
  let bad := fun w => ¬Conditions (G w) t D K E F
  let dual := fun w => ¬Conditions (flip (G w)) t D K E F
  let few := fun w => 2*(arcs (G w)).card < C*t^256
  let extra := fun w => Degrees (G w) t D ∧ Degrees (flip (G w)) t D ∧ ¬good (G w)
  have h₁ : prob bad ≤ 1/8 := estimate ha hb ht hp hc hd hk hf
  have h₂ : prob dual ≤ 1/8 := estimate_flip ha hb ht hp hc hd hk hf
  have h₃ : prob few ≤ 1/32 := few_edges ha hb ht hp hc
  have h₄ : prob extra ≤ 1/32 := hgood
  have ok : ∃ w, ¬((bad w ∨ dual w) ∨ (few w ∨ extra w)) := by
    by_contra! no
    have eq : prob (fun w => (bad w ∨ dual w) ∨ (few w ∨ extra w)) = 1 := by
      simp [prob,no,avg_const]
    linarith only [eq,h₁,h₂,h₃,h₄,prob_or bad dual,prob_or few extra,
      prob_or (fun w => bad w ∨ dual w) (fun w => few w ∨ extra w)]
  obtain ⟨w,hw⟩ := ok
  have a : Conditions (G w) t D K E F := by_contra fun h => hw (Or.inl (Or.inl h))
  have b : Conditions (flip (G w)) t D K E F := by_contra fun h => hw (Or.inl (Or.inr h))
  exact ⟨G w,le_of_not_gt (fun h => hw (Or.inr (Or.inl h))),
    by_contra (fun h => hw (Or.inr (Or.inr ⟨a.1,b.1,h⟩))),a.1,b.1,a.2.1,b.2.1,
    a.2.2.1,b.2.2.1,a.2.2.2,b.2.2.2⟩

end
end EightCycle.Boundary.Random
