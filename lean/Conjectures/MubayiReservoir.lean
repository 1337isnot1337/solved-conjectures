import Conjectures.MubayiLayers

/-! Reset the seven continuing positions after flipping the switch.
The reset compensates for the entire increase at the switch. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Finset
open scoped Classical

variable {I : Type} {a b ε : ℝ}

def mask (S : Finset I) (i : I) : Tree := if i ∈ S then .stop else off

theorem turn (S : Finset I) (i : I) (hi : i ∉ S) :
    Raise (mask S i) (mask (insert i S) i) g := by
  simp [mask,hi]
  exact fun _ k => switch_cap (by linarith)

theorem unchanged (S : Finset I) {i j : I} (ne : j ≠ i) :
    mask S j = mask (insert i S) j := by simp [mask,ne]

theorem reset (s : Pool I a b) (h : Rich a b) (n : ℕ) (he : 0 ≤ ε)
    (S : Finset I) (i : I) (hi : i ∉ S) :
    Step ε ((s.layer (mask S)).plug (fun _ => high n))
      ((s.layer (mask (insert i S))).plug (fun _ => low n)) := by
  let f (A : Finset I) (j : I) := fan (mask A j) (fun _ => low n)
  have cost : Step (b*(Q^3*g)) (s.plug (f S)) (s.plug (f (insert i S))) := by
    refine s.cost (by norm_num [Q,g]) i ?_ (fan_switch (turn S i hi) (by norm_num [g]) _)
    intro j ne
    unfold f
    rw [unchanged S ne]
  intro κ hk
  have e := (s.layer (mask S)).gain width_pos.le (fun _ => separation n) κ hk
  change _ ≤ _ - W (s.plug (f S)) κ at e
  change W (s.plug (f (insert i S))) κ - _ ≤ _
  linarith only [he,h.2.2,cost κ hk,e]

theorem traverse [Fintype I] (u v : Finset I → Tree)
    (row : ∀ S, Relation.ReflTransGen (Step ε) (u S) (v S))
    (bridge : ∀ S i, i ∉ S → Step ε (v S) (u (insert i S))) :
    Relation.ReflTransGen (Step ε) (u ∅) (v univ) := by
  suffices ∀ F : Finset I, Relation.ReflTransGen (Step ε) (u ∅) (v F) from this univ
  intro F
  induction F using Finset.induction_on with
  | empty => exact row _
  | @insert i S hi ih => exact (ih.tail (bridge S i hi)).trans (row _)

theorem through [Fintype I] (s : Pool I a b) (h : Rich a b) (n : ℕ) :
    Relation.ReflTransGen (Step (b*(Q^3)^n*g)) (s.plug (fun _ => low n))
      (s.plug (fun _ => high n)) := by
  induction n generalizing I a b with
  | zero =>
    rw [pow_zero,mul_one]
    let f (S : Finset I) := s.plug (mask S)
    have e := traverse (ε:=b*g) f f (fun _ => .refl) fun S i hi =>
      s.cost (by norm_num [g]) i (fun _ ne => unchanged S ne) (turn S i hi)
    have em : mask (∅ : Finset I) = fun _ => off := by funext; simp [mask]
    have full : mask (univ : Finset I) = fun _ => .stop := by funext; simp [mask]
    simpa [low,high,f,em,full] using e
  | succ n ih =>
    have b0 := h.2.1
    have e := traverse
      (fun S => (s.layer (mask S)).plug (fun _ => low n))
      (fun S => (s.layer (mask S)).plug (fun _ => high n))
      (fun S => ih (s.layer (mask S)) h.next)
      (reset s h n (by unfold Q g; positivity))
    rw [pow_succ',← mul_assoc]
    simpa [Pool.layer,mask,low,high] using e

end
end LiuMubayiNonjump.Canopy
