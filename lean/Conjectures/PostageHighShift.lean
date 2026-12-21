import Conjectures.PostageScenarios

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable {G : Stage pos h n m S T X} {e : G.Edge} {c : Scenario h n (T × Fin m)}

theorem entry_add (hv : G.Valid e c) (ω : G.Ω) (τ : T × Fin m → G.HighDigit)
    (ht : ∀ v, v ∉ Joint.pool c.1 → τ v = 0) (a : Finset (T × Fin m)) :
    G.entry e (ω + (0,τ)) a (c.2 a) =
      G.entry e ω a (c.2 a) + G.up (∑ v ∈ a, τ v) := by
  have hm (i : Fin h) :
      G.mark (ω+(0,τ)) (G.vertex e i) = G.mark ω (G.vertex e i) := by
    simp [mark,digit,vertex,ht _ (hv.2 i)]
  have hp (v : T × Fin m) : G.part (ω+(0,τ)) v = G.part ω v + G.up (τ v) := by
    simp [part,add_assoc]
  simp only [entry,hm,hp,sum_add_distrib,map_sum]
  rw [← add_assoc,add_sub_right_comm]

theorem force_word {x : Joint.Words c.1 X} (hv : G.Valid e c)
    (ω : G.Ω) (τ ρ : T × Fin m → G.HighDigit)
    (ht : ∀ v, v ∉ Joint.pool c.1 → τ v = 0)
    (hr : ∀ v, v ∉ Joint.pool c.1 → ρ v = 0)
    (h₁ : G.Happened e c x (ω + (0,τ))) (h₂ : G.Happened e c x (ω + (0,ρ)))
    {a : Finset (T × Fin m)} (ha : a ∈ c.1)
    (ha₁ : ∑ v ∈ a, τ v = 0) (ha₂ : ∑ v ∈ a, ρ v = 0) :
    ∀ b ∈ c.1, (∑ v ∈ b, τ v) = ∑ v ∈ b, ρ v := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨w,hw⟩ := h₂
  have he : u = w := by
    rw [← hu _ ha,← hw _ ha,entry_add hv ω τ ht,entry_add hv ω ρ hr,ha₁,ha₂]
  subst w
  intro b hb
  have hh := (hu b hb).trans (hw b hb).symm
  rw [entry_add hv ω τ ht,entry_add hv ω ρ hr] at hh
  exact G.up_inj (add_left_cancel (add_right_cancel hh))

end
end Postage.Place.Stage
