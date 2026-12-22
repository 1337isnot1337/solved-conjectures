import Conjectures.EightCycleEnergy
import Conjectures.EightCycleIncidence

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {u p b n k l : ℕ} {I J F : Type*}


variable [Fintype J] [Nonempty J] [Fact p.Prime]

theorem separating (hu : 0 < u) (hk : k < u)
    (hp : Fintype.card J * u^(k+1) < p) :
    Separates (Option (Fin k)) (slopes J k u p) := by
  intro M hm
  have row (j : J) : ∃ v : Vector k u, ∀ a, M (j,a) = (code v a : ℕ) := by
    obtain ⟨N,hn,he⟩ := hm j
    obtain ⟨X,_,rfl⟩ := mem_image.mp hn
    exact ⟨X j,he⟩
  choose X hx using row
  have h : M = encode p X := by
    ext ⟨j,a⟩
    exact hx _ _
  subst M
  refine ⟨probe p X,probe_ne_zero X,?_⟩
  intro M hm he
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hm
  rw [separate hu hk hp he]

omit [Nonempty J] [Fact p.Prime] in
theorem slopes_live (J : Type*) [Fintype J] (k p : ℕ) (hu : 0 < u) :
    (slopes J k u p).Nonempty := by
  let v : Vector k u := fun _ => ⟨0,by positivity⟩
  exact ⟨_,mem_image.mpr ⟨fun _ => v,mem_univ _,rfl⟩⟩

abbrev Width (k : ℕ) := Option (Option (Fin k))

def budget (k : ℕ) (J : Type*) [Fintype J] (b : ℕ) :=
  factor (Option (Fin k) × J) (loss (Option (Fin k)) J b) ^
    Fintype.card (Option (Fin k) × J)

theorem change_card {A : Type*} {n : ℕ} (i j : Fintype A) (h : n < @Fintype.card A i) :
    n < @Fintype.card A j := by rwa [Subsingleton.elim j i]

theorem small_family (hu : 0 < u) (hk : k < u) (hb : 0 < b)
    (hp : Fintype.card J * u^(k+1) < p)
    (h₁ : 2*factor (Width k × J) b ≤ p) (h₂ : budget k J b < p)
    {C : Finset (Index (Width k) J (Digits k) (ZMod p))}
    (hc : Twice (allows (T:=slopes J k u p)) C) :
    b * C.card < Fintype.card (Board (Width k) J (ZMod p)) := by
  have hl := pairwise_limit (slopes_live _ _ _ hu) (separating hu hk hp)
    Fintype.card_pos Fintype.card_pos hb (by rwa [ZMod.card]) (by rw [ZMod.card];exact h₂) hc
  exact change_card _ _ hl

end
end EightCycle.Copies
