import Conjectures.JointWordTracks

/-! Changing both endpoints within their respective blocks preserves
the residue at every external probe if the auxiliary labels match. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {m N : ℕ} {R : Perm (Fin (N+1))} {x u y p t : Fin (N+1)}

variable {C : Type*} {c : Fin (N+1) → C} {f : Fin (N+1) → ZMod m}
  {W : Perm (Fin (N+1))}

theorem Tracks.one_end (hf : Tracks W c f)
    (ha : ∀ z, c z = c x → R z = W z) (hx : c x = c u)
    (hy : c y ≠ c x) (hp : c p ≠ c x) (he : f x = f u) :
    (cycleLength (R * swap x y) p : ZMod m) = cycleLength (R * swap u y) p := by
  let S := {k | c k = c x}
  by_cases h : Sealed W c (c x)
  · have old (k) (hk : c k = c x) : (cycleLength R k : ZMod m) = f k := by
      have hs : Sealed W c (c k) := hk.symm ▸ h
      rw [hf.closed k hs,length_local W k R
        (fun z hz => ha z (closed_color h (P := W) (fun _ _ => rfl) hk hz))]
    have hr (z) (hz : c z = c x) : c (R z) = c x := by rw [ha z hz]; exact h z hz
    exact closed_residue (S := S) hr rfl hx.symm hy hp
      ((old x rfl).trans (he.trans (old u hx.symm).symm))
  have hr : LinkedOn R S := by
    intro A hA a h1 b h2
    exact ((hf.regions (c x)).resolve_left h) A
      (fun z hz => (hA z hz).trans (ha z hz)) a b h1 h2
  apply arc_residue hr (show x ∈ S from rfl) hx.symm hy hp _ he
  intro k hk hl
  change c k = c x at hk
  change c (R k) = c x at hl
  rw [ha k hk] at hl ⊢
  exact hf.arc k (by rwa [hk]) (hl.trans hk.symm)

theorem Tracks.pair {v : Fin (N+1)} (hf : Tracks W c f)
    (ha : ∀ z, c z = c x ∨ c z = c y → R z = W z)
    (hx : c x = c u) (hy : c y = c v) (hxy : c x ≠ c y)
    (hp : c p ≠ c x ∧ c p ≠ c y) (he : f x = f u) (hg : f y = f v) :
    (cycleLength (R * swap x y) p : ZMod m) = cycleLength (R * swap u v) p := by
  rw [hf.one_end (fun z h => ha z (Or.inl h)) hx hxy.symm hp.1 he,
    swap_comm u y,swap_comm u v]
  exact hf.one_end (fun z h => ha z (Or.inr h)) hy (by rwa [← hx]) hp.2 hg


end
end FerayNonpower.Joint
