import Conjectures.Asides.Xkcd2529Means

/-! # Three marked times with large gaps

Both exterior points stay fixed under the switch around the middle one.
We use the excess at the length of the entire walk.
-/

namespace MarbleWalk.Quantitative
open Finset Blocks Slots
open scoped Classical
noncomputable section

variable {n b h p i j k : ℕ} {D α η z u : ℝ}

private theorem sparse_scan (he : Excess n u) (hs : p+margin b ≤ n) {f : Bool}
    (hp : chance (margin b) (fun w => scan w f 0 (margin b) < α*margin b) ≤ Real.exp z) :
    chance n (fun w => scan w f p (margin b) < α*margin b) ≤ Real.exp (3*u+z) := by
  apply window_chance he hs _ _ hp
  · intro v x
    simp only [scan_shift,imp_self]
  · intro w hw
    exact (scan_local w f p _).trans_lt hw

theorem bad_at (hs : Scale b h D) (he : Excess n u) (hend : p+b ≤ n)
    (hp : ∀ f, chance (margin b) (fun w => scan w f 0 (margin b) < α*margin b) ≤ Real.exp z)
    (hd : chance (4*h) (fun w => h < D * diameter w) ≤ Real.exp z) :
    chance n (fun w => ¬Good b h D α p w) ≤ 3 * Real.exp (3*u+z) := by
  have lg := hs.large
  have sm := hs.small
  have h₁ := sparse_scan he (p := p) (by unfold margin; omega) (hp false)
  have h₂ := sparse_scan he (p := p+far b) (by unfold far; unfold margin at *; omega) (hp true)
  have h₃ : chance n (fun w => ¬tight D h w (center b p)) ≤ Real.exp (3*u+z) := by
    refine window_chance he (s := center b p-2*h)
      (by unfold center; unfold margin at *; omega) ?_ ?_ hd
    · intro v x
      simp only [diameter_shift, imp_self]
    · exact fun _ hw => lt_of_not_ge hw
  unfold Good
  simp only [not_and_or,not_le]
  apply (chance_union _ _ _).trans
  apply (add_le_add h₁ ((chance_union _ _ _).trans (add_le_add h₂ h₃))).trans
  exact le_of_eq (by ring)

def inlineAt (i j k : ℕ) (w : Path) := (through (site w i) (site w k)).On (site w j)

theorem spaced (hs : Scale b h D) (he : Excess n u)
    (ha : 0 < α) (hc : 1003 ≤ D*α^2*η)
    (hp : ∀ f, chance (margin b) (fun w => scan w f 0 (margin b) < α*margin b) ≤ Real.exp z)
    (hd : chance (4*h) (fun w => h < D * diameter w) ≤ Real.exp z)
    (hi : i+b ≤ j) (hj : j+b ≤ k) (hk : k ≤ n) :
    chance n (inlineAt i j k) ≤ η + 3 * Real.exp (3*u+z) := by
  let p := j-b/2
  let l := fun w => through (site w i) (site w k)
  have hend : p+b ≤ n := by unfold p;omega
  have stable : Stable n p (p+far b) (margin b) (space n) :=
    ⟨fun _ h => mem_space.mp h,fun _ _ hw hv _ => by simp [mem_space,hw,hv]⟩
  have fixes : ∀ w ∈ space n, ∀ v ∈ space n, Move p (p+far b) (margin b) w v → l w = l v := by
    intro w _ v _ h
    have lg := hs.large
    have lo : site w i = site v i := piece_site
      (outside h lg (Or.inl (by unfold p; unfold margin at lg;omega)))
    have up : site w k = site v k := piece_site (outside h lg (Or.inr (by unfold p;omega)))
    unfold l
    rw [lo,up]
  have hline := block_line hs ha hc hend stable l fixes
  rw [show center b p = j by unfold p center;omega] at hline
  let G := fun w => Good b h D α p w ∧ (l w).On (site w j)
  have hg : chance n G ≤ η := by
    rw [chance,volume_eq,div_le_iff₀ (count_pos _)]
    exact hline
  apply le_trans _ (add_le_add hg (bad_at hs he hend hp hd))
  apply le_trans _ (chance_union _ _ _)
  apply chance_mono
  intro w _ hw
  by_cases h : Good b h D α p w
  · exact Or.inl ⟨h,hw⟩
  exact Or.inr h

end
end MarbleWalk.Quantitative
