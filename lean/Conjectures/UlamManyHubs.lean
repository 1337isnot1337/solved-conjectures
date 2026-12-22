import Conjectures.UlamManyRestrict

/-! Lift the same pair system to all host links by extending each partial permutation at its centre. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo
variable {i : Fin k} {Q : System (Fin n)} {y : Fin n} {u v : ℝ}

theorem lift_links (free : y ∉ supp F) (every : ∀ j, Linked H F j) :
    ∃ G, Piece H G ∧ G.card = F.card := by
  have out {e} (he : e ∈ F) : y ∉ e := fun ey => free (cover he ey)
  have inj : Set.InjOn (insert y) (↑F : Set (Finset (Fin n))) := by
    intro e he f hf eq
    have back := congrArg (fun s : Finset (Fin n) => s.erase y) eq
    simpa only [erase_insert (out he),erase_insert (out hf)] using back
  refine ⟨F.image (insert y),?_,card_image_of_injOn inj⟩
  intro j
  obtain ⟨x,p,into⟩ := every j
  have apart : ∀ a ∈ supp F, ∀ b ∈ ({y} : Finset (Fin n)), p a ≠ Equiv.swap y x b := by
    intro a ha b hb
    obtain ⟨e,he,ae⟩ := mem_biUnion.mp ha
    rw [mem_singleton.mp hb,Equiv.swap_apply_left]
    exact fun eq => (mem_link.mp (into e he)).1 (mem_map.mpr ⟨a,ae,eq⟩)
  obtain ⟨q,agree,extra⟩ := splice (disjoint_singleton_right.mpr free) apart
  have eq : q y = x := (extra y (mem_singleton_self _)).trans (Equiv.swap_apply_left _ _)
  refine ⟨q,?_⟩
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  rw [map_insert,Equiv.coe_toEmbedding,eq,mapped f (fun a ha => agree a (cover hf ha))]
  exact (mem_link.mp (into f hf)).2

theorem support_mono (sub : F ⊆ Q) : supp F ⊆ supp Q := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  exact cover (sub he) xe

theorem hubs (hk : 4 ≤ k) (pos : 0 < u) (pw : 0 < t) (ut : u ≤ t) (pv : 0 ≤ v)
    (targets : ∀ j, j ≠ i → ∃ y, ∃ R ⊆ link (H j) y, Duo.Pairs R ∧
      ((supp R).card:ℝ) ≤ u ∧ u^2*v ≤ R.card)
    (ex : ∃ y, ∃ R ⊆ link (H i) y, Duo.Pairs R ∧
      ((supp R).card:ℝ) ≤ t ∧ t^2*x ≤ R.card) (px : 0 ≤ x) :
    ∃ F, Piece H F ∧ u^2*v*v^(k-1)*x ≤ F.card := by
  let S := univ.erase i
  have cnt : S.card = k-1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,Q,sub,q,small,many⟩ := targets j (mem_erase.mp hj).1
  obtain ⟨G,gs,all,high⟩ := restrict_links q small pos pv S
    (fun l hl => targets _ (mem_erase.mp hl).1)
  rw [cnt] at high
  obtain ⟨z,R,rs,r,few,more⟩ := ex
  have sm := ((Nat.cast_le.mpr (card_le_card (support_mono gs))).trans small).trans ut
  obtain ⟨D,ds,⟨σ,into⟩,bound⟩ := meet_link (fun _ he => q _ (gs he)) r sm few pw more
  have free : y ∉ supp D := by
    intro h
    obtain ⟨e,he,ye⟩ := mem_biUnion.mp h
    exact (mem_link.mp (sub (gs (ds he)))).1 ye
  have complete : ∀ l, Linked H D l := by
    intro l
    by_cases eq : l = i
    · subst l
      exact ⟨z,σ,fun e he => rs (into e he)⟩
    exact (all _ (mem_erase.mpr ⟨eq,mem_univ _⟩)).mono ds
  obtain ⟨F,hf,eq⟩ := lift_links free complete
  refine ⟨F,hf,?_⟩
  rw [eq]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right many
    (pow_nonneg pv _)).trans high) px).trans bound

end
end Ulam.Many
