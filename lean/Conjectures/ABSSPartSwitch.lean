import Conjectures.ABSSPartSwap

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V]

variable {x : V} {S : Finset V} {τ : Perm V}

theorem release_sub (out : x ∉ S) {T : Finset (Perm V)}
    (ok : ∀ σ ∈ T, σ x = τ x → ∀ y, exchange x y σ ∈ T) :
    ((block (insert x S) τ ∩ T) ×ˢ (univ \ S)).image (release x) ⊆ block S τ ∩ T := by
  intro ω m
  obtain ⟨⟨σ,y⟩,p,rfl⟩ := mem_image.mp m
  obtain ⟨a,b⟩ := mem_product.mp p
  obtain ⟨s,t⟩ := mem_inter.mp a
  have same := mem_block.mp s
  refine mem_inter.mpr ⟨mem_block.mpr ?_,ok σ t (same _ (mem_insert_self ..)) y⟩
  intro z hz
  have zx : z ≠ x := fun e => out (e ▸ hz)
  have zy : z ≠ y := fun e => (mem_sdiff.mp b).2 (show y ∈ S from e ▸ hz)
  exact (exchange_other zx zy σ).trans (same _ (mem_insert_of_mem hz))

theorem release_full (out : x ∉ S) :
    block S τ ⊆ (block (insert x S) τ ×ˢ (univ \ S)).image (release x) := by
  intro σ m
  let y := σ.symm (τ x)
  have fixed : σ y = τ x := σ.apply_symm_apply _
  have fresh : y ∉ S := by
    intro h
    exact out ((τ.injective ((mem_block.mp m y h).symm.trans fixed)) ▸ h)
  refine mem_image.mpr ⟨(exchange x y σ,y),mem_product.mpr
    ⟨mem_block.mpr ?_,mem_sdiff.mpr ⟨mem_univ _,fresh⟩⟩,exchange_twice ..⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|a
  · exact (exchange_left ..).trans fixed
  have zx : z ≠ x := fun e => out (e ▸ a)
  have zy : z ≠ y := fun e => fresh (e ▸ a)
  exact (exchange_other zx zy σ).trans (mem_block.mp m _ a)

/-- Randomizing one prescribed position can only increase the share
of permutations in T when T is closed under these exchanges. -/
theorem negative (S : Finset V) (τ : Perm V) (T : Finset (Perm V))
    (ok : ∀ x ∈ S, ∀ σ ∈ T, σ x = τ x → ∀ y, exchange x y σ ∈ T) :
    vol (block S τ ∩ T) * Fintype.card (Perm V) ≤ vol (block S τ) * vol T := by
  induction S using Finset.induction_on with
  | empty =>
    have e : block ∅ τ = univ := by ext; simp [mem_block]
    simp only [e,univ_inter,vol,card_univ,mul_comm,le_refl]
  | @insert x S out ih =>
    have sub := vol_mono (release_sub out (ok x (mem_insert_self ..)))
    have full := vol_mono (release_full (τ:=τ) out)
    rw [release_size x (τ x) _ _ (fun _ h => mem_block.mp (mem_inter.mp h).1 _
      (mem_insert_self ..))] at sub
    rw [release_size x (τ x) _ _ (fun _ h => mem_block.mp h _ (mem_insert_self ..))] at full
    have pos : 0 < vol (univ \ S) := vol_pos.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,out⟩⟩
    have h := ih (fun z hz => ok z (mem_insert_of_mem hz))
    apply le_of_mul_le_mul_right _ pos
    linarith only [h,mul_le_mul_of_nonneg_right full (vol_nonneg T),
      mul_le_mul_of_nonneg_right sub (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Perm V)))]
end
end ABSS.Part
