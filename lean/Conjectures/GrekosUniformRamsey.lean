import Conjectures.GrekosGroupOrders

/-! The product Ramsey threshold may be chosen before the ambient
group. Pull a coloring back to integer intervals and take the images
of the monochromatic sides. -/

namespace GrekosOrderGrowth.Uniform
open Fintype
universe u
noncomputable section

theorem product_bound (n r M : ℕ) :
    ∃ L : ℕ, ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] (T : Fin n → Finset G),
      (∀ i, L ≤ (T i).card) →
      ∀ col : (Fin n → G) → Fin r, ∃ S : Fin n → Finset G, (∀ i, S i ⊆ T i) ∧
        (∀ i, (S i).card = M) ∧ ∃ k : Fin r, ∀ τ ∈ piFinset S, col τ = k := by
  obtain ⟨L,hL⟩ := GrekosGroupOrders.prod_ramsey (G := ℤ) n r M
  let I := (Finset.range L).image Int.ofNat
  have size : I.card = L := by
    unfold I
    rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
  refine ⟨L, ?_⟩
  intro G _ _ T ht col
  have emb : ∀ i, Nonempty (I ↪ T i) := fun i => Function.Embedding.nonempty_of_card_le
    (by rw [card_coe, card_coe, size]; exact ht i)
  let e (i : Fin n) := Classical.choice (emb i)
  let f (i : Fin n) (a : ℤ) := if ha : a ∈ I then (e i ⟨a,ha⟩).val else 0
  obtain ⟨S,sub,sz,k,mono⟩ := hL (fun _ => I) (fun _ => size.ge) (fun τ => col (fun i => f i (τ i)))
  refine ⟨fun i => (S i).image (f i), fun i => ?_, fun i => ?_, k, ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    rw [show f i a = (e i ⟨a,sub i ha⟩).val by simp [f,sub i ha]]
    exact (e i _).property
  · refine (Finset.card_image_of_injOn ?_).trans (sz i)
    intro a ha b hb eq
    simp only [f, sub i ha, sub i hb, dite_true] at eq
    exact congrArg Subtype.val ((e i).injective (Subtype.ext eq))
  · rw [piFinset_image]
    intro τ hτ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hτ
    exact mono x hx

end
end GrekosOrderGrowth.Uniform
