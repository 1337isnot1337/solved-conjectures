import Conjectures.GrekosUniformUnused
import Conjectures.GrekosGrowthNegative

/-! The last reflection for each step uses at most N^n d^j v
entries. Its required pool size is independent of the basis. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums ent npos Wseq Wseq_card)
open Pointwise
universe u
noncomputable section

theorem Avail.step {m n d j : ℕ} {σ : Fin n → ℤ} (hav : Avail.{u} m σ d j)
    (pos : (m-1)*d^j < npos σ 1) (N v : ℕ) :
    ∃ L : ℕ, ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
      {T A : Set G} {pool : Finset G}, Hyp T A m pool → L ≤ pool.card →
      ∀ D : Finset G, D.card ≤ d → (∀ x ∈ D, x ∈ A) →
      ∃ S : Fin n → Finset G, GoodSides T A m n N S ∧
      ∀ V : Finset G, V.card ≤ v → (∀ x ∈ V, x ∈ A) →
      ∀ F : Set G, F.Finite → ∃ z ∉ F, ∀ τ ∈ Fintype.piFinset S, ∀ w ∈ Wseq D j, ∀ a ∈ V,
        z + ent σ τ w - a ∈ Sums A m := by
  obtain ⟨L,hL⟩ := hav.reserve pos N
  refine ⟨max L (m*(N^n * d^j)*v+1), ?_⟩
  intro G _ _ T A pool H size D hd ha
  obtain ⟨S,hS,c,hc,z,h1,h2⟩ := hL H ((max_le_iff.mp size).1) D hd ha
  refine ⟨S,hS,fun V hv hV F hF => ?_⟩
  have bound : m*(Fintype.piFinset S ×ˢ Wseq D j).card*V.card < pool.card := by
    rw [Finset.card_product, hS.size]
    have hw := (Wseq_card D j).trans (Nat.pow_le_pow_left hd j)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ hw)) hv)
      ((max_le_iff.mp size).2)
  obtain ⟨y,hy,hy'⟩ := H.addNeg hc (Fintype.piFinset S ×ˢ Wseq D j)
    (fun p => z + ent σ p.1 p.2) h1 h2 V hV (hF.image (fun x => x - z)) bound
  refine ⟨y + z, fun hmem => hy ⟨_, hmem, by abel⟩, fun τ hτ w hw a ha' => ?_⟩
  have := hy' (τ, w) (Finset.mem_product.2 ⟨hτ, hw⟩) a ha'
  convert this using 1
  abel

end
end GrekosOrderGrowth.Uniform
