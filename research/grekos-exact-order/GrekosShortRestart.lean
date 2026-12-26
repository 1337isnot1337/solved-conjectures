import GrekosShortBlocks
import GrekosShortRepair
import GrekosScalarReflect

/-! Restoring all labels after combining short representations. -/

namespace GrekosScalar

open GrekosOrderGrowth.Uniform GrekosGroupOrders Finset
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n b J : ℕ}
    {T A : Set H} {pool : Finset H} {Λ : Type*} [Fintype Λ]

/-- The same combined rows work for every b-term label. Reflecting the
resulting product once restores the positive signs on all m coordinates. -/
theorem restart (hm : 2 ≤ m) (hbm : b ≤ m)
    (hn : 0 < n) (hyp : Hyp T A m pool) (large : 2*m ≤ pool.card)
    (space : 2*m^2*J^b ≤ n) (short : Short A pool m n b J)
    (v : Λ → H) (hv : ∀ w, v w ∈ b • A) :
    ∃ x : Fin m → Fin n → H, (∀ i a, x i a ∈ pool) ∧ (∀ i, Function.Injective (x i)) ∧
      Filled A pool x v (restartCost b J) := by
  obtain ⟨x, s, c, W, k, fit, mem, inj, hc, den, good⟩ := blocks hn space short
  let y (t : Fin m → Fin n) := s + total x t
  have ready (t) (ht : t ∈ W) : Joined A m b (y t) c := by
    obtain ⟨g, z, hg, hz, eq⟩ := (good t ht).2
    have sub : (↑pool : Set H) \ {c} ⊆ A \ {c} :=
      fun _ hx => ⟨(hyp.bad _ hx.1).1, hx.2⟩
    unfold y
    rw [eq]
    exact join_blocks fit g hg (sums_mono sub _ hz)
  obtain ⟨u, insert⟩ := shrink_many hbm hyp (hyp.bad _ hc) W y ready
  let U : Finset (Row Λ m n) := univ ×ˢ W
  let f (t : Row Λ m n) := u - y t.2 + v t.1
  have rep (t) (ht : t ∈ U) : f t ∈ Sums A m :=
    insert _ (mem_product.mp ht).2 _ (by rw [← nsmul_eq_sums]; exact hv _)
  obtain ⟨w, V, sub, card, keep⟩ := reflect hm hyp large U f rep
  refine ⟨x, mem, inj, w - u + s, V, ?_, ?_⟩
  · calc
      _ = Fintype.card Λ * Fintype.card (Fin m → Fin n) := Fintype.card_prod _ _
      _ ≤ Fintype.card Λ * (2*J^b*W.card) := Nat.mul_le_mul_left _ den
      _ = 2*J^b*U.card := by unfold U; rw [card_product, card_univ]; ring
      _ ≤ 2*J^b*(2*V.card) := Nat.mul_le_mul_left _ card
      _ = restartCost b J * V.card := by unfold restartCost; ring
  intro t ht
  refine ⟨(good _ (mem_product.mp (sub ht)).2).1, ?_⟩
  dsimp only
  rw [show w - u + s + total x t.2 - v t.1 = w - f t by unfold f y; abel]
  exact keep t ht

end GrekosScalar
