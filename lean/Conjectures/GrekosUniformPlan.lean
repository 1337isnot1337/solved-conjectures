import Conjectures.GrekosUniformInduction
import Conjectures.GrekosGrowthGrid

/-! Choose the shape before the group. The final grid uses d+1
distinct deletions, and the K shifts come from the same marks. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums ent npos Wseq Wseq_card)
open Pointwise
universe u
noncomputable section

open GrekosGroupOrders (npos_const npos_cons npos_neg gval_mem)

theorem plan {m : ℕ} (hm : 1 ≤ m) (d k : ℕ) :
    ∃ n, ∃ σ : Fin n → ℤ, Avail.{u} m σ (d+1) k := by
  set q := (m - 1) * (d + 1) ^ k + 1 with hq
  have hneg : ∀ j : ℕ, ∃ n, ∃ σ : Fin n → ℤ, Avail.{u} m σ (d+1) 0 ∧ m ≤ npos σ 1 ∧
      j ≤ npos σ (-1) := by
    intro j
    induction j with
    | zero => exact ⟨m, fun _ => 1, Avail.base m (d+1), by rw [npos_const], Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨n, σ, hav, h1, h2⟩ := ih
      refine ⟨n + 1, Fin.cons (-1) σ, hav.neg hm h1, ?_, ?_⟩
      · rw [npos_cons]; simpa using h1
      · rw [npos_cons]; simp only [ite_true]; omega
  obtain ⟨n, σ, hav, -, hq'⟩ := hneg q
  have hflip := hav.flip
  have hposf : q ≤ npos (fun i => -σ i) 1 := by rw [npos_neg]; exact hq'
  have hW : ∀ j ≤ k, Avail.{u} m (fun i => -σ i) (d+1) j := by
    intro j
    induction j with
    | zero => intro _; exact hflip
    | succ j ih =>
      intro hj
      refine (ih (by omega)).sub ?_
      have hp : (d+1)^j ≤ (d+1)^k := Nat.pow_le_pow_right (by omega) (by omega)
      have hle := Nat.mul_le_mul_left (m-1) hp
      omega
  exact ⟨_,_,hW k le_rfl⟩

theorem pool_bound {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℕ, ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
      {T A : Set G} {pool : Finset G}, Hyp T A m pool → pool.card ≤ K := by
  set d := (m+1)*(m-1)+1 with hd
  obtain ⟨n,σ,hav⟩ := plan.{u} hm d (m*d)
  obtain ⟨L,hL⟩ := hav 1
  refine ⟨max L d, ?_⟩
  intro G _ _ T A pool H
  by_contra! many
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d+1)) ≤ Fintype.card pool by
      rw [Fintype.card_fin, Fintype.card_coe]; omega)
  let a : Fin d → G := fun i => (f i.castSucc).val
  let e := (f (Fin.last d)).val
  have ha : Function.Injective a := by
    intro i j hij
    exact Fin.castSucc_injective _ (f.injective (Subtype.ext hij))
  have haC : ∀ i, Bad T A m (a i) := fun i => H.bad _ (f i.castSucc).property
  have heC : Bad T A m e := H.bad _ (f (Fin.last d)).property
  have hea : ∀ i, e ≠ a i := by
    intro i h
    exact Fin.castSucc_ne_last i (f.injective (Subtype.ext h.symm))
  set D : Finset G := insert e (Finset.univ.image a) with hD
  have hDA : ∀ x ∈ D, x ∈ A := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact heC.1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (haC i).1
  have hDcard : D.card ≤ d + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := a)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨S, ⟨hSc, -, -⟩, hz⟩ := hL H (by omega) D hDcard hDA
  obtain ⟨τ₀, hτ₀⟩ : (Fintype.piFinset S).Nonempty :=
    Fintype.piFinset_nonempty.2 fun i => Finset.card_pos.1 (by have := hSc i; omega)
  refine grid_contra H a ha haC e heC.1 hea (by omega) fun F hF => ?_
  obtain ⟨z, hzF, hz'⟩ := hz _ (hF.image (fun x => x - ent σ τ₀ 0))
  refine ⟨z + ent σ τ₀ 0, fun hmem => hzF ⟨_, hmem, by abel⟩, fun t => ?_⟩
  have hmem := gval_mem m a e D (fun i => Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem a (Finset.mem_univ i))) (Finset.mem_insert_self e _) t
  have := hz' τ₀ hτ₀ _ hmem
  convert this using 1
  simp only [ent]; abel

end
end GrekosOrderGrowth.Uniform
