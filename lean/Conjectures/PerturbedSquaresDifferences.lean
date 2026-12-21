import Conjectures.PerturbedSquaresCounting
import Conjectures.PerturbedSquaresDivisors

/-! Controlling nonzero difference multiplicity after rounding. -/

namespace PerturbedSquares
open Finset
noncomputable section

lemma count_by {α β : Type} [DecidableEq β] (T : Finset α) (L : Finset β) (f : α → β)
    (hf : ∀ x ∈ T, f x ∈ L) (D : ℕ)
    (hh : ∀ y ∈ L, (T.filter fun x => f x = y).card ≤ D) : T.card ≤ L.card * D := by
  have hm : Set.MapsTo f (↑T) (↑L) := fun _ hx => hf _ hx
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hh).trans_eq (by simp)

lemma count_positive {α : Type} {T : Finset α} {X D i j : ℕ} (hD : DivisorBound X D)
    (hij : j < i) (u v : α → ℕ) (hx : ∀ p ∈ T, u p ^ 2 ≤ X)
    (he : ∀ p ∈ T, u p ^ 2 + j = v p ^ 2 + i)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, u p = u q → v p = v q → p = q) :
    T.card ≤ D := by
  have fac : ∀ p ∈ T, (u p - v p)*(u p + v p) = i-j ∧ 0 < u p-v p := by
    intro p hp
    have h := he _ hp
    have hlt : v p < u p := lt_of_not_ge fun h' =>
      (show v p ^ 2 < u p ^ 2 by omega).not_ge (Nat.pow_le_pow_left h' _)
    rw [Nat.sub_mul]
    constructor
    · apply Nat.sub_eq_of_eq_add
      have hs : i = i-j+j := by omega
      nlinarith only [h,hs]
    · omega
  by_cases h : T.Nonempty
  · obtain ⟨p,hp⟩ := h
    have e := he _ hp
    have e' := hx _ hp
    refine le_trans ?_ (hD (i-j) (by omega) (by omega))
    refine card_le_card_of_injOn (fun p => u p-v p) ?_ ?_
    · intro q hq
      exact Nat.mem_divisors.mpr ⟨⟨_, (fac q hq).1.symm⟩,by omega⟩
    · intro x h₁ y h₂ heq
      obtain ⟨ex,hpos⟩ := fac _ h₁
      obtain ⟨ey,_⟩ := fac _ h₂
      change u x - v x = u y - v y at heq
      rw [← heq] at ey
      have es := Nat.eq_of_mul_eq_mul_left hpos (ex.trans ey.symm)
      exact hinj _ h₁ _ h₂ (by omega) (by omega)
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma rounded_sparse {X D H : ℕ} {S : Finset ℕ} (hD : DivisorBound X D)
    (r : ℕ → ℕ) (hi : Set.InjOn r ↑S)
    (hx : ∀ s ∈ S, r s ^ 2 ≤ X)
    (hr : ∀ s ∈ S, H*s ≤ r s ^ 2 ∧ r s ^ 2 < H*s + 2*H) :
    Sparse S ((2*H)^2 * D) := by
  intro i j hij
  let T := dif S i j
  let e (s : ℕ) := r s ^ 2 - H*s
  let f (p : ℕ × ℕ) := (e p.1,e p.2)
  let L := range (2*H) ×ˢ range (2*H)
  have hf : ∀ p ∈ T, f p ∈ L := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    have e₁ := hr _ h₁
    have e₂ := hr _ h₂
    simp only [L, f, mem_product, mem_range, e]
    omega
  have hc : L.card = (2*H)^2 := by rw [sq]; simp [L]
  rw [← hc]
  refine count_by T L f hf D ?_
  rintro ⟨u,v⟩ _
  let B := T.filter fun p => f p = (u,v)
  have hmem : ∀ p ∈ B, p.1 ∈ S ∧ p.2 ∈ S := fun _ hp =>
    mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hb : ∀ p ∈ B, r p.1 ^ 2 + (H*j+v) = r p.2 ^ 2 + (H*i+u) := by
    intro p hp
    obtain ⟨ht,hp'⟩ := mem_filter.mp hp
    have eq := congrArg (H*·) (mem_filter.mp ht).2
    rw [Nat.mul_add,Nat.mul_add] at eq
    obtain ⟨h₁,h₂⟩ := hmem p hp
    have a := hr _ h₁
    have b := hr _ h₂
    simp only [f, e, Prod.mk.injEq] at hp'
    omega
  have hi' : ∀ p ∈ B, ∀ q ∈ B, r p.1 = r q.1 → r p.2 = r q.2 → p = q := by
    intro p hp q hq e₁ e₂
    exact Prod.ext (hi (hmem _ hp).1 (hmem _ hq).1 e₁) (hi (hmem _ hp).2 (hmem _ hq).2 e₂)
  obtain h | h | h := lt_trichotomy (H*j+v) (H*i+u)
  · exact count_positive hD h (fun p => r p.1) (fun p => r p.2)
      (fun _ hp => hx _ (hmem _ hp).1) hb hi'
  · have h0 : B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have e' := hb _ hp
      rw [h] at e'
      have e'' := (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)) (add_right_cancel e')
      have e₁ := hi (hmem _ hp).1 (hmem _ hp).2 e''
      have e₂ := (mem_filter.mp (mem_filter.mp hp).1).2
      omega
    change B.card ≤ D
    simp [h0]
  · exact count_positive hD h (fun p => r p.2) (fun p => r p.1)
      (fun _ hp => hx _ (hmem _ hp).2) (fun _ hp => (hb _ hp).symm)
      (fun p hp q hq x y => hi' p hp q hq y x)

end
end PerturbedSquares
