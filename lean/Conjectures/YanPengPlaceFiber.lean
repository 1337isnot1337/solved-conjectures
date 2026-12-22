import Conjectures.YanPengPlaceSwap

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

namespace Place
variable {ι V : Type} [DecidableEq ι] {D S : Finset ι} {m r : ℕ} {x : ι}
  {A : D × Fin m → V} {f₀ f : ι → V}

/-- Each additional prescribed value reduces the number of draws by
at least the number of still available representatives. -/
theorem fiber_step (ha : Function.Injective A) (hx : x ∈ D) (ne : x ∉ S) (hs : S ⊆ D)
    (f₀ f : ι → V) :
    (fiber A f₀ (insert x S) f).card * ((D.card-S.card)*m) ≤ (fiber A f₀ S f).card := by
  let R := fiber A f₀ (insert x S) f
  by_cases h : R.Nonempty
  swap
  · have : R = ∅ := not_nonempty_iff_eq_empty.mp h
    change R.card * _ ≤ _
    simp [this]
  obtain ⟨ρ,g⟩ := h
  let T := (univ \ occupied hs ρ) ×ˢ (univ : Finset (Fin m))
  have ct : (D.card-S.card)*m ≤ T.card := by
    have oc : (occupied hs ρ).card ≤ S.card :=
      card_image_le.trans card_attach.le
    rw [show T.card = _ from card_product _ _, card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ,Fintype.card_fin,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left oc D.card)
  refine (Nat.mul_le_mul_left R.card ct).trans ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => change ⟨x,hx⟩ p.2 ρ p.1) ?_ ?_
  · intro p hp
    obtain ⟨hω,hj⟩ := mem_product.mp hp
    exact change_mem ha hx ne hs hω g (mem_sdiff.mp (mem_product.mp hj).1).2
  · rintro ⟨ω,j⟩ hp ⟨σ,k⟩ hq e
    have a := change_at ha hx (mem_product.mp hp).1 g j
    have b := change_at ha hx (mem_product.mp hq).1 g k
    change change ⟨x,hx⟩ j ρ ω = change ⟨x,hx⟩ k ρ σ at e
    rw [e] at a
    have h : j = k := ha (a.symm.trans b)
    subst k
    exact Prod.ext ((change_involutive _ _ _).injective e) rfl

theorem fiber_bound (ha : Function.Injective A) (hs : S ⊆ D) (hr : S.card ≤ r)
    (f₀ f : ι → V) :
    (fiber A f₀ S f).card * ((D.card-r)*m)^S.card ≤ Fintype.card (Draw D m) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,mul_one]
    exact card_le_univ _
  | @insert x S hx ih =>
    obtain ⟨hd,hs⟩ := insert_subset_iff.mp hs
    rw [card_insert_of_notMem hx] at hr ⊢
    rw [pow_succ',← mul_assoc]
    have le : (D.card-r)*m ≤ (D.card-S.card)*m :=
      Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ le).trans
      (fiber_step ha hd hx hs f₀ f))).trans (ih hs (by omega))

end Place

end
end YanPengSparsePerfection.Turan
