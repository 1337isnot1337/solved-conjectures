import Conjectures.CoverProductInterior

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Cut.isolate (u : Cut V E r q d h A j R P M m i)
    (hx : x ∈ P) (he : e ∈ E) (hu : x ∈ e) (hd : Disjoint e A) : False :=
  disjoint_left.mp u.empty (u.live he hd hu) hx

theorem Bad.few (g : Bad V E r q d 1) (hf : AllFull V E r q d 1 m) : m ≤ 1 := by
  obtain ⟨A,ha⟩ := g.some_edge
  obtain ⟨R,P,M,u⟩ := hf _ ha
  have hn := u.excess
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  obtain ⟨S,hc,hs,hu⟩ := u.second hf ha hx
  have hx' := mem_sdiff.mp (u.part hx)
  have hxS := hu (mem_insert_self _ _)
  have haS := (subset_insert x A).trans hu
  have hl := card_sdiff_add_card_eq_card haS
  rw [g.sys.uniform ha] at hl
  have hr := g.large
  by_contra! h
  have := Nat.mul_le_mul_right r (show 2 ≤ m from h)
  obtain ⟨e,he,hy,ht⟩ := (hc.mono (sdiff_subset : S \ A ⊆ S)).through
    (mem_sdiff.mpr ⟨hxS,hx'.2⟩) (by omega) (by omega)
  exact u.isolate hx he hy (disjoint_left.mpr fun _ h => (mem_sdiff.mp (ht h)).2)

theorem Bad.peel (g : Bad V E r (m+1) d 1) (hm : 1 ≤ m)
    (h : ∀ (R : Finset α) (M : Finset (Finset α)), ¬ Bad R M r m d 1) :
    AllFull V E r (m+1) d 1 m := by
  intro A ha
  obtain ⟨R,P,M,i,u⟩ := g.cut (g.sys.one ha) (g.sys.inside ha) (Nat.add_comm 1 m) hm
  have he := u.rest.limit
  by_cases hi : i = 1
  · subst i;exact (h _ _ u.rest).elim
  have h' : i = 0 := by omega
  subst i
  exact ⟨R,P,M,u⟩

theorem Bad.reduce (g : Bad V E r q d 1) (hq : 2 ≤ q) :
    ∃ R : Finset α, ∃ M, Bad R M r 2 d 1 := by
  induction q generalizing V E with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst m; exact ⟨V,E,g⟩
    by_contra h
    have hf := g.peel (by omega) (fun R M v => h (ih v (by omega)))
    have := g.few hf
    omega

end
end CoverProduct
