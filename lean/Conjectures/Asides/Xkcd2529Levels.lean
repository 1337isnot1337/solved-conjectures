import Conjectures.Asides.Xkcd2529Zigzag

/-! # Covering all levels by renewal points and zigzag spans -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

theorem last_best (S : Finset ℕ) (h : S.Nonempty) (f : ℕ → ℤ) :
    ∃ i ∈ S, (∀ k ∈ S, f k ≤ f i) ∧ ∀ k ∈ S, i < k → f k < f i := by
  obtain ⟨a,ha,h₁⟩ := S.exists_max_image f h
  let T := S.filter fun k => f k = f a
  have ht : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hi,he⟩ := mem_filter.mp (max'_mem T ht)
  refine ⟨_,hi,fun k hk => (h₁ k hk).trans_eq he.symm,fun k hk hki => ?_⟩
  rw [he]
  exact lt_of_le_of_ne (h₁ k hk) fun e => hki.not_ge (le_max' _ _ (mem_filter.mpr ⟨hk,e⟩))

variable {w : Path}

private theorem level (hw : Arch w) (t : ℕ) (ht : (t:ℤ) < (tip w).2) :
    (∃ i ∈ renew w, y w i = t) ∨
    ∃ p ∈ zig w, y w p.2 ≤ t ∧ (t:ℤ) < y w p.1 := by
  let S := (Icc 0 (len w)).filter fun k => y w k ≤ t
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,
    by rw [hw.1.ystart]; omega⟩⟩
  let r := S.max' hs
  obtain ⟨hr,hr'⟩ := mem_filter.mp (show r ∈ S from max'_mem S hs)
  have hrl : r < len w := by
    apply lt_of_le_of_ne (mem_Icc.mp hr).2
    intro e
    rw [e,hw.1.yend] at hr'
    omega
  have later (k : ℕ) (hk : r < k) (hk' : k ≤ len w) : (t:ℤ) < y w k := by
    by_contra! h
    exact hk.not_ge (le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hk'⟩,h⟩))
  have er : y w r = t := by
    have := later (r+1) (Nat.lt_succ_self r) hrl
    have := hw.1.step_y hrl
    omega
  obtain ⟨i,hi,mx,mx'⟩ := last_best (Icc 0 r) ⟨r,mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩⟩ (y w)
  have hi' := (mem_Icc.mp hi).2
  by_cases low : y w i ≤ t
  · refine Or.inl ⟨r,mem_renew.mpr ⟨hrl,hrl.le,?_,?_⟩,er⟩
    · intro k hk
      exact (mx k (mem_Icc.mpr ⟨Nat.zero_le _,hk⟩)).trans (low.trans_eq er.symm)
    · intro k hk hk'
      exact hr'.trans_lt (later _ hk hk')
  obtain ⟨j,hj,mn,mn'⟩ := last_best (Icc i (len w)) ⟨r,mem_Icc.mpr ⟨hi',hrl.le⟩⟩
    (fun k => -y w k)
  obtain ⟨hij,hjl⟩ := mem_Icc.mp hj
  have hj' : y w j ≤ t := by
    have := mn r (mem_Icc.mpr ⟨hi',hrl.le⟩)
    omega
  have hjr : j ≤ r := le_max' S j (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hjl⟩,hj'⟩)
  have he : i < j := lt_of_le_of_ne hij (by intro e; rw [e] at low; exact low hj')
  refine Or.inr ⟨(i,j),mem_zig.mpr ⟨he,hjl,?_,?_,?_,?_⟩,hj',lt_of_not_ge low⟩
  · exact fun k hk => mx k (mem_Icc.mpr ⟨Nat.zero_le _,hk.trans hi'⟩)
  · exact fun k hk hk' => mx' k (mem_Icc.mpr ⟨Nat.zero_le _,hk'.trans hjr⟩) hk
  · exact fun k hk hk' => neg_le_neg_iff.mp (mn k (mem_Icc.mpr ⟨hk,hk'⟩))
  · exact fun k hk hk' => neg_lt_neg_iff.mp (mn' k (mem_Icc.mpr ⟨hij.trans hk.le,hk'⟩) hk)

theorem cover_height (hw : Arch w) :
    (tip w).2.toNat ≤ (renew w).card + ∑ p ∈ zig w, span w p := by
  let T := fun p : Interval => Ico (y w p.2) (y w p.1)
  have sub : Ico (0:ℤ) (tip w).2 ⊆ (renew w).image (y w) ∪ (zig w).biUnion T := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_Ico.mp hx
    have he := Int.toNat_of_nonneg hx
    rcases level hw x.toNat (by omega) with ⟨i,hi,eq⟩|⟨p,hp,h₁,h₂⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i,hi,eq.trans he⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_Ico.mpr ⟨by omega,by omega⟩⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_biUnion_le))
  simpa only [T,Int.card_Ico,sub_zero,span] using h

end
end MarbleWalk.Bridges
