import Conjectures.Asides.Xkcd2529Remake

/-! # Every 18 occurrences give at least one independent binary choice -/

namespace MarbleWalk.Grouping
open Finset Slots
open scoped Classical
noncomputable section

def fiber (N k : ℕ) (w : Path) (i : ℕ) :=
  (space (N*k)).filter fun v => beads N k v = beads N k w ∧ v.take i = w.take i

variable {N k r i j : ℕ} {w v : Path}

theorem narrower (h : i ≤ j) (he : beads N k v = beads N k w) (hp : v.take i = w.take i) :
    fiber N k v j ⊆ fiber N k w i := by
  intro x hx
  obtain ⟨hx,he',hp'⟩ := mem_filter.mp hx
  have e := congrArg (List.take i) hp'
  rw [List.take_take,List.take_take,min_eq_left h] at e
  exact mem_filter.mpr ⟨hx,he'.trans he,e.trans hp⟩

theorem choices (hN : 0 < N) (hw : SAW (N*k) w) (s : Finset ℕ)
    (hs : ∀ j ∈ s, i ≤ j ∧ occurs w (long N) j) (h : 18*r ≤ s.card) :
    2^r ≤ (fiber N k w i).card := by
  induction r generalizing w i s with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_space.mpr hw,rfl,rfl⟩⟩
  | succ r ih =>
    have hn : s.Nonempty := card_pos.mp (by omega)
    let j := s.min' hn
    have hj : j ∈ s := min'_mem s hn
    obtain ⟨hi,ho⟩ := hs j hj
    let t := j + size (long N)
    have ht : j ≤ t := Nat.le_add_right _ _
    have hx : t ≤ j+18 := Nat.add_le_add_left (by cases long N <;> decide : size (long N) ≤ 18) j
    let u := s \ Ico j t
    have hc : 18*r ≤ u.card := by
      have he := le_card_sdiff (Ico j t) s
      rw [Nat.card_Ico] at he
      unfold u
      omega
    have hu (l : ℕ) (hl : l ∈ u) : t ≤ l ∧ occurs w (long N) l := by
      obtain ⟨hl,he⟩ := mem_sdiff.mp hl
      exact ⟨le_of_not_gt fun he' => he (mem_Ico.mpr ⟨min'_le _ _ hl,he'⟩),(hs _ hl).2⟩
    obtain ⟨v,hv,he,hp,hne,hd⟩ := remake hN hw ho
    have hu' (l : ℕ) (hl : l ∈ u) : t ≤ l ∧ occurs v (long N) l := by
      obtain ⟨h₁,h₂⟩ := hu l hl
      have e : piece v l (size (long N)) = piece w l (size (long N)) := by
        rw [piece,piece,← Nat.add_sub_of_le h₁,← List.drop_drop,hd,List.drop_drop]
      exact ⟨h₁,(occurs_same e).mpr h₂⟩
    have hleft := ih hw u hu hc
    have hright := ih hv u hu' hc
    have dis : Disjoint (fiber N k w t) (fiber N k v t) := by
      rw [disjoint_left]
      exact fun _ h₁ h₂ => hne ((mem_filter.mp h₂).2.2.symm.trans (mem_filter.mp h₁).2.2)
    rw [pow_succ,mul_two]
    apply (Nat.add_le_add hleft hright).trans
    rw [← card_union_of_disjoint dis]
    exact card_le_card ((union_subset (narrower ht rfl rfl) (narrower ht he hp)).trans
      (narrower hi rfl rfl))

theorem many (hN : 0 < N) (hw : SAW (N*k) w)
    (h : 18*(r:ℝ) ≤ scan w (long N) 0 (N*k)) :
    2^r ≤ ((space (N*k)).filter fun v => beads N k v = beads N k w).card := by
  simp only [scan,zero_add] at h
  rw [bit_sum] at h
  let s := (range (N*k)).filter fun i => occurs w (long N) i
  have hc : 18*r ≤ s.card := by exact_mod_cast h
  have hm := choices hN hw s (i := 0) (fun _ hj => ⟨Nat.zero_le _,(mem_filter.mp hj).2⟩) hc
  simpa [fiber] using hm

end
end MarbleWalk.Grouping
