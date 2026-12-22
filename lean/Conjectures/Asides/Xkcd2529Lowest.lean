import Conjectures.Asides.Xkcd2529HalfCount

/-! # Cutting a walk at a lowest vertex -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def Weak (w : Path) := ∀ p ∈ w, 0 ≤ p.2

def weakWalks (n : ℕ) := (space n).filter Weak

private def up : Path := [(0,1),origin]

theorem weak_le (n : ℕ) : ((weakWalks n).card:ℝ) ≤ volume (n+1) Half := by
  have h₁ : SAW 1 up := by simp [SAW,up,FromOrigin,Adj,origin]
  rw [volume_eq,Nat.cast_le]
  apply card_le_card_of_injOn (join up)
  · intro w hw
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hs := mem_space.mp hw
    refine mem_filter.mpr ⟨mem_space.mpr ?_,?_⟩
    · rw [Nat.add_comm n]
      apply (join_saw_iff h₁ hs).mpr
      intro p hp hx
      obtain ⟨q,hq,eq⟩ := shift_mem.mp hp
      have h : q ∈ w := by rw [← hs.recover]; exact List.mem_append_left _ hq
      have hn := hw' q h
      have hne := hs.no_origin
      rw [← eq] at hx
      rcases List.mem_cons.mp hx with he|he
      · have eq0 : q = origin := add_left_cancel (he.trans (add_zero (tip up)).symm)
        exact hne (eq0 ▸ hq)
      · have he' : tip up + q = origin := List.mem_singleton.mp he
        have := congrArg Prod.snd he'
        change 1 + q.2 = 0 at this
        omega
    · intro p hp he
      rcases mem_join up hs hp with hp|⟨q,hq,_,rfl⟩
      · simp [up,he] at hp
        subst p
        decide
      · have := hw' q hq
        change 0 < 1 + q.2
        omega
  · intro a ha b hb e
    exact (join_injective (mem_space.mp (mem_filter.mp ha).1)
      (mem_space.mp (mem_filter.mp hb).1) e).2

private theorem lowest {n : ℕ} {w : Path} (hw : SAW n w) :
    ∃ m ∈ range (n+1), ∃ a ∈ weakWalks (n-m), ∃ b ∈ weakWalks m, join (turn a) b = w := by
  obtain ⟨p,hp,low⟩ := w.toFinset.exists_min_image Prod.snd
    ⟨origin,List.mem_toFinset.mpr hw.has_origin⟩
  obtain ⟨u,t,e⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hp)
  have h : u.length ≤ n := by
    have := hw.1
    rw [e,List.length_append,List.length_cons] at this
    omega
  have hw' : SAW (n-u.length + u.length) w := by rwa [Nat.sub_add_cancel h]
  obtain ⟨a,b,ha,hb,ew⟩ := cut hw'
  have len : (shift (tip a) b.dropLast).length = u.length := by
    rw [shift_length,hb.body_length]
  have eq : a = p :: t := (List.append_inj (ew.trans e) len).2
  have eq' : tip a = p := by rw [eq]; rfl
  refine ⟨u.length,mem_range.mpr (by omega), turn a,mem_filter.mpr
    ⟨mem_space.mpr ha.turn_saw,?_⟩,b, mem_filter.mpr ⟨mem_space.mpr hb,?_⟩,by rw [ha.turn_turn,ew]⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := shift_mem.mp hq
    have h' : r ∈ w := by rw [← ew]; exact List.mem_append_right _ (List.mem_reverse.mp hr)
    have := low r (List.mem_toFinset.mpr h')
    rw [Prod.snd_add,eq',Prod.snd_neg]
    omega
  · intro q hq
    rw [← hb.recover] at hq
    rcases List.mem_append.mp hq with hq|hq
    · have h' : tip a + q ∈ w := by
        rw [← ew]
        exact List.mem_append_left _ (shift_mem.mpr ⟨q,hq,rfl⟩)
      have := low _ (List.mem_toFinset.mpr h')
      rw [Prod.snd_add,eq'] at this
      omega
    · rw [List.mem_singleton.mp hq]
      exact le_rfl

theorem split_lowest (n : ℕ) :
    ((space n).card:ℝ) ≤ ∑ m ∈ range (n+1), volume (n-m+1) Half * volume (m+1) Half := by
  let f (m : ℕ) := ((weakWalks (n-m)) ×ˢ (weakWalks m)).image fun p => join (turn p.1) p.2
  have h : space n ⊆ (range (n+1)).biUnion f := by
    intro w hw
    obtain ⟨m,hm,a,ha,b,hb,e⟩ := lowest (mem_space.mp hw)
    exact mem_biUnion.mpr ⟨m,hm,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩⟩
  have b := (card_le_card h).trans card_biUnion_le
  apply (Nat.cast_le.mpr b).trans
  rw [Nat.cast_sum]
  refine sum_le_sum fun m _ => ?_
  have H : (f m).card ≤ (weakWalks (n-m)).card * (weakWalks m).card :=
    card_image_le.trans_eq (card_product _ _)
  refine (Nat.cast_le.mpr H).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (weak_le _) (weak_le _) (Nat.cast_nonneg _) (volume_nonneg _ _)

end
end MarbleWalk.Bridges
