import Conjectures.Asides.Xkcd2529ShortSteps

/-! # A perfect line has equal increments between marks at spacings one and two -/

namespace MarbleWalk.Perfect.Short
open Finset
noncomputable section

variable {N k : ℕ} {a b : Path} {v : Point}

theorem beads_step (hN : 0 < N) (ha : SAW (N*k) a) (hb : SAW N b)
    (hw : SAW (N*(k+1)) (join a b)) :
    beads N (k+1) (join a b) = insert (tip a + tip b) (beads N k a) := by
  rw [beads_join hN ha (show SAW (N*1) b by simpa) hw]
  simp only [beads,marks,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_singleton,
    union_singleton,tip]

theorem continues (hN : 0 < N) (hs : N ≤ 2) (ha : SAW (N*(k+2)) a) (hb : SAW N b)
    (hw : SAW (N*(k+2+1)) (join a b)) :
    maximum N (k+2+1) (join a b) = k+2+1 ↔ maximum N (k+2) a = k+2 ∧ step N a = tip b := by
  rw [on_line hN hw,on_line hN ha,beads_step hN ha hb hw]
  obtain ⟨hp,hq⟩ := last_pair ha
  obtain ⟨hx,hne⟩ := step_valid hN ha
  have e : ¬ tip a + tip b ∈ a := by
    have hg := (join_saw_iff ha hb).mp (by rwa [Nat.mul_succ] at hw)
    apply hg
    apply shift_mem.mpr
    refine ⟨tip b,?_,rfl⟩
    have ht := hb.has_tip
    conv at ht => lhs;rw [← hb.recover]
    exact (List.mem_append.mp ht).resolve_right fun h => hb.tip_ne hN (List.mem_singleton.mp h)
  constructor
  · rintro ⟨l,hl⟩
    have h (p : Point) (he : p ∈ beads N (k+2) a) := hl p (mem_insert_of_mem he)
    refine ⟨⟨l,h⟩,forced hN hs hx (tip_class hb) hne (hb.tip_ne hN) ?_ ?_⟩
    · intro he
      have : tip a + tip b = site a N := by
        rw [step,origin_zero,sub_add_eq_add_sub,sub_eq_zero] at he
        exact he
      exact e (this.symm ▸ beads_subset hN ha hp)
    have hn : site a N ≠ tip a := by
      intro eq
      apply hne
      rw [step,eq,sub_self,origin_zero]
    have hl' := Line.aligned_of_on hn (h _ hp) (h _ hq) (hl _ (mem_insert_self _ _))
    simp only [aligned,ite_eq_right hn,beq_iff_eq,Prod.fst_add,Prod.snd_add] at hl'
    simp only [step,Prod.fst_sub,Prod.snd_sub]
    linear_combination hl'
  · rintro ⟨⟨l,hl⟩,he⟩
    refine ⟨l,fun p h => ?_⟩
    rcases mem_insert.mp h with rfl|h
    · have g := hl _ hp
      have f := hl _ hq
      rw [← he,step]
      simp only [Line.On,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
        Int.cast_add,Int.cast_sub] at g f ⊢
      linear_combination 2*f - g
    exact hl _ h

def segment (N k : ℕ) (v : Point) :=
  (space (N*(k+2))).filter fun w => maximum N (k+2) w = k+2 ∧ step N w = v

def inc (N : ℕ) (v : Point) := (space N).filter fun w => tip w = v

theorem peak (hN : 0 < N) (hs : N ≤ 2) {w : Path} (hw : w ∈ segment N k v) :
    high v w := by
  induction k generalizing v w with
  | zero =>
    obtain ⟨hw',_,rfl⟩ := mem_filter.mp hw
    exact seed hN hs (mem_space.mp hw')
  | succ k ih =>
    obtain ⟨hw',h,rfl⟩ := mem_filter.mp hw
    have hw := mem_space.mp hw'
    obtain ⟨a,b,ha,hb,rfl⟩ := cut (show SAW (N*(k+2)+N) w by rwa [Nat.mul_succ] at hw)
    rw [step_join _ hb]
    have g := (continues hN hs ha hb hw).mp h
    exact (append hN hs ha hb (ih (mem_filter.mpr ⟨mem_space.mpr ha,g⟩))).2

theorem recurrence (hN : 0 < N) (hs : N ≤ 2) (k : ℕ) (v : Point) :
    segment N (k+1) v = combine (segment N k v) (inc N v) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw',h,rfl⟩ := mem_filter.mp hw
    have hw := mem_space.mp hw'
    obtain ⟨a,b,ha,hb,rfl⟩ := cut (show SAW (N*(k+2)+N) w by rwa [Nat.mul_succ] at hw)
    rw [step_join _ hb]
    have g := (continues hN hs ha hb hw).mp h
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_space.mpr ha,g⟩,
      mem_filter.mpr ⟨mem_space.mpr hb,rfl⟩⟩,rfl⟩
  · intro hw
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp he
    obtain ⟨hb',rfl⟩ := mem_filter.mp hb
    have hp := peak hN hs ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have hw := (append hN hs (mem_space.mp ha) (mem_space.mp hb') hp).1
    exact mem_filter.mpr ⟨mem_space.mpr hw,(continues hN hs (mem_space.mp ha)
      (mem_space.mp hb') hw).mpr h,step_join a (mem_space.mp hb')⟩

end
end MarbleWalk.Perfect.Short
