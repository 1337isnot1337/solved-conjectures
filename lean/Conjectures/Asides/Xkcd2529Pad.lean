import Conjectures.Asides.Xkcd2529Cone

/-! # Vertical end pieces turn buffered cones into strict cones -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def higher (p q : Point) := q.2 + q.1 < p.2 + p.1 ∧ q.2 - q.1 < p.2 - p.1

structure Gem (w : Path) : Prop where
  arch : Arch w
  front : ∀ p ∈ w, p ≠ origin → higher p origin
  back : ∀ p ∈ w, p ≠ tip w → higher (tip w) p

def gems (n : ℕ) := (pool n).filter Gem

structure Pole (k : ℕ) (u : Path) : Prop where
  arch : Arch u
  length : len u = k
  endpt : tip u = (0,(k:ℤ))
  axis : ∀ p ∈ u, p.1 = 0

theorem pole (k : ℕ) : ∃ u, Pole k u := by
  induction k with
  | zero => exact ⟨[origin],empty_arch,rfl,rfl,fun _ h => by rw [List.mem_singleton.mp h]; rfl⟩
  | succ k ih =>
    obtain ⟨u,h⟩ := ih
    let v : Path := [(0,1),origin]
    have hv : Arch v := by
      simp [Arch,Valid,SAW,len,FromOrigin,Bridge,Half,Adj,origin,tip,v]
    refine ⟨join u v,h.arch.join hv,?_,?_,?_⟩
    · rw [len_join h.arch.1 hv.1,h.length]; rfl
    · rw [join_tip _ hv.1.walk,h.endpt]
      simp [v,tip]
    · intro p hp
      rcases mem_join u hv.1.walk hp with h'|⟨q,hq,_,rfl⟩
      · exact h.axis p h'
      · rw [h.endpt,Prod.fst_add]
        simp [v,origin] at hq
        rcases hq with rfl|rfl <;> rfl

variable {u w a b : Path} {K n : ℕ}

theorem mem_gems : w ∈ gems n ↔ Gem w ∧ len w ≤ n := by
  rw [gems,mem_filter,mem_pool]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.arch,h.2⟩,h.1⟩⟩

def pad (u w : Path) := join (join u w) u

theorem pad_gem (hu : Pole (K+1) u) (hw : w ∈ buffered n K) : Gem (pad u w) := by
  obtain ⟨hw,h⟩ := mem_filter.mp hw
  have ha := (mem_pool.mp hw).1
  have hj := hu.arch.join ha
  have hu' := hu.arch.1.walk
  have ht : tip (join u w) = (0,(K:ℤ)+1) + tip w := by
    rw [join_tip _ ha.1.walk,hu.endpt,Nat.cast_succ]
  have hg : tip (pad u w) = (0,(K:ℤ)+1) + tip w + (0,(K:ℤ)+1) := by
    rw [pad,join_tip _ hu',ht,hu.endpt,Nat.cast_succ]
  have h₁ (p : Point) (hp : p ∈ w) :
      -(K:ℤ) ≤ p.2 + p.1 ∧ -(K:ℤ) ≤ p.2 - p.1 ∧
      p.2 + p.1 ≤ (tip w).2 + (tip w).1 + K ∧
      p.2 - p.1 ≤ (tip w).2 - (tip w).1 + K := by
    have e (b d : Bool) := (le_dev b d hp).trans (h b d)
    have e₁ := e true true
    have e₂ := e true false
    have e₃ := e false true
    have e₄ := e false false
    simp [slope,offset] at e₁ e₂ e₃ e₄
    omega
  have endpt := h₁ _ ha.1.walk.has_tip
  refine ⟨hj.join hu.arch,?_,?_⟩
  · intro p hp he
    rcases mem_join (join u w) hu' hp with h'|⟨q,hq,hq',rfl⟩
    · rcases mem_join u ha.1.walk h' with h'|⟨q,hq,_,rfl⟩
      · have := hu.arch.2.1 _ h' he
        simp [higher,origin,hu.axis p h',this]
      · have := h₁ q hq
        simp only [higher,hu.endpt,origin,Prod.fst_add,Prod.snd_add,Nat.cast_succ]
        omega
    · have := hu.arch.2.1 _ hq hq'
      simp only [higher,ht,origin,Prod.fst_add,Prod.snd_add,hu.axis q hq]
      omega
  · intro p hp he
    rw [hg]
    rcases mem_join (join u w) hu' hp with h'|⟨q,hq,_,rfl⟩
    · rcases mem_join u ha.1.walk h' with h'|⟨q,hq,_,rfl⟩
      · have := hu.arch.2.2 p h'
        rw [hu.endpt,Nat.cast_succ] at this
        simp only [higher,hu.axis p h',Prod.fst_add,Prod.snd_add]
        omega
      · have := h₁ q hq
        simp only [higher,hu.endpt,Prod.fst_add,Prod.snd_add,Nat.cast_succ]
        omega
    · have hq₁ := hu.axis q hq
      have hq₂ := hu.arch.2.2 q hq
      have eq : q ≠ tip u := fun e => he (by rw [e,pad,join_tip _ hu'])
      rw [hu.endpt,Nat.cast_succ] at hq₂ eq
      rw [ne_eq,Prod.ext_iff] at eq
      simp only [higher,ht,Prod.fst_add,Prod.snd_add]
      omega

theorem pad_mass (hu : Pole (K+1) u) (n : ℕ) :
    mass (buffered n K) * W u ^ 2 ≤ mass (gems (n+2*(K+1))) := by
  unfold mass
  rw [sum_mul]
  have h (w : Path) (hw : w ∈ buffered n K) := (mem_pool.mp (mem_filter.mp hw).1).1
  apply sum_le_sum_of_injOn (pad u)
  · intro a ha b hb e
    have hj := (join_injective hu.arch.1.walk hu.arch.1.walk e).1
    have he := congrArg len hj
    rw [len_join hu.arch.1 (h a ha).1,len_join hu.arch.1 (h b hb).1] at he
    have hg : len b = len a := by omega
    exact (join_injective (h a ha).1.walk (hg ▸ (h b hb).1.walk) hj).2
  · apply image_subset_iff.mpr
    intro a ha
    refine mem_gems.mpr ⟨pad_gem hu ha,?_⟩
    have ha' := (mem_pool.mp (mem_filter.mp ha).1).2
    rw [pad,len_join (hu.arch.join (h _ ha)).1 hu.arch.1,len_join hu.arch.1 (h _ ha).1,hu.length]
    omega
  · intro a ha
    rw [pad,W_join (hu.arch.join (h _ ha)).1 hu.arch.1,W_join hu.arch.1 (h _ ha).1]
    exact le_of_eq (by ring)
  · exact fun _ _ _ => (W_pos _).le

end
end MarbleWalk.Bridges
