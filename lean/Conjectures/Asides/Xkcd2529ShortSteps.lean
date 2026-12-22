import Conjectures.Asides.Xkcd2529Perfect

/-! # Last increments at spacings one and two -/

namespace MarbleWalk.Perfect.Short
open Finset Blocks
noncomputable section

def step (N : ℕ) (w : Path) := tip w - site w N
def scalar (v p : Point) := v.1 * p.1 + v.2 * p.2
def high (v : Point) (w : Path) := ∀ p ∈ w, scalar v p ≤ scalar v (tip w)
def advances (v : Point) (w : Path) :=
  high v w ∧ ∀ p ∈ w.dropLast, 0 < scalar v p

private instance (v : Point) (w : Path) : Decidable (high v w) := by unfold high; infer_instance
private instance (v : Point) (w : Path) : Decidable (advances v w) := by unfold advances; infer_instance

variable {N k : ℕ} {w a b : Path} {v : Point}

theorem seed (hN : 0 < N) (hs : N ≤ 2) (hw : SAW (N*2) w) : high (step N w) w := by
  have h : ∀ n ∈ [1,2], ∀ u ∈ walks (n*2), high (step n u) u := by decide +kernel
  exact h N (by simp;omega) w (mem_walks.mpr hw)

theorem progress (hN : 0 < N) (hs : N ≤ 2) (hw : SAW N w) : advances (tip w) w := by
  have h : ∀ n ∈ [1,2], ∀ u ∈ walks n, advances (tip u) u := by decide +kernel
  exact h N (by simp;omega) w (mem_walks.mpr hw)

theorem forced (hN : 0 < N) (hs : N ≤ 2) {x y : Point}
    (hx : x ∈ classes N) (hy : y ∈ classes N) (hn : x ≠ origin) (hm : y ≠ origin)
    (hz : x + y ≠ origin) (h : x.1*y.2 = x.2*y.1) : x = y := by
  have he : ∀ n ∈ [1,2], ∀ v ∈ classes n, ∀ u ∈ classes n,
      v ≠ origin → u ≠ origin → v+u ≠ origin → v.1*u.2 = v.2*u.1 → v = u := by
    decide +kernel
  exact he N (by simp;omega) _ hx _ hy hn hm hz h

private theorem scalar_add (v p q : Point) :
    scalar v (p+q) = scalar v p + scalar v q := by simp [scalar];ring

theorem append (hN : 0 < N) (hs : N ≤ 2) (ha : SAW (N*k) a) (hb : SAW N b)
    (ht : high (tip b) a) : SAW (N*(k+1)) (join a b) ∧ high (tip b) (join a b) := by
  obtain ⟨hl,hp⟩ := progress hN hs hb
  rw [Nat.mul_succ]
  refine ⟨(join_saw_iff ha hb).mpr ?_,?_⟩
  · intro p hq hg
    obtain ⟨q,hq',rfl⟩ := shift_mem.mp hq
    have h := ht _ hg
    rw [scalar_add] at h
    have := hp _ hq'
    omega
  intro p he
  rw [join_tip _ hb,scalar_add]
  rcases mem_join a hb he with hi|⟨q,hq,_,rfl⟩
  · apply (ht _ hi).trans
    exact le_add_of_nonneg_right (by simpa [scalar,origin] using hl _ hb.has_origin)
  · rw [scalar_add]
    exact add_le_add le_rfl (hl _ hq)

theorem step_join (a : Path) (hb : SAW N b) : step N (join a b) = tip b := by
  have e := mark_join_left (show SAW (N*1) b by simpa) a 0
  have ht (w : Path) : site w 0 = tip w := by cases w <;> rfl
  simp only [mark,add_zero,Nat.mul_one,Nat.mul_zero,ht] at e
  rw [step,join_tip _ hb,e,add_sub_cancel_left]

theorem step_valid (hN : 0 < N) (hw : SAW (N*(k+1)) w) :
    step N w ∈ classes N ∧ step N w ≠ origin := by
  rw [Nat.mul_succ] at hw
  obtain ⟨a,b,_,hb,rfl⟩ := cut hw
  rw [step_join _ hb]
  exact ⟨tip_class hb,hb.tip_ne hN⟩

theorem on_line (hN : 0 < N) (hw : SAW (N*k) w) :
    maximum N k w = k ↔ ∃ l : Line, ∀ p ∈ beads N k w, l.On p := by
  constructor
  · intro he
    obtain ⟨l,hl⟩ := (score_spec (beads N k w)).2
    have e : l.trace (beads N k w) = beads N k w :=
      eq_of_subset_of_card_le (fun _ h => (Line.mem_trace.mp h).1)
        (by rw [hl,beads_card hN hw];exact he.symm.le)
    exact ⟨l,fun p hp => (Line.mem_trace.mp (by rwa [e] : p ∈ l.trace (beads N k w))).2⟩
  rintro ⟨l,hl⟩
  refine le_antisymm (maximum_le _ _ _) (le_trans ?_ (Line.trace_le_score l _))
  exact (beads_card hN hw).symm.le.trans (card_le_card fun p hp => Line.mem_trace.mpr ⟨hp,hl _ hp⟩)

theorem last_pair (hw : SAW (N*(k+2)) w) : site w N ∈ beads N (k+2) w ∧
    tip w ∈ beads N (k+2) w := by
  rw [beads_eq hw]
  refine ⟨mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp [mark]⟩,
    mem_image.mpr ⟨0,mem_range.mpr (by omega),?_⟩⟩
  rw [mark,Nat.mul_zero]
  cases w <;> rfl

end
end MarbleWalk.Perfect.Short
