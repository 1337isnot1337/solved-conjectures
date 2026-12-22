import Conjectures.Asides.Xkcd2529Normalize

/-! # The coefficient of the extreme-site series counts perfect walks -/

namespace MarbleWalk.Sweep
open Finset Perfect Perfect.Short
noncomputable section

def portion (N : ℕ) (v : Point) (k : ℕ) :=
  ((space (N*k)).filter (alignedWith v N k)).card

namespace Axis
variable (d : Axis) (k l r : ℕ)

theorem paths (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) :
    co (k+1) (d.track.F s d.extra i) = d.stamp s (k+1) i := by
  rw [Track.feq]
  induction k generalizing i with
  | zero =>
    rw [first_stamp d _ _ hi]
    simp only [Track.steps,mul_zero,sum_const_zero,add_zero,ite_true]
  | succ k ih =>
    rw [Track.next_steps,step_stamp _ _ _ _ hi]
    congr 1
    exact sum_congr rfl fun j hj => congrArg _ (ih _ hj)

theorem placements : mass (co (k+1) (d.track.total (Icc l r) d.extra bare)) =
    ∑ w ∈ space (d.N*(k+1)), (d.ranks (k+1) w l r).card := by
  unfold Track.total
  simp only [bare,map_one,one_mul,map_sum,ranks,card_filter]
  rw [sum_comm (s := space (d.N*(k+1)))]
  refine sum_congr rfl fun i hi => ?_
  rw [d.paths _ _ _ hi,stamp,map_sum,placed,sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have he : mass (d.recordAt i w) = 1 :=
    mass_ink ((shift_nodup _ _).mpr (mem_space.mp hw).2.2)
  rw [he]

theorem extreme (hr : 6*k ≤ r) : mass (co (k+1) (d.track.root d.extra bare r 0)) =
    portion d.N d.v (k+1) := by
  have he := d.placements k 0 r
  rw [Track.remove _ _ _ (Nat.zero_le r),map_add,map_add,d.placements] at he
  have t := sum_congr (rfl : space (d.N*(k+1)) = _)
    (fun _ hw => d.rank_count (mem_space.mp hw) hr)
  rw [sum_add_distrib,← card_filter] at t
  exact add_right_cancel (he.trans t)

end Axis

variable {N k : ℕ} {w : Path} {v p q : Point}

private theorem change_dir (hp : p ≠ origin) (h : parallel v p) (e : parallel p q) :
    parallel v q := by
  unfold parallel at *
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hn => hp (Prod.ext hx hn)
    apply mul_left_cancel₀ hy
    linear_combination q.2*h + v.2*e
  apply mul_left_cancel₀ hx
  linear_combination q.1*h + v.1*e

theorem by_step (hN : 0 < N) (hv : v ∈ vectors N) (hn : N ∈ [3,4])
    (hw : SAW (N*(k+2)) w) :
    alignedWith v N (k+2) w ↔ maximum N (k+2) w = k+2 ∧ parallel v (Short.step N w) := by
  obtain ⟨hp,hq⟩ := last_pair hw
  rw [on_line hN hw]
  constructor
  · intro h
    refine ⟨?_,h _ hq _ hp⟩
    have hnz : tip w ≠ tip w + v := by
      intro he
      have hv0 : v = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
      have he' : v.1 ≠ 0 ∨ v.2 ≠ 0 := Axis.ne ⟨N,v,hn,hv⟩
      simp [hv0] at he'
    obtain ⟨l,hl⟩ := exists_line (tip w) (tip w+v)
    refine ⟨l,fun p h' => hl p ?_⟩
    simp only [aligned,ite_eq_right hnz,beq_iff_eq,Prod.fst_add,Prod.snd_add,add_sub_cancel_left]
    exact h _ h' _ hq
  rintro ⟨⟨l,hl⟩,he⟩
  have ht := (step_valid hN hw).2
  have ht' : site w N ≠ tip w := by
    intro e
    apply ht
    rw [Short.step,e,sub_self,origin_zero]
  have ha (p : Point) (h : p ∈ beads N (k+2) w) : parallel v (p-site w N) := by
    apply change_dir ht he
    simpa only [parallel,aligned,ite_eq_right ht',beq_iff_eq,Short.step,Prod.fst_sub,Prod.snd_sub]
      using Line.aligned_of_on ht' (hl _ hp) (hl _ hq) (hl _ h)
  intro x hx y hy
  have xh := ha x hx
  have yh := ha y hy
  simp only [parallel,Prod.fst_sub,Prod.snd_sub] at xh yh ⊢
  linear_combination xh-yh

theorem by_direction (hn : N ∈ [3,4]) (k : ℕ) :
    H N (k+2) = ∑ v ∈ (vectors N).toFinset, portion N v (k+2) := by
  have h : ∀ n ∈ [3,4], ∀ p ∈ classes n, p ≠ origin →
      ((vectors n).toFinset.filter fun v => parallel v p).card = 1 := by decide +kernel
  have hN : 0 < N := by simp at hn;omega
  unfold portion H count
  simp only [card_filter]
  rw [sum_comm (s := (vectors N).toFinset)]
  refine sum_congr rfl fun w hw => ?_
  have hw' := mem_space.mp hw
  obtain ⟨hp,he⟩ := step_valid hN hw'
  have hu := h _ hn _ hp he
  by_cases hm : maximum N (k+2) w = k+2
  · rw [ite_eq_left hm,← hu,card_filter]
    refine sum_congr rfl fun v hv => ?_
    simp [by_step hN (List.mem_toFinset.mp hv) hn hw',hm,hu]
  rw [ite_eq_right hm]
  symm
  exact sum_eq_zero fun v hv => ite_eq_right (fun ha =>
    hm ((by_step hN (List.mem_toFinset.mp hv) hn hw').mp ha).1)

end
end MarbleWalk.Sweep
