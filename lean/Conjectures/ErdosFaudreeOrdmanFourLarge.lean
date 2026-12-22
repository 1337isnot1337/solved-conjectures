import Conjectures.ErdosFaudreeOrdmanFourOtherRows
import Conjectures.ErdosFaudreeOrdmanFourTypes
import Conjectures.ErdosFaudreeOrdmanStarBound

/-! Apply the weighted star to the actual four-label dual. In the large
range no clipping of the profiles at the center is needed. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

variable {x : Face → ℝ} {Y : Face → Face → ℝ}

def starTest (z : Fin 4 → ℝ) (s : Face) :=
  (if s = univ then (1:ℝ) else 0) + ∑ i, if s = {i} then z i else 0

private theorem total_test (z : Fin 4 → ℝ) : ∑ s, starTest z s = 1 + ∑ i, z i := by
  simp only [starTest,sum_add_distrib]
  rw [sum_comm]
  simp

private theorem row_test (h : Dual (masks 4) Y) (z : Fin 4 → ℝ) (s : Face) :
    mass Y (starTest z) s = Y s univ + ∑ i ∈ s, Y s {i} * z i := by
  have eq (i : Fin 4) : Y s {i} * z i = if i ∈ s then Y s {i} * z i else 0 := by
    split
    · rfl
    next hi =>
      have hv : Y s {i} = 0 := by
        by_contra hk
        obtain ⟨c,hc,hd⟩ := h.present _ _ hk
        have hc' := (mem_filter.mp hc).2
        exact hi ((mem_singleton.mp (mem_filter.mp hd).2) ▸ hc')
      rw [hv,zero_mul]
  simp only [mass,starTest,mul_add,mul_sum,mul_ite,mul_one,mul_zero,sum_add_distrib]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]
  congr 1
  exact (sum_congr rfl fun i _ => eq i).trans (by simp only [sum_ite_mem,univ_inter])

private theorem incident (h : Dual (masks 4) Y) (s : Face) (i : Fin 4) (hi : i ∈ s) :
    Y s {i} ≤ 1-Y univ {i}-Y s univ ∧
    Y s {i} ≤ 1-2*Y univ {i} + -Y univ univ - 2*Y s univ := by
  have mem (u : Face) (hu : i ∈ u) : u ∈ masks 4 i := mem_filter.mpr ⟨mem_univ _,hu⟩
  have f (j : Fin 3) : ![s,{i},(univ : Face)] j ∈ masks 4 i := by
    apply mem
    fin_cases j <;> simp [hi]
  have g (j : Fin 4) : ![s,{i},(univ : Face),univ] j ∈ masks 4 i := by
    apply mem
    fin_cases j <;> simp [hi]
  have b := h.profile (Fin 3) ![s,{i},univ] (fun a b _ => ⟨i,f a,f b⟩)
  have c := h.profile (Fin 4) ![s,{i},univ,univ] (fun a b _ => ⟨i,g a,g b⟩)
  simp [Fin.sum_univ_succ,h.sym {i} s,h.sym univ s,h.sym {i} univ] at b c
  constructor <;> linarith only [b,c]

private theorem heavy (h : Dual (masks 4) Y)
    (hh : -Y univ univ ≤ 11/10)
    (hs : 3/4 + 3 * top (-Y univ univ) ≤ ∑ i : Fin 4, Y univ {i}) :
    Heavy (-Y univ univ) (fun i => Y univ {i}) (fun i => min 2 (-Y {i} {i})) := by
  have mixed (i : Fin 4) := Two.mixed (i:=univ) (j:={i}) h
    ⟨i,mem_filter.mpr ⟨mem_univ _,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,mem_singleton_self _⟩⟩
  have maxp (i : Fin 4) : Y univ {i} ≤ top (-Y univ univ) := by
    have b := mixed i 2 1
    norm_num at b
    exact le_min (h.entry _ _) (by linarith)
  refine ⟨hh,hs,fun i => strong ?_ (h.entry _ _) (mixed i)⟩
  have bd := single_le_sum (f:=fun j : Fin 4 => top (-Y univ univ) - Y univ {j})
    (fun j _ => sub_nonneg.mpr (maxp j)) (mem_univ i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bd
  norm_num at bd
  linarith only [bd,hs]

theorem large_star (h : Dual (masks 4) Y) (s : Stationary Y x)
    (hu : 0 < x univ) (ha : ∀ i : Fin 4, 0 < x {i})
    (hh : -Y univ univ ≤ 11/10)
    (hs : 3/4 + 3 * top (-Y univ univ) ≤ ∑ i : Fin 4, Y univ {i}) :
    bilinear x Y x ≤ 1/7 := by
  obtain ⟨m,z,a⟩ := (heavy h hh hs).weights
  have hp : 0 < ∑ j, starTest z j := by
    rw [total_test,← a.balance]
    linarith only [a.min_level]
  refine s.test h ?_ ?_ hp ?_
  · intro j
    unfold starTest
    refine add_nonneg (by split <;> norm_num) (sum_nonneg fun i _ => ?_)
    exact ite_nonneg (a.nn i) le_rfl
  · intro j hj
    by_cases e : j = univ
    · exact e.symm ▸ hu
    by_cases f : ∃ i : Fin 4, j = {i}
    · obtain ⟨i,rfl⟩ := f
      exact ha i
    push Not at f
    simp [starTest,e,f] at hj
  intro j _
  rw [row_test h,total_test,← a.balance,show 1/7*(7*m) = m by ring]
  by_cases e : j = univ
  · subst j
    simpa only [neg_neg] using a.center
  by_cases l : j = ∅
  · subst j
    have hv : Y ∅ univ = 0 := by
      by_contra hk
      obtain ⟨c,hc,_⟩ := h.present _ _ hk
      simp [masks] at hc
    rw [sum_empty,hv]
    linarith only [a.min_level]
  by_cases f : j.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp f
    rw [sum_singleton,h.sym {i} univ]
    linarith only [a.leaf i,mul_le_mul_of_nonneg_right (min_le_right 2 (-Y {i} {i})) (a.nn i)]
  have lt := card_lt_card (ssubset_univ_iff.mpr e)
  rw [card_univ,Fintype.card_fin] at lt
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr l)
  exact a.other (by omega) (by omega) (h.entry _ _) (fun _ _ => h.entry _ _)
    (fun i hi => (incident h _ i hi).1) (fun i hi => (incident h _ i hi).2)

end
end ErdosFaudreeOrdmanRectangle.Four
