import Conjectures.ErdosFaudreeOrdmanFiveWeights

/-! Bounds on a pair of neighbors, using one and two center copies
for the negative score and the rounded coordinates for the coefficient. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing
noncomputable section

variable {Y : Face → Face → ℝ} {i j k : Face} {c : Label}

theorem off (h : Dual (masks 5) Y) (hm : meet (masks 5) j k)
    (pj : 0 < Y i j) (pk : 0 < Y i k) :
    max (Y i j + Y i k - 1) (2*Y i j + 2*Y i k - 1 - penalty Y i) ≤ negative Y j k := by
  have ij := h.present i j pj.ne'
  have ik := h.present i k pk.ne'
  have ji : meet (masks 5) j i := by obtain ⟨u,l,r⟩ := ij; exact ⟨u,r,l⟩
  have ki : meet (masks 5) k i := by obtain ⟨u,l,r⟩ := ik; exact ⟨u,r,l⟩
  have kj : meet (masks 5) k j := by obtain ⟨u,l,r⟩ := hm; exact ⟨u,r,l⟩
  have ii : meet (masks 5) i i := by obtain ⟨u,l,_⟩ := ij; exact ⟨u,l,l⟩
  have three := h.profile (Fin 3) ![i,j,k] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | assumption | exact (hab rfl).elim)
  have four := h.profile (Fin 4) ![i,i,j,k] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | assumption | exact (hab rfl).elim)
  simp [Fin.sum_univ_succ,h.sym j i,h.sym k i,h.sym k j] at three four
  have nn : -Y j k ≤ negative Y j k := le_max_right _ _
  have one : Y i j + Y i k - 1 ≤ negative Y j k := by linarith
  refine max_le one ?_
  rw [penalty]
  rcases min_choice 2 (negative Y i i) with a|a
  · rw [a]
    linarith [h.entry i j,h.entry i k]
  rw [a]
  linarith only [four,nn,show -Y i i ≤ negative Y i i from le_max_right _ _]

def floorNum (b d : ℕ) : ℕ :=
  if b = 2 ∧ d = 2 then 2050 else if b+d = 5 then 1530 else 1930

def factor (b d : ℕ) : ℝ := (floorNum b d : ℝ)/1000

theorem factor_sym (b d : ℕ) : factor b d = factor d b := by
  simp only [factor,floorNum,and_comm,add_comm]

theorem factor_min (b d : ℕ) : 153/100 ≤ factor b d := by
  unfold factor floorNum
  split_ifs <;> norm_num

private theorem floors :
    ∀ a ∈ range 5, ∀ b ∈ range 5, ∀ d ∈ range 5, (2 ≤ a ∧ 2 ≤ b ∧ 1 ≤ d ∧
      d ≤ a ∧ d ≤ b ∧ a+b ≤ 5+d ∧ (d ≠ a ∨ d ≠ b)) →
      prod a b d ≤ 10^12 ∧
      floorNum a b ^ 2 * unused a * unused b * 10^12 ≤
        (10^12 - prod a b d)^2 := by
  decide +kernel

private theorem squared {a b d : ℕ} (ha : 2 ≤ a) (la : a < 5) (hb : 2 ≤ b) (lb : b < 5)
    (hd : 1 ≤ d) (da : d ≤ a) (db : d ≤ b) (hu : a+b ≤ 5+d)
    (ne : d ≠ a ∨ d ≠ b) :
    factor a b ^ 2 * ((unused a : ℝ)/1000) * ((unused b : ℝ)/1000) ≤
      (1-(prod a b d : ℝ)/10^12)^2 ∧ (prod a b d : ℝ)/10^12 ≤ 1 := by
  obtain ⟨hl,hs⟩ := floors a (mem_range.mpr la) b (mem_range.mpr lb) d
    (mem_range.mpr (by omega)) ⟨ha,hb,hd,da,db,hu,ne⟩
  change prod a b d ≤ 10^12 at hl
  have lr : (prod a b d : ℝ) ≤ 10^12 := by exact_mod_cast hl
  have hr : (floorNum a b : ℝ)^2 * unused a * unused b * 10^12 ≤
      (((10^12 - prod a b d : ℕ) : ℝ))^2 := by exact_mod_cast hs
  rw [Nat.cast_sub hl] at hr
  push_cast at hr
  unfold factor
  constructor <;> linarith only [hr,lr]

theorem pair_geometry (u : Fin 5 → ℝ) (hj : j ∈ cluster i c) (hk : k ∈ cluster i c)
    (ne : j ≠ k) :
    factor j.card k.card * (Real.sqrt (room j) * Real.sqrt (room k)) ≤
      1 - gram (vector u) j k := by
  have sj := (edge_sizes (mem_cluster.mp hj).1).2
  have sk := (edge_sizes (mem_cluster.mp hk).1).2
  have lj : j.card < 5 := by omega
  have lk : k.card < 5 := by omega
  obtain ⟨a,aj,ak⟩ := cluster_clique hj hk
  have hd : 1 ≤ (j ∩ k).card :=
    card_pos.mpr ⟨a,mem_inter.mpr ⟨(mem_filter.mp aj).2,(mem_filter.mp ak).2⟩⟩
  have dn : (j ∩ k).card ≠ j.card ∨ (j ∩ k).card ≠ k.card := by
    by_contra! eq
    exact ne ((eq_of_subset_of_card_le inter_subset_left eq.1.ge).symm.trans
      (eq_of_subset_of_card_le inter_subset_right eq.2.ge))
  have overlap : j.card+k.card ≤ 5+(j ∩ k).card := by
    have hu : (j ∪ k).card ≤ 5 := by simpa using card_le_univ (j ∪ k)
    have he := card_inter_add_card_union j k
    omega
  obtain ⟨sq,le⟩ := squared (by omega) lj (by omega) lk hd (card_le_card inter_subset_left)
    (card_le_card inter_subset_right) overlap dn
  rw [gram_regular (by rintro rfl; simp at lj) (by rintro rfl; simp at lk)]
  apply le_of_sq_le_sq _ (sub_nonneg.mpr le)
  rw [mul_pow,mul_pow,Real.sq_sqrt (room_nn _),Real.sq_sqrt (room_nn _),← mul_assoc]
  exact sq

end
end ErdosFaudreeOrdmanRectangle.Five
