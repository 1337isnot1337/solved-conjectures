import Conjectures.ErdosFaudreeOrdmanStarData5
import Conjectures.ErdosFaudreeOrdmanFiveCost

/-! Under a stationary counterexample, the large star is impossible.
A positive remaining cost therefore belongs to one of the four
retained size pairs and is covered by its demand. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing
open scoped Classical
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {u : Fin 5 → ℝ} {i j : Face}

theorem large_excluded (h : Dual (masks 5) Y) (s : Stationary Y x) (a : Large Y x) :
    bilinear x Y x ≤ 5/28 := by
  have b := Star.certified (B:=box) (g:=dot) h s (a.inputs h) a.1 (fun i => (a.2.1 i).1)
    star_data (fun i j _ _ _ => dot_le i j) five_certificates (by decide) (by decide) (by decide)
  exact b.trans_eq (by norm_num [Star.Box.target,box])

theorem stationary_entries (h : Dual (masks 5) Y) (s : Stationary Y x)
    (ht : 5/28 < bilinear x Y x) : ∃ u, Entries Y x u :=
  entries h (fun a => ht.not_ge (large_excluded h s a))

def demand (Y : Face → Face → ℝ) (i j : Face) :=
  (kind i.card j.card).demand (Y i j)

def priceAt (i j : Face) := (price i.card j.card : ℝ)/10

def edge (i j : Face) := kept i.card j.card (i ∩ j).card

def requested (Y : Face → Face → ℝ) (i j : Face) :=
  edge i j ∧ 0 < Y i j ∧ 0 < demand Y i j

def need (x : Face → ℝ) (Y : Face → Face → ℝ) (u : Fin 5 → ℝ) (i j : Face) :=
  if 0 < x i ∧ 0 < x j then
    charge (max 0 (Y i j)) (gram (vector u) i j) - target (max 0 (Y i j))
  else 0

theorem priceAt_nn (i j : Face) : 0 ≤ priceAt i j := by unfold priceAt; positivity

theorem edge_sym (he : edge i j) : edge j i := by
  unfold edge kept at *
  rw [inter_comm,min_comm,max_comm]
  tauto

theorem edge_ne (he : edge i j) : i ≠ j := by
  rintro rfl
  unfold edge kept at he
  rw [inter_self,min_self,max_self] at he
  omega

theorem requested_sym (h : Dual (masks 5) Y) (he : requested Y i j) :
    requested Y j i := by
  refine ⟨edge_sym he.1,(h.sym i j) ▸ he.2.1,?_⟩
  rw [demand,kind_swap,h.sym j i]
  exact he.2.2

theorem need_sym (h : Dual (masks 5) Y) (x : Face → ℝ) (u : Fin 5 → ℝ) (i j : Face) :
    need x Y u i j = need x Y u j i := by
  have eq : gram (vector u) i j = gram (vector u) j i := sum_congr rfl fun _ _ => mul_comm _ _
  simp only [need,eq,and_comm,h.sym i j]

private theorem regular (a : Entries Y x u) (h : Dual (masks 5) Y)
    (hn : 0 < need x Y u i j) : 0 < Y i j ∧ i ≠ univ := by
  rw [need] at hn
  split at hn
  · next hx =>
      have hp : 0 < Y i j := by
        by_contra! he
        simp [max_eq_left he,charge,slope_zero,target] at hn
      refine ⟨hp,?_⟩
      intro hi
      subst i
      have hj : j ≠ univ := by rintro rfl; exact hp.not_ge (h.diagonal _)
      rw [max_eq_right hp.le] at hn
      exact (a.arm h hj hx.1 hx.2 hp).not_gt (sub_pos.mp hn)
  exact (lt_irrefl _ hn).elim

theorem need_bound (a : Entries Y x u) (h : Dual (masks 5) Y)
    (hn : 0 < need x Y u i j) :
    requested Y i j ∧ need x Y u i j ^ 2 ≤
      demand Y i j ^ 2 * (room i * room j * priceAt i j * priceAt j i) := by
  obtain ⟨hp,hi⟩ := regular a h hn
  have hj := (regular a h (show 0 < need x Y u j i by rw [need_sym h x u j i]; exact hn)).2
  have ne : i ≠ j := by rintro rfl; exact hp.not_ge (h.diagonal _)
  obtain ⟨c,ci,cj⟩ := h.present _ _ hp.ne'
  have hd : 1 ≤ (i ∩ j).card :=
    card_pos.mpr ⟨c,mem_inter.mpr ⟨(mem_filter.mp ci).2,(mem_filter.mp cj).2⟩⟩
  have dn : (i ∩ j).card ≠ i.card ∨ (i ∩ j).card ≠ j.card := by
    by_contra! eq
    exact ne ((eq_of_subset_of_card_le inter_subset_left eq.1.ge).symm.trans
      (eq_of_subset_of_card_le inter_subset_right eq.2.ge))
  have overlap : i.card+j.card ≤ 5+(i ∩ j).card := by
    have hu : (i ∪ j).card ≤ 5 := by simpa using card_le_univ (i ∪ j)
    have he := card_inter_add_card_union i j
    omega
  have val : need x Y u i j =
      charge (Y i j) ((prod i.card j.card (i ∩ j).card:ℝ)/10^12) - target (Y i j) := by
    unfold need at *
    split at hn
    · rw [ite_eq_left (by assumption),max_eq_right hp.le,gram_regular hi hj]
    exact (lt_irrefl _ hn).elim
  rcases classify (proper hi) (proper hj) hd (card_le_card inter_subset_left)
    (card_le_card inter_subset_right) overlap dn with good|⟨keep,hg,hd⟩
  · rw [val] at hn
    exact ((direct good hp.le (h.entry _ _)).not_gt (sub_pos.mp hn)).elim
  have pay := (kind i.card j.card).cover hp.le (h.entry i j) hg
  rw [← val] at pay
  have req : requested Y i j :=
    ⟨keep,hp,pos_of_mul_pos_left (hn.trans_le pay) (by positivity)⟩
  refine ⟨req,(pow_le_pow_left₀ hn.le pay 2).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

end
end ErdosFaudreeOrdmanRectangle.Five
