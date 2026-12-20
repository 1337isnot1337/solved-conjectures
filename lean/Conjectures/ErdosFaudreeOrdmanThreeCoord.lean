import Conjectures.ErdosFaudreeOrdmanThreePair
import Conjectures.ErdosFaudreeOrdmanMasks
import Conjectures.ErdosFaudreeOrdmanPacking

/-! Three coordinates for labels and one shared by the doubletons
and the full mask. The singleton on a label is distinguished. -/

namespace ErdosFaudreeOrdmanRectangle.Three
open Finset Matching
noncomputable section

open Lift Packing

abbrev Mask := Finset (Fin 3)

def a (n : ℕ) : ℝ := if n = 1 then 1 else if n = 2 then 585/1000 else 4/7
def b (n : ℕ) : ℝ := if n = 2 then 56/100 else if n = 3 then 1/7 else 0
def point (n : ℕ) : ℝ := if n = 1 then 1 else 0

def label (i : Mask) (c : Fin 3) := if c ∈ i then a i.card else 0
def extra (i : Mask) := b i.card

def inner (r s d : ℕ) : ℝ := d * a r * a s

def edgeTerm (Y : Mask → Mask → ℝ) (i j : Mask) :=
  (point i.card + point j.card) * excess Y i j

def surcharge (Y : Mask → Mask → ℝ) (i j : Mask) :=
  max 0 (Y i j - 5858/10000)

def localScore (Y : Mask → Mask → ℝ) (i j : Mask) :=
  Y i j + 3/8 * edgeTerm Y i j + 1/32 * surcharge Y i j

def allScore (Y : Mask → Mask → ℝ) (i j : Mask) :=
  localScore Y i j * gram label i j + (Y i j + surcharge Y i j) * (extra i * extra j)

theorem label_nn (i : Mask) (c : Fin 3) : 0 ≤ label i c := by
  unfold label a
  split_ifs <;> norm_num

theorem extra_nn (i : Mask) : 0 ≤ extra i := by unfold extra b; split_ifs <;> norm_num

theorem gram_eq (i j : Mask) : gram label i j = inner i.card j.card (i ∩ j).card := by
  have eq (x : Fin 3) : label i x * label j x =
      if x ∈ i ∩ j then a i.card * a j.card else 0 := by
    by_cases hi : x ∈ i <;> by_cases hj : x ∈ j <;> simp [label,hi,hj]
  simp only [gram,eq,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,inner,mul_assoc]

theorem label_on {x : Mask → ℝ} (hx : ∀ i, 0 ≤ x i) (c : Fin 3) :
    On (masks 3 c) (fun i => x i*label i c) := by
  refine ⟨fun i => mul_nonneg (hx i) (label_nn _ _),?_⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  simp [label,hn] at hi

theorem extra_clique (i j : Mask) (hi : 0 < extra i) (hj : 0 < extra j) :
    meet (masks 3) i j := by
  have big (u : Mask) (hu : 0 < extra u) : 2 ≤ u.card := by
    unfold extra b at hu
    split_ifs at hu <;> first | omega | linarith
  have iu : (i ∪ j).card ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have p : 0 < (i ∩ j).card := by
    have hx := big i hi
    have hy := big j hj
    have := card_inter_add_card_union i j
    omega
  obtain ⟨c,hc⟩ := card_pos.mp p
  exact ⟨c,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hc).1⟩,
    mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hc).2⟩⟩

variable {Y : Mask → Mask → ℝ}

private theorem point_edge (c : Fin 3) (i j : Mask) (hi : c ∈ i) :
    edge Y {c} i j = point i.card * excess Y i j := by
  have iff : i = {c} ↔ i.card = 1 := by
    refine ⟨fun e => by simp [e],fun e => ?_⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simp [e])).symm
  simp only [edge,point,iff,ite_mul,one_mul,zero_mul]

theorem added (h : Dual (masks 3) Y) (c : Fin 3) {u : Mask → ℝ} (hu : On (masks 3 c) u) :
    bilinear u (edgeTerm Y) u = bilinear u (addition Y {c}) u := by
  simp only [bilinear,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases (hu.nn i).eq_or_lt with hi|hi
  · simp [← hi]
  rcases (hu.nn j).eq_or_lt with hj|hj
  · simp [← hj]
  have mi := (mem_filter.mp (hu.mem i hi)).2
  have mj := (mem_filter.mp (hu.mem j hj)).2
  rw [edgeTerm,addition,point_edge c i j mi,point_edge c j i mj]
  simp only [excess,h.sym j i,add_mul]

end
end ErdosFaudreeOrdmanRectangle.Three
