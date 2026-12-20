import Conjectures.ErdosFaudreeOrdmanFourTables
import Conjectures.ErdosFaudreeOrdmanFourChoice
import Conjectures.ErdosFaudreeOrdmanStarBound

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

open Packing Allocation
variable {x : Face → ℝ} {Y : Face → Face → ℝ}

def vector (t k : ℕ) (f : Face → ℕ) (i : Face) (c : Fin 12) :=
  (cell t k (f i) c.val : ℝ)/10000

theorem vector_gram (t k : ℕ) (f : Face → ℕ) (i j : Face) :
    gram (vector t k f) i j = (dot t k (f i) (f j):ℝ)/100000000 := by
  rw [gram,dot,← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun c _ => ?_
  unfold vector
  ring

theorem vector_coords {t k : ℕ} (ht : t < 6) (hk : k ∈ range 4) {f : Face → ℕ}
    (hf : ∀ i, f i ∈ range 16)
    (adj : ∀ i j, f i &&& f j ≠ 0 ↔ meet (masks 4) i j) :
    Coordinates (masks 4) (vector t k f) := by
  have e (i j) := checked t ht k hk _ (hf i) _ (hf j)
  have nn (i c) : 0 ≤ vector t k f i c := by unfold vector; positivity
  refine ⟨nn,?_,?_⟩
  · intro i j c hi hj
    apply (adj _ _).mp
    intro no
    have eq := vector_gram t k f i j
    rw [(e i j).1 no,Nat.cast_zero,zero_div] at eq
    exact (ne_of_gt ((mul_pos hi hj).trans_le
      (single_le_sum (fun c _ => mul_nonneg (nn i c) (nn j c)) (mem_univ c)))) eq
  intro i
  have hi : (dot t k (f i) (f i) : ℝ) ≤ 100000000 := by exact_mod_cast (e i i).2.1 rfl
  rw [vector_gram]
  linarith

theorem hits_low (h : Dual (masks 4) Y) {i j : Face} {a b : ℕ}
    (w : ¬ High x Y a b) (hi : 0 < x i) (hj : 0 < x j)
    (hit : hits a b (code i) (code j)) : Y i j ≤ 527/1000 := by
  by_contra! gt
  apply w
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [High,read_code] using And.intro hi (And.intro hj gt.le)
  simpa only [High,read_code,h.sym j i] using And.intro hj (And.intro hi gt.le)

theorem vectors (h : Dual (masks 4) Y) (ns : ¬ Star x Y) (nq : ¬ Square x Y) :
    ∃ v : Face → Fin 12 → ℝ, Coordinates (masks 4) v ∧
    ∀ i j, 0 < x i → 0 < x j → meet (masks 4) i j →
      4580/10000 ≤ gram v i j ∧ (527/1000 < Y i j → 5123/10000 ≤ gram v i j) := by
  obtain ⟨w,hw⟩ : ∃ c : Fin 4, ¬ High x Y 15 (arm c.val) := by
    by_contra! all
    simp only [High,read_arm,read_top] at all
    exact ns ⟨(all 0).1,fun c => (all c).2⟩
  unfold Square at nq
  push Not at nq
  obtain ⟨p,hp,pw⟩ := nq 0 (by decide)
  obtain ⟨q,hq,qw⟩ := nq 1 (by decide)
  obtain ⟨r,hr,rw'⟩ := nq 2 (by decide)
  obtain ⟨t,ht,k,hk,f,hf,adj,disc⟩ := choose w.val p q r w.isLt hp hq hr
  refine ⟨vector t k f,vector_coords ht hk hf adj,?_⟩
  intro i j hi hj hm
  have g := (checked t ht k hk _ (hf i) _ (hf j)).2.2 ((adj i j).mpr hm)
  rw [vector_gram]
  constructor
  · have le : 45800000 ≤ (dot t k (f i) (f j) : ℝ) := by exact_mod_cast g.1
    linarith
  intro gt
  have no : ¬ discount t k (f i) (f j) := by
    intro yes
    apply gt.not_ge
    rcases disc i j yes with a|a|a|a
    · exact hits_low h hw hi hj a
    · exact hits_low h pw hi hj a
    · exact hits_low h qw hi hj a
    exact hits_low h rw' hi hj a
  have le : 51230000 ≤ (dot t k (f i) (f j) : ℝ) := by exact_mod_cast g.2 no
  linarith

end
end ErdosFaudreeOrdmanRectangle.Four
