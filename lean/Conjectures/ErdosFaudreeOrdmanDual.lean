import Conjectures.ErdosFaudreeOrdmanAverage
import Conjectures.ErdosFaudreeOrdmanCap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Feasible limiting dual arrays. A profile is a list of positions
labelled by types, with repetitions allowed. Summing over ordered pairs
of distinct positions doubles the usual profile score. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] [Fintype C] {S : C → Finset I} {Y : I → I → ℝ}

def meet (S : C → Finset I) (i j : I) := ∃ c, i ∈ S c ∧ j ∈ S c

def negative (Y : I → I → ℝ) (i j : I) := max 0 (-Y i j)

def excess (Y : I → I → ℝ) (i j : I) := max 0 (2*Y i j-1)

def cut (Y : I → I → ℝ) (i j : I) := min 1 (2 * max 0 (Y i j))

structure Dual (S : C → Finset I) (Y : I → I → ℝ) : Prop where
  sym : ∀ i j, Y i j = Y j i
  present : ∀ i j, Y i j ≠ 0 → meet S i j
  profile : ∀ (V : Type) [Fintype V] (f : V → I),
    (∀ i j, i ≠ j → meet S (f i) (f j)) →
      ∑ i, ((∑ j, Y (f i) (f j)) - Y (f i) (f i)) ≤ 2

namespace Dual

omit [Fintype I] [Fintype C] in
private theorem reverse {i j : I} (h : meet S i j) : meet S j i := by
  obtain ⟨c,hi,hj⟩ := h
  exact ⟨c,hj,hi⟩

omit [Fintype I] [Fintype C] in
private theorem covered (h : Dual S Y) {i j : I} (he : 0 < excess Y i j) :
    meet S i j := by
  apply h.present
  intro hz
  simp [excess,hz] at he

omit [Fintype I] [Fintype C] in
theorem diagonal (h : Dual S Y) (i : I) : Y i i ≤ 0 := by
  by_contra! hp
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / Y i i)
  have hk' := (div_lt_iff₀ hp).mp hk
  have hh := h.profile (Fin (k+1)) (fun _ => i) (fun _ _ _ => h.present _ _ hp.ne')
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) hp.le]

omit [Fintype I] [Fintype C] in
theorem entry (h : Dual S Y) (i j : I) : Y i j ≤ 1 := by
  by_cases hz : Y i j = 0
  · simp [hz]
  have a := h.present i j hz
  have b := reverse a
  have hh := h.profile (Fin 2) ![i,j] (by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> first | exact a | exact b | exact (hrs rfl).elim)
  simp [Fin.sum_univ_succ] at hh
  linarith [h.sym i j]

omit [Fintype I] [Fintype C] in
theorem high_pair (h : Dual S Y) {i j l : I} (hij : meet S i j)
    (hi : 0 < excess Y i l) (hj : 0 < excess Y j l) :
    (excess Y i l + excess Y j l)/2 ≤ negative Y i j := by
  have il := covered h hi
  have jl := covered h hj
  have li := reverse il
  have lj := reverse jl
  have ji := reverse hij
  have hh := h.profile (Fin 3) ![i,j,l] (by
    intro r s hrs
    fin_cases r <;> fin_cases s <;>
      first | assumption | exact (hrs rfl).elim)
  simp [Fin.sum_univ_succ] at hh
  have hei : 0 < 2*Y i l - 1 := by simpa [excess] using hi
  have hej : 0 < 2*Y j l - 1 := by simpa [excess] using hj
  rw [excess,excess,max_eq_right hei.le,max_eq_right hej.le]
  exact le_trans (by linarith [h.sym l i,h.sym l j,h.sym i j] :
    (2*Y i l-1+(2*Y j l-1))/2 ≤ -Y i j) (le_max_right _ _)

omit [Fintype I] [Fintype C] in
theorem constraints (h : Dual S Y) (c : C) : Constraints (negative Y) (excess Y) (S c) := by
  refine ⟨fun l i hi j hj => h.high_pair ⟨c,hi,hj⟩,?_⟩
  intro i hi a ha j hj b hb hij hib haj hab
  have mem (r : Fin 4) : (![i,a,j,b] r) ∈ S c := by fin_cases r <;> assumption
  have hh := h.profile (Fin 4) ![i,a,j,b] (fun r s _ => ⟨c,mem r,mem s⟩)
  simp [Fin.sum_univ_succ] at hh
  have aux {r s : I} (he : 0 < excess Y r s) : excess Y r s = 2*Y r s-1 := by
    have he' : 0 < 2*Y r s - 1 := by simpa [excess] using he
    exact max_eq_right he'.le
  rw [aux hij,aux hib,aux haj,aux hab]
  have hi' : -Y i a ≤ negative Y i a := le_max_right _ _
  have hj' : -Y j b ≤ negative Y j b := le_max_right _ _
  linarith [h.sym a i,h.sym j i,h.sym b i,h.sym j a,h.sym b a,h.sym b j]


omit [Fintype I] [Fintype C] in
theorem clique_cap (h : Dual S Y) (s : Finset I)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 < cut Y i j) :
    ∑ i ∈ s, ∑ j ∈ s, cut Y i j ≤ 4 := by
  have pos {i j : I} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) : 0 < Y i j := by
    by_contra! hn
    have ht := hs i hi j hj ne
    simp [cut,max_eq_left hn] at ht
  have hh := h.profile s (fun i => i.val) (fun i j hn =>
    h.present _ _ (pos i.property j.property (fun he => hn (Subtype.ext he))).ne')
  have hu : (∑ i ∈ s, ((∑ j ∈ s, Y i j) - Y i i)) ≤ 2 := by
    have eq (i : I) : ∑ j : s, Y i j = ∑ j ∈ s, Y i j := sum_attach s _
    simp_rw [eq] at hh
    exact (sum_attach s (fun i => (∑ j ∈ s, Y i j) - Y i i)).symm.le.trans hh
  calc
    _ ≤ 2 * (∑ i ∈ s, ((∑ j ∈ s, Y i j) - Y i i)) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hd : cut Y i i = 0 := by simp [cut,max_eq_left (h.diagonal i)]
      rw [← add_sum_erase s _ hi, hd, zero_add, ← add_sum_erase s (Y i) hi,
        add_sub_cancel_left,mul_sum]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rw [cut,max_eq_right (pos hi hj hne.symm).le]
      exact min_le_right _ _
    _ ≤ _ := by linarith

omit [Fintype C] in
private theorem identity (Y : I → I → ℝ) (x : I → ℝ) :
    bilinear x (cut Y) x + bilinear x (excess Y) x =
      2*bilinear x Y x + 2*∑ i, x i * mass (negative Y) x i := by
  have eq (i j : I) : cut Y i j + excess Y i j = 2*Y i j + 2*negative Y i j := by
    unfold cut excess negative
    rcases le_total (Y i j) 0 with h|h
    · rw [max_eq_left h,max_eq_right (by linarith : 0 ≤ -Y i j),
        max_eq_left (by linarith : 2*Y i j-1 ≤ 0)]
      norm_num
    rw [max_eq_right h,max_eq_left (by linarith : -Y i j ≤ 0)]
    rcases le_total (2*Y i j) 1 with h'|h'
    · rw [min_eq_right h',max_eq_left (by linarith)]; ring
    · rw [min_eq_left h',max_eq_right (by linarith)]; ring
  simp only [bilinear,mass,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have ht := congrArg (fun z => x i * (x j * z)) (eq i j)
  linarith

omit [Fintype C] in
theorem cap (h : Dual S Y) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 ≤
      1/8 + bilinear x (excess Y) x / 4 - (∑ i, x i * mass (negative Y) x i)/2 := by
  have hc : bilinear x (cut Y) x ≤ 1/2 :=
    capped (fun _ _ => le_min zero_le_one (mul_nonneg (by norm_num) (le_max_left _ _)))
      (fun _ _ => min_le_left _ _) (fun i j => by simp only [cut,h.sym i j])
      (fun i => by simp [cut,max_eq_left (h.diagonal i)]) h.clique_cap hx sx
  linarith [identity Y x]

omit [Fintype C] in
theorem support (h : Dual S Y) {x : I → ℝ} (hx : ∀ i, 0 < x i)
    (i : I) (hi : 0 < mass (excess Y) x i) : 0 < mass (negative Y) x i := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < excess Y i j * x j := by
    by_contra! hzero
    exact hi.not_ge (sum_nonpos fun j _ => hzero j)
  have he := pos_of_mul_pos_left hj (hx j).le
  obtain ⟨c,hc,_⟩ := covered h he
  have hh := h.high_pair (show meet S i i from ⟨c,hc,hc⟩) he he
  have hp : 0 < negative Y i i := by linarith
  exact (mul_pos hp (hx i)).trans_le (single_le_sum
    (fun j _ => mul_nonneg (show 0 ≤ negative Y i j from le_max_left _ _) (hx j).le) (mem_univ i))

/-- Every limiting feasible dual has objective strictly below q/56
for a cover with q ≥ 10. -/
theorem ten_labels (h : Dual S Y) (hq : 10 ≤ Fintype.card C) {x : I → ℝ}
    (hx : ∀ i, 0 < x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 < (Fintype.card C:ℝ)/56 := by
  exact ten (N:=negative Y) (W:=excess Y) S hq (fun _ _ he => covered h he) (fun i => (hx i).le) sx
    (fun _ _ => le_max_left _ _) (fun i j => by simp only [negative,h.sym i j])
    (fun _ => le_rfl) (fun _ _ => le_max_left _ _)
    (fun i j => max_le zero_le_one (by linarith [h.entry i j]))
    (fun i j => by simp only [excess,h.sym i j]) (h.support hx)
    h.constraints (h.cap (fun i => (hx i).le) sx)

end Dual
end
end ErdosFaudreeOrdmanRectangle
