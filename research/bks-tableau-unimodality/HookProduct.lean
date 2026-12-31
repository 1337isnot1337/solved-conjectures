import HookRecurrence
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Stanley's major-index formula in hook lengths

The hook lengths of a row, together with the differences to the
later heights in the Vandermonde, fill an interval without repetition.
This converts the determinant identity to the full hook product.
-/

noncomputable section
namespace HookAudit.Formula
open Polynomial Finset Sporadic Rows Cells

variable {r : ℕ} {a : Shape} {i j : Fin r}

def hook (a : Shape) (i : Fin r) (b : ℕ) :=
  width a i.val - b + ((Ioi i).filter fun j => b < width a j.val).card

def row (a : Shape) (i : Fin r) :=
  (List.range (width a i.val)).map (hook a i)

def hooks (a : Shape) := (List.finRange a.length).flatMap (row a)

def numbers (n : ℕ) := (List.range n).map (· + 1)

def shift (a : Shape) :=
  ∑ i : Fin a.length, ∑ j ∈ Ioi i, width a j.val

private theorem between (i : Fin r) {b : ℕ} (hb : b < width a i.val) :
    hook a i b ∈ Ioc 0 (heights a i) := by
  have bound := card_filter_le (Ioi i) fun j => b < width a j.val
  rw [Fin.card_Ioi] at bound
  rw [mem_Ioc,hook,heights,Fin.val_rev]
  omega

private theorem hook_inj (i : Fin r) :
    Set.InjOn (hook a i) ↑(range (width a i.val)) := by
  have dec {b c : ℕ} (lt : b < c) (h : c < width a i.val) : hook a i c < hook a i b := by
    have sub : ((Ioi i).filter fun j => c < width a j.val) ⊆
        ((Ioi i).filter fun j => b < width a j.val) :=
      fun _ hg => mem_filter.mpr ⟨(mem_filter.mp hg).1,lt.trans (mem_filter.mp hg).2⟩
    have := card_le_card sub
    unfold hook
    omega
  intro b hb c hc e
  rcases lt_trichotomy b c with lt | eq | gt
  · exact ((dec lt (mem_range.mp hc)).ne e.symm).elim
  · exact eq
  · exact ((dec gt (mem_range.mp hb)).ne e).elim

private theorem desc (ha : Antitone (width a)) (ij : i < j) : heights a j < heights a i := by
  have lt : i.val < j.val := ij
  have := ha lt.le
  simp only [heights,Fin.val_rev]
  omega

private def gap (a : Shape) (i j : Fin r) := heights a i - heights a j

private theorem gap_inj (ha : Antitone (width a)) (i : Fin r) :
    Set.InjOn (gap a i) ↑(Ioi i) := by
  intro j hj k hk e
  have l := desc ha (mem_Ioi.mp hj)
  have m := desc ha (mem_Ioi.mp hk)
  unfold gap at e
  rcases lt_trichotomy j k with lt | eq | gt
  · have := desc ha lt
    omega
  · exact eq
  · have := desc ha gt
    omega

private theorem miss (ha : Antitone (width a)) (ij : i < j)
    (b : ℕ) (hb : b < width a i.val) : hook a i b ≠ gap a i j := by
  have lt : i.val < j.val := ij
  have hw := ha lt.le
  let L := (Ioi i).filter fun x => b < width a x.val
  have aux : hook a i b = width a i.val - b + L.card := rfl
  rw [aux,gap,heights,heights,Fin.val_rev,Fin.val_rev]
  by_cases low : b < width a j.val
  · have h : Ioc i j ⊆ L := by
      intro k hk
      obtain ⟨g,e⟩ := mem_Ioc.mp hk
      exact mem_filter.mpr ⟨mem_Ioi.mpr g,low.trans_le (ha e)⟩
    have := card_le_card h
    rw [Fin.card_Ioc] at this
    omega
  · have h : L ⊆ Ioo i j := by
      intro k hk
      obtain ⟨g,e⟩ := mem_filter.mp hk
      refine mem_Ioo.mpr ⟨mem_Ioi.mp g,?_⟩
      by_contra! le
      exact low (e.trans_le (ha le))
    have := card_le_card h
    rw [Fin.card_Ioo] at this
    omega

private theorem cover (ha : Antitone (width a)) (i : Fin r) :
    let A := (range (width a i.val)).image (hook a i)
    let B := (Ioi i).image (gap a i)
    Disjoint A B ∧ A ∪ B = Ioc 0 (heights a i) := by
  intro A B
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,e⟩ := mem_image.mp hz
    exact miss ha (mem_Ioi.mp hj) b (mem_range.mp hb) e.symm
  refine ⟨dis,eq_of_subset_of_card_le (union_subset ?_ ?_) ?_⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact between i (mem_range.mp hb)
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (desc ha (mem_Ioi.mp hj)),Nat.sub_le _ _⟩
  · rw [card_union_of_disjoint dis, Nat.card_Ioc]
    unfold A B
    rw [card_image_of_injOn (hook_inj i),card_image_of_injOn (gap_inj ha i),card_range,
      Fin.card_Ioi,heights,Fin.val_rev]
    omega

private theorem blocks_append (l t : List ℕ) : blocks (l ++ t) = blocks l * blocks t := by
  induction l with
  | nil => simp [blocks]
  | cons a l ih =>
    rw [List.cons_append,blocks,ih,blocks]
    ring

private theorem blocks_range (n : ℕ) (f : ℕ → ℕ) :
    blocks ((List.range n).map f) = ∏ i ∈ range n, z (f i) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [List.range_succ,List.map_append,blocks_append,ih,prod_range_succ]
    simp [blocks]

theorem numbers_product (n : ℕ) : blocks (numbers n) = poch n := blocks_range _ _

private theorem row_product (ha : Antitone (width a)) (i : Fin r) :
    blocks (row a i) * (∏ j ∈ Ioi i, z (gap a i j)) = poch (heights a i) := by
  obtain ⟨dis,all⟩ := cover ha i
  have on_range (n : ℕ) : ∏ i ∈ Ioc 0 n, z i = poch n := by
    symm
    unfold poch
    apply prod_bij (fun k _ => k+1)
    · intro k h
      exact mem_Ioc.mpr ⟨Nat.succ_pos k, mem_range.mp h⟩
    · intro k _ m _ eq
      exact Nat.succ.inj eq
    · intro k h
      obtain ⟨p,b⟩ := mem_Ioc.mp h
      exact ⟨k-1,mem_range.mpr (by omega), Nat.sub_add_cancel p⟩
    · intros
      rfl
  rw [row,blocks_range,← on_range, ← all,prod_union dis,
    prod_image (hook_inj i),prod_image (gap_inj ha i)]

private def gaps (x : Fin r → ℕ) :=
  ∏ i, ∏ j ∈ Ioi i, z (x i - x j)

private theorem hooks_product (ha : Antitone (width a)) :
    blocks (hooks a) * gaps (heights a : Fin a.length → ℕ) =
      bottom (heights a : Fin a.length → ℕ) := by
  have flat_rows (l : List (Fin a.length)) :
      blocks (l.flatMap (row a)) = (l.map fun i => blocks (row a i)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,blocks_append,ih,List.map_cons,List.prod_cons]
  rw [hooks,flat_rows,← Fin.prod_univ_def,gaps,← prod_mul_distrib,bottom]
  exact prod_congr rfl (fun i _ => row_product ha i)

theorem hooks_pos (a : Shape) : ∀ h ∈ hooks a, 0 < h := by
  intro h he
  obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact (mem_Ioc.mp (between i (a := a) (List.mem_range.mp hb))).1

theorem hooks_length (a : Shape) : (hooks a).length = a.sum := by
  have n (l : List (Fin a.length)) :
      (l.flatMap (row a)).length = (l.map fun i => width a i.val).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [row]
  rw [hooks,n,← Fin.sum_univ_def,← Fin.sum_univ_getElem a]
  refine sum_congr rfl fun i _ => ?_
  simp [width,i.isLt]

theorem numbers_pos (n : ℕ) : ∀ h ∈ numbers n, 0 < h := by
  intro h hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact Nat.succ_pos i

def offset (x : Fin r → ℕ) := ∑ i, ∑ j ∈ Ioi i, x j

private theorem vandermonde (x : Fin r → ℕ) (dec : StrictAnti x) :
    (track x 0).det = q^(offset x) * gaps x := by
  rw [at_zero,Matrix.det_vandermonde,offset,gaps, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_congr rfl fun j h => ?_
  have le := (dec (mem_Ioi.mp h)).le
  rw [z,mul_sub,mul_one,← pow_add,Nat.add_sub_of_le le]

private theorem vanish_ne_zero (x : Fin r → ℕ) (dec : StrictAnti x) : gaps x ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j h => ?_
  exact z_ne (Nat.sub_pos_of_lt (dec (mem_Ioi.mp h)))

private theorem flat_dec (r : ℕ) : StrictAnti (flat r) := by
  intro i j ij
  have lt : i.val < j.val := ij
  simp only [flat,Fin.val_rev]
  omega

private theorem flat_gap (r : ℕ) : gaps (flat r) = bottom (flat r) := by
  have e : (heights [] : Fin r → ℕ) = flat r := by
    funext i
    simp [heights,width,flat]
  have h : Antitone (width []) := by intro i j _; simp [width]
  rw [← e,gaps,bottom]
  refine prod_congr rfl fun i _ => ?_
  simpa only [row,width,List.getElem?_nil,Option.getD_none,List.range_zero,List.map_nil,
    blocks,one_mul,gap] using (row_product h i)

/-- Stanley's formula before removing the monomial. The left side
uses the lengths computed directly by counting lower cells. -/
theorem product_formula (ha : Antitone (width a)) :
    blocks (hooks a) * g a.sum a 0 = q^(shift a) * blocks (numbers a.sum) := by
  let x : Fin a.length → ℕ := heights a
  have hdec : StrictAnti x := fun _ _ h => desc ha h
  have off : offset x = shift a + offset (flat a.length) := by
    simp only [offset,x,heights,flat,shift,sum_add_distrib]
  have h := determinant a rfl ha
  rw [vandermonde _ (flat_dec _),← flat_gap, ← hooks_product ha,
      vandermonde x hdec,off,pow_add,← numbers_product] at h
  have nz : gaps x * (q^(offset (flat a.length)) * gaps (flat a.length)) ≠ 0 :=
    mul_ne_zero (vanish_ne_zero x hdec)
      (mul_ne_zero (pow_ne_zero _ (show q ≠ 0 from X_ne_zero))
        (vanish_ne_zero _ (flat_dec _)))
  apply mul_right_cancel₀ nz
  calc
    _ = g a.sum a 0 * (blocks (hooks a) * gaps x) *
          (q^(offset (flat a.length)) * gaps (flat a.length)) := by ring
    _ = _ := h.trans (by ring)

theorem generating (a : Shape) : (g a.sum a 0).coeff = coefficients a := by
  funext i
  unfold coefficients indices
  rw [← countPoly,List.map_map]
  rfl

/-- Vanishing below the shift, and the normalized product formula. -/
theorem normalized (ha : Antitone (width a)) :
    (∀ i < shift a, coefficients a i = 0) ∧
      factors (hooks a) (shifted a (shift a)) = factors (numbers a.sum) start := by
  have eq := congrArg (fun r : R => (r.coeff : Seq)) (product_formula ha)
  rw [liftFactors,generating,q] at eq
  have h : ∀ i < shift a, factors (hooks a) (coefficients a) i = 0 := by
    intro i hi
    rw [eq,coeff_X_pow_mul',ite_eq_right (by omega)]
  obtain ⟨before,e⟩ := slice _ _ (shift a) (hooks_pos a) h
  refine ⟨before,?_⟩
  unfold shifted
  rw [e,eq]
  have init : (1 : R).coeff = start := by
    funext i
    simp [coeff_one,start]
  rw [← init,← liftFactors,mul_one]
  exact funext fun i => coeff_X_pow_mul _ _ _


/-- For a tail with as many rows as cells (allowing empty rows), these
are the uncancelled numerator degrees from the new first row. -/
def numer (L : ℕ) (t : Shape) :=
  (List.finRange t.length).map fun i => L + (i.val + 1) - width t i.val

private theorem heights_succ (L : ℕ) (t : Shape) (i : Fin t.length) :
    heights (L :: t) i.succ = heights t i := by
  simp only [heights,width,Fin.val_rev,Fin.val_succ,List.getElem?_cons_succ]
  omega

theorem first_row (L : ℕ) (t : Shape) (p : (L :: t).Pairwise (· ≥ ·))
    (size : t.sum = t.length) :
    blocks (hooks (L :: t)) * blocks (numer L t) =
      blocks (numbers (L :: t).sum) * blocks (hooks t) := by
  have ht := decreasing (List.pairwise_cons.mp p).2
  let x : Fin t.length → ℕ := heights t
  let y : Fin (t.length+1) → ℕ := heights (L::t)
  have step (i : Fin t.length) : y i.succ = x i := heights_succ L t i
  have first : y 0 = L+t.length := by simp [y,heights,width]
  have prod1 : bottom y = blocks (numbers (L::t).sum) * bottom x := by
    rw [numbers_product,List.sum_cons,size,bottom,Fin.prod_univ_succ,first]
    simp only [step,bottom]
  have prod2 : gaps y = blocks (numer L t) * gaps x := by
    have aux (l : List (Fin t.length)) :
        blocks (l.map fun i => L + (i.val+1) - width t i.val) =
        (l.map fun i => z (L + (i.val+1) - width t i.val)).prod := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.map_cons,blocks,ih,List.map_cons,List.prod_cons,mul_comm]
    rw [gaps,Fin.prod_univ_succ,Fin.prod_Ioi_zero,numer,aux,← Fin.prod_univ_def,gaps]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun i _ => ?_
      rw [first,step]
      congr 1
      simp only [x,heights,Fin.val_rev]
      omega
    · refine prod_congr rfl fun i _ => ?_
      rw [Fin.prod_Ioi_succ]
      simp only [step]
  have h := hooks_product (decreasing p)
  change blocks (hooks (L :: t)) * gaps y = bottom y at h
  rw [prod1,prod2,← hooks_product ht] at h
  apply mul_right_cancel₀ (vanish_ne_zero x (fun _ _ hij => desc ht hij))
  rw [mul_assoc,mul_assoc (blocks (numbers _))]
  exact h

end HookAudit.Formula
