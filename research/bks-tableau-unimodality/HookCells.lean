import HookRows
import Mathlib.Data.Set.Card

/-!
# From row words to increasing fillings

List the cells of a tableau in decreasing order of their entries.
The pairwise condition makes this an increasing filling in the product
order. It also rules out repetitions. Prove the corner rule and its
converse for this definition, then count the fibres of the major index.
-/

namespace HookAudit.Cells
open Sporadic

abbrev Cell := ℕ × ℕ

def width (a : Shape) (i : ℕ) := a[i]?.getD 0

def diagram (a : Shape) : Set Cell := {x | x.2 < width a x.1}

def Standard (D : Set Cell) (l : List Cell) :=
  (∀ x, x ∈ l ↔ x ∈ D) ∧ l.Pairwise fun x y => ¬ x ≤ y

def major (l : List Cell) := maj 0 (l.map Prod.fst)

noncomputable def distribution (D : Set Cell) : Seq :=
  fun i => ({l | Standard D l ∧ major l = i} : Set (List Cell)).ncard

def transposed (D : Set Cell) : Set Cell := {x | x.swap ∈ D}

def remove (a : Shape) (i : ℕ) := a.modify i (· - 1)

def corner (a : Shape) (i : ℕ) := width a (i+1) < width a i

theorem decreasing {a : Shape} (p : a.Pairwise (· ≥ ·)) : Antitone (width a) := by
  intro i j hij
  rcases hij.eq_or_lt with he | lt
  · rw [he]
  by_cases hj : j < a.length
  · have hi := lt_trans lt hj
    simpa [width, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
      List.pairwise_iff_getElem.mp p i j hi hj lt
  · simp [width, List.getElem?_eq_none (by omega : a.length ≤ j)]

variable {a : Shape} {i : ℕ}

theorem width_le (a : Shape) (i : ℕ) : width a i ≤ a.sum := by
  induction a generalizing i with
  | nil => simp [width]
  | cons x l ih =>
    cases i with
    | zero => simp [width]
    | succ j =>
      rw [List.sum_cons]
      change width l j ≤ x + l.sum
      exact (ih j).trans (Nat.le_add_left _ _)

theorem valid (h : corner a i) : i < a.length := by
  by_contra! le
  simp [corner, width, List.getElem?_eq_none le] at h

theorem width_remove (a : Shape) (i j : ℕ) :
    width (remove a i) j = if i = j then width a j - 1 else width a j := by
  unfold width remove
  rw [List.getElem?_modify]
  cases a[j]? <;> split <;> simp_all

theorem dec_remove (h : Antitone (width a)) (hi : corner a i) :
    Antitone (width (remove a i)) := by
  intro x y le
  rw [width_remove, width_remove]
  have hxy := h le
  by_cases he : x = y
  · simp [he]
  have hs := h (show x+1 ≤ y by omega)
  unfold corner at hi
  split_ifs <;> subst_vars <;> omega

theorem size_remove (h : corner a i) : (remove a i).sum + 1 = a.sum := by
  have pos : 0 < width a i := Nat.zero_lt_of_lt h
  clear h
  induction a generalizing i with
  | nil => simp [width] at pos
  | cons x l ih =>
    cases i with
    | zero =>
      change 0 < x at pos
      simp only [remove, List.modify_zero_cons, List.sum_cons]
      omega
    | succ j =>
      have step := ih (i := j) pos
      simp only [remove, List.modify_succ_cons, List.sum_cons] at step ⊢
      omega

private theorem after_remove {x : Cell} (last : width a x.1 = x.2 + 1) (y : Cell) :
    y ∈ diagram (remove a x.1) ↔ y ≠ x ∧ y ∈ diagram a := by
  change y.2 < width _ y.1 ↔ y ≠ x ∧ y.2 < width _ y.1
  rw [width_remove, Ne, Prod.ext_iff]
  by_cases h : x.1 = y.1
  · rw [ite_eq_left h, ← h, last]
    omega
  · rw [ite_eq_right h]
    simp [Ne.symm h]

/-- The first cell in the listing is an outer corner. Conversely it can
be prepended to any standard listing of the remaining cells. -/
theorem peel (ha : Antitone (width a)) (x : Cell) (l : List Cell) :
    Standard (diagram a) (x :: l) ↔
      width a x.1 = x.2 + 1 ∧ width a (x.1+1) < width a x.1 ∧
      Standard (diagram (remove a x.1)) l := by
  simp only [Standard, List.pairwise_cons, List.mem_cons]
  constructor
  · rintro ⟨cells,top,tail⟩
    have xmax (y : Cell) (mem : y ∈ diagram a) (le : x ≤ y) : y = x := by
      rcases (cells y).mpr mem with eq | hm
      · exact eq
      · exact False.elim (top y hm le)
    have yes : x.2 < width a x.1 := (cells x).mp (Or.inl rfl)
    have last : width a x.1 = x.2 + 1 := by
      by_contra h
      have z := xmax (x.1,x.2+1) (by change x.2+1 < width a x.1; omega)
        ⟨le_rfl, Nat.le_succ _⟩
      exact Nat.succ_ne_self _ (congrArg Prod.snd z)
    have lo : width a (x.1+1) < width a x.1 := by
      by_contra hn
      have z := xmax (x.1+1,x.2) (by change x.2 < width a (x.1+1); omega)
        ⟨Nat.le_succ _,le_rfl⟩
      exact Nat.succ_ne_self _ (congrArg Prod.fst z)
    refine ⟨last,lo,?_,tail⟩
    intro y
    rw [after_remove last, ← cells]
    have nx : x ∉ l := fun ht => top x ht le_rfl
    by_cases h : y = x
    · simp [h,nx]
    · simp [h]
  · rintro ⟨last,lo,cells,tail⟩
    refine ⟨?_,?_,tail⟩
    · intro y
      rw [cells, after_remove last]
      by_cases h : y = x
      · have hx : x ∈ diagram a := by change x.2 < width a x.1; omega
        simp [h,hx]
      · simp [h]
    · intro y hy le
      have h := (cells y).mp hy
      rw [after_remove last] at h
      have ny : y.2 < width a y.1 := h.2
      obtain ⟨le₁,le₂⟩ := le
      rcases le₁.eq_or_lt with eq | lt
      · apply h.1
        rw [eq] at last
        exact Prod.ext eq.symm (by omega)
      · have := ha (show x.1+1 ≤ y.1 from lt)
        omega

private theorem rows_inj (ha : Antitone (width a)) {l r : List Cell}
    (hl : Standard (diagram a) l) (hr : Standard (diagram a) r)
    (same : l.map Prod.fst = r.map Prod.fst) : l = r := by
  induction l generalizing a r with
  | nil => simpa using same
  | cons x l ih =>
    cases r with
    | nil => simp at same
    | cons y r =>
      obtain ⟨last,lo,tail⟩ := (peel ha x l).mp hl
      obtain ⟨e,g⟩ := List.cons.inj same
      have endY := ((peel ha y r).mp hr).1
      rw [← e, last] at endY
      have eq : x = y := Prod.ext e (Nat.succ.inj endY)
      subst y
      exact congrArg (List.cons x) (ih (dec_remove ha lo) tail ((peel ha x r).mp hr).2.2 g)

private theorem small_nil (ha : a.sum = 0) (l : List Cell) :
    Standard (diagram a) l ↔ l = [] := by
  have no (x : Cell) : x ∉ diagram a := by
    have := width_le a x.1
    change ¬x.2 < width a x.1
    omega
  cases l with
  | nil => simp [Standard,no]
  | cons x l =>
    have bad (h : Standard (diagram a) (x::l)) := no x ((h.1 x).mp List.mem_cons_self)
    exact iff_of_false bad (by simp)

private theorem words {n : ℕ} (ha : Antitone (width a)) (size : a.sum = n) (w : List ℕ) :
    w ∈ tableaux n a ↔ ∃ l, Standard (diagram a) l ∧ l.map Prod.fst = w := by
  induction n generalizing a w with
  | zero =>
    simp [tableaux, size, small_nil size, eq_comm]
  | succ n ih =>
    rw [tableaux]
    constructor
    · intro h
      obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      have lo : corner a i := by
        unfold corner
        exact of_decide_eq_true (List.mem_filter.mp hi).2
      have le : 0 < width a i := Nat.zero_lt_of_lt lo
      have es : (remove a i).sum = n := Nat.succ.inj ((size_remove lo).trans size)
      obtain ⟨l,g,h⟩ := (ih (dec_remove ha lo) es r).mp hr
      refine ⟨(i, width a i - 1) :: l, ?_, by simp [h]⟩
      exact (peel ha _ _).mpr ⟨(Nat.sub_add_cancel le).symm,lo,g⟩
    · rintro ⟨l,g,rfl⟩
      cases l with
      | nil =>
        have empty : ∀ i, width a i = 0 := by
          intro i
          by_contra ne
          have impossible := (g.1 (i,0)).mpr (show 0 < width a i by omega)
          contradiction
        exfalso
        suffices a.sum = 0 by omega
        clear ha g size
        induction a with
        | nil => rfl
        | cons x l rec =>
          have h : x = 0 := empty 0
          rw [List.sum_cons, h, rec (fun j => empty (j+1))]
      | cons x l =>
        obtain ⟨_,lo,tail⟩ := (peel ha x l).mp g
        have es : (remove a x.1).sum = n := Nat.succ.inj ((size_remove lo).trans size)
        refine List.mem_flatMap.mpr ⟨(remove a x.1,x.1), ?_, List.mem_map.mpr
          ⟨l.map Prod.fst, (ih (dec_remove ha lo) es _).mpr ⟨l,tail,rfl⟩, rfl⟩⟩
        exact List.mem_map.mpr ⟨x.1, List.mem_filter.mpr
          ⟨List.mem_range.mpr (valid lo),decide_eq_true lo⟩, rfl⟩

/-- Forgetting the column of each cell bijects all increasing fillings
with the words counted by the corner recurrence. -/
theorem rows (p : a.Pairwise (· ≥ ·)) :
    Set.BijOn (List.map Prod.fst) {l | Standard (diagram a) l}
      {w | w ∈ tableaux a.sum a} := by
  have ha := decreasing p
  refine ⟨fun l h => (words ha rfl _).mpr ⟨l,h,rfl⟩, ?_, ?_⟩
  · exact fun _ hl _ hr e => rows_inj ha hl hr e
  · exact fun w hw => (words ha rfl w).mp hw

private theorem on_fibres {D : Set Cell} (f : List Cell → List ℕ)
    (g : List ℕ → ℕ) (a : Shape)
    (bij : Set.BijOn f {l | Standard D l} {w | w ∈ tableaux a.sum a})
    (pres : ∀ l, Standard D l → major l = g (f l)) (k : ℕ) :
    distribution D k = (((tableaux a.sum a).map g).count k : ℤ) := by
  let L := (tableaux a.sum a).filter fun w => g w == k
  have exactSize : L.toFinset.card = ((tableaux a.sum a).map g).count k := by
    rw [List.toFinset_card_of_nodup ((distinct_words a.sum a).filter _),
      List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  have b : Set.BijOn f {l | Standard D l ∧ major l = k}
      (L.toFinset : Set (List ℕ)) := by
    refine ⟨?_,fun _ hl _ hr => bij.2.1 hl.1 hr.1,?_⟩
    · rintro l ⟨hl,e⟩
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨bij.1 hl, beq_iff_eq.mpr ((pres l hl).symm.trans e)⟩)
    · intro w hw
      obtain ⟨hit,eq⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
      obtain ⟨l,hl,rfl⟩ := bij.2.2 hit
      exact ⟨l, ⟨hl,(pres l hl).trans (beq_iff_eq.mp eq)⟩,rfl⟩
  unfold distribution
  rw [b.ncard_eq, Set.ncard_coe_finset, exactSize]

theorem original (p : a.Pairwise (· ≥ ·)) : distribution (diagram a) = coefficients a :=
  funext (on_fibres _ (maj 0) a (rows p) (fun _ _ => rfl))

private def turn (l : List Cell) := l.map Prod.swap

private theorem twice (l : List Cell) : turn (turn l) = l := by
  simp [turn, List.map_map, Function.comp_def]

private theorem swap_ok {D : Set Cell} {l : List Cell} (h : Standard D l) :
    Standard (transposed D) (turn l) := by
  constructor
  · intro x
    rw [turn, List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (h.1 y).mp hy
    · intro hx
      exact ⟨x.swap, (h.1 _).mpr hx, rfl⟩
  · rw [turn, List.pairwise_map]
    exact h.2.imp (fun he le => he ⟨le.2,le.1⟩)

-- The two consecutive entries cannot be strictly southeast of
-- one another. The intermediate cell in their rectangle would be
-- forced to carry an intermediate label.
private theorem adjacent {x y : Cell} {l : List Cell}
    (g : Standard (diagram a) (x::y::l)) :
    y.2 < x.2 ↔ x.1 ≤ y.1 := by
  obtain ⟨hx,h⟩ := List.pairwise_cons.mp g.2
  have sep : ¬x ≤ y := hx y List.mem_cons_self
  refine ⟨?_, fun le => Nat.lt_of_not_ge (fun t => sep ⟨le,t⟩)⟩
  intro below
  by_contra! left
  have inside : x.2 < width a x.1 := (g.1 x).mp List.mem_cons_self
  have mem := (g.1 (x.1,y.2)).mpr (below.trans inside)
  simp only [List.mem_cons, Prod.ext_iff] at mem
  rcases mem with e | e | e
  · exact below.ne e.2
  · exact left.ne e.1.symm
  · exact (List.pairwise_cons.mp h).1 _ e ⟨left.le,le_rfl⟩

private theorem col (x y : ℕ) (l : List ℕ) :
    Rows.columnMajor (x :: y :: l) =
      (if x ≤ y then l.length+1 else 0) + Rows.columnMajor (y::l) := by rfl

private theorem flip_major (ha : Antitone (width a)) (l : List Cell)
    (h : Standard (diagram a) l) :
    major (turn l) = Rows.columnMajor (l.map Prod.fst) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [major, maj, turn, Rows.columnMajor]; rfl
    | cons y t =>
      obtain ⟨_,hx,tail⟩ := (peel ha x _).mp h
      have step := ih (dec_remove ha hx) tail
      rw [List.map_cons, List.map_cons, col, List.length_map]
      rw [major, turn, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        maj, ite_eq_right (Nat.not_lt_zero _), zero_add, maj, List.length_map, List.length_map]
      rw [major, turn, List.map_cons, List.map_cons, maj, ite_eq_right (Nat.not_lt_zero _),
        zero_add, List.map_cons] at step
      change (if y.2 < x.2 then t.length+1 else 0) + _ = _
      simp only [adjacent h,step]

theorem reflected (p : a.Pairwise (· ≥ ·)) :
    distribution (transposed (diagram a)) = Rows.columnCoefficients a := by
  let f := fun l => (turn l).map Prod.fst
  have back (l) (h : Standard (transposed (diagram a)) l) : Standard (diagram a) (turn l) :=
    swap_ok h
  have bij : Set.BijOn f {l | Standard (transposed (diagram a)) l}
      {w | w ∈ tableaux a.sum a} := by
    have step := rows p
    refine ⟨fun l hl => step.1 (back l hl), ?_, ?_⟩
    · intro l hl r hr eq
      simpa only [twice] using congrArg turn (step.2.1 (back l hl) (back r hr) eq)
    · intro w hw
      obtain ⟨l,h,rfl⟩ := step.2.2 hw
      exact ⟨turn l,swap_ok h,by simp [f,twice]⟩
  apply funext
  apply on_fibres _ _ a bij
  intro l hl
  simpa only [twice] using flip_major (decreasing p) (turn l) (back l hl)

/-- Every exception in BKS 8.1. Rectangles use cell-to-entry bijections.
The remaining diagrams use lists of cells in decreasing entry order. -/
theorem exceptions :
    (∀ h w : ℕ, 2 ≤ h → 2 ≤ w →
      ¬Unimodal (∑ j : Fin (h*w), j.val) (Rect.distribution h w)) ∧
    (∀ t : ℕ, ∀ b ∈ [[2*t+4,2,0,0], [2*t+6,4,0,0], [2*t+2,2,1,1], [t+6,2,2,0]],
      ¬Unimodal (limit b) (distribution (diagram b)) ∧
      ¬Unimodal (limit b) (distribution (transposed (diagram b)))) ∧
    (∀ b ∈ orientations, ¬Unimodal (limit b) (distribution (diagram b))) := by
  refine ⟨Rows.listed.1, ?_, ?_⟩
  · intro t b hb
    have p : b.Pairwise (· ≥ ·) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp
    rw [original p, reflected p]
    exact Rows.listed.2.1 t b hb
  · intro b hb
    have p : ∀ v ∈ orientations, v.Pairwise (· ≥ ·) := by decide +kernel
    rw [original (p b hb)]
    exact Rows.listed.2.2 b hb

end HookAudit.Cells
