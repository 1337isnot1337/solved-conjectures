import Conjectures.BksSkewNormality.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Standard tableaux as lists of cells and as row words

A standard tableau is the list of its cells in the order of the labels.  For a skew diagram
`λ / μ` the tableau is determined by the word of the row indices, and the words that occur are
those for which adjoining the cells of every prefix to `μ` gives a partition.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-- The list `L` runs through the cells of `s` in an order that respects the cell order. -/
def IsExt (s : Diagram) (L : List (ℕ × ℕ)) : Prop :=
  L.toFinset = s ∧ L.Pairwise fun a b => ¬ b ≤ a

theorem IsExt.nodup {s : Diagram} {L : List (ℕ × ℕ)} (h : IsExt s L) : L.Nodup :=
  h.2.imp fun hab e => hab e.ge

theorem IsExt.length {s : Diagram} {L : List (ℕ × ℕ)} (h : IsExt s L) : L.length = s.card := by
  rw [← h.1, List.toFinset_card_of_nodup h.nodup]

/-- The list of the cells of a filling in the order of the labels. -/
def cells {s : Diagram} (f : Filling s) : List (ℕ × ℕ) := List.ofFn fun i => (f i).val

theorem cells_injective {s : Diagram} : Function.Injective (cells (s := s)) := by
  intro f g h
  have h' := List.ofFn_injective h
  ext i : 2
  exact congrFun h' i

/-- The standard tableaux of `s` as lists of cells. -/
noncomputable def LX (s : Diagram) : Finset (List (ℕ × ℕ)) := (tabs s).image cells

theorem mem_LX {s : Diagram} {L : List (ℕ × ℕ)} : L ∈ LX s ↔ IsExt s L := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := mem_image.1 h
    have hf := (mem_filter.1 hf).2
    refine ⟨?_, ?_⟩
    · ext p
      simp only [cells, List.mem_toFinset, List.mem_ofFn]
      exact ⟨by rintro ⟨i, rfl⟩; exact (f i).2, fun hp => ⟨f.symm ⟨p, hp⟩, by simp⟩⟩
    · refine List.pairwise_ofFn.2 fun i j hij h => ?_
      exact absurd (hf j i h) (not_le.2 hij)
  · intro h
    have hl := h.length
    have hmem : ∀ i : Fin s.card, L[i.val]'(by omega) ∈ s := fun i => by
      have := List.mem_toFinset.2 (List.getElem_mem (l := L) (n := i.val) (by omega))
      exact h.1 ▸ this
    have hb : Function.Bijective fun i : Fin s.card => (⟨L[i.val]'(by omega), hmem i⟩ : ↥s) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => ?_, by simp⟩
      exact Fin.ext ((h.nodup.getElem_inj_iff).1 (congrArg Subtype.val hij))
    refine mem_image.2 ⟨Equiv.ofBijective _ hb, ?_, ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, fun i j hij => ?_⟩
      by_contra hc
      exact List.pairwise_iff_getElem.1 h.2 j i (by omega) (by omega) (by simpa using hc) hij
    · refine List.ext_getElem (by simp [cells, hl]) fun i h1 h2 => by simp [cells]

theorem card_LX (s : Diagram) : (LX s).card = (tabs s).card :=
  card_image_of_injective _ cells_injective

theorem sum_LX {M : Type*} [AddCommMonoid M] (s : Diagram) (g : List (ℕ × ℕ) → M) :
    ∑ L ∈ LX s, g L = ∑ f ∈ tabs s, g (cells f) :=
  sum_image fun _ _ _ _ h => cells_injective h

/-! ## Descents -/

/-- The descent pattern of a word: `true` where the next letter is larger. -/
def dsc : List ℕ → List Bool
  | [] => []
  | [_] => []
  | a :: b :: t => decide (a < b) :: dsc (b :: t)

/-- The sum of the positions of `true`, the first position being `k`. -/
def wsum : ℕ → List Bool → ℕ
  | _, [] => 0
  | k, b :: t => (if b then k else 0) + wsum (k + 1) t

theorem length_dsc : ∀ l : List ℕ, (dsc l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [dsc, length_dsc (b :: t)]

theorem wsum_dsc : ∀ (l : List ℕ) (k : ℕ), wsum k (dsc l) =
    ∑ i ∈ range (l.length - 1), if l.getD i 0 < l.getD (i + 1) 0 then k + i else 0
  | [], k => by simp [dsc, wsum]
  | [_], k => by simp [dsc, wsum]
  | a :: b :: t, k => by
    have h := wsum_dsc (b :: t) (k + 1)
    simp only [dsc, wsum, h, List.length_cons, Nat.add_sub_cancel]
    rw [sum_range_succ' _ t.length, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [List.getD_cons_succ]
      split_ifs <;> omega
    · simp

/-- The row word of a list of cells. -/
abbrev rows (L : List (ℕ × ℕ)) : List ℕ := L.map Prod.fst

/-- The column word of a list of cells. -/
abbrev cols (L : List (ℕ × ℕ)) : List ℕ := L.map Prod.snd

theorem major_eq {s : Diagram} (f : Filling s) : major f = wsum 1 (dsc (rows (cells f))) := by
  have hlen : (rows (cells f)).length = s.card := by simp [rows, cells]
  rw [wsum_dsc, hlen]
  have hget : ∀ i : Fin s.card, (rows (cells f)).getD i 0 = (f i).val.1 := fun i => by
    simp [rows, cells, List.getD]
  have h1 : major f = ∑ i : Fin s.card, if i.val < s.card - 1 then
      (if (rows (cells f)).getD i 0 < (rows (cells f)).getD (i + 1) 0 then 1 + i.val else 0)
      else 0 := by
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi hd
    · rw [sum_eq_single ⟨i.val + 1, by omega⟩]
      · rw [ite_eq_left, add_comm]
        refine ⟨rfl, ?_⟩
        rw [← hget i, ← hget ⟨i.val + 1, by omega⟩]; exact hd
      · intro j _ hj
        rw [ite_eq_right]
        rintro ⟨h, _⟩; exact hj (Fin.ext h)
      · simp
    · refine sum_eq_zero fun j _ => ite_eq_right ?_
      rintro ⟨h, h'⟩
      apply hd
      rw [hget i, ← h, hget j]; exact h'
    · refine sum_eq_zero fun j _ => ite_eq_right ?_
      rintro ⟨h, _⟩; have := j.2; omega
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if i < s.card - 1 then
      (if (rows (cells f)).getD i 0 < (rows (cells f)).getD (i + 1) 0 then 1 + i else 0) else 0)]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i; simp only [mem_filter, mem_range]; omega

/-! ## Row words of skew diagrams -/

/-- `s` is the skew diagram `l / m`. -/
structure Prof (s : Diagram) (m l : ℕ → ℕ) : Prop where
  am : Antitone m
  al : Antitone l
  le : ∀ i, m i ≤ l i
  mem : ∀ i j, (i, j) ∈ s ↔ m i ≤ j ∧ j < l i

/-- Add one cell to row `a`. -/
def up (m : ℕ → ℕ) (a : ℕ) : ℕ → ℕ := fun i => m i + if i = a then 1 else 0

/-- Every prefix of the word gives a partition containing `m`. -/
def Pth : (ℕ → ℕ) → List ℕ → Prop
  | _, [] => True
  | m, a :: t => Antitone (up m a) ∧ Pth (up m a) t

/-- The cells added by a row word. -/
def cellsOf : (ℕ → ℕ) → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | m, a :: t => (a, m a) :: cellsOf (up m a) t

theorem rows_cellsOf : ∀ (l : List ℕ) (m : ℕ → ℕ), rows (cellsOf m l) = l
  | [], _ => rfl
  | a :: t, m => by simpa [cellsOf, rows] using rows_cellsOf t (up m a)

theorem up_count (m : ℕ → ℕ) (a : ℕ) (t : List ℕ) (i : ℕ) :
    up m a i + t.count i = m i + (a :: t).count i := by
  simp only [up, List.count_cons, beq_iff_eq]
  by_cases h : i = a
  · subst h; simp; omega
  · simp [h, Ne.symm h]

theorem isExt_cons {s : Diagram} {c : ℕ × ℕ} {L : List (ℕ × ℕ)} :
    IsExt s (c :: L) ↔ c ∈ s ∧ (∀ d ∈ s, d ≤ c → d = c) ∧ IsExt (s.erase c) L := by
  constructor
  · rintro ⟨h1, h2⟩
    have hp := List.pairwise_cons.1 h2
    have hc : c ∉ L := fun h => hp.1 c h le_rfl
    refine ⟨by rw [← h1]; simp, fun d hd hdc => ?_, ?_, hp.2⟩
    · rw [← h1] at hd
      rcases List.mem_cons.1 (List.mem_toFinset.1 hd) with h | h
      · exact h
      · exact absurd hdc (hp.1 d h)
    · rw [← h1, List.toFinset_cons, erase_insert (by simpa using hc)]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by rw [List.toFinset_cons, h3, insert_erase h1], List.pairwise_cons.2 ⟨fun d hd hdc => ?_, h4⟩⟩
    have : d ∈ s.erase c := by rw [← h3]; exact List.mem_toFinset.2 hd
    exact (mem_erase.1 this).1 (h2 d (mem_erase.1 this).2 hdc)

theorem Prof.first {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) {c : ℕ × ℕ} :
    (c ∈ s ∧ ∀ d ∈ s, d ≤ c → d = c) ↔ c.2 = m c.1 ∧ m c.1 < l c.1 ∧ Antitone (up m c.1) := by
  obtain ⟨a, j⟩ := c
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (h.mem a j).1 h1
    have e : j = m a := by
      have := h2 (a, m a) ((h.mem _ _).2 ⟨le_rfl, by omega⟩) (Prod.mk_le_mk.2 ⟨le_rfl, h1'.1⟩)
      exact (Prod.mk.inj this).2.symm
    subst e
    refine ⟨rfl, h1'.2, fun x y hxy => ?_⟩
    have hm := h.am hxy
    simp only [up]
    split_ifs with hy hx hx <;> try omega
    subst hy
    by_contra hc
    have hxm : m x = m y := by omega
    have := h2 (x, m x) ((h.mem _ _).2 ⟨le_rfl, by have := h.al hxy; omega⟩)
      (Prod.mk_le_mk.2 ⟨hxy, hxm.le⟩)
    exact hx (Prod.mk.inj this).1
  · rintro ⟨rfl, h2, h3⟩
    refine ⟨(h.mem _ _).2 ⟨le_rfl, h2⟩, ?_⟩
    rintro ⟨x, y⟩ hd hdc
    obtain ⟨hx, hy⟩ := Prod.mk_le_mk.1 hdc
    have hd' := (h.mem x y).1 hd
    have := h3 hx
    simp only [up] at this
    by_cases hxa : x = a
    · subst hxa; exact Prod.ext rfl (by dsimp only; omega)
    · simp only [hxa, ite_true, ite_false] at this; omega

theorem Prof.step {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) {a : ℕ} (h1 : m a < l a)
    (h2 : Antitone (up m a)) : Prof (s.erase (a, m a)) (up m a) l := by
  refine ⟨h2, h.al, fun i => ?_, fun i j => ?_⟩
  · have := h.le i; simp only [up]; split_ifs with e
    · subst e; omega
    · omega
  · rw [mem_erase, h.mem]
    simp only [up, ne_eq, Prod.mk.injEq]
    by_cases e : i = a
    · subst e; simp only [true_and, ite_true]; omega
    · simp [e]

/-- A list of cells of a skew diagram is a standard tableau exactly when it is built from a row
word all of whose prefixes give partitions. -/
theorem Prof.isExt_iff {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) (L : List (ℕ × ℕ)) :
    IsExt s L ↔ ∃ w, Pth m w ∧ (∀ i, m i + w.count i = l i) ∧ L = cellsOf m w := by
  induction L generalizing s m with
  | nil =>
    constructor
    · rintro ⟨h1, _⟩
      refine ⟨[], trivial, fun i => ?_, rfl⟩
      by_contra hc
      have : (i, m i) ∈ s := (h.mem _ _).2 ⟨le_rfl, by have := h.le i; simp at hc; omega⟩
      rw [← h1] at this; simp at this
    · rintro ⟨w, _, h2, h3⟩
      cases w with
      | cons a t => simp [cellsOf] at h3
      | nil =>
        refine ⟨?_, by simp⟩
        symm; rw [List.toFinset_nil, eq_empty_iff_forall_notMem]
        rintro ⟨i, j⟩ hij
        have := (h.mem _ _).1 hij; have := h2 i; simp at this; omega
  | cons c L ih =>
    rw [isExt_cons, ← and_assoc, h.first]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have e : c = (c.1, m c.1) := Prod.ext rfl h1
      rw [e] at h4
      obtain ⟨w, w1, w2, w3⟩ := (ih (h.step h2 h3)).1 h4
      exact ⟨c.1 :: w, ⟨h3, w1⟩, fun i => by rw [← up_count]; exact w2 i, by
        rw [cellsOf, ← w3, ← e]⟩
    · rintro ⟨w, w1, w2, w3⟩
      cases w with
      | nil => simp [cellsOf] at w3
      | cons a t =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj w3
        have hl : m a < l a := by rw [← w2 a]; simp
        exact ⟨⟨rfl, hl, w1.1⟩, (ih (h.step hl w1.1)).2 ⟨t, w1.2, fun i => by
          rw [up_count]; exact w2 i, rfl⟩⟩

/-- The row words of the standard tableaux of `s`. -/
noncomputable def RW (s : Diagram) : Finset (List ℕ) := (LX s).image rows

theorem Prof.mem_RW {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) {w : List ℕ} :
    w ∈ RW s ↔ Pth m w ∧ ∀ i, m i + w.count i = l i := by
  constructor
  · intro hw
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hw
    obtain ⟨w, h1, h2, rfl⟩ := (h.isExt_iff L).1 (mem_LX.1 hL)
    rw [rows_cellsOf]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact mem_image.2 ⟨cellsOf m w, mem_LX.2 ((h.isExt_iff _).2 ⟨w, h1, h2, rfl⟩), rows_cellsOf _ _⟩

theorem Prof.rows_injOn {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) :
    Set.InjOn rows (LX s : Set (List (ℕ × ℕ))) := by
  intro L hL L' hL' e
  obtain ⟨w, _, _, rfl⟩ := (h.isExt_iff L).1 (mem_LX.1 hL)
  obtain ⟨w', _, _, rfl⟩ := (h.isExt_iff L').1 (mem_LX.1 hL')
  rw [rows_cellsOf, rows_cellsOf] at e; rw [e]

theorem Prof.card_RW {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) : (RW s).card = (tabs s).card := by
  rw [RW, card_image_of_injOn h.rows_injOn, card_LX]

theorem Prof.sum_RW {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) {M : Type*} [AddCommMonoid M]
    (g : List ℕ → M) : ∑ w ∈ RW s, g w = ∑ f ∈ tabs s, g (rows (cells f)) := by
  rw [RW, sum_image h.rows_injOn, sum_LX]

/-! ## Every skew diagram has a profile -/

theorem skew.exists_prof_bdd {s : Diagram} (hs : skew s) :
    ∃ m l h, Prof s m l ∧ ∀ i, h ≤ i → l i = 0 := by
  -- `l i` is one more than the largest column among the cells in rows `≥ i`
  let l : ℕ → ℕ := fun i => (s.filter fun p => i ≤ p.1).sup fun p => p.2 + 1
  let m : ℕ → ℕ := fun i => if h : (s.filter fun p => p.1 ≤ i).Nonempty then
    min (l i) ((s.filter fun p => p.1 ≤ i).inf' h Prod.snd) else l i
  have al : Antitone l := fun x y hxy => sup_mono fun p hp => by
    simp only [mem_filter] at *; exact ⟨hp.1, by omega⟩
  have am : Antitone m := by
    intro x y hxy
    simp only [m]
    have hl := al hxy
    split_ifs with h1 h2 h2
    · refine le_min ((min_le_left _ _).trans hl) ((min_le_right _ _).trans (inf'_mono _ ?_ h2))
      intro p hp; simp only [mem_filter] at *; exact ⟨hp.1, by omega⟩
    · exact (min_le_left _ _).trans hl
    · exact absurd (h2.mono (by intro p hp; simp only [mem_filter] at *; exact ⟨hp.1, by omega⟩)) h1
    · exact hl
  refine ⟨m, l, s.sup (fun p => p.1 + 1), ⟨am, al, fun i => ?_, fun i j => ?_⟩, fun i hi => ?_⟩
  rotate_left 2
  · simp only [l]
    rw [filter_eq_empty_iff.2, sup_empty]; · rfl
    intro p hp
    have : p.1 + 1 ≤ s.sup fun p => p.1 + 1 := le_sup (f := fun p : ℕ × ℕ => p.1 + 1) hp
    omega
  · simp only [m]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  · constructor
    · intro hij
      have hne : (s.filter fun p => p.1 ≤ i).Nonempty := ⟨(i, j), by simp [hij]⟩
      constructor
      · simp only [m, hne, dite_true]
        exact (min_le_right _ _).trans (inf'_le Prod.snd (by simp [hij] : (i, j) ∈ _))
      · exact Nat.lt_of_succ_le (le_sup (f := fun p : ℕ × ℕ => p.2 + 1) (by simp [hij] : (i, j) ∈ _))
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr, hrj⟩ := (Finset.lt_sup_iff).1 h2
      have hne : (s.filter fun p => p.1 ≤ i).Nonempty := by
        by_contra hc
        simp only [m, hc, dite_false] at h1; omega
      simp only [m, hne, dite_true] at h1
      obtain ⟨p, hp, hpe⟩ := exists_mem_eq_inf' hne Prod.snd
      rw [hpe] at h1
      simp only [mem_filter] at hr hp
      refine hs p hp.1 r hr.1 _ ⟨hp.2, ?_⟩ ⟨hr.2, by dsimp only; omega⟩
      dsimp only
      rcases min_le_iff.1 h1 with h | h
      · omega
      · exact h

theorem skew.exists_prof {s : Diagram} (hs : skew s) : ∃ m l, Prof s m l := by
  obtain ⟨m, l, _, h, _⟩ := hs.exists_prof_bdd
  exact ⟨m, l, h⟩

theorem Prof.skew {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) : BksSkewNormality.skew s := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hr ⟨i, j⟩ h1 h2
  obtain ⟨h1, h1'⟩ := Prod.mk_le_mk.1 h1
  obtain ⟨h2, h2'⟩ := Prod.mk_le_mk.1 h2
  have := (h.mem _ _).1 hp; have := (h.mem _ _).1 hr
  have := h.am h1; have := h.al h2
  exact (h.mem _ _).2 ⟨by omega, by omega⟩

theorem Prof.rowSize {s : Diagram} {m l : ℕ → ℕ} (h : Prof s m l) (i : ℕ) :
    rowSize s i = l i - m i := by
  have : (s.filter fun q => q.1 = i) = (Ico (m i) (l i)).image fun j => (i, j) := by
    ext ⟨a, b⟩
    simp only [mem_filter, h.mem, mem_image, mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨b, h1, rfl, rfl⟩
    · rintro ⟨j, h1, rfl, rfl⟩; exact ⟨h1, rfl⟩
  rw [BksSkewNormality.rowSize, this, card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2,
    Nat.card_Ico]

theorem straight.skew {s : Diagram} (hs : straight s) : BksSkewNormality.skew s :=
  fun _ _ r hr q _ h => hs r hr q h

end BksSkewNormality
