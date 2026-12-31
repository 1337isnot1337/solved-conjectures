import HookGaps

/-!
# Hooks after removing initial rows

The rows strictly below a row have the hooks of the smaller diagram.
Keep the first row separate when testing equality in G1.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

def height (t : Shape) (b : ℕ) :=
  ((univ : Finset (Fin t.length)).filter fun i => b < width t i.val).card

def topLength (L : ℕ) (t : Shape) (b : ℕ) := L - b + height t b

def first (G : Finset ℕ) (L : ℕ) (t : Shape) :=
  (range L).filter fun b => topLength L t b ∈ G

theorem rise (x : ℕ) (t : Shape) (b : ℕ) :
    height (x::t) b = (if b < x then 1 else 0) + height t b := by
  simp only [height,card_filter,List.length_cons]
  rw [Fin.sum_univ_succ]
  simp [width]

theorem suffix (G : Finset ℕ) (L : ℕ) (t : Shape) :
    tally G (L::t) = (first G L t).card + tally G t := by
  have init (b) : hook (L::t) (0 : Fin (t.length+1)) b = topLength L t b := by
    simp only [hook,topLength,height,card_filter,Fin.sum_Ioi_zero]
    simp [width]
  have tail (i : Fin t.length) (b) : hook (L::t) i.succ b = hook t i b := by
    simp only [hook,card_filter,Fin.sum_Ioi_succ]
    simp [width]
  rw [row_tally,row_tally,List.length_cons,Fin.sum_univ_succ]
  simp only [init,tail,Fin.val_succ,Fin.val_zero,first]
  rfl

theorem below (G : Finset ℕ) (a t : Shape) : tally G t ≤ tally G (a ++ t) := by
  induction a with
  | nil => exact le_rfl
  | cons x a ih =>
    rw [List.cons_append,suffix]
    omega

theorem height_le (t : Shape) (b : ℕ) : height t b ≤ t.length := by
  unfold height
  simpa only [card_univ,Fintype.card_fin] using card_filter_le univ
    (fun i : Fin t.length => b < width t i.val)

theorem height_mass (t : Shape) (b : ℕ) : (b+1)*height t b ≤ t.sum := by
  induction t with
  | nil => simp [height]
  | cons x t ih =>
    rw [rise,List.sum_cons,mul_add]
    split <;> simp <;> omega

theorem height_zero (t : Shape) (b : ℕ) (h : ∀ u ∈ t, u ≤ b) : height t b = 0 := by
  induction t with
  | nil => simp [height]
  | cons x t ih =>
    rw [rise,ite_eq_right (not_lt.mpr (h x List.mem_cons_self)),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),zero_add]

theorem heights_down (t : Shape) : Antitone (height t) :=
  fun _ _ le => card_le_card fun _ h =>
    mem_filter.mpr ⟨mem_univ _,le.trans_lt (mem_filter.mp h).2⟩

theorem top_decreases (L : ℕ) (t : Shape) {b c} (lt : b < c) (bound : c ≤ L) :
    topLength L t c < topLength L t b := by
  have := heights_down t lt.le
  unfold topLength
  omega

theorem at_height {t : Shape} (shape : t.Pairwise (· ≥ ·)) {b j : ℕ}
    (h : j < height t b) : b < width t j := by
  by_contra! neg
  have sub : (univ.filter fun i : Fin t.length => b < width t i.val) ⊆
      univ.filter fun i => i.val < j := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! le
    exact (not_lt.mpr ((decreasing shape le).trans neg)) (mem_filter.mp hi).2
  have small := card_le_card sub
  have eq : (univ.filter fun i : Fin t.length => i.val < j) =
      Iio (⟨j,h.trans_le (height_le t b)⟩ : Fin t.length) := by
    ext i
    simp [Fin.lt_def]
  rw [eq,Fin.card_Iio] at small
  exact h.not_ge small

variable {G : Finset ℕ} {P : ℕ}

theorem contains_one (sem : Closed G) (mem : P ∈ G) : 1 ∈ G := by
  by_contra h
  have each (n) : n ∉ G := by
    induction n with
    | zero => exact sem.zero
    | succ n ih => exact sem.add n ih 1 h
  exact each P mem

theorem clear {L : ℕ} {t : Shape} (sem : Closed G) (bound : ∀ g ∈ G, g ≤ P)
    (low : P ≤ t.sum) (ha : t.Pairwise (· ≥ ·)) (bad : tally G (L::t) ≤ G.card)
    (b : ℕ) (hb : b < L) : topLength L t b ∉ G := by
  intro g
  have h := lower ha sem
  have u : before G t.sum = G := filter_eq_self.mpr fun j m => (bound j m).trans low
  rw [u] at h
  rw [suffix] at bad
  have : 0 < (first G L t).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr hb,g⟩⟩
  omega

end HookAudit.Gaps
