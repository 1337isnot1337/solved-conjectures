import HookSuffix
import Mathlib.Tactic.Linarith

/-!
# Strictness for one longest row

If the lower diagram contains fewer cells than the largest gap,
test how many small hooks the first row can miss. This gives a
lower bound on a rectangle contained in the lower diagram.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {G : Finset ℕ} {P B L r : ℕ}

private theorem pairs (sem : Closed G) (mem : P ∈ G)
    (small : B < P) : B+1-(P-B) ≤ 2*(before G B).card := by
  let I := Icc (P-B) B
  let Y := before G B
  have sub : I ⊆ Y ∪ Y.image (fun j => P-j) := by
    intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    by_cases h : j ∈ G
    · exact mem_union_left _ (mem_filter.mpr ⟨h,b⟩)
    have g : P-j ∈ G := by
      by_contra h'
      have := sem.add j h _ h'
      rw [Nat.add_sub_of_le (by omega : j ≤ P)] at this
      exact this mem
    exact mem_union_right _ (mem_image.mpr ⟨P-j,mem_filter.mpr ⟨g,by omega⟩,by omega⟩)
  have e := (card_le_card sub).trans (card_union_le _ _)
  have t : (Y.image (fun j => P-j)).card ≤ Y.card := card_image_le
  rw [show I.card = B+1-(P-B) from Nat.card_Icc _ _] at e
  change _ ≤ 2*Y.card
  omega

private theorem rectangle {t : Shape} (shape : t.Pairwise (· ≥ ·))
    (sem : Closed G) (bound : ∀ x ∈ G, x ≤ P) (low : P ≤ L)
    (pos : 1 ≤ r) (eq : r = (before G t.sum).card)
    (bad : tally G (L::t) ≤ G.card) :
    (L-P+r)*r ≤ t.sum := by
  have sub : G ⊆ Ioc 0 P :=
    fun x hx => mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun h => sem.zero (h ▸ hx)),bound x hx⟩
  have cap : r ≤ P := by
    rw [eq]
    have h := (card_filter_le G fun g => g ≤ t.sum).trans (card_le_card sub)
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    exact h
  let j := L-P+r-1
  have hi : j < L := by unfold j; omega
  have e : j+1 = L-P+r := by unfold j; omega
  by_contra! small
  have ht : height t j < r := by
    by_contra! ge
    have h := (Nat.mul_le_mul_left (j+1) ge).trans (height_mass t j)
    rw [e] at h
    exact small.not_ge h
  have top : topLength L t j ≤ P := by unfold topLength; omega
  let U := Ico j L \ first G L t
  have contain : (U.image (topLength L t)) ⊆ Ioc 0 P \ G := by
    intro x h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨k,no⟩ := mem_sdiff.mp hb
    obtain ⟨l,u⟩ := mem_Ico.mp k
    have up : topLength L t b ≤ P := by
      rcases l.eq_or_lt with rfl|g
      · exact top
      exact (top_decreases L t g u.le).le.trans top
    exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by unfold topLength; omega,up⟩,
      fun x => no (mem_filter.mpr ⟨mem_range.mpr u,x⟩)⟩
  have inj : Set.InjOn (topLength L t) ↑U := by
    intro b hb c hc q
    rcases lt_trichotomy b c with lt|h|gt
    · exact ((top_decreases L t lt (mem_Ico.mp (mem_sdiff.mp hc).1).2.le).ne q.symm).elim
    · exact h
    exact ((top_decreases L t gt (mem_Ico.mp (mem_sdiff.mp hb).1).2.le).ne q).elim
  have size := card_le_card contain
  rw [card_image_of_injOn inj,card_sdiff_of_subset sub,Nat.card_Ioc,Nat.sub_zero] at size
  have trim : L-j ≤ U.card + (first G L t).card := by
    rw [show L-j = (Ico j L).card from (Nat.card_Ico _ _).symm]
    unfold U
    rw [card_sdiff_add_card]
    exact card_le_card subset_union_left
  have number := card_le_card sub
  rw [Nat.card_Ioc,Nat.sub_zero] at number
  have h := lower shape sem
  rw [suffix] at bad
  omega

theorem single {t : Shape} (shape : t.Pairwise (· ≥ ·)) (non : 0 < t.sum)
    (sem : Closed G) (mem : P ∈ G) (bound : ∀ x ∈ G, x ≤ P)
    (small : t.sum < P) (large : 2*P ≤ L+t.sum) (seven : 7 ≤ L+t.sum) :
    G.card < tally G (L::t) := by
  have one := contains_one sem mem
  let r := (before G t.sum).card
  have pos : 1 ≤ r := card_pos.mpr ⟨1,mem_filter.mpr ⟨one,non⟩⟩
  by_contra! bad
  have h := rectangle shape sem bound (by omega : P ≤ L) pos rfl bad
  have pair : t.sum+1-(P-t.sum) ≤ 2*r := pairs sem mem small
  have lin : t.sum < P-t.sum + 2*r := by omega
  have eq : r = 1 := by
    by_contra q
    have z : 2 ≤ r := by omega
    have h₁ := Nat.mul_le_mul_right r (show P-t.sum+r ≤ L-P+r by omega)
    have h₂ := Nat.mul_le_mul_left (P-t.sum) (show 1 ≤ r by omega)
    have h₃ := Nat.mul_le_mul_left r z
    nlinarith
  rw [eq,mul_one] at h
  have no (x : ℕ) (lo : 2 ≤ x) (up : x ≤ t.sum) : x ∉ G := by
    intro m
    have hh : (before G t.sum).card ≤ 1 := eq.le
    have := card_le_one.mp hh 1 (mem_filter.mpr ⟨one,non⟩) x (mem_filter.mpr ⟨m,up⟩)
    omega
  rw [eq] at lin
  have q : 2 ≤ P-t.sum := by omega
  have u := sem.add (P-t.sum) (no _ q (by omega)) t.sum (no _ (by omega) le_rfl)
  rw [Nat.sub_add_cancel small.le] at u
  exact u mem

end HookAudit.Gaps
