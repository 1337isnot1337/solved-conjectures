import HookPathCount
import HookPathBoard

/-! # Two cuts and compensating paths in an actual partition -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {t : Shape} {G : Finset ℕ} {p a w r s : ℕ}

def into (a w : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (a-x.1,w-x.2)

theorem path_grid (shape : t.Pairwise (· ≥ ·)) (cell : w < width t a)
    (ar : r ≤ a) (ws : s ≤ w) :
    PathGrid r s (len t (a-r,w-s)) (len t ∘ into a w) := by
  have c := (cell_iff shape a w).mpr cell
  have hA (i : ℕ) := decreasing shape (show a-i ≤ a by omega)
  have hB (j : ℕ) := heights_down t (show w-j ≤ w by omega)
  constructor
  · intro x hx
    simp only [box,mem_product,mem_Icc] at hx
    have u := decreasing shape (show a-r ≤ a-x.1 by omega)
    have v := heights_down t (show w-s ≤ w-x.2 by omega)
    have b := hA x.1
    have d := hB x.2
    simp only [Function.comp_apply,into,len]
    omega
  intro x hx y hy h l ne
  simp only [box,mem_product,mem_Icc] at hx hy
  have neq : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra! eq
    exact ne (Prod.ext eq.1 eq.2)
  have u := decreasing shape (show a-y.1 ≤ a-x.1 by omega)
  have v := heights_down t (show w-y.2 ≤ w-x.2 by omega)
  have b := hA x.1
  have d := hB x.2
  simp only [Function.comp_apply,into,len]
  omega

/-- Here a and w are zero-based and denote the first row and column
retained in the two suffixes. -/
theorem two_cuts (shape : t.Pairwise (· ≥ ·)) (sem : Closed G)
    (mem : p ∈ G) (bound : ∀ j ∈ G, j ≤ p)
    (row : p ≤ (t.drop a).sum) (col : p ≤ ((transpose t).drop w).sum)
    {e f M : ℕ}
    (paths : w < width t a →
      r ≤ a ∧ s ≤ w ∧ f < r ∧ e < s ∧
      width t a = w+1+e ∧ height t w = a+1+f ∧
      len t (a-r,w-s) = M ∧ M + 2*(e+f) + 3 ≤ 2*(r+s) ∧
      2*(M+e+f+2) ≤ p + 2*(r+s)) :
    2 * G.card ≤ tally G t := by
  let L := (board t G).filter fun x => a ≤ x.1
  let R := (board t G).filter fun x => w ≤ x.2
  have l : G.card ≤ L.card := board_lower shape sem bound a row
  have c : G.card ≤ R.card := board_right shape sem bound w col
  have sub : L ∪ R ⊆ board t G := union_subset (filter_subset _ _) (filter_subset _ _)
  have both (x) (hx : x ∈ L ∩ R) :
      a ≤ x.1 ∧ w ≤ x.2 ∧ x.2 < width t a ∧ x.1 < height t w := by
    obtain ⟨u,v⟩ := mem_inter.mp hx
    obtain ⟨b,e⟩ := mem_filter.mp u
    have f := (mem_filter.mp v).2
    have y := ((board_mem shape).mp b).1
    exact ⟨e,f,y.trans_le (decreasing shape e),
      ((cell_iff shape _ _).mpr y).trans_le (heights_down t f)⟩
  have budget := card_union_add_card_inter L R
  rw [← board_card shape G]
  by_cases yes : w < width t a
  · obtain ⟨ar,ws,hr,hs,eq₁,eq₂,hM,A,B⟩ := paths yes
    have overlap : (L ∩ R).card ≤ (e+1)*(f+1) := by
      have inc : L ∩ R ⊆ Icc a (a+f) ×ˢ Icc w (w+e) := by
        intro x hx
        have u := both x hx
        simp only [mem_product,mem_Icc]
        omega
      have h := card_le_card inc
      rw [card_product,Nat.card_Icc,Nat.card_Icc,show a+f+1-a = f+1 by omega,
        show w+e+1-w = e+1 by omega,mul_comm] at h
      exact h
    let U := marked G (len t ∘ into a w) (box r s)
    have grid := path_grid shape yes ar ws
    rw [hM] at grid
    have count : (e+1)*(f+1) ≤ U.card := path_hits sem mem grid hr hs A B
    have outside : U.card ≤ (board t G \ (L ∪ R)).card := by
      apply card_le_card_of_injOn (into a w)
      · intro x hx
        obtain ⟨bx,m⟩ := mem_filter.mp hx
        simp only [box,mem_product,mem_Icc] at bx
        have y := decreasing shape (show a-x.1 ≤ a by omega)
        refine mem_sdiff.mpr ⟨(board_mem shape).mpr ⟨?_,m⟩,?_⟩
        · simp only [into]
          omega
        intro h
        rcases mem_union.mp h with h|h
        · have u := (mem_filter.mp h).2
          simp only [into] at u
          omega
        have u := (mem_filter.mp h).2
        simp only [into] at u
        omega
      intro x hx y hy eq
      have u := (mem_filter.mp hx).1
      have v := (mem_filter.mp hy).1
      simp only [box,mem_product,mem_Icc] at u v
      simp only [into,Prod.mk.injEq] at eq
      exact Prod.ext (by omega) (by omega)
    have tall := card_sdiff_add_card_eq_card sub
    omega
  have no : L ∩ R = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro x hx
    have h := both x hx
    omega
  rw [no,card_empty] at budget
  have := card_le_card sub
  omega

end HookAudit.Gaps
