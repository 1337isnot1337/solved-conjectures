import Conjectures.FourierPairsScore

/-! Ordered quadruples and their underlying sets. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

abbrev Quad (G : Type) := G × G × G × G

variable {G : Type} (L : Finset G) (w : G → G → ℝ)

def grid := L ×ˢ (L ×ˢ (L ×ˢ L))

def hit := (grid L).filter fun q => matching w q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0

def separate (q : Quad G) :=
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
  q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2

def ordered := (hit L w).filter separate

theorem all_count (sym : ∀ a b, w a b = w b a) : (directed L w).card^2 ≤ 4*(hit L w).card := by
  have eq : 12*((hit L w).card:ℝ) =
      totalFour L (fun a b c d => if matching w a b c d ≠ 0 then 12 else 0) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,hit,sum_filter]
    simp only [grid,sum_product,totalFour]
  have h := score_bound L w sym
  rw [← eq] at h
  exact_mod_cast (show ((directed L w).card:ℝ)^2 ≤ 4*(hit L w).card by linarith only [h])

variable [DecidableEq G]

def underlying (q : Quad G) : Finset G := {q.1,q.2.1,q.2.2.1,q.2.2.2}

def good := (ordered L w).image underlying

theorem underlying_card {q : Quad G} (h : separate q) : (underlying q).card = 4 := by
  obtain ⟨a,b,c,d⟩ := q
  change a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d at h
  simp [underlying,card_insert_of_notMem,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]

theorem good_mem {Q : Finset G} (h : Q ∈ good L w) :
    Q ⊆ L ∧ Q.card = 4 ∧
    ∃ a b c d, Q = {a,b,c,d} ∧ separate (a,b,c,d) ∧ matching w a b c d ≠ 0 := by
  obtain ⟨⟨a,b,c,d⟩,u,rfl⟩ := mem_image.mp h
  obtain ⟨v,sep⟩ := mem_filter.mp u
  obtain ⟨g,sc⟩ := mem_filter.mp v
  simp only [grid,mem_product] at g
  exact ⟨by simp [underlying,insert_subset_iff,g.1,g.2.1,g.2.2.1,g.2.2.2],underlying_card sep,a,b,c,d,rfl,sep,sc⟩

end
end FourierDim
