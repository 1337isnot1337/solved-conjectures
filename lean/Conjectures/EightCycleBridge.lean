import Conjectures.EightCycleSpokes

namespace EightCycle.Router
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable (R : Router G w z P B S)
include R

theorem hub_pair (hv : v ∈ P) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hvb : G.Adj v b) (hvc : G.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcz : c ≠ z) (hd : d=b ∨ d=c) : Joins G 8 w a v d := by
  rcases R.connect ha hb hab v with ⟨p,hp,hpv,h₁,h₂⟩ |
      ⟨p,hp,q,hq,hpv,hqv,hpq,haz,hbz,h₁,h₂,h₃,h₄⟩
  · apply (R.hex (mem_insert_self _ _) (R.hub ha) h₁ h₂ hvb hvc (R.hub hc)
      (R.not_hub hp).symm (R.not_hub hv).symm hpv hab hac hbc).join8 (by simp)
      (by simp [Uses,steps])
    rcases hd with rfl | rfl <;> simp [Uses,steps]
  apply (R.oct (mem_insert_self _ _) (R.hub ha) h₁ h₂ h₃ h₄ hvb hvc (R.hub hc)
    (R.not_hub hp).symm (R.not_hub hq).symm (R.not_hub hv).symm hpq hpv hqv
    haz hab hac hbz.symm hcz.symm hbc).join8 (by simp) (by simp [Uses,steps])
  rcases hd with rfl | rfl <;> simp [Uses,steps]

theorem hub_other (hv : v ∈ P) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b)
    (hvb : G.Adj v b) : Joins G 8 w a v b := by
  by_cases he : G.Adj v a
  · exact (square (R.hub ha) he hvb (R.hub hb) (R.not_hub hv).symm hab).join8
      (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])
  obtain ⟨c,hc,hbc,hvc⟩ := R.extra hv b
  have hac : a ≠ c := by rintro rfl;exact he hvc
  by_cases hz : c=z
  · exact R.hub_pair hv ha hc hb hvc hvb hac hab hbc.symm (hz ▸ hbc) (Or.inr rfl)
  exact R.hub_pair hv ha hb hc hvb hvc hab hac hbc hz (Or.inl rfl)

theorem cross (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v)
    (hb : b ∈ B) (hab : a ≠ b) (hua : G.Adj u a) (hvb : G.Adj v b) (hva : G.Adj v a) :
    Joins G 8 u a v b := by
  by_cases he : G.Adj u b
  · exact (square hua hva hvb he huv hab).join8
      (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])
  obtain ⟨c,hc,hac,huc⟩ := R.extra hu a
  have hbc : b ≠ c := by rintro rfl;exact he huc
  exact (R.hex (mem_insert_of_mem hu) hua hva hvb (R.hub hb) (R.hub hc) huc
      huv (R.not_hub hu) (R.not_hub hv) hab hac hbc).join8
      (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])

end
end EightCycle.Router
