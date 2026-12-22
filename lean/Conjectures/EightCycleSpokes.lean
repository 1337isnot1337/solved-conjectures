import Conjectures.EightCyclePolygon

namespace EightCycle.Router
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable (R : Router G w z P B S)
include R

theorem connect (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) (t : α) :
    (∃ p ∈ P, p ≠ t ∧ G.Adj p a ∧ G.Adj p b) ∨
      (∃ p ∈ P, ∃ q ∈ P, p ≠ t ∧ q ≠ t ∧ p ≠ q ∧ a ≠ z ∧ b ≠ z ∧
        G.Adj p a ∧ G.Adj p z ∧ G.Adj q z ∧ G.Adj q b) := by
  by_cases hz : b = z
  · subst b;exact Or.inl (R.pivot ha hab t)
  obtain ⟨q,hq,ht,hb',hz'⟩ := R.pivot hb hz t
  by_cases he : a=z
  · subst a;exact Or.inl ⟨q,hq,ht,hz',hb'⟩
  obtain ⟨p,hp,hp',ha',hpz⟩ := R.pivot ha he t
  by_cases h : p=q
  · subst p;exact Or.inl ⟨q,hq,ht,ha',hb'⟩
  exact Or.inr ⟨p,hp,q,hq,hp',ht,h,he,hz,ha',hpz,hz',hb'⟩

theorem common_left (hu : u ∈ insert w P) (ha : a ∈ B) (hb : b ∈ B)
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) : Joins G 6 u a u b := by
  rcases mem_insert.mp hu with rfl | h
  · rcases R.connect ha hb hab u with ⟨p,hp,_,h₁,h₂⟩ |
      ⟨p,hp,q,hq,_,_,hpq,haz,hbz,h₁,h₂,h₃,h₄⟩
    · exact (square hua h₁ h₂ hub (R.not_hub hp).symm hab).join6
        (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])
    exact (R.hex (mem_insert_self _ _) hua h₁ h₂ h₃ h₄ hub
      (R.not_hub hp).symm (R.not_hub hq).symm hpq haz hab hbz.symm).join6
        (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])
  exact (square hua (R.hub ha) (R.hub hb) hub (R.not_hub h) hab).join6
    (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])

theorem right_hub (hv : v ∈ P) (ha : a ∈ B) (hva : G.Adj v a) :
    Joins G 6 w a v a := by
  obtain ⟨c,hc,hac,hvc⟩ := R.extra hv a
  exact (square (R.hub ha) hva hvc (R.hub hc) (R.not_hub hv).symm hac).join6
    (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])

theorem common_right (hu : u ∈ insert w P) (hv : v ∈ insert w P) (ha : a ∈ B)
    (hua : G.Adj u a) (hva : G.Adj v a) (huv : u ≠ v) : Joins G 6 u a v a := by
  rcases mem_insert.mp hu with he | hp
  · subst u;exact R.right_hub (mem_of_mem_insert_of_ne hv huv.symm) ha hva
  rcases mem_insert.mp hv with he | hq
  · subst v;exact (R.right_hub hp ha hua).swap
  obtain ⟨c,hc,hac,huc⟩ := R.extra hp a
  obtain ⟨d,hd,had,hvd⟩ := R.extra hq a
  by_cases he : c=d
  · subst d
    exact (square hua hva hvd huc huv hac).join6
      (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])
  exact (R.hex hu hua hva hvd (R.hub hd) (R.hub hc) huc
    huv (R.not_hub hp) (R.not_hub hq) had hac (Ne.symm he)).join6
    (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])

end
end EightCycle.Router
