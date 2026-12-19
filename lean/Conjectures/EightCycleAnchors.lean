import Conjectures.EightCycleBridge

namespace EightCycle.Router
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable (R : Router G w z P B S)
include R

theorem leg (hu : u ∈ P) (ha : a ∈ B) (he : G.Adj u a) :
    ∃ s ∈ S, ∃ c ∈ B, s ≠ c ∧ G.Adj u s ∧ G.Adj u c ∧ (a=s ∨ a=c) := by
  obtain ⟨s,hs,h₁⟩ := R.anchor hu
  by_cases h : a=s
  · obtain ⟨c,hc,hsc,huc⟩ := R.extra hu s
    exact ⟨s,hs,c,hc,hsc,h₁,huc,Or.inl h⟩
  exact ⟨s,hs,a,ha,Ne.symm h,h₁,he,Or.inr rfl⟩

theorem separate_legs (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v)
    (ha : a ∈ B) (hb : b ∈ B) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hd : ∀ i, G.Adj u i → ¬G.Adj v i) : Joins G 8 u a v b := by
  obtain ⟨s,hs,c,hc,hsc,hus,huc,h₁⟩ := R.leg hu ha hua
  obtain ⟨t,ht,d,hd',htd,hvt,hvd,h₂⟩ := R.leg hv hb hvb
  have sep : ∀ ⦃x y⦄, G.Adj u x → G.Adj v y → x ≠ y := by
    rintro x _ hx hy rfl
    exact hd x hx hy
  obtain ⟨p,hp,hps,hpt⟩ := R.link hs ht (sep hus hvt)
  have hup : u ≠ p := by rintro rfl; exact hd t hpt hvt
  have hpv : p ≠ v := by rintro rfl; exact hd s hus hps
  apply (R.oct (mem_insert_of_mem hu) hus hps hpt hvt hvd (R.hub hd') (R.hub hc) huc
    hup huv (R.not_hub hu) hpv (R.not_hub hp) (R.not_hub hv) (sep hus hvt)
    (sep hus hvd) hsc htd (sep huc hvt).symm (sep huc hvd).symm).join8 (by simp)
  · rcases h₁ with rfl | rfl <;> simp [Uses,steps]
  rcases h₂ with rfl | rfl <;> simp [Uses,steps]

theorem two_rows (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v)
    (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) (hua : G.Adj u a) (hvb : G.Adj v b) :
    Joins G 8 u a v b := by
  by_cases h : G.Adj v a
  · exact R.cross hu hv huv hb hab hua hvb h
  by_cases h' : G.Adj u b
  · exact (R.cross hv hu huv.symm ha hab.symm hvb hua h').swap
  by_cases hd : ∃ i, G.Adj u i ∧ G.Adj v i
  · obtain ⟨i,hui,hvi⟩ := hd
    have hai : a ≠ i := by rintro rfl;exact h hvi
    have hbi : b ≠ i := by rintro rfl;exact h' hui
    exact (R.hex (mem_insert_of_mem hu) hua (R.hub ha) (R.hub hb) hvb hvi hui
      (R.not_hub hu) huv (R.not_hub hv).symm hab hai hbi).join8
      (by simp) (by simp [Uses,steps]) (by simp [Uses,steps])
  exact R.separate_legs hu hv huv ha hb hua hvb (fun i h₁ h₂ => hd ⟨i,h₁,h₂⟩)

end
end EightCycle.Router
