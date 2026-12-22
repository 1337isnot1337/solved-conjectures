import Conjectures.EightCycleRoute

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
theorem Router.to_right (r : Router G w z P B S)
    (ha : a ∈ insert w P) (he : G.Adj a b) : b ∈ B :=
  (r.span he).elim And.right (fun h => (disjoint_left.mp r.separate ha h.2).elim)

theorem Router.to_left (r : Router G w z P B S)
    (hb : b ∈ B) (he : G.Adj a b) : a ∈ insert w P :=
  (r.span he).elim And.left (fun h => (disjoint_left.mp r.separate h.1 hb).elim)

theorem Router.hex (r : Router G w z P B S) (ha : a ∈ insert w P)
    (h₁ : G.Adj a b) (h₂ : G.Adj c b) (h₃ : G.Adj c d)
    (h₄ : G.Adj e d) (h₅ : G.Adj e f) (h₆ : G.Adj a f)
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e)
    (hbd : b ≠ d) (hbf : b ≠ f) (hdf : d ≠ f) : Circuit G a [b,c,d,e,f] := by
  have hb := r.to_right ha h₁
  have hc := r.to_left hb h₂
  have hd := r.to_right hc h₃
  have he := r.to_left hd h₄
  have hf := r.to_right he h₅
  refine ⟨?_,by simp,?_⟩
  · simp [h₁.ne,h₂.ne',h₃.ne,h₄.ne',h₅.ne,h₆.ne,hac,hae,hce,hbd,hbf,hdf,
      r.distinct ha hd,(r.distinct he hb).symm,r.distinct hc hf]
  simp [steps,h₁,h₂.symm,h₃,h₄.symm,h₅,h₆.symm]

theorem Router.oct (r : Router G w z P B S) (ha : a ∈ insert w P)
    (h₁ : G.Adj a b) (h₂ : G.Adj c b) (h₃ : G.Adj c d) (h₄ : G.Adj e d)
    (h₅ : G.Adj e f) (h₆ : G.Adj g f) (h₇ : G.Adj g h) (h₈ : G.Adj a h)
    (hac : a ≠ c) (hae : a ≠ e) (hag : a ≠ g) (hce : c ≠ e) (hcg : c ≠ g) (heg : e ≠ g)
    (hbd : b ≠ d) (hbf : b ≠ f) (hbh : b ≠ h) (hdf : d ≠ f) (hdh : d ≠ h) (hfh : f ≠ h) :
    Circuit G a [b,c,d,e,f,g,h] := by
  have hb := r.to_right ha h₁
  have hc := r.to_left hb h₂
  have hd := r.to_right hc h₃
  have he := r.to_left hd h₄
  have hf := r.to_right he h₅
  have hg := r.to_left hf h₆
  have hh := r.to_right hg h₇
  refine ⟨?_,by simp,?_⟩
  · simp [h₁.ne,h₂.ne',h₃.ne,h₄.ne',h₅.ne,h₆.ne',h₇.ne,h₈.ne,
      hac,hae,hag,hce,hcg,heg,hbd,hbf,hbh,hdf,hdh,hfh,r.distinct ha hd,r.distinct ha hf,
      (r.distinct he hb).symm,(r.distinct hg hb).symm,r.distinct hc hf,r.distinct hc hh,
      (r.distinct hg hd).symm,r.distinct he hh]
  simp [steps,h₁,h₂.symm,h₃,h₄.symm,h₅,h₆.symm,h₇,h₈.symm]

end
end EightCycle
