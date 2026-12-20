import Conjectures.FourierPlanesLight
import Conjectures.FourierPlanesSecond
import Conjectures.FourierEdgesBasic

/-! Orient each surviving plane with the original center first and
the original partner in the first label position. -/

namespace FourierDim.Planes
open Finset Energy Edges Real
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]
variable {S : Finset G} {f : G → ℝ} {s : ℝ} {a b x y : G}

theorem rotate (sf : S = Pairs.support f) (ha : a ∈ S) (hb : b ∈ S)
    (out : b ∉ Pairs.covered (heavy S s a) a f) (reg : a+b ∉ unwanted S s)
    (low : (r S (a+b):ℝ) ≤ s^(0.494:ℝ))
    (hx : x ∈ S) (hy : y ∈ S) (sep : separate (a,b,x,y)) (sum : x+y = a+b) :
    ∃ v w, (a,v,b,w) ∈ Edges.edges S s := by
  change a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y at sep
  obtain ⟨ab,ax,ay,bx,by',xy⟩ := sep
  have ea := regular reg ha hb rfl
  rcases light (sf ▸ hb) out hx hy ax ay sum with lx | ly
  · have eq : (a+y)+x = (b+x)+x := by
      rw [add_assoc a y x,add_comm y x,sum,Pairs.drop_two,Pairs.flip]
    exact ⟨y,x,mem_edges.mpr ⟨ha,hy,hb,hx,⟨ay,ab,ax,by'.symm,xy.symm,bx⟩,
      add_right_cancel eq,low,lx,ea,regular reg hy hx ((add_comm y x).trans sum)⟩⟩
  have eq : (a+x)+y = (b+y)+y := by rw [add_assoc a x y,sum,Pairs.drop_two,Pairs.flip]
  exact ⟨x,y,mem_edges.mpr ⟨ha,hx,hb,hy,⟨ax,ab,ay,bx.symm,xy,by'⟩,
    add_right_cancel eq,low,ly,ea,regular reg hx hy sum⟩⟩

theorem orient (sf : S = Pairs.support f) (one : 1 ≤ s)
    (corr : ∀ t : G, t ≠ 0 → ∑ u, f u * f (u+t) = 0)
    (h : (a,b) ∈ candidates S s f \ cost S s) :
    ∃ v w, (a,v,b,w) ∈ Edges.edges S s := by
  obtain ⟨ok,no⟩ := mem_sdiff.mp h
  obtain ⟨inSet,ch⟩ := mem_filter.mp ok
  obtain ⟨start,hb⟩ := mem_product.mp inSet
  have ha : a ∈ S := (mem_sdiff.mp start).1
  obtain ⟨inC,small⟩ := mem_sdiff.mp ch
  obtain ⟨he,out⟩ := mem_sdiff.mp inC
  have ne : a ≠ b := (mem_erase.mp he).1.symm
  have cap : (r S (a+b):ℝ) ≤ s^(0.0015:ℝ) :=
    le_of_not_gt fun gt => small (mem_filter.mpr ⟨he,gt⟩)
  have reg : a+b ∉ unwanted S s :=
    fun bad => no (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,cap,bad⟩)
  obtain ⟨x,hx,y,hy,sep,sum⟩ := second corr (sf ▸ ha) (sf ▸ hb) ne
  exact rotate sf ha hb out reg (cap.trans (rpow_le_rpow_of_exponent_le one (by norm_num)))
    (sf.symm ▸ hx) (sf.symm ▸ hy) sep sum

end
end FourierDim.Planes
