import Conjectures.ABSSSize
import Conjectures.ABSSLaw

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace State

variable (S : State G)

theorem clash_size {B d Q : ℝ} (sh : Shape G B d Q) {a : Cell V} (va : S.allowed a) :
    ((S.clash a).card:ℝ) ≤ d*Q := by
  let U := univ.filter (G.R a.1)
  let F := fun x => (S.cross a false x).image (Prod.mk x)
  have cover : S.clash a ⊆ U.biUnion F := by
    rintro ⟨x,i⟩ hi
    obtain ⟨v,e⟩ := S.mem_clash.mp hi
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e.1⟩,
      mem_image.mpr ⟨i,mem_filter.mpr ⟨((S.valid (b:=false) (x:=x) (i:=i)).mp v).2,e⟩,rfl⟩⟩
  have h : (S.clash a).card ≤ ∑ x ∈ U, (S.cross a false x).card :=
    (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  apply (Nat.cast_le (α:=ℝ)).mpr h |>.trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (g:=fun _ => Q) fun x _ => S.cross_size sh va false x).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sh.degree a.1) sh.q0

theorem clash_line_size {B d Q : ℝ} (sh : Shape G B d Q) {a : Cell V} (va : S.allowed a)
    (b : Bool) (x : V) :
    (((S.clash a).filter fun c => side b c = x).card:ℝ) ≤ spanSize d Q b := by
  have sub : ((S.clash a).filter fun c => side b c = x) ⊆
      (S.cross a b x).image (cell b x) := by
    intro c h
    obtain ⟨hc,e⟩ := mem_filter.mp h
    subst x
    obtain ⟨v,k⟩ := S.mem_clash.mp hc
    have eq := cell_eta b c
    refine mem_image.mpr ⟨side (!b) c,mem_filter.mpr ⟨?_,eq.symm ▸ k⟩,eq⟩
    exact ((S.valid (b:=b) (x:=side b c) (i:=side (!b) c)).mp (eq.symm ▸ v)).2
  exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans (S.cross_size sh va b x)

end State

theorem Matrix.risk_eq {S : State G} {m : ℝ} {P : V → V → ℝ}
    (M : Matrix S m P) (E : Cell V → Prop) :
    risk P E = ∑ a ∈ S.cells.filter E, uncurry P a := by
  rw [risk,← Fintype.sum_prod_type' (fun z j => if E (z,j) then P z j else 0),sum_filter]
  symm
  refine sum_subset (subset_univ _) ?_
  intro a _ h
  have z : P a.1 a.2 = 0 := M.zero _ _ (fun v => h (S.mem_cells.mpr v))
  simp [uncurry,z]

end
end ABSS
