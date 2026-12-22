import Conjectures.YanPengVertexInsert
import Conjectures.YanPengVertexInside
import Conjectures.YanPengCoreTwo

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

structure Plan (F : Graph (Fin t)) (a b : Fin t) (r q N : ℕ) (δ ζ : ℝ) : Prop where
  rank : 3 ≤ r
  many : 2*r+2 ≤ q
  count : t = q+1
  ctrl : Control F a b r q δ
  gap_le : ζ ≤ (r:ℝ)^2/q/2
  prepare : ∀ {V : Type} [DecidableEq V] {G P : Graph V} {W : Finset V} {n : ℕ}
      (c : V → Fin q), N ≤ W.card → n ≤ 2*W.card → P ⊆ G → On P W → IsUniform r P →
      Crossing c P → MinDegree P W (((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1)) →
      Supply r t n G W c δ ∧
      (∀ i, ((part c W i).card:ℝ) ≤ (1/(q:ℝ)+δ)*W.card)
  outside : ∀ {V : Type} [DecidableEq V] {G : Graph V} {W : Finset V} {x : V}
      (c : V → Fin q), N ≤ W.card → x ∉ W → On G (insert x W) → IsUniform r G →
      ((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1) ≤ degree G x →
      (∀ i, ((part c W i).card:ℝ) ≤ (1/(q:ℝ)+δ)*W.card) →
      (∀ e ∈ star G x, Set.InjOn c ↑(e.erase x)) →
      ∃ j, ∀ i, i ≠ j → (W.card:ℝ)/((K r:ℝ)*q) ≤
        (rich r t (W.card+1) G W c x i).card

theorem prepare_plan (hr : 3 ≤ r) (hq : 2*r+2 ≤ q) (ht : t = q+1)
    (uf : IsUniform r F) (hab : ({a,b} : Finset _) ∈ missing F)
    (cheap : (degree F a:ℝ)*(gap r q*rate r) ≤ 1/4) :
    ∃ δ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, Plan F a b r q N δ ζ := by
  have hq' : 0 < q := by omega
  have hr' : 0 < r := by omega
  have gpos : 0 < gap r q := by unfold gap; positivity
  obtain ⟨ε,he,L,richest⟩ := rich_classes hr (show 2*r ≤ q by omega)
  let B := budget F a b r
  have bp : 0 ≤ B := by unfold B budget rate; positivity
  let δ := min ε (min (slack r q) (min (gap r q) (1/4/(B+1))))
  have dp : 0 < δ :=
    lt_min he (lt_min (slack_pos _ hq') (lt_min gpos (by positivity)))
  have de : δ ≤ ε := min_le_left _ _
  have ds : δ ≤ slack r q := (min_le_right _ _).trans (min_le_left _ _)
  have dg : δ ≤ gap r q := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have db : δ * B ≤ 1/4 := by
    have b : δ ≤ 1/4/(B+1) := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [dp,(le_div_iff₀ (by positivity)).mp b]
  obtain ⟨η,ep,M,prep⟩ := uniform_supply hr hq ht dp ds dg
  let ζ := min η (min ε (gap r q / 2))
  have zp : 0 < ζ := lt_min ep (lt_min he (by positivity))
  have ze : ζ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have zg : ζ ≤ gap r q / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,ζ,zp,L+M,hr,hq,ht,⟨uf,hab,cheap,db⟩,zg,?_,?_⟩
  · intro V inst G P W n c size h sub onW u cr d
    apply prep c (by omega) h sub onW u cr
    intro x hx
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (show ζ ≤ η from min_le_left _ _) _) (by positivity)) (d x hx)
  · intro V inst G W x c size hx onW ug deg up cross
    rw [ht]
    refine richest c (by omega) hx onW ug ?_ ?_ cross
    · exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ze _) (by positivity)) deg
    · intro i
      exact (up i).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl de) (by positivity))

end Place

end
end YanPengSparsePerfection.Turan
