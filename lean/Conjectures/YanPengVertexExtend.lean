import Conjectures.YanPengVertexConsequence
import Conjectures.YanPengVertexLink
import Conjectures.YanPengVertexRestore

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {N : ℕ} {δ ζ : ℝ}

theorem Plan.add (p : Plan F a b r q N δ ζ) (size : N+1 ≤ W.card)
    (hx : x ∉ W) (ug : IsUniform r G) (onW : On G (insert x W)) (free : Free F G)
    (high : MinDegree (restrict G W) W (((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1)))
    (degree : ((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1) ≤ degree G x)
    (partite : Partite q (restrict G W)) : Partite q G := by
  obtain ⟨c,cro⟩ := partite
  have card : (insert x W).card ≤ 2*W.card := by rw [card_insert_of_notMem hx]; omega
  obtain ⟨supply,parts⟩ := p.prepare c (by omega) card (restrict_sub G W)
    (restrict_on G W) (restrict_uniform ug W) cro high
  have crossed := fun e he => supply.links p.ctrl ug onW free (e:=e) he
  obtain ⟨j,hj⟩ := p.outside c (by omega) hx onW ug degree parts crossed
  have hq := p.many
  have link := missed_bound p.rank (show r ≤ q by omega) ug onW
    (le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left p.gap_le _) (by positivity)) degree)
  exact supply.insert p.ctrl ug onW free hx link hj

theorem Plan.both (p : Plan F a b r q N δ ζ) (hz : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, Recover r q M F ((r:ℝ)*level r q-η) ∧
      Extendible r q M F ((r:ℝ)*level r q-η) := by
  have hq := p.many
  obtain ⟨ε,he,L,del⟩ := delete_one p.rank (show r ≤ q by omega) hz
  refine ⟨min ζ ε,lt_min hz he,N+L+2,p.recover (min_le_left _ _) (by omega),?_⟩
  intro V inst fi G U size ug onU free high x hx partite
  let W := U.erase x
  have xw : x ∉ W := notMem_erase _ _
  have eq : insert x W = U := insert_erase hx
  have hw : W.card = U.card-1 := card_erase_of_mem hx
  have onW : On G (insert x W) := eq.symm ▸ onU
  have high' : MinDegree G (insert x W) (((r:ℝ)*level r q-ε)*((W.card:ℝ)+1)^(r-1)) := by
    have card : (W.card:ℝ)+1 = (U.card:ℝ) := by
      exact_mod_cast (show W.card + 1 = U.card by omega)
    rw [eq,card]
    intro z hz
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (min_le_right ζ ε) _) (by positivity)) (high z hz)
  obtain ⟨inside,outside⟩ := del (by omega) xw ug onW high'
  exact p.add (by omega) xw ug onW free inside outside partite

end Place

end
end YanPengSparsePerfection.Turan
