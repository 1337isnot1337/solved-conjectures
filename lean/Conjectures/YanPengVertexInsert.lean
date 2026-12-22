import Conjectures.YanPengVertexDefs

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

theorem insert_color {j : Fin q} (onW : On G (insert x W))
    (inside : ∀ e ∈ G, Set.InjOn c ↑(e ∩ W))
    (omitJ : ∀ y ∈ W, c y = j → ¬ Covered G x y) : Partite q G := by
  let d (z : V) := if z = x then j else c z
  have atX : d x = j := by simp [d]
  have atY {z : V} (ne : z ≠ x) : d z = c z := by simp [d,ne]
  have rest {e : Finset V} (he : e ∈ G) {z : V} (hz : z ∈ e) (ne : z ≠ x) : z ∈ W :=
    (mem_insert.mp (onW e he hz)).resolve_left ne
  refine ⟨d,?_⟩
  intro e he u hu v hv eq
  by_cases ux : u = x
  · subst u
    by_contra vn
    rw [atX,atY (Ne.symm vn)] at eq
    exact omitJ _ (rest he hv (Ne.symm vn)) eq.symm ⟨e,he,hu,hv⟩
  by_cases vx : v = x
  · subst v
    rw [atX,atY ux] at eq
    exact (omitJ _ (rest he hu ux) eq ⟨e,he,hv,hu⟩).elim
  rw [atY ux,atY vx] at eq
  exact inside e he (mem_inter.mpr ⟨hu,rest he hu ux⟩) (mem_inter.mpr ⟨hv,rest he hv vx⟩) eq

theorem Supply.insert {δ : ℝ} (h : Supply r t (insert x W).card G W c δ)
    (ctrl : Control F a b r q δ) (ug : IsUniform r G) (onW : On G (insert x W))
    (free : Free F G) (hn : x ∉ W)
    (link : ((missedLink r W G x).card:ℝ) ≤ gap r q*(W.card:ℝ)^(r-1))
    {j : Fin q}
    (good : ∀ i, i ≠ j → (W.card:ℝ)/((K r:ℝ)*q) ≤
      (rich r t (W.card+1) G W c x i).card) : Partite q G := by
  refine insert_color (j:=j) onW (fun _ => h.crossing ctrl ug onW free) ?_
  intro y hy eq cov
  have ne : x ≠ y := fun e => hn (e.symm ▸ hy)
  apply free
  refine h.force ctrl.uniform ctrl.missing_pair ug onW ctrl.cheap ctrl.low ne hy cov ?_
    (.inr link)
  intro i hi
  rw [card_insert_of_notMem hn]
  have hq : 0 < q := by have := h.many; omega
  have hk := K_pos r
  refine le_trans ?_ (good i (fun e => hi (e.trans eq.symm)))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [show 0 ≤ (K r:ℝ)*q by positivity])

end Place

end
end YanPengSparsePerfection.Turan
