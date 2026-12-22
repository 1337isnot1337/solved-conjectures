import Conjectures.YanPengPlaceBuild

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

structure Control (F : Graph (Fin t)) (a b : Fin t) (r q : ℕ) (δ : ℝ) : Prop where
  uniform : IsUniform r F
  missing_pair : ({a,b} : Finset _) ∈ missing F
  cheap : (degree F a:ℝ)*(gap r q*rate r) ≤ 1/4
  low : δ * budget F a b r ≤ 1/4

theorem Supply.crossing {δ : ℝ} (h : Supply r t U.card G W c δ)
    (ctrl : Control F a b r q δ) (ug : IsUniform r G) (onU : On G U) (free : Free F G)
    (he : e ∈ G) : Set.InjOn c ↑(e ∩ W) := by
  intro x hx y hy eq
  obtain ⟨hxe,hx⟩ := mem_inter.mp hx
  obtain ⟨hye,hy⟩ := mem_inter.mp hy
  by_contra ne
  apply free
  refine h.force ctrl.uniform ctrl.missing_pair ug onU ctrl.cheap ctrl.low ne hy
    ⟨e,he,hxe,hye⟩ ?_ (.inl ⟨hx,eq⟩)
  intro i hi
  have hp : 0 < q := by have := h.many; omega
  exact rich_inside hp (fun e => hi (e.trans eq)) (h.lo i)
    ((h.few x hx).trans (mul_le_mul_of_nonneg_right h.tight (by positivity)))

theorem Supply.recover {δ : ℝ} (h : Supply r t U.card G W c δ)
    (ctrl : Control F a b r q δ) (ug : IsUniform r G) (onU : On G U) (free : Free F G) :
    Crossing c (restrict G W) := by
  intro e he
  obtain ⟨he,sub⟩ := mem_restrict.mp he
  exact (h.crossing ctrl ug onU free he).mono (subset_inter Subset.rfl sub)

theorem Supply.links {δ : ℝ} (h : Supply r t (insert x W).card G W c δ)
    (ctrl : Control F a b r q δ) (ug : IsUniform r G) (onU : On G (insert x W))
    (free : Free F G) (he : e ∈ star G x) : Set.InjOn c ↑(e.erase x) := by
  apply (h.crossing ctrl ug onU free (mem_star.mp he).1).mono
  intro z hz
  obtain ⟨hn,hz⟩ := mem_erase.mp hz
  exact mem_inter.mpr ⟨hz,(mem_insert.mp (onU e (mem_star.mp he).1 hz)).resolve_left hn⟩

end Place

end
end YanPengSparsePerfection.Turan
