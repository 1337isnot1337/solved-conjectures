import Conjectures.YanPengVertexExtend
import Conjectures.YanPengCoreMissing

/-! Both local extension statements hold with the same positive slack
in the minimum degree and the same lower bound on the order. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}
open Place

private theorem local_plan (hr : 3 ≤ r) :
    ∃ t₀ : ℕ, ∀ {t : ℕ}, t₀ ≤ t → ∀ F : Graph (Fin t), IsUniform r F →
      (F.card:ℝ) ≤ (t:ℝ)^((r:ℝ)/(r-1)) →
      ∃ (a b : Fin t) (δ ζ : ℝ), 0 < ζ ∧ ∃ N : ℕ, Plan F a b r (t-1) N δ ζ := by
  have hk := K_pos r
  have rp : 0 < r := by omega
  have C : 0 < 4*(r:ℝ)^2*rate r := by unfold rate; positivity
  obtain ⟨u,low⟩ := cheap_missing hr C
  refine ⟨max u (2*r+3),?_⟩
  intro t ht F uf size
  obtain ⟨hu,hq⟩ := max_le_iff.mp ht
  obtain ⟨a,b,miss,le⟩ := low hu F uf size
  have qpos : 0 < ((t-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < t-1)
  have cheap : (degree F a:ℝ)*(gap r (t-1)*rate r) ≤ 1/4 := by
    unfold gap
    field_simp
    linarith only [le]
  obtain ⟨δ,ζ,pos,N,p⟩ := prepare_plan hr (show 2*r+2 ≤ t-1 by omega)
    (by omega) uf miss cheap
  exact ⟨a,b,δ,ζ,pos,N,p⟩

/-- Even on an edge leaving the domain W of a dense partite
subgraph, all vertices of the edge lying in W have distinct colors. -/
theorem local_consequence (hr : 3 ≤ r) :
    ∃ t₀ : ℕ, ∀ {t : ℕ}, t₀ ≤ t → ∀ F : Graph (Fin t), IsUniform r F →
      (F.card:ℝ) ≤ (t:ℝ)^((r:ℝ)/(r-1)) →
      ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] {G P : Graph V}
        {U W : Finset V} (c : V → Fin (t-1)), IsUniform r G → On G U → Free F G →
        P ⊆ G → On P W → U.card ≤ 2*W.card → N ≤ W.card →
        MinDegree P W (((r:ℝ)*level r (t-1)-ζ)*(W.card:ℝ)^(r-1)) →
        Crossing c P → ∀ e ∈ G, Set.InjOn c ↑(e ∩ W) := by
  obtain ⟨u,get⟩ := local_plan hr
  refine ⟨u,?_⟩
  intro t ht F uf size
  obtain ⟨a,b,δ,ζ,pos,N,p⟩ := get ht F uf size
  refine ⟨ζ,pos,N,?_⟩
  intro V inst G P U W c ug onU free sub onW hsize large high cro e he
  have uP : IsUniform r P := fun s hs => ug s (sub hs)
  have supply := (p.prepare c large hsize sub onW uP cro high).1
  exact supply.crossing p.ctrl ug onU free he

theorem local_extensions (hr : 3 ≤ r) :
    ∃ t₀ : ℕ, ∀ {t : ℕ}, t₀ ≤ t → ∀ F : Graph (Fin t), IsUniform r F →
      (F.card:ℝ) ≤ (t:ℝ)^((r:ℝ)/(r-1)) →
      ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
        Recover r (t-1) N F ((r:ℝ)*level r (t-1)-ζ) ∧
        Extendible r (t-1) N F ((r:ℝ)*level r (t-1)-ζ) := by
  obtain ⟨u,get⟩ := local_plan hr
  refine ⟨u,?_⟩
  intro t ht F uf size
  obtain ⟨a,b,δ,ζ,pos,N,p⟩ := get ht F uf size
  exact p.both pos

end
end YanPengSparsePerfection.Turan
