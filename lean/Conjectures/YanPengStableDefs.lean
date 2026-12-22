import Conjectures.YanPengCoreDelete

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

def highSet (r : ℕ) (U : Finset V) (G : Graph V) (d : ℝ) :=
  U.filter fun x => d*(U.card:ℝ)^(r-1) ≤ (degree G x:ℝ)

theorem high_sub (r : ℕ) (U : Finset V) (G : Graph V) (d : ℝ) : highSet r U G d ⊆ U :=
  filter_subset _ _

theorem high_min (r : ℕ) (U : Finset V) (G : Graph V) (d : ℝ) :
    MinDegree G (highSet r U G d) (d*(U.card:ℝ)^(r-1)) :=
  fun _ h => (mem_filter.mp h).2

theorem low_degree_sum (onU : On G U) (sub : Z ⊆ U \ highSet r U G d) :
    (G.card:ℝ) ≤ ((restrict G (U \ Z)).card:ℝ) + Z.card * (d*(U.card:ℝ)^(r-1)) := by
  have s := delete_size onU (U \ Z)
  have eq : U \ (U \ Z) = Z := by
    ext x
    simp only [mem_sdiff,not_and,not_not]
    exact ⟨fun h => h.2 h.1, fun h => ⟨(mem_sdiff.mp (sub h)).1,fun _ => h⟩⟩
  rw [eq] at s
  have upper := (Nat.cast_le (α:=ℝ)).mpr s
  rw [Nat.cast_add,Nat.cast_sum] at upper
  refine upper.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => le_of_not_ge ?_
  intro high
  obtain ⟨hu,hl⟩ := mem_sdiff.mp (sub hx)
  exact hl (mem_filter.mpr ⟨hu,high⟩)

def Extendible (r q N : ℕ) (F : Graph (Fin t)) (d : ℝ) :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {U : Finset V},
    N ≤ U.card → IsUniform r G → On G U → Free F G →
      MinDegree G U (d*(U.card:ℝ)^(r-1)) →
      ∀ x ∈ U, Partite q (restrict G (U.erase x)) → Partite q G

def Recover (r q N : ℕ) (F : Graph (Fin t)) (d : ℝ) :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {G P : Graph V} {U W : Finset V},
    IsUniform r G → On G U → Free F G → P ⊆ G → On P W → W ⊆ U →
      U.card ≤ 2*W.card → N ≤ W.card → MinDegree P W (d*(W.card:ℝ)^(r-1)) →
      Partite q P → Partite q (restrict G W)

end
end YanPengSparsePerfection.Turan
