import Conjectures.ABSSStep

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

variable {γ : ℝ} {ω : V → Option V}

theorem tiny_sq (h : A.delta^2 ≤ γ) : A.θ^2 ≤ γ :=
  (pow_le_pow_left₀ A.ht.le A.th 2).trans h

theorem part_drift (h : A.Good γ ω) (e : A.delta^2 ≤ γ) (t : V) (b : Bool) :
    |(((A.update ω).part b t).card:ℝ) - (1-A.θ)*(S.part b t).card| ≤ A.err γ * A.B := by
  have small : ((S.part b t).card:ℝ) ≤ 2*A.B :=
    size_le (A.sh.small t) fun _ k => G.mem_group.mpr (G.mem_pool.mp k).2
  have k := h.groups t b
  rw [A.part_eq]
  apply (A.tally_drift ω (filter_subset _ _) small (A.tiny_sq e) k.1 k.2).trans
  have pos : 0 ≤ A.B := by linarith only [(Nat.cast_nonneg _).trans small]
  have n := (sq_nonneg _).trans e
  linarith only [mul_le_mul_of_nonneg_right (A.err_small n) pos,mul_nonneg n pos]

theorem track_upper {U : Finset V} {u : ℝ} {b : Bool} (e : A.delta^2 ≤ γ)
    (sub : U ⊆ S.live b) (sz : (U.card:ℝ) ≤ u) (k : A.track γ b U u ω) :
    ((U.filter (A.avail ω b)).card:ℝ) ≤ (1-A.θ)*U.card + A.err γ * u := by
  have r := (abs_le.mp (A.tally_drift ω sub sz (A.tiny_sq e) k.1 k.2)).2
  have pos := (Nat.cast_nonneg _).trans sz
  have n := (sq_nonneg _).trans e
  linarith only [r,mul_le_mul_of_nonneg_right (A.err_small n) pos,mul_nonneg n pos]

theorem neighbors_drift (h : A.Good γ ω) (e : A.delta^2 ≤ γ) {x : V} (hx : x ∈ S.X) :
    (((A.update ω).neighbors x).card:ℝ) ≤ (1-A.θ)*(S.neighbors x).card + A.err γ*A.d := by
  have eq : (A.update ω).neighbors x = (S.neighbors x).filter (A.avail ω false) := by
    ext y
    simp only [State.neighbors,mem_filter]
    have k : y ∈ (A.update ω).X ↔ y ∈ S.X ∧ A.avail ω false y := A.keep ω (b:=false) (x:=y)
    rw [k]
    tauto
  rw [eq]
  apply A.track_upper e (filter_subset _ _) _ (h.degree _ hx)
  exact size_le (A.sh.degree x) fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩

theorem foes_drift (h : A.Good γ ω) (e : A.delta^2 ≤ γ) {i t : V}
    (hi : i ∈ S.I) (l : G.linked (G.g i) t) :
    (((A.update ω).foes i t).card:ℝ) ≤ (1-A.θ)*(S.foes i t).card + A.err γ*A.Q := by
  have eq : (A.update ω).foes i t = (S.foes i t).filter (A.avail ω true) := by
    rw [State.foes,A.part_eq,State.foes]
    ext
    simp only [mem_filter]
    tauto
  rw [eq]
  apply A.track_upper e (fun _ m => (G.mem_pool.mp (mem_filter.mp m).1).1) _ (h.forb _ hi _ l)
  apply size_le (A.sh.forb i t l)
  intro j m
  obtain ⟨v,r⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨G.mem_group.mpr (G.mem_pool.mp v).2,r⟩

end Round

end
end ABSS
