import Conjectures.CliqueFreePackingRescale

/-!
# Reduction to the triangle bound

This is the remaining input from Proposition 2.5 of the cited
proof. Its hypotheses concern only weighted graphs, level
neighborhoods and directed cross estimates. The conclusion
bounds ordered level triangles by a constant times edge mass.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I}
    {w x y : I → ℝ} {part : I → B} {g Λ b : ℝ} {r : ℕ}

def amplitude (r : ℕ) := 20*Sparse.factor r

theorem amplitude_nonneg (r : ℕ) : 0 ≤ amplitude r :=
  mul_nonneg (by norm_num) (Sparse.factor_pos r).le

def LocalBound (H : SimpleGraph I) (part : I → B) (w x y : I → ℝ) (r : ℕ) (Λ b : ℝ) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f : V → I),
    EdgeMap G (level H w x y b) f →
    ∀ (S D : Finset V) (h η : ℝ),
      Scope G (part ∘ f) Λ (S ∪ D) → (∀ i ∈ S ∪ D, Good w x y (f i)) →
      32 ≤ h → h ≤ 20*(log (8*Λ))^2 → 0 ≤ η → η ≤ 2 →
      (∑ i ∈ S, rescale w x b (f i)) ≤ exp h →
      (∑ i ∈ D, rescale w x b (f i)) ≤ exp h →
      (∀ i ∈ S, η = 2 ∨ x (f i) ≤ η*b) →
      Sparse.cross G (rescale w x b ∘ f) S D ≤
        2*Sparse.factor r*η*h*(∑ i ∈ S, rescale w x b (f i)) + exp (-3*h)

theorem Valid.local_bound (valid : Valid H part w (amplitude r) Λ x y)
    (free : NoClique H (r+2)) (hb : 0 < b) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) :
    LocalBound H part w x y r Λ b := by
  intro V _ _ G f p S D h η scope good hh hh' he he' hs hd low
  have lim : exp (Sparse.factor r*h) ≤ upper (amplitude r) Λ := by
    rw [upper,amplitude,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hh' (Sparse.factor_pos r).le]
  refine Sparse.cross_transfer (P:=scaled H w x y b) p (level_le _ _ _ _ _) free
    (fun i _ => (hw _).trans_le (rescale_ge hb (hw _) x)) scope hh hh' he he' hs hd ?_ ?_
    (fun i _ j _ => scaled_between hb hw hx H y (f i) (f j)) lim ?_
  · intro i hi
    have a := good i (mem_union_left D hi)
    rcases low i hi with rfl|e
    · exact a.capped hb (hw _) H
    exact a.small hb (hw _) H he e
  · exact fun i hi => (good i (mem_union_right S hi)).capped hb (hw _) H
  intro U _ loc cap
  exact scaled_tests hb (valid.tested (amplitude_nonneg r) (fun i => (hw i).le) loc
    ((sum_le_sum fun i _ => rescale_ge hb (hw i) x).trans cap))

structure LevelData (H : SimpleGraph I) (part : I → B) (w x y : I → ℝ) (r : ℕ) (Λ : ℝ) :
    Prop where
  free : NoClique H (r+2)
  matching : PartMatching H part
  weight : ∀ i, 0 < w i ∧ w i ≤ 1
  price : ∀ i, 0 ≤ x i
  support : ∀ i, 0 ≤ y i
  size : ∀ i, load (neighbors H) w i ≤ Λ
  levelSize : ∀ {b}, 0 < b → ∀ i, load (neighbors (level H w x y b)) (rescale w x b) i ≤
    exp (log (8*Λ))
  cross : ∀ {b}, 0 < b → LocalBound H part w x y r Λ b

/-- Proposition 2.5, with ordered triangles and the forbidden clique order r+2. -/
def TriangleBound (r : ℕ) (g Λ : ℝ) :=
  ∀ {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (H : SimpleGraph I) (part : I → B) (w x y : I → ℝ), LevelData H part w x y r Λ →
      levelMass H w x y ≤ g*edgeMass H w x

theorem TriangleBound.graph_bound (tri : TriangleBound r g Λ) (hl : 4 ≤ Λ) :
    GraphBound (r+2) (amplitude r) (2*g) Λ := by
  intro I B _ _ _ _ H part w free mat hw size x y hx hy valid
  have ha := amplitude_nonneg r
  refine valid.of_levels ha hl hw hx hy size (tri H part w x y ?_)
  exact ⟨free,mat,hw,hx,hy,size,
    fun hb => valid.scaled_load ha (by linarith) hb hw hx size,
    fun hb => valid.local_bound free hb (fun i => (hw i).1) hx⟩

theorem packing_of_triangle_bound (hg : 0 ≤ g)
    (tri : ∀ᶠ Λ : ℝ in atTop, TriangleBound r g Λ) :
    ∀ᶠ d : ℝ in atTop, Packing (r+2) (1000*exp (2*(2*g+2))) d := by
  refine packing_of_graph_bound (amplitude_nonneg r) (by positivity) ?_
  filter_upwards [tri,eventually_ge_atTop 4] with Λ bound h
  exact bound.graph_bound h

end Dual

end
end CliqueFreePacking.Drift
