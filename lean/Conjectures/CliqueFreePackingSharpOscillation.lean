import Conjectures.CliqueFreePackingSharpGap
import Conjectures.CliqueFreePackingSharpLinear

/-! Transfer a coordinate change through the first and second endpoints
of one resource. Only the active endpoints need counter bounds. -/

namespace CliqueFreePacking.Sharp.Gap
open Finset Sampling Drift
noncomputable section

variable {I A : Type} {U p : ℝ} {x : I → ℝ} {N : I → Finset I} {a : Rates}

structure Probe (I : Type) where
  first : I → ℝ
  cell : I → ℝ
  used : I → ℝ

def Probe.rest (g : Probe I) (a : Rates) (i : I) := g.cell i * (a.K-g.used i)

def Probe.values (g : Probe I) (N : I → Finset I) (x : I → ℝ) (a : Rates) (i : I) :
    Values :=
  ⟨g.first i,g.used i,∑ j ∈ N i, x j * g.cell j,∑ j ∈ N i, x j * g.rest a j⟩

structure Valid (g : Probe I) (a : Rates) (U : ℝ) (i : I) : Prop where
  first : 0 ≤ g.first i ∧ g.first i ≤ U^2
  cell : 0 ≤ g.cell i ∧ g.cell i ≤ U^2
  used : 0 ≤ g.used i ∧ g.used i ≤ a.K

variable {i : I} {g g' : Probe I}

theorem Valid.rest (h : Valid g a U i) (hk : a.K ≤ U) :
    0 ≤ g.rest a i ∧ g.rest a i ≤ U^3 := by
  have pos := sub_nonneg.mpr h.used.2
  exact ⟨mul_nonneg h.cell.1 pos,(mul_le_mul h.cell.2
    ((sub_le_self _ h.used.1).trans hk) pos (sq_nonneg _)).trans_eq (by ring)⟩

private theorem load_bound (hx : ∀ i, 0 ≤ x i) (X : Finset I) {v : I → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hu : mass x X ≤ U) (hv : ∀ i ∈ X, 0 ≤ v i ∧ v i ≤ C) :
    0 ≤ ∑ i ∈ X, x i*v i ∧ ∑ i ∈ X, x i*v i ≤ U*C := by
  refine ⟨sum_nonneg (fun i hi => mul_nonneg (hx i) (hv i hi).1),
    le_trans ?_ (mul_le_mul_of_nonneg_right hu hc)⟩
  rw [mass,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi).2 (hx i)

theorem valid_range (hx : ∀ i, 0 ≤ x i) (hu : 10 ≤ U) (hk : a.K ≤ U)
    (hl : mass x (N i) ≤ U) (h : Valid g a U i) (hv : ∀ j ∈ N i, Valid g a U j) :
    Range (g.values N x a i) U := by
  have l := load_bound hx _ (sq_nonneg _) hl (fun j hj => (hv j hj).cell)
  have r := load_bound hx _ (pow_nonneg (by linarith : 0 ≤ U) 3)
    hl (fun j hj => (hv j hj).rest hk)
  exact ⟨h.first,⟨h.used.1,h.used.2.trans hk⟩,⟨l.1,l.2.trans_eq (by ring)⟩,
    ⟨r.1,r.2.trans_eq (by ring)⟩⟩

theorem sum_gap (hx : ∀ i, 0 ≤ x i) {X : Finset I} {v v' : I → ℝ}
    (T : I → Finset A) (z : A) {C : ℝ}
    (hv : ∀ i ∈ X, 0 ≤ v i ∧ v i ≤ C) (hv' : ∀ i ∈ X, 0 ≤ v' i ∧ v' i ≤ C)
    (same : ∀ i ∈ X, z ∉ T i → v i = v' i) :
    |(∑ i ∈ X, x i*v i) - ∑ i ∈ X, x i*v' i| ≤ C*∑ i ∈ X, x i*incident (T i) z := by
  classical
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hx i),mul_left_comm C]
  by_cases h : z ∈ T i
  · simp only [incident,ite_eq_left h,mul_one]
    exact mul_le_mul_of_nonneg_left (change (hv i hi) (hv' i hi)) (hx i)
  simp [same i hi h,incident,h]

def score (m : Stat) (N : I → Finset I) (x : I → ℝ) (a : Rates)
    (X : Finset I) (p : ℝ) (g : Probe I) :=
  ∑ i ∈ X, p*x i*(g.first i*(g.values N x a i).term a.R₀ m)

theorem score_gap (hx : ∀ i, 0 ≤ x i) (hu : 10 ≤ U) (hk : a.K ≤ U) (hr : 0 ≤ a.R₀)
    (hl : ∀ i, mass x (N i) ≤ U) (hp : 0 ≤ p) (m : Stat) (X : Finset I)
    (F T : I → Finset A) (z : A)
    (h : ∀ i ∈ X, Valid g a U i ∧ ∀ j ∈ N i, Valid g a U j)
    (h' : ∀ i ∈ X, Valid g' a U i ∧ ∀ j ∈ N i, Valid g' a U j)
    (first : ∀ i, z ∉ F i → g.first i = g'.first i ∧ g.used i = g'.used i)
    (second : ∀ i, z ∉ T i → g.cell i = g'.cell i ∧ g.used i = g'.used i) :
    |score m N x a X p g - score m N x a X p g'| ≤
      U^10*influence X N F T x p z := by
  rw [score,score,← sum_sub_distrib,influence,firstCost,secondCost,
    ← mul_add,← sum_add_distrib,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨a₁,b₁⟩ := h i hi
  obtain ⟨a₂,b₂⟩ := h' i hi
  have l := sum_gap hx T z (fun j hj => (b₁ j hj).cell) (fun j hj => (b₂ j hj).cell)
    (fun j _ e => (second j e).1)
  have r := sum_gap hx T z (fun j hj => (b₁ j hj).rest hk) (fun j hj => (b₂ j hj).rest hk)
    (fun j _ e => by obtain ⟨t,u⟩ := second j e; simp [Probe.rest,t,u])
  have eq := (valid_range hx hu hk (hl i) a₁ b₁).gap (valid_range hx hu hk (hl i) a₂ b₂)
    hu hr m (sum_nonneg fun j _ => mul_nonneg (hx j) (incident_nonneg (T j) z))
    l r (F i) z (first i)
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hp (hx i))]
  exact (mul_le_mul_of_nonneg_left eq (mul_nonneg hp (hx i))).trans_eq (by ring)

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}

def make (f : Weights B k V) (M b test cell : Cell B k V → ℝ) : Probe (Cell B k V) :=
  ⟨fun i => M i * test i,fun i => M i * cell i,fun i => f.counter i + b i⟩

theorem get_scores (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (a : Rates) (b : B) (z : Fin k ⊕ V)
    (M mark test cell : Cell B k V → ℝ) (m : Stat) :
    get m (scores N D f a b z M mark test cell) =
      score m N f.x a (line D b z) (f.π b z) (make f M mark test cell) := by
  cases m <;> simp only [get,scores,score,make,Probe.values,Probe.rest,Values.term,
    Weights.u,mul_assoc,mul_one,sub_add_eq_sub_sub]

omit [Fintype B] [Fintype V] in
theorem valid_make {f : Weights B k V} {i : Cell B k V} {M b test cell : Cell B k V → ℝ}
    (hu : 10 ≤ U) (hm : 0 ≤ M i ∧ M i ≤ U) (hb : b i = 0 ∨ b i = 1)
    (hc : (f.counter i : ℝ)+1 ≤ a.K)
    (ht : 0 ≤ test i ∧ test i ≤ 2) (hs : 0 ≤ cell i ∧ cell i ≤ 2) :
    Valid (make f M b test cell) a U i := by
  have e : 2 ≤ U := by linarith
  have pos : 0 ≤ U := by linarith
  have he {v : ℝ} (h : 0 ≤ v ∧ v ≤ 2) : 0 ≤ M i * v ∧ M i * v ≤ U^2 :=
    ⟨mul_nonneg hm.1 h.1,(mul_le_mul hm.2 (h.2.trans e) h.1 pos).trans_eq (sq _).symm⟩
  refine ⟨he ht,he hs,?_⟩
  simp only [make]
  rcases hb with e|e <;> rw [e] <;> exact ⟨by positivity,by linarith⟩

end
end CliqueFreePacking.Sharp.Gap
