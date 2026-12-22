import Conjectures.CliqueFreePackingStopping
import Conjectures.CliqueFreePackingTerminal

/-! A successful prefix up to the first stopping time suffices for
completion. Derive the final matching cuts, rectangle weights and
resource bounds from the errors in the prefix. -/

namespace CliqueFreePacking.Sampling
open Finset Iteration Real Filter
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ} {a Λ θ E : ℝ} {T : ℕ}
    {D : B → Board k V} {x : Cell B k V → ℝ} {b : B}

def raw (D : B → Board k V) (p : ℝ) (x : Cell B k V → ℝ) (b : B) (i : Fin k) (v : V) :=
  if (D b).retained i v then p^2 * x (b,i,v) else 0

private theorem in_box {K I J : Type} {S : Finset K} {r : K → I} {s : K → J}
    {X : Finset I} {Y : Finset J} {t : K} :
    t ∈ box S r s X Y ↔ t ∈ S ∧ r t ∈ X ∧ s t ∈ Y := by simp [box]

theorem box_mass (D : B → Board k V) (p : ℝ) (x : Cell B k V → ℝ) (b : B)
    {X : Finset (Fin k)} {Y : Finset V} (hx : X ⊆ (D b).rows) (hy : Y ⊆ (D b).cols) :
    (∑ t ∈ box (support D b) row col X Y, scaled D p x t) =
      mass (fun i v => k / ((D b).rows.card:ℝ) * raw D p x b i v) X Y := by
  classical
  let S := (X ×ˢ Y).filter fun t => (D b).retained t.1 t.2
  calc
    _ = ∑ t ∈ S, scaled D p x (b,t) := by
      refine sum_bij (fun t _ => t.2) ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨ht,hi,hv⟩ := in_box.mp ht
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hv⟩,(mem_filter.mp ht).2.2.2.2⟩
      · intro t ht u hu he
        exact Prod.ext (((mem_filter.mp (in_box.mp ht).1).2.1).trans
          (mem_filter.mp (in_box.mp hu).1).2.1.symm) he
      · intro t ht
        obtain ⟨hT,hr⟩ := mem_filter.mp ht
        obtain ⟨hi,hv⟩ := mem_product.mp hT
        exact ⟨(b,t),in_box.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,rfl,hx hi,hy hv,hr⟩,hi,hv⟩,rfl⟩
      · rintro ⟨c,i,v⟩ ht
        have he : c = b := (mem_filter.mp (in_box.mp ht).1).2.1
        subst c
        rfl
    _ = _ := by simp only [S,sum_filter,sum_product,scaled,mass,raw,mul_ite,mul_zero]

/-- The trajectories are required only for resources and rectangles
still present at the end. Other boards may have different orders. -/
structure Prefix (a Λ θ E : ℝ) (T : ℕ) (D : B → Board k V) (x : Cell B k V → ℝ)
    (b : B) where
  m : ℕ → ℝ
  w : ℕ → Fin k → V → ℝ
  first : m 0 = k
  last : m T = (D b).rows.card
  orders : ∀ t < T, |m (t+1) / (k * survival θ (t+1)) - m t / (k * survival θ t)| ≤ E
  final_eq : w T = raw D (survival θ T) x b
  rows : ∀ i ∈ (D b).rows, Supplied a Λ θ E T (∑ j ∈ (D b).cols, w T i j)
  cols : ∀ j ∈ (D b).cols, Supplied a Λ θ E T (∑ i ∈ (D b).rows, w T i j)
  start : ∀ i ∈ (D b).rows, ∀ j ∈ (D b).cols, w 0 i j = 1/(k:ℝ)
  step : ∀ X ⊆ (D b).rows, ∀ Y ⊆ (D b).cols, ∀ t < T,
    mass (w (t+1)) X Y ≤ mass (w t) X Y + E * max (X.card : ℝ) Y.card

namespace Prefix

omit [Fintype B] [Fintype V] in
theorem scale (r : Prefix a Λ θ E T D x b) (h : Parameters a Λ θ E T) (hk : 0 < k) :
    Scale k (D b).rows.card (survival θ T) := by
  rw [← r.last]
  exact Scale.of_steps h (by exact_mod_cast hk) r.m r.first r.orders

theorem row_bound (r : Prefix a Λ θ E T D x b) (h : Parameters a Λ θ E T) (hk : 0 < k)
    (i : Fin k) (hi : i ∈ (D b).rows) :
    ∑ t ∈ resource (support D b) row i, scaled D (survival θ T) x t ≤ 2 := by
  classical
  have eq : resource (support D b) row i = box (support D b) row col {i} (D b).cols := by
    ext t
    simp only [resource,box,mem_filter,mem_singleton]
    exact and_congr_right fun ht => (and_iff_left (mem_filter.mp ht).2.2.2.1).symm
  rw [eq,box_mass D _ x b (singleton_subset_iff.mpr hi) (Subset.refl _),mass,
    sum_singleton,← mul_sum,← r.final_eq]
  exact (Scale.resource h (r.scale h hk) (r.rows i hi)).2

theorem col_bound (r : Prefix a Λ θ E T D x b) (h : Parameters a Λ θ E T) (hk : 0 < k)
    (j : V) (hj : j ∈ (D b).cols) :
    ∑ t ∈ resource (support D b) col j, scaled D (survival θ T) x t ≤ 2 := by
  classical
  have eq : resource (support D b) col j = box (support D b) row col (D b).rows {j} := by
    ext t
    simp only [resource,box,mem_filter,mem_singleton]
    exact and_congr_right fun ht => (and_iff_right (mem_filter.mp ht).2.2.1).symm
  rw [eq,box_mass D _ x b (Subset.refl _) (singleton_subset_iff.mpr hj),mass]
  simp only [sum_singleton,← mul_sum,← r.final_eq]
  exact (Scale.resource h (r.scale h hk) (r.cols j hj)).2

theorem critical (r : Prefix a Λ θ E T D x b) (h : Parameters a Λ θ E T) (hk : 0 < k)
    (hx : ∀ t, 0 ≤ x t) (X : Finset (Fin k)) (hX : X ⊆ (D b).rows)
    (Y : Finset V) (hY : Y ⊆ (D b).cols) (hs : X.card + Y.card = (D b).rows.card + 1) :
    1/4 * min X.card Y.card ≤
      ∑ t ∈ box (support D b) row col X Y, scaled D (survival θ T) x t := by
  have hw (i : Fin k) (j : V) : 0 ≤ r.w T i j := by
    rw [r.final_eq,raw]
    split
    · exact mul_nonneg (sq_nonneg _) (hx _)
    · exact le_rfl
  have q := board_iteration h (k:=k) (by exact_mod_cast hk) r.m r.w r.first r.last
    (D b).square.symm r.orders (fun i _ j _ => hw i j) r.rows r.cols r.start r.step
  rw [box_mass D _ x b hX hY,← r.final_eq]
  rw [Nat.cast_min]
  exact q.2 X hX Y hY (by omega)

end Prefix

theorem successful_prefix :
    ∀ᶠ d : ℝ in atTop, ∀ {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
      {k : ℕ} (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B)
      (x : Cell B k V → ℝ) {a θ E : ℝ} {T : ℕ},
      Parameters a (log d) θ E T → FirstStop (log d) θ T →
      (∀ v, ∃! b, v ∈ (D b).part) →
      (∀ b, b ∈ near b) → (∀ b t, b ∈ near t → t ∈ near b) →
      LocalConflicts G D near → CoverMatching G D →
      (∀ b, ((near b).card:ℝ) ≤ 1 + d^3) → 0 < k → (k:ℝ) ≤ d^3 →
      (∀ t, 0 ≤ x t) → (∀ t, d^(3/4:ℝ) * x t ≤ 1) →
      (∀ b, ∀ t ∈ support D b, 0 < x t → ∑ u ∈ conflicts G D near t, x u ≤ log d) →
      (∀ b, Prefix a (log d) θ E T D x b) →
      ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
        (∀ i b, ∃! v, v ∈ P i ∧ v ∈ (D b).part) ∧
        (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u) ∧
        ∀ b i, (D b).old i ∈ P i.val := by
  filter_upwards [terminal] with d done
  intro B V _ _ _ _ k G D near x a θ E T h stop parts self sym loc matching deg hk size hx cell nbr r
  exact done G D near x (survival θ T) parts self sym loc matching deg size
    (fun b => (r b).scale h hk) stop.1 hx cell nbr
    (fun b => (r b).row_bound h hk) (fun b => (r b).col_bound h hk)
    (fun b => (r b).critical h hk hx)

end
end CliqueFreePacking.Sampling
