import Conjectures.CliqueFreePackingOneStep

/-!
# Following the resources of a successful prefix

Each surviving row or column has a history through every earlier
board. The same holds for every rectangle of the final board.
The resource inequalities are evaluated on the supports at each
time, including changes to the conflict neighborhoods.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Iteration
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {x : Cell B k V → ℝ}
    {t : B} {K θ Λ μ g E : ℝ} {T : ℕ}

private theorem in_box {I J F : Type} {S : Finset I} {a : I} {X : Finset J} {Y : Finset F}
    {f : I → J} {j : I → F} :
    a ∈ box S f j X Y ↔ a ∈ S ∧ f a ∈ X ∧ j a ∈ Y := mem_filter

theorem raw_row (p : ℝ) (x : Cell B k V → ℝ) {i : Fin k} (hi : i ∈ (D t).rows) :
    ∑ j ∈ (D t).cols, raw D p x t i j =
      p*mass p (resource (support D t) row i) x := by
  have eq : resource (support D t) row i = box (support D t) row col {i} (D t).cols := by
    ext a
    rw [resource_iff,in_box,mem_singleton]
    exact and_congr_right fun ha => (and_iff_left (supported_iff.mp ha).2.2.1).symm
  rw [mass,eq,← mul_assoc,← sq,mul_sum,raw_box _ _ _ _ (singleton_subset_iff.mpr hi)
    (Subset.refl _),CliqueFreePacking.mass,sum_singleton]

theorem raw_col (p : ℝ) (x : Cell B k V → ℝ) {j : V} (hj : j ∈ (D t).cols) :
    ∑ i ∈ (D t).rows, raw D p x t i j =
      p*mass p (resource (support D t) col j) x := by
  have eq : resource (support D t) col j = box (support D t) row col (D t).rows {j} := by
    ext a
    rw [resource_iff,in_box,mem_singleton]
    exact and_congr_right fun ha => (and_iff_right (supported_iff.mp ha).2.1).symm
  rw [mass,eq,← mul_assoc,← sq,mul_sum,raw_box _ _ _ _ (Subset.refl _)
    (singleton_subset_iff.mpr hj),CliqueFreePacking.mass]
  simp only [sum_singleton]

def InitialLine (G : SimpleGraph V) (D : B → Board k V) (x : Cell B k V → ℝ)
    (K Λ g : ℝ) (R : Finset (Cell B k V)) :=
  mass 1 R x = 1 ∧ score K 1 (boardNeighbors G D) R x ≤ Λ / (1000 * exp (2*(g+1)))

structure Start (G : SimpleGraph V) (D : B → Board k V) (x : Cell B k V → ℝ)
    (K Λ g : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  order : ∀ t, (D t).rows.card = k
  uniform : ∀ t, ∀ i ∈ (D t).rows, ∀ j ∈ (D t).cols, raw D 1 x t i j = 1/(k:ℝ)
  rows : ∀ t, ∀ i ∈ (D t).rows, InitialLine G D x K Λ g (resource (support D t) row i)
  cols : ∀ t, ∀ j ∈ (D t).cols, InitialLine G D x K Λ g (resource (support D t) col j)

structure History (G : SimpleGraph V) (D : ℕ → B → Board k V) (x : ℕ → Cell B k V → ℝ)
    (K θ Λ μ g E : ℝ) (T : ℕ) : Prop where
  start : Start G (D 0) (x 0) K Λ g
  step : ∀ n < T, Step G (D n) (D (n+1)) (x n) (x (n+1)) K θ (survival θ n) Λ μ g E

namespace History

variable {D : ℕ → B → Board k V} {x : ℕ → Cell B k V → ℝ}
    (h : History G D x K θ Λ μ g E T)
include h

theorem nonneg {n : ℕ} (hn : n ≤ T) (i) : 0 ≤ x n i := by
  cases n with
  | zero => exact h.start.nonneg i
  | succ n => exact ((h.step n hn).cells i).1

theorem subsets (t : B) {n : ℕ} (hn : n ≤ T) :
    (D T t).rows ⊆ (D n t).rows ∧ (D T t).cols ⊆ (D n t).cols := by
  induction hn using Nat.decreasingInduction with
  | self => exact ⟨Subset.refl _,Subset.refl _⟩
  | of_succ n hn ih =>
    exact ⟨ih.1.trans ((h.step n hn).rows t),ih.2.trans ((h.step n hn).cols t)⟩

theorem line {I : Type} (proj : Cell B k V → I) (a : I) (hK : 0 < K) (ht : θ < 1)
    (first : InitialLine G (D 0) (x 0) K Λ g (resource (support (D 0) t) proj a))
    (steps : ∀ n < T, LineStep G (D n) (D (n+1)) t (x n) (x (n+1)) K θ (survival θ n) Λ g E proj a) :
    Supplied (2*(g+1)) Λ θ E T
      (survival θ T * mass (survival θ T) (resource (support (D T) t) proj a) (x T)) := by
  let R := fun n => resource (support (D n) t) proj a
  let N := fun n => boardNeighbors G (D n)
  let W := fun n => mass (survival θ n) (R n) (x n)
  let F := fun n => score K (survival θ n) (N n) (R n) (x n)
  let Y := fun n => survival θ n * ∑ i ∈ R n, x n i * load (N n) (x n) i
  have hp (n) : 0 ≤ survival θ n := pow_nonneg (sub_pos.mpr ht).le _
  refine ⟨W,F,Y,⟨?_,?_,?_,?_,?_⟩,rfl⟩
  · simpa only [W,R,survival,pow_zero] using first.1
  · simpa only [F,N,R,survival,pow_zero] using first.2
  · intro n hn
    exact mul_nonneg (hp n) (sum_nonneg fun i _ =>
      add_nonneg (entropy_nonneg hK (h.nonneg hn i)) (mul_nonneg (h.nonneg hn i)
        (sum_nonneg fun j _ => h.nonneg hn j)))
  · intro n hn
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      le_add_of_nonneg_left (entropy_nonneg hK (h.nonneg hn.le i))) (hp n)
  intro n hn
  have eq : survival θ (n+1) = survival θ n * (1-θ) := pow_succ _ _
  unfold W F Y
  rw [eq]
  exact steps n hn

theorem prefixOfSteps (hK : 0 < K) (ht : θ < 1) (t : B) :
    Nonempty (Prefix (2*(g+1)) Λ θ E T (D T) (x T) t) := by
  let m := fun n => ((D n t).rows.card:ℝ)
  let w := fun n => raw (D n) (survival θ n) (x n) t
  refine ⟨⟨m,w,by unfold m; rw [h.start.order t],
    rfl,?_,rfl,?_,?_,?_,?_⟩⟩
  · intro n hn
    rw [show survival θ (n+1) = survival θ n * (1-θ) from pow_succ _ _]
    exact (h.step n hn).order t
  · intro i hi
    unfold w
    rw [raw_row _ _ hi]
    exact h.line row i hK ht (h.start.rows t i ((h.subsets t (Nat.zero_le _)).1 hi))
      (fun n hn => (h.step n hn).row_step t i ((h.subsets t hn).1 hi))
  · intro j hj
    unfold w
    rw [raw_col _ _ hj]
    exact h.line col j hK ht (h.start.cols t j ((h.subsets t (Nat.zero_le _)).2 hj))
      (fun n hn => (h.step n hn).col_step t j ((h.subsets t hn).2 hj))
  · intro i hi j hj
    obtain ⟨hr,hc⟩ := h.subsets t (Nat.zero_le T)
    simpa only [w,survival,pow_zero] using h.start.uniform t i (hr hi) j (hc hj)
  intro X hx Y hy n hn
  obtain ⟨hr,hc⟩ := h.subsets t hn
  unfold w
  rw [show survival θ (n+1) = survival θ n * (1-θ) from pow_succ _ _]
  exact (h.step n hn).rectangle t X (hx.trans hr) Y (hy.trans hc)


theorem parts (t : B) {n : ℕ} (hn : n ≤ T) : (D n t).part = (D 0 t).part := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((h.step n hn).parts t).trans (ih (Nat.le_of_succ_le hn))

theorem finished {δ : ℝ} (hK : 0 < K) (ht : θ < 1) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hΛ : Λ = log δ) (hμ : δ^(3/4:ℝ)*μ ≤ 1) :
    Finished (2*(g+1)) δ θ E T G (fun t => (D 0 t).part) (D T) (x T) := by
  subst Λ
  refine ⟨fun t => h.parts t le_rfl,?_,h.nonneg le_rfl,?_,?_,fun t => h.prefixOfSteps hK ht t⟩
  · cases T with
    | zero => exact False.elim (lt_irrefl _ hT)
    | succ n => exact (h.step n (Nat.lt_succ_self n)).safe
  · intro i
    cases T with
    | zero => exact False.elim (lt_irrefl _ hT)
    | succ n =>
      obtain ⟨nn,_,cap⟩ := (h.step n (Nat.lt_succ_self n)).cells i
      rcases nn.eq_or_lt with e|e
      · rw [← e,mul_zero]
        exact zero_le_one
      have nonneg : 0 ≤ δ^(3/4:ℝ) := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (cap e).1 nonneg) hμ
  intro t i _ hi
  cases T with
  | zero => exact False.elim (lt_irrefl _ hT)
  | succ n => exact (((h.step n (Nat.lt_succ_self n)).cells i).2.2 hi).2

end History

end
end CliqueFreePacking.Drift
