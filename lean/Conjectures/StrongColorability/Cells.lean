import Conjectures.StrongColorability.Fixed

/-!
# The random inputs at the cells

All random inputs sit at the cells: a rounding of the weights to a grid, the slots, a color and a
thinning. The selected set is defined from them. Its decision at a vertex reads only the inputs in a ball
of bounded radius in the graph on the cells, and the selection probabilities are continuous in the
weights.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

/-- A probability in a finite product space. -/
def prob {ι Ω : Type} [Fintype ι] [Fintype Ω] (μ : ι → Ω → ℝ) (A : (ι → Ω) → Prop) : ℝ :=
  ∑ ω, (∏ i, μ i (ω i)) * if A ω then 1 else 0

lemma prob_eq_Ex {ι Ω : Type} [Fintype ι] [Fintype Ω] (μ : ι → Ω → ℝ) (A : (ι → Ω) → Prop) :
    prob μ A = Ex μ fun ω => if A ω then (1 : ℝ) else 0 := rfl

/-- The inputs at a cell: rounding, slots, a color and thinning. -/
abbrev Inp (V : Type) (s C N : ℕ) : Type := (V → Fin (N + 1)) × (Fin s → V) × Fin C × (V → Bool)

section Construct
variable {V ι : Type} [Fintype V] [Fintype ι] {s C N : ℕ}

/-- The law of the inputs. -/
def law (cell : ι → Finset V) (N : ℕ) (w : V → ℝ) (θ : V → ℝ) : ι → Inp V s C N → ℝ :=
  pairW (piW fun _ v => tent N (w v)) (pairW (piW fun i k => slotP (s := s) cell (i, k))
    (pairW (unifW ι C) (piW fun _ v b => if b then θ v else 1 - θ v)))

/-- The rounded weight. -/
def rnd (cell : ι → Finset V) (g : ι → V → Fin (N + 1)) : V → ℝ :=
  glue cell fun i v => ((g i v : ℕ) : ℝ) / N

/-- The selected set. -/
def pick (G : SimpleGraph V) (cell : ι → Finset V)
    (f : SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s))
    (g : ι → V → Fin (N + 1)) (X : ι × Fin s → V) (col : ι → Fin C) : Finset V :=
  picked X (f (slotG G cell X) (slotW cell (rnd cell g) X) col)

/-- The selected set after thinning. -/
def sel (G : SimpleGraph V) (cell : ι → Finset V)
    (f : SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s))
    (ω : ι → Inp V s C N) : Finset V :=
  (pick G cell f (fun i => (ω i).1) (fun a => (ω a.1).2.1 a.2) fun i => (ω i).2.2.1).filter
    fun v => ∃ i, v ∈ cell i ∧ (ω i).2.2.2 v = true

omit [Fintype ι] in
lemma law_prob {cell : ι → Finset V} (hc : ∀ i, 0 < (cell i).card) (hC : 0 < C) {w θ : V → ℝ}
    (w0 : ∀ v, 0 ≤ w v) (w1 : ∀ v, w v ≤ 1) (t0 : ∀ v, 0 ≤ θ v) (t1 : ∀ v, θ v ≤ 1) :
    IsProb (law (s := s) (C := C) cell N w θ) := by
  refine pairW_prob (piW_prob fun _ => ⟨fun v k => tent_nonneg _ _ _, fun v => tent_sum (w0 v) (w1 v)⟩)
    (pairW_prob (piW_prob fun i => ⟨fun k v => (slotP_prob (s := s) hc).nonneg _ _,
      fun k => (slotP_prob (s := s) hc).total (i, k)⟩)
    (pairW_prob (unifW_prob hC) (piW_prob fun _ => ⟨fun v b => ?_, fun v => ?_⟩)))
  · split_ifs
    · exact t0 v
    · linarith [t1 v]
  · rw [Fintype.sum_bool]; simp

lemma Ex_law (cell : ι → Finset V) (w θ : V → ℝ) (F : (ι → Inp V s C N) → ℝ) :
    Ex (law (s := s) (C := C) cell N w θ) F =
      Ex (fun p : ι × V => tent N (w p.2)) fun g => Ex (slotP (s := s) cell) fun X =>
        Ex (unifW ι C) fun col =>
          Ex (fun (p : ι × V) (b : Bool) => if b then θ p.2 else 1 - θ p.2) fun t =>
            F fun i => (fun v => g (i, v), fun k => X (i, k), col i, fun v => t (i, v)) := by
  unfold law
  simp only [Ex_pairW, Ex_piW]

/-- **Locality of the selection.** -/
lemma sel_local {G : SimpleGraph V} {cell : ι → Finset V}
    (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j) {R : ℕ} {Sh : Type}
    {f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s)}
    (loc : LocalRule R f)
    (pit : ∀ G w, Parted G → (∀ a, 0 ≤ w a) → ∀ c col, Pit G w (f c G w col)) (c : Sh) {i : ι}
    {v : V} (hv : v ∈ cell i) {ω ω' : ι → Inp V s C N}
    (e : ∀ j ∈ ball (cellG G cell) (R + 1) i, ω j = ω' j) :
    v ∈ sel G cell (f c) ω ↔ v ∈ sel G cell (f c) ω' := by
  have rn : ∀ g : ι → V → Fin (N + 1), ∀ v, 0 ≤ rnd cell g v := fun g v => by
    unfold rnd glue; split_ifs <;> positivity
  have hP := fun ω : ι → Inp V s C N => pit (slotG G cell fun a => (ω a.1).2.1 a.2)
    (slotW cell (rnd cell fun i => (ω i).1) fun a => (ω a.1).2.1 a.2) slotG_parted
    (slotW_nonneg (rn _)) c fun i => (ω i).2.2.1
  have h0 := e i self_mem_ball
  unfold sel
  rw [mem_filter, mem_filter]
  refine and_congr ?_ ?_
  · unfold pick
    rw [picked_mem hdis (hP ω) hv, picked_mem hdis (hP ω') hv]
    have : f c (slotG G cell fun a => (ω a.1).2.1 a.2)
        (slotW cell (rnd cell fun i => (ω i).1) fun a => (ω a.1).2.1 a.2) (fun i => (ω i).2.2.1) i =
        f c (slotG G cell fun a => (ω' a.1).2.1 a.2)
        (slotW cell (rnd cell fun i => (ω' i).1) fun a => (ω' a.1).2.1 a.2)
          (fun i => (ω' i).2.2.1) i := by
      refine loc c _ _ _ _ _ _ (cellG G cell) i slotG_parted slotG_parted pg_slotG pg_slotG
        fun j hj => ?_
      have hj' : ω j = ω' j := e j (ball_mono le_rfl (Nat.le_succ R) hj)
      refine slot_agree (fun k hk a => ?_) (fun u hu => ?_) ?_
      · show (ω k).2.1 a = (ω' k).2.1 a
        rw [e k (ball_trans hj hk)]
      · unfold rnd
        rw [glue_eq hdis _ hu, glue_eq hdis _ hu]
        simp only [hj']
      · show (ω j).2.2.1 = (ω' j).2.2.1
        rw [hj']
    rw [this]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    show (ω i).2.1 k = v ↔ (ω' i).2.1 k = v
    rw [h0]
  · refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [hdis j i v hj hv, h0]

/-- The reciprocal size of the cell of a vertex. -/
def inv (cell : ι → Finset V) : V → ℝ := glue cell fun i _ => 1 / (cell i).card

lemma sum_inv {cell : ι → Finset V} (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j)
    (w : V → ℝ) : ∑ i, (∑ v ∈ cell i, w v) / (cell i).card = ∑ v, w v * inv cell v := by
  rw [sum_cells hdis _ fun v hv => by rw [inv, glue_off _ hv, mul_zero]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun v hv => ?_
  rw [inv, glue_eq hdis _ hv, mul_one_div]

/-- The selection probability before thinning, averaged over the shared choices. -/
def rate (G : SimpleGraph V) (cell : ι → Finset V) (N : ℕ) {Sh : Type} [Fintype Sh]
    (f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s))
    (w : V → ℝ) (v : V) : ℝ :=
  av fun c => Ex (fun p : ι × V => tent N (w p.2)) fun g => Ex (slotP (s := s) cell) fun X =>
    Ex (unifW ι C) fun col =>
      if v ∈ pick G cell (f c) (fun i v => g (i, v)) X col then (1 : ℝ) else 0

lemma rate_continuous (G : SimpleGraph V) (cell : ι → Finset V) (N : ℕ) {Sh : Type} [Fintype Sh]
    (f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s)) :
    Continuous (rate G cell N f) := by
  refine continuous_pi fun v => ?_
  unfold rate av
  refine (continuous_finsetSum _ fun c _ => ?_).div_const _
  unfold Ex
  refine continuous_finsetSum _ fun g _ => Continuous.mul ?_ continuous_const
  unfold wt
  exact continuous_finsetProd _ fun p _ => (tent_continuous N _).comp (continuous_apply p.2)

end Construct

end
end StrongColorability
