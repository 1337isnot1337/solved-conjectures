import Conjectures.JointWordObserve

/-! A conditional history state. The masses are fixed by the history.
The finite sample space contains only the fresh split residues. No
choice of ordering on the countable set of slots is needed. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {P Q Ω G : Type*} {x : P → ℝ}

theorem pool_total (hs : HasSum x 1) {i j : P} (hij : i ≠ j) :
    HasSum (pool i j x) 1 := by
  have h1 : HasSum (spike i (x j)) (x j) := hasSum_ite_eq _ _
  have h2 : HasSum (spike j (x j)) (x j) := hasSum_ite_eq _ _
  have he : (fun t => x t + spike i (x j) t - spike j (x j) t) = pool i j x := by
    funext t
    by_cases hi : t = i
    · simp [pool,spike,hi,hij]
    by_cases hj : t = j
    · simp [pool,spike,hj,hij.symm]
    simp [pool,spike,hi,hj]
  have hh := (hs.add h1).sub h2
  rwa [he,add_sub_cancel_right] at hh

theorem branch_total (hs : HasSum x 1) (i : P) (a : ℝ) :
    HasSum (branch i a x) 1 := by
  let f := fun t => branch i a x t - spike none a t
  have hz (t : Option P) (ht : t ∉ Set.range some) : f t = 0 := by
    cases t with
    | none => simp [f,branch,spike]
    | some t => exact (ht ⟨t,rfl⟩).elim
  have hh : HasSum f (1-a) := by
    apply (Option.some_injective P).hasSum_iff hz |>.mp
    have h1 : HasSum (spike i a) a := hasSum_ite_eq _ _
    simpa [f,Function.comp_def,branch,spike] using hs.sub h1
  have h2 : HasSum (spike (none : Option P) a) a := by
    have hu : spike (none : Option P) a = fun t => if t = none then a else 0 := by
      funext t
      cases t <;> simp [spike]
    rw [hu]
    exact hasSum_ite_eq _ _
  simpa only [f,sub_add_cancel] using hh.add h2

structure Trace (P Ω G : Type*) [Fintype Ω] [AddCommGroup G] where
  x : P → ℝ
  X : Ω → P → G
  S : Finset P
  seed : ℝ
  nonneg : ∀ i, 0 ≤ x i
  total : HasSum x 1
  cluster : Cluster X S
  captured : seed ≤ ∑ i ∈ S, x i

variable [Fintype Ω] [AddCommGroup G]

def Trace.start (x : P → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1) (r : P → G) (i : P) :
    Trace P Unit G where
  x := x
  X _ := r
  S := {i}
  seed := x i
  nonneg := hx
  total := hs
  cluster := single_cluster _ _
  captured := by simp

variable (T : Trace P Ω G)

def Trace.mass := ∑ i ∈ T.S, T.x i

theorem Trace.mass_le : T.mass ≤ 1 := by
  rw [Trace.mass,← T.total.tsum_eq]
  exact T.total.summable.sum_le_tsum T.S (fun i _ => T.nonneg i)

def Trace.merge {i j : P} (hij : i ≠ j) : Trace P Ω G where
  x := pool i j T.x
  X w := pool i j (T.X w)
  S := T.S.image (joinedSlot i j)
  seed := T.seed
  nonneg t := by
    unfold pool
    split
    · exact add_nonneg (T.nonneg _) (T.nonneg _)
    split
    · exact le_rfl
    exact T.nonneg _
  total := pool_total T.total hij
  cluster := T.cluster.pool hij
  captured := by
    rw [pool_sum _ hij]
    exact T.captured.trans (le_add_of_nonneg_right (gain_range T.S T.nonneg T.total i j).1)

theorem Trace.merge_mass {i j : P} (hij : i ≠ j) :
    (T.merge hij).mass = T.mass + gain T.x T.S i j := pool_sum T.x hij T.S

def Trace.relabel (e : P ≃ Q) : Trace Q Ω G where
  x := T.x ∘ e.symm
  X w := T.X w ∘ e.symm
  S := T.S.map e.toEmbedding
  seed := T.seed
  nonneg i := T.nonneg _
  total := e.symm.hasSum_iff.mpr T.total
  cluster := T.cluster.relabel e
  captured := by simpa using T.captured

theorem Trace.relabel_mass (e : P ≃ Q) : (T.relabel e).mass = T.mass := by
  simp [Trace.mass,Trace.relabel]

variable [Fintype G]

def Trace.split (i : P) (a : ℝ) (ha : a ∈ Set.Icc 0 (T.x i)) :
    Trace (Option P) (Ω × G) G where
  x := branch i a T.x
  X := branched i T.X
  S := children i T.S
  seed := T.seed
  nonneg t := by
    cases t with
    | none => exact ha.1
    | some t =>
      by_cases ht : t = i
      · simpa [ht,branch,spike] using ha.2
      simpa [branch,spike,ht] using T.nonneg t
  total := branch_total T.total i a
  cluster := T.cluster.branch i
  captured := by rw [children_sum]; exact T.captured

theorem Trace.split_mass (i : P) (a : ℝ) (ha : a ∈ Set.Icc 0 (T.x i)) :
    (T.split i a ha).mass = T.mass := children_sum T.x a i T.S

end
end FerayNonpower.Joint
