import Conjectures.RandomGraphRigidity.Closure
import Conjectures.RandomGraphRigidity.LinRank
import Mathlib.Topology.Instances.Matrix

/-!
# Fact 2 and local rigidity

`fact_two` collects the statements of Fact 2.  `locallyRigid_of_isRigid` shows that infinitesimal
rigidity of generic frameworks, which defines `IsRigid`, gives their rigidity in the metric sense.
-/

open Finset Filter Topology

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen InfRigid IsRigid row rk rs clq star Avoids R sqDist)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## Fact 2 -/

/-- **Fact 2.** Let `v ∉ T` be joined to the set `N ⊆ T`.  The new edges increase the rank of a set
of pairs of `T` by at least `min |N| d`, and the rank of the complete graph on `T` by exactly this
number.  The rank of the complete graph is at most `d |T|`.  If `T` is a clique of a closure and
`v` has at least `d` neighbours in `T`, then `T ∪ {v}` is a clique of the closure. -/
theorem fact_two {p : Cfg d V} (hp : IsGen p) {v : V} {T N : Finset V} (hv : v ∉ T) (hN : N ⊆ T) :
    (∀ H ⊆ clq T, rk p H + min #N d ≤ rk p (H ∪ star v N)) ∧
    rk p (clq T ∪ star v N) = rk p (clq T) + min #N d ∧
    rk p (clq T) ≤ d * #T ∧
    ∀ E : Set (Sym2 V), clq T ⊆ {e | row p e ∈ rs p E} → star v N ⊆ {e | row p e ∈ rs p E} →
      d ≤ #N → clq (insert v T) ⊆ {e | row p e ∈ rs p E} := by
  have hvN : v ∉ N := fun h => hv (hN h)
  have hT := CodegreeRigidity.avoids_clq hv
  refine ⟨fun H hH => CodegreeRigidity.rk_star_min hp (hT.mono hH) hvN, le_antisymm ?_
    (CodegreeRigidity.rk_star_min hp hT hvN), ?_, fun E h1 h2 hd e he => ?_⟩
  · have h1 := CodegreeRigidity.rk_star_le p v (clq T) N
    have h2 : rk p (clq T ∪ star v N) ≤ rk p (clq (insert v T)) := by
      refine CodegreeRigidity.rk_mono p ?_
      rintro e (he | ⟨u, hu, rfl⟩)
      · exact CodegreeRigidity.clq_mono (subset_insert v T) he
      · exact CodegreeRigidity.mem_clq.2 ⟨mem_insert_self v T, mem_insert_of_mem (hN hu)⟩
    rw [CodegreeRigidity.rk_clq hp (insert v T), card_insert_of_notMem hv,
      CodegreeRigidity.R_succ, ← CodegreeRigidity.rk_clq hp T] at h2
    have := min_le_right #T d
    omega
  · rw [CodegreeRigidity.rk_clq hp]
    unfold R
    refine (Finset.sum_le_sum fun i _ => min_le_right i d).trans_eq ?_
    rw [sum_const, card_range, smul_eq_mul, mul_comm]
  · have h4 : row p e ∈ rs p (clq T ∪ star v T) := by
      rw [← CodegreeRigidity.rs_clq_insert]; exact CodegreeRigidity.row_mem he
    refine CodegreeRigidity.rs_le (L := rs p E).2 ?_ h4
    rintro f (hf | ⟨u, hu, rfl⟩)
    · exact h1 hf
    · exact CodegreeRigidity.link_clique hp h1 hN hd hv
        (fun u hu => h2 (CodegreeRigidity.mem_star hu)) hu

/-! ## Local rigidity -/

/-- The framework `(G, p)` is locally rigid: every configuration near `p` with the same edge lengths
has the same distances between all pairs of vertices. -/
def LocallyRigid (G : SimpleGraph V) (p : Cfg d V) : Prop :=
  ∀ᶠ q in 𝓝 p, (∀ u v, G.Adj u v → sqDist q u v = sqDist p u v) →
    ∀ u v, sqDist q u v = sqDist p u v

/-- The rank of a set of pairs does not drop near a configuration. -/
theorem eventually_le_rk (p : Cfg d V) (E : Set (Sym2 V)) : ∀ᶠ q in 𝓝 p, rk p E ≤ rk q E := by
  classical
  obtain ⟨Q, hQE, hQ1, hQ2⟩ := exists_basis_finset (row p) (univ.filter fun e => e ∈ E)
  have hE : ((univ.filter fun e => e ∈ E : Finset (Sym2 V)) : Set (Sym2 V)) = E := by ext; simp
  rw [hE] at hQ2
  have hli := (vr_eq_card_iff _ _).1 hQ1.symm
  let A : Cfg d V → Matrix Q (V × Fin d) ℝ := fun q e => row q e
  have hcont : Continuous fun q => (A q * (A q).transpose).det := by
    have hA : Continuous A := by
      refine continuous_pi fun e => ?_
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ u v =>
        change Continuous fun q : Cfg d V => CodegreeRigidity.rowFun q u v
        unfold CodegreeRigidity.rowFun
        fun_prop
    exact (hA.matrix_mul hA.matrix_transpose).matrix_det
  have h1 : (A p * (A p).transpose).det ≠ 0 :=
    (CodegreeRigidity.linearIndependent_iff_det (A p)).1 hli
  filter_upwards [hcont.continuousAt.eventually_ne h1] with q hq
  have h2 : LinearIndependent ℝ fun e : Q => row q e :=
    (CodegreeRigidity.linearIndependent_iff_det (A q)).2 hq
  have h3 := (vr_eq_card_iff (row q) Q).2 h2
  calc rk p E = #Q := by rw [hQ1, hQ2]; rfl
    _ = rk q Q := h3.symm
    _ ≤ rk q E := CodegreeRigidity.rk_mono q fun e he => (mem_filter.1 (hQE he)).2

/-- The generic frameworks of a `d`-rigid graph are locally rigid. -/
theorem locallyRigid_of_isRigid {G : SimpleGraph V} (h : IsRigid d G) {p : Cfg d V}
    (hp : IsGen p) : LocallyRigid G p := by
  have hr := (CodegreeRigidity.isRigid_iff_rk G hp).1 h
  have hmid : Tendsto (fun q : Cfg d V => (2⁻¹ : ℝ) • (p + q)) (𝓝 p) (𝓝 p) := by
    have h1 : Continuous fun q : Cfg d V => (2⁻¹ : ℝ) • (p + q) := by fun_prop
    have h2 := h1.tendsto p
    rwa [← two_smul ℝ p, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h2
  filter_upwards [hmid.eventually (eventually_le_rk p G.edgeSet)] with q hq hlen
  set m : Cfg d V := (2⁻¹ : ℝ) • (p + q) with hm
  have key : ∀ u v, (m u - m v) ⬝ᵥ ((q - p) u - (q - p) v) = (sqDist q u v - sqDist p u v) / 2 := by
    intro u v
    simp only [sqDist, dotProduct, hm, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : rs m G.edgeSet = rs m Set.univ := by
    refine CodegreeRigidity.rs_eq_of_rk (Set.subset_univ _) (le_trans ?_ hq)
    rw [hr, ← rk_univ hp]
    exact CodegreeRigidity.rk_le_gen hp m _
  have h2 : InfRigid G m := by
    rw [CodegreeRigidity.infRigid_iff_mem, h1]
    exact fun u v => CodegreeRigidity.row_mem trivial
  intro u v
  have h3 := h2 (q - p) (fun a b hab => by rw [key, hlen a b hab, sub_self, zero_div]) u v
  rw [key] at h3
  linarith

end RandomGraphRigidity
