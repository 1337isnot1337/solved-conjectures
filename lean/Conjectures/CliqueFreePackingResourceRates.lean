import Conjectures.CliqueFreePackingDeviations

/-!
# Maximum and probability-weighted changes at one resource

The two kinds of flags use separate bounds for the maximum. For
the total, sum over the read sets at each affected endpoint.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    {p μ P Λ Z θ τ : ℝ}

structure Budget (q c : I → ℝ) (C S : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  cap : ∀ i, c i ≤ C
  rate : ∑ i, q i * c i ≤ S

omit [DecidableEq I] in
theorem Budget.scale {q c : I → ℝ} {C S K : ℝ} (b : Budget q c C S) (h : 0 ≤ K) :
    Budget q (fun i => K*c i) (K*C) (K*S) := by
  refine ⟨fun i => mul_nonneg h (b.nonneg i),
    fun i => mul_le_mul_of_nonneg_left (b.cap i) h,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b.rate h)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

omit [Fintype I] in
private theorem sum_union_bound {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (X Y : Finset I) :
    ∑ i ∈ X ∪ Y, q i ≤ (∑ i ∈ X, q i) + ∑ i ∈ Y, q i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hq _)

omit [DecidableEq I] [Fintype I] [Fintype A] in
private theorem incident_right (X : Finset A) (Y : Finset I) (i : I) :
    incident (X.disjSum Y) (.inr i) = incident Y i := by
  simp only [incident,inr_mem_disjSum]

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B}
    {q x : Cell B k V → ℝ} {R : Finset (Cell B k V)}
    {T : Cell B k V → Finset (Cell B k V)}

structure Site (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (R : Finset (Cell B k V)) (T : Cell B k V → Finset (Cell B k V))
    (q x : Cell B k V → ℝ) (θ τ p μ Λ : ℝ) : Prop where
  proposals : ProposalBounds G D x q θ τ
  sub : R ⊆ support D t
  other : Other D q θ R T
  disjoint : Set.PairwiseDisjoint (↑R) T
  hp : 0 ≤ p
  hμ : 0 ≤ μ
  hΛ : 0 ≤ Λ
  hx : ∀ i, 0 ≤ x i
  cap : ∀ i ∈ R, x i ≤ μ
  light : ∀ i ∈ support D i.1, load (boardNeighbors G D) x i ≤ Λ
  mass : p * (∑ i ∈ R, x i) ≤ 2
  row : ∀ i ∈ support D i.1, p*(∑ j ∈ rowSet D i, x j) ≤ 2
  col : ∀ i ∈ support D i.1, p*(∑ j ∈ colSet D i, x j) ≤ 2

theorem Site.active (s : Site G D t R T q x θ τ p μ Λ) (i) (hi : i ∈ R) :
    i ∈ support D i.1 := (s.other i hi).2.1 (s.other i hi).1

theorem Site.total (s : Site G D t R T q x θ τ p μ Λ) :
    (p*∑ i ∈ R, x i) + (p*∑ i ∈ R, x i*load (boardNeighbors G D) x i) ≤ 2+2*Λ := by
  have h := sum_le_sum (s:=R) fun i hi =>
    mul_le_mul_of_nonneg_left (s.light i (s.active i hi)) (s.hx i)
  rw [← sum_mul] at h
  exact add_le_add s.mass (by
    exact le_trans (mul_le_mul_of_nonneg_left h s.hp) (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right s.mass s.hΛ))

variable [DecidableEq B] [DecidableEq V]

theorem Site.both_rate (s : Site G D t R T q x θ τ p μ Λ)
    {i} (hi : i ∈ support D i.1) :
    ∑ a ∈ both D i, q a ≤ 2*θ := by
  refine (sum_union_bound s.proposals.q_nonneg _ _).trans ?_
  rw [s.proposals.row i hi,s.proposals.col i hi,two_mul]

theorem Site.restoration_budget (s : Site G D t R T q x θ τ p μ Λ) :
    Budget q (influence R (boardNeighbors G D) T (both D) x p)
      (μ*(p+4)) (2*θ*(2+2*Λ)) := by
  refine ⟨influence_nonneg s.hx s.hp,restoration_cap s.proposals.matching s.sub s.disjoint
    s.hp s.hμ s.hx s.cap s.row s.col,?_⟩
  refine le_trans (influence_rate s.hp s.hx ?_ ?_)
    (mul_le_mul_of_nonneg_left s.total (mul_nonneg (by norm_num) s.proposals.theta))
  · intro i hi
    rw [(s.other i hi).2.2]
    linarith only [s.proposals.theta]
  exact fun _ _ _ hj => s.both_rate (neighbor_mem hj)

def nextCap (μ p P Λ : ℝ) := max (μ*(2*p*P)) (μ*(2*p+(p*Λ+4)))

def totalRate (Z θ τ Λ : ℝ) := (Z+(τ*Λ+2*θ))*(2+2*Λ)

theorem Site.joint_budget (s : Site G D t R T q x θ τ p μ Λ)
    {J : Cell B k V → Finset A} {v : A → ℝ}
    (count : ∀ a, readsCount (support D t) J a ≤ P)
    (weight : ∀ a, ∑ i, x i * incident (J i) a ≤ P)
    (hZ : 0 ≤ Z) (rate : ∀ i, ∑ a ∈ J i, v a ≤ Z) :
    let N := boardNeighbors G D
    Budget (Sum.elim v q) (influence R N (endpoint J N T) (endpoint J N (both D)) x p)
      (nextCap μ p P Λ) (totalRate Z θ τ Λ) := by
  intro N
  refine ⟨influence_nonneg s.hx s.hp,?_,?_⟩
  · intro a
    cases a with
    | inl b =>
      have h := adjustment_cap s.proposals.matching s.sub s.hp s.hμ s.hx s.cap b (count b) (weight b)
      refine le_trans ?_ (le_max_left _ _)
      simpa only [influence,firstCost,secondCost,endpoint,incident,inl_mem_disjSum] using h
    | inr b =>
      have h := proposal_cap s.proposals.matching s.sub s.disjoint s.hp s.hμ s.hΛ
        s.hx s.cap s.light s.row s.col b
      refine le_trans ?_ (le_max_right _ _)
      simpa only [influence,firstCost,secondCost,endpoint,incident_right] using h
  have h₀ := add_nonneg hZ (add_nonneg (mul_nonneg s.proposals.tau s.hΛ)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.proposals.theta))
  have at_cell (i) (hi : i ∈ support D i.1) (U : Cell B k V → Finset (Cell B k V))
      (h : ∑ a ∈ U i, q a ≤ 2*θ) :
      ∑ a ∈ endpoint J N U i, Sum.elim v q a ≤ Z+(τ*Λ+2*θ) := by
    rw [endpoint,sum_disjSum]
    refine add_le_add (rate i) ((sum_union_bound s.proposals.q_nonneg _ _).trans
      (add_le_add ?_ h))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.light i hi) s.proposals.tau)
    rw [load,mul_sum]
    exact sum_le_sum fun j _ => s.proposals.dom j
  refine le_trans (influence_rate s.hp s.hx ?_ ?_) (mul_le_mul_of_nonneg_left s.total h₀)
  · intro i hi
    refine at_cell i (s.active i hi) T ?_
    rw [(s.other i hi).2.2]
    linarith only [s.proposals.theta]
  exact fun _ _ j hj => at_cell j (neighbor_mem hj) (both D) (s.both_rate (neighbor_mem hj))

end
end CliqueFreePacking.Drift
