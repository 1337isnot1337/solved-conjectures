import Conjectures.CliqueFreePackingSharpProposals

/-! A group meets a given board at most once. Cells erased by a large
group draw account for at most U further reads on that board, and
their total weight over all boards is bounded by U R. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} {s g U R μ p : ℝ}

private theorem read_load (hx : ∀ i, 0 ≤ x i) (X Y : Finset I) {v : I → ℝ} {C : ℝ}
    (hb : ∀ j, ∑ i ∈ X, (if j ∈ N i then v i else 0) ≤ C) :
    ∑ i ∈ X, v i * load N x i Y ≤ mass x Y * C := by
  simp only [load_sum,mul_sum,mass,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_left (hb j) (hx j))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by split <;> simp [mul_comm]

theorem Groups.group_mass (h : Groups N x s g F) (hx : ∀ i, 0 ≤ x i)
    (light : ∀ i, mass x (N i) ≤ R) (a : ↥F) : mass x a.val ≤ R := by
  obtain ⟨i,hi⟩ := (h.eligible _ a.property).center
  exact (mass_mono hx hi).trans (light i)

omit [DecidableEq I] in
private theorem reads_sum {A : Type} (X : Finset I) (J : I → Finset A) (a : A) :
    readsCount X J a = ∑ i ∈ X, incident (J i) a := by
  simp only [readsCount,incident,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [DecidableEq I] in
private theorem single_read {A : Type} (X : Finset I) (J : I → Finset A) (a : A)
    (h : ∀ i ∈ X, ∀ k ∈ X, a ∈ J i → a ∈ J k → i = k) :
    readsCount X J a ≤ 1 := by
  have single : (X.filter fun i => a ∈ J i).card ≤ 1 := by
    refine card_le_one.mpr fun i hi k hk => ?_
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    obtain ⟨hk,e'⟩ := mem_filter.mp hk
    exact h i hi k hk e e'
  unfold readsCount
  exact_mod_cast single

theorem Groups.board_member (h : Groups N x s g F) (X : Finset I)
    (sym : ∀ i j, j ∈ N i → i ∈ N j) (dis : Set.PairwiseDisjoint (↑X) N) (a : ↥F) :
    readsCount X (memberOf F) a ≤ 1 := by
  obtain ⟨j,hj⟩ := (h.eligible _ a.property).center
  refine single_read _ _ _ fun i hi k hk e e' => ?_
  by_contra ne
  exact disjoint_left.mp (dis hi hk ne) (sym _ _ (hj (mem_memberOf.mp e)))
    (sym _ _ (hj (mem_memberOf.mp e')))

theorem Groups.board_reads (h : Groups N x s g F) (hx : ∀ i, 0 ≤ x i)
    (light : ∀ i, mass x (N i) ≤ R) (hr : 0 < R) (hu : 0 < U)
    (X : Finset I) (sym : ∀ i j, j ∈ N i → i ∈ N j)
    (dis : Set.PairwiseDisjoint (↑X) N) (a : ↥F) :
    readsCount X (affectedBy N x U R F) a ≤ 1+U := by
  have start := h.board_member X sym dis a
  rw [reads_sum] at start
  have le (j : I) : ∑ i ∈ X, (if j ∈ N i then (1:ℝ) else 0) ≤ 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have one : (X.filter fun i => j ∈ N i).card ≤ 1 := by
      refine card_le_one.mpr fun i hi k hk => ?_
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      obtain ⟨hk,e'⟩ := mem_filter.mp hk
      exact by_contra fun ne => disjoint_left.mp (dis hi hk ne) e e'
    exact_mod_cast one
  have bound := read_load hx X a.val le
  simp only [one_mul,mul_one] at bound
  rw [reads_sum]
  refine (sum_le_sum fun i _ => incident_bound hx hr hu a i).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add start ((mul_le_mul_of_nonneg_left (bound.trans (h.group_mass hx light a))
    (by positivity : 0 ≤ U/R)).trans_eq (div_mul_cancel₀ _ hr.ne'))

theorem Groups.read_weight (h : Groups N x s g F) (hx : ∀ i, 0 ≤ x i)
    (light : ∀ i, mass x (N i) ≤ R) (hr : 0 < R) (hu : 0 < U)
    (X : Finset I) (sym : ∀ i j, j ∈ N i → i ∈ N j) (a : ↥F) :
    ∑ i ∈ X, x i * incident (affectedBy N x U R F i) a ≤ R+U*R := by
  have start : ∑ i ∈ X, x i * incident (memberOf F i) a ≤ R := by
    simp only [incident,mul_ite,mul_one,mul_zero,← sum_filter]
    refine (mass_mono hx ?_).trans (h.group_mass hx light a)
    exact fun _ hi => mem_memberOf.mp (mem_filter.mp hi).2
  have le (j : I) : ∑ i ∈ X, (if j ∈ N i then x i else 0) ≤ R := by
    rw [← sum_filter]
    exact (mass_mono hx (fun _ hi => sym _ _ (mem_filter.mp hi).2)).trans (light j)
  have bound := (read_load hx X a.val le).trans
    (mul_le_mul_of_nonneg_right (h.group_mass hx light a) hr.le)
  refine (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (incident_bound hx hr hu a i) (hx i)).trans ?_
  simp only [mul_add,sum_add_distrib,mul_left_comm (x _) (U/R),← mul_sum]
  refine add_le_add start ((mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ U/R)).trans_eq ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem Groups.influence_bound (h : Groups N x s g F) (hx : ∀ i, 0 ≤ x i)
    (light : ∀ i, mass x (N i) ≤ R) (hr : 0 < R) (hu : 0 < U)
    (X : Finset I) (sym : ∀ i j, j ∈ N i → i ∈ N j) (dis : Set.PairwiseDisjoint (↑X) N)
    (hp : 0 ≤ p) (hm : 0 ≤ μ) (tiny : ∀ i, x i ≤ μ) (a : ↥F) :
    let J := affectedBy N x U R F
    influence X N J J x p a ≤ μ*(p*(1+U)+p*(R+U*R)) :=
  influence_cap hp hm hx (fun i _ => tiny i) dis (h.board_reads hx light hr hu X sym dis a)
    (mul_le_mul_of_nonneg_left (h.read_weight hx light hr hu _ sym a) hp)

end
end CliqueFreePacking.Sharp
