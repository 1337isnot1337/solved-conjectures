import Conjectures.DaviesKangOccupancy.SqFKG
import Conjectures.DaviesKangOccupancy.SqEntropy

/-!
# Davies–Kang occupancy: laws of local configurations in the hard-core model
-/

open Finset Real
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V]

/-- open neighborhood. -/
def nbo (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

theorem mem_nbo {G : SimpleGraph V} {v w : V} : w ∈ nbo G v ↔ G.Adj v w := by simp [nbo]

theorem nb_eq_insert (G : SimpleGraph V) (v : V) : nb G v = insert v (nbo G v) := by
  ext w; simp [mem_nb, nbo, eq_comm]

theorem sN_eq_nbo (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    sN G x v = x v + ∑ w ∈ nbo G v, x w := by
  rw [sN, nb_eq_insert, sum_insert (by simp [nbo])]

/-- sums of functions of `I ∩ N` split along the law of `I ∩ N`. -/
theorem S_fiber (G : SimpleGraph V) (x : V → ℝ) (N : Finset V) (g : Finset V → ℝ) :
    S G x (fun _ => True) (fun I => g (I ∩ N)) =
      ∑ T ∈ N.powerset, S G x (fun I => I ∩ N = T) (fun _ => 1) * g T := by
  simp_rw [S_def, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro I _
  by_cases hI : Indep G I
  · simp only [hI, true_and, and_true, if_true, mul_one, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_powerset.2 inter_subset_right)]
  · simp [hI]

theorem S_avoid_open (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    S G x (fun I => I ∩ nbo G v = ∅) (fun _ => 1) = Zv G x v + x v * Zv G x v := by
  rw [S_split G x _ _ (fun I => v ∈ I)]
  congr 1
  · rw [Zv]
    apply S_congr _ (fun _ _ _ => rfl)
    intro I _
    constructor
    · rintro ⟨h0, hv⟩
      rw [disjoint_left]
      intro w hwI hwnb
      rw [nb_eq_insert, mem_insert] at hwnb
      rcases hwnb with rfl | hw
      · exact hv hwI
      · have : w ∈ I ∩ nbo G v := mem_inter.2 ⟨hwI, hw⟩
        rw [h0] at this; exact notMem_empty _ this
    · intro hd
      refine ⟨?_, fun hv => disjoint_left.1 hd hv (self_mem_nb G v)⟩
      ext w
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hwI hw
      exact disjoint_left.1 hd hwI (by rw [nb_eq_insert]; exact mem_insert_of_mem hw)
  · rw [← S_mem]
    apply S_congr _ (fun _ _ _ => rfl)
    intro I hI
    constructor
    · exact fun h => h.2
    · intro hv
      refine ⟨?_, hv⟩
      ext w
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hwI hw
      exact hI v hv w hwI (mem_nbo.1 hw)

theorem S_single (G : SimpleGraph V) (x : V → ℝ) {i j : V} (hij : G.Adj i j) :
    S G x (fun I => I ∩ nbo G j = {i}) (fun _ => 1) = x i * Zij G x i j := by
  have hin : i ∈ nbo G j := mem_nbo.2 hij.symm
  have e1 : S G x (fun I => I ∩ nbo G j = {i}) (fun _ => 1) =
      S G x (fun I => I ∩ nbo G j = {i} ∧ i ∈ I) (fun _ => 1) := by
    apply S_congr _ (fun _ _ _ => rfl)
    intro I _
    constructor
    · intro h
      refine ⟨h, ?_⟩
      have : i ∈ I ∩ nbo G j := by rw [h]; exact mem_singleton_self i
      exact (mem_inter.1 this).1
    · exact fun h => h.1
  rw [e1, S_insert, Zij]
  congr 1
  apply S_congr _ (fun _ _ _ => rfl)
  intro J _
  constructor
  · rintro ⟨hdi, hJ⟩
    refine ⟨hdi, ?_⟩
    rw [disjoint_left]
    intro w hwJ hwnb
    have hwi : w ≠ i := fun h => disjoint_left.1 hdi (h ▸ hwJ) (self_mem_nb G i)
    rw [nb_eq_insert, mem_insert] at hwnb
    rcases hwnb with rfl | hw
    · exact disjoint_left.1 hdi hwJ (mem_nb.2 (Or.inr hij))
    · have : w ∈ insert i J ∩ nbo G j := mem_inter.2 ⟨mem_insert_of_mem hwJ, hw⟩
      rw [hJ, mem_singleton] at this
      exact hwi this
  · rintro ⟨hdi, hdj⟩
    refine ⟨hdi, ?_⟩
    ext w
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw | hw, hwn⟩
      · exact hw
      · exact (disjoint_left.1 hdj hw (by rw [nb_eq_insert]; exact mem_insert_of_mem hwn)).elim
    · rintro rfl; exact ⟨Or.inl rfl, hin⟩

theorem vac_isolated (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {v : V}
    (hv : nbo G v = ∅) : vac G x v = 1 / (1 + sN G x v) := by
  have h := S_avoid_open G x v
  have hZ : S G x (fun I => I ∩ nbo G v = ∅) (fun _ => 1) = Z G x :=
    S_congr (fun I _ => by simp [hv]) (fun _ _ _ => rfl)
  rw [hZ] at h
  rw [sN_eq_nbo, hv, sum_empty, add_zero, vac, h]
  have h1 := one_le_Zv (G := G) hx v
  have h2 : 0 < 1 + x v := by linarith [hx v]
  rw [show Zv G x v + x v * Zv G x v = Zv G x v * (1 + x v) by ring]
  field_simp

theorem vac_pos (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) : 0 < vac G x v :=
  div_pos (lt_of_lt_of_le zero_lt_one (one_le_Zv hx v)) (Z_pos hx)

theorem one_add_mul_vac_le (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) :
    (1 + x v) * vac G x v ≤ 1 := by
  have h := S_avoid_open G x v
  have hle : S G x (fun I => I ∩ nbo G v = ∅) (fun _ => 1) ≤ Z G x :=
    S_le_of_imp hx (fun _ _ _ => trivial) (fun _ _ _ => zero_le_one)
  rw [vac, ← mul_div_assoc, div_le_one (Z_pos hx)]
  linarith

/-! ### the marginal law on the first part -/

section marg

variable {G : SimpleGraph V} {U : Finset V} (hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U))
include hU

theorem S_marg (x : V → ℝ) {A : Finset V} (hS : A ⊆ U) :
    DaviesKangOccupancy.S G x (fun I => I ∩ U = A) (fun _ => 1) =
      marg (univ.filter (· ∉ U)) (nbo G) x x A := by
  set F := (univ.filter (· ∉ U)).filter (fun j => Disjoint (nbo G j) A) with hF
  have hFU : ∀ v ∈ F, v ∉ U := fun v hv => (mem_filter.1 (mem_filter.1 hv).1).2
  rw [DaviesKangOccupancy.S]
  have step : ∑ I ∈ univ.filter (fun I => Indep G I ∧ I ∩ U = A), wt x I * 1 =
      ∑ T ∈ F.powerset, wt x A * wt x T := by
    apply sum_nbij' (fun I => I \ U) (fun T => A ∪ T)
    · intro I hI
      rw [mem_filter] at hI
      obtain ⟨-, hInd, hIU⟩ := hI
      rw [mem_powerset]
      intro v hv
      rw [mem_sdiff] at hv
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ v, hv.2⟩, ?_⟩
      rw [disjoint_left]
      intro w hw hwS
      have hwI : w ∈ I := by
        have : w ∈ I ∩ U := by rw [hIU]; exact hwS
        exact (mem_inter.1 this).1
      exact hInd v hv.1 w hwI (mem_nbo.1 hw)
    · intro T hT
      rw [mem_powerset] at hT
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · intro a ha b hb hab
        rw [mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact ((hU a b hab).1 (hS ha)) (hS hb)
        · exact disjoint_left.1 (mem_filter.1 (hT hb)).2 (mem_nbo.2 hab.symm) ha
        · exact disjoint_left.1 (mem_filter.1 (hT ha)).2 (mem_nbo.2 hab) hb
        · exact hFU a (hT ha) ((hU a b hab).2 (hFU b (hT hb)))
      · ext v
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hv | hv, hvU⟩
          · exact hv
          · exact (hFU v (hT hv) hvU).elim
        · intro hv; exact ⟨Or.inl hv, hS hv⟩
    · intro I hI
      rw [mem_filter] at hI
      obtain ⟨-, -, hIU⟩ := hI
      ext v
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (hv | ⟨hv, -⟩)
        · have : v ∈ I ∩ U := by rw [hIU]; exact hv
          exact (mem_inter.1 this).1
        · exact hv
      · intro hv
        by_cases hvU : v ∈ U
        · left; rw [← hIU]; exact mem_inter.2 ⟨hv, hvU⟩
        · right; exact ⟨hv, hvU⟩
    · intro T hT
      rw [mem_powerset] at hT
      ext v
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hv | hv, hvU⟩
        · exact (hvU (hS hv)).elim
        · exact hv
      · intro hv; exact ⟨Or.inr hv, hFU v (hT hv)⟩
    · intro I hI
      rw [mem_filter] at hI
      obtain ⟨-, -, hIU⟩ := hI
      have hdisj : Disjoint A (I \ U) := by
        rw [disjoint_left]; intro v hvS hv; exact (mem_sdiff.1 hv).2 (hS hvS)
      have hI : I = A ∪ (I \ U) := by
        ext v
        simp only [mem_union, mem_sdiff]
        constructor
        · intro hv
          by_cases hvU : v ∈ U
          · left; rw [← hIU]; exact mem_inter.2 ⟨hv, hvU⟩
          · right; exact ⟨hv, hvU⟩
        · rintro (hv | ⟨hv, -⟩)
          · have : v ∈ I ∩ U := by rw [hIU]; exact hv
            exact (mem_inter.1 this).1
          · exact hv
      rw [mul_one, wt, wt, wt]
      conv_lhs => rw [hI]
      rw [prod_union hdisj]
  refine (Eq.trans ?_ step).trans ?_
  · exact sum_congr (by ext; simp) (fun _ _ => rfl)
  rw [← mul_sum, marg]
  congr 1
  rw [prod_ite, prod_const_one, mul_one]
  have := prod_add x (fun _ => (1 : ℝ)) F
  simp only [prod_const_one, mul_one] at this
  rw [← hF]
  rw [show (∏ x_1 ∈ F, (1 + x x_1)) = ∏ i ∈ F, (x i + 1) from
    prod_congr rfl fun i _ => add_comm _ _, this]
  rfl

theorem sum_marg_mul (x : V → ℝ) (g : Finset V → ℝ) :
    ∑ A ∈ U.powerset, marg (univ.filter (· ∉ U)) (nbo G) x x A * g A =
      DaviesKangOccupancy.S G x (fun _ => True) (fun I => g (I ∩ U)) := by
  rw [S_fiber]
  exact sum_congr rfl fun A hA => by rw [S_marg hU x (mem_powerset.1 hA)]

theorem Ztot_eq (x : V → ℝ) : Ztot U (univ.filter (· ∉ U)) (nbo G) x x = Z G x := by
  have h := sum_marg_mul hU x (fun _ => 1)
  simp only [mul_one] at h
  rw [Ztot, h]; rfl

theorem nbo_subset {j : V} (hj : j ∉ U) : nbo G j ⊆ U := fun i hi =>
  by_contra fun hiU => hj ((hU j i (mem_nbo.1 hi)).2 hiU)

theorem sum_marg_mn (x : V → ℝ) (b : V → ℝ) {j : V} (hj : j ∉ U) :
    ∑ A ∈ U.powerset, marg (univ.filter (· ∉ U)) (nbo G) x x A * mn b (nbo G j ∩ A) =
      DaviesKangOccupancy.S G x (fun _ => True) (fun I => mn b (I ∩ nbo G j)) := by
  rw [sum_marg_mul hU x (fun A => mn b (nbo G j ∩ A))]
  apply S_congr (fun _ _ => Iff.rfl)
  intro I _ _
  congr 1
  ext w
  simp only [mem_inter]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, nbo_subset hU hj h2⟩

theorem pmarg_eq {x : V → ℝ} {i : V} (hi : i ∈ U) :
    pmarg U (univ.filter (· ∉ U)) (nbo G) x x i = x i * vac G x i := by
  have h := sum_marg_mul hU x (fun A => if i ∈ A then 1 else 0)
  rw [pmarg, Ztot_eq hU, vac, ← mul_div_assoc]
  congr 1
  rw [← S_ind_mem G x i]
  have e : ∑ A ∈ U.powerset, (if i ∈ A then marg (univ.filter (· ∉ U)) (nbo G) x x A else 0) =
      ∑ A ∈ U.powerset, marg (univ.filter (· ∉ U)) (nbo G) x x A * (if i ∈ A then 1 else 0) :=
    sum_congr rfl fun A _ => by split_ifs <;> simp
  rw [e, h]
  apply S_congr (fun _ _ => Iff.rfl)
  intro I _ _
  simp [mem_inter, hi]

end marg

/-! ### the law of `I ∩ N(j)` -/

theorem fiber_one (G : SimpleGraph V) (x : V → ℝ) (N : Finset V) :
    ∑ T ∈ N.powerset, S G x (fun I => I ∩ N = T) (fun _ => 1) = Z G x := by
  have h := S_fiber G x N (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]; rfl

theorem fiber_ind (G : SimpleGraph V) (x : V → ℝ) {N : Finset V} {i : V} (hi : i ∈ N) :
    ∑ T ∈ N.powerset, (if i ∈ T then S G x (fun I => I ∩ N = T) (fun _ => 1) else 0) =
      x i * Zv G x i := by
  have h := S_fiber G x N (fun T => if i ∈ T then 1 else 0)
  rw [← S_ind_mem G x i]
  have e : ∑ T ∈ N.powerset, (if i ∈ T then S G x (fun I => I ∩ N = T) (fun _ => 1) else 0) =
      ∑ T ∈ N.powerset, S G x (fun I => I ∩ N = T) (fun _ => 1) * (if i ∈ T then 1 else 0) :=
    sum_congr rfl fun A _ => by split_ifs <;> simp
  rw [e, ← h]
  apply S_congr (fun _ _ => Iff.rfl)
  intro I _ _
  simp [mem_inter, hi]

theorem Zij_le_Zv (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (i j : V) :
    Zij G x i j ≤ Zv G x j :=
  S_le_of_imp hx (fun _ _ h => h.2) (fun _ _ _ => zero_le_one)

theorem Zij_nonneg (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (i j : V) :
    0 ≤ Zij G x i j :=
  S_nonneg hx (fun _ _ _ => zero_le_one)

/-! ### scalar algebra -/

theorem kent_le {p xi a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hpa : p = xi * a) :
    Kent p xi ≤ p * (1 + log (1 / a) - p / 2) := by
  have hxi : xi / p = 1 / a := by
    have hxi0 : xi ≠ 0 := by rintro rfl; simp at hpa; linarith
    rw [hpa]; field_simp
  have h1p : 0 < 1 - p := by linarith
  have hv : 1 ≤ 1 / (1 - p) := by rw [le_div_iff₀ h1p]; linarith
  have hl := log_le_half_sub_inv hv
  have e0 : log (1 / (1 - p)) = -log (1 - p) := by rw [one_div, Real.log_inv]
  have e1 : (1 / (1 - p))⁻¹ = 1 - p := by rw [one_div, inv_inv]
  rw [e0, e1] at hl
  have key : -((1 - p) * log (1 - p)) ≤ p - p ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hl h1p.le
    have e : (1 - p) * ((1 / (1 - p) - (1 - p)) / 2) = p - p ^ 2 / 2 := by
      field_simp; ring
    rw [e] at this; linarith
  rw [Kent, hxi]
  linarith

theorem scal_local {ai a y p C D F : ℝ} (hai : 0 < ai)
    (h : y * (1 - a / ai) / (1 / ai) * (1 / (1 + (1 - a / ai) * (1 + y) / (1 / ai)) ^ 2 +
        a / ai / (1 + (1 - a / ai) * (1 + y) / (1 / ai))) ≤
      C * (y * (1 - a / ai) / (1 / ai)) + D * log (1 + y) +
        F * (y * (a / ai) / (1 / ai)) * max 0 (1 - (1 + y) / (1 / ai) - p)) :
    y * (ai - a) * (1 / (1 + (1 + y) * (ai - a)) ^ 2 + a / ai / (1 + (1 + y) * (ai - a))) ≤
      C * (y * (ai - a)) + D * log (1 + y) + F * (y * a) * max 0 (1 - (1 + y) * ai - p) := by
  have e1 : y * (1 - a / ai) / (1 / ai) = y * (ai - a) := by field_simp
  have e2 : (1 - a / ai) * (1 + y) / (1 / ai) = (1 + y) * (ai - a) := by field_simp
  have e3 : y * (a / ai) / (1 / ai) = y * a := by field_simp
  have e4 : (1 + y) / (1 / ai) = (1 + y) * ai := by field_simp
  rw [e1, e2, e3, e4] at h
  exact h

theorem final_alg {xi ai s C D h K Sb : ℝ} (hxi : 0 < xi) (hai : 0 < ai) (hs : 0 ≤ s)
    (hD : 0 ≤ D)
    (hCD : C * (ai * (1 + s) - 1) + D * h ≤ 1 - 1 / (1 + (ai * (1 + s) - 1)) ^ 2)
    (hSb : Sb ≤ C * (ai * (1 + s) - 1)) (hK : K ≤ xi * ai * h) :
    xi * ai * ai * Sb + ai * D * K ≤ xi * (ai ^ 2 - (1 / (1 + s)) ^ 2) := by
  have hp : 0 < xi * ai * ai := by positivity
  have e : 1 + (ai * (1 + s) - 1) = ai * (1 + s) := by ring
  rw [e] at hCD
  have e2 : xi * (ai ^ 2 - (1 / (1 + s)) ^ 2) = xi * ai * ai * (1 - 1 / (ai * (1 + s)) ^ 2) := by
    have : (1 + s) ≠ 0 := by linarith
    field_simp
  rw [e2]
  have h1 : xi * ai * ai * Sb ≤ xi * ai * ai * (C * (ai * (1 + s) - 1)) :=
    mul_le_mul_of_nonneg_left hSb hp.le
  have h2 : ai * D * K ≤ ai * D * (xi * ai * h) := mul_le_mul_of_nonneg_left hK (by positivity)
  have h3 : xi * ai * ai * (C * (ai * (1 + s) - 1) + D * h) ≤
      xi * ai * ai * (1 - 1 / (ai * (1 + s)) ^ 2) := mul_le_mul_of_nonneg_left hCD hp.le
  nlinarith

end DaviesKangOccupancy
