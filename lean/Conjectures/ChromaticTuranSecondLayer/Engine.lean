import Conjectures.ChromaticTuranSecondLayer.Count
import Conjectures.ChromaticTuranSecondLayer.Witness

/-!
# The resolvent of a blown-up graph

For a graph `H` on cells with multiplicities `w` and a number `t`, solve
`t * y c + ∑ c', (c' not adjacent to c) * w c' * y c' = 1`. The total `R = ∑ w c * y c` is one when
`t` is the largest eigenvalue of the blown-up graph, and `R > 1` forces a larger eigenvalue. When
the multiplicities are `p` on one ordinary cell per part, up to a bounded correction, `R` has an
expansion in `1 / t` with an explicit error bound.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

section Resolvent

variable {C : Type*} [Fintype C]

/-- The nonadjacency indicator. -/
noncomputable def nb (H : SimpleGraph C) (a b : C) : ℝ := if H.Adj a b then 0 else 1

lemma nb_comm (H : SimpleGraph C) (a b : C) : nb H a b = nb H b a := by
  simp only [nb, H.adj_comm]

lemma nb_self (H : SimpleGraph C) (a : C) : nb H a a = 1 := by simp [nb]

lemma nb_bound (H : SimpleGraph C) (a b : C) : |nb H a b| ≤ 1 := by
  unfold nb; split_ifs <;> simp

/-- `y` solves the resolvent equation at `t`, with total `R`. -/
structure IsRes (H : SimpleGraph C) (w : C → ℝ) (t R : ℝ) (y : C → ℝ) : Prop where
  eq : ∀ c, t * y c + ∑ c', nb H c c' * (w c' * y c') = 1
  total : ∑ c, w c * y c = R

lemma nsum_eq_sub {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    nsum G x v = ∑ u, x u - ∑ u, nb G v u * x u := by
  rw [nsum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  unfold nb; split_ifs <;> ring

variable {H : SimpleGraph C} {w : C → ℕ}

lemma sum_blow (f : C → ℝ) : ∑ a : Σ c, Fin (w c), f a.1 = ∑ c, w c * f c := by
  rw [Fintype.sum_sigma]; simp

/-- At the largest eigenvalue the resolvent has total one. -/
theorem exists_isRes_rho (hw : ∀ c, 0 < w c) [Nonempty C] (hpos : 0 < rho (blow H w)) :
    ∃ y, IsRes H (fun c => w c) (rho (blow H w)) 1 y := by
  have : Nonempty (Σ c, Fin (w c)) := ⟨⟨Classical.arbitrary C, ⟨0, hw _⟩⟩⟩
  obtain ⟨x, hx0, hx, he⟩ := exists_perron (blow H w)
  obtain ⟨t, ht⟩ : ∃ t, t = rho (blow H w) := ⟨_, rfl⟩
  rw [← ht] at he hpos ⊢
  have hs : 0 < ∑ a, x a := by
    refine lt_of_le_of_ne (sum_nonneg fun a _ => hx a) fun h => hx0 ?_
    funext a
    exact (sum_eq_zero_iff_of_nonneg fun a _ => hx a).1 h.symm a (mem_univ _)
  let x' : C → ℝ := fun c => x ⟨c, ⟨0, hw c⟩⟩
  have h1 : ∀ a, x a = x' a.1 := by
    intro a
    have h2 : ∀ a b : Σ c, Fin (w c), a.1 = b.1 → x a = x b := by
      intro a b hab
      have h3 : nsum (blow H w) x a = nsum (blow H w) x b := by
        unfold nsum; refine sum_congr rfl fun u _ => ?_
        simp only [blow_adj, hab]
      rw [he, he] at h3
      exact mul_left_cancel₀ hpos.ne' h3
    exact h2 _ _ rfl
  refine ⟨fun c => x' c / ∑ a, x a, fun c => ?_, ?_⟩
  · have h3 := he ⟨c, ⟨0, hw c⟩⟩
    rw [nsum_eq_sub] at h3
    have h4 : ∑ u, nb (blow H w) ⟨c, ⟨0, hw c⟩⟩ u * x u = ∑ c', w c' * (nb H c c' * x' c') := by
      rw [← sum_blow fun c' => nb H c c' * x' c']
      refine sum_congr rfl fun u _ => ?_
      rw [h1 u]; simp only [nb, blow_adj]
    rw [h4] at h3
    have h5 : ∑ c', nb H c c' * ((w c' : ℝ) * (x' c' / ∑ a, x a))
        = (∑ c', w c' * (nb H c c' * x' c')) / ∑ a, x a := by
      rw [sum_div]; exact sum_congr rfl fun c' _ => by ring
    rw [h5]
    have h6 : x ⟨c, ⟨0, hw c⟩⟩ = x' c := rfl
    rw [h6] at h3
    rw [mul_div_assoc', ← add_div, div_eq_one_iff_eq hs.ne']
    linarith
  · have h3 : ∑ c, (w c : ℝ) * (x' c / ∑ a, x a) = (∑ c, w c * x' c) / ∑ a, x a := by
      rw [sum_div]; exact sum_congr rfl fun c' _ => by ring
    rw [h3, ← sum_blow, sum_congr rfl fun a _ => (h1 a).symm, div_self hs.ne']

/-- A resolvent total greater than one certifies a larger eigenvalue. -/
theorem lt_rho_of_isRes (hw : ∀ c, 0 < w c) [Nonempty C] {t R : ℝ} {y : C → ℝ}
    (h : IsRes H (fun c => w c) t R y) (hR : 1 < R) : t < rho (blow H w) := by
  have : Nonempty (Σ c, Fin (w c)) := ⟨⟨Classical.arbitrary C, ⟨0, hw _⟩⟩⟩
  refine lt_rho_of_quad (x := fun a => y a.1) _ ?_
  have h1 : ∀ a : Σ c, Fin (w c), nsum (blow H w) (fun a => y a.1) a = R - 1 + t * y a.1 := by
    intro a
    rw [nsum_eq_sub, sum_blow, h.total]
    have h2 : ∑ u : Σ c, Fin (w c), nb (blow H w) a u * y u.1
        = ∑ c', nb H a.1 c' * (w c' * y c') := by
      rw [show ∑ u : Σ c, Fin (w c), nb (blow H w) a u * y u.1
        = ∑ u : Σ c, Fin (w c), nb H a.1 u.1 * y u.1 from
          sum_congr rfl fun u _ => by simp only [nb, blow_adj], sum_blow fun c' => nb H a.1 c' * y c']
      exact sum_congr rfl fun c' _ => by ring
    rw [h2]; have := h.eq a.1; linarith
  have h3 : quad (blow H w) (fun a => y a.1) = (R - 1) * R + t * ∑ a : Σ c, Fin (w c), y a.1 ^ 2 := by
    unfold quad
    rw [sum_congr rfl fun a _ => by rw [h1 a]]
    have h4 : ∑ a : Σ c, Fin (w c), y a.1 = R := by rw [sum_blow, h.total]
    rw [← h4, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [h4]; ring
  rw [h3]
  have := mul_pos (sub_pos.2 hR) (zero_lt_one.trans hR)
  linarith

end Resolvent

section Expansion

variable {C ι : Type*} [Fintype C] [Fintype ι] (H : SimpleGraph C) (o : ι → C) (l : C → ℝ) (g : ℝ)

/-- The leading coordinates. -/
noncomputable def lead (c : C) : ℝ := 1 - g * ∑ i, nb H c (o i)

/-- The kernel left after eliminating the ordinary cells. -/
noncomputable def ker (c c' : C) : ℝ := nb H c c' - g * ∑ i, nb H c (o i) * nb H (o i) c'

/-- The negative of the kernel applied to the corrected multiplicities. -/
noncomputable def op (f : C → ℝ) (c : C) : ℝ := - ∑ c', ker H o g c c' * (l c' * f c')

/-- The coefficients of the expansion. -/
noncomputable def coef (j : ℕ) : ℝ := ∑ c, l c * lead H o g c * ((op H o l g)^[j] (lead H o g)) c

variable {H o l g}

lemma op_add (f f' : C → ℝ) (z : ℝ) :
    op H o l g (fun c => f c + z * f' c) = fun c => op H o l g f c + z * op H o l g f' c := by
  funext c
  simp only [op, mul_neg, mul_sum, ← neg_add, ← sum_add_distrib, neg_inj]
  exact sum_congr rfl fun c' _ => by ring

lemma iterate_op_add (m : ℕ) (f f' : C → ℝ) (z : ℝ) :
    (op H o l g)^[m] (fun c => f c + z * f' c)
      = fun c => (op H o l g)^[m] f c + z * (op H o l g)^[m] f' c := by
  induction m generalizing f f' with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, op_add, ih]; rfl

/-- A bound for the operator. -/
noncomputable def opBound (M L : ℕ) : ℝ := M * ((1 + M) * L)

variable {M L : ℕ} (hC : Fintype.card C ≤ M) (hι : Fintype.card ι ≤ M) (hl : ∀ c, |l c| ≤ L)
  (hg0 : 0 ≤ g) (hg1 : g ≤ 1)

include hι hg0 hg1 in
lemma lead_bound (c : C) : |lead H o g c| ≤ 1 + M := by
  have h1 : |∑ i, nb H c (o i)| ≤ M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => nb_bound H _ _).trans ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast hι
  unfold lead
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_nonneg hg0]
  have := mul_le_mul hg1 h1 (abs_nonneg _) zero_le_one
  linarith

include hι hg0 hg1 in
lemma ker_bound (c c' : C) : |ker H o g c c'| ≤ 1 + M := by
  have h1 : |∑ i, nb H c (o i) * nb H (o i) c'| ≤ M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
      show |nb H c (o i) * nb H (o i) c'| ≤ 1 from ?_).trans ?_)
    · rw [abs_mul]
      exact (mul_le_mul (nb_bound H _ _) (nb_bound H _ _) (abs_nonneg _) zero_le_one).trans
        (one_mul (1 : ℝ)).le
    · simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast hι
  unfold ker
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hg0]
  have := mul_le_mul hg1 h1 (abs_nonneg _) zero_le_one
  have := nb_bound H c c'
  linarith

include hC hι hl hg0 hg1

lemma op_bound {f : C → ℝ} {B : ℝ} (hf : ∀ c, |f c| ≤ B) (c : C) :
    |op H o l g f c| ≤ opBound M L * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf c)
  rw [op, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c' _ =>
    show |ker H o g c c' * (l c' * f c')| ≤ (1 + M) * (L * B) from ?_).trans ?_)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (ker_bound hι hg0 hg1 _ _) (mul_le_mul (hl _) (hf _) (abs_nonneg _)
      (Nat.cast_nonneg _)) (by positivity) (by positivity)
  · rw [sum_const, card_univ, nsmul_eq_mul, opBound]
    have h1 : (Fintype.card C : ℝ) ≤ M := by exact_mod_cast hC
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (1 + M) * (L * B) by positivity)
    linarith

lemma iterate_op_bound (m : ℕ) {f : C → ℝ} {B : ℝ} (hf : ∀ c, |f c| ≤ B) (c : C) :
    |(op H o l g)^[m] f c| ≤ opBound M L ^ m * B := by
  induction m generalizing f B with
  | zero => simpa using hf c
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (op_bound hC hι hl hg0 hg1 hf)).trans (le_of_eq (by ring))

/-- A solution of the reduced equation is bounded. -/
lemma sol_bound {z : ℝ} (hz0 : 0 ≤ z) (hz : z * opBound M L ≤ 1 / 2) {η : C → ℝ}
    (h : ∀ c, η c = lead H o g c + z * op H o l g η c) (c : C) : |η c| ≤ 2 * (1 + M) := by
  obtain ⟨c₀, -, hmax⟩ := exists_max_image (univ : Finset C) (fun c => |η c|) ⟨c, mem_univ _⟩
  refine (hmax c (mem_univ _)).trans ?_
  have h1 := op_bound (H := H) (o := o) hC hι hl hg0 hg1 (f := η) (fun c => hmax c (mem_univ _)) c₀
  have h2 := lead_bound (H := H) (o := o) hι hg0 hg1 c₀
  have h3 : |η c₀| ≤ (1 + M) + z * (opBound M L * |η c₀|) := by
    conv_lhs => rw [h c₀]
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul_of_nonneg_left h1 hz0
  have h4 := mul_le_mul_of_nonneg_right hz (abs_nonneg (η c₀))
  linarith

/-- The reduced equation has a solution. -/
lemma exists_sol {z : ℝ} (hz0 : 0 ≤ z) (hz : z * opBound M L ≤ 1 / 2) :
    ∃ η : C → ℝ, ∀ c, η c = lead H o g c + z * op H o l g η c := by
  let A : (C → ℝ) →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun f c => f c - z * op H o l g f c
      map_add' := fun f f' => by
        funext c
        have := congrFun (op_add (H := H) (o := o) (l := l) (g := g) f f' 1) c
        simp only [one_mul] at this
        have h1 : op H o l g (f + f') c = op H o l g f c + op H o l g f' c := this
        simp only [Pi.add_apply, h1]; ring
      map_smul' := fun a f => by
        funext c
        have := congrFun (op_add (H := H) (o := o) (l := l) (g := g) (fun _ => 0) f a) c
        have h0 : op H o l g (fun _ => 0) c = 0 := by simp [op]
        rw [h0] at this
        simp only [zero_add] at this
        have h1 : op H o l g (a • f) c = a * op H o l g f c := this
        simp only [Pi.smul_apply, smul_eq_mul, h1, RingHom.id_apply]; ring }
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 : ∀ c, f c = z * op H o l g f c := fun c => sub_eq_zero.1 (congrFun hf c)
    by_contra hne
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
    obtain ⟨c₀, -, hmax⟩ := exists_max_image (univ : Finset C) (fun c => |f c|) ⟨c, mem_univ _⟩
    have h2 := op_bound (H := H) (o := o) hC hι hl hg0 hg1 (f := f) (fun c => hmax c (mem_univ _)) c₀
    have h3 : |f c₀| ≤ z * (opBound M L * |f c₀|) := by
      conv_lhs => rw [h1 c₀]
      rw [abs_mul, abs_of_nonneg hz0]
      exact mul_le_mul_of_nonneg_left h2 hz0
    have h4 := mul_le_mul_of_nonneg_right hz (abs_nonneg (f c₀))
    have h5 : 0 < |f c| := abs_pos.2 hc
    have h6 := hmax c (mem_univ _)
    linarith
  obtain ⟨η, hη⟩ := LinearMap.injective_iff_surjective.1 hinj (lead H o g)
  exact ⟨η, fun c => by have := congrFun hη c; simp only [A, LinearMap.coe_mk, AddHom.coe_mk] at this; linarith⟩

/-- The constant in the expansion of order `m`. -/
noncomputable def expConst (M L m : ℕ) : ℝ :=
  M * (L * (1 + M) * (opBound M L ^ m * (2 * (1 + M))))

/-- **The expansion of the resolvent total.** -/
theorem expansion {z : ℝ} (hz0 : 0 ≤ z) (hz : z * opBound M L ≤ 1 / 2) {η : C → ℝ}
    (h : ∀ c, η c = lead H o g c + z * op H o l g η c) (m : ℕ) :
    |∑ c, l c * lead H o g c * η c - ∑ j ∈ range m, z ^ j * coef H o l g j|
      ≤ z ^ m * expConst M L m := by
  have h1 : ∀ m c, η c = ∑ j ∈ range m, z ^ j * (op H o l g)^[j] (lead H o g) c
      + z ^ m * (op H o l g)^[m] η c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro c
      rw [ih c, sum_range_succ, Function.iterate_succ_apply]
      have h2 : (op H o l g)^[m] η c = (op H o l g)^[m] (lead H o g) c
          + z * (op H o l g)^[m] (op H o l g η) c := by
        have h3 : η = fun c => lead H o g c + z * op H o l g η c := funext h
        conv_lhs => rw [h3]
        rw [iterate_op_add]
      rw [h2]; ring
  have h2 : ∑ c, l c * lead H o g c * η c - ∑ j ∈ range m, z ^ j * coef H o l g j
      = z ^ m * ∑ c, l c * lead H o g c * (op H o l g)^[m] η c := by
    have h3 : ∑ j ∈ range m, z ^ j * coef H o l g j
        = ∑ c, l c * lead H o g c * ∑ j ∈ range m, z ^ j * (op H o l g)^[j] (lead H o g) c := by
      simp only [coef, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => by ring
    rw [h3, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    conv_lhs => rw [h1 m c]
    ring
  rw [h2, abs_mul, abs_of_nonneg (pow_nonneg hz0 m)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz0 m)
  have h3 := fun c => iterate_op_bound (H := H) (o := o) hC hι hl hg0 hg1 m
    (sol_bound hC hι hl hg0 hg1 hz0 hz h) c
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ =>
    show |l c * lead H o g c * (op H o l g)^[m] η c|
      ≤ L * (1 + M) * (opBound M L ^ m * (2 * (1 + M))) from ?_).trans ?_)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hl c) (lead_bound hι hg0 hg1 c) (abs_nonneg _)
      (Nat.cast_nonneg _)) (h3 c) (abs_nonneg _) (by positivity)
  · rw [sum_const, card_univ, nsmul_eq_mul, expConst]
    have h4 : (Fintype.card C : ℝ) ≤ M := by exact_mod_cast hC
    have h5 : 0 ≤ opBound M L := by unfold opBound; positivity
    exact mul_le_mul_of_nonneg_right h4 (by positivity)

omit hC hι hl hg0 hg1

variable (ho : ∀ i j, nb H (o i) (o j) = if i = j then 1 else 0) {p t : ℝ} (ht : 0 < t) (hp : 0 ≤ p)
  {w : C → ℝ} (hw : ∀ (f : C → ℝ), ∑ c, w c * f c = p * ∑ i, f (o i) + ∑ c, l c * f c)

include ho ht hp hw

/-- The resolvent equation is the reduced equation for `t * y`. -/
theorem isRes_iff {R : ℝ} {y : C → ℝ} (hg : g = p / (t + p)) : IsRes H w t R y ↔
    (∀ c, t * y c = lead H o g c + t⁻¹ * op H o l g (fun c => t * y c) c) ∧
      R = Fintype.card ι * g + t⁻¹ * ∑ c, l c * lead H o g c * (t * y c) := by
  have htp : t + p ≠ 0 := by positivity
  have hg' : g * (t + p) = p := by rw [hg]; field_simp
  -- the correction term of the equation
  obtain ⟨N, hN⟩ : ∃ N : C → ℝ, ∀ c, N c = ∑ c', nb H c c' * (l c' * y c') := ⟨_, fun _ => rfl⟩
  have h1 : ∀ c, ∑ c', nb H c c' * (w c' * y c') = p * ∑ i, nb H c (o i) * y (o i) + N c := by
    intro c
    have := hw fun c' => nb H c c' * y c'
    rw [sum_congr rfl fun c' _ => show nb H c c' * (w c' * y c') = w c' * (nb H c c' * y c') by ring,
      this, hN]
    congr 1
    exact sum_congr rfl fun c' _ => by ring
  have h2 : ∀ c, t⁻¹ * op H o l g (fun c => t * y c) c = -(N c - g * ∑ i, nb H c (o i) * N (o i)) := by
    intro c
    simp only [op, ker, hN]
    rw [mul_neg, neg_inj, mul_sum, mul_sum]
    simp only [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun c' _ => ?_
    rw [sub_mul, mul_sub, sum_mul, mul_sum]
    congr 1
    · field_simp
    · exact sum_congr rfl fun i _ => by field_simp
  have h3 : ∀ (f : ι → ℝ) (i : ι), ∑ j, nb H (o i) (o j) * f j = f i := fun f i => by
    simp [ho]
  have hlead : ∀ i, lead H o g (o i) = 1 - g := fun i => by
    have := h3 (fun _ => 1) i
    simp only [mul_one] at this
    rw [lead, this, mul_one]
  have key : (∀ i, (t + p) * y (o i) = 1 - N (o i)) →
      ∀ c, p * ∑ i, nb H c (o i) * y (o i) = g * ∑ i, nb H c (o i) - g * ∑ i, nb H c (o i) * N (o i) := by
    intro h4 c
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h5 := h4 i
    linear_combination (g * nb H c (o i)) * h5 - (nb H c (o i) * y (o i)) * hg'
  have hyo : (∀ c, t * y c + ∑ c', nb H c c' * (w c' * y c') = 1) → ∀ i, (t + p) * y (o i) = 1 - N (o i) := by
    intro h i
    have := h (o i)
    rw [h1, h3 fun j => y (o j)] at this; linarith
  have hyo' : (∀ c, t * y c = lead H o g c + t⁻¹ * op H o l g (fun c => t * y c) c) →
      ∀ i, (t + p) * y (o i) = 1 - N (o i) := by
    intro h i
    have := h (o i)
    rw [h2, h3 fun j => N (o j), hlead] at this
    have h4 : t * ((t + p) * y (o i)) = t * (1 - N (o i)) := by
      linear_combination (t + p) * this - (1 - N (o i)) * hg'
    exact mul_left_cancel₀ ht.ne' h4
  have heq : (∀ c, t * y c + ∑ c', nb H c c' * (w c' * y c') = 1) ↔
      ∀ c, t * y c = lead H o g c + t⁻¹ * op H o l g (fun c => t * y c) c := by
    constructor
    · intro h c
      have h4 := key (hyo h) c
      have h5 := h c
      rw [h1] at h5
      rw [h2, lead]; linarith
    · intro h c
      have h4 := key (hyo' h) c
      have h5 := h c
      rw [h2, lead] at h5
      rw [h1]; linarith
  have htot : (∀ i, (t + p) * y (o i) = 1 - N (o i)) →
      ∑ c, w c * y c = Fintype.card ι * g + t⁻¹ * ∑ c, l c * lead H o g c * (t * y c) := by
    intro h4
    rw [hw y]
    have h5 : t⁻¹ * ∑ c, l c * lead H o g c * (t * y c) = ∑ c, l c * y c - g * ∑ i, N (o i) := by
      have h6 : ∑ i, N (o i) = ∑ c, l c * y c * ∑ i, nb H c (o i) := by
        simp only [hN, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by rw [nb_comm H (o i) c]; ring
      rw [h6, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      unfold lead; field_simp
    have h7 : p * ∑ i, y (o i) = Fintype.card ι * g - g * ∑ i, N (o i) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h8 := h4 i
      linear_combination g * h8 - y (o i) * hg'
    rw [h5, h7]; ring
  constructor
  · rintro ⟨h4, h5⟩
    exact ⟨heq.1 h4, h5 ▸ htot (hyo h4)⟩
  · rintro ⟨h4, h5⟩
    exact ⟨heq.2 h4, h5 ▸ htot (hyo' h4)⟩

end Expansion

end ChromaticTuranSecondLayer
