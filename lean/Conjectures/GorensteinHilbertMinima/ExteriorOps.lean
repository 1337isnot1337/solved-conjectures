import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Elementary symmetric operators on an exterior algebra

A linear map `T` on `V` gives the algebra map `v ↦ v + X T v` on the exterior algebra of `V`. Its
coefficients are commuting operators. On the exterior power `⋀ ^ p`, with a sequence of vectors
`t (i + 1) = T (t i)`, the products of `d` of them move `t 0 ∧ ⋯ ∧ t (p - 1)` through the
exterior power of the span of the first `p + d` vectors.
-/

namespace GorensteinHilbertMinima

open Polynomial Submodule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (T : V →ₗ[k] V)

local notation "Λ" => ExteriorAlgebra k V
local notation "ε" => ExteriorAlgebra.ι k

/-- The linear map `v ↦ v + X T v`. -/
noncomputable def symLin : V →ₗ[k] Λ[X] :=
  ((monomial 0 : Λ →ₗ[Λ] Λ[X]).restrictScalars k).comp (ε : V →ₗ[k] Λ) +
    ((monomial 1 : Λ →ₗ[Λ] Λ[X]).restrictScalars k).comp ((ε : V →ₗ[k] Λ).comp T)

lemma symLin_apply (v : V) : symLin T v = monomial 0 (ε v) + monomial 1 (ε (T v)) := rfl

/-- The algebra map `v ↦ v + X T v`. -/
noncomputable def symHom : Λ →ₐ[k] Λ[X] :=
  ExteriorAlgebra.lift k ⟨symLin T, fun v ↦ by
    have h : ε v * ε (T v) + ε (T v) * ε v = 0 := ExteriorAlgebra.ι_add_mul_swap v (T v)
    rw [symLin_apply, add_mul, mul_add, mul_add]
    simp only [monomial_mul_monomial, ExteriorAlgebra.ι_sq_zero, map_zero, zero_add, add_zero]
    rw [← map_add, h, map_zero]⟩

lemma symHom_ι (v : V) : symHom T (ε v) = monomial 0 (ε v) + monomial 1 (ε (T v)) :=
  ExteriorAlgebra.lift_ι_apply k _ _ v

/-- The coefficient of `X ^ l` of `symHom`. -/
noncomputable def symOp (l : ℕ) : Λ →ₗ[k] Λ :=
  ((lcoeff Λ l).restrictScalars k).comp (symHom T).toLinearMap

lemma symOp_apply (l : ℕ) (x : Λ) : symOp T l x = (symHom T x).coeff l := rfl

lemma symOp_one (l : ℕ) : symOp T l (1 : Λ) = if l = 0 then 1 else 0 := by
  rw [symOp_apply, map_one, coeff_one]

lemma symOp_ι_mul (l : ℕ) (v : V) (x : Λ) :
    symOp T l (ε v * x) = ε v * symOp T l x + if l = 0 then 0 else ε (T v) * symOp T (l - 1) x := by
  rw [symOp_apply, map_mul, symHom_ι, add_mul, coeff_add]
  congr 1
  · rw [← C_mul_X_pow_eq_monomial, pow_zero, mul_one, coeff_C_mul]
    rfl
  · cases l with
    | zero => rw [← C_mul_X_pow_eq_monomial, pow_one, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
        mul_zero, ite_eq_left rfl]
    | succ l => rw [← C_mul_X_pow_eq_monomial, pow_one, mul_assoc, coeff_C_mul, coeff_X_mul,
        ite_eq_right (Nat.succ_ne_zero l)]; rfl

lemma symOp_zero (x : Λ) : symOp T 0 x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, symOp_one, ite_eq_left rfl]
  | ι v =>
    have := symOp_ι_mul T 0 v 1
    rwa [mul_one, symOp_one, ite_eq_left rfl, ite_eq_left rfl, mul_one, add_zero] at this
  | mul a b ha hb =>
    rw [symOp_apply, map_mul, mul_coeff_zero]
    exact congrArg₂ _ ha hb
  | add a b ha hb => rw [map_add, ha, hb]

lemma left_induction {P : Λ → Prop} (h1 : P 1) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : k) x, P x → P (c • x)) (hmul : ∀ v x, P x → P (ε v * x)) (x : Λ) : P x := by
  suffices ∀ y, P y → P (x * y) by simpa using this 1 h1
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact fun y hy ↦ by rw [← Algebra.smul_def]; exact hsmul r y hy
  | ι v => exact hmul v
  | mul a b ha hb => exact fun y hy ↦ by rw [mul_assoc]; exact ha _ (hb _ hy)
  | add a b ha hb => exact fun y hy ↦ by rw [add_mul]; exact hadd _ _ (ha _ hy) (hb _ hy)

/-- The operators commute. -/
lemma symOp_comm (l m : ℕ) (x : Λ) : symOp T l (symOp T m x) = symOp T m (symOp T l x) := by
  induction x using left_induction generalizing l m with
  | h1 => simp only [symOp_one]; split_ifs <;> simp_all [symOp_one]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
  | hmul v x hx =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [symOp_zero, symOp_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [symOp_zero, symOp_zero]
    simp only [symOp_ι_mul, map_add, ite_eq_right hl.ne', ite_eq_right hm.ne', hx l, hx (l - 1)]
    abel

lemma symOp_mem_pow {M N : Submodule k V} (h1 : M ≤ N) (h2 : ∀ v ∈ M, T v ∈ N) (q l : ℕ) {x : Λ}
    (hx : x ∈ (M.map ε) ^ q) : symOp T l x ∈ (N.map (ε : V →ₗ[k] Λ)) ^ q := by
  induction q generalizing l x with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, symOp_one, pow_zero]
    split_ifs
    · exact smul_mem _ _ (Submodule.one_le.1 le_rfl)
    · rw [smul_zero]; exact zero_mem _
  | succ q ih =>
    rw [pow_succ'] at hx ⊢
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨v, hv, rfl⟩ := ha
      rw [symOp_ι_mul]
      refine add_mem (mul_mem_mul (mem_map_of_mem (h1 hv)) (ih l hb)) ?_
      split_ifs
      · exact zero_mem _
      · exact mul_mem_mul (mem_map_of_mem (h2 v hv)) (ih _ hb)
    | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

variable (t : ℕ → V)

/-- The product `t (i + l - 1) ⋯ t i`. -/
noncomputable def down (i : ℕ) : ℕ → Λ
  | 0 => 1
  | l + 1 => ε (t (i + l)) * down i l

lemma down_succ_right (i l : ℕ) : down (k := k) t i (l + 1) = down t (i + 1) l * ε (t i) := by
  induction l with
  | zero => simp [down]
  | succ l ih => rw [down, ih, down, mul_assoc, show i + (l + 1) = i + 1 + l by ring]

/-- The span of the first `n` vectors, in the exterior algebra. -/
noncomputable def firstSpan (n : ℕ) : Submodule k Λ := (span k (t '' Set.Iio n)).map ε

variable {t}

lemma mem_firstSpan {i n : ℕ} (h : i < n) : ε (t i) ∈ firstSpan (k := k) t n :=
  mem_map_of_mem (subset_span ⟨i, h, rfl⟩)

lemma firstSpan_mono {m n : ℕ} (h : m ≤ n) : firstSpan (k := k) t m ≤ firstSpan t n :=
  Submodule.map_mono (span_mono (Set.image_mono fun _ hi ↦ hi.trans_le h))

lemma down_mem {i l n : ℕ} (h : i + l ≤ n) : down t i l ∈ firstSpan (k := k) t n ^ l := by
  induction l with
  | zero => rw [pow_zero]; exact Submodule.one_le.1 le_rfl
  | succ l ih =>
    rw [pow_succ']
    exact mul_mem_mul (mem_firstSpan (by omega)) (ih (by omega))

lemma firstSpan_succ (n : ℕ) :
    firstSpan (k := k) t (n + 1) = firstSpan t n ⊔ span k {ε (t n)} := by
  rw [firstSpan, firstSpan, ← Set.image_singleton, ← Submodule.map_span, ← Submodule.map_sup,
    ← span_union, ← Set.image_singleton, ← Set.image_union]
  congr 3
  ext i
  simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
  omega

/-- Split off the last vector. -/
lemma firstSpan_pow_le (n q : ℕ) : firstSpan (k := k) t (n + 1) ^ (q + 1) ≤
    firstSpan t n ^ (q + 1) ⊔ span k {ε (t n)} * firstSpan t n ^ q := by
  induction q with
  | zero => rw [zero_add, pow_one, pow_one, pow_zero, mul_one, firstSpan_succ]
  | succ q ih =>
    have h1 : firstSpan (k := k) t n * span k {ε (t n)} ≤ span k {ε (t n)} * firstSpan t n := by
      rw [mul_le]
      rintro _ ⟨v, hv, rfl⟩ b hb
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hb
      have h2 := ExteriorAlgebra.ι_add_mul_swap (R := k) v (t n)
      rw [mul_smul_comm, eq_neg_of_add_eq_zero_left h2]
      exact smul_mem _ _ (neg_mem (mul_mem_mul (mem_span_singleton_self _) (mem_map_of_mem hv)))
    have h2 : span k {ε (t n)} * span k {ε (t n)} = ⊥ := by
      rw [span_mul_span, Set.singleton_mul_singleton, ExteriorAlgebra.ι_sq_zero, span_zero_singleton]
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    nth_rw 1 [firstSpan_succ]
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup, ← mul_assoc, ← mul_assoc, h2,
      Submodule.bot_mul, sup_bot_eq, ← pow_succ']
    refine sup_le (sup_le le_sup_left ?_) le_sup_right
    refine (mul_le_mul' h1 le_rfl).trans ?_
    rw [mul_assoc, ← pow_succ']
    exact le_sup_right

variable {T}

lemma symOp_down_mul (ht : ∀ i, T (t i) = t (i + 1)) (i l m : ℕ) (w : Λ) :
    symOp T m (down t i l * w) = ∑ c ∈ Finset.range (l + 1),
      if c ≤ m then down t (i + l + 1 - c) c * (down t i (l - c) * symOp T (m - c) w) else 0 := by
  induction l generalizing m with
  | zero => simp [down]
  | succ l ih =>
    rw [down, mul_assoc, symOp_ι_mul, ht, ih, Finset.sum_range_succ', mul_add, Finset.mul_sum,
      Finset.sum_range_succ' _ (l + 1), add_comm]
    have h1 : ∀ c ∈ Finset.range l, ε (t (i + l)) * (if c + 1 ≤ m then
        down t (i + l + 1 - (c + 1)) (c + 1) * (down t i (l - (c + 1)) * symOp T (m - (c + 1)) w)
        else 0) = 0 := by
      intro c hc
      rw [Finset.mem_range] at hc
      split_ifs
      · rw [down, show i + l + 1 - (c + 1) + c = i + l by omega, mul_assoc, ← mul_assoc,
          ExteriorAlgebra.ι_sq_zero, zero_mul]
      · rw [mul_zero]
    rw [Finset.sum_eq_zero h1, zero_add]
    congr 1
    · cases m with
      | zero => simp
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_range] at hc
        rw [Nat.add_sub_cancel]
        by_cases h : c ≤ m
        · rw [ite_eq_left h, ite_eq_left (Nat.succ_le_succ h), down, ← mul_assoc,
            show i + (l + 1) + 1 - (c + 1) = i + l + 1 - c by omega,
            show i + l + 1 - c + c = i + l + 1 by omega,
            show l + 1 - (c + 1) = l - c by omega, show m + 1 - (c + 1) = m - c by omega]
        · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
    · simp only [Nat.zero_le, ite_true, Nat.sub_zero, down, one_mul, mul_assoc]

/-- The sum of the images of `⋀ ^ p` of the first `n` vectors. -/
noncomputable def raised (T : V →ₗ[k] V) (t : ℕ → V) (p n : ℕ) : Submodule k Λ :=
  ⨆ l : Fin (p + 1), (firstSpan t n ^ p).map (symOp T l)

lemma down_mul_mem_raised (ht : ∀ i, T (t i) = t (i + 1)) {p n : ℕ} (hn : p ≤ n) (l : ℕ) :
    l ≤ p → ∀ w ∈ firstSpan (k := k) t (n - l) ^ (p - l), down t (n + 1 - l) l * w ∈ raised T t p n := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl w hw
    have h1 : symOp T l (down t (n - l) l * w) ∈ raised T t p n := by
      refine mem_iSup_of_mem (⟨l, by omega⟩ : Fin (p + 1)) (mem_map_of_mem ?_)
      have := mul_mem_mul (down_mem (k := k) (t := t) (show n - l + l ≤ n by omega))
        (pow_le_pow_left' (firstSpan_mono (Nat.sub_le n l)) (p - l) hw)
      rwa [← pow_add, Nat.add_sub_cancel' hl] at this
    rw [symOp_down_mul ht, Finset.sum_range_succ, ite_eq_left le_rfl, Nat.sub_self, symOp_zero, down,
      one_mul, show n - l + l + 1 - l = n + 1 - l by omega] at h1
    refine (add_mem_cancel_left (sum_mem fun c hc ↦ ?_)).1 h1
    rw [Finset.mem_range] at hc
    rw [ite_eq_left hc.le, show n - l + l + 1 - c = n + 1 - c by omega]
    refine ih c hc (by omega) _ ?_
    have h2 := mul_mem_mul (down_mem (k := k) (t := t) (show n - l + (l - c) ≤ n - c by omega))
      (pow_le_pow_left' (firstSpan_mono (k := k) (t := t)
        (show n - l + 1 ≤ n - c by omega)) (p - l) (symOp_mem_pow T (span_mono (Set.image_mono
          (Set.Iio_subset_Iio (Nat.le_succ (n - l))))) (fun v hv ↦ ?_) _ (l - c) hw))
    · rwa [← pow_add, show l - c + (p - l) = p - c by omega] at h2
    · have h3 : (span k (t '' Set.Iio (n - l))).map T ≤ span k (t '' Set.Iio (n - l + 1)) := by
        rw [Submodule.map_span, span_le]
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rw [ht]
        exact subset_span ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
      exact h3 (mem_map_of_mem hv)

/-- One more vector is reached by one more operator. -/
theorem firstSpan_pow_le_raised (ht : ∀ i, T (t i) = t (i + 1)) {p n : ℕ} (hn : p ≤ n) :
    firstSpan (k := k) t (n + 1) ^ p ≤ raised T t p n := by
  suffices ∀ q l, l + q = p → ∀ w ∈ firstSpan (k := k) t (n + 1 - l) ^ q,
      down t (n + 1 - l) l * w ∈ raised T t p n by
    intro x hx
    simpa [down] using this p 0 (zero_add p) x hx
  intro q
  induction q with
  | zero =>
    intro l hl w hw
    refine down_mul_mem_raised ht hn l (by omega) w ?_
    rwa [show p - l = 0 by omega]
  | succ q ih =>
    intro l hl w hw
    rw [show n + 1 - l = n - l + 1 by omega] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 (firstSpan_pow_le _ _ hw)
    rw [mul_add]
    refine add_mem (down_mul_mem_raised ht hn l (by omega) a (by rwa [show p - l = q + 1 by omega])) ?_
    obtain ⟨b, hb, rfl⟩ := mem_span_singleton_mul.1 hb
    have := ih (l + 1) (by omega) b (by rwa [show n + 1 - (l + 1) = n - l by omega])
    rwa [down_succ_right, mul_assoc, show n + 1 - (l + 1) + 1 = n + 1 - l by omega,
      show n + 1 - (l + 1) = n - l by omega] at this

end GorensteinHilbertMinima
