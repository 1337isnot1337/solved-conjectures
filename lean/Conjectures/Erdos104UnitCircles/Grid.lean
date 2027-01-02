import Conjectures.Erdos104UnitCircles.Sides
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# From grid points on a surface to unit circles
-/

open MvPolynomial Finset

namespace Erdos104UnitCircles

/-- A bound for the number of points of a real grid on the irreducible surfaces that depend on all
three variables and are not locally additive. -/
def GridBound (κ : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 3) ℂ, Irreducible F → (∀ i, pderiv i F ≠ 0) → ¬ LocalAddition F →
    ∀ A : Finset ℝ, (#{x ∈ Fintype.piFinset (fun _ : Fin 3 => A) |
      eval (fun i => (x i : ℂ)) F = 0} : ℝ) ≤ κ F.totalDegree * (#A : ℝ) ^ θ

/-- The conditions on the constant and the exponent used in the count. -/
structure Admissible (κ : ℕ → ℝ) (θ : ℝ) : Prop where
  grid : GridBound κ θ
  add : ∀ a b, κ a + κ b ≤ κ (a + b)
  sq : ∀ a : ℕ, 2 * (a : ℝ) ^ 2 ≤ κ a
  one_le : 1 ≤ θ

lemma Admissible.nonneg {κ : ℕ → ℝ} {θ : ℝ} (h : Admissible κ θ) (a : ℕ) : 0 ≤ κ a :=
  le_trans (by positivity) (h.sq a)

lemma Admissible.mono {κ : ℕ → ℝ} {θ : ℝ} (h : Admissible κ θ) {a b : ℕ} (hab : a ≤ b) : κ a ≤ κ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  linarith [h.add a c, h.nonneg c]

lemma Admissible.le_rpow {κ : ℕ → ℝ} {θ : ℝ} (h : Admissible κ θ) (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.rpow_nonneg le_rfl θ
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le h1 h.one_le

lemma eval_update_of_pderiv {F : MvPolynomial (Fin 3) ℂ} {i : Fin 3} (h : pderiv i F = 0)
    (x : Fin 3 → ℂ) (s : ℂ) : eval (Function.update x i s) F = eval x F := by
  have hd : ∀ u : ℂ, HasDerivAt (fun u => eval (Function.update x i u) F) 0 u := by
    intro u
    have h1 := hasDerivAt_eval (c := fun u => Function.update x i u) (c' := Pi.single i 1) (s := u)
      (fun j => by
        by_cases hj : j = i
        · subst hj; simpa using hasDerivAt_id' u
        · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const u (x j)) F
    convert h1 using 1
    fin_cases i <;> simp at h ⊢ <;> simp [h]
  have h2 := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s (x i)
  simpa using h2

/-- The number of grid points on a surface. -/
lemma card_grid_le {F : MvPolynomial (Fin 3) ℂ} (hF : F ≠ 0) (A : Finset ℝ) :
    #{x ∈ Fintype.piFinset (fun _ : Fin 3 => A) | eval (fun i => (x i : ℂ)) F = 0}
      ≤ F.totalDegree * #A ^ 2 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · refine Finset.filter_eq_empty_iff.mpr fun x hx => ?_
      simpa using Fintype.mem_piFinset.mp hx 0
  have hA0 : (0 : ℚ≥0) < #A := by exact_mod_cast hA.card_pos
  have h1 := schwartz_zippel_totalDegree hF (A.image ((↑) : ℝ → ℂ))
  have hc : #(A.image ((↑) : ℝ → ℂ)) = #A := Finset.card_image_of_injective _ Complex.ofReal_injective
  rw [hc, div_le_div_iff₀ (by positivity) hA0] at h1
  have h2 : #{x ∈ Fintype.piFinset (fun _ : Fin 3 => A) | eval (fun i => (x i : ℂ)) F = 0}
      ≤ #{f ∈ Fintype.piFinset fun _ : Fin 3 => A.image ((↑) : ℝ → ℂ) | eval f F = 0} := by
    refine Finset.card_le_card_of_injOn (fun x i => (x i : ℂ)) (fun x hx => ?_) ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp h1 i), h2⟩
    · intro x _ y _ h
      funext i
      exact Complex.ofReal_injective (congrFun h i)
  have h3 : #{f ∈ Fintype.piFinset fun _ : Fin 3 => A.image ((↑) : ℝ → ℂ) | eval f F = 0} * #A
      ≤ F.totalDegree * #A ^ 3 := by exact_mod_cast h1
  refine h2.trans (Nat.le_of_mul_le_mul_right ?_ hA.card_pos)
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- A triple of sites for the center `c` whose real parameters lie on the surface `F = 0`. -/
def SpansOn (τ : ℂ → ℝ) (A : Fin 3 → Finset ℂ) (F : MvPolynomial (Fin 3) ℂ) (c : ℂ) : Prop :=
  ∃ p : Fin 3 → ℂ, Function.Injective p ∧ (∀ i, p i ∈ A i ∧ ‖c - p i‖ = 1) ∧
    eval (fun i => (τ (p i) : ℂ)) F = 0

variable {τ : ℂ → ℝ} {A : Fin 3 → Finset ℂ} {P : Finset ℂ}

/-- Each center is determined by its triple of parameters. -/
lemma card_le_grid (hτ : Set.InjOn τ P) (hA : ∀ i, A i ⊆ P) (F : MvPolynomial (Fin 3) ℂ)
    {T : Finset ℂ} (hT : ∀ c ∈ T, SpansOn τ A F c) :
    #T ≤ #{x ∈ Fintype.piFinset (fun _ : Fin 3 => P.image τ) | eval (fun i => (x i : ℂ)) F = 0} := by
  choose! p hp h h0 using hT
  refine Finset.card_le_card_of_injOn (fun c i => τ (p c i)) (fun c hc => ?_) fun c hc c' hc' he => ?_
  · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_image_of_mem _ (hA i (h c hc i).1), h0 c hc⟩
  · have he' : p c = p c' := funext fun i =>
      hτ (hA i (h c hc i).1) (hA i (h c' hc' i).1) (congrFun he i)
    exact unit_center_unique (hp c hc) (fun i => (h c hc i).2) fun i => by
      rw [he']; exact (h c' hc' i).2

/-- The linear bound for surfaces that do not depend on all variables. -/
lemma card_le_cylinder (hτ : Set.InjOn τ P) (hA : ∀ i, A i ⊆ P) {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ≠ 0) {i : Fin 3} (hi : pderiv i F = 0) {T : Finset ℂ} (hT : ∀ c ∈ T, SpansOn τ A F c) :
    #T ≤ 2 * (F.totalDegree * #P) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · simp
  have hP : 0 < #P := by
    obtain ⟨p, -, h, -⟩ := hT c₁ hc₁
    exact Finset.card_pos.mpr ⟨_, hA 0 (h 0).1⟩
  choose! p hp h h0 using hT
  have hc : #(P.image τ) = #P := Finset.card_image_of_injOn hτ
  have key : #(T ×ˢ P.image τ) ≤ 2 * #{x ∈ Fintype.piFinset (fun _ : Fin 3 => P.image τ) |
      eval (fun i => (x i : ℂ)) F = 0} := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun y => Function.update (fun j => τ (p y.1 j)) i y.2) (fun y hy => ?_) 2 fun x _ => ?_
    · obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simpa using hy2
        · rw [Function.update_of_ne hj]
          exact Finset.mem_image_of_mem _ (hA j (h _ hy1 j).1)
      · refine Eq.trans ?_ ((eval_update_of_pderiv hi (fun j => (τ (p y.1 j) : ℂ)) (y.2 : ℂ)).trans
          (h0 _ hy1))
        congr 2
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
    · obtain ⟨j, hj, k, hk, hjk⟩ : ∃ j, j ≠ i ∧ ∃ k, k ≠ i ∧ j ≠ k := by
        fin_cases i
        exacts [⟨1, by decide, 2, by decide, by decide⟩, ⟨0, by decide, 2, by decide, by decide⟩,
          ⟨0, by decide, 1, by decide, by decide⟩]
      rcases Finset.eq_empty_or_nonempty ({y ∈ T ×ˢ P.image τ |
        Function.update (fun j => τ (p y.1 j)) i y.2 = x}) with he | ⟨y₀, hy₀⟩
      · rw [he]; simp
      have hfib : ∀ y ∈ ({y ∈ T ×ˢ P.image τ | Function.update (fun j => τ (p y.1 j)) i y.2 = x}),
          y.1 ∈ T ∧ y.2 = x i ∧ ∀ l, l ≠ i → τ (p y.1 l) = x l := by
        intro y hy
        obtain ⟨hy1, rfl⟩ := Finset.mem_filter.mp hy
        exact ⟨(Finset.mem_product.mp hy1).1, by simp, fun l hl => by simp [Function.update_of_ne hl]⟩
      obtain ⟨k1, -, k3⟩ := hfib y₀ hy₀
      have hsame : ∀ y ∈ ({y ∈ T ×ˢ P.image τ | Function.update (fun j => τ (p y.1 j)) i y.2 = x}),
          ∀ l, l ≠ i → p y.1 l = p y₀.1 l := fun y hy l hl =>
        hτ (hA l (h _ (hfib y hy).1 l).1) (hA l (h _ k1 l).1) (((hfib y hy).2.2 l hl).trans (k3 l hl).symm)
      rw [← Finset.card_image_of_injOn (f := Prod.fst)]
      · refine two_centers ((hp _ k1).ne hjk) fun c hc => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        rw [← hsame y hy j hj, ← hsame y hy k hk]
        exact ⟨(h _ (hfib y hy).1 j).2, (h _ (hfib y hy).1 k).2⟩
      · intro y hy y' hy' he
        exact Prod.ext he ((hfib y hy).2.1.trans (hfib y' hy').2.1.symm)
  rw [Finset.card_product, hc] at key
  refine Nat.le_of_mul_le_mul_right (key.trans ?_) hP
  calc _ ≤ 2 * (F.totalDegree * #(P.image τ) ^ 2) := Nat.mul_le_mul_left _ (card_grid_le hF _)
    _ = _ := by rw [hc]; ring

/-- The count for a surface none of whose components is locally additive. -/
theorem card_le_surface {κ : ℕ → ℝ} {θ : ℝ} (hκ : Admissible κ θ) (hτ : Set.InjOn τ P)
    (hA : ∀ i, A i ⊆ P) (H : MvPolynomial (Fin 3) ℂ) (hH : H ≠ 0)
    (hloc : ∀ F, Irreducible F → (∀ i, pderiv i F ≠ 0) → F ∣ H → ¬ LocalAddition F)
    (T : Finset ℂ) (hT : ∀ c ∈ T, SpansOn τ A H c) :
    (#T : ℝ) ≤ κ H.totalDegree * (#P : ℝ) ^ θ := by
  classical
  have hn : (0 : ℝ) ≤ (#P : ℝ) ^ θ := by positivity
  induction H using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => exact absurd rfl hH
  | unit u hu =>
    have : T = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
      obtain ⟨p, -, -, h0⟩ := hT c hc
      exact (hu.map (eval fun i => (τ (p i) : ℂ))).ne_zero h0
    rw [this, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (hκ.nonneg _) hn
  | mul a F ha hF ih =>
    have h1 := ih ha (fun G h h' h'' => hloc G h h' (h''.mul_left F)) (T.filter (SpansOn τ A a))
      fun c hc => (Finset.mem_filter.mp hc).2
    have h2 : (#(T.filter (SpansOn τ A F)) : ℝ) ≤ κ F.totalDegree * (#P : ℝ) ^ θ := by
      have hT' : ∀ c ∈ T.filter (SpansOn τ A F), SpansOn τ A F c := fun c hc => (Finset.mem_filter.mp hc).2
      by_cases hd : ∀ i, pderiv i F ≠ 0
      · have := hκ.grid F hF hd (hloc F hF hd (dvd_mul_right _ _)) (P.image τ)
        rw [Finset.card_image_of_injOn hτ] at this
        exact le_trans (by exact_mod_cast card_le_grid hτ hA F hT') this
      · push Not at hd
        obtain ⟨i, hi⟩ := hd
        have h3 : (#(T.filter (SpansOn τ A F)) : ℝ) ≤ 2 * (F.totalDegree * #P) := by
          exact_mod_cast card_le_cylinder hτ hA hF.ne_zero hi hT'
        have h4 : (F.totalDegree : ℝ) ≤ (F.totalDegree : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow two_ne_zero _
        calc _ ≤ _ := h3
          _ = 2 * (F.totalDegree : ℝ) * #P := by ring
          _ ≤ κ F.totalDegree * (#P : ℝ) ^ θ :=
            mul_le_mul (by linarith [hκ.sq F.totalDegree]) (hκ.le_rpow _) (by positivity) (hκ.nonneg _)
    have h3 : #T ≤ #(T.filter (SpansOn τ A F)) + #(T.filter (SpansOn τ A a)) := by
      refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le _ _)
      obtain ⟨p, hp, h, h0⟩ := hT c hc
      rw [map_mul, mul_eq_zero] at h0
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact h0.imp (fun h0 => ⟨hc, p, hp, h, h0⟩) fun h0 => ⟨hc, p, hp, h, h0⟩
    rw [totalDegree_mul_of_isDomain hF.ne_zero ha]
    calc (#T : ℝ) ≤ #(T.filter (SpansOn τ A F)) + #(T.filter (SpansOn τ A a)) := by exact_mod_cast h3
      _ ≤ (κ F.totalDegree + κ a.totalDegree) * (#P : ℝ) ^ θ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (hκ.add _ _) hn

end Erdos104UnitCircles
