import Mathlib.Logic.Function.DependsOn
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform probability on a finite type

Averages and probabilities for the uniform distribution on a finite type, independence of
functions that depend on disjoint sets of coordinates, and Chernoff bounds for sums of
independent variables with values in `[0, 1]`.
-/

namespace ShatteredMatchings

open Finset

section Basic

variable {Ω : Type*} [Fintype Ω]

/-- The average of a real function over a finite type. -/
noncomputable def avg (f : Ω → ℝ) : ℝ := (∑ w, f w) / Fintype.card Ω

open scoped Classical in
/-- The uniform probability of an event on a finite type. -/
noncomputable def pr (p : Ω → Prop) : ℝ := avg (fun w => if p w then (1 : ℝ) else 0)

lemma avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (Nat.cast_nonneg _)

lemma avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma avg_add (f g : Ω → ℝ) : avg (fun w => f w + g w) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]
  rw [sum_comm, sum_div]

lemma avg_mul_left (c : ℝ) (f : Ω → ℝ) : avg (fun w => c * f w) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_nonneg {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun w _ => h w) (Nat.cast_nonneg _)

lemma pr_nonneg (p : Ω → Prop) : 0 ≤ pr p :=
  avg_nonneg fun w => by split_ifs <;> norm_num

lemma pr_mono {p q : Ω → Prop} (h : ∀ w, p w → q w) : pr p ≤ pr q := by
  refine avg_mono fun w => ?_
  by_cases hp : p w
  · simp [hp, h w hp]
  · simp only [hp, ite_false]; split_ifs <;> norm_num

lemma pr_congr {p q : Ω → Prop} (h : ∀ w, p w ↔ q w) : pr p = pr q := by
  have : p = q := funext fun w => propext (h w)
  rw [this]

lemma pr_le_one (p : Ω → Prop) : pr p ≤ 1 := by
  rcases isEmpty_or_nonempty Ω with h | h
  · simp [pr, avg]
  · rw [← avg_const (Ω := Ω) 1]
    exact avg_mono fun w => by split_ifs <;> norm_num

lemma pr_false {p : Ω → Prop} (h : ∀ w, ¬ p w) : pr p = 0 := by
  simp [pr, avg, h]

lemma pr_or (p q : Ω → Prop) : pr (fun w => p w ∨ q w) ≤ pr p + pr q := by
  rw [pr, pr, pr, ← avg_add]
  refine avg_mono fun w => ?_
  by_cases hp : p w <;> by_cases hq : q w <;> simp [hp, hq]

lemma pr_exists_mem {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) :
    pr (fun w => ∃ i ∈ s, p i w) ≤ ∑ i ∈ s, pr (p i) := by
  classical
  simp only [pr]
  rw [← avg_sum]
  refine avg_mono fun w => ?_
  split_ifs with h
  · obtain ⟨i, hi, hp⟩ := h
    refine le_trans (by simp [hp]) (single_le_sum
      (f := fun i => if p i w then (1 : ℝ) else 0) (fun j _ => ?_) hi)
    split_ifs <;> norm_num
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

lemma pr_exists {ι : Type*} [Fintype ι] (p : ι → Ω → Prop) :
    pr (fun w => ∃ i, p i w) ≤ ∑ i, pr (p i) :=
  le_trans (pr_mono fun _ => fun ⟨i, h⟩ => ⟨i, mem_univ i, h⟩) (pr_exists_mem univ p)

lemma pr_not [Nonempty Ω] (p : Ω → Prop) : pr (fun w => ¬ p w) = 1 - pr p := by
  have h : pr (fun w => ¬ p w) + pr p = 1 := by
    rw [pr, pr, ← avg_add, ← avg_const (Ω := Ω) 1]
    congr 1
    funext w
    by_cases hp : p w <;> simp [hp, avg_const]
  linarith

/-- A union bound with equal bounds. -/
lemma pr_exists_le {ι : Type*} [Fintype ι] (p : ι → Ω → Prop) {c : ℝ} (h : ∀ i, pr (p i) ≤ c) :
    pr (fun w => ∃ i, p i w) ≤ Fintype.card ι * c := by
  refine (pr_exists p).trans ((sum_le_sum fun i _ => h i).trans ?_)
  simp

/-- An event of probability less than one fails somewhere. -/
lemma exists_not_of_pr_lt_one [Nonempty Ω] {p : Ω → Prop} (h : pr p < 1) : ∃ w, ¬ p w := by
  by_contra hc
  push Not at hc
  have : pr p = 1 := by simp only [pr, hc, ite_true]; exact avg_const 1
  linarith

/-- Markov's inequality in exponential form. -/
lemma pr_le_avg_exp {p : Ω → Prop} {f : Ω → ℝ} (h : ∀ w, p w → 0 ≤ f w) :
    pr p ≤ avg (fun w => Real.exp (f w)) := by
  refine avg_mono fun w => ?_
  split_ifs with hp
  · exact Real.one_le_exp (h w hp)
  · exact (Real.exp_pos _).le

lemma avg_exp_le [Nonempty Ω] {Q : Ω → ℝ} (h0 : ∀ w, 0 ≤ Q w) (h1 : ∀ w, Q w ≤ 1) (s : ℝ) :
    avg (fun w => Real.exp (s * Q w)) ≤ Real.exp (avg Q * (Real.exp s - 1)) := by
  have h : ∀ w, Real.exp (s * Q w) ≤ 1 + (Real.exp s - 1) * Q w := fun w => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ s) (sub_nonneg.2 (h1 w)) (h0 w)
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [mul_comm s]; linarith
  refine (avg_mono h).trans ?_
  rw [avg_add, avg_const, avg_mul_left]
  linarith [Real.add_one_le_exp (avg Q * (Real.exp s - 1))]

/-- Averages are invariant under a change of variables. -/
lemma avg_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω ≃ Ω') (f : Ω' → ℝ) :
    avg (fun w => f (e w)) = avg f := by
  simp only [avg, Fintype.card_congr e, e.sum_comp]

/-- Iterated averages. -/
lemma avg_prod {Ω' : Type*} [Fintype Ω'] (f : Ω × Ω' → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [← sum_div, div_div, mul_comm]

end Basic

section Product

variable {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V] [Nonempty V]

/-- Functions of disjoint sets of coordinates are independent. -/
lemma avg_mul_of_dependsOn {f g : (X → V) → ℝ} {S T : Set X} (hf : DependsOn f S)
    (hg : DependsOn g T) (hST : Disjoint S T) :
    avg (fun w => f w * g w) = avg f * avg g := by
  classical
  let mix : (X → V) → (X → V) → X → V := fun u v x => if x ∈ S then u x else v x
  let σ : (X → V) × (X → V) → (X → V) × (X → V) := fun p => (mix p.1 p.2, mix p.2 p.1)
  have hσ : Function.Involutive σ := by
    rintro ⟨u, v⟩
    ext x <;> by_cases hx : x ∈ S <;> simp [σ, mix, hx]
  have h1 : ∑ p : (X → V) × (X → V), f p.1 * g p.2 =
      ∑ p : (X → V) × (X → V), f p.1 * g p.1 := by
    rw [← Equiv.sum_comp (hσ.toPerm σ) (fun p => f p.1 * g p.1)]
    refine sum_congr rfl fun p _ => ?_
    have e1 : f (mix p.1 p.2) = f p.1 := hf fun x hx => by simp [mix, hx]
    have e2 : g (mix p.1 p.2) = g p.2 := hg fun x hx => by
      simp [mix, Set.disjoint_right.1 hST hx]
    simp [σ, e1, e2]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  rw [← sum_mul_sum, ← mul_sum] at h1
  have hc : (Fintype.card (X → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg]
  rw [div_mul_div_comm, h1]
  field_simp

omit [Fintype X] [DecidableEq X] [Fintype V] [Nonempty V] in
lemma dependsOn_prod {ι : Type*} {s : Finset ι} {f : ι → (X → V) → ℝ} {S : ι → Set X}
    (hf : ∀ i ∈ s, DependsOn (f i) (S i)) :
    DependsOn (fun w => ∏ i ∈ s, f i w) (⋃ i ∈ s, S i) := fun _ _ h =>
  prod_congr rfl fun i hi => hf i hi fun x hx => h x (Set.mem_biUnion hi hx)

lemma avg_prod_of_dependsOn {ι : Type*} (s : Finset ι) {f : ι → (X → V) → ℝ}
    {S : ι → Set X} (hf : ∀ i ∈ s, DependsOn (f i) (S i))
    (hS : (s : Set ι).PairwiseDisjoint S) :
    avg (fun w => ∏ i ∈ s, f i w) = ∏ i ∈ s, avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact avg_const 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    rw [avg_mul_of_dependsOn (hf a (mem_insert_self _ _))
      (dependsOn_prod fun i hi => hf i (mem_insert_of_mem hi)),
      ih (fun i hi => hf i (mem_insert_of_mem hi))
        (hS.subset (by simp [Set.subset_insert]))]
    rw [Set.disjoint_iUnion₂_right]
    exact fun i hi => hS (by simp) (by simp [hi]) (by rintro rfl; exact ha hi)

/-- The probability of a conjunction of events that depend on disjoint sets of coordinates. -/
lemma pr_forall_of_dependsOn {ι : Type*} (s : Finset ι) {p : ι → (X → V) → Prop}
    {S : ι → Set X} (hp : ∀ i ∈ s, DependsOn (p i) (S i))
    (hS : (s : Set ι).PairwiseDisjoint S) :
    pr (fun w => ∀ i ∈ s, p i w) = ∏ i ∈ s, pr (p i) := by
  classical
  simp only [pr]
  rw [← avg_prod_of_dependsOn s (S := S) (fun i hi a b h => by simp only [hp i hi h]) hS]
  congr 1
  funext w
  rw [prod_ite_zero]
  simp

/-- Every coordinate is uniformly distributed. -/
lemma avg_coord (x : X) (f : V → ℝ) : avg (fun w : X → V => f (w x)) = avg f := by
  classical
  have h := avg_equiv (Equiv.funSplitAt x V) (fun q : V × ({j // j ≠ x} → V) => f q.1)
  rw [avg_prod] at h
  simp only [Equiv.funSplitAt_apply] at h
  rw [h]
  congr 1
  funext a
  exact avg_const _

omit [Nonempty V] in
/-- Resampling one coordinate does not change an average. -/
lemma avg_resample (x : X) (f : (X → V) → ℝ) :
    avg f = avg (fun w => avg (fun a => f (Function.update w x a))) := by
  rw [← avg_prod (fun q : (X → V) × V => f (Function.update q.1 x q.2))]
  let σ : (X → V) × V → (X → V) × V := fun q => (Function.update q.1 x q.2, q.1 x)
  have hσ : Function.Involutive σ := by
    rintro ⟨w, a⟩
    simp [σ]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty (X → V) := ⟨fun w => hV.elim (w x)⟩
    simp [avg]
  rw [← avg_equiv (hσ.toPerm σ) (fun q : (X → V) × V => f (Function.update q.1 x q.2)), avg_prod]
  congr 1
  funext w
  simp only [Function.Involutive.coe_toPerm, σ, Function.update_idem, Function.update_eq_self]
  exact (avg_const _).symm

lemma pr_coord (x : X) (p : V → Prop) : pr (fun w : X → V => p (w x)) = pr p := by
  classical
  exact avg_coord x (fun v => if p v then (1 : ℝ) else 0)

omit [Nonempty V] in
lemma pr_eq_card (p : V → Prop) [DecidablePred p] :
    pr p = #{v | p v} / Fintype.card V := by
  simp only [pr, avg]
  congr 1
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun v _ => by split_ifs <;> rfl

/-- The probability that prescribed coordinates satisfy prescribed conditions. -/
lemma pr_forall_coord (s : Finset X) (p : X → V → Prop) :
    pr (fun w : X → V => ∀ x ∈ s, p x (w x)) = ∏ x ∈ s, pr (p x) := by
  rw [pr_forall_of_dependsOn s (S := fun x => {x})
    (fun x _ a b h => by simp only [h x rfl])
    (fun a _ b _ hab => by simpa using hab)]
  exact prod_congr rfl fun x _ => pr_coord x _

variable {ι : Type*} (s : Finset ι) {Q : ι → (X → V) → ℝ} {S : ι → Set X}

lemma avg_exp_sum_le (hQ : ∀ i ∈ s, DependsOn (Q i) (S i))
    (hS : (s : Set ι).PairwiseDisjoint S) (h0 : ∀ i ∈ s, ∀ w, 0 ≤ Q i w)
    (h1 : ∀ i ∈ s, ∀ w, Q i w ≤ 1) (u : ℝ) :
    avg (fun w => Real.exp (u * ∑ i ∈ s, Q i w)) ≤
      Real.exp ((∑ i ∈ s, avg (Q i)) * (Real.exp u - 1)) := by
  simp only [mul_sum, Real.exp_sum, sum_mul]
  rw [avg_prod_of_dependsOn s (S := S) (fun i hi a b h => by
    simp only [hQ i hi h]) hS]
  exact prod_le_prod₀ (fun i _ => avg_nonneg fun w => (Real.exp_pos _).le)
    fun i hi => avg_exp_le (h0 i hi) (h1 i hi) u

/-- Chernoff bound for the upper tail. -/
theorem chernoff_upper (hQ : ∀ i ∈ s, DependsOn (Q i) (S i))
    (hS : (s : Set ι).PairwiseDisjoint S) (h0 : ∀ i ∈ s, ∀ w, 0 ≤ Q i w)
    (h1 : ∀ i ∈ s, ∀ w, Q i w ≤ 1) {μ M t : ℝ} (hμ : ∑ i ∈ s, avg (Q i) ≤ μ) (hM : μ ≤ M)
    (hMpos : 0 < M) (ht : 0 ≤ t) (htM : t ≤ 2 * M) :
    pr (fun w => μ + t ≤ ∑ i ∈ s, Q i w) ≤ Real.exp (-(t ^ 2 / (4 * M))) := by
  set u := t / (2 * M) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; exact htM
  have hexp : Real.exp u - 1 ≤ u + u ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
    linarith [(abs_le.1 this).2]
  have hexp0 : 0 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hm0 : 0 ≤ ∑ i ∈ s, avg (Q i) := sum_nonneg fun i hi => avg_nonneg (h0 i hi)
  calc pr (fun w => μ + t ≤ ∑ i ∈ s, Q i w)
      ≤ avg (fun w => Real.exp (u * ∑ i ∈ s, Q i w - u * (μ + t))) :=
        pr_le_avg_exp fun w hw => by nlinarith
    _ = Real.exp (-(u * (μ + t))) * avg (fun w => Real.exp (u * ∑ i ∈ s, Q i w)) := by
        rw [← avg_mul_left]
        congr 1; funext w; rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(u * (μ + t))) * Real.exp (μ * (u + u ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((avg_exp_sum_le s hQ hS h0 h1 u).trans ?_)
          (Real.exp_pos _).le
        exact Real.exp_le_exp.2 (mul_le_mul hμ hexp hexp0 (hm0.trans hμ))
    _ = Real.exp (μ * u ^ 2 - u * t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (M * u ^ 2 - u * t) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
    _ = Real.exp (-(t ^ 2 / (4 * M))) := by
        congr 1; rw [hu]; field_simp; ring

/-- Chernoff bound for the lower tail. -/
theorem chernoff_lower (hQ : ∀ i ∈ s, DependsOn (Q i) (S i))
    (hS : (s : Set ι).PairwiseDisjoint S) (h0 : ∀ i ∈ s, ∀ w, 0 ≤ Q i w)
    (h1 : ∀ i ∈ s, ∀ w, Q i w ≤ 1) {μ M t : ℝ} (hμ : μ ≤ ∑ i ∈ s, avg (Q i))
    (hM : ∑ i ∈ s, avg (Q i) ≤ M) (hMpos : 0 < M) (ht : 0 ≤ t) :
    pr (fun w => ∑ i ∈ s, Q i w ≤ μ - t) ≤ Real.exp (-(t ^ 2 / (2 * M))) := by
  set u := t / M with hu
  set ν := ∑ i ∈ s, avg (Q i) with hν
  have hu0 : 0 ≤ u := by positivity
  have hexp : Real.exp (-u) - 1 ≤ -u + u ^ 2 / 2 := by
    have h := Real.quadratic_le_exp_of_nonneg hu0
    rw [Real.exp_neg, sub_le_iff_le_add, inv_le_comm₀ (Real.exp_pos _) (by nlinarith [sq_nonneg (u-1)])]
    refine le_trans ?_ h
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (u-1)])]
    nlinarith [pow_nonneg hu0 4, pow_nonneg hu0 3]
  have hm0 : 0 ≤ ν := sum_nonneg fun i hi => avg_nonneg (h0 i hi)
  calc pr (fun w => ∑ i ∈ s, Q i w ≤ μ - t)
      ≤ avg (fun w => Real.exp ((-u) * ∑ i ∈ s, Q i w + u * (ν - t))) :=
        pr_le_avg_exp fun w hw => by nlinarith
    _ = Real.exp (u * (ν - t)) * avg (fun w => Real.exp ((-u) * ∑ i ∈ s, Q i w)) := by
        rw [← avg_mul_left]
        congr 1; funext w; rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (u * (ν - t)) * Real.exp (ν * (-u + u ^ 2 / 2)) := by
        refine mul_le_mul_of_nonneg_left ((avg_exp_sum_le s hQ hS h0 h1 (-u)).trans ?_)
          (Real.exp_pos _).le
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hexp hm0)
    _ = Real.exp (ν * u ^ 2 / 2 - u * t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (M * u ^ 2 / 2 - u * t) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
    _ = Real.exp (-(t ^ 2 / (2 * M))) := by
        congr 1; rw [hu]; field_simp; ring

end Product

end ShatteredMatchings
