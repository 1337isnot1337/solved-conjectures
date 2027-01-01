/-
Colourful no-dimensional Tverberg constants, after
`results/polyanskii-banach-tverberg/PROOF.md`.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.TietzeExtension

namespace BanachTverberg

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r k : ℕ}

/-- The colour-`a` part of the transversal partition `σ` of the colour classes `q`. -/
def part (q : Fin r → Fin k → E) (σ : Fin r → Equiv.Perm (Fin k)) (a : Fin k) : Fin r → E :=
  fun j => q j (σ j a)

/-- The closed ball of radius `ρ` about `o` meets the convex hull of every part. -/
def Meets (q : Fin r → Fin k → E) (σ : Fin r → Equiv.Perm (Fin k)) (o : E) (ρ : ℝ) : Prop :=
  ∀ a, ∃ p ∈ convexHull ℝ (Set.range (part q σ a)), ‖p - o‖ ≤ ρ

/-- The centroid of a part. -/
noncomputable def centroid (q : Fin r → Fin k → E) (σ : Fin r → Equiv.Perm (Fin k))
    (a : Fin k) : E :=
  (r : ℝ)⁻¹ • ∑ j, part q σ a j

theorem centroid_mem [NeZero r] (q : Fin r → Fin k → E) (σ : Fin r → Equiv.Perm (Fin k))
    (a : Fin k) : centroid q σ a ∈ convexHull ℝ (Set.range (part q σ a)) := by
  have r0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  rw [centroid, smul_sum]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) (by simp [r0])
    fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩

theorem norm_average_le [NeZero r] {f : Fin r → E} {D : ℝ} (h : ∀ j, ‖f j‖ ≤ D) :
    ‖(r : ℝ)⁻¹ • ∑ j, f j‖ ≤ D := by
  have r0 : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_neZero r)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun j _ => h j).trans (by simp))

/-- Centroids are no farther apart than two points of one colour class. -/
theorem centroid_sub_le [NeZero r] {q : Fin r → Fin k → E} {D : ℝ}
    (h : ∀ j i i', ‖q j i - q j i'‖ ≤ D) (σ : Fin r → Equiv.Perm (Fin k)) (a b : Fin k) :
    ‖centroid q σ a - centroid q σ b‖ ≤ D := by
  rw [centroid, centroid, ← smul_sub, ← sum_sub_distrib]
  exact norm_average_le fun j => h _ _ _

/-- With two or more colour classes, centroids are no farther apart than the largest distance
between points of different classes: compare each class with the next one. -/
theorem centroid_sub_le_inter {q : Fin r → Fin k → E} {D : ℝ} (two : 2 ≤ r)
    (h : ∀ j j', j ≠ j' → ∀ i i', ‖q j i - q j' i'‖ ≤ D) (σ : Fin r → Equiv.Perm (Fin k))
    (a b : Fin k) : ‖centroid q σ a - centroid q σ b‖ ≤ D := by
  have : NeZero r := ⟨by omega⟩
  have shift : ∑ j, part q σ b j = ∑ j, part q σ b (j + 1) :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin r)) (part q σ b)).symm
  rw [centroid, centroid, shift, ← smul_sub, ← sum_sub_distrib]
  refine norm_average_le fun j => h _ _ (fun e => ?_) _ _
  have one : (1 : Fin r) = 0 := by simpa using e
  have := congrArg Fin.val one
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The mean of `k` points of diameter `D` is within `(k - 1) / k * D` of each of them. -/
theorem norm_sub_mean_le (c : Fin k → E) {D : ℝ} (h : ∀ a b, ‖c a - c b‖ ≤ D) (a : Fin k) :
    ‖c a - (k : ℝ)⁻¹ • ∑ b, c b‖ ≤ (k - 1) / k * D := by
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 a.pos
  have e : c a - (k : ℝ)⁻¹ • ∑ b, c b = (k : ℝ)⁻¹ • ∑ b, (c a - c b) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ k0.ne', one_smul]
  have le : ‖∑ b, (c a - c b)‖ ≤ (k - 1) * D := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_erase univ (a := a) (by simp)]
    refine (sum_le_sum fun b _ => h a b).trans_eq ?_
    rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ k from a.pos), Nat.cast_one]
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg k0.le, inv_mul_le_iff₀ k0]
  refine le.trans_eq ?_
  field_simp

/-- **The universal ceiling.** In every real normed space some ball of radius
`(k - 1) / k * D` meets all parts of every transversal partition. -/
theorem ceiling [NeZero r] {q : Fin r → Fin k → E} {D : ℝ}
    (h : ∀ j i i', ‖q j i - q j i'‖ ≤ D) (σ : Fin r → Equiv.Perm (Fin k)) :
    ∃ o, Meets q σ o ((k - 1) / k * D) :=
  ⟨_, fun a => ⟨_, centroid_mem q σ a,
    norm_sub_mean_le _ (centroid_sub_le h σ) a⟩⟩

/-- The universal ceiling for the diameter between different colour classes. -/
theorem ceiling_inter {q : Fin r → Fin k → E} {D : ℝ} (two : 2 ≤ r)
    (h : ∀ j j', j ≠ j' → ∀ i i', ‖q j i - q j' i'‖ ≤ D) (σ : Fin r → Equiv.Perm (Fin k)) :
    ∃ o, Meets q σ o ((k - 1) / k * D) :=
  have : NeZero r := ⟨by omega⟩
  ⟨_, fun a => ⟨_, centroid_mem q σ a,
    norm_sub_mean_le _ (centroid_sub_le_inter two h σ) a⟩⟩

/-! ### Supremum norms -/

/-- In a space of bounded continuous functions the midpoint of the pointwise minimum and
maximum is within half the diameter of each of finitely many functions. -/
theorem exists_midpoint {T : Type*} [TopologicalSpace T] [NeZero k]
    (c : Fin k → BoundedContinuousFunction T ℝ) {D : ℝ} (h : ∀ a b, ‖c a - c b‖ ≤ D) :
    ∃ o : BoundedContinuousFunction T ℝ, ∀ a, ‖c a - o‖ ≤ D / 2 := by
  have D0 : 0 ≤ D := (norm_nonneg _).trans (h 0 0)
  have ne : (univ : Finset (Fin k)).Nonempty := univ_nonempty
  have hi : Continuous fun t => univ.sup' ne fun a => c a t :=
    Continuous.finset_sup'_apply ne fun a _ => (c a).continuous
  have lo : Continuous fun t => univ.inf' ne fun a => c a t :=
    Continuous.finset_inf'_apply ne fun a _ => (c a).continuous
  let mid : C(T, ℝ) :=
    ⟨fun t => (univ.inf' ne (fun a => c a t) + univ.sup' ne fun a => c a t) / 2,
      (lo.add hi).div_const 2⟩
  have close : ∀ a t, ‖c a t - mid t‖ ≤ D / 2 := by
    intro a t
    have gap : ∀ x y : Fin k, c x t - c y t ≤ D := fun x y => by
      refine le_trans (le_abs_self _) (le_trans ?_ (h x y))
      exact (c x - c y).norm_coe_le_norm t
    have l1 : univ.inf' ne (fun a => c a t) ≤ c a t := inf'_le _ (mem_univ a)
    have u1 : c a t ≤ univ.sup' ne (fun a => c a t) := le_sup' (fun a => c a t) (mem_univ a)
    obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' ne fun a => c a t
    obtain ⟨y, -, hy⟩ := exists_mem_eq_inf' ne fun a => c a t
    have := gap x y
    rw [Real.norm_eq_abs, abs_le]
    change -(D / 2) ≤ c a t - (_ + _) / 2 ∧ c a t - (_ + _) / 2 ≤ D / 2
    constructor <;> linarith
  have bound : ∀ t, ‖mid t‖ ≤ ‖c 0‖ + D / 2 := by
    intro t
    have := norm_sub_norm_le (mid t) (c 0 t)
    rw [norm_sub_rev] at this
    have := close 0 t
    have := (c 0).norm_coe_le_norm t
    linarith
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup mid mid.continuous _ bound,
    fun a => ?_⟩
  exact (BoundedContinuousFunction.norm_le (by linarith)).2 fun t => close a t

/-- **Supremum norms, upper bound.** In `ℓ∞`, `C([0,1])` and every space of bounded
continuous functions some ball of radius `D / 2` meets all parts. -/
theorem half_upper {T : Type*} [TopologicalSpace T] [NeZero r] [NeZero k]
    {q : Fin r → Fin k → BoundedContinuousFunction T ℝ} {D : ℝ}
    (h : ∀ j i i', ‖q j i - q j i'‖ ≤ D) (σ : Fin r → Equiv.Perm (Fin k)) :
    ∃ o, Meets q σ o (D / 2) := by
  obtain ⟨o, ho⟩ := exists_midpoint _ (centroid_sub_le h σ)
  exact ⟨o, fun a => ⟨_, centroid_mem q σ a, ho a⟩⟩

/-- The same for the diameter between different colour classes. -/
theorem half_upper_inter {T : Type*} [TopologicalSpace T] [NeZero k]
    {q : Fin r → Fin k → BoundedContinuousFunction T ℝ} {D : ℝ} (two : 2 ≤ r)
    (h : ∀ j j', j ≠ j' → ∀ i i', ‖q j i - q j' i'‖ ≤ D) (σ : Fin r → Equiv.Perm (Fin k)) :
    ∃ o, Meets q σ o (D / 2) := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨o, ho⟩ := exists_midpoint _ (centroid_sub_le_inter two h σ)
  exact ⟨o, fun a => ⟨_, centroid_mem q σ a, ho a⟩⟩

/-- **Supremum norms, lower bound.** On every infinite normal `T₁` space, so in `ℓ∞` and in
`C([0,1])`, there are colour classes of diameter at most `2` for which every ball meeting all
parts has radius at least `1`. -/
theorem half_lower (T : Type*) [TopologicalSpace T] [T1Space T] [NormalSpace T] [Infinite T]
    (r k : ℕ) (two : 2 ≤ k) :
    ∃ q : Fin r → Fin k → BoundedContinuousFunction T ℝ,
      Function.Injective (fun x : Fin r × Fin k => q x.1 x.2) ∧
      (∀ j i j' i', ‖q j i - q j' i'‖ ≤ 2) ∧
      ∀ σ o ρ, Meets q σ o ρ → 1 ≤ ρ := by
  -- one node of `T` for each choice of signs
  let e : (Fin r × Fin k → Bool) → T := fun s =>
    Infinite.natEmbedding T (Fintype.equivFin (Fin r × Fin k → Bool) s)
  have einj : Function.Injective e := fun a b h =>
    (Fintype.equivFin _).injective (Fin.val_injective ((Infinite.natEmbedding T).injective h))
  have closed : Topology.IsClosedEmbedding e :=
    continuous_of_discreteTopology.isClosedEmbedding einj
  let f : Fin r × Fin k → BoundedContinuousFunction (Fin r × Fin k → Bool) ℝ := fun x =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun s => if s x then 1 else -1, continuous_of_discreteTopology⟩
  have small : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun s => ?_
    change ‖if s x then (1 : ℝ) else -1‖ ≤ 1
    split_ifs <;> simp
  choose g gnorm gext using fun x =>
    BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding (f x) closed
  let q : Fin r → Fin k → BoundedContinuousFunction T ℝ := fun j i => g (j, i)
  have node : ∀ j i s, q j i (e s) = if s (j, i) then 1 else -1 := fun j i s =>
    congrFun (gext (j, i)) s
  refine ⟨q, fun x y h => ?_, fun j i j' i' => ?_, fun σ o ρ meets => ?_⟩
  · have := congrArg (fun F : BoundedContinuousFunction T ℝ => F (e fun z => decide (z = x))) h
    simp only [node, Prod.mk.eta, decide_true, ite_true, decide_eq_true_eq] at this
    split_ifs at this with c
    · exact c.symm
    · norm_num at this
  · refine (norm_sub_le _ _).trans ?_
    have a := gnorm (j, i) ▸ small (j, i)
    have b := gnorm (j', i') ▸ small (j', i')
    exact (add_le_add a b).trans (by norm_num)
  · let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    have ab : a ≠ b := by simp [a, b, Fin.ext_iff]
    let s : Fin r × Fin k → Bool := fun x => decide (σ x.1 a = x.2)
    have flat : ∀ (c : Fin k) (v : ℝ), (∀ j, part q σ c j (e s) = v) →
        ∀ p ∈ convexHull ℝ (Set.range (part q σ c)), p (e s) = v := by
      intro c v h p hp
      have convex : Convex ℝ {F : BoundedContinuousFunction T ℝ | F (e s) = v} := by
        intro F hF G hG α β _ _ sum
        simp only [Set.mem_ofPred_eq, BoundedContinuousFunction.coe_add,
          BoundedContinuousFunction.coe_smul, Pi.add_apply, smul_eq_mul] at hF hG ⊢
        rw [hF, hG, ← add_mul, sum, one_mul]
      exact convexHull_min (Set.range_subset_iff.2 h) convex hp
    obtain ⟨p, hp, dp⟩ := meets a
    obtain ⟨p', hp', dp'⟩ := meets b
    have va : p (e s) = 1 := flat a 1 (fun j => by
      change q j (σ j a) (e s) = 1
      rw [node]; simp [s]) p hp
    have vb : p' (e s) = -1 := flat b (-1) (fun j => by
      change q j (σ j b) (e s) = -1
      rw [node]; simp [s, (σ j).injective.eq_iff, ab]) p' hp'
    have h1 := ((p - o).norm_coe_le_norm (e s)).trans dp
    have h2 := ((p' - o).norm_coe_le_norm (e s)).trans dp'
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, va, Real.norm_eq_abs, abs_le] at h1
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, vb, Real.norm_eq_abs, abs_le] at h2
    linarith

/-! ### The `ℓ₁` norm -/

/-- A point of the convex hull of a finite family is a convex combination of it. -/
theorem exists_weights {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Fin r → V) {p : V}
    (hp : p ∈ convexHull ℝ (Set.range f)) :
    ∃ w : Fin r → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • f j = p := by
  let S : Set V := {x | ∃ w : Fin r → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • f j = x}
  have sub : Set.range f ⊆ S := by
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, fun i => ?_, by simp, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · simp [Pi.single_apply, ite_smul]
  have convex : Convex ℝ S := by
    rintro x ⟨u, u0, u1, rfl⟩ y ⟨v, v0, v1, rfl⟩ α β hα hβ sum
    refine ⟨fun j => α * u j + β * v j, fun j => ?_, ?_, ?_⟩
    · have := u0 j; have := v0 j; positivity
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, u1, v1, mul_one, mul_one, sum]
    · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
  exact convexHull_min sub convex hp

/-- If at most half of the numbers are positive and the rest vanish, zero is a median. -/
theorem sum_le_sum_abs_sub {m : ℕ} (x : Fin k → ℝ) (half : 2 * m ≤ k)
    (few : #(univ.filter fun a => x a ≠ 0) ≤ m) (t : ℝ) : ∑ a, x a ≤ ∑ a, |x a - t| := by
  have each : ∀ a, x a + (if x a ≠ 0 then -|t| else |t|) ≤ |x a - t| := by
    intro a
    split_ifs with h
    · have := le_abs_self (x a - t)
      have := le_abs_self t
      linarith
    · rw [not_not.1 h, zero_add, zero_sub, abs_neg]
  refine le_trans ?_ (sum_le_sum fun a _ => each a)
  rw [sum_add_distrib, sum_ite]
  simp only [sum_const, nsmul_eq_mul]
  have split := card_filter_add_card_filter_not (s := univ) fun a : Fin k => x a ≠ 0
  rw [card_univ, Fintype.card_fin] at split
  have : (#(univ.filter fun a => x a ≠ 0) : ℝ) ≤ #(univ.filter fun a => ¬x a ≠ 0) := by
    exact_mod_cast (by omega :
      #(univ.filter fun a => x a ≠ 0) ≤ #(univ.filter fun a => ¬x a ≠ 0))
  nlinarith [abs_nonneg t]

/-- The `m`-element subsets of the colours. -/
abbrev Blocks (k m : ℕ) := {A : Finset (Fin k) // A ∈ powersetCard m univ}

/-- The number of `m`-sets containing `i` and avoiding a set of other points. -/
theorem card_blocks {m : ℕ} (m0 : 0 < m) (i : Fin k) (N : Finset (Fin k)) (iN : i ∉ N) :
    #(univ.filter fun A : Blocks k m => i ∈ A.1 ∧ Disjoint A.1 N) =
      (k - 1 - #N).choose (m - 1) := by
  have size : #((univ.erase i) \ N) = k - 1 - #N := by
    rw [card_sdiff_of_subset (fun x hx => mem_erase.2 ⟨fun e => iN (by rw [← e]; exact hx), mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [← size, ← card_powersetCard]
  refine card_bij (fun A _ => A.1.erase i) (fun A hA => ?_) (fun A hA B hB h => ?_)
    fun B hB => ?_
  · rw [mem_filter] at hA
    obtain ⟨-, hi, dis⟩ := hA
    have c := (mem_powersetCard.1 A.2).2
    rw [mem_powersetCard]
    refine ⟨fun x hx => ?_, by rw [card_erase_of_mem hi, c]⟩
    rw [mem_erase] at hx
    exact mem_sdiff.2 ⟨mem_erase.2 ⟨hx.1, mem_univ _⟩, disjoint_left.1 dis hx.2⟩
  · rw [mem_filter] at hA hB
    refine Subtype.ext ?_
    rw [← insert_erase hA.2.1, ← insert_erase hB.2.1, h]
  · rw [mem_powersetCard] at hB
    have iB : i ∉ B := fun h => (mem_erase.1 (mem_sdiff.1 (hB.1 h)).1).1 rfl
    have card : #(insert i B) = m := by
      rw [card_insert_of_notMem iB, hB.2]; omega
    refine ⟨⟨insert i B, mem_powersetCard.2 ⟨subset_univ _, card⟩⟩,
      mem_filter.2 ⟨mem_univ _, mem_insert_self _ _, ?_⟩, erase_insert iB⟩
    rw [disjoint_insert_left]
    exact ⟨iN, disjoint_left.2 fun x hx => (mem_sdiff.1 (hB.1 hx)).2⟩

/-- **`ℓ₁`, lower bound.** A finite-dimensional `ℓ₁` space carries colour classes of
diameter `D` for which every ball meeting all parts has radius at least
`(k - 1) / (2 (k - ⌊k/2⌋)) * D`. -/
theorem l1_lower (r k : ℕ) [NeZero r] (two : 2 ≤ k) :
    ∃ (q : Fin r → Fin k → PiLp 1 fun _ : Fin r × Blocks k (k / 2) => ℝ) (D : ℝ), 0 < D ∧
      Function.Injective (fun x : Fin r × Fin k => q x.1 x.2) ∧
      (∀ j i i', ‖q j i - q j i'‖ ≤ D) ∧
      ∀ σ o ρ, Meets q σ o ρ → (k - 1) / (2 * (k - (k / 2 : ℕ))) * D ≤ ρ := by
  set m := k / 2 with hm
  have m0 : 0 < m := by omega
  have mk : m < k := by omega
  let q : Fin r → Fin k → PiLp 1 fun _ : Fin r × Blocks k m => ℝ :=
    fun j i => WithLp.toLp 1 fun x => if x.1 = j ∧ i ∈ x.2.1 then 1 else 0
  have norm_eq : ∀ x : PiLp 1 fun _ : Fin r × Blocks k m => ℝ,
      ‖x‖ = ∑ j, ∑ A, |x (j, A)| := by
    intro x
    rw [PiLp.norm_eq_of_L1, Fintype.sum_prod_type]
    rfl
  set P := (k - 2).choose (m - 1) with hP
  set Q := (k - 1).choose (m - 1) with hQ
  have P0 : 0 < P := Nat.choose_pos (by omega)
  -- two points of one colour class
  have within : ∀ j i i', i ≠ i' → ‖q j i - q j i'‖ = 2 * P := by
    intro j i i' ne
    have one : ∀ a b : Fin k, a ≠ b →
        ∑ A : Blocks k m, (if a ∈ A.1 ∧ b ∉ A.1 then (1 : ℝ) else 0) = P := by
      intro a b ab
      rw [sum_boole]
      congr 1
      have := card_blocks m0 a {b} (by simpa using ab)
      simp only [disjoint_singleton_right, card_singleton] at this
      rw [this, hP, show k - 1 - 1 = k - 2 by omega]
    rw [norm_eq, sum_eq_single j]
    · have : ∀ A : Blocks k m, |(q j i - q j i') (j, A)| =
          (if i ∈ A.1 ∧ i' ∉ A.1 then (1 : ℝ) else 0) +
            if i' ∈ A.1 ∧ i ∉ A.1 then 1 else 0 := by
        intro A
        change |(if j = j ∧ i ∈ A.1 then (1 : ℝ) else 0) -
          (if j = j ∧ i' ∈ A.1 then 1 else 0)| = _
        by_cases x : i ∈ A.1 <;> by_cases y : i' ∈ A.1 <;> simp [x, y]
      rw [sum_congr rfl fun A _ => this A, sum_add_distrib, one i i' ne, one i' i ne.symm, two_mul]
    · intro j' _ ne'
      refine sum_eq_zero fun A _ => ?_
      change |(if j' = j ∧ i ∈ A.1 then (1 : ℝ) else 0) -
        (if j' = j ∧ i' ∈ A.1 then 1 else 0)| = 0
      simp [ne']
    · exact fun h => (h (mem_univ _)).elim
  have inj : Function.Injective fun x : Fin r × Fin k => q x.1 x.2 := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    change q j i = q j' i' at h
    have jj : j = j' := by
      by_contra ne
      have pos : 0 < #(univ.filter fun A : Blocks k m => i ∈ A.1 ∧ Disjoint A.1 ∅) := by
        rw [card_blocks m0 i ∅ (notMem_empty _)]
        exact Nat.choose_pos (by rw [card_empty]; omega)
      obtain ⟨A, hA⟩ := card_pos.1 pos
      have := congrArg (fun f => f (j, A)) h
      change (if j = j ∧ i ∈ A.1 then (1 : ℝ) else 0) = if j = j' ∧ i' ∈ A.1 then 1 else 0 at this
      simp [(mem_filter.1 hA).2.1, ne] at this
    subst jj
    by_contra ne
    have ii : i ≠ i' := fun e => ne (by rw [e])
    have := within j i i' ii
    rw [h, sub_self, norm_zero] at this
    have : (0 : ℝ) < P := Nat.cast_pos.2 P0
    linarith
  refine ⟨q, 2 * P, by positivity, inj, fun j i i' => ?_, fun σ o ρ meets => ?_⟩
  · rcases eq_or_ne i i' with rfl | ne
    · rw [sub_self, norm_zero]; positivity
    · exact (within j i i' ne).le
  choose p hp dist using meets
  choose w w0 w1 wp using fun a => exists_weights _ (hp a)
  have coord : ∀ a j A, p a (j, A) = if σ j a ∈ A.1 then w a j else 0 := by
    intro a j A
    rw [← wp a, WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single j]
    · change w a j * (if j = j ∧ σ j a ∈ A.1 then (1 : ℝ) else 0) = _
      simp
    · intro j' _ ne
      change w a j' * (if j = j' ∧ σ j' a ∈ A.1 then (1 : ℝ) else 0) = 0
      simp [ne.symm]
    · exact fun h => (h (mem_univ _)).elim
  have median : ∀ j A, ∑ a, p a (j, A) ≤ ∑ a, |(p a - o) (j, A)| := by
    intro j A
    refine sum_le_sum_abs_sub (m := m) (fun a => p a (j, A)) (by omega) ?_ (o (j, A))
    refine (card_le_card_of_injOn (σ j) (t := A.1) (fun a ha => ?_)
      (σ j).injective.injOn).trans (mem_powersetCard.1 A.2).2.le
    rw [mem_coe, mem_filter] at ha
    by_contra h
    rw [mem_coe] at h
    exact ha.2 (by rw [coord, ite_eq_right h])
  have mass : ∀ j, ∑ a, ∑ A, p a (j, A) = Q * ∑ a, w a j := by
    intro j
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have := card_blocks m0 (σ j a) ∅ (notMem_empty _)
    simp only [disjoint_empty_right, and_true, card_empty, Nat.sub_zero] at this
    simp only [coord]
    rw [← sum_filter, sum_const, this, nsmul_eq_mul, hQ]
  have total : (k : ℝ) * Q ≤ ∑ a : Fin k, ‖p a - o‖ := by
    calc (k : ℝ) * Q = ∑ j : Fin r, ∑ A : Blocks k m, ∑ a, p a (j, A) / (r : ℝ) * r := by
          have r0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
          have : ∑ j : Fin r, ∑ A : Blocks k m, ∑ a, p a (j, A) = (k : ℝ) * Q := by
            calc _ = ∑ j : Fin r, (Q : ℝ) * ∑ a, w a j := by
                  refine sum_congr rfl fun j _ => ?_
                  rw [sum_comm, mass]
              _ = (Q : ℝ) * ∑ a, ∑ j, w a j := by rw [← mul_sum, sum_comm]
              _ = (k : ℝ) * Q := by
                  simp [w1, mul_comm]
          rw [← this]
          simp only [div_mul_cancel₀ _ r0]
      _ ≤ ∑ j : Fin r, ∑ A : Blocks k m, ∑ a, |(p a - o) (j, A)| := by
          have r0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
          simp only [div_mul_cancel₀ _ r0]
          exact sum_le_sum fun j _ => sum_le_sum fun A _ => median j A
      _ = ∑ a, ‖p a - o‖ := by
          simp only [norm_eq]
          exact (sum_congr rfl fun j _ => sum_comm).trans sum_comm
  have upper : ∑ a : Fin k, ‖p a - o‖ ≤ (k : ℝ) * ρ :=
    (sum_le_sum fun a _ => dist a).trans_eq (by simp)
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have Qρ : (Q : ℝ) ≤ ρ := le_of_mul_le_mul_left (total.trans upper) k0
  refine le_trans (le_of_eq ?_) Qρ
  have choose : (P : ℝ) * ((k : ℝ) - 1) = Q * ((k : ℝ) - m) := by
    have := Nat.choose_mul_succ_eq (k - 2) (m - 1)
    rw [show k - 2 + 1 = k - 1 by omega, show k - 1 - (m - 1) = k - m by omega] at this
    have := congrArg (fun n : ℕ => (n : ℝ)) this
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub mk.le,
      Nat.cast_one, ← hP, ← hQ] using this
  have km : (k : ℝ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast mk.ne')
  field_simp
  linear_combination choose

/-- **`ℓ₁`, even `k`.** The lower bound meets the universal ceiling: the constant is
`(k - 1) / k`. -/
theorem l1_even (r k : ℕ) [NeZero r] (two : 2 ≤ k) (even : Even k) :
    ∃ (q : Fin r → Fin k → PiLp 1 fun _ : Fin r × Blocks k (k / 2) => ℝ) (D : ℝ), 0 < D ∧
      Function.Injective (fun x : Fin r × Fin k => q x.1 x.2) ∧
      (∀ j i i', ‖q j i - q j i'‖ ≤ D) ∧
      (∀ σ, ∃ o, Meets q σ o ((k - 1) / k * D)) ∧
      ∀ σ o ρ, Meets q σ o ρ → (k - 1) / k * D ≤ ρ := by
  obtain ⟨q, D, D0, inj, diam, low⟩ := l1_lower r k two
  refine ⟨q, D, D0, inj, diam, ceiling diam, fun σ o ρ h => ?_⟩
  have half : (2 : ℝ) * (k - (k / 2 : ℕ)) = k := by
    have e : k = 2 * (k / 2) := (Nat.two_mul_div_two_of_even even).symm
    have : (k : ℝ) = 2 * (k / 2 : ℕ) := by exact_mod_cast e
    linarith
  rw [← half]
  convert low σ o ρ h using 3
  rw [half]

end BanachTverberg
