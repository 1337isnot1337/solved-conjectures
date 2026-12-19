import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Yan–Peng sparse perfection: definitions and basic Lagrangian estimates
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

theorem iteT {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

theorem iteF {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An `r`-graph: every edge has exactly `r` vertices. -/
def IsUniform (r : ℕ) (G : Finset (Finset V)) : Prop := ∀ e ∈ G, e.card = r

/-- The probability simplex of weightings of `V`. -/
def simplex (V : Type*) [Fintype V] : Set (V → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The normalized Lagrangian polynomial `r! ∑_{e ∈ G} ∏_{i ∈ e} x_i`. -/
noncomputable def lagPoly (r : ℕ) (G : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  (r.factorial : ℝ) * ∑ e ∈ G, ∏ i ∈ e, x i

/-- The (normalized) Lagrangian `Λ(G) = r! λ(G)`: the supremum over the simplex. -/
noncomputable def lagrangian (r : ℕ) (G : Finset (Finset V)) : ℝ :=
  sSup (lagPoly r G '' simplex V)

/-- `F` (on `Fin t`) embeds in `G`: an injection of vertices mapping edges to edges. -/
def Embeds {t : ℕ} (F : Finset (Finset (Fin t))) (G : Finset (Finset V)) : Prop :=
  ∃ φ : Fin t → V, Function.Injective φ ∧ ∀ e ∈ F, e.image φ ∈ G

/-- The link probability at `i`. -/
noncomputable def link (r : ℕ) (G : Finset (Finset V)) (i : V) (x : V → ℝ) : ℝ :=
  ((r - 1).factorial : ℝ) * ∑ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, x k

end Defs

/-- The complete `r`-graph on `n` vertices. -/
def complete (r n : ℕ) : Finset (Finset (Fin n)) := powersetCard r univ

/-- The Lagrangian density `π_λ(F)`: the supremum of `Λ(G)` over all `F`-free `r`-graphs. -/
noncomputable def lagrangianDensity (r t : ℕ) (F : Finset (Finset (Fin t))) : ℝ :=
  sSup {l : ℝ | ∃ (n : ℕ) (G : Finset (Finset (Fin n))), IsUniform r G ∧ ¬ Embeds F G ∧
    lagrangian r G = l}

/-- `F` is Lagrangian-perfect: `π_λ(F) = r! λ(K^r_{t-1})`. -/
def IsLagrangianPerfect (r t : ℕ) (F : Finset (Finset (Fin t))) : Prop :=
  lagrangianDensity r t F = lagrangian r (complete r (t - 1))

/-- `d_q = (q)_r / q^r`. -/
noncomputable def dval (r q : ℕ) : ℝ := (q.descFactorial r : ℝ) / (q : ℝ) ^ r

/-! ## Tuples versus sets -/

section Tuples

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weight of an ordered tuple of draws. -/
noncomputable def tw {k : ℕ} (x : V → ℝ) (f : Fin k → V) : ℝ := ∏ j, x (f j)

theorem tw_nonneg {k : ℕ} {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (f : Fin k → V) : 0 ≤ tw x f :=
  prod_nonneg fun _ _ => hx _

theorem tw_eq_prod_image {k : ℕ} (x : V → ℝ) {f : Fin k → V} (hf : Function.Injective f) :
    tw x f = ∏ i ∈ univ.image f, x i := by
  rw [prod_image (fun a _ b _ h => hf h)]; rfl

theorem card_inj_image_eq (k : ℕ) (S : Finset V) (hS : S.card = k) :
    (univ.filter (fun f : Fin k → V => Function.Injective f ∧ univ.image f = S)).card =
      k.factorial := by
  classical
  have h1 : Fintype.card (Fin k ↪ S) = k.factorial := by
    rw [Fintype.card_embedding_eq]; simp [hS, Nat.descFactorial_self]
  rw [← h1, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun φ _ => fun j => (φ j : V)) ?_ ?_ ?_
  · intro φ _
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun a b h => φ.injective (Subtype.ext h), ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_image, mem_univ, true_and] at hv
      obtain ⟨j, rfl⟩ := hv
      exact (φ j).2
    · rw [hS, card_image_of_injective _ (fun a b h => φ.injective (Subtype.ext h))]
      simp
  · intro a _ b _ h
    ext j
    exact congrFun h j
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    refine ⟨⟨fun j => ⟨f j, ?_⟩, fun a b h => hf.1 (congrArg Subtype.val h)⟩, mem_univ _, rfl⟩
    rw [← hf.2]; exact mem_image_of_mem _ (mem_univ _)

/-- Summing a function of the image over injective tuples. -/
theorem sum_inj_tuple (k : ℕ) (w : Finset V → ℝ) :
    ∑ f ∈ univ.filter (fun f : Fin k → V => Function.Injective f), w (univ.image f) =
      (k.factorial : ℝ) * ∑ S ∈ powersetCard k (univ : Finset V), w S := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun f => univ.image f) (t := powersetCard k univ)]
  · rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hSc : S.card = k := (mem_powersetCard.1 hS).2
    rw [sum_congr rfl (g := fun _ => w S)]
    · rw [sum_const, filter_filter, card_inj_image_eq k S hSc, nsmul_eq_mul]
    · intro f hf
      rw [(mem_filter.1 hf).2]
  · intro f hf
    have hf' := (mem_filter.1 hf).2
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_image_of_injective _ hf']; simp⟩

theorem sum_tuple_prod (k : ℕ) (h : Fin k → V → ℝ) :
    ∑ f : Fin k → V, ∏ j, h j (f j) = ∏ j, ∑ v, h j v :=
  (Fintype.prod_sum h).symm

theorem sum_tw (k : ℕ) (x : V → ℝ) : ∑ f : Fin k → V, tw x f = (∑ v, x v) ^ k := by
  unfold tw; rw [sum_tuple_prod]; simp

/-- Probability that `k` independent draws are distinct. -/
noncomputable def injSum (k : ℕ) (x : V → ℝ) : ℝ :=
  ∑ f ∈ univ.filter (fun f : Fin k → V => Function.Injective f), tw x f

theorem tw_cons {k : ℕ} (x : V → ℝ) (i : V) (f : Fin k → V) :
    tw x (Fin.cons i f : Fin (k + 1) → V) = x i * tw x f := by
  unfold tw; rw [Fin.prod_univ_succ]; simp

theorem sum_not_range {k : ℕ} (x : V → ℝ) (hsum : ∑ v, x v = 1) {f : Fin k → V}
    (hf : Function.Injective f) :
    ∑ i, (if i ∈ Set.range f then 0 else x i) = 1 - ∑ j, x (f j) := by
  have h1 : ∑ i, x i = ∑ i ∈ univ.image f, x i + ∑ i ∈ univ.filter (fun i => i ∉ univ.image f), x i := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ univ.image f)]
    congr 1
    rw [filter_mem_eq_inter, univ_inter]
  rw [sum_image (fun a _ b _ h => hf h)] at h1
  have h2 : ∑ i, (if i ∈ Set.range f then 0 else x i) =
      ∑ i ∈ univ.filter (fun i => i ∉ univ.image f), x i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [Set.mem_range, mem_image, mem_univ, true_and]
    split_ifs <;> simp_all
  rw [h2]; linarith

theorem injSum_succ (k : ℕ) (x : V → ℝ) (hsum : ∑ v, x v = 1) :
    injSum (k + 1) x = injSum k x -
      ∑ j : Fin k, ∑ f ∈ univ.filter (fun f : Fin k → V => Function.Injective f),
        tw x f * x (f j) := by
  unfold injSum
  rw [sum_filter, ← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type, sum_comm]
  have key : ∀ f : Fin k → V, ∑ i : V,
      (if Function.Injective ((Fin.consEquiv fun _ => V) (i, f)) then
        tw x ((Fin.consEquiv fun _ => V) (i, f)) else 0) =
      if Function.Injective f then tw x f * (1 - ∑ j, x (f j)) else 0 := by
    intro f
    have hc : ∀ i, (Fin.consEquiv fun _ => V) (i, f) = (Fin.cons i f : Fin (k + 1) → V) :=
      fun _ => rfl
    simp only [hc, Fin.cons_injective_iff, tw_cons]
    by_cases hf : Function.Injective f
    · simp only [hf, and_true, ite_true]
      rw [← sum_not_range x hsum hf, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · simp [hf]
  rw [sum_congr rfl fun f _ => key f, ← sum_filter, sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sub, mul_one, mul_sum]

theorem sum_tw_mul (k : ℕ) (x : V → ℝ) (hsum : ∑ v, x v = 1) (j : Fin k) :
    ∑ f : Fin k → V, tw x f * x (f j) = ∑ v, x v ^ 2 := by
  have : ∀ f : Fin k → V, tw x f * x (f j) =
      ∏ l, (fun l v => x v * (if l = j then x v else 1)) l (f l) := by
    intro f
    simp only [tw]
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  rw [sum_congr rfl fun f _ => this f, sum_tuple_prod k (fun l v => x v * if l = j then x v else 1)]
  have h2 : ∀ l, ∑ v, x v * (if l = j then x v else 1) = if l = j then ∑ v, x v ^ 2 else 1 := by
    intro l
    split_ifs
    · simp [sq]
    · simp [hsum]
  rw [prod_congr rfl fun l _ => h2 l, prod_ite_eq' univ j]
  simp

theorem injSum_le_one (k : ℕ) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ v, x v = 1) :
    injSum k x ≤ 1 := by
  calc injSum k x ≤ ∑ f : Fin k → V, tw x f :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => tw_nonneg hx f)
    _ = 1 := by rw [sum_tw, hsum, one_pow]

/-- Complement of injectivity: the probability of a collision. -/
theorem sum_not_inj (k : ℕ) (x : V → ℝ) (hsum : ∑ v, x v = 1) :
    ∑ f ∈ univ.filter (fun f : Fin k → V => ¬ Function.Injective f), tw x f = 1 - injSum k x := by
  unfold injSum
  have := sum_filter_add_sum_filter_not (univ : Finset (Fin k → V))
    (fun f => Function.Injective f) (tw x)
  rw [sum_tw, hsum, one_pow] at this
  linarith

/-- Union bound for collisions. -/
theorem one_sub_injSum_le (k : ℕ) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ v, x v = 1) :
    1 - injSum k x ≤ (k * (k - 1) / 2 : ℝ) * ∑ v, x v ^ 2 := by
  induction k with
  | zero =>
    have : injSum 0 x = 1 := by
      unfold injSum
      have h0 : univ.filter (fun f : Fin 0 → V => Function.Injective f) = univ :=
        filter_true_of_mem fun f _ => fun a => Fin.elim0 a
      rw [h0, sum_tw, hsum, one_pow]
    simp [this]
  | succ k ih =>
    rw [injSum_succ k x hsum]
    have hb : ∀ j : Fin k, ∑ f ∈ univ.filter (fun f : Fin k → V => Function.Injective f),
        tw x f * x (f j) ≤ ∑ v, x v ^ 2 := by
      intro j
      rw [← sum_tw_mul k x hsum j]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun f _ _ => mul_nonneg (tw_nonneg hx f) (hx _))
    have hs := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin k))) => hb j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast
    nlinarith

/-- Second-order collision estimate. -/
theorem injSum_le (k : ℕ) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ v, x v = 1) {μ : ℝ}
    (hμ : ∀ i, x i ≤ μ) :
    injSum k x ≤ 1 - (k * (k - 1) / 2 : ℝ) * ∑ v, x v ^ 2 + (k : ℝ) ^ 4 * μ * ∑ v, x v ^ 2 := by
  have hS : 0 ≤ ∑ v, x v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
  have hμ0 : 0 ≤ μ := by
    by_contra h
    have h' : μ < 0 := lt_of_not_ge h
    have : ∑ v, x v ≤ 0 := sum_nonpos fun v _ => le_trans (hμ v) h'.le
    linarith
  induction k with
  | zero =>
    have : injSum 0 x = 1 := by
      unfold injSum
      have h0 : univ.filter (fun f : Fin 0 → V => Function.Injective f) = univ :=
        filter_true_of_mem fun f _ => fun a => Fin.elim0 a
      rw [h0, sum_tw, hsum, one_pow]
    simp [this]
  | succ k ih =>
    rw [injSum_succ k x hsum]
    have hb : ∀ j : Fin k, ∑ v, x v ^ 2 - μ * (1 - injSum k x) ≤
        ∑ f ∈ univ.filter (fun f : Fin k → V => Function.Injective f), tw x f * x (f j) := by
      intro j
      have h1 := sum_filter_add_sum_filter_not (univ : Finset (Fin k → V))
        (fun f => Function.Injective f) (fun f => tw x f * x (f j))
      rw [sum_tw_mul k x hsum j] at h1
      have h2 : ∑ f ∈ univ.filter (fun f : Fin k → V => ¬ Function.Injective f), tw x f * x (f j)
          ≤ μ * (1 - injSum k x) := by
        rw [← sum_not_inj k x hsum, mul_sum]
        refine sum_le_sum fun f _ => ?_
        rw [mul_comm μ]
        exact mul_le_mul_of_nonneg_left (hμ _) (tw_nonneg hx f)
      linarith
    have hs := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin k))) => hb j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hu := one_sub_injSum_le k hx hsum
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hμS : 0 ≤ μ * ∑ v, x v ^ 2 := mul_nonneg hμ0 hS
    push_cast
    have e1 : (k : ℝ) * (μ * (1 - injSum k x)) ≤ k * (μ * ((k * (k - 1) / 2 : ℝ) * ∑ v, x v ^ 2)) := by
      gcongr
    have e2 : (k : ℝ) ^ 4 + k * (k * (k - 1) / 2) ≤ ((k : ℝ) + 1) ^ 4 := by
      nlinarith [mul_nonneg hk (sq_nonneg (k:ℝ)), sq_nonneg (k:ℝ)]
    nlinarith

/-- General tuple/set conversion with a product weight. -/
theorem sum_inj_tuple_prod (k : ℕ) (x : V → ℝ) (P : Finset V → Prop) [DecidablePred P] :
    ∑ f ∈ univ.filter (fun f : Fin k → V => Function.Injective f),
        (if P (univ.image f) then tw x f else 0) =
      (k.factorial : ℝ) * ∑ S ∈ (powersetCard k (univ : Finset V)).filter P, ∏ i ∈ S, x i := by
  rw [Finset.sum_filter (s := powersetCard k univ),
    ← sum_inj_tuple k (fun S => if P S then ∏ i ∈ S, x i else 0)]
  refine sum_congr rfl fun f hf => ?_
  rw [tw_eq_prod_image x (mem_filter.1 hf).2]

theorem injSum_eq (k : ℕ) (x : V → ℝ) :
    injSum k x = (k.factorial : ℝ) * ∑ S ∈ powersetCard k (univ : Finset V), ∏ i ∈ S, x i := by
  have := sum_inj_tuple_prod k x (fun _ => True)
  rw [filter_true_of_mem (s := powersetCard k univ) (fun _ _ => trivial)] at this
  simpa [injSum] using this

theorem lagPoly_eq_tuple {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) (x : V → ℝ) :
    lagPoly r G x = ∑ f ∈ univ.filter (fun f : Fin r → V => Function.Injective f),
        (if univ.image f ∈ G then tw x f else 0) := by
  rw [sum_inj_tuple_prod r x (fun S => S ∈ G), lagPoly]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun h => ⟨hG S h, h⟩, fun h => h.2⟩

/-- The missing mass `R = r! ∑_{S ∉ G} ∏ x`. -/
theorem injSum_sub_lagPoly {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) (x : V → ℝ) :
    injSum r x - lagPoly r G x =
      (r.factorial : ℝ) * ∑ S ∈ (powersetCard r (univ : Finset V)).filter (fun S => S ∉ G),
        ∏ i ∈ S, x i := by
  rw [injSum_eq, lagPoly, ← mul_sub]
  congr 1
  rw [← sum_filter_add_sum_filter_not (powersetCard r (univ : Finset V)) (fun S => S ∈ G)]
  have : (powersetCard r (univ : Finset V)).filter (fun S => S ∈ G) = G := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hG S h, h⟩⟩
  rw [this]; ring

/-- The link in set form. -/
theorem link_eq {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) (i : V) (x : V → ℝ) :
    link r G i x = ((r - 1).factorial : ℝ) *
      ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter (fun S => i ∉ S ∧ insert i S ∈ G),
        ∏ k ∈ S, x k := by
  unfold link
  congr 1
  refine sum_nbij' (fun e => e.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_filter] at he
    rw [mem_filter]
    refine ⟨?_, notMem_erase i e, by rw [insert_erase he.2]; exact he.1⟩
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_erase_of_mem he.2, hG e he.1]⟩
  · intro S hS
    rw [mem_filter] at hS
    rw [mem_filter]
    exact ⟨hS.2.2, mem_insert_self i S⟩
  · intro e he
    rw [mem_filter] at he
    exact insert_erase he.2
  · intro S hS
    rw [mem_filter] at hS
    exact erase_insert hS.2.1
  · intro e _; rfl

theorem link_add_miss_le {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) (i : V)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ v, x v = 1) :
    link r G i x + ((r - 1).factorial : ℝ) *
      ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter (fun S => i ∉ S ∧ insert i S ∉ G),
        ∏ k ∈ S, x k ≤ (1 - x i) ^ (r - 1) := by
  rw [link_eq hG, ← mul_add]
  have hsplit : ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter (fun S => i ∉ S ∧ insert i S ∈ G),
        ∏ k ∈ S, x k +
      ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter (fun S => i ∉ S ∧ insert i S ∉ G),
        ∏ k ∈ S, x k =
      ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter (fun S => i ∉ S), ∏ k ∈ S, x k := by
    rw [← sum_filter_add_sum_filter_not ((powersetCard (r - 1) (univ : Finset V)).filter
      (fun S => i ∉ S)) (fun S => insert i S ∈ G), filter_filter, filter_filter]
  rw [hsplit, ← sum_inj_tuple_prod (r - 1) x (fun S => i ∉ S)]
  set h : V → ℝ := fun v => if v = i then 0 else x v with hh
  have hsumh : ∑ v, h v = 1 - x i := by
    have : ∀ v, h v = x v - (if v = i then x v else 0) := by
      intro v; simp only [hh]; split_ifs <;> ring
    rw [sum_congr rfl fun v _ => this v, sum_sub_distrib, sum_ite_eq' univ i x, hsum]
    simp
  have hh0 : ∀ v, 0 ≤ h v := fun v => by simp only [hh]; split_ifs <;> simp [hx]
  calc ∑ f ∈ univ.filter (fun f : Fin (r - 1) → V => Function.Injective f),
        (if i ∉ univ.image f then tw x f else 0)
      ≤ ∑ f ∈ univ.filter (fun f : Fin (r - 1) → V => Function.Injective f), ∏ j, h (f j) := by
        refine sum_le_sum fun f _ => ?_
        by_cases hf : i ∈ univ.image f
        · have e0 : (if i ∉ univ.image f then tw x f else 0) = 0 := by simp [hf]
          rw [e0]
          exact prod_nonneg fun j _ => hh0 _
        · have e0 : (if i ∉ univ.image f then tw x f else 0) = tw x f := by simp [hf]
          rw [e0]
          apply le_of_eq
          unfold tw
          refine prod_congr rfl fun j _ => ?_
          have : f j ≠ i := fun h' => hf (h' ▸ mem_image_of_mem f (mem_univ j))
          simp [hh, this]
    _ ≤ ∑ f : Fin (r - 1) → V, ∏ j, h (f j) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => prod_nonneg fun j _ => hh0 _)
    _ = (1 - x i) ^ (r - 1) := by
        rw [sum_tuple_prod (r - 1) (fun _ v => h v), prod_const, card_univ, Fintype.card_fin,
          hsumh]

theorem x_le_one_sub_link {r : ℕ} (hr : 2 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G) (i : V)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ v, x v = 1) :
    x i ≤ 1 - link r G i x := by
  have h1 := link_add_miss_le hG i hx hsum
  have h2 : 0 ≤ ((r - 1).factorial : ℝ) *
      ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter (fun S => i ∉ S ∧ insert i S ∉ G),
        ∏ k ∈ S, x k :=
    mul_nonneg (by positivity) (sum_nonneg fun S _ => prod_nonneg fun k _ => hx k)
  have hxi : x i ≤ 1 := by rw [← hsum]; exact single_le_sum (fun j _ => hx j) (mem_univ i)
  have h3 : (1 - x i) ^ (r - 1) ≤ 1 - x i :=
    pow_le_of_le_one (by linarith) (by linarith [hx i]) (by omega)
  linarith

/-! ## Elementary symmetric sums and the clique bound -/

/-- `e_k` over a finite set. -/
noncomputable def esym (k : ℕ) (S : Finset V) (x : V → ℝ) : ℝ :=
  ∑ T ∈ powersetCard k S, ∏ i ∈ T, x i

theorem esym_insert (k : ℕ) {a : V} {S : Finset V} (ha : a ∉ S) (x : V → ℝ) :
    esym (k + 1) (insert a S) x = esym (k + 1) S x + x a * esym k S x := by
  unfold esym
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun T hT => ?_
    have : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
    rw [prod_insert this]
  · intro T hT U hU h
    have hT' : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
    have hU' : a ∉ U := fun h => ha ((mem_powersetCard.1 hU).1 h)
    rw [← erase_insert hT', ← erase_insert hU']
    exact congrArg (fun s => s.erase a) h
  · rw [disjoint_left]
    intro T hT hT2
    obtain ⟨U, _, rfl⟩ := mem_image.1 hT2
    exact ha ((mem_powersetCard.1 hT).1 (mem_insert_self a U))

theorem esym_congr (k : ℕ) (S : Finset V) {x y : V → ℝ} (h : ∀ i ∈ S, x i = y i) :
    esym k S x = esym k S y := by
  unfold esym
  exact sum_congr rfl fun T hT => prod_congr rfl fun i hi => h i ((mem_powersetCard.1 hT).1 hi)

theorem esym_nonneg (k : ℕ) (S : Finset V) {x : V → ℝ} (h : ∀ i ∈ S, 0 ≤ x i) :
    0 ≤ esym k S x :=
  sum_nonneg fun _ hT => prod_nonneg fun i hi => h i ((mem_powersetCard.1 hT).1 hi)

theorem esym_two (m : ℕ) {i j : V} {U : Finset V} (hij : i ≠ j) (hi : i ∉ U) (hj : j ∉ U)
    (x : V → ℝ) :
    esym (m + 2) (insert i (insert j U)) x = esym (m + 2) U x + (x i + x j) * esym (m + 1) U x +
      x i * x j * esym m U x := by
  have hi' : i ∉ insert j U := by simp [hij, hi]
  rw [esym_insert (m + 1) hi', esym_insert (m + 1) hj, esym_insert m hj]
  ring

theorem esym_le_uniform_aux (m : ℕ) (S : Finset V) (hs : 0 < S.card) :
    ∀ (n : ℕ) (x : V → ℝ), (S.filter (fun i => x i ≠ 1 / S.card)).card = n →
      (∀ i ∈ S, 0 ≤ x i) → ∑ i ∈ S, x i = 1 →
      esym (m + 2) S x ≤ esym (m + 2) S (fun _ => 1 / (S.card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx hsum
  set u : ℝ := 1 / (S.card : ℝ) with hu
  have hsu : (S.card : ℝ) * u = 1 := by rw [hu]; field_simp
  by_cases h0 : n = 0
  · subst h0
    apply le_of_eq
    apply esym_congr
    intro i hi
    by_contra hne
    have : i ∈ S.filter (fun i => x i ≠ u) := mem_filter.2 ⟨hi, hne⟩
    rw [card_eq_zero.1 hn] at this
    exact notMem_empty i this
  · obtain ⟨i₀, hi₀⟩ : (S.filter (fun i => x i ≠ u)).Nonempty := by
      rw [← card_pos, hn]; omega
    rw [mem_filter] at hi₀
    have hsumu : ∑ i ∈ S, u = 1 := by rw [sum_const, nsmul_eq_mul, hsu]
    obtain ⟨i, hiS, hiu⟩ : ∃ i ∈ S, u < x i := by
      by_contra hc
      push Not at hc
      have hlt : ∑ i ∈ S, x i < ∑ i ∈ S, u := by
        apply sum_lt_sum hc
        exact ⟨i₀, hi₀.1, lt_of_le_of_ne (hc i₀ hi₀.1) hi₀.2⟩
      linarith
    obtain ⟨j, hjS, hju⟩ : ∃ j ∈ S, x j < u := by
      by_contra hc
      push Not at hc
      have hlt : ∑ i ∈ S, u < ∑ i ∈ S, x i := by
        apply sum_lt_sum hc
        exact ⟨i₀, hi₀.1, lt_of_le_of_ne (hc i₀ hi₀.1) (Ne.symm hi₀.2)⟩
      linarith
    have hij : i ≠ j := by rintro rfl; linarith
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (x i - u) (u - x j) := ⟨_, rfl⟩
    have hδpos : 0 < δ := hδ ▸ lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ x i - u := hδ ▸ min_le_left _ _
    have hδ2 : δ ≤ u - x j := hδ ▸ min_le_right _ _
    obtain ⟨y, hy⟩ : ∃ y : V → ℝ,
        y = fun l => if l = i then x i - δ else if l = j then x j + δ else x l := ⟨_, rfl⟩
    have hyi : y i = x i - δ := by rw [hy]; simp only [↓reduceIte]
    have hyj : y j = x j + δ := by rw [hy]; simp only [hij.symm, ↓reduceIte]
    have hyl : ∀ l, l ≠ i → l ≠ j → y l = x l := fun l h1 h2 => by rw [hy]; simp only [h1, h2, ↓reduceIte]
    have hupos : 0 < u := by
      have hc : (0:ℝ) < S.card := by exact_mod_cast hs
      by_contra hneg
      have : (S.card : ℝ) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hneg)
      linarith
    have hy0 : ∀ l ∈ S, 0 ≤ y l := by
      intro l hl
      by_cases h1 : l = i
      · subst h1; rw [hyi]; linarith
      by_cases h2 : l = j
      · subst h2; rw [hyj]; linarith [hx l hl]
      rw [hyl l h1 h2]; exact hx l hl
    -- decomposition
    set U := (S.erase i).erase j with hU
    have hjU : j ∉ U := by simp [hU]
    have hiU : i ∉ U := by simp [hU]
    have hSU : S = insert i (insert j U) := by
      rw [hU, insert_erase (mem_erase.2 ⟨Ne.symm hij, hjS⟩), insert_erase hiS]
    have hagree : ∀ l ∈ U, x l = y l := by
      intro l hl
      have h1 : l ≠ i := by rintro rfl; exact hiU hl
      have h2 : l ≠ j := by rintro rfl; exact hjU hl
      rw [hyl l h1 h2]
    have hsumy : ∑ l ∈ S, y l = 1 := by
      rw [hSU] at hsum ⊢
      rw [sum_insert (by simp [hij, hiU]), sum_insert hjU] at hsum ⊢
      rw [hyi, hyj, ← sum_congr rfl hagree]
      linarith
    have hcmp : esym (m + 2) S x ≤ esym (m + 2) S y := by
      rw [hSU, esym_two m hij hiU hjU, esym_two m hij hiU hjU, esym_congr (m + 2) U hagree,
        esym_congr (m + 1) U hagree, esym_congr m U hagree, hyi, hyj]
      have hE : 0 ≤ esym m U y := by
        apply esym_nonneg
        intro l hl
        rw [← hagree l hl]
        exact hx l (by rw [hSU]; exact mem_insert_of_mem (mem_insert_of_mem hl))
      have : x i * x j ≤ (x i - δ) * (x j + δ) := by nlinarith
      nlinarith
    -- fewer non-uniform coordinates
    have hsub : S.filter (fun l => y l ≠ u) ⊂ S.filter (fun l => x l ≠ u) := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro l hl
        rw [mem_filter] at hl ⊢
        refine ⟨hl.1, ?_⟩
        by_cases h1 : l = i
        · subst h1; exact ne_of_gt hiu
        by_cases h2 : l = j
        · subst h2; exact ne_of_lt hju
        rw [← hyl l h1 h2]; exact hl.2
      · intro heq
        rcases le_total (x i - u) (u - x j) with hc | hc
        · have : y i = u := by rw [hyi, hδ, min_eq_left hc]; ring
          have hmem : i ∈ S.filter (fun l => x l ≠ u) := mem_filter.2 ⟨hiS, ne_of_gt hiu⟩
          rw [← heq, mem_filter] at hmem
          exact hmem.2 this
        · have : y j = u := by rw [hyj, hδ, min_eq_right hc]; ring
          have hmem : j ∈ S.filter (fun l => x l ≠ u) := mem_filter.2 ⟨hjS, ne_of_lt hju⟩
          rw [← heq, mem_filter] at hmem
          exact hmem.2 this
    have hlt := card_lt_card hsub
    rw [hn] at hlt
    exact hcmp.trans (ih _ hlt y rfl hy0 hsumy)

theorem esym_uniform (k : ℕ) (S : Finset V) (u : ℝ) :
    esym k S (fun _ => u) = (S.card.choose k : ℝ) * u ^ k := by
  unfold esym
  rw [sum_congr rfl (g := fun _ => u ^ k), sum_const, card_powersetCard, nsmul_eq_mul]
  intro T hT
  rw [prod_const, (mem_powersetCard.1 hT).2]

/-- Maclaurin-type clique bound: `r! e_r(x) ≤ d_s` for a weighting supported on `s` vertices. -/
theorem clique_bound {r : ℕ} (hr : 2 ≤ r) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ v, x v = 1) :
    (r.factorial : ℝ) * ∑ T ∈ powersetCard r (univ : Finset V), ∏ i ∈ T, x i ≤
      dval r (univ.filter (fun i => 0 < x i)).card := by
  set S := univ.filter (fun i => 0 < x i) with hS
  have hoff : ∀ i, i ∉ S → x i = 0 := by
    intro i hi
    rw [hS, mem_filter] at hi
    push Not at hi
    exact le_antisymm (hi (mem_univ i)) (hx i)
  have hsumS : ∑ i ∈ S, x i = 1 := by
    rw [← hsum]
    exact sum_subset (subset_univ S) (fun i _ hi => hoff i hi)
  have hspos : 0 < S.card := by
    rw [card_pos]
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    rw [hc, sum_empty] at hsumS
    exact zero_ne_one hsumS
  have hsub : ∑ T ∈ powersetCard r (univ : Finset V), ∏ i ∈ T, x i = esym r S x := by
    unfold esym
    symm
    apply sum_subset (powersetCard_mono (subset_univ S))
    intro T hT hTS
    rw [mem_powersetCard] at hT hTS
    have : ¬ T ⊆ S := fun h => hTS ⟨h, hT.2⟩
    obtain ⟨l, hlT, hlS⟩ := not_subset.1 this
    exact prod_eq_zero hlT (hoff l hlS)
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  rw [hsub]
  have hmac := esym_le_uniform_aux m S hspos _ x rfl (fun i _ => hx i) hsumS
  rw [esym_uniform] at hmac
  unfold dval
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  calc ((m + 2).factorial : ℝ) * esym (m + 2) S x
      ≤ ((m + 2).factorial : ℝ) * ((S.card.choose (m + 2) : ℝ) * (1 / (S.card : ℝ)) ^ (m + 2)) := by
        gcongr
    _ = ((m + 2).factorial : ℝ) * (S.card.choose (m + 2) : ℝ) / (S.card : ℝ) ^ (m + 2) := by
        rw [div_pow, one_pow]; ring

theorem lagPoly_le_complete {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    lagPoly r G x ≤ (r.factorial : ℝ) * ∑ T ∈ powersetCard r (univ : Finset V), ∏ i ∈ T, x i := by
  unfold lagPoly
  gcongr
  · intro T _ _; exact prod_nonneg fun i _ => hx i
  · intro e he; rw [mem_powersetCard]; exact ⟨subset_univ _, hG e he⟩

end Tuples

/-! ## The numbers `d_q` -/

theorem dval_eq_zero {r q : ℕ} (h : q < r) : dval r q = 0 := by
  unfold dval; rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

theorem dval_eq_prod {r q : ℕ} (h : r ≤ q) (hq : 0 < q) :
    dval r q = ∏ i ∈ range r, (1 - (i : ℝ) / q) := by
  unfold dval
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show ((q : ℝ)) ^ r = ∏ _i ∈ range r, (q : ℝ) by rw [prod_const, card_range]]
  · rw [← prod_div_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi' : i ≤ q := by have := mem_range.1 hi; omega
    rw [Nat.cast_sub hi']
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp

theorem prod_one_sub_ge (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [sum_insert hb, prod_insert hb]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hP1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
        (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    have ha0 := h0 b (mem_insert_self b s)
    nlinarith

theorem sum_range_cast (r : ℕ) : ∑ i ∈ range r, (i : ℝ) = (r : ℝ) * (r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem one_sub_dval_le {r q : ℕ} (h : r ≤ q) (hq : 0 < q) :
    1 - dval r q ≤ (r : ℝ) * (r - 1) / 2 / q := by
  rw [dval_eq_prod h hq]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have := prod_one_sub_ge (range r) (fun i => (i : ℝ) / q) (fun i _ => by positivity)
    (fun i hi => by
      rw [div_le_one hqr]
      have := mem_range.1 hi
      exact_mod_cast (by omega : i ≤ q))
  rw [← sum_div, sum_range_cast] at this
  linarith

theorem dval_nonneg (r q : ℕ) : 0 ≤ dval r q := by unfold dval; positivity

theorem dval_le_one {r q : ℕ} (hq : 0 < q) : dval r q ≤ 1 := by
  rcases lt_or_ge q r with h | h
  · rw [dval_eq_zero h]; norm_num
  · rw [dval_eq_prod h hq]
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    apply prod_le_one₀
    · intro i hi
      have : (i : ℝ) ≤ q := by have := mem_range.1 hi; exact_mod_cast (by omega : i ≤ q)
      rw [sub_nonneg, div_le_one hqr]; exact this
    · intro i _; have : 0 ≤ (i : ℝ) / q := by positivity
      linarith

theorem dval_mono {r q q' : ℕ} (hq : 0 < q) (hqq : q ≤ q') : dval r q ≤ dval r q' := by
  rcases lt_or_ge q r with h | h
  · rw [dval_eq_zero h]; exact dval_nonneg r q'
  · have hq' : 0 < q' := by omega
    rw [dval_eq_prod h hq, dval_eq_prod (h.trans hqq) hq']
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast hqq
    apply prod_le_prod₀
    · intro i hi
      have : (i : ℝ) ≤ q := by have := mem_range.1 hi; exact_mod_cast (by omega : i ≤ q)
      rw [sub_nonneg, div_le_one hqr]; exact this
    · intro i _
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have : (i : ℝ) / q' ≤ i / q := div_le_div_of_nonneg_left hi0 hqr hqq'
      linarith

end YanPengSparsePerfection
