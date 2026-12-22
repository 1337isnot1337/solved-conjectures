import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pigeonhole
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
# Yan and Peng's linear hypergraph conjecture (partial formalization)

Self-contained Lean 4 formalization of the definitions, combinatorial bounds, clique lower
bound, and Steiner-system ordinary Turán density reduction from
`results/yan-peng-linear-perfection/` (`GENERAL.md`, `EXACT.md`).

## Verified results
1. `isLinear_iff_pair_unique`, `isSteiner_iff_existsUnique`: faithful characterizations of
   linear hypergraphs and Steiner systems `S(2, r, t)`.
2. `linear_card_le`, `linear_degree_le`: exact double-counting edge and vertex-degree bounds
   `|F| * C(r, 2) ≤ C(|V|, 2)` and `deg_F(v) * (r - 1) ≤ |V| - 1`.
3. `lagPoly_le_one`, `lagrangian_le_one`, `lagrangianDensity_ge_dval`: the clique lower bound
   `dval r (t - 1) ≤ lagrangianDensity r t F` for Yan–Peng Conjecture 1.5(1).
4. `uniform_edge_density_le_lagrangian`, `uniform_edge_density_le_lagrangianDensity`,
   `not_embeds_pairCovering_completeMultipartite`, `completeMultipartite_card_ge`,
   `completeMultipartite_density_ge_dval`, `steiner_turan_reduction`: complete verification of
   the Steiner-system ordinary Turán density reduction from `GENERAL.md`.

## Remaining gaps
The asymptotic upper bound `lagrangianDensity r t F ≤ dval r (t - 1)` for all sufficiently
large linear `r`-uniform hypergraphs (`QUADRATIC.md`, `PAIR.md`/`STEP.md`, `SPARE.md`, and
`EXACT.md`/`CELLS.md`/`ROUNDING.md`/`SELECTION.md`/`NEAR.md`) is not yet formalized here.
-/

open Finset

namespace YanPengLinearPerfection

/-! ## Core definitions -/

/-- An `r`-uniform hypergraph: every edge has cardinality `r`. -/
def IsUniform {V : Type*} (r : ℕ) (G : Finset (Finset V)) : Prop :=
  ∀ e ∈ G, e.card = r

/-- A hypergraph is linear if any two distinct edges meet in at most one vertex. -/
def IsLinear {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- Every pair of distinct vertices lies in at least one edge. -/
def IsPairCovering {V : Type*} (F : Finset (Finset V)) : Prop :=
  ∀ u v : V, u ≠ v → ∃ e ∈ F, u ∈ e ∧ v ∈ e

/-- A Steiner system `S(2, r, |V|)`: an `r`-uniform, linear, pair-covering hypergraph. -/
def IsSteiner {V : Type*} [DecidableEq V] (r : ℕ) (F : Finset (Finset V)) : Prop :=
  IsUniform r F ∧ IsLinear F ∧ IsPairCovering F

/-- The probability simplex on `V`. -/
def simplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The normalized Lagrangian polynomial `r! ∑_{e ∈ G} ∏_{i ∈ e} x_i`. -/
noncomputable def lagPoly {V : Type*} (r : ℕ) (G : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  (r.factorial : ℝ) * ∑ e ∈ G, ∏ i ∈ e, x i

/-- The normalized Lagrangian `Λ(G) = r! λ(G)`. -/
noncomputable def lagrangian {V : Type*} [Fintype V] (r : ℕ) (G : Finset (Finset V)) : ℝ :=
  sSup (lagPoly r G '' simplex V)

/-- `F` (on `Fin t`) embeds injectively into `G`. -/
def Embeds {t : ℕ} {V : Type*} [DecidableEq V] (F : Finset (Finset (Fin t)))
    (G : Finset (Finset V)) : Prop :=
  ∃ φ : Fin t → V, Function.Injective φ ∧ ∀ e ∈ F, e.image φ ∈ G

/-- The complete `r`-uniform hypergraph on `n` vertices. -/
def complete (r n : ℕ) : Finset (Finset (Fin n)) :=
  powersetCard r univ

/-- The normalized Lagrangian density `π_λ(F)`. -/
noncomputable def lagrangianDensity (r t : ℕ) (F : Finset (Finset (Fin t))) : ℝ :=
  sSup {l : ℝ | ∃ (n : ℕ) (G : Finset (Finset (Fin n))), IsUniform r G ∧ ¬ Embeds F G ∧
    lagrangian r G = l}

/-- `dval r q = (q)_r / q^r`. -/
noncomputable def dval (r q : ℕ) : ℝ :=
  (q.descFactorial r : ℝ) / (q : ℝ) ^ r

/-- Normalized edge density `r! * |E(G)| / n^r`. -/
noncomputable def normEdgeDensity (r n : ℕ) (G : Finset (Finset (Fin n))) : ℝ :=
  (r.factorial : ℝ) * (G.card : ℝ) / (n : ℝ) ^ r

/-! ## Linearity and Steiner characterizations -/

theorem isLinear_iff_pair_unique {V : Type*} [DecidableEq V] (F : Finset (Finset V)) :
    IsLinear F ↔ ∀ u v : V, u ≠ v → ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      u ∈ e₁ → v ∈ e₁ → u ∈ e₂ → v ∈ e₂ → e₁ = e₂ := by
  constructor
  · intro hlin u v huv e₁ he₁ e₂ he₂ hu₁ hv₁ hu₂ hv₂
    by_contra hne
    have hcard := hlin e₁ he₁ e₂ he₂ hne
    have hsub : ({u, v} : Finset V) ⊆ e₁ ∩ e₂ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨hu₁, hu₂⟩
      · exact mem_inter.2 ⟨hv₁, hv₂⟩
    have h2 : ({u, v} : Finset V).card = 2 := card_pair huv
    have hle := card_le_card hsub
    omega
  · intro huniq e₁ he₁ e₂ he₂ hne
    by_contra hgt
    have h1 : 1 < (e₁ ∩ e₂).card := lt_of_not_ge hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h1
    rw [mem_inter] at hu hv
    exact hne (huniq u v huv e₁ he₁ e₂ he₂ hu.1 hv.1 hu.2 hv.2)

theorem isSteiner_iff_existsUnique {V : Type*} [DecidableEq V] (r : ℕ) (F : Finset (Finset V)) :
    IsSteiner r F ↔ IsUniform r F ∧ ∀ u v : V, u ≠ v → ∃! e, e ∈ F ∧ u ∈ e ∧ v ∈ e := by
  unfold IsSteiner IsPairCovering
  rw [isLinear_iff_pair_unique]
  constructor
  · rintro ⟨hunif, hlin, hcov⟩
    refine ⟨hunif, fun u v huv => ?_⟩
    obtain ⟨e, he, hu, hv⟩ := hcov u v huv
    exact ⟨e, ⟨he, hu, hv⟩, fun e' ⟨he', hu', hv'⟩ => hlin u v huv e' he' e he hu' hv' hu hv⟩
  · rintro ⟨hunif, huniq⟩
    refine ⟨hunif, ?_, ?_⟩
    · intro u v huv e₁ he₁ e₂ he₂ hu₁ hv₁ hu₂ hv₂
      obtain ⟨e, _, h⟩ := huniq u v huv
      exact (h e₁ ⟨he₁, hu₁, hv₁⟩).trans (h e₂ ⟨he₂, hu₂, hv₂⟩).symm
    · intro u v huv
      obtain ⟨e, ⟨he, hu, hv⟩, _⟩ := huniq u v huv
      exact ⟨e, he, hu, hv⟩

/-! ## Double-counting bounds for linear `r`-uniform hypergraphs -/

theorem linear_card_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {F : Finset (Finset V)} (hF : IsUniform r F) (hlin : IsLinear F) :
    F.card * r.choose 2 ≤ (Fintype.card V).choose 2 := by
  have hdisj : (F : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e₁ he₁ e₂ he₂ hne
    apply Finset.disjoint_left.mpr
    intro p hp₁ hp₂
    rw [mem_powersetCard] at hp₁ hp₂
    have hle := card_le_card (subset_inter hp₁.1 hp₂.1)
    have hlin' := hlin e₁ he₁ e₂ he₂ hne
    omega
  have hsub : F.biUnion (fun e => e.powersetCard 2) ⊆ (univ : Finset V).powersetCard 2 := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨e, _, hp⟩ := hp
    rw [mem_powersetCard] at hp ⊢
    exact ⟨subset_univ _, hp.2⟩
  have hcard : (F.biUnion (fun e => e.powersetCard 2)).card = F.card * r.choose 2 := by
    rw [card_biUnion hdisj]
    calc ∑ e ∈ F, (e.powersetCard 2).card
        = ∑ e ∈ F, r.choose 2 := sum_congr rfl fun e he => by rw [card_powersetCard, hF e he]
      _ = F.card * r.choose 2 := by rw [sum_const, smul_eq_mul]
  calc F.card * r.choose 2
      = (F.biUnion (fun e => e.powersetCard 2)).card := hcard.symm
    _ ≤ ((univ : Finset V).powersetCard 2).card := card_le_card hsub
    _ = (Fintype.card V).choose 2 := by rw [card_powersetCard, card_univ]

theorem linear_degree_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {F : Finset (Finset V)} (hF : IsUniform r F) (hlin : IsLinear F) (v : V) :
    (F.filter (fun e => v ∈ e)).card * (r - 1) ≤ Fintype.card V - 1 := by
  set Fv := F.filter (fun e => v ∈ e) with hFv
  have hdisj : (Fv : Set (Finset V)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [mem_coe, hFv, mem_filter] at he₁ he₂
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    rw [mem_erase] at hw₁ hw₂
    exact hne ((isLinear_iff_pair_unique F).1 hlin v w hw₁.1.symm e₁ he₁.1 e₂ he₂.1
      he₁.2 hw₁.2 he₂.2 hw₂.2)
  have hsub : Fv.biUnion (fun e => e.erase v) ⊆ (univ : Finset V).erase v := by
    intro w hw
    rw [mem_biUnion] at hw
    obtain ⟨e, _, hw⟩ := hw
    rw [mem_erase] at hw ⊢
    exact ⟨hw.1, mem_univ _⟩
  have hcard : (Fv.biUnion (fun e => e.erase v)).card = Fv.card * (r - 1) := by
    rw [card_biUnion hdisj]
    calc ∑ e ∈ Fv, (e.erase v).card
        = ∑ e ∈ Fv, (r - 1) := sum_congr rfl fun e he => by
            rw [hFv, mem_filter] at he
            rw [card_erase_of_mem he.2, hF e he.1]
      _ = Fv.card * (r - 1) := by rw [sum_const, smul_eq_mul]
  calc Fv.card * (r - 1)
      = (Fv.biUnion (fun e => e.erase v)).card := hcard.symm
    _ ≤ ((univ : Finset V).erase v).card := card_le_card hsub
    _ = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ]

/-! ## Upper bound on `lagPoly` and clique lower bound on `lagrangianDensity` -/

private theorem card_inj_image_eq {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (S : Finset V) (hS : S.card = k) :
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

theorem lagPoly_le_one {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Finset (Finset V)} (hG : IsUniform r G) {x : V → ℝ} (hx : x ∈ simplex V) :
    lagPoly r G x ≤ 1 := by
  classical
  have hGsub : G ⊆ powersetCard r (univ : Finset V) := fun e he =>
    mem_powersetCard.2 ⟨subset_univ _, hG e he⟩
  have h1 : lagPoly r G x ≤ (r.factorial : ℝ) * ∑ S ∈ powersetCard r (univ : Finset V), ∏ i ∈ S, x i := by
    unfold lagPoly
    gcongr
    exact fun S _ _ => prod_nonneg fun i _ => hx.1 i
  have h2 : (r.factorial : ℝ) * ∑ S ∈ powersetCard r (univ : Finset V), ∏ i ∈ S, x i =
      ∑ f ∈ univ.filter (fun f : Fin r → V => Function.Injective f), ∏ j : Fin r, x (f j) := by
    symm
    rw [← sum_fiberwise_of_maps_to (g := fun f => univ.image f) (t := powersetCard r univ)]
    · rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hSc : S.card = r := (mem_powersetCard.1 hS).2
      rw [sum_congr rfl (g := fun _ => ∏ i ∈ S, x i)]
      · rw [sum_const, filter_filter, card_inj_image_eq r S hSc, nsmul_eq_mul]
      · intro f hf
        have hfinj : Function.Injective f := (mem_filter.1 (mem_filter.1 hf).1).2
        have himg : univ.image f = S := (mem_filter.1 hf).2
        rw [← himg, prod_image (fun a _ b _ h => hfinj h)]
    · intro f hf
      rw [mem_powersetCard]
      exact ⟨subset_univ _, by rw [card_image_of_injective _ (mem_filter.1 hf).2]; simp⟩
  have h3 : ∑ f ∈ univ.filter (fun f : Fin r → V => Function.Injective f), ∏ j : Fin r, x (f j) ≤
      ∑ f : Fin r → V, ∏ j : Fin r, x (f j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => hx.1 _
  have h4 : ∑ f : Fin r → V, ∏ j : Fin r, x (f j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) (v : V) => x v), prod_const, card_univ,
      Fintype.card_fin, hx.2, one_pow]
  linarith

theorem lagPoly_image_bddAbove {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Finset (Finset V)} (hG : IsUniform r G) :
    BddAbove (lagPoly r G '' simplex V) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact lagPoly_le_one hG hx

theorem lagrangian_le_one {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Finset (Finset V)} (hG : IsUniform r G) :
    lagrangian r G ≤ 1 := by
  unfold lagrangian
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨x, hx, rfl⟩
  exact lagPoly_le_one hG hx

theorem lagrangianDensity_bddAbove (r t : ℕ) (F : Finset (Finset (Fin t))) :
    BddAbove {l : ℝ | ∃ (n : ℕ) (G : Finset (Finset (Fin n))), IsUniform r G ∧ ¬ Embeds F G ∧
      lagrangian r G = l} := by
  refine ⟨1, ?_⟩
  rintro l ⟨n, G, hG, _, rfl⟩
  exact lagrangian_le_one hG

theorem complete_uniform (r n : ℕ) : IsUniform r (complete r n) :=
  fun _ he => (mem_powersetCard.1 he).2

theorem not_embeds_complete {r t : ℕ} (ht : 1 ≤ t) (F : Finset (Finset (Fin t))) :
    ¬ Embeds F (complete r (t - 1)) := by
  rintro ⟨φ, hφ, _⟩
  have hle := Fintype.card_le_of_injective φ hφ
  simp at hle
  omega

/-- Uniform weighting on `K_q^{(r)}` attains `dval r q`. -/
theorem lagrangian_complete_ge_dval {r q : ℕ} (hq : 1 ≤ q) :
    dval r q ≤ lagrangian r (complete r q) := by
  set u : Fin q → ℝ := fun _ => 1 / (q : ℝ) with hu
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hu_mem : u ∈ simplex (Fin q) := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hval : lagPoly r (complete r q) u = dval r q := by
    unfold lagPoly complete dval
    have hsum : ∑ e ∈ powersetCard r (univ : Finset (Fin q)), ∏ _i ∈ e, u _i =
        (q.choose r : ℝ) * (1 / (q : ℝ)) ^ r := by
      calc ∑ e ∈ powersetCard r (univ : Finset (Fin q)), ∏ _i ∈ e, u _i
          = ∑ e ∈ powersetCard r (univ : Finset (Fin q)), (1 / (q : ℝ)) ^ r :=
              sum_congr rfl fun e he => by simp only [hu, prod_const, (mem_powersetCard.1 he).2]
        _ = (q.choose r : ℝ) * (1 / (q : ℝ)) ^ r := by
              rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [div_pow, one_pow]
    ring
  rw [← hval]
  exact le_csSup (lagPoly_image_bddAbove (complete_uniform r q)) (Set.mem_image_of_mem _ hu_mem)

/-- **Clique lower bound of Yan–Peng Conjecture 1.5(1).**
For all `r`, `t ≥ 2`, and every `F` on `t` vertices, `dval r (t - 1) ≤ lagrangianDensity r t F`. -/
theorem lagrangianDensity_ge_dval {r t : ℕ} (ht : 2 ≤ t) (F : Finset (Finset (Fin t))) :
    dval r (t - 1) ≤ lagrangianDensity r t F := by
  calc dval r (t - 1)
      ≤ lagrangian r (complete r (t - 1)) := lagrangian_complete_ge_dval (by omega)
    _ ≤ lagrangianDensity r t F := by
        unfold lagrangianDensity
        exact le_csSup (lagrangianDensity_bddAbove r t F)
          ⟨t - 1, complete r (t - 1), complete_uniform r (t - 1),
            not_embeds_complete (by omega) F, rfl⟩

/-! ## Ordinary Turán density reduction for Steiner systems `S(2, r, t)` -/

/-- Evaluating `lagPoly` at the uniform distribution bounds `normEdgeDensity` by `lagrangian`. -/
theorem uniform_edge_density_le_lagrangian {r n : ℕ} (hn : 1 ≤ n)
    {G : Finset (Finset (Fin n))} (hG : IsUniform r G) :
    normEdgeDensity r n G ≤ lagrangian r G := by
  set u : Fin n → ℝ := fun _ => 1 / (n : ℝ) with hu
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hu_mem : u ∈ simplex (Fin n) := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hval : lagPoly r G u = normEdgeDensity r n G := by
    unfold lagPoly normEdgeDensity
    have hsum : ∑ e ∈ G, ∏ _i ∈ e, u _i = (G.card : ℝ) * (1 / (n : ℝ)) ^ r := by
      calc ∑ e ∈ G, ∏ _i ∈ e, u _i
          = ∑ e ∈ G, (1 / (n : ℝ)) ^ r := sum_congr rfl fun e he => by
              simp only [hu, prod_const, hG e he]
        _ = (G.card : ℝ) * (1 / (n : ℝ)) ^ r := by rw [sum_const, nsmul_eq_mul]
    rw [hsum, div_pow, one_pow]
    ring
  rw [← hval]
  exact le_csSup (lagPoly_image_bddAbove hG) (Set.mem_image_of_mem _ hu_mem)

/-- Every `F`-free `r`-graph on `n ≥ 1` vertices has normalized edge density at most
`lagrangianDensity r t F`. -/
theorem uniform_edge_density_le_lagrangianDensity {r t n : ℕ} (hn : 1 ≤ n)
    {F : Finset (Finset (Fin t))} {G : Finset (Finset (Fin n))} (hG : IsUniform r G)
    (hfree : ¬ Embeds F G) :
    normEdgeDensity r n G ≤ lagrangianDensity r t F := by
  calc normEdgeDensity r n G
      ≤ lagrangian r G := uniform_edge_density_le_lagrangian hn hG
    _ ≤ lagrangianDensity r t F := by
        unfold lagrangianDensity
        exact le_csSup (lagrangianDensity_bddAbove r t F) ⟨n, G, hG, hfree, rfl⟩

/-- The complete balanced `q`-partite `r`-uniform hypergraph on `Fin n`, with parts given by
residue classes modulo `q`. -/
def completeMultipartite (r n q : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard r).filter
    (fun e => ∀ i ∈ e, ∀ j ∈ e, i.val % q = j.val % q → i = j)

theorem completeMultipartite_uniform (r n q : ℕ) :
    IsUniform r (completeMultipartite r n q) :=
  fun _ he => (mem_powersetCard.1 (mem_filter.1 he).1).2

/-- A pair-covering hypergraph on `t` vertices (in particular any Steiner system `S(2, r, t)`)
cannot embed into the complete `(t - 1)`-partite `r`-graph on `Fin n`. -/
theorem not_embeds_pairCovering_completeMultipartite {r t n : ℕ} (ht : 2 ≤ t)
    {F : Finset (Finset (Fin t))} (hcov : IsPairCovering F) :
    ¬ Embeds F (completeMultipartite r n (t - 1)) := by
  rintro ⟨φ, hφ, hmap⟩
  have hq : 0 < t - 1 := by omega
  let c : Fin t → Fin (t - 1) := fun u => ⟨(φ u).val % (t - 1), Nat.mod_lt _ hq⟩
  have hlt : Fintype.card (Fin (t - 1)) < Fintype.card (Fin t) := by simp; omega
  obtain ⟨u, v, huv, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c hlt
  obtain ⟨e, heF, hu, hv⟩ := hcov u v huv
  have heG := hmap e heF
  have hcond := (mem_filter.1 heG).2
  have hmod : (φ u).val % (t - 1) = (φ v).val % (t - 1) := congrArg Fin.val hc
  have hφeq : φ u = φ v :=
    hcond (φ u) (mem_image_of_mem φ hu) (φ v) (mem_image_of_mem φ hv) hmod
  exact huv (hφ hφeq)

/-- On `k * q` vertices, the complete balanced `q`-partite `r`-graph has at least
`C(q, r) * k^r` edges. -/
theorem completeMultipartite_card_ge (r k q : ℕ) :
    q.choose r * k ^ r ≤ (completeMultipartite r (k * q) q).card := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [completeMultipartite]
    · simp [Nat.choose_eq_zero_of_lt hr]
  let P := (univ : Finset (Fin q)).powersetCard r
  let D := P.sigma (fun S => (univ : Finset (S → Fin k)))
  have hDcard : D.card = q.choose r * k ^ r := by
    rw [card_sigma]
    calc ∑ S ∈ P, (univ : Finset (S → Fin k)).card
        = ∑ S ∈ P, k ^ r := sum_congr rfl fun S hS => by
            rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
              (mem_powersetCard.1 hS).2]
      _ = P.card * k ^ r := by rw [sum_const, smul_eq_mul]
      _ = q.choose r * k ^ r := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hDcard]
  let mkV : (S : Finset (Fin q)) → (S → Fin k) → S → Fin (k * q) :=
    fun _ f a => ⟨(f a).val * q + a.1.val, by
      have h1 : (f a).val + 1 ≤ k := (f a).isLt
      have h2 : a.1.val < q := a.1.isLt
      nlinarith⟩
  let toEdge : (p : Σ S : Finset (Fin q), S → Fin k) → Finset (Fin (k * q)) :=
    fun p => (univ : Finset p.1).image (mkV p.1 p.2)
  have hmkV_mod : ∀ (S : Finset (Fin q)) (f : S → Fin k) (a : S),
      (mkV S f a).val % q = a.1.val := by
    intro S f a
    simp only [mkV]
    rw [Nat.mul_add_mod_of_lt a.1.isLt]
  have hmkV_div : ∀ (S : Finset (Fin q)) (f : S → Fin k) (a : S),
      (mkV S f a).val / q = (f a).val := by
    intro S f a
    simp only [mkV]
    rw [Nat.mul_comm (f a).val q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.1.isLt, add_zero]
  have hmkV_inj : ∀ (S : Finset (Fin q)) (f : S → Fin k), Function.Injective (mkV S f) := by
    intro S f a b h
    have hm : (mkV S f a).val % q = (mkV S f b).val % q := congrArg (fun x => x.val % q) h
    rw [hmkV_mod, hmkV_mod] at hm
    exact Subtype.ext (Fin.ext hm)
  apply card_le_card_of_injOn toEdge
  · intro p hp
    simp only [mem_coe, D, mem_sigma, P, mem_powersetCard, subset_univ, true_and, mem_univ,
      and_true] at hp
    simp only [mem_coe, completeMultipartite, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injective _ (hmkV_inj p.1 p.2), card_univ, Fintype.card_coe, hp]
    · intro i hi j hj hmod
      rw [mem_image] at hi hj
      obtain ⟨a, _, rfl⟩ := hi
      obtain ⟨b, _, rfl⟩ := hj
      rw [hmkV_mod, hmkV_mod] at hmod
      have hab : a = b := Subtype.ext (Fin.ext hmod)
      rw [hab]
  · intro p₁ _ p₂ _ heq
    have hS : p₁.1 = p₂.1 := by
      ext c
      constructor
      · intro hc
        have hmem : mkV p₁.1 p₁.2 ⟨c, hc⟩ ∈ toEdge p₂ := by
          rw [← heq]; exact mem_image_of_mem _ (mem_univ _)
        rw [mem_image] at hmem
        obtain ⟨b, _, hb⟩ := hmem
        have hm := congrArg (fun x => x.val % q) hb
        rw [hmkV_mod, hmkV_mod] at hm
        have hbc : b.1 = c := Fin.ext hm
        rw [← hbc]; exact b.2
      · intro hc
        have hmem : mkV p₂.1 p₂.2 ⟨c, hc⟩ ∈ toEdge p₁ := by
          rw [heq]; exact mem_image_of_mem _ (mem_univ _)
        rw [mem_image] at hmem
        obtain ⟨a, _, ha⟩ := hmem
        have hm := congrArg (fun x => x.val % q) ha
        rw [hmkV_mod, hmkV_mod] at hm
        have hac : a.1 = c := Fin.ext hm
        rw [← hac]; exact a.2
    cases p₁ with
    | mk S₁ f₁ =>
      cases p₂ with
      | mk S₂ f₂ =>
        dsimp only at hS
        subst hS
        congr 1
        funext a
        have hmem : mkV S₁ f₁ a ∈ toEdge ⟨S₁, f₂⟩ := by
          rw [← heq]; exact mem_image_of_mem _ (mem_univ _)
        rw [mem_image] at hmem
        obtain ⟨b, _, hb⟩ := hmem
        have hm := congrArg (fun x => x.val % q) hb
        rw [hmkV_mod, hmkV_mod] at hm
        have hab : b = a := Subtype.ext (Fin.ext hm)
        subst hab
        have hd := congrArg (fun x => x.val / q) hb
        rw [hmkV_div, hmkV_div] at hd
        exact Fin.ext hd.symm

/-- For every `k ≥ 1`, the balanced `(t - 1)`-partite `r`-graph on `k * (t - 1)` vertices has
normalized edge density at least `dval r (t - 1)`. -/
theorem completeMultipartite_density_ge_dval {r t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    dval r (t - 1) ≤
      normEdgeDensity r (k * (t - 1)) (completeMultipartite r (k * (t - 1)) (t - 1)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hqR : (0 : ℝ) < (t - 1 : ℕ) := by exact_mod_cast (by omega : 0 < t - 1)
  have hcard : ((t - 1).choose r * k ^ r : ℝ) ≤
      (completeMultipartite r (k * (t - 1)) (t - 1)).card := by
    exact_mod_cast completeMultipartite_card_ge r k (t - 1)
  unfold dval normEdgeDensity
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hden : (0 : ℝ) < ((k : ℝ) * ((t - 1 : ℕ) : ℝ)) ^ r := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  calc ((r.factorial : ℝ) * ((t - 1).choose r : ℝ)) * ((k : ℝ) * ((t - 1 : ℕ) : ℝ)) ^ r
      = (r.factorial : ℝ) * (((t - 1).choose r : ℝ) * (k : ℝ) ^ r) * ((t - 1 : ℕ) : ℝ) ^ r := by
        rw [mul_pow]; ring
    _ ≤ (r.factorial : ℝ) * (completeMultipartite r (k * (t - 1)) (t - 1)).card *
          ((t - 1 : ℕ) : ℝ) ^ r := by gcongr

/-- **Ordinary Turán density reduction for Steiner systems (`GENERAL.md`).**
If a pair-covering `r`-uniform hypergraph `F` on `t ≥ 2` vertices (in particular any Steiner
system `S(2, r, t)`) satisfies `lagrangianDensity r t F = dval r (t - 1)`, then every `F`-free
`r`-graph on `n ≥ 1` vertices has normalized edge density at most `dval r (t - 1)`, and
equality is attained on arbitrarily large balanced `(t - 1)`-partite hosts of order
`k * (t - 1)`. -/
theorem steiner_turan_reduction {r t : ℕ} (ht : 2 ≤ t) {F : Finset (Finset (Fin t))}
    (hcov : IsPairCovering F) (hperf : lagrangianDensity r t F = dval r (t - 1)) :
    (∀ (n : ℕ), 1 ≤ n → ∀ G : Finset (Finset (Fin n)), IsUniform r G → ¬ Embeds F G →
      normEdgeDensity r n G ≤ dval r (t - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ G : Finset (Finset (Fin (k * (t - 1)))),
      IsUniform r G ∧ ¬ Embeds F G ∧ normEdgeDensity r (k * (t - 1)) G = dval r (t - 1)) := by
  have hub : ∀ (n : ℕ), 1 ≤ n → ∀ G : Finset (Finset (Fin n)), IsUniform r G → ¬ Embeds F G →
      normEdgeDensity r n G ≤ dval r (t - 1) := fun n hn G hG hfree => by
    rw [← hperf]
    exact uniform_edge_density_le_lagrangianDensity hn hG hfree
  refine ⟨hub, fun k hk => ?_⟩
  refine ⟨completeMultipartite r (k * (t - 1)) (t - 1),
    completeMultipartite_uniform r _ _,
    not_embeds_pairCovering_completeMultipartite ht hcov, ?_⟩
  apply le_antisymm
  · exact hub (k * (t - 1)) (Nat.mul_pos hk (by omega)) _ (completeMultipartite_uniform r _ _)
      (not_embeds_pairCovering_completeMultipartite ht hcov)
  · exact completeMultipartite_density_ge_dval ht hk

end YanPengLinearPerfection
