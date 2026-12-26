import Definitions.Def_Prove2MeAugmentedUpper
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.Slice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

namespace TuranAugmentedPentagon

/-- The link of an `(r-2)`-set `S`: pairs `xy` outside `S` with `S ∪ {x, y}` an edge. -/
def link {n : ℕ} (Hs : Finset (Finset (Fin n))) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ insert x (insert y S) ∈ Hs
  symm := ⟨fun x y ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3, h2, by rw [Finset.insert_comm]; exact h4⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

def ContainsAugmentation {n : ℕ} (Hs : Finset (Finset (Fin n))) (r : ℕ) {W : Type*}
    (F : SimpleGraph W) : Prop :=
  ∃ φ : W ⊕ Fin (r - 2) → Fin n, Function.Injective φ ∧
    ∀ u v, F.Adj u v →
      insert (φ (Sum.inl u)) (insert (φ (Sum.inl v)) (Finset.univ.image (fun s => φ (Sum.inr s)))) ∈ Hs

end TuranAugmentedPentagon

namespace TuranGrowingFacets

open Finset
open Filter (Tendsto atTop tendsto_add_atTop_iff_nat eventually_ge_atTop)
open scoped Topology

/-! ### Hypergraphs, containment, Turan numbers and Turan density -/

/-- The `r`-uniform hypergraph on `V` with edge set `F` contains a copy of the hypergraph on `W`
with edge set `H`: some injection of vertices maps every edge of `H` to an edge of `F`. -/
def Contains {W V : Type*} (H : Finset (Finset W)) (F : Finset (Finset V)) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ H, e.map f ∈ F

/-- `F` is an `r`-uniform hypergraph on `V` which contains no copy of `H`. -/
def IsFree {W V : Type*} (r : ℕ) (H : Finset (Finset W)) (F : Finset (Finset V)) : Prop :=
  (F : Set (Finset V)).Sized r ∧ ¬ Contains H F

open Classical in
/-- The Turan number: the largest number of edges of an `H`-free `r`-uniform hypergraph
on `n` vertices. -/
noncomputable def ex {W : Type*} (r : ℕ) (H : Finset (Finset W)) (n : ℕ) : ℕ :=
  (univ.filter (fun F : Finset (Finset (Fin n)) => IsFree r H F)).sup card

/-- The Turan density `lim ex(n, H) / binom(n, r)`. The limit exists by
`tendsto_turanDensity`. -/
noncomputable def turanDensity {W : Type*} (r : ℕ) (H : Finset (Finset W)) : ℝ :=
  Filter.limUnder atTop (fun n : ℕ => (ex r H n : ℝ) / (n.choose r : ℝ))

theorem card_le_ex {W : Type*} {r n : ℕ} {H : Finset (Finset W)} {F : Finset (Finset (Fin n))}
    (hF : IsFree r H F) : F.card ≤ ex r H n := by
  classical
  unfold ex
  exact le_sup (f := card) (by simpa using hF)

theorem ex_le {W : Type*} {r n b : ℕ} {H : Finset (Finset W)}
    (h : ∀ F : Finset (Finset (Fin n)), IsFree r H F → F.card ≤ b) : ex r H n ≤ b := by
  classical
  unfold ex
  exact Finset.sup_le fun F hF => h F (by simpa using hF)

/-- Delete one vertex and average. -/
theorem ex_succ_mul_le {W : Type*} (r n : ℕ) (H : Finset (Finset W)) :
    ex r H (n + 1) * (n + 1 - r) ≤ (n + 1) * ex r H n := by
  classical
  suffices h : ∀ F : Finset (Finset (Fin (n+1))), IsFree r H F →
      F.card * (n + 1 - r) ≤ (n + 1) * ex r H n by
    rcases Nat.eq_zero_or_pos (n + 1 - r) with h0 | h0
    · simp [h0]
    · rw [← Nat.le_div_iff_mul_le h0]
      exact ex_le fun F hF => (Nat.le_div_iff_mul_le h0).2 (h F hF)
  intro F hF
  let G : Fin (n+1) → Finset (Finset (Fin n)) := fun v =>
    univ.filter fun e => e.map (Fin.succAboveEmb v) ∈ F
  have hG : ∀ v, IsFree r H (G v) := by
    intro v
    constructor
    · intro e he
      have : e.map (Fin.succAboveEmb v) ∈ F := by simpa [G] using he
      simpa using hF.1 this
    · rintro ⟨f, hf⟩
      refine hF.2 ⟨f.trans (Fin.succAboveEmb v), fun e he => ?_⟩
      have := hf e he
      rw [← Finset.map_map]
      simpa [G] using this
  have hcard : ∀ v, (F.filter (fun e => v ∉ e)).card ≤ (G v).card := by
    intro v
    have hsub : F.filter (fun e => v ∉ e) ⊆
        (G v).image (fun e => e.map (Fin.succAboveEmb v)) := by
      intro e he
      rw [mem_filter] at he
      rw [mem_image]
      have key : (univ.filter fun x => v.succAbove x ∈ e).map
          (Fin.succAboveEmb v) = e := by
        ext y
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hne : y ≠ v := fun h => he.2 (h ▸ hy)
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨x, hy, rfl⟩
      refine ⟨univ.filter fun x => v.succAbove x ∈ e, ?_, key⟩
      simp only [G, mem_filter, mem_univ, true_and]
      rw [key]
      exact he.1
    exact (card_le_card hsub).trans card_image_le
  calc F.card * (n + 1 - r) = ∑ e ∈ F, (univ.filter (fun v => v ∉ e)).card := by
        rw [Finset.sum_const_nat]
        intro e he
        have h1 : e.card = r := hF.1 he
        have : (univ.filter (fun v => v ∉ e)) = eᶜ := by ext; simp
        rw [this, card_compl, h1, Fintype.card_fin]
    _ = ∑ v, (F.filter (fun e => v ∉ e)).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ _v : Fin (n+1), ex r H n := sum_le_sum fun v _ => (hcard v).trans (card_le_ex (hG v))
    _ = (n + 1) * ex r H n := by simp

theorem ex_div_succ_le {W : Type*} (r : ℕ) (H : Finset (Finset W)) {n : ℕ} (hn : r ≤ n) :
    (ex r H (n + 1) : ℝ) / ((n + 1).choose r : ℝ) ≤ (ex r H n : ℝ) / (n.choose r : ℝ) := by
  have h1 : 0 < ((n+1).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [div_le_div_iff₀ h1 h2]
  have h3 := ex_succ_mul_le r n H
  have h4 : (n+1).choose r * (n + 1 - r) = (n + 1) * n.choose r := by
    rw [mul_comm (n+1)]; exact (Nat.choose_mul_succ_eq n r).symm
  have h5 : 0 < n + 1 - r := by omega
  have h6 : ex r H (n+1) * n.choose r ≤ ex r H n * (n+1).choose r := by
    apply Nat.le_of_mul_le_mul_right (c := (n + 1 - r) * (n+1)) _ (by positivity)
    calc ex r H (n+1) * n.choose r * ((n + 1 - r) * (n+1))
        = (ex r H (n+1) * (n+1-r)) * ((n + 1) * n.choose r) := by ring
      _ ≤ ((n+1) * ex r H n) * ((n + 1) * n.choose r) := Nat.mul_le_mul_right _ h3
      _ = ((n+1) * ex r H n) * ((n+1).choose r * (n + 1 - r)) := by rw [h4]
      _ = _ := by ring
  exact_mod_cast h6

theorem ex_div_antitone {W : Type*} (r : ℕ) (H : Finset (Finset W)) :
    Antitone (fun n : ℕ => (ex r H (n + r) : ℝ) / ((n + r).choose r : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  have := ex_div_succ_le r H (n := n + r) (by omega)
  rwa [show n + 1 + r = n + r + 1 by ring]

/-- The limit defining the Turan density exists, for every forbidden hypergraph. -/
theorem tendsto_turanDensity {W : Type*} (r : ℕ) (H : Finset (Finset W)) :
    Tendsto (fun n : ℕ => (ex r H n : ℝ) / (n.choose r : ℝ)) atTop (𝓝 (turanDensity r H)) := by
  apply tendsto_nhds_limUnder
  refine ⟨_, (tendsto_add_atTop_iff_nat r).1 (tendsto_atTop_ciInf (ex_div_antitone r H) ?_)⟩
  exact ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

theorem turanDensity_le_div {W : Type*} (r : ℕ) (H : Finset (Finset W)) {n : ℕ} (hn : r ≤ n) :
    turanDensity r H ≤ (ex r H n : ℝ) / (n.choose r : ℝ) := by
  have h := (ex_div_antitone r H).le_of_tendsto
    ((tendsto_add_atTop_iff_nat r).2 (tendsto_turanDensity r H)) (n - r)
  simpa [Nat.sub_add_cancel hn] using h

theorem le_turanDensity {W : Type*} (r : ℕ) (H : Finset (Finset W)) {x : ℝ}
    (h : ∀ n, r ≤ n → x * (n.choose r : ℝ) ≤ ex r H n) : x ≤ turanDensity r H := by
  apply ge_of_tendsto (tendsto_turanDensity r H)
  filter_upwards [eventually_ge_atTop r] with n hn
  have h2 : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [le_div_iff₀ h2]
  exact h n hn

/-! ### Forbidding `k` facets of an `(r+1)`-set -/


end TuranGrowingFacets

namespace TuranAugmentedPentagonDensity

open Finset
open Filter (Tendsto atTop)
open scoped Topology Asymptotics
open TuranAugmentedPentagon (link ContainsAugmentation)
open TuranGrowingFacets (Contains IsFree ex turanDensity)

/-! ### The augmentation `F^{(r)}` -/

section Augmentation
variable {W : Type*} [Fintype W]

open Classical in
/-- The edge set of the augmentation `F^{(r)}`, for `r ≥ 2`. The vertices are those of `F` and
`r - 2` stem vertices. The edges are those of `F`, each enlarged by all the stem vertices. -/
noncomputable def augmentation (F : SimpleGraph W) (r : ℕ) : Finset (Finset (W ⊕ Fin (r - 2))) :=
  F.edgeFinset.image fun e => e.toFinset.disjSum univ

/-- A set is an edge of `F^{(r)}` exactly when it consists of the two ends of an edge of `F` and
of all the stem vertices. -/
lemma mem_augmentation {F : SimpleGraph W} {r : ℕ} {e : Finset (W ⊕ Fin (r - 2))} :
    e ∈ augmentation F r ↔ ∃ u v, F.Adj u v ∧
      ∀ x, x ∈ e ↔ x = Sum.inl u ∨ x = Sum.inl v ∨ ∃ s, x = Sum.inr s := by
  classical
  have key : ∀ u v : W, ∀ x : W ⊕ Fin (r - 2),
      x ∈ (s(u, v).toFinset.disjSum univ : Finset (W ⊕ Fin (r - 2))) ↔
        x = Sum.inl u ∨ x = Sum.inl v ∨ ∃ s, x = Sum.inr s := by
    rintro u v (x | x) <;> simp
  unfold augmentation
  rw [mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v => exact ⟨u, v, by simpa using he', key u v⟩
  · rintro ⟨u, v, huv, he⟩
    exact ⟨s(u, v), by simpa using huv, by ext x; rw [key, he]⟩

/-- For `r ≥ 2` every edge of `F^{(r)}` has `r` vertices. This checks the definition and is not
used below. -/
theorem augmentation_sized (F : SimpleGraph W) {r : ℕ} (hr : 2 ≤ r) :
    (augmentation F r : Set (Finset (W ⊕ Fin (r - 2)))).Sized r := by
  classical
  intro e he
  unfold augmentation at he
  rw [mem_coe, mem_image] at he
  obtain ⟨e', he', rfl⟩ := he
  rw [card_disjSum, Sym2.card_toFinset_of_not_isDiag _ (F.not_isDiag_of_mem_edgeFinset he'),
    card_univ, Fintype.card_fin]
  omega

/-- Containing a copy of the hypergraph `F^{(r)}` is the same as the containment
`ContainsAugmentation` used in `Conjectures.TuranAugmentedPentagon`. -/
theorem contains_augmentation_iff {n r : ℕ} {F : SimpleGraph W} {Hs : Finset (Finset (Fin n))} :
    Contains (augmentation F r) Hs ↔ ContainsAugmentation Hs r F := by
  have key : ∀ (f : W ⊕ Fin (r - 2) ↪ Fin n) (u v : W) (e : Finset (W ⊕ Fin (r - 2))),
      (∀ x, x ∈ e ↔ x = Sum.inl u ∨ x = Sum.inl v ∨ ∃ s, x = Sum.inr s) →
      e.map f = insert (f (Sum.inl u))
        (insert (f (Sum.inl v)) (univ.image fun s => f (Sum.inr s))) := by
    intro f u v e he
    ext y
    simp only [mem_map, he, mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl | rfl | ⟨s, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨s, rfl⟩)
    · rintro (rfl | rfl | ⟨s, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨_, Or.inr (Or.inr ⟨s, rfl⟩), rfl⟩
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, f.injective, fun u v huv => ?_⟩
    classical
    have he : ∀ x : W ⊕ Fin (r - 2), x ∈ univ.filter (fun x : W ⊕ Fin (r - 2) =>
        x = Sum.inl u ∨ x = Sum.inl v ∨ ∃ s, x = Sum.inr s) ↔
        x = Sum.inl u ∨ x = Sum.inl v ∨ ∃ s, x = Sum.inr s := by simp
    rw [← key f u v _ he]
    exact hf _ (mem_augmentation.2 ⟨u, v, huv, he⟩)
  · rintro ⟨φ, hφ, h⟩
    refine ⟨⟨φ, hφ⟩, fun e he => ?_⟩
    obtain ⟨u, v, huv, he⟩ := mem_augmentation.1 he
    rw [key ⟨φ, hφ⟩ u v e he]
    exact h u v huv

end Augmentation

/-! ### Dense sets of points contain boxes -/

/-- At most `m² n^(m-1)` of the maps from an `m`-element set to an `n`-element set repeat a
value. The statement is multiplied by `n`. -/
lemma card_not_injective_mul_le (m n : ℕ) :
    (univ.filter fun φ : Fin m → Fin n => ¬ Function.Injective φ).card * n ≤ m ^ 2 * n ^ m := by
  have hsub : (univ.filter fun φ : Fin m → Fin n => ¬ Function.Injective φ) ⊆
      (univ : Finset (Fin m)).offDiag.biUnion fun p => univ.filter fun φ => φ p.1 = φ p.2 := by
    intro φ hφ
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hφ
    obtain ⟨i, j, hij, hne⟩ := hφ
    exact mem_biUnion.2 ⟨(i, j), by simpa using hne, by simpa using hij⟩
  have hpair : ∀ p ∈ (univ : Finset (Fin m)).offDiag,
      (univ.filter fun φ : Fin m → Fin n => φ p.1 = φ p.2).card * n ≤ n ^ m := by
    rintro ⟨i, j⟩ hp
    have hij : i ≠ j := by simpa using hp
    calc (univ.filter fun φ : Fin m → Fin n => φ i = φ j).card * n
        = ((univ.filter fun φ : Fin m → Fin n => φ i = φ j) ×ˢ (univ : Finset (Fin n))).card := by
          rw [card_product, card_univ, Fintype.card_fin]
      _ ≤ (univ : Finset (Fin m → Fin n)).card := by
          refine card_le_card_of_injOn (fun x => Function.update x.1 j x.2)
            (fun _ _ => mem_univ _) ?_
          rintro ⟨φ, x⟩ hφ ⟨ψ, y⟩ hψ h
          have hφ' : φ i = φ j := by simpa using hφ
          have hψ' : ψ i = ψ j := by simpa using hψ
          have h' : ∀ k, Function.update φ j x k = Function.update ψ j y k := congrFun h
          have hxy : x = y := by simpa using h' j
          have hne : ∀ k, k ≠ j → φ k = ψ k := fun k hk => by simpa [hk] using h' k
          refine Prod.ext (funext fun k => ?_) hxy
          by_cases hk : k = j
          · subst hk
            exact hφ'.symm.trans ((hne i hij).trans hψ')
          · exact hne k hk
      _ = n ^ m := by simp
  calc _ ≤ (∑ p ∈ (univ : Finset (Fin m)).offDiag,
        (univ.filter fun φ : Fin m → Fin n => φ p.1 = φ p.2).card) * n :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _p ∈ (univ : Finset (Fin m)).offDiag, n ^ m := by
        rw [sum_mul]; exact sum_le_sum hpair
    _ ≤ m ^ 2 * n ^ m := by
        rw [sum_const, smul_eq_mul, offDiag_card, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.sub_le _ _)

/-- One step of the box lemma. Let `J` be a set of pairs of a prefix in `P` and a last coordinate
in `[n]`, of density at least `δ > 0`. If `n ≥ n₀`, there are `m` distinct last coordinates such
that at least a `δ ^ m / 4` fraction of the prefixes form a pair in `J` with each of them. Here
`n₀` depends on `m` and `δ`, but not on `P`. -/
lemma exists_common_coordinates (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P]
      (J : Finset (P × Fin n)), δ * (Fintype.card P * n) ≤ J.card →
      ∃ φ : Fin m → Fin n, Function.Injective φ ∧
        δ ^ m / 4 * Fintype.card P ≤ (univ.filter fun p => ∀ i, (p, φ i) ∈ J).card := by
  have hδm : 0 < δ ^ m := pow_pos hδ m
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((m : ℝ) ^ 2 / (δ ^ m / 2))
  refine ⟨n₀ + 1, fun n hn P _ _ _ J hJ => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have hnm : (m : ℝ) ^ 2 ≤ δ ^ m / 2 * n := by
    rw [div_le_iff₀ (by positivity)] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast (by omega : n₀ ≤ n)
    calc (m : ℝ) ^ 2 ≤ n₀ * (δ ^ m / 2) := hn₀
      _ ≤ n * (δ ^ m / 2) := by gcongr
      _ = _ := by ring
  -- the last coordinates over a prefix
  let N : P → Finset (Fin n) := fun p => univ.filter fun x => (p, x) ∈ J
  have hJN : J.card = ∑ p, (N p).card := by
    have : J = univ.filter fun x : P × Fin n => x ∈ J := by simp
    rw [this, card_filter, ← univ_product_univ, sum_product]
    exact sum_congr rfl fun p _ => (card_filter _ _).symm
  -- the power mean inequality
  have hpow : Fintype.card P * (δ * n) ^ m ≤ ∑ p, ((N p).card : ℝ) ^ m := by
    rcases m with _ | k
    · simp
    · have h1 := pow_sum_div_card_le_sum_pow (s := (univ : Finset P))
        (f := fun p => ((N p).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) k
      refine le_trans ?_ h1
      rw [card_univ, le_div_iff₀ (by positivity)]
      have h2 : Fintype.card P * (δ * n) ≤ ∑ p, ((N p).card : ℝ) := by
        have : (J.card : ℝ) = ∑ p, ((N p).card : ℝ) := by exact_mod_cast hJN
        rw [← this]; linarith
      calc (Fintype.card P : ℝ) * (δ * n) ^ (k + 1) * Fintype.card P ^ k
          = (Fintype.card P * (δ * n)) ^ (k + 1) := by ring
        _ ≤ _ := by gcongr
  by_contra hcon
  push Not at hcon
  -- count the pairs of a prefix and an `m`-tuple of last coordinates over it
  have hcount : ∑ p, ((N p).card : ℝ) ^ m ≤
      Fintype.card P * (univ.filter fun φ : Fin m → Fin n => ¬ Function.Injective φ).card +
        ∑ φ ∈ univ.filter (fun φ : Fin m → Fin n => Function.Injective φ),
          ((univ.filter fun p => ∀ i, (p, φ i) ∈ J).card : ℝ) := by
    have h1 : ∀ p, (N p).card ^ m = ∑ φ : Fin m → Fin n, if ∀ i, (p, φ i) ∈ J then 1 else 0 := by
      intro p
      rw [← card_filter]
      have : (univ.filter fun φ : Fin m → Fin n => ∀ i, (p, φ i) ∈ J) =
          Fintype.piFinset fun _ => N p := by
        ext φ; simp [N]
      rw [this]; simp
    have h2 : ∑ p, (N p).card ^ m = ∑ φ : Fin m → Fin n,
        (univ.filter fun p => ∀ i, (p, φ i) ∈ J).card := by
      rw [sum_congr rfl fun p _ => h1 p, sum_comm]
      exact sum_congr rfl fun φ _ => (card_filter _ _).symm
    have h3 : ∑ p, (N p).card ^ m ≤
        Fintype.card P * (univ.filter fun φ : Fin m → Fin n => ¬ Function.Injective φ).card +
        ∑ φ ∈ univ.filter (fun φ : Fin m → Fin n => Function.Injective φ),
          (univ.filter fun p => ∀ i, (p, φ i) ∈ J).card := by
      rw [h2, ← sum_filter_add_sum_filter_not univ (fun φ : Fin m → Fin n => Function.Injective φ),
        add_comm]
      gcongr
      refine (sum_le_card_nsmul _ _ (Fintype.card P) fun φ _ => card_le_univ _).trans ?_
      rw [smul_eq_mul, mul_comm]
    exact_mod_cast h3
  have hinj : ∑ φ ∈ univ.filter (fun φ : Fin m → Fin n => Function.Injective φ),
      ((univ.filter fun p => ∀ i, (p, φ i) ∈ J).card : ℝ) ≤
        n ^ m * (δ ^ m / 4 * Fintype.card P) := by
    refine (sum_le_card_nsmul _ _ (δ ^ m / 4 * Fintype.card P) fun φ hφ =>
      (hcon φ (mem_filter.1 hφ).2).le).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    have : (univ.filter fun φ : Fin m → Fin n => Function.Injective φ).card ≤ n ^ m :=
      (card_le_univ _).trans (by simp)
    exact_mod_cast this
  have hnon : ((univ.filter fun φ : Fin m → Fin n => ¬ Function.Injective φ).card : ℝ) ≤
      δ ^ m / 2 * n ^ m := by
    have h1 : ((univ.filter fun φ : Fin m → Fin n => ¬ Function.Injective φ).card : ℝ) * n ≤
        (m : ℝ) ^ 2 * n ^ m := by exact_mod_cast card_not_injective_mul_le m n
    have h2 : (m : ℝ) ^ 2 * n ^ m ≤ δ ^ m / 2 * n * n ^ m := by gcongr
    refine le_of_mul_le_mul_right ?_ hn0
    linarith
  have h4 : (Fintype.card P : ℝ) *
      (univ.filter fun φ : Fin m → Fin n => ¬ Function.Injective φ).card ≤
        Fintype.card P * (δ ^ m / 2 * n ^ m) := by gcongr
  have h5 : 0 < Fintype.card P * (δ ^ m * n ^ m) := by positivity
  rw [mul_pow] at hpow
  linarith

/-- **Box lemma.** For all `m`, `d` and `δ > 0` there is `n₀` such that, for `n ≥ n₀`, every set of
at least `δ n^d` points of `[n]^d` contains a product of `d` sets of size `m`. The sets are the
ranges of the injective maps `a i`. -/
theorem exists_box (m d : ℕ) : ∀ {δ : ℝ}, 0 < δ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Finset (Fin d → Fin n), δ * n ^ d ≤ J.card →
      ∃ a : Fin d → Fin m → Fin n, (∀ i, Function.Injective (a i)) ∧
        ∀ t : Fin d → Fin m, (fun i => a i (t i)) ∈ J := by
  induction d with
  | zero =>
    intro δ hδ
    refine ⟨0, fun n _ J hJ => ⟨fun i => i.elim0, fun i => i.elim0, fun t => ?_⟩⟩
    have hJ0 : (0 : ℝ) < J.card := lt_of_lt_of_le (by simpa using hδ) hJ
    obtain ⟨x, hx⟩ := card_pos.1 (by exact_mod_cast hJ0)
    rwa [Subsingleton.elim (fun i => _) x]
  | succ d ih =>
    intro δ hδ
    obtain ⟨n₁, h₁⟩ := exists_common_coordinates m hδ
    obtain ⟨n₂, h₂⟩ := ih (δ := δ ^ m / 4) (by positivity)
    refine ⟨max (max n₁ n₂) 1, fun n hn J hJ => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hn
    have : Nonempty (Fin n) := ⟨⟨0, hn.2⟩⟩
    -- split off the last coordinate
    let J' : Finset ((Fin d → Fin n) × Fin n) :=
      univ.filter fun x => (Fin.snoc x.1 x.2 : Fin (d + 1) → Fin n) ∈ J
    have hJ' : J'.card = J.card :=
      card_nbij' (fun x => Fin.snoc x.1 x.2) (fun f => (Fin.init f, f (Fin.last d)))
        (fun x hx => (mem_filter.1 hx).2) (fun f hf => by simpa [J'] using hf)
        (fun x _ => by simp) (fun f _ => by simp)
    obtain ⟨φ, hφ, hcard⟩ := h₁ n hn.1.1 (Fin d → Fin n) J' (by
      rw [hJ']
      refine le_trans (le_of_eq ?_) hJ
      simp [pow_succ])
    obtain ⟨a, ha, h⟩ := h₂ n hn.1.2 _ (by simpa using hcard)
    refine ⟨Fin.snoc a φ, fun i => ?_, fun t => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hφ
      · simpa using ha i
    · have h' := (mem_filter.1 ((mem_filter.1 (h fun i => t i.castSucc)).2 (t (Fin.last d)))).2
      convert h' using 1
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-! ### Counting pairs and triples of edges -/

section Counting
variable {n : ℕ}

/-- The vertices outside `D` that complete `D` to an edge. In an `r`-uniform hypergraph and for an
`(r-1)`-set `D`, their number is `d_D`, the number of edges that contain `D`. -/
def completions (Hs : Finset (Finset (Fin n))) (D : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ D ∧ insert x D ∈ Hs

/-- The vertices of `U` whose removal from `U` leaves an edge. In an `r`-uniform hypergraph and
for an `(r+1)`-set `U`, their number is `m_U`, the number of edges inside `U`. -/
def removals (Hs : Finset (Finset (Fin n))) (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter fun x => U.erase x ∈ Hs

open Classical in
/-- The ordered triangles `((x, y), z)` of the link of `S`. -/
noncomputable def linkTriangles (Hs : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    Finset ((Fin n × Fin n) × Fin n) :=
  univ.filter fun t => (link Hs S).Adj t.1.1 t.1.2 ∧ (link Hs S).Adj t.1.1 t.2 ∧
    (link Hs S).Adj t.1.2 t.2

lemma mem_completions {Hs : Finset (Finset (Fin n))} {D : Finset (Fin n)} {x : Fin n} :
    x ∈ completions Hs D ↔ x ∉ D ∧ insert x D ∈ Hs := by simp [completions]

lemma mem_removals {Hs : Finset (Finset (Fin n))} {U : Finset (Fin n)} {x : Fin n} :
    x ∈ removals Hs U ↔ x ∈ U ∧ U.erase x ∈ Hs := by simp [removals]

lemma mem_linkTriangles {Hs : Finset (Finset (Fin n))} {S : Finset (Fin n)} {x y z : Fin n} :
    ((x, y), z) ∈ linkTriangles Hs S ↔
      (link Hs S).Adj x y ∧ (link Hs S).Adj x z ∧ (link Hs S).Adj y z := by simp [linkTriangles]

/-- Double counting of the pairs `(a, b)` with `b ∈ f a`. -/
lemma sum_card_eq_sum_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → Finset β) : ∑ a, (f a).card = ∑ b, (univ.filter fun a => b ∈ f a).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset α))
    (t := (univ : Finset β)) (fun a b => b ∈ f a)
  simpa [bipartiteAbove, bipartiteBelow] using h

/-- `∑_D d_D = r e`, where `e` is the number of edges. The sum is over all sets `D`, but only
`(r-1)`-sets contribute. -/
lemma sum_card_completions {Hs : Finset (Finset (Fin n))} {r : ℕ} (hHs : ∀ E ∈ Hs, E.card = r) :
    ∑ D, (completions Hs D).card = r * Hs.card := by
  rw [sum_card_eq_sum_card]
  have h : ∀ x : Fin n, (univ.filter fun D => x ∈ completions Hs D).card =
      (Hs.filter fun E => x ∈ E).card := by
    intro x
    refine card_nbij' (fun D => insert x D) (fun E => E.erase x) ?_ ?_ ?_ ?_
    · intro D hD
      have := mem_completions.1 (mem_filter.1 hD).2
      simp [this.2]
    · intro E hE
      have hE' := mem_filter.1 hE
      simp [mem_completions, insert_erase hE'.2, hE'.1]
    · intro D hD
      exact erase_insert (mem_completions.1 (mem_filter.1 hD).2).1
    · intro E hE
      exact insert_erase (mem_filter.1 hE).2
  have h' := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Hs) (t := univ)
    (fun E (x : Fin n) => x ∈ E)
  simp only [bipartiteAbove, bipartiteBelow] at h'
  rw [sum_congr rfl fun x _ => h x, ← h', mul_comm, ← smul_eq_mul]
  refine sum_eq_card_nsmul fun E hE => ?_
  rw [← hHs E hE]
  simp

/-- `∑_U m_U = (n - r) e`, where `e` is the number of edges. The sum is over all sets `U`, but
only `(r+1)`-sets contribute. -/
lemma sum_card_removals {Hs : Finset (Finset (Fin n))} {r : ℕ} (hHs : ∀ E ∈ Hs, E.card = r) :
    ∑ U, (removals Hs U).card = (n - r) * Hs.card := by
  rw [sum_card_eq_sum_card]
  have h : ∀ x : Fin n, (univ.filter fun U => x ∈ removals Hs U).card =
      (Hs.filter fun E => x ∉ E).card := by
    intro x
    refine card_nbij' (fun U => U.erase x) (fun E => insert x E) ?_ ?_ ?_ ?_
    · intro U hU
      have := mem_removals.1 (mem_filter.1 hU).2
      simp [this.2]
    · intro E hE
      have hE' := mem_filter.1 hE
      simp [mem_removals, erase_insert hE'.2, hE'.1]
    · intro U hU
      exact insert_erase (mem_removals.1 (mem_filter.1 hU).2).1
    · intro E hE
      exact erase_insert (mem_filter.1 hE).2
  have h' := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Hs) (t := univ)
    (fun E (x : Fin n) => x ∉ E)
  simp only [bipartiteAbove, bipartiteBelow] at h'
  rw [sum_congr rfl fun x _ => h x, ← h', mul_comm, ← smul_eq_mul]
  refine sum_eq_card_nsmul fun E hE => ?_
  have : (univ.filter fun x => x ∉ E) = Eᶜ := by ext; simp
  rw [this, card_compl, hHs E hE, Fintype.card_fin]

/-- `∑_D d_D (d_D - 1) = ∑_U m_U (m_U - 1)`. Two distinct vertices `x, y` that complete `D`
correspond to the two vertices `x, y` of `U = D ∪ {x, y}`, since `D ∪ {x} = U \ {y}` and
`D ∪ {y} = U \ {x}`. -/
lemma sum_card_offDiag (Hs : Finset (Finset (Fin n))) :
    ∑ D, (completions Hs D).offDiag.card = ∑ U, (removals Hs U).offDiag.card := by
  refine (sum_card_eq_sum_card _).trans ((sum_congr rfl ?_).trans (sum_card_eq_sum_card _).symm)
  rintro ⟨x, y⟩ -
  simp only [mem_offDiag, mem_completions, mem_removals]
  refine card_bij' (fun D _ => insert x (insert y D)) (fun U _ => (U.erase x).erase y) ?_ ?_ ?_ ?_
  · intro D hD
    simp only [mem_filter, mem_univ, true_and] at hD ⊢
    obtain ⟨⟨hx, hxD⟩, ⟨hy, hyD⟩, hxy⟩ := hD
    have h1 : (insert x (insert y D)).erase x = insert y D := by grind
    have h2 : (insert x (insert y D)).erase y = insert x D := by grind
    rw [h1, h2]
    exact ⟨⟨by simp, hyD⟩, ⟨by simp, hxD⟩, hxy⟩
  · intro U hU
    simp only [mem_filter, mem_univ, true_and] at hU ⊢
    obtain ⟨⟨hx, hxU⟩, ⟨hy, hyU⟩, hxy⟩ := hU
    have h1 : insert x ((U.erase x).erase y) = U.erase y := by grind
    have h2 : insert y ((U.erase x).erase y) = U.erase x := by grind
    rw [h1, h2]
    exact ⟨⟨by simp, hyU⟩, ⟨by simp, hxU⟩, hxy⟩
  · intro D hD
    simp only [mem_filter, mem_univ, true_and] at hD
    grind
  · intro U hU
    simp only [mem_filter, mem_univ, true_and] at hU
    grind

/-- The ordered triples `((x, y), z)` of distinct elements of `A`. -/
def distinctTriples (A : Finset (Fin n)) : Finset ((Fin n × Fin n) × Fin n) :=
  (A.offDiag ×ˢ A).filter fun t => t.2 ≠ t.1.1 ∧ t.2 ≠ t.1.2

/-- `2 m (m - 1) ≤ 2 m + m (m - 1) (m - 2)` for `m = |A|`. -/
lemma two_mul_card_offDiag_le (A : Finset (Fin n)) :
    2 * A.offDiag.card ≤ 2 * A.card + (distinctTriples A).card := by
  have h1 : (distinctTriples A).card = A.offDiag.card * (A.card - 2) := by
    rw [distinctTriples, card_filter, sum_product, ← smul_eq_mul]
    refine sum_eq_card_nsmul ?_
    rintro ⟨x, y⟩ hxy
    rw [mem_offDiag] at hxy
    rw [← card_filter]
    have : (A.filter fun z => z ≠ x ∧ z ≠ y) = (A.erase x).erase y := by
      ext z; simp only [mem_filter, mem_erase]; tauto
    simp only [this]
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.2.2.symm, hxy.2.1⟩), card_erase_of_mem hxy.1]
    omega
  rw [h1, offDiag_card]
  rcases A.card with _ | _ | _ | m
  · simp
  · simp
  · simp
  · have e1 : (m + 1 + 1 + 1) * (m + 1 + 1 + 1) - (m + 1 + 1 + 1) = (m + 3) * (m + 2) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    have e2 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
    rw [e1, e2]
    nlinarith [Nat.zero_le ((m + 3) * m * (m + 1))]

/-- `∑_U m_U (m_U - 1) (m_U - 2)` is the number of ordered triangles in the links of all sets `S`.
If the removal of each of three distinct vertices `x, y, z` from `U` leaves an edge, then `xyz` is
a triangle in the link of `U \ {x, y, z}`, and every triangle in a link arises once in this way. -/
lemma sum_card_distinctTriples (Hs : Finset (Finset (Fin n))) :
    ∑ U, (distinctTriples (removals Hs U)).card = ∑ S, (linkTriangles Hs S).card := by
  refine (sum_card_eq_sum_card _).trans ((sum_congr rfl ?_).trans (sum_card_eq_sum_card _).symm)
  rintro ⟨⟨x, y⟩, z⟩ -
  simp only [distinctTriples, mem_filter, mem_product, mem_offDiag, mem_removals,
    mem_linkTriangles, link]
  refine card_bij' (fun U _ => ((U.erase x).erase y).erase z)
    (fun S _ => insert x (insert y (insert z S))) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [mem_filter, mem_univ, true_and] at hU ⊢
    obtain ⟨⟨⟨⟨hx, hxU⟩, ⟨hy, hyU⟩, hxy⟩, hz, hzU⟩, hzx, hzy⟩ := hU
    have h1 : insert x (insert y (((U.erase x).erase y).erase z)) = U.erase z := by grind
    have h2 : insert x (insert z (((U.erase x).erase y).erase z)) = U.erase y := by grind
    have h3 : insert y (insert z (((U.erase x).erase y).erase z)) = U.erase x := by grind
    rw [h1, h2, h3]
    refine ⟨⟨hxy, ?_, ?_, hzU⟩, ⟨hzx.symm, ?_, ?_, hyU⟩, ⟨hzy.symm, ?_, ?_, hxU⟩⟩ <;> simp
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    obtain ⟨⟨hxy, hx, hy, hxyS⟩, ⟨hxz, -, hz, hxzS⟩, ⟨hyz, -, -, hyzS⟩⟩ := hS
    have h1 : (insert x (insert y (insert z S))).erase x = insert y (insert z S) := by grind
    have h2 : (insert x (insert y (insert z S))).erase y = insert x (insert z S) := by grind
    have h3 : (insert x (insert y (insert z S))).erase z = insert x (insert y S) := by grind
    rw [h1, h2, h3]
    exact ⟨⟨⟨⟨by simp, hyzS⟩, ⟨by simp, hxzS⟩, hxy⟩, by simp, hxyS⟩, hxz.symm, hyz.symm⟩
  · intro U hU
    simp only [mem_filter, mem_univ, true_and] at hU
    grind
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    grind

/-- The counting inequality of Section 6. An `r`-uniform hypergraph with `e` edges on `n ≥ r`
vertices, `r ≥ 2`, satisfies `2 (r e)² ≤ C(n, r-1) (2 n e + T)`, where `T` is the number of ordered
triangles in the links of all `(r-2)`-sets. -/
lemma counting_inequality {r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) {Hs : Finset (Finset (Fin n))}
    (hHs : ∀ E ∈ Hs, E.card = r) :
    2 * (r * Hs.card) ^ 2 ≤ n.choose (r - 1) *
      (2 * n * Hs.card + ∑ S ∈ powersetCard (r - 2) univ, (linkTriangles Hs S).card) := by
  have hD : ∑ D ∈ powersetCard (r - 1) univ, (completions Hs D).card = r * Hs.card := by
    rw [← sum_card_completions hHs]
    refine sum_subset (subset_univ _) fun D _ hD => ?_
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx, hxD⟩ := mem_completions.1 hx
    have := hHs _ hxD
    rw [card_insert_of_notMem hx] at this
    exact hD (mem_powersetCard.2 ⟨subset_univ _, by omega⟩)
  have hS : ∑ S ∈ powersetCard (r - 2) univ, (linkTriangles Hs S).card =
      ∑ S, (linkTriangles Hs S).card := by
    refine sum_subset (subset_univ _) fun S _ hS => ?_
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨⟨x, y⟩, z⟩ ht
    obtain ⟨hxy, hx, hy, hxyS⟩ := (mem_linkTriangles.1 ht).1
    have := hHs _ hxyS
    rw [card_insert_of_notMem (by simp [hxy, hx]), card_insert_of_notMem hy] at this
    exact hS (mem_powersetCard.2 ⟨subset_univ _, by omega⟩)
  have hsq : ∀ D, (completions Hs D).card ^ 2 =
      (completions Hs D).offDiag.card + (completions Hs D).card := by
    intro D
    rw [offDiag_card, sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hCS := sq_sum_le_card_mul_sum_sq (s := powersetCard (r - 1) (univ : Finset (Fin n)))
    (f := fun D => (completions Hs D).card)
  rw [hD, card_powersetCard, card_univ, Fintype.card_fin] at hCS
  have h1 : ∑ D ∈ powersetCard (r - 1) univ, (completions Hs D).card ^ 2 ≤
      ∑ U, (removals Hs U).offDiag.card + r * Hs.card := by
    rw [← sum_card_offDiag, ← sum_card_completions hHs, ← sum_add_distrib,
      ← sum_congr rfl fun D _ => hsq D]
    exact sum_le_sum_of_subset (subset_univ _)
  have h2 : 2 * ∑ U, (removals Hs U).offDiag.card ≤
      2 * ((n - r) * Hs.card) + ∑ S, (linkTriangles Hs S).card := by
    rw [← sum_card_removals hHs, ← sum_card_distinctTriples, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun U _ => two_mul_card_offDiag_le _
  have h3 : (n - r) * Hs.card + r * Hs.card = n * Hs.card := by
    rw [← add_mul, Nat.sub_add_cancel hrn]
  rw [hS]
  calc 2 * (r * Hs.card) ^ 2
      ≤ 2 * (n.choose (r - 1) * ∑ D ∈ powersetCard (r - 1) univ, (completions Hs D).card ^ 2) :=
        Nat.mul_le_mul_left _ hCS
    _ = n.choose (r - 1) *
          (2 * ∑ D ∈ powersetCard (r - 1) univ, (completions Hs D).card ^ 2) := by ring
    _ ≤ _ := by
        refine Nat.mul_le_mul_left _ ?_
        rw [mul_assoc 2 n]
        omega

end Counting

/-! ### Links of an `F^{(r)}`-free hypergraph have few triangles -/

/-- Let `a 0`, `a 1` and `a 2` enumerate three sets of `|W|` vertices such that one vertex from each
set always gives a triangle in the link of the `(r-2)`-set `S`. Then the hypergraph contains a copy
of `F^{(r)}` for every 3-colorable graph `F` on `W`. The proof uses `S` as the stem. -/
lemma containsAugmentation_of_box {W : Type*} [Fintype W] {F : SimpleGraph W} (hF : F.Colorable 3)
    {n r : ℕ} {Hs : Finset (Finset (Fin n))} {S : Finset (Fin n)} (hS : S.card = r - 2)
    {a : Fin 3 → Fin (Fintype.card W) → Fin n} (ha : ∀ i, Function.Injective (a i))
    (h : ∀ i j k, ((a 0 i, a 1 j), a 2 k) ∈ linkTriangles Hs S) :
    ContainsAugmentation Hs r F := by
  obtain ⟨C⟩ := hF
  let e := Fintype.equivFin W
  have hadj : ∀ i j, i ≠ j → ∀ s t, (link Hs S).Adj (a i s) (a j t) := by
    intro i j hij s t
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (mem_linkTriangles.1 (h s t s)).1
    · exact (mem_linkTriangles.1 (h s s t)).2.1
    · exact (mem_linkTriangles.1 (h t s s)).1.symm
    · exact absurd rfl hij
    · exact (mem_linkTriangles.1 (h s s t)).2.2
    · exact (mem_linkTriangles.1 (h t s s)).2.1.symm
    · exact (mem_linkTriangles.1 (h s t s)).2.2.symm
    · exact absurd rfl hij
  -- a vertex of color `i` goes to the `i`-th set, and the stem goes to `S`
  let φ : W → Fin n := fun w => a (C w) (e w)
  let ψ : Fin (r - 2) → Fin n := fun s => (S.equivFinOfCardEq hS).symm s
  have hψS : ∀ s, ψ s ∈ S := fun s => ((S.equivFinOfCardEq hS).symm s).2
  have hφS : ∀ w, φ w ∉ S := by
    intro w
    obtain ⟨j, hj⟩ : ∃ j, C w ≠ j := by
      rcases eq_or_ne (C w) 0 with h0 | h0
      · exact ⟨1, by rw [h0]; decide⟩
      · exact ⟨0, h0⟩
    exact (hadj (C w) j hj (e w) (e w)).2.1
  have himg : univ.image ψ = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, -, rfl⟩ := mem_image.1 hx
      exact hψS s
    · intro hx
      exact mem_image.2 ⟨S.equivFinOfCardEq hS ⟨x, hx⟩, mem_univ _, by simp [ψ]⟩
  refine ⟨Sum.elim φ ψ, ?_, fun u v huv => ?_⟩
  · refine Function.Injective.sumElim (fun u v huv => ?_) (fun s t hst => ?_) (fun w s hws => ?_)
    · by_cases hC : C u = C v
      · have : a (C v) (e u) = a (C v) (e v) := by rw [← hC]; simpa only [φ, hC] using huv
        exact e.injective (ha _ this)
      · exact absurd huv (hadj _ _ hC _ _).ne
    · exact (S.equivFinOfCardEq hS).symm.injective (Subtype.ext hst)
    · exact hφS w (hws ▸ hψS s)
  · have : (univ.image fun s => Sum.elim φ ψ (Sum.inr s)) = S := himg
    rw [this]
    exact (hadj _ _ (C.valid huv) _ _).2.2.2

/-- Let `F` be a finite 3-colorable graph and `δ > 0`. There is `n₀`, depending on `F` and `δ` but
not on `r`, such that in every hypergraph on `n ≥ n₀` vertices without a copy of `F^{(r)}` the link
of each `(r-2)`-set has fewer than `δ n³` ordered triangles. -/
lemma card_linkTriangles_lt {W : Type*} [Fintype W] {F : SimpleGraph W} (hF : F.Colorable 3)
    {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (r : ℕ) (Hs : Finset (Finset (Fin n))),
      ¬ ContainsAugmentation Hs r F → ∀ S : Finset (Fin n), S.card = r - 2 →
        ((linkTriangles Hs S).card : ℝ) < δ * n ^ 3 := by
  obtain ⟨n₀, h₀⟩ := exists_box (Fintype.card W) 3 hδ
  refine ⟨n₀, fun n hn r Hs hfree S hS => ?_⟩
  by_contra hcon
  -- write the triangles as points of `[n]^3`
  let J : Finset (Fin 3 → Fin n) :=
    univ.filter fun f => ((f 0, f 1), f 2) ∈ linkTriangles Hs S
  have hJ : (linkTriangles Hs S).card = J.card :=
    card_nbij' (fun x => ![x.1.1, x.1.2, x.2]) (fun f => ((f 0, f 1), f 2))
      (fun x hx => by simpa [J] using hx) (fun f hf => (mem_filter.1 hf).2)
      (fun x _ => by simp) (fun f _ => by ext i; fin_cases i <;> simp)
  obtain ⟨a, ha, h⟩ := h₀ n hn J (by rw [← hJ]; exact not_lt.1 hcon)
  exact hfree (containsAugmentation_of_box hF hS ha fun i j k =>
    by simpa using (mem_filter.1 (h ![i, j, k])).2)

/-! ### The upper bound -/

/-- The counting inequality with `T = C(n, r-2) δ n³`, divided by `C(n, r)²`. The result is
quadratic in the density `e / C(n, r)`. For a fixed `r` the factors `n / (n + (1 - r))` and
`n / (n + (2 - r))` tend to one as `n → ∞`. -/
lemma density_inequality {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) {e δ : ℝ}
    (h : 2 * (r * e) ^ 2 ≤
      n.choose (r - 1) * (2 * n * e + n.choose (r - 2) * (δ * n ^ 3))) :
    2 * r ^ 2 * (e / n.choose r) ^ 2 ≤ 2 * r * (n / (n + (1 - r))) * (e / n.choose r) +
      r ^ 2 * (r - 1) * δ * (n / (n + (1 - r))) ^ 2 * (n / (n + (2 - r))) := by
  have hQ : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hx : (0 : ℝ) < n + (1 - r) := by linarith
  have hy : (0 : ℝ) < n + (2 - r) := by linarith
  have hA : (n.choose (r - 1) : ℝ) = n.choose r * r / (n + (1 - r)) := by
    have := Nat.choose_succ_right_eq n (r - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at this
    have h' : (n.choose r : ℝ) * r = n.choose (r - 1) * ((n - (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h'
    rw [eq_div_iff hx.ne', h']
    push_cast; ring
  have hB : (n.choose (r - 2) : ℝ) = n.choose (r - 1) * (r - 1) / (n + (2 - r)) := by
    have := Nat.choose_succ_right_eq n (r - 2)
    rw [(by omega : r - 2 + 1 = r - 1)] at this
    have h' : (n.choose (r - 1) : ℝ) * ((r - 1 : ℕ) : ℝ) =
        n.choose (r - 2) * ((n - (r - 2) : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h'
    push_cast at h'
    rw [eq_div_iff hy.ne', h']
    ring
  rw [hB, hA] at h
  refine le_of_mul_le_mul_right ?_ (pow_pos hQ 2)
  calc _ = 2 * (r * e) ^ 2 := by field_simp
    _ ≤ _ := h
    _ = _ := by field_simp

/-- Either `ex r H n = 0`, or some `H`-free `r`-uniform hypergraph on `n` vertices has `ex r H n`
edges. If there is no `H`-free hypergraph on `n` vertices, `ex r H n` is zero by definition. -/
lemma exists_extremal {V : Type*} (r n : ℕ) (H : Finset (Finset V)) :
    ex r H n = 0 ∨ ∃ Hs : Finset (Finset (Fin n)), IsFree r H Hs ∧ Hs.card = ex r H n := by
  classical
  unfold ex
  rcases (univ.filter fun Hs : Finset (Finset (Fin n)) => IsFree r H Hs).eq_empty_or_nonempty
    with h | h
  · left; rw [h]; rfl
  · right
    obtain ⟨Hs, hHs, h'⟩ := exists_mem_eq_sup _ h card
    exact ⟨Hs, (mem_filter.1 hHs).2, h'.symm⟩

/-- **Upper bound (Section 6).** If `F` is a finite 3-colorable graph and `r ≥ 2`, then
`π(F^{(r)}) ≤ 1 / r`. -/
theorem augmented_density_upper {W : Type*} [Fintype W] (F : SimpleGraph W) (hF : F.Colorable 3)
    (r : ℕ) (hr : 2 ≤ r) : turanDensity r (augmentation F r) ≤ 1 / (r : ℝ) := by
  have hlim := TuranGrowingFacets.tendsto_turanDensity r (augmentation F r)
  set p := turanDensity r (augmentation F r)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (0 : ℝ) < r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  -- let `n` tend to infinity for a fixed `δ`
  have key : ∀ δ : ℝ, 0 < δ → 2 * r ^ 2 * p ^ 2 ≤ 2 * r * p + r ^ 2 * (r - 1) * δ := by
    intro δ hδ
    obtain ⟨n₀, h₀⟩ := card_linkTriangles_lt hF hδ
    have ha := tendsto_natCast_div_add_atTop (1 - r : ℝ)
    have hb := tendsto_natCast_div_add_atTop (2 - r : ℝ)
    have hR := (((ha.const_mul (2 * r : ℝ)).mul hlim).add
      (((ha.pow 2).const_mul (r ^ 2 * (r - 1) * δ : ℝ)).mul hb))
    have hle := le_of_tendsto_of_tendsto ((hlim.pow 2).const_mul (2 * r ^ 2 : ℝ)) hR ?_
    · simpa using hle
    filter_upwards [Filter.eventually_ge_atTop n₀, Filter.eventually_ge_atTop r] with n hn hrn
    refine density_inequality hr hrn ?_
    rcases exists_extremal r n (augmentation F r) with h | ⟨Hs, hfree, hcard⟩
    · rw [h]
      calc 2 * ((r : ℝ) * ((0 : ℕ) : ℝ)) ^ 2 = 0 := by simp
        _ ≤ _ := by positivity
    · rw [← hcard]
      have hHs : ∀ E ∈ Hs, E.card = r := fun E hE => hfree.1 hE
      have h1 : 2 * ((r : ℝ) * Hs.card) ^ 2 ≤ n.choose (r - 1) * (2 * n * Hs.card +
          ∑ S ∈ powersetCard (r - 2) (univ : Finset (Fin n)), ((linkTriangles Hs S).card : ℝ)) := by
        exact_mod_cast counting_inequality hr hrn hHs
      refine h1.trans ?_
      gcongr
      refine (sum_le_card_nsmul _ _ (δ * n ^ 3) fun S hS => (h₀ n hn r Hs
        (fun h => hfree.2 (contains_augmentation_iff.2 h)) S (mem_powersetCard.1 hS).2).le).trans ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- a small `δ` excludes `r p > 1`
  by_contra hcon
  rw [not_le, div_lt_iff₀ hr0] at hcon
  have hp : 0 < p * r * (p * r - 1) := mul_pos (by linarith) (by linarith)
  have hc : (0 : ℝ) < r ^ 2 * (r - 1) := mul_pos (pow_pos hr0 2) hr1
  have h := key (p * r * (p * r - 1) / (r ^ 2 * (r - 1))) (div_pos hp hc)
  rw [mul_div_cancel₀ _ hc.ne'] at h
  linarith

end TuranAugmentedPentagonDensity

open Prove2MeAugmentedUpper

namespace AugBridge

lemma containsCopy_iff {n m r : ℕ} {F : SimpleGraph (Fin m)} {H : Finset (Finset (Fin n))} :
    containsCopy r F H ↔ TuranAugmentedPentagon.ContainsAugmentation H r F := by
  classical
  constructor
  · rintro ⟨S, hScard, f, hfS, hIns⟩
    let eS : S ≃ Fin (r - 2) := S.equivFinOfCardEq hScard
    let φ : Fin m ⊕ Fin (r - 2) → Fin n :=
      Sum.elim (fun i => f i) (fun s => ((eS.symm s : S) : Fin n))
    have hinj : Function.Injective φ := by
      intro x y hxy
      cases x with
      | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (f.injective hxy)
          | inr s =>
              have hfi : f i = ((eS.symm s : S) : Fin n) := by simpa [φ] using hxy
              exact absurd (hfi ▸ (eS.symm s).2) (hfS i)
      | inr s =>
          cases y with
          | inl j =>
              have hfj : f j = ((eS.symm s : S) : Fin n) := by simpa [φ] using hxy.symm
              exact absurd (hfj ▸ (eS.symm s).2) (hfS j)
          | inr t =>
              exact congrArg Sum.inr (eS.symm.injective (Subtype.ext hxy))
    have himg : (Finset.univ.image (fun s : Fin (r - 2) => φ (Sum.inr s))) = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
        exact (eS.symm s).2
      · intro hx
        refine Finset.mem_image.mpr ⟨eS ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
        simp [φ]
    refine ⟨φ, hinj, fun i j hF => ?_⟩
    have := hIns i j hF
    rw [himg]
    simpa [φ] using this
  · rintro ⟨φ, hinj, hIns⟩
    classical
    let S : Finset (Fin n) := Finset.univ.image (fun s : Fin (r - 2) => φ (Sum.inr s))
    have hScard : S.card = r - 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr_injective (hinj h))]
      simp
    let f : Fin m ↪ Fin n := ⟨fun i => φ (Sum.inl i), fun a b h => Sum.inl_injective (hinj h)⟩
    refine ⟨S, hScard, f, ?_, ?_⟩
    · intro i hiS
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hiS
      have hfi : (f i : Fin n) = φ (Sum.inl i) := rfl
      have : Sum.inl i = Sum.inr s := hinj (by rw [← hfi, hs])
      exact Sum.inl_ne_inr this
    · intro i j hF
      have := hIns i j hF
      dsimp only [S, f]
      exact this

end AugBridge

theorem solution (r m : ℕ) (hr : 2 ≤ r) (F : SimpleGraph (Fin m))
    (h3 : F.Colorable 3) (h2 : ¬ F.Colorable 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : Finset (Finset (Fin n)),
      (∀ U ∈ H, U.card = r) → ¬ containsCopy r F H →
      (H.card : ℝ) ≤ (1 / (r : ℝ) + ε) * (n.choose r : ℝ) := by
  classical
  let A := TuranAugmentedPentagonDensity.augmentation F r
  have hle : TuranGrowingFacets.turanDensity r A ≤ 1 / (r : ℝ) :=
    TuranAugmentedPentagonDensity.augmented_density_upper F h3 r hr
  have hconv := TuranGrowingFacets.tendsto_turanDensity r A
  have hlt : TuranGrowingFacets.turanDensity r A < 1 / (r : ℝ) + ε := by linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (TuranGrowingFacets.ex r A n : ℝ) / (n.choose r : ℝ) < 1 / (r : ℝ) + ε :=
    hconv.eventually (Iio_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  refine ⟨max N0 r, ?_⟩
  intro n hn H hHcard hHfree
  have hN : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hrn : r ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hratio : (TuranGrowingFacets.ex r A n : ℝ) / (n.choose r : ℝ) ≤
      1 / (r : ℝ) + ε := le_of_lt (hN0 n hN)
  have hex_le : (TuranGrowingFacets.ex r A n : ℝ) ≤
      (1 / (r : ℝ) + ε) * (n.choose r : ℝ) := by
    have := (div_le_iff₀ hpos).mp hratio
    simpa [mul_comm] using this
  have hIsFree : TuranGrowingFacets.IsFree r A H := by
    refine ⟨?_, ?_⟩
    · intro U hU
      exact hHcard U hU
    · intro hcont
      apply hHfree
      rw [AugBridge.containsCopy_iff]
      exact (TuranAugmentedPentagonDensity.contains_augmentation_iff).mp hcont
  have hHle : H.card ≤ TuranGrowingFacets.ex r A n := TuranGrowingFacets.card_le_ex hIsFree
  have hHleR : (H.card : ℝ) ≤ (TuranGrowingFacets.ex r A n : ℝ) := by exact_mod_cast hHle
  exact hHleR.trans hex_le

