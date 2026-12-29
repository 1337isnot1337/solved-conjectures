import Conjectures.PolynomialRemovalThresholdsDense.Sampling
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Data.Sym.Card

/-!
# Random graphs by counting

A random graph on `Fin (m + 1)` is a function from the unordered pairs to a finite set `Ω`; a pair is
an edge if its value lies in a fixed set `A`. Counting functions gives a dense graph without a given
complete bipartite graph and without large independent sets.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

/-- The graph of the pairs with a value in `A`. -/
def valueGraph (A : Finset Ω) (ω : Sym2 V → Ω) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ω s(u, v) ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of functions with values in `A` at given different places. -/
theorem card_all_mem [Nonempty Ω] {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]
    [DecidableEq E] (g : ι → E) (hg : Function.Injective g) (A : Finset Ω) :
    ((univ.filter fun ω : E → Ω => ∀ i, ω (g i) ∈ A).card : ℝ) =
      ((A.card : ℝ) / Fintype.card Ω) ^ Fintype.card ι *
        (Fintype.card Ω : ℝ) ^ Fintype.card E := by
  have h1 := card_filter_comp (V := Ω) g hg fun y => ∀ i, y i ∈ A
  have h2 : (univ.filter fun y : ι → Ω => ∀ i, y i ∈ A).card = A.card ^ Fintype.card ι := by
    have h3 : (univ.filter fun y : ι → Ω => ∀ i, y i ∈ A) = Fintype.piFinset fun _ => A := by
      ext y
      simp [Fintype.mem_piFinset]
    rw [h3, Fintype.card_piFinset, prod_const, card_univ]
  have h3 : (univ.filter fun ω : E → Ω => ∀ i, ω (g i) ∈ A).card =
      A.card ^ Fintype.card ι * Fintype.card Ω ^ (Fintype.card E - Fintype.card ι) := by
    rw [← h2]
    exact h1
  have h4 := Fintype.card_le_of_injective g hg
  have h5 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [h3, div_pow]
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel h4]

variable [Nonempty Ω] (A : Finset Ω)

open Classical in
theorem card_contains_biclique (s t : ℕ) :
    ((univ.filter fun ω : Sym2 V → Ω =>
      completeBipartiteGraph (Fin s) (Fin t) ⊑ valueGraph A ω).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ (s + t) * ((A.card : ℝ) / Fintype.card Ω) ^ (s * t) *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
  have h1 : (univ.filter fun ω : Sym2 V → Ω =>
      completeBipartiteGraph (Fin s) (Fin t) ⊑ valueGraph A ω) ⊆
      (univ : Finset (Fin s ⊕ Fin t → V)).biUnion fun f => univ.filter fun ω : Sym2 V → Ω =>
        Function.Injective f ∧ ∀ x : Fin s × Fin t, ω s(f (.inl x.1), f (.inr x.2)) ∈ A := by
    intro ω hω
    obtain ⟨f⟩ := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨f, mem_univ _, mem_filter.2 ⟨mem_univ _, f.injective, fun x => ?_⟩⟩
    have h2 : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl x.1) (.inr x.2) := by simp
    exact (f.toHom.map_adj h2).2
  have h2 : ∀ f : Fin s ⊕ Fin t → V, ((univ.filter fun ω : Sym2 V → Ω =>
      Function.Injective f ∧ ∀ x : Fin s × Fin t,
        ω s(f (.inl x.1), f (.inr x.2)) ∈ A).card : ℝ) ≤
      ((A.card : ℝ) / Fintype.card Ω) ^ (s * t) * (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
    intro f
    by_cases hf : Function.Injective f
    · simp only [hf, true_and]
      rw [card_all_mem (fun x : Fin s × Fin t => s(f (.inl x.1), f (.inr x.2))) ?_ A]
      · simp
      · rintro ⟨i, j⟩ ⟨i', j'⟩ h
        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, -⟩
        · exact Prod.ext (Sum.inl_injective (hf h3)) (Sum.inr_injective (hf h4))
        · exact absurd (hf h3) (by simp)
    · simp only [hf, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ ((∑ f : Fin s ⊕ Fin t → V, (univ.filter fun ω : Sym2 V → Ω =>
        Function.Injective f ∧ ∀ x : Fin s × Fin t,
          ω s(f (.inl x.1), f (.inr x.2)) ∈ A).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)
    _ ≤ ∑ _f : Fin s ⊕ Fin t → V, _ := by
        push_cast
        exact sum_le_sum fun f _ => h2 f
    _ = _ := by simp [mul_assoc]

open Classical in
theorem card_independent (b : ℕ) :
    ((univ.filter fun ω : Sym2 V → Ω => ∃ f : Fin b → V, Function.Injective f ∧
      ∀ i j, ¬ (valueGraph A ω).Adj (f i) (f j)).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ b * (((Aᶜ).card : ℝ) / Fintype.card Ω) ^ (b.choose 2) *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
  have h1 : (univ.filter fun ω : Sym2 V → Ω => ∃ f : Fin b → V, Function.Injective f ∧
      ∀ i j, ¬ (valueGraph A ω).Adj (f i) (f j)) ⊆
      (univ : Finset (Fin b → V)).biUnion fun f => univ.filter fun ω : Sym2 V → Ω =>
        Function.Injective f ∧ ∀ e : {e : Sym2 (Fin b) // ¬ e.IsDiag}, ω (e.1.map f) ∈ Aᶜ := by
    intro ω hω
    obtain ⟨f, hf, h⟩ := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨f, mem_univ _, mem_filter.2 ⟨mem_univ _, hf, ?_⟩⟩
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      rw [Sym2.mk_isDiag_iff] at he
      exact mem_compl.2 fun h' => h i j ⟨fun h'' => he (hf h''), h'⟩
  have h2 : ∀ f : Fin b → V, ((univ.filter fun ω : Sym2 V → Ω =>
      Function.Injective f ∧ ∀ e : {e : Sym2 (Fin b) // ¬ e.IsDiag},
        ω (e.1.map f) ∈ Aᶜ).card : ℝ) ≤
      (((Aᶜ).card : ℝ) / Fintype.card Ω) ^ (b.choose 2) *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
    intro f
    by_cases hf : Function.Injective f
    · simp only [hf, true_and]
      rw [card_all_mem (fun e : {e : Sym2 (Fin b) // ¬ e.IsDiag} => e.1.map f) ?_ Aᶜ]
      · rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
      · exact fun e e' h => Subtype.ext (Sym2.map.injective hf h)
    · simp only [hf, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ ((∑ f : Fin b → V, (univ.filter fun ω : Sym2 V → Ω =>
        Function.Injective f ∧ ∀ e : {e : Sym2 (Fin b) // ¬ e.IsDiag},
          ω (e.1.map f) ∈ Aᶜ).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)
    _ ≤ ∑ _f : Fin b → V, _ := by
        push_cast
        exact sum_le_sum fun f _ => h2 f
    _ = _ := by simp [mul_assoc]

open Classical in
theorem card_low_degree {m : ℕ} {γ c : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hA : (γ + c) * Fintype.card Ω ≤ A.card) :
    ((univ.filter fun ω : Sym2 (Fin (m + 1)) → Ω => ∃ v,
      ((valueGraph A ω).degree v : ℝ) < γ * (m + 1)).card : ℝ) ≤
      (m + 1) * Real.exp (1 - c ^ 2 / 8 * m) *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 (Fin (m + 1))) := by
  have h1 : (univ.filter fun ω : Sym2 (Fin (m + 1)) → Ω => ∃ v,
      ((valueGraph A ω).degree v : ℝ) < γ * (m + 1)) ⊆
      univ.biUnion fun v : Fin (m + 1) => univ.filter fun ω : Sym2 (Fin (m + 1)) → Ω =>
        ((univ.filter fun i : Fin m => ω s(v, v.succAbove i) ∈ A).card : ℝ) < γ * (m + 1) := by
    intro ω hω
    obtain ⟨v, hv⟩ := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨v, mem_univ _, mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt ?_ hv⟩⟩
    rw [← card_neighborFinset_eq_degree]
    refine Nat.cast_le.2 (card_le_card_of_injOn v.succAbove (fun i hi => ?_)
      (Fin.succAbove_right_injective.injOn))
    rw [mem_coe, mem_neighborFinset]
    exact ⟨(Fin.succAbove_ne v i).symm, (mem_filter.1 hi).2⟩
  have h2 : ∀ v : Fin (m + 1), ((univ.filter fun ω : Sym2 (Fin (m + 1)) → Ω =>
        ((univ.filter fun i : Fin m => ω s(v, v.succAbove i) ∈ A).card : ℝ) < γ * (m + 1)).card : ℝ)
      ≤ Real.exp (1 - c ^ 2 / 8 * m) *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 (Fin (m + 1))) := by
    intro v
    have hg : Function.Injective fun i : Fin m => s(v, v.succAbove i) := fun i j h => by
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
      · exact Fin.succAbove_right_injective h
      · exact absurd h (Fin.succAbove_ne v j).symm
    have h3 := card_filter_comp (V := Ω) (fun i : Fin m => s(v, v.succAbove i)) hg
      fun y => ((univ.filter fun i => y i ∈ A).card : ℝ) < γ * (m + 1)
    have h4 := card_few_le A hγ hγ1 hc hc1 hA m
    have h5 := Fintype.card_le_of_injective _ hg
    rw [Fintype.card_fin] at h5 h3
    have h6 : (univ.filter fun ω : Sym2 (Fin (m + 1)) → Ω =>
        ((univ.filter fun i : Fin m => ω s(v, v.succAbove i) ∈ A).card : ℝ) < γ * (m + 1)).card =
        (univ.filter fun y : Fin m → Ω =>
          ((univ.filter fun i => y i ∈ A).card : ℝ) < γ * (m + 1)).card *
            Fintype.card Ω ^ (Fintype.card (Sym2 (Fin (m + 1))) - m) := h3
    rw [h6]
    push_cast
    calc _ ≤ (Fintype.card Ω : ℝ) ^ m * Real.exp (1 - c ^ 2 / 8 * m) *
          (Fintype.card Ω : ℝ) ^ (Fintype.card (Sym2 (Fin (m + 1))) - m) :=
          mul_le_mul_of_nonneg_right (by convert h4) (by positivity)
      _ = Real.exp (1 - c ^ 2 / 8 * m) * ((Fintype.card Ω : ℝ) ^ m *
          (Fintype.card Ω : ℝ) ^ (Fintype.card (Sym2 (Fin (m + 1))) - m)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' h5]
  calc _ ≤ ((∑ v : Fin (m + 1), (univ.filter fun ω : Sym2 (Fin (m + 1)) → Ω =>
        ((univ.filter fun i : Fin m => ω s(v, v.succAbove i) ∈ A).card : ℝ) <
          γ * (m + 1)).card : ℕ) : ℝ) := Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)
    _ ≤ ∑ _v : Fin (m + 1), _ := by
        push_cast
        exact sum_le_sum fun v _ => h2 v
    _ = _ := by simp [mul_assoc]

/-- If the three expectations are small, there is a dense graph without a complete bipartite graph
and without a large independent set. -/
theorem exists_random_graph {m s t b M a : ℕ} {γ c : ℝ} (haM : a < M) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hA : (γ + c) * M ≤ a)
    (h1 : ((m : ℝ) + 1) ^ (s + t) * ((a : ℝ) / M) ^ (s * t) ≤ 1 / 4)
    (h2 : ((m : ℝ) + 1) * Real.exp (1 - c ^ 2 / 8 * m) ≤ 1 / 4)
    (h3 : ((m : ℝ) + 1) ^ b * (1 - (a : ℝ) / M) ^ (b.choose 2) ≤ 1 / 4) :
    ∃ G : SimpleGraph (Fin (m + 1)), (completeBipartiteGraph (Fin s) (Fin t)).Free G ∧
      (∀ (_ : DecidableRel G.Adj) v, γ * (m + 1) ≤ G.degree v) ∧
      ∀ f : Fin b → Fin (m + 1), Function.Injective f → ∃ i j, G.Adj (f i) (f j) := by
  classical
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let A : Finset (Fin M) := univ.filter fun i => (i : ℕ) < a
  have hAc : A.card = a := by
    have : A = (range a).attachFin fun i hi => (mem_range.1 hi).trans haM := by
      ext i; simp [A]
    rw [this, card_attachFin, card_range]
  have hAc' : ((Aᶜ).card : ℝ) / Fintype.card (Fin M) = 1 - (a : ℝ) / M := by
    rw [card_compl, hAc, Fintype.card_fin, Nat.cast_sub haM.le, sub_div, div_self hM'.ne']
  have e1 := card_contains_biclique (V := Fin (m + 1)) A s t
  have e2 := card_low_degree (m := m) A hγ hγ1 hc hc1 (by rwa [hAc, Fintype.card_fin])
  have e3 := card_independent (V := Fin (m + 1)) A b
  rw [hAc'] at e3
  rw [hAc] at e1
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at e1 e2 e3
  set X : ℝ := (M : ℝ) ^ Fintype.card (Sym2 (Fin (m + 1))) with hX
  have hX0 : 0 < X := by positivity
  by_contra! hno
  have h4 : (univ : Finset (Sym2 (Fin (m + 1)) → Fin M)) ⊆
      ((univ.filter fun ω => completeBipartiteGraph (Fin s) (Fin t) ⊑ valueGraph A ω) ∪
        univ.filter fun ω => ∃ v, ((valueGraph A ω).degree v : ℝ) < γ * (m + 1)) ∪
        univ.filter fun ω => ∃ f : Fin b → Fin (m + 1), Function.Injective f ∧
          ∀ i j, ¬ (valueGraph A ω).Adj (f i) (f j) := by
    intro ω _
    by_contra hω
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_exists, not_lt, not_and,
      not_forall, not_not] at hω
    obtain ⟨f, hf, hf'⟩ := hno (valueGraph A ω) (not_nonempty_iff.1 hω.1.1) fun _ v => by convert hω.1.2 v
    obtain ⟨i, j, hij⟩ := hω.2 f hf
    exact hf' i j hij
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h5
  have h6 := Nat.cast_le (α := ℝ).2 h5
  push_cast at h6
  rw [← hX] at h6
  have g1 := mul_le_mul_of_nonneg_right h1 hX0.le
  have g2 := mul_le_mul_of_nonneg_right h2 hX0.le
  have g3 := mul_le_mul_of_nonneg_right h3 hX0.le
  linarith

end FoxWigdersonRemovalThresholds
