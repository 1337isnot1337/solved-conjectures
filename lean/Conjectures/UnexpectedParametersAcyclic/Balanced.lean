import Conjectures.UnexpectedParametersAcyclic.Algebra
import Conjectures.UnexpectedParametersAcyclic.CohenMacaulay

/-!
# Balanced complexes

The sums of the colour classes of a balanced complex, and general facts about dimensions.
-/

namespace UnexpectedParametersAcyclic

open Finset MvPolynomial HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
  {Δ : PreAbstractSimplicialComplex V}

/-! ### The dimension -/

omit [Fintype V] [DecidableEq V] in
theorem dim_eq {d : ℕ} (h : ∀ s ∈ Δ, #s ≤ d + 1) (h' : ∃ s ∈ Δ, #s = d + 1) : dim Δ = d := by
  refine le_antisymm (csSup_le ⟨d, h'⟩ ?_) (le_csSup ⟨d, ?_⟩ h')
  all_goals
    rintro n ⟨s, hs, hc⟩
    have := h s hs
    omega

omit [DecidableEq V] in
theorem dim_spec (hne : ∃ s, s ∈ Δ) : (∀ s ∈ Δ, #s ≤ dim Δ + 1) ∧ ∃ s ∈ Δ, #s = dim Δ + 1 := by
  have hb : BddAbove {d | ∃ s ∈ Δ, #s = d + 1} := ⟨Fintype.card V, by
    rintro n ⟨s, -, hc⟩; have := card_le_univ s; omega⟩
  have hc : ∀ s ∈ Δ, #s = #s - 1 + 1 := fun s hs => by
    have := card_pos.mpr (Δ.isRelLowerSet_faces hs).1; omega
  refine ⟨fun s hs => ?_, ?_⟩
  · have := le_csSup hb ⟨s, hs, hc s hs⟩
    rw [hc s hs]
    exact Nat.succ_le_succ this
  · obtain ⟨s, hs⟩ := hne
    exact Nat.sSup_mem (s := {d | ∃ s ∈ Δ, #s = d + 1}) ⟨_, s, hs, hc s hs⟩ hb

/-- An acyclic complex has a nonempty face. -/
theorem Acyclic.nonempty (h : Acyclic K Δ) : ∃ s, s ∈ Δ := by
  obtain ⟨ε, hε⟩ : ∃ ε : V → Finset V → K, Inc ε :=
    ⟨_, inc_orderSign (LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective)⟩
  by_contra hne
  push Not at hne
  obtain ⟨g, hg, hgf⟩ := (acyclic_iff hε Δ).mp h 0 (Pi.single ∅ 1) (fun s hs => by
    by_cases h' : s = ∅
    · subst h'; exact ⟨.inl rfl, rfl⟩
    · simp [h'] at hs) (by
    funext s
    rw [boundary_apply]
    exact sum_eq_zero fun v _ => by simp)
  have h0 : g = 0 := by
    funext s
    by_contra h'
    obtain ⟨h1, h2⟩ := hg s h'
    rcases h1 with rfl | h1
    · simp at h2
    · exact hne s h1
  have := congrFun hgf ∅
  simp [h0] at this

/-! ### Colour classes -/

/-- Every two adjacent vertices have different colours. -/
def IsColouring (Δ : PreAbstractSimplicialComplex V) {d : ℕ} (κ : V → Fin (d + 1)) : Prop :=
  ∀ u v, u ≠ v → {u, v} ∈ Δ → κ u ≠ κ v

/-- The sum of the vertices of colour `c`. -/
noncomputable def classSum (K : Type*) [Field K] {d : ℕ} (κ : V → Fin (d + 1)) (c : Fin (d + 1)) :
    MvPolynomial V K := ∑ v with κ v = c, X v

omit [Fintype V] in
/-- The product of two vertices that are not adjacent is zero in the face ring. -/
theorem X_mul_X_mem {u v : V} (huv : u ≠ v) (h : {u, v} ∉ Δ) :
    (X u * X v : MvPolynomial V K) ∈ stanleyReisnerIdeal K Δ := by
  refine Ideal.subset_span ⟨{u, v}, fun h' => ?_, by rw [xσ, prod_pair huv]⟩
  exact h (h'.resolve_left (insert_ne_empty _ _))

omit [Fintype V] in
/-- In the face ring `x ^ 2 = x θ` if `θ` is a sum of vertices that contains `x` and no neighbour
of `x`. -/
theorem X_sq_sub_mem {v : V} {S : Finset V} (hv : v ∈ S) (hS : ∀ u ∈ S, u ≠ v → {v, u} ∉ Δ) :
    (X v ^ 2 - X v * ∑ u ∈ S, X u : MvPolynomial V K) ∈ stanleyReisnerIdeal K Δ := by
  have : (X v ^ 2 - X v * ∑ u ∈ S, X u : MvPolynomial V K) =
      - ∑ u ∈ S.erase v, X v * X u := by
    rw [← add_sum_erase _ _ hv, mul_add, mul_sum]; ring
  rw [this, neg_mem_iff]
  exact Ideal.sum_mem _ fun u hu =>
    X_mul_X_mem (ne_of_mem_erase hu).symm (hS u (mem_of_mem_erase hu) (ne_of_mem_erase hu))

omit [DecidableEq V] in
theorem sum_classSum {d : ℕ} (κ : V → Fin (d + 1)) : ∑ c, classSum K κ c = sumX V K :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

omit [DecidableEq V] in
theorem classSum_isHomogeneous {d : ℕ} (κ : V → Fin (d + 1)) (c : Fin (d + 1)) :
    (classSum K κ c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun v _ => isHomogeneous_X K v

omit [Fintype V] [DecidableEq V] in
theorem le_parameterIdeal {d : ℕ} (θ : Fin (d + 1) → MvPolynomial V K) :
    stanleyReisnerIdeal K Δ ≤ parameterIdeal Δ θ := le_sup_left

omit [Fintype V] [DecidableEq V] in
theorem mem_parameterIdeal {d : ℕ} (θ : Fin (d + 1) → MvPolynomial V K) (i : Fin (d + 1)) :
    θ i ∈ parameterIdeal Δ θ := Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)

/-- **Lemma 4.** Let `Δ` be a balanced complex and `s = deg h_Δ`. If `f_{s-1} ≤ f_{s-2}`, then the
sums of the colour classes are a 2-unexpected system of parameters of total degree `s`. The intended
case is `dim Δ = d`. The Cohen–Macaulay property is not needed. -/
theorem isUnexpected_classSum (K : Type*) [Field K] {d : ℕ} {κ : V → Fin (d + 1)}
    (hκ : IsColouring Δ κ) {s : ℕ} (hs : (hPolynomial Δ d).natDegree = s)
    (h : faceCount Δ s ≤ if s = 0 then 0 else faceCount Δ (s - 1)) :
    IsUnexpected Δ d 2 s (fun _ => 1) (classSum K κ) := by
  have hpow : ∀ v, X v ^ 2 ∈ parameterIdeal Δ (classSum K κ) := fun v => by
    rw [← sub_add_cancel (X v ^ 2 : MvPolynomial V K) (X v * classSum K κ (κ v))]
    refine Ideal.add_mem _ (le_parameterIdeal _ (X_sq_sub_mem (by simp) fun u hu huv h' => ?_))
      (Ideal.mul_mem_left _ _ (mem_parameterIdeal _ _))
    exact hκ v u huv.symm h' (mem_filter.mp hu).2.symm
  refine ⟨fun i => ⟨classSum_isHomogeneous κ i, one_pos⟩, finite_quotient hpow, ?_, ?_, hpow, ?_⟩
  · simp [hs, add_comm]
  · rw [← sum_classSum κ]
    exact Ideal.sum_mem _ fun c _ => mem_parameterIdeal _ _
  · simpa only [powerDim_two] using h

end UnexpectedParametersAcyclic
