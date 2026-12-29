import Conjectures.CodegreeRigidity.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ranks of families of vectors

`vr v E` is the rank of the vectors `v e` with `e ∈ E`.  This is the rank function of a linear
matroid.  `vr_generic` says that the rank of a family with polynomial entries is largest at
generic points.
-/

open Finset Module Submodule

namespace RandomGraphRigidity

set_option linter.unusedSectionVars false

variable {ι W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- The rank of the vectors with index in `E`. -/
noncomputable def vr (v : ι → W) (E : Set ι) : ℕ := finrank ℝ (span ℝ (v '' E))

theorem vr_mono (v : ι → W) {E F : Set ι} (h : E ⊆ F) : vr v E ≤ vr v F :=
  Submodule.finrank_mono (span_mono (Set.image_mono h))

theorem vr_le_finrank (v : ι → W) (E : Set ι) : vr v E ≤ finrank ℝ W := Submodule.finrank_le _

theorem vr_submod (v : ι → W) (E F : Set ι) :
    vr v (E ∪ F) + vr v (E ∩ F) ≤ vr v E + vr v F := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (span ℝ (v '' E)) (span ℝ (v '' F))
  have h2 : vr v (E ∩ F) ≤ finrank ℝ ↥(span ℝ (v '' E) ⊓ span ℝ (v '' F)) :=
    Submodule.finrank_mono (le_inf (span_mono (Set.image_mono Set.inter_subset_left))
      (span_mono (Set.image_mono Set.inter_subset_right)))
  unfold vr at *
  rw [Set.image_union, span_union]
  omega

/-- The gain from adding `X` decreases with the set. -/
theorem vr_gain (v : ι → W) {E F : Set ι} (h : E ⊆ F) (X : Set ι) :
    vr v (F ∪ X) + vr v E ≤ vr v (E ∪ X) + vr v F := by
  have h1 := vr_submod v (E ∪ X) F
  have h2 : E ∪ X ∪ F = F ∪ X := by
    ext e; constructor
    · rintro ((h' | h') | h')
      exacts [.inl (h h'), .inr h', .inl h']
    · rintro (h' | h')
      exacts [.inr h', .inl (.inr h')]
  have h3 : vr v E ≤ vr v ((E ∪ X) ∩ F) := vr_mono v fun e he => ⟨.inl he, h he⟩
  rw [h2] at h1
  omega

theorem vr_union_card (v : ι → W) (E : Set ι) (Q : Finset ι) :
    vr v (E ∪ Q) ≤ vr v E + #Q := by
  classical
  have h1 : finrank ℝ (span ℝ (v '' (Q : Set ι))) ≤ #Q := by
    have := finrank_span_finset_le_card (R := ℝ) (Q.image v)
    rw [Finset.coe_image] at this
    exact this.trans Finset.card_image_le
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (span ℝ (v '' E))
    (span ℝ (v '' (Q : Set ι)))
  unfold vr
  rw [Set.image_union, span_union]
  omega

theorem vr_empty (v : ι → W) : vr v ∅ = 0 := by
  rw [vr, Set.image_empty, span_empty, finrank_bot]

theorem vr_card_le (v : ι → W) (Q : Finset ι) : vr v (Q : Set ι) ≤ #Q := by
  have h := vr_union_card v ∅ Q
  rwa [Set.empty_union, vr_empty, zero_add] at h

theorem vr_insert_of_mem {v : ι → W} {E : Set ι} {e : ι} (h : v e ∈ span ℝ (v '' E)) :
    vr v (insert e E) = vr v E := by
  unfold vr
  rw [Set.image_insert_eq, span_insert_eq_span h]

theorem vr_insert_of_notMem {v : ι → W} {E : Set ι} {e : ι} (h : v e ∉ span ℝ (v '' E)) :
    vr v (insert e E) = vr v E + 1 := by
  have h1 : span ℝ (v '' E) < span ℝ (v '' insert e E) :=
    lt_of_le_of_ne (span_mono (Set.image_mono (Set.subset_insert _ _)))
      fun h' => h (h' ▸ subset_span ⟨e, Set.mem_insert _ _, rfl⟩)
  have h2 := Submodule.finrank_lt_finrank_of_lt h1
  have h3 := vr_union_card v E {e}
  have h4 : E ∪ (({e} : Finset ι) : Set ι) = insert e E := by simp
  rw [h4, card_singleton] at h3
  unfold vr at *
  omega

theorem mem_span_iff_vr (v : ι → W) (E : Set ι) (e : ι) :
    v e ∈ span ℝ (v '' E) ↔ vr v (insert e E) = vr v E :=
  ⟨vr_insert_of_mem, fun h => by
    by_contra hc
    rw [vr_insert_of_notMem hc] at h
    omega⟩

theorem vr_closure (v : ι → W) (E : Set ι) : vr v {e | v e ∈ span ℝ (v '' E)} = vr v E := by
  have h : span ℝ (v '' {e | v e ∈ span ℝ (v '' E)}) = span ℝ (v '' E) := by
    refine le_antisymm (span_le.2 ?_)
      (span_mono (Set.image_mono fun e he => subset_span ⟨e, he, rfl⟩))
    rintro _ ⟨e, he, rfl⟩
    exact he
  rw [vr, h]; rfl

/-- Elements that are not spanned by the other elements of `F` are independent. -/
theorem card_le_vr_of_coloops (v : ι → W) (F : Set ι) (C : Finset ι) (hC : (C : Set ι) ⊆ F)
    (h : ∀ e ∈ C, v e ∉ span ℝ (v '' (F \ {e}))) : #C ≤ vr v F := by
  classical
  have key : ∀ D : Finset ι, D ⊆ C → #D ≤ vr v (D : Set ι) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert e D he ih =>
      intro hD
      have h1 := ih fun x hx => hD (mem_insert_of_mem hx)
      have h2 : v e ∉ span ℝ (v '' (D : Set ι)) := fun hc =>
        h e (hD (mem_insert_self _ _)) (span_mono (Set.image_mono (fun x hx =>
          ⟨hC (hD (mem_insert_of_mem hx)), fun hxe => he (hxe ▸ hx)⟩ :
            (D : Set ι) ⊆ F \ {e})) hc)
      rw [card_insert_of_notMem he, coe_insert, vr_insert_of_notMem h2]
      omega
  exact (key C subset_rfl).trans (vr_mono v hC)

/-- The rank of a direct sum of blocks. -/
theorem sum_vr_le {κ ι' W' : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup W'] [Module ℝ W']
    [FiniteDimensional ℝ W'] (v : ι → W) (v' : κ → ι' → W') (j : κ → ι' → ι) (L : κ → W →ₗ[ℝ] W')
    (hL : ∀ x y e, L x (v (j y e)) = if x = y then v' x e else 0) (E : Set ι) :
    ∑ x, vr (v' x) (j x ⁻¹' E) ≤ vr v E := by
  let Λ : W →ₗ[ℝ] (κ → W') := LinearMap.pi L
  let S : κ → Submodule ℝ W' := fun x => span ℝ (v' x '' (j x ⁻¹' E))
  have h1 : ∀ x, ∀ w ∈ S x, Pi.single x w ∈ (span ℝ (v '' E)).map Λ := by
    intro x w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy
      refine ⟨v (j x e), subset_span ⟨_, he, rfl⟩, ?_⟩
      ext z
      simp only [Λ, LinearMap.pi_apply, hL, Pi.single_apply]
      split_ifs with h
      · rw [h]
      · rfl
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Pi.single_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Pi.single_smul]; exact Submodule.smul_mem _ _ ha
  let Φ : ((x : κ) → S x) →ₗ[ℝ] (κ → W') :=
    LinearMap.pi fun x => (S x).subtype ∘ₗ LinearMap.proj x
  have h2 : ∀ w, Φ w ∈ (span ℝ (v '' E)).map Λ := by
    intro w
    have : Φ w = ∑ x, Pi.single x ((w x : W')) := by
      ext z
      simp [Φ, Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun x _ => h1 x _ (w x).2
  have h3 : Function.Injective (Φ.codRestrict _ h2) := by
    intro a b hab
    have : Φ a = Φ b := congrArg Subtype.val hab
    funext x
    exact Subtype.ext (congrFun this x)
  have h4 := LinearMap.finrank_le_finrank_of_injective h3
  rw [Module.finrank_pi_fintype] at h4
  exact h4.trans (Submodule.finrank_map_le _ _)

/-- An independent subset of full rank. -/
theorem exists_basis_finset (v : ι → W) (E : Finset ι) :
    ∃ Q ⊆ E, #Q = vr v (Q : Set ι) ∧ vr v (Q : Set ι) = vr v (E : Set ι) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by rw [coe_empty, vr_empty, card_empty], rfl⟩
  | insert e E he ih =>
    obtain ⟨Q, hQ, h1, h2⟩ := ih
    by_cases h : v e ∈ span ℝ (v '' (E : Set ι))
    · exact ⟨Q, hQ.trans (subset_insert _ _), h1, by rw [h2, coe_insert, vr_insert_of_mem h]⟩
    · have h' : v e ∉ span ℝ (v '' (Q : Set ι)) := fun hc =>
        h (span_mono (Set.image_mono (coe_subset.2 hQ)) hc)
      refine ⟨insert e Q, insert_subset_insert _ hQ, ?_, ?_⟩
      · rw [card_insert_of_notMem fun hc => he (hQ hc), coe_insert, vr_insert_of_notMem h', h1]
      · rw [coe_insert, coe_insert, vr_insert_of_notMem h, vr_insert_of_notMem h', h2]

theorem vr_eq_card_iff (v : ι → W) (E : Finset ι) :
    vr v (E : Set ι) = #E ↔ LinearIndependent ℝ fun e : E => v e := by
  have : v '' (E : Set ι) = Set.range fun e : E => v e := by
    ext w; simp
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, vr, this, Set.finrank, eq_comm]

/-- The rank is largest at generic points. -/
theorem vr_generic {σ κ : Type*} [Fintype κ] (F : ι → κ → MvPolynomial σ ℚ) (q : σ → ℝ)
    {p : σ → ℝ} (hp : AlgebraicIndependent ℚ p) (E : Finset ι) :
    vr (fun i k => MvPolynomial.aeval q (F i k)) (E : Set ι) ≤
      vr (fun i k => MvPolynomial.aeval p (F i k)) (E : Set ι) := by
  obtain ⟨Q, hQ, h1, h2⟩ := exists_basis_finset (fun i k => MvPolynomial.aeval q (F i k)) E
  have h3 := (vr_eq_card_iff _ _).1 h1.symm
  have h4 := CodegreeRigidity.linearIndependent_generic (fun i : Q => F i) q p hp h3
  have h5 := (vr_eq_card_iff (fun i k => MvPolynomial.aeval p (F i k)) Q).2 h4
  rw [← h2, ← h1, ← h5]
  exact vr_mono _ (coe_subset.2 hQ)

end RandomGraphRigidity
