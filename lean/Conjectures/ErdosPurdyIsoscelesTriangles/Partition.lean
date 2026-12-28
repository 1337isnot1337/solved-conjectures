import Conjectures.ErdosPurdyIsoscelesTriangles.Defs

/-!
# A partition into regular parts

A finite set can be split, up to a small remainder, into boundedly many parts on each of which
every function of a fixed finite-dimensional space vanishes identically or on a small fraction.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {α V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (ev : V →ₗ[ℝ] (α → ℝ))

/-- The functions of the space vanishing on `T`. -/
def ann (T : Finset α) : Submodule ℝ V where
  carrier := {f | ∀ x ∈ T, ev f x = 0}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

/-- Every function of the space vanishes on all of `T` or on at most an `ε` fraction of it. -/
def Reg (ε : ℝ) (T : Finset α) : Prop :=
  ∀ f : V, (∀ x ∈ T, ev f x = 0) ∨ (#{x ∈ T | ev f x = 0} : ℝ) ≤ ε * #T

theorem exists_partition_aux {ε : ℝ} (h0 : 0 < ε) (k : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ S : Finset α,
      Module.finrank ℝ V ≤ Module.finrank ℝ (ann ev S) + k →
      ∃ Q : Finset (Finset α), (∀ X ∈ Q, X ⊆ S ∧ X.Nonempty ∧ Reg ev ε X ∧ γ * #S ≤ #X) ∧
        (Q : Set (Finset α)).PairwiseDisjoint id ∧
        (#S : ℝ) ≤ ∑ X ∈ Q, (#X : ℝ) + k * ε * #S := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun S hS => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    · refine ⟨{S}, ?_, by simp, by simp⟩
      have htop : ann ev S = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by simpa using hS))
      intro X hX
      rw [mem_singleton.1 hX]
      refine ⟨Subset.rfl, hne, fun f => Or.inl ?_, by simp⟩
      have : f ∈ ann ev S := by rw [htop]; trivial
      exact this
  | succ k ih =>
    obtain ⟨γ, hγ, ih⟩ := ih
    refine ⟨min ε (γ * ε ^ 2), lt_min h0 (by positivity), fun S hS => ?_⟩
    set γ' := min ε (γ * ε ^ 2)
    have key : ∀ n : ℕ, ∀ T : Finset α, #T = n → T ⊆ S →
        ∃ Q : Finset (Finset α), (∀ X ∈ Q, X ⊆ T ∧ X.Nonempty ∧ Reg ev ε X ∧ γ' * #S ≤ #X) ∧
        (Q : Set (Finset α)).PairwiseDisjoint id ∧
        (#T : ℝ) ≤ ∑ X ∈ Q, (#X : ℝ) + ε * #S + k * ε * #T := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro T hTn hTS
        by_cases hsmall : (#T : ℝ) ≤ ε * #S
        · refine ⟨∅, by simp, by simp, ?_⟩
          have : 0 ≤ (k : ℝ) * ε * #T := by positivity
          simp only [sum_empty]; linarith
        push Not at hsmall
        have hTpos : (0 : ℝ) < #T := lt_of_le_of_lt (by positivity) hsmall
        have hTne : T.Nonempty := by
          rw [← Finset.card_pos]; exact_mod_cast hTpos
        by_cases hreg : Reg ev ε T
        · refine ⟨{T}, ?_, by simp, ?_⟩
          · intro X hX
            rw [mem_singleton.1 hX]
            refine ⟨Subset.rfl, hTne, hreg, ?_⟩
            exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hsmall.le
          · have : 0 ≤ (k : ℝ) * ε * #T := by positivity
            have : 0 ≤ ε * (#S : ℝ) := by positivity
            simp only [sum_singleton]; linarith
        · unfold Reg at hreg
          push Not at hreg
          obtain ⟨f, ⟨x0, hx0, hfx0⟩, hf⟩ := hreg
          set Z := {x ∈ T | ev f x = 0} with hZ
          have hZT : Z ⊆ T := filter_subset _ _
          have hlt : ann ev T < ann ev Z := by
            refine lt_of_le_of_ne (fun g hg x hx => hg x (hZT hx)) fun he => ?_
            have : f ∈ ann ev Z := fun x hx => (mem_filter.1 hx).2
            rw [← he] at this
            exact hfx0 (this x0 hx0)
          have hle : ann ev S ≤ ann ev T := fun g hg x hx => hg x (hTS hx)
          have hr := Submodule.finrank_lt_finrank_of_lt hlt
          have hr' := Submodule.finrank_mono hle
          obtain ⟨Q1, hQ1, hd1, hs1⟩ := ih Z (by omega)
          have hZpos : 0 < #Z := by
            have : (0 : ℝ) < #Z := lt_of_le_of_lt (by positivity) hf
            exact_mod_cast this
          have hcard : #(T \ Z) + #Z = #T := card_sdiff_add_card_eq_card hZT
          obtain ⟨Q2, hQ2, hd2, hs2⟩ := ihn #(T \ Z) (by omega) (T \ Z) rfl
            (sdiff_subset.trans hTS)
          have hcross : ∀ X ∈ Q1, ∀ Y ∈ Q2, Disjoint X Y := fun X hX Y hY =>
            (disjoint_sdiff.mono_right (hQ2 Y hY).1).mono_left (hQ1 X hX).1
          have hdisj : Disjoint Q1 Q2 := by
            rw [Finset.disjoint_left]
            intro X hX hX'
            have := hcross X hX X hX'
            rw [disjoint_self] at this
            exact (hQ1 X hX).2.1.ne_empty this
          refine ⟨Q1 ∪ Q2, ?_, ?_, ?_⟩
          · intro X hX
            rcases mem_union.1 hX with hX | hX
            · obtain ⟨a1, a2, a3, a4⟩ := hQ1 X hX
              refine ⟨a1.trans hZT, a2, a3, le_trans ?_ a4⟩
              calc γ' * #S ≤ γ * ε ^ 2 * #S :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
                _ = γ * (ε * (ε * #S)) := by ring
                _ ≤ γ * #Z := by
                    refine mul_le_mul_of_nonneg_left ?_ hγ.le
                    exact (mul_le_mul_of_nonneg_left hsmall.le h0.le).trans hf.le
            · obtain ⟨a1, a2, a3, a4⟩ := hQ2 X hX
              exact ⟨a1.trans sdiff_subset, a2, a3, a4⟩
          · intro X hX Y hY hXY
            rcases mem_union.1 hX with hX | hX <;> rcases mem_union.1 hY with hY | hY
            · exact hd1 hX hY hXY
            · exact hcross X hX Y hY
            · exact (hcross Y hY X hX).symm
            · exact hd2 hX hY hXY
          · rw [sum_union hdisj]
            have hc : (#(T \ Z) : ℝ) + #Z = #T := by exact_mod_cast hcard
            rw [← hc]
            nlinarith
    obtain ⟨Q, h1, h2, h3⟩ := key _ S rfl Subset.rfl
    refine ⟨Q, h1, h2, h3.trans (le_of_eq ?_)⟩
    push_cast; ring

theorem exists_partition {ε : ℝ} (h0 : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ S : Finset α,
      ∃ Q : Finset (Finset α), (∀ X ∈ Q, X ⊆ S ∧ X.Nonempty ∧ Reg ev ε X ∧ γ * #S ≤ #X) ∧
        (Q : Set (Finset α)).PairwiseDisjoint id ∧
        (#S : ℝ) ≤ ∑ X ∈ Q, (#X : ℝ) + Module.finrank ℝ V * ε * #S := by
  obtain ⟨γ, hγ, h⟩ := exists_partition_aux ev h0 (Module.finrank ℝ V)
  exact ⟨γ, hγ, fun S => h S (by omega)⟩

end ErdosPurdyIsoscelesTriangles
