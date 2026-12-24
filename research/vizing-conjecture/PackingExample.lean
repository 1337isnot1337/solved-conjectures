import Saturation

/-!
# A family separating strict saturation from the neighborhood packing bound

For a clique with one pendant leaf per vertex we prove the exact value of
the fractional packing parameter of #2316 at the domination number.
-/

namespace VizingSaturation
open Finset FiscusGrid SimpleGraph

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The centers have second coordinate true. -/
def corona (I : Type*) : SimpleGraph (I × Bool) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = true ∧ v.2 = true)
  symm := by
    constructor
    rintro u v ⟨n,e|⟨p,q⟩⟩
    · exact ⟨n.symm,Or.inl e.symm⟩
    · exact ⟨n.symm,Or.inr ⟨q,p⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem corona_gamma : gamma (corona I) = Fintype.card I := by
  apply le_antisymm
  · let C := univ.image fun i : I => (i,true)
    have d : Dominates (corona I) C := by
      rintro ⟨i,b⟩
      refine ⟨(i,true),mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
      cases b
      · exact Or.inr ⟨by simp,Or.inl rfl⟩
      · exact Or.inl rfl
    exact (gamma_le d).trans (card_image_le.trans_eq card_univ)
  · obtain ⟨D,d,e⟩ := minimum (corona I)
    have sub : univ ⊆ D.image Prod.fst := by
      intro i _
      obtain ⟨u,hu,adj⟩ := d (i,false)
      refine mem_image.mpr ⟨u,hu,?_⟩
      rcases adj with rfl | ⟨_,r|⟨_,t⟩⟩
      · rfl
      · exact r
      · cases t
    rw [← e,← card_univ]
    exact (card_le_card sub).trans card_image_le

noncomputable def envelope {Y : Type*} [Fintype Y] (H : SimpleGraph Y) (S : Finset Y) :
    Finset Y := by
  classical
  exact univ.filter fun y => ∃ u ∈ S, u = y ∨ H.Adj u y

omit [DecidableEq I] in
theorem envelope_mem {Y : Type*} [Fintype Y] {H : SimpleGraph Y} {S : Finset Y} {y : Y} :
    y ∈ envelope H S ↔ ∃ u ∈ S, u = y ∨ H.Adj u y := by
  classical
  simp [envelope]

/-- Unit capacity on the centers gives a dual certificate. -/
theorem center_count (S : Finset (I × Bool)) :
    min (Fintype.card I) S.card ≤
    #{i : I | (i,true) ∈ envelope (corona I) S} := by
  by_cases c : ∃ u ∈ S, u.2 = true
  · obtain ⟨u,hu,t⟩ := c
    have all (i : I) : (i,true) ∈ envelope (corona I) S := by
      apply envelope_mem.mpr
      refine ⟨u,hu,?_⟩
      exact or_iff_not_imp_left.mpr fun ne => ⟨ne,Or.inr ⟨t,rfl⟩⟩
    simp [all]
  · push Not at c
    have inj : Set.InjOn Prod.fst (S : Set (I × Bool)) := by
      intro u hu v hv e
      exact Prod.ext e (by
        have cu := c u hu
        have cv := c v hv
        grind)
    have sub : S.image Prod.fst ⊆ univ.filter (fun i : I => (i,true) ∈ envelope (corona I) S) := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      refine mem_filter.mpr ⟨mem_univ _,envelope_mem.mpr ⟨u,hu,?_⟩⟩
      exact or_iff_not_imp_left.mpr fun ne => ⟨ne,Or.inl rfl⟩
    exact (min_le_right _ _).trans ((card_image_iff.mpr inj).symm.le.trans (card_le_card sub))

def feasible {Y : Type*} [Fintype Y] [DecidableEq Y] (H : SimpleGraph Y)
    (w : Finset Y → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ ∀ y, (∑ S, if y ∈ envelope H S then w S else 0) ≤ 1

noncomputable def score (w : Finset (I × Bool) → ℝ) :=
  ∑ S, w S * (min (Fintype.card I) S.card : ℕ)

/-- The empty block has zero cost and an empty envelope. Allowing it
in the finite sum leaves the optimum unchanged. -/
theorem packing_max :
    IsGreatest {r : ℝ | ∃ w, feasible (corona I) w ∧ score w = r} (Fintype.card I : ℝ) := by
  constructor
  · let w : Finset (I × Bool) → ℝ := fun S => if S = univ then 1 else 0
    refine ⟨w,⟨fun S => by unfold w; split <;> norm_num,?_⟩,?_⟩
    · intro y
      apply le_trans (b := ∑ S, w S)
      · apply sum_le_sum
        intro S _
        unfold w
        split_ifs <;> norm_num
      simp [w]
    · have le : Fintype.card I ≤ Fintype.card (I × Bool) := by
        simp [Fintype.card_prod]
        omega
      simp only [score,w,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
        card_univ,min_eq_left le]
  · rintro _ ⟨w,⟨p,b⟩,rfl⟩
    calc
      score w ≤ ∑ S, ∑ i : I, if (i,true) ∈ envelope (corona I) S then w S else 0 := by
        apply sum_le_sum
        intro S _
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast center_count S) (p S)
      _ ≤ _ := by
        rw [sum_comm]
        simpa using sum_le_sum (s := univ) (fun i _ => b (i,true))

theorem corona_strict {V X : Type*} [Fintype V] [Nonempty V] [Fintype X]
    [DecidableEq X] [DecidableEq V] {G : SimpleGraph V} {K : SimpleGraph X}
    {A : X → V} (map : ∀ x u, K.Adj x u → A x = A u ∨ G.Adj (A x) (A u))
    (ht : 2 < Fintype.card I) (hm : ∀ g, Fintype.card I ≤ size A g) :
    gamma G * Fintype.card I < gamma (K □ corona I) := by
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [← corona_gamma]
  apply strict map
  · rwa [corona_gamma]
  · rw [corona_gamma,Fintype.card_prod,Fintype.card_bool]
    omega
  · rwa [corona_gamma]

end VizingSaturation
