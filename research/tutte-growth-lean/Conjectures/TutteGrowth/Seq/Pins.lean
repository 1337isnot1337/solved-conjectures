import Conjectures.TutteGrowth.Components
import Conjectures.TutteGrowth.Seq.Box

/-!
# Pinned sums and the Tutte polynomial

With one pin in each component the pinned sum at weight one is `w ^ (n - κ) * T(x, 1 + w)`, where `κ`
is the number of components.  This holds for every `x`, also for `x = 1`.
-/

namespace TutteGrowth

open Finset RandomClusterRegular

variable {V : Type*} [Fintype V] [DecidableEq V] {E F : Finset (Sym2 V)} {P : Finset V} {w c x : ℝ}

/-- At most one pin in each component. -/
def Separated (E : Finset (Sym2 V)) (P : Finset V) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, join ⊥ E p q → p = q

/-- There is a set with exactly one element in each component. -/
theorem exists_pins (E : Finset (Sym2 V)) : ∃ P : Finset V, Pinned E P ∧ Separated E P := by
  classical
  let r := join ⊥ E
  refine ⟨univ.image fun v => (Quotient.mk r v).out, fun x => ?_, ?_⟩
  · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), Quotient.mk_out (s := r) x⟩
  · intro p hp q hq h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq
    have h₁ : (Quotient.mk r (Quotient.mk r a).out) = Quotient.mk r (Quotient.mk r b).out :=
      Quotient.sound h
    rw [Quotient.out_eq, Quotient.out_eq] at h₁
    rw [h₁]

theorem Separated.card_filter (h : Separated E P) (hF : F ⊆ E) :
    ((classes (join ⊥ F)).filter fun X => ¬ Disjoint X P).card = P.card := by
  classical
  symm
  refine Finset.card_bij (fun p _ => cls (join ⊥ F) p) (fun p hp => ?_) (fun p hp q hq he => ?_)
    fun X hX => ?_
  · exact Finset.mem_filter.2 ⟨mem_classes.2 ⟨p, rfl⟩,
      Finset.not_disjoint_iff.2 ⟨p, self_mem_cls, hp⟩⟩
  · exact h p hp q hq (join_mono_right hF (cls_eq_iff.1 he))
  · obtain ⟨hX, hd⟩ := Finset.mem_filter.1 hX
    obtain ⟨v, rfl⟩ := mem_classes.1 hX
    obtain ⟨p, hp, hpP⟩ := Finset.not_disjoint_iff.1 hd
    exact ⟨p, hpP, cls_eq_iff.2 ((join ⊥ F).symm' (mem_cls.1 hp))⟩

/-- The number of pins is the number of components. -/
theorem card_pins (hP : Pinned E P) (h : Separated E P) : P.card = numComponents V E := by
  classical
  rw [← classes_count, ← h.card_filter subset_rfl]
  congr 1
  refine Finset.filter_eq_self.2 fun X hX => ?_
  obtain ⟨v, rfl⟩ := mem_classes.1 hX
  obtain ⟨g, hg, hj⟩ := hP v
  exact Finset.not_disjoint_iff.2 ⟨g, mem_cls.2 ((join ⊥ E).symm' hj), hg⟩

theorem full_pw_one (h : Separated E P) (hF : F ⊆ E) :
    full c (pw 1 P) (join ⊥ F) = (1 + c) ^ (numComponents V F - P.card) := by
  classical
  have h₁ : ∀ X ∈ classes (join ⊥ F),
      fac c (pw 1 P) X = if Disjoint X P then 1 + c else 1 := fun X _ => by
    rw [fac]
    split_ifs with hd
    · rw [mono, Finset.prod_eq_one fun x hx => by
        rw [pw, ite_eq_right (Finset.disjoint_left.1 hd hx)], mul_one]
    · obtain ⟨x, hx, hP⟩ := Finset.not_disjoint_iff.1 hd
      rw [mono, Finset.prod_eq_zero hx (by rw [pw, ite_eq_left hP]), mul_zero, add_zero]
  rw [full, Finset.prod_congr rfl h₁, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one, ← classes_count, ← h.card_filter hF,
    ← Finset.card_filter_add_card_filter_not (s := classes (join ⊥ F)) fun X => Disjoint X P,
    Nat.add_sub_cancel]

open scoped Classical in
/-- **The pinned sum at weight one.** -/
theorem Z_pw_one (G : SimpleGraph V) (hP : Pinned G.edgeFinset P) (h : Separated G.edgeFinset P)
    (w x : ℝ) : Z w ((x - 1) * w - 1) ⊥ G.edgeFinset (pw 1 P) =
      w ^ (Fintype.card V - P.card) * tuttePoly G x (1 + w) := by
  have hκ := card_pins hP h
  rw [Z, cs, tuttePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hF := Finset.mem_powerset.1 hF
  have h₁ : numComponents V G.edgeFinset ≤ numComponents V F := numComponents_le_of_subset hF
  have h₂ := card_le_card_add_numComponents F
  have h₃ := numComponents_le_card V G.edgeFinset
  rw [full_pw_one h hF, hκ, show 1 + ((x - 1) * w - 1) = (x - 1) * w by ring,
    show 1 + w - 1 = w by ring, mul_pow, mul_left_comm, ← pow_add, mul_left_comm, ← pow_add]
  congr 2
  omega

/-- For `c = 0` the sum does not depend on the weights. -/
theorem Z_c_zero (ζ : V → ℝ) : Z w 0 ⊥ E ζ = (1 + w) ^ E.card := by
  have h : ∀ r : Setoid V, full 0 ζ r = 1 := fun r =>
    Finset.prod_eq_one fun X _ => by rw [fac, zero_mul, add_zero]
  rw [Z, cs_congr (h := fun _ => 1) fun F _ => h _, cs_const, mul_one]

end TutteGrowth
