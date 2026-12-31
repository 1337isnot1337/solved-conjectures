import HookHilbert

/-!
# Killing every variable

Quotienting by the variables leaves only the constants. This computes
the denominator product without a choice of monomial basis.
-/

namespace HookAudit.Forms
open MvPolynomial Module

variable {ι : Type} {w : ι → ℕ}

theorem mem_vars {p : Poly ι} :
    p ∈ idealOfVars ι ℚ ↔ p.coeff 0 = 0 := by
  rw [idealOfVars,← Set.image_univ,mem_ideal_span_X_image]
  constructor
  · intro h
    by_contra no
    obtain ⟨i,_,hi⟩ := h 0 (mem_support_iff.mpr no)
    exact hi rfl
  intro h m hm
  by_contra no
  have e : m = 0 := Finsupp.ext fun i => by
    by_contra neq
    exact no ⟨i,Set.mem_univ _,neq⟩
  exact (mem_support_iff.mp hm) (e.symm ▸ h)

theorem constants (hw : ∀ i, w i ≠ 0) :
    finrank ℚ (space w 0) = 1 := by
  let u : space w 0 := ⟨1,isWeightedHomogeneous_one ℚ w⟩
  apply finrank_eq_one u
  · exact fun e => one_ne_zero (congrArg Subtype.val e : (1 : Poly ι) = 0)
  intro p
  refine ⟨p.val.coeff 0,Subtype.ext ?_⟩
  change p.val.coeff 0 • (1 : Poly ι) = p.val
  rw [← C_eq_smul_one,← weightedHomogeneousComponent_zero _ hw]
  exact IsWeightedHomogeneous.weightedHomogeneousComponent_same p.property

theorem at_origin (hw : ∀ i, w i ≠ 0) :
    hilbert w (idealOfVars ι ℚ) = start := by
  funext n
  by_cases zero : n = 0
  · subst n
    have e : piece w (idealOfVars ι ℚ) 0 = ⊥ := by
      refine bot_unique fun p hp => ?_
      obtain ⟨a,b⟩ := mem_piece.mp hp
      have h := IsWeightedHomogeneous.weightedHomogeneousComponent_same a
      rw [weightedHomogeneousComponent_zero _ hw,mem_vars.mp b,map_zero] at h
      rw [Submodule.mem_bot]
      exact h.symm
    rw [hilbert,e,constants hw]
    simp [start]
  have e : piece w (idealOfVars ι ℚ) n = space w n := by
    refine le_antisymm (piece_le _ _ _) fun p hp => mem_piece.mpr ⟨hp,mem_vars.mpr ?_⟩
    by_contra nz
    have eq : Finsupp.weight w (0 : ι →₀ ℕ) = n := hp nz
    exact zero (eq.symm.trans (map_zero _))
  rw [hilbert,e]
  simp [start,zero]

theorem variable_system {l : List ι} (h : l.Nodup) :
    System w (l.map w) (l.map X) := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l a ih =>
    have reg := weak (var_free h)
    rw [List.map_append,List.map_singleton,
      RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff] at reg
    have e : (Ideal.ofList (l.map X) • ⊤ : Submodule (Poly ι) (Poly ι)) =
        Ideal.ofList (l.map X) := Ideal.mul_top _
    rw [e] at reg
    simp only [List.map_append,List.map_singleton]
    exact .snoc (ih (List.nodup_append.mp h).1) (isWeightedHomogeneous_X ℚ w a)
      (regular_iff.mpr reg.2)

theorem denominator (v : List ℕ) (hw : ∀ i, v.get i ≠ 0) :
    factors v (hilbert v.get ⊥) = start := by
  let l := List.finRange v.length
  have sys := variable_system (w := v.get) (List.nodup_finRange v.length)
  have h := (series hw sys).2
  have eq : l.map v.get = v := by simp [l]
  have all : {i | i ∈ l} = Set.univ := by ext; simp [l]
  rw [of_vars,show {i | i ∈ List.finRange v.length} = Set.univ from all,
    Set.image_univ,eq] at h
  exact h.symm.trans (at_origin hw)

end HookAudit.Forms
