import Conjectures.ErdosFaudreeOrdmanProfiles

/-! Unpack a derivation into a finite family of positive profile
coefficients. Profiles with fewer than two positions supply no edges. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} {S : C → Finset I}

structure Profile (S : C → Finset I) where
  V : Type
  [finite : Fintype V]
  labels : V → I
  ok : admissible S labels

attribute [instance] Profile.finite

def Profile.edges (p : Profile S) := supply S p.labels

theorem Profile.small (p : Profile S) (h : Fintype.card p.V < 2) : p.edges = 0 := by
  have hs := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card p.V ≤ 1 by omega)
  unfold edges supply
  rw [show (∑ a : p.V, ∑ b : p.V, if a = b then 0 else edge S (p.labels a) (p.labels b)) = 0 from
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_left (hs.elim a b),smul_zero]

theorem Buys.expand {M : I → I → ℝ} {t : ℝ} (h : Buys S M t) :
    ∃ (A : Type) (_ : Fintype A) (p : A → Profile S) (b : A → ℝ),
      (∀ i, 0 ≤ b i) ∧ (∑ i, b i) ≤ t ∧ (∑ i, b i • (p i).edges) = M := by
  induction h with
  | free ht =>
    refine ⟨Empty,inferInstance,fun i => i.elim,fun _ => 0,?_,?_,?_⟩ <;> simp [ht]
  | @one A _ f hf =>
    let q : Profile S := {V := A, labels := f, ok := hf}
    refine ⟨Unit,inferInstance,fun _ => q,fun _ => 1,?_,?_,?_⟩ <;> simp [q,Profile.edges]
  | add _ _ ih ik =>
    obtain ⟨A,ia,p,b,hb,sb,eb⟩ := ih
    obtain ⟨B,ib,q,c,hc,sc,ec⟩ := ik
    refine ⟨A ⊕ B,inferInstance,Sum.elim p q,Sum.elim b c,?_,?_,?_⟩
    · rintro (i|j)
      · exact hb i
      · exact hc j
    · rw [Fintype.sum_sum_type]
      exact add_le_add sb sc
    · simp [Fintype.sum_sum_type,eb,ec]
  | @scale M s u _ hu ih =>
    obtain ⟨A,ia,p,b,hb,sb,eb⟩ := ih
    refine ⟨A,ia,p,fun i => u*b i,fun i => mul_nonneg hu (hb i),?_,?_⟩
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left sb hu
    · simp only [mul_smul,← smul_sum,eb]

theorem Buys.plan {M : I → I → ℝ} {t : ℝ} (h : Buys S M t) :
    ∃ (A : Type) (_ : Fintype A) (p : A → Profile S) (b : A → ℝ),
      (∀ i, 0 < b i ∧ 2 ≤ Fintype.card (p i).V) ∧ (∑ i, b i) ≤ t ∧
      (∑ i, b i • (p i).edges) = M := by
  obtain ⟨A,ia,p,b,hb,sb,eb⟩ := h.expand
  let L := univ.filter fun i => 0 < b i ∧ 2 ≤ Fintype.card (p i).V
  refine ⟨L,inferInstance,fun i => p i,fun i => b i,fun i => (mem_filter.mp i.property).2,?_,?_⟩
  · rw [show (∑ i : L, b i) = ∑ i ∈ L, b i from sum_attach L b]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun i _ _ => hb i)).trans sb
  · rw [← eb]
    have eq : (∑ i : L, b i • (p i).edges) = ∑ i ∈ L, b i • (p i).edges :=
      sum_attach L (fun i => b i • (p i).edges)
    apply eq.trans
    apply sum_subset (subset_univ L)
    intro i hi no
    rcases (hb i).eq_or_lt with hz|hp
    · rw [← hz,zero_smul]
    have lt : Fintype.card (p i).V < 2 :=
      lt_of_not_ge fun ge => no (mem_filter.mpr ⟨hi,hp,ge⟩)
    rw [(p i).small lt,smul_zero]

end
end ErdosFaudreeOrdmanRectangle.Profiles
