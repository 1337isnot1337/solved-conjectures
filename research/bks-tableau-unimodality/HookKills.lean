import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Multiplication before and after localization

Keep the regularity test in the original ring. The local version
allows clearing a denominator outside the chosen prime.
-/

namespace HookAudit.Forms
open Submodule

variable {R : Type} [CommRing R] {P I : Ideal R} {x : R}

def RegularMod (I : Ideal R) (x : R) := ∀ y : R, x*y ∈ I → y ∈ I

def Near (P I : Ideal R) (x : R) :=
  ∀ y : R, x*y ∈ I → ∃ t : R, t ∉ P ∧ t*y ∈ I

theorem near (P : Ideal R) [hp : P.IsPrime] (h : RegularMod I x) : Near P I x := by
  intro y hy
  exact ⟨1,fun m => hp.ne_top ((Ideal.eq_top_iff_one P).mpr m),by simpa using h y hy⟩

theorem regular_iff :
    RegularMod I x ↔ IsSMulRegular (R ⧸ I) x :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem I x).symm

variable [IsNoetherianRing R]

theorem ann_iff : P ∈ associatedPrimes R (R ⧸ I) ↔
    P.IsPrime ∧ ∃ y : R, ∀ z : R, z ∈ P ↔ z*y ∈ I := by
  rw [AssociatedPrimes.mem_iff,isAssociatedPrime_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨y,rfl⟩ := I.mkQ_surjective u
    refine ⟨y,fun z => ?_⟩
    rw [e,mem_colon_singleton,mem_bot,← map_smul,mkQ_apply,Quotient.mk_eq_zero]
    rfl
  rintro ⟨y,h⟩
  refine ⟨I.mkQ y,?_⟩
  ext z
  rw [mem_colon_singleton,mem_bot,← map_smul,mkQ_apply,Quotient.mk_eq_zero]
  exact h z

theorem obstruction (fail : ¬ RegularMod I x) :
    ∃ Q ∈ associatedPrimes R (R ⧸ I), x ∈ Q := by
  have h : x ∈ ⋃ Q ∈ associatedPrimes R (R ⧸ I), (Q : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]
    exact fun a => fail (regular_iff.mpr a)
  simpa only [Set.mem_iUnion,exists_prop,SetLike.mem_coe] using h

/-- A failure to clear denominators has an associated prime witness
contained in the prime at which we are working. -/
theorem local_obstruction [hp : P.IsPrime] (fail : ¬ Near P I x) :
    ∃ Q ∈ associatedPrimes R (R ⧸ I), Q ≤ P ∧ x ∈ Q := by
  unfold Near at fail
  push Not at fail
  obtain ⟨y,xy,hy⟩ := fail
  let T := {Q : Ideal R | Q ≤ P ∧ x ∈ Q ∧ ∃ z : R, ∀ r : R, r ∈ Q ↔ r*z ∈ I}
  have member (z : R) (xz : x*z ∈ I) (hz : ∀ r : R, r*z ∈ I → r ∈ P) :
      I.colon {z} ∈ T := by
    exact ⟨fun r hr => hz r (mem_colon_singleton.mp hr),mem_colon_singleton.mpr xz,
      z,fun _ => mem_colon_singleton⟩
  obtain ⟨Q,⟨sub,m,z,b⟩,maximal⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) T ⟨_,member y xy (fun r hr => by
      by_contra no
      exact hy r no hr)⟩
  have sat (a : R) (h : ∀ r, r*a ∈ Q → r ∈ P) (v : R) (hv : v*a ∈ Q) : v ∈ Q := by
    have le : Q ≤ I.colon {a*z} := by
      intro r hr
      rw [mem_colon_singleton,smul_eq_mul,← mul_assoc,← b]
      exact Ideal.mul_mem_right a Q hr
    have e := le.eq_of_not_lt (maximal _ (member (a*z) (mem_colon_singleton.mp (le m))
      (fun r hr => h r ((b _).mpr (by rwa [mul_assoc])))))
    rw [e,mem_colon_singleton,smul_eq_mul,← mul_assoc,← b]
    exact hv
  refine ⟨Q,ann_iff.mpr ⟨⟨fun h => hp.ne_top (top_unique (h ▸ sub)),?_⟩,z,b⟩,sub,m⟩
  intro a c hac
  by_cases no : c ∈ Q
  · exact Or.inr no
  left
  apply sat c _ a hac
  intro r hr
  by_contra out
  exact no (sat r (fun s hs => (hp.mem_or_mem (sub hs)).resolve_right out)
    c (by rwa [mul_comm]))

end HookAudit.Forms
