import HookFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# Clearing denominators

The local test yields a weakly regular sequence after localization.
At an associated prime the quotient also has a nonzero element killed
by the maximal ideal of the localized ring.
-/

namespace HookAudit.Forms
open IsLocalRing IsLocalization

variable {R : Type} [CommRing R] {P : Ideal R} [P.IsPrime]
variable (S : Type) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S P]

theorem regular_map {I : Ideal R} {x : R} (hx : Near P I x) :
    RegularMod (I.map (algebraMap R S)) (algebraMap R S x) := by
  intro y hy
  obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj P.primeCompl y
  change y * algebraMap R S (s : R) = algebraMap R S a at e
  have ha : algebraMap R S (x*a) ∈ I.map (algebraMap R S) := by
    rw [map_mul,← e,← mul_assoc]
    exact Ideal.mul_mem_right _ _ hy
  rw [algebraMap_mem_map_algebraMap_iff P.primeCompl S] at ha
  obtain ⟨b,hb,hba⟩ := ha
  rw [mul_left_comm] at hba
  obtain ⟨c,hc,ha⟩ := hx (b*a) hba
  rw [← Ideal.unit_mul_mem_iff_mem _ (map_units S s),mul_comm,e,
    algebraMap_mem_map_algebraMap_iff P.primeCompl S]
  exact ⟨c*b,P.primeCompl.mul_mem hc hb,by rwa [mul_assoc]⟩

theorem free_map {l : List R} (h : LocalFree P l) : Free (l.map (algebraMap R S)) := by
  induction h with
  | nil => exact .nil
  | snoc _ hx ih =>
    rw [List.map_append,List.map_singleton]
    refine .snoc ih ?_
    rw [← Ideal.map_ofList]
    exact regular_map S hx

theorem socle [IsLocalRing S] [IsNoetherianRing R] {I : Ideal R}
    (h : P ∈ associatedPrimes R (R ⧸ I)) :
    ∃ y : S, y ∉ I.map (algebraMap R S) ∧
      ∀ c ∈ maximalIdeal S, c*y ∈ I.map (algebraMap R S) := by
  obtain ⟨y,hy⟩ := (ann_iff.mp h).2
  refine ⟨algebraMap R S y,?_,?_⟩
  · rw [algebraMap_mem_map_algebraMap_iff P.primeCompl S]
    rintro ⟨b,hb,hby⟩
    exact hb ((hy b).mpr hby)
  have sub : Ideal.map (algebraMap R S) P ≤
      (I.map (algebraMap R S)).colon {algebraMap R S y} := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap,Submodule.mem_colon_singleton,smul_eq_mul,← map_mul]
    exact Ideal.mem_map_of_mem _ ((hy z).mp hz)
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal] at sub
  exact fun _ hc => Submodule.mem_colon_singleton.mp (sub hc)

end HookAudit.Forms
