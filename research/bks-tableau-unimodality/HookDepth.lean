import HookLocal
import Mathlib.RingTheory.Depth.Basic

/-!
# Comparing lengths at an associated prime

A regular sequence giving a quotient with a nonzero socle drops the
depth to zero. Every other regular sequence in the maximal ideal has
length at most the original depth.
-/

namespace HookAudit.Forms
open IsLocalRing RingTheory.Sequence

variable {R : Type} [CommRing R]

section Local
variable [IsLocalRing R]

private theorem step {M : ModuleCat.{0} R} {x : R} (hx : IsSMulRegular M x) :
    depth M ≤ depth (ModuleCat.of R (QuotSMulTop x M)) + 1 := by
  let N := ModuleCat.of R (Shrink.{0} (R ⧸ maximalIdeal R))
  have h := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right N
    (M.smulShortComplex x) hx.smulShortComplex_shortExact
  change depth M ⊓ (depth M - 1) ≤ depth (ModuleCat.of R (QuotSMulTop x M)) at h
  rw [inf_eq_right.mpr tsub_le_self] at h
  exact tsub_le_iff_right.mp h

private theorem descent {M : Type} [AddCommGroup M] [Module R M] {l : List R}
    (h : IsWeaklyRegular M l) :
    depth (ModuleCat.of R M) ≤
      depth (ModuleCat.of R (M ⧸ (Ideal.ofList l • ⊤ : Submodule R M))) + l.length := by
  induction l generalizing M with
  | nil =>
    rw [Ideal.ofList_nil,Submodule.bot_smul,List.length_nil,Nat.cast_zero,add_zero,
      depth_eq_of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)]
  | cons x l ih =>
    obtain ⟨hx,rest⟩ := (isWeaklyRegular_cons_iff M x l).mp h
    rw [depth_eq_of_linearEquiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x l),
      List.length_cons,Nat.cast_succ,← add_assoc]
    exact (step (M := ModuleCat.of R M) hx).trans (add_le_add_left (ih rest) 1)

variable [IsNoetherianRing R]

private theorem vanishing {I : Ideal R} {y : R} (nz : y ∉ I)
    (h : ∀ c ∈ maximalIdeal R, c*y ∈ I) : depth (ModuleCat.of R (R ⧸ I)) ≤ 0 := by
  have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr fun eq =>
    nz (by rw [eq]; exact Submodule.mem_top)
  rw [depth_eq_sSup_length_isRegular]
  apply sSup_le
  rintro _ ⟨l,reg,sub,rfl⟩
  cases l with
  | nil => simp
  | cons x l =>
    exfalso
    have hx : IsSMulRegular (R ⧸ I) x := (isRegular_cons_iff (R ⧸ I) x l).mp reg |>.1
    exact nz (regular_iff.mpr hx y (h x (sub x List.mem_cons_self)))

theorem compare_length {l zs : List R} (g : Free l) (ok : Free zs)
    (sub : ∀ z ∈ zs, z ∈ maximalIdeal R)
    (kill : ∃ y : R, y ∉ Ideal.ofList l ∧ ∀ c ∈ maximalIdeal R, c*y ∈ Ideal.ofList l) :
    zs.length ≤ l.length := by
  have low : (zs.length : ℕ∞) ≤ depth (ModuleCat.of R R) := by
    rw [depth_eq_sSup_length_isRegular]
    exact le_sSup ⟨zs,(isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal sub).mpr
      (weak ok),sub,rfl⟩
  obtain ⟨y,nz,h⟩ := kill
  have e : (Ideal.ofList l • ⊤ : Submodule R R) = Ideal.ofList l := Ideal.mul_top _
  have high := descent (weak g)
  rw [e] at high
  have both := low.trans (high.trans (add_le_add_left (vanishing nz h) l.length))
  simpa using both

end Local

theorem length_bound [IsNoetherianRing R] {P : Ideal R} {l zs : List R}
    (g : Free l) (a : P ∈ associatedPrimes R (R ⧸ Ideal.ofList l))
    (ok : LocalFree P zs) (sub : ∀ z ∈ zs, z ∈ P) : zs.length ≤ l.length := by
  have := (ann_iff.mp a).1
  let S := Localization.AtPrime P
  have kill := socle S a
  rw [Ideal.map_ofList] at kill
  have sub' : ∀ z ∈ zs.map (algebraMap R S), z ∈ maximalIdeal S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mpr (sub x hx)
  simpa only [List.length_map] using
    compare_length (free_map S (to_local P g)) (free_map S ok) sub' kill

end HookAudit.Forms
