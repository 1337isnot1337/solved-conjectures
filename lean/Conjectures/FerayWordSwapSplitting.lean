import Conjectures.FerayWordSupportSwaps

/-! Split a nonzero subspace into the two signs of one free swap.
Each part remains stable once the two swapped letters are marked. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def markedStable (V : FDRep ℂ (S n)) (A : Finset (Fin n)) (U : Submodule ℂ V) : Prop :=
  ∀ g ∈ markStab A, ∀ v ∈ U, V.ρ g v ∈ U

variable {A : Finset (Fin n)} {x y : Fin n} {i : IrredChar (S n)} {U : Submodule ℂ i.rep}

theorem both_swap_signs (ha : A.card < supportSize i) (hu : U ≠ ⊥)
    (hs : markedStable i.rep A U) :
    ∃ x ∉ A, ∃ y ∉ A, x ≠ y ∧
      (∃ v ∈ U, v ≠ (0 : i.rep) ∧ i.rep.ρ (swap x y) v = v) ∧
      (∃ w ∈ U, w ≠ (0 : i.rep) ∧ i.rep.ρ (swap x y) w = -w) := by
  rw [Submodule.ne_bot_iff] at hu
  obtain ⟨v,hv,hv'⟩ := hu
  obtain ⟨x,hx,y,hy,hxy,h₁⟩ := support_moves_by_swap i ha false v hv'
  obtain ⟨u,hu',w,hw,huw,h₂⟩ := support_moves_by_swap i ha true v hv'
  have he : i.rep.ρ (swap x y) v ≠ v := by
    change ((signFactor false (swap x y) : ℂ) • i.rep.ρ (swap x y)) v ≠ v at h₁
    simpa [signFactor] using h₁
  have he' : -i.rep.ρ (swap u w) v ≠ v := by
    change ((signFactor true (swap u w) : ℂ) • i.rep.ρ (swap u w)) v ≠ v at h₂
    simpa [signFactor, signReal, sign_swap huw] using h₂
  have hsq (a b : Fin n) : i.rep.ρ (swap a b) (i.rep.ρ (swap a b) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, show swap a b * swap a b = 1 by
      simpa only [swap_inv] using inv_mul_cancel (swap a b), map_one, Module.End.one_apply]
  refine ⟨x,hx,y,hy,hxy,?_,?_⟩
  · obtain ⟨t,ht,ht'⟩ := outside_swap_conjugate hu' hw hx hy huw hxy
    let z := v + i.rep.ρ (swap u w) v
    have hz : z ∈ U := U.add_mem hv (hs _ (swap_mem_markStab hu' hw) v hv)
    have hn : z ≠ 0 := by
      intro h
      exact he' (eq_neg_of_add_eq_zero_left h).symm
    refine ⟨i.rep.ρ t z,hs t ht _ hz,?_,?_⟩
    · intro h
      apply hn
      have hh := congrArg (i.rep.ρ t⁻¹) h
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_zero] at hh
      exact hh
    · have hm : i.rep.ρ (swap u w) z = z := by
        unfold z
        rw [map_add, hsq, add_comm]
      rw [← Module.End.mul_apply, ← map_mul, ← ht', map_mul, Module.End.mul_apply, hm]
  · refine ⟨i.rep.ρ (swap x y) v - v, U.sub_mem (hs _ (swap_mem_markStab hx hy) v hv) hv,
      sub_ne_zero.mpr he, ?_⟩
    rw [map_sub, hsq, neg_sub]

private theorem swap_commutes (g : S n) (hx : g x = x) (hy : g y = y) :
    g * swap x y = swap x y * g := by
  have h : g * swap x y = swap (g x) (g y) * g := by
    apply Equiv.ext
    intro z
    simp [Perm.mul_apply, swap_apply_def, apply_ite g]
  rwa [hx,hy] at h


theorem swap_split (ha : A.card < supportSize i) (hu : U ≠ ⊥)
    (hs : markedStable i.rep A U) :
    ∃ (B : Finset (Fin n)) (P Q : Submodule ℂ i.rep), B.card ≤ A.card + 2 ∧
      P ≠ ⊥ ∧ Q ≠ ⊥ ∧ markedStable i.rep B P ∧ markedStable i.rep B Q ∧
      Module.finrank ℂ P + Module.finrank ℂ Q ≤ Module.finrank ℂ U := by
  obtain ⟨x,_,y,_,_,⟨v,hv,hv',hp⟩,⟨w,hw,hw',hq⟩⟩ := both_swap_signs ha hu hs
  let B := insert x (insert y A)
  let T := i.rep.ρ (swap x y)
  let P := U ⊓ LinearMap.ker (T - 1)
  let Q := U ⊓ LinearMap.ker (T + 1)
  have memP (a : i.rep) : a ∈ P ↔ a ∈ U ∧ T a = a := by
    simp only [P, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      Module.End.one_apply, sub_eq_zero]
  have memQ (a : i.rep) : a ∈ Q ↔ a ∈ U ∧ T a = -a := by
    simp only [Q, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
      Module.End.one_apply, add_eq_zero_iff_eq_neg]
  have hc (g : S n) (hg : g ∈ markStab B) :
      g ∈ markStab A ∧ ∀ a : i.rep, T (i.rep.ρ g a) = i.rep.ρ g (T a) := by
    simp only [B, mem_markStab, Finset.forall_mem_insert] at hg
    refine ⟨(mem_markStab _ _).mpr hg.2.2, ?_⟩
    intro a
    unfold T
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      swap_commutes g hg.1 hg.2.1]
  refine ⟨B,P,Q,?_,?_,?_,?_,?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
  · rw [Submodule.ne_bot_iff]; exact ⟨v,(memP _).mpr ⟨hv,hp⟩,hv'⟩
  · rw [Submodule.ne_bot_iff]; exact ⟨w,(memQ _).mpr ⟨hw,hq⟩,hw'⟩
  · intro g hg a ha'
    obtain ⟨ha₁,ha₂⟩ := (memP _).mp ha'
    exact (memP _).mpr ⟨hs g (hc g hg).1 a ha₁, by rw [(hc g hg).2,ha₂]⟩
  · intro g hg a ha'
    obtain ⟨ha₁,ha₂⟩ := (memQ _).mp ha'
    exact (memQ _).mpr ⟨hs g (hc g hg).1 a ha₁, by rw [(hc g hg).2,ha₂,map_neg]⟩
  · have he : P ⊓ Q = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro a h
      have e := ((memP _).mp h.1).2.symm.trans ((memQ _).mp h.2).2
      have hz : (2 : ℂ) • a = 0 := by rw [two_smul, ← sub_neg_eq_add, ← e, sub_self]
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    have hle : P ⊔ Q ≤ U := sup_le inf_le_left inf_le_left
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.finrank_eq_zero.mpr he),
      add_zero]
    exact Submodule.finrank_mono hle


theorem marked_rank_doubling (i : IrredChar (S n)) (k : ℕ)
    (A : Finset (Fin n)) (U : Submodule ℂ i.rep)
    (h : A.card + 2*k ≤ supportSize i + 1) (hu : U ≠ ⊥) (hs : markedStable i.rep A U) :
    2^k ≤ Module.finrank ℂ U := by
  induction k generalizing A U with
  | zero =>
    rw [pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hu)
  | succ k ih =>
    obtain ⟨B,P,Q,hB,hP,hQ,hP',hQ',he⟩ := swap_split (by omega) hu hs
    have hp := ih B P (by omega) hP hP'
    have hq := ih B Q (by omega) hQ hQ'
    rw [pow_succ, mul_two]
    exact (Nat.add_le_add hp hq).trans he

/-- This lower bound holds without any restriction on support size. -/
theorem support_exponential_bound (i : IrredChar (S n)) :
    2 ^ ((supportSize i + 1) / 2) ≤ Module.finrank ℂ i.rep := by
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have h := marked_rank_doubling i ((supportSize i + 1) / 2) ∅ ⊤
    (by rw [Finset.card_empty]; omega) top_ne_bot (fun _ _ _ _ => Submodule.mem_top)
  simpa using h


end
end FerayConjugatePowerWord.Mixture
