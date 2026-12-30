import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Perm.Finite

/-!
# Subgroups of finite index

The file contains Lemma 1 of the written proof and a criterion for a perfect group to have no proper
subgroup of finite index.
-/

namespace NonElementaryGroupWithoutUrs

open scoped commutatorElement

/-- The group has no proper subgroup of finite index. -/
def NoFin (G : Type*) [Group G] : Prop := ∀ M : Subgroup G, M.FiniteIndex → M = ⊤

/-- If two sequences in a group that acts on a finite set commute away from the diagonal, then some
commutator `⁅a r, b r⁆` acts trivially. -/
theorem exists_comm_trivial {G O : Type*} [Group G] [MulAction G O] [Finite O] (a b : ℕ → G)
    (h : ∀ r s, r ≠ s → Commute (a r) (b s)) : ∃ r, ∀ o : O, ⁅a r, b r⁆ • o = o := by
  let f := MulAction.toPermHom G O
  obtain ⟨r, s, hrs, h1⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (f (a n), f (b n))
  have h2 : f (b r) = f (b s) := congrArg Prod.snd h1
  refine ⟨r, fun o => ?_⟩
  have h3 : f ⁅a r, b r⁆ = 1 := by
    rw [map_commutatorElement, h2, ← map_commutatorElement, commutatorElement_eq_one_iff_commute.2
      (h r s hrs), map_one]
  exact congrArg (fun p : Equiv.Perm O => p o) h3

/-- A perfect group has no proper subgroup of finite index if any two elements `a` and `b` have conjugates
`d r * a * (d r)⁻¹` and `d s * b * (d s)⁻¹` that commute for `r ≠ s`. -/
theorem noFin_of_displace {G : Type*} [Group G] [Group.IsPerfect G]
    (h : ∀ a b : G, ∃ d : ℕ → G, ∀ r s, r ≠ s →
      Commute (d r * a * (d r)⁻¹) (d s * b * (d s)⁻¹)) : NoFin G := by
  intro M hM
  have h1 : commutator G ≤ M.normalCore := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨d, hd⟩ := h a b
    obtain ⟨r, hr⟩ := exists_comm_trivial (O := G ⧸ M) _ _ hd
    have h2 : ⁅d r * a * (d r)⁻¹, d r * b * (d r)⁻¹⁆ ∈ M.normalCore := by
      rw [Subgroup.normalCore_eq_ker]
      exact Equiv.ext hr
    have h3 : ⁅d r * a * (d r)⁻¹, d r * b * (d r)⁻¹⁆ = d r * ⁅a, b⁆ * (d r)⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [h3] at h2
    have h4 := (inferInstance : M.normalCore.Normal).conj_mem _ h2 (d r)⁻¹
    simpa only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one] using h4
  rw [Group.IsPerfect.commutator_eq_top] at h1
  exact eq_top_iff.2 (h1.trans M.normalCore_le)

/-- A subgroup `S` has finite relative index in `T` if there is a function on `T` with finitely many
values that separates the cosets. -/
theorem relIndex_ne_zero {G O : Type*} [Group G] {S T : Subgroup G} (f : T → O)
    (hf : (Set.range f).Finite) (h : ∀ x y : T, f x = f y → (x : G)⁻¹ * y ∈ S) :
    S.relIndex T ≠ 0 := by
  have := hf.to_subtype
  have h1 : Finite (T ⧸ S.subgroupOf T) := by
    refine Finite.of_injective (β := Set.range f) (fun q => ⟨f q.out, _, rfl⟩) fun p q hpq => ?_
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (h _ _ (congrArg Subtype.val hpq)))
  exact Subgroup.index_ne_zero_of_finite

/-- The criterion of `relIndex_ne_zero` for a group without proper subgroups of finite index. -/
theorem NoFin.eq_top {G O : Type*} [Group G] (hG : NoFin G) {S : Subgroup G} (f : G → O)
    (hf : (Set.range f).Finite) (h : ∀ x y : G, f x = f y → x⁻¹ * y ∈ S) : S = ⊤ := by
  have := relIndex_ne_zero (S := S) (T := ⊤) (fun x => f x.1)
    (hf.subset (by rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩)) fun x y => h x y
  rw [Subgroup.relIndex_top_right] at this
  exact hG S ⟨this⟩

/-- If `m` commuting nontrivial images of a perfect group lie in a finite group `E`, then `E` has at least
`2 ^ m` elements. -/
theorem two_pow_le_card {f E : Type*} [Group f] [Group.IsPerfect f] [Group E] [Finite E] {m : ℕ}
    (g : Fin m → f →* E) (hcomm : ∀ r s, r ≠ s → ∀ x y, Commute (g r x) (g s y))
    (hg : ∀ r, ∃ x, g r x ≠ 1) : 2 ^ m ≤ Nat.card E := by
  -- the images generate a strictly increasing chain
  let P : ℕ → Subgroup E := fun k => ⨆ r : Fin m, ⨆ _ : r.1 < k, (g r).range
  have hstep : ∀ k < m, 2 * Nat.card (P k) ≤ Nat.card (P (k + 1)) := by
    intro k hk
    have hle : P k ≤ P (k + 1) := iSup_le fun r => iSup_le fun hr =>
      le_iSup₂_of_le r (by omega) le_rfl
    have hne : P k ≠ P (k + 1) := by
      intro h
      have h1 : ∀ x, g ⟨k, hk⟩ x ∈ P k := fun x => by
        rw [h]
        exact le_iSup₂_of_le (f := fun (r : Fin m) (_ : r.1 < k + 1) => (g r).range) ⟨k, hk⟩
          (Nat.lt_succ_self k) le_rfl ⟨x, rfl⟩
      have h2 : ∀ y, P k ≤ Subgroup.centralizer {g ⟨k, hk⟩ y} := fun y =>
        iSup₂_le fun r hr => by
          rintro _ ⟨x, rfl⟩
          exact Subgroup.mem_centralizer_singleton_iff.2
            (hcomm r ⟨k, hk⟩ (fun h => by simp [h] at hr) x y).eq
      have h3 : commutator f ≤ (g ⟨k, hk⟩).ker := by
        rw [commutator_def, Subgroup.commutator_le]
        intro x _ y _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact Subgroup.mem_centralizer_singleton_iff.1 (h2 y (h1 x))
      rw [Group.IsPerfect.commutator_eq_top] at h3
      obtain ⟨x, hx⟩ := hg ⟨k, hk⟩
      exact hx (h3 (Subgroup.mem_top x))
    obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le hle
    have h0 : 0 < Nat.card (P (k + 1)) := Nat.card_pos
    rcases q with _ | _ | q
    · rw [hq] at h0; simp at h0
    · exact absurd (Subgroup.eq_of_le_of_card_ge hle (by rw [hq]; simp)) hne
    · rw [hq, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hpow : ∀ k ≤ m, 2 ^ k ≤ Nat.card (P k) := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.card_pos
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := hstep k (by omega)
      rw [pow_succ]; omega
  exact (hpow m le_rfl).trans (Subgroup.card_le_card_group _)

/-- **Lemma 1.** Let `f` be a finite perfect group and `2 ^ m > c!`.  Every subgroup of index at most `c`
in `f ^ m` contains one of the `m` direct factors. -/
theorem lemma_1 {f : Type*} [Group f] [Finite f] [Group.IsPerfect f] {c m : ℕ}
    (hm : c.factorial < 2 ^ m) (S : Subgroup (Fin m → f)) (hS : S.index ≤ c) :
    ∃ r : Fin m, (MonoidHom.mulSingle (fun _ : Fin m => f) r).range ≤ S := by
  by_contra hcon
  push Not at hcon
  have h1 := two_pow_le_card (f := f) (E := Equiv.Perm ((Fin m → f) ⧸ S))
    (fun r => (MulAction.toPermHom (Fin m → f) ((Fin m → f) ⧸ S)).comp
      (MonoidHom.mulSingle (fun _ : Fin m => f) r))
    (fun r s hrs x y => Commute.map (Pi.mulSingle_commute (f := fun _ : Fin m => f) hrs x y)
      (MulAction.toPermHom (Fin m → f) ((Fin m → f) ⧸ S)))
    (fun r => by
      by_contra h
      push Not at h
      refine hcon r ?_
      rintro _ ⟨x, rfl⟩
      refine S.normalCore_le ?_
      rw [Subgroup.normalCore_eq_ker]
      exact h x)
  rw [Nat.card_perm] at h1
  have h2 : (Nat.card ((Fin m → f) ⧸ S)).factorial ≤ c.factorial := Nat.factorial_le hS
  omega

end NonElementaryGroupWithoutUrs
