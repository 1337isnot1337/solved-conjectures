import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Edmonds' matroid intersection and union theorems (finite case)

Mathlib has neither theorem.  `exists_common_indep` is the hard direction of the matroid
intersection theorem on a finite set; `exists_disjoint_bases_or_deficient` is the form of the
matroid union theorem used in the written proof: either the matroids have pairwise disjoint bases,
or some set `X` satisfies `|V \ X| + ∑ rank_i X < ∑ rank_i`.
-/

namespace MatroidBasisMatching

open Set Matroid

section Intersection

variable {α : Type*} [Finite α]

lemma exists_rk (M : Matroid α) (X : Set α) : ∃ n : ℕ, M.eRk X = n :=
  ⟨(M.eRk X).toNat, (ENat.natCast_toNat (by
    have := M.eRk_le_encard X
    exact ne_top_of_le_ne_top (Set.toFinite X).encard_lt_top.ne this)).symm⟩

omit [Finite α] in
lemma eRk_insert_le_contract (M : Matroid α) {e : α} (he : M.IsNonloop e) (X : Set α) :
    M.eRk (insert e X) ≤ (M ／ {e}).eRk X + 1 := by
  obtain ⟨J, hJ, heJ⟩ := he.indep.subset_isBasis'_of_subset
    (show ({e} : Set α) ⊆ insert e X by simp)
  have heJ' : e ∈ J := by simpa using heJ
  rw [← hJ.encard_eq_eRk, ← Set.encard_sdiff_singleton_add_one heJ']
  gcongr
  apply Matroid.Indep.encard_le_eRk_of_subset
  · exact hJ.indep.diff_indep_contract_of_subset heJ
  · rintro x ⟨hx, hxe⟩
    exact (hJ.subset hx).resolve_left hxe

/-- The hard direction of Edmonds' matroid intersection theorem. -/
theorem exists_common_indep (n : ℕ) : ∀ (S : Set α), S.ncard = n → ∀ (M₁ M₂ : Matroid α) (k : ℕ),
    (∀ A ⊆ S, (k : ℕ∞) ≤ M₁.eRk A + M₂.eRk (S \ A)) →
    ∃ I ⊆ S, M₁.Indep I ∧ M₂.Indep I ∧ I.ncard = k := by
  induction n with
  | zero =>
    intro S hS M₁ M₂ k h
    obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 hS
    have := h ∅ (by simp)
    simp at this
    exact ⟨∅, by simp, by simp, by simp, by simp [this]⟩
  | succ n ih =>
    intro S hS M₁ M₂ k h
    by_cases hcom : ∃ e ∈ S, M₁.IsNonloop e ∧ M₂.IsNonloop e
    swap
    · push Not at hcom
      have h1 := h {e ∈ S | M₁.eRk {e} = 0} (fun x hx => hx.1)
      have z1 : M₁.eRk {e ∈ S | M₁.eRk {e} = 0} = 0 := by
        rw [eRk_eq_zero_iff']
        rintro x ⟨⟨-, hx⟩, hE⟩
        rw [eRk_eq_zero_iff'] at hx
        exact hx ⟨rfl, hE⟩
      have z2 : M₂.eRk (S \ {e ∈ S | M₁.eRk {e} = 0}) = 0 := by
        rw [eRk_eq_zero_iff']
        rintro x ⟨⟨hxS, hx⟩, hE⟩
        have : M₁.IsNonloop x := by
          rw [← eRk_singleton_eq_one_iff]
          have h0 : M₁.eRk {x} ≠ 0 := fun h0 => hx ⟨hxS, h0⟩
          exact le_antisymm (M₁.eRk_singleton_le x) (Order.one_le_iff_ne_zero.2 h0)
        have h2 := hcom x hxS this
        by_contra hl
        exact h2 ⟨hl, hE⟩
      rw [z1, z2] at h1
      have : k = 0 := by simpa using h1
      exact ⟨∅, by simp, by simp, by simp, by simp [this]⟩
    obtain ⟨e, heS, he1, he2⟩ := hcom
    have hcard : (S \ {e}).ncard = n := by
      rw [Set.ncard_sdiff_singleton_of_mem heS, hS]; rfl
    by_cases hdel : ∀ A ⊆ S \ {e}, (k : ℕ∞) ≤ M₁.eRk A + M₂.eRk ((S \ {e}) \ A)
    · obtain ⟨I, hI, h1⟩ := ih _ hcard M₁ M₂ k hdel
      exact ⟨I, hI.trans sdiff_subset, h1⟩
    push Not at hdel
    obtain ⟨A, hA, hAk⟩ := hdel
    obtain ⟨a1, ha1⟩ := exists_rk M₁ A
    obtain ⟨a2, ha2⟩ := exists_rk M₂ ((S \ {e}) \ A)
    rw [ha1, ha2] at hAk
    have hAk' : a1 + a2 < k := by exact_mod_cast hAk
    by_cases hcon : ∀ B ⊆ S \ {e},
        ((k - 1 : ℕ) : ℕ∞) ≤ (M₁ ／ {e}).eRk B + (M₂ ／ {e}).eRk ((S \ {e}) \ B)
    · obtain ⟨I, hI, h1, h2, h3⟩ := ih _ hcard _ _ _ hcon
      rw [he1.contractElem_indep_iff] at h1
      rw [he2.contractElem_indep_iff] at h2
      refine ⟨insert e I, ?_, h1.2, h2.2, ?_⟩
      · exact Set.insert_subset heS (hI.trans sdiff_subset)
      · rw [Set.ncard_insert_of_notMem h1.1, h3]; omega
    exfalso
    push Not at hcon
    obtain ⟨B, hB, hBk⟩ := hcon
    obtain ⟨b1, hb1⟩ := exists_rk (M₁ ／ {e}) B
    obtain ⟨b2, hb2⟩ := exists_rk (M₂ ／ {e}) ((S \ {e}) \ B)
    rw [hb1, hb2] at hBk
    have hBk' : b1 + b2 < k - 1 := by exact_mod_cast hBk
    have c1 := eRk_insert_le_contract M₁ he1 B
    have c2 := eRk_insert_le_contract M₂ he2 ((S \ {e}) \ B)
    have s1 := M₁.eRk_inter_add_eRk_union_le A (insert e B)
    have s2 := M₂.eRk_inter_add_eRk_union_le ((S \ {e}) \ A) (insert e ((S \ {e}) \ B))
    have h1 := h (A ∩ insert e B) (fun x hx => (hA hx.1).1)
    have h2 := h (A ∪ insert e B) (Set.union_subset (hA.trans sdiff_subset)
      (Set.insert_subset heS (hB.trans sdiff_subset)))
    have e1 : S \ (A ∩ insert e B) = ((S \ {e}) \ A) ∪ insert e ((S \ {e}) \ B) := by
      ext x
      have := @hA x
      have := @hB x
      by_cases hx : x = e <;> (simp_all; try tauto)
    have e2 : S \ (A ∪ insert e B) = ((S \ {e}) \ A) ∩ insert e ((S \ {e}) \ B) := by
      ext x
      have := @hA x
      have := @hB x
      by_cases hx : x = e <;> (simp_all; try tauto)
    rw [e1] at h1
    rw [e2] at h2
    obtain ⟨p1, hp1⟩ := exists_rk M₁ (A ∩ insert e B)
    obtain ⟨p2, hp2⟩ := exists_rk M₁ (A ∪ insert e B)
    obtain ⟨p3, hp3⟩ := exists_rk M₁ (insert e B)
    obtain ⟨q1, hq1⟩ := exists_rk M₂ (((S \ {e}) \ A) ∪ insert e ((S \ {e}) \ B))
    obtain ⟨q2, hq2⟩ := exists_rk M₂ (((S \ {e}) \ A) ∩ insert e ((S \ {e}) \ B))
    obtain ⟨q3, hq3⟩ := exists_rk M₂ (insert e ((S \ {e}) \ B))
    rw [hp1, hp2, hp3, ha1] at s1
    rw [hq1, hq2, hq3, ha2] at s2
    rw [hp1, hq1] at h1
    rw [hp2, hq2] at h2
    rw [hp3, hb1] at c1
    rw [hq3, hb2] at c2
    norm_cast at *
    omega

end Intersection

section Union

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- **Edmonds' matroid union theorem**, in the form used in the written proof. -/
theorem exists_disjoint_bases_or_deficient (M : ι → Matroid V) (r : ι → ℕ)
    (hr : ∀ i, (M i).eRank = r i) :
    (∃ B : ι → Set V, (∀ i, (M i).IsBase (B i)) ∧ Pairwise fun i j => Disjoint (B i) (B j)) ∨
      ∃ X : Set V, ((Xᶜ.ncard : ℕ∞) + ∑ i, (M i).eRk X) < ((∑ i, r i : ℕ) : ℕ∞) := by
  classical
  by_cases h : ∀ A ⊆ (Set.univ : Set ((_ : ι) × V)), ((∑ i, r i : ℕ) : ℕ∞) ≤
      (Matroid.sigma M).eRk A + ((freeOn (Set.univ : Set V)).comap
        (fun x : (_ : ι) × V => x.2)).eRk (Set.univ \ A)
  · left
    obtain ⟨I, -, h1, h2, h3⟩ := exists_common_indep _ _ rfl _ _ _ h
    rw [sigma_indep_iff] at h1
    have hinj := (comap_indep_iff.1 h2).2
    have hle : ∀ i, (Sigma.mk i ⁻¹' I).ncard ≤ r i := by
      intro i
      have := (h1 i).encard_le_eRank
      rw [hr, ← (Set.toFinite _).cast_ncard_eq] at this
      exact_mod_cast this
    have hsum : I.ncard = ∑ i, (Sigma.mk i ⁻¹' I).ncard := by
      have : I.toFinset = Finset.univ.sigma (fun i => (Sigma.mk i ⁻¹' I).toFinset) := by
        ext ⟨i, x⟩; simp
      rw [Set.ncard_eq_toFinset_card', this, Finset.card_sigma]
      simp [Set.ncard_eq_toFinset_card']
    have heq : ∀ i, (Sigma.mk i ⁻¹' I).ncard = r i := by
      intro i
      by_contra hne
      have := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hle i)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
      omega
    refine ⟨fun i => (fun x : V => (⟨i, x⟩ : (_ : ι) × V)) ⁻¹' I, fun i => ?_, fun i j hij => ?_⟩
    · apply (h1 i).isBase_of_eRk_ge (Set.toFinite _)
      rw [(h1 i).eRk_eq_encard, hr, ← (Set.toFinite _).cast_ncard_eq, heq i]
    · beta_reduce
      rw [Set.disjoint_left]
      intro x hx hx'
      have := hinj hx hx' rfl
      exact hij (congrArg Sigma.fst this)
  · right
    push Not at h
    obtain ⟨A, -, hA⟩ := h
    refine ⟨((fun x : (_ : ι) × V => x.2) '' Aᶜ)ᶜ, lt_of_le_of_lt ?_ hA⟩
    rw [compl_compl, add_comm]
    have hc : Set.univ \ A = Aᶜ := by ext; simp
    rw [hc, eRk_comap, eRk_freeOn (Set.subset_univ _), (Set.toFinite _).cast_ncard_eq]
    gcongr
    choose J hJ using fun i => (M i).exists_isBasis' ((fun x : (_ : ι) × V => x.2) '' Aᶜ)ᶜ
    have hind : (Matroid.sigma M).Indep (Set.univ.sigma J) := by
      rw [sigma_indep_iff]; intro i; simpa using (hJ i).indep
    have hsub : Set.univ.sigma J ⊆ A := by
      rintro ⟨i, x⟩ hx
      by_contra hxA
      exact (hJ i).subset (by simpa using hx) ⟨⟨i, x⟩, hxA, rfl⟩
    have := hind.encard_le_eRk_of_subset hsub
    refine le_trans (le_of_eq ?_) this
    have e1 : ∀ i, (M i).eRk ((fun x : (_ : ι) × V => x.2) '' Aᶜ)ᶜ = ((J i).ncard : ℕ∞) := by
      intro i; rw [← (hJ i).encard_eq_eRk, (Set.toFinite _).cast_ncard_eq]
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← (Set.toFinite _).cast_ncard_eq,
      Set.ncard_eq_toFinset_card']
    have : (Set.univ.sigma J).toFinset = Finset.univ.sigma (fun i => (J i).toFinset) := by
      ext ⟨i, x⟩; simp
    rw [this, Finset.card_sigma]
    simp [Set.ncard_eq_toFinset_card', Nat.cast_sum]

end Union

end MatroidBasisMatching
