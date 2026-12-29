import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# Growth of sumsets in finite abelian groups

If `A` contains `0` and generates a finite abelian group, and `S + A` is not the whole group for a
nonempty set `S`, then `|S + A| ≥ |S| + |A| / 2`. This is a theorem of Olson; the proof uses
Hamidoune's atoms.
-/

namespace BbkNonnegativeNumerators

open Finset Pointwise

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

omit [Fintype H] in
theorem subset_add_of_zero_mem {A : Finset H} (h0 : (0 : H) ∈ A) (X : Finset H) : X ⊆ X + A :=
  fun x hx => by simpa using add_mem_add hx h0

/-- An extremal set `M` of least size is disjoint from its other translates, which gives the
bound for `M`. -/
theorem card_le_of_atom {A M : Finset H} (h0 : (0 : H) ∈ A)
    (hgen : AddSubmonoid.closure (A : Set H) = ⊤) (hM : M.Nonempty) (hMA : M + A ≠ univ)
    (hmin : ∀ X : Finset H, X.Nonempty → X + A ≠ univ → #(M + A) + #X ≤ #(X + A) + #M)
    (hatom : ∀ X : Finset H, X.Nonempty → X + A ≠ univ → #(X + A) + #M ≤ #(M + A) + #X →
      #M ≤ #X)
    (hdual : #M + #(M + A) ≤ Fintype.card H) :
    #A + 2 * #M ≤ 2 * #(M + A) := by
  have hsub := card_le_card (subset_add_of_zero_mem h0 M)
  have key : ∀ g : H, (M ∩ (M + {g})).Nonempty → M + {g} = M := by
    intro g hI
    by_contra hne
    set M' := M + {g} with hM'
    have hcard : #M' = #M := card_add_singleton M g
    have hcardA : #(M' + A) = #(M + A) := by
      rw [hM', add_right_comm, card_add_singleton]
    have hIlt : #(M ∩ M') < #M := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
      exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hcard.le).symm
    have hIA : (M ∩ M') + A ≠ univ := fun h => hMA (by
      rw [← univ_subset_iff, ← h]
      exact add_subset_add_right inter_subset_left)
    have h1 : #((M ∩ M') + A) + #((M ∪ M') + A) ≤ 2 * #(M + A) := by
      have h2 : #((M ∩ M') + A) ≤ #((M + A) ∩ (M' + A)) := card_le_card inter_add_subset
      rw [union_add]
      have h3 := card_inter_add_card_union (M + A) (M' + A)
      omega
    have h4 := card_inter_add_card_union M M'
    have h5 : #(M + A) + #(M ∩ M') < #((M ∩ M') + A) + #M := by
      by_contra! h
      exact absurd (hatom _ hI hIA h) (by omega)
    by_cases hU : (M ∪ M') + A = univ
    · rw [hU, card_univ] at h1
      omega
    · have h6 := hmin _ (hM.mono subset_union_left) hU
      omega
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ A, M + {a} ≠ M := by
    by_contra! hall
    let T : AddSubmonoid H :=
      { carrier := {g | M + {g} = M}
        zero_mem' := by
          change M + {0} = M
          rw [singleton_zero, add_zero]
        add_mem' := by
          intro g h hg hh
          change M + {g + h} = M
          rw [← singleton_add_singleton, ← add_assoc, hg, hh] }
    have hT : T = ⊤ := top_le_iff.1 (hgen ▸ AddSubmonoid.closure_le.2 hall)
    obtain ⟨m, hm⟩ := hM
    refine hMA (univ_subset_iff.1 fun g _ => subset_add_of_zero_mem h0 M ?_)
    have h1 : M + {g - m} = M := by
      have : g - m ∈ T := hT ▸ AddSubmonoid.mem_top _
      exact this
    rw [← h1]
    simpa using add_mem_add hm (mem_singleton_self (g - m))
  have hdisj : Disjoint M (M + {a}) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun h => hne (key a h)
  have h1 : #M + #(M + {a}) ≤ #(M + A) := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (subset_add_of_zero_mem h0 M)
      (add_subset_add_left (singleton_subset_iff.2 ha)))
  have h2 : #(M + {a}) = #M := card_add_singleton M a
  have h3 : #A ≤ #(M + A) := card_le_card_add_left hM
  omega

omit [Fintype H] in
theorem closure_neg_eq_top {A : Finset H} (hgen : AddSubmonoid.closure (A : Set H) = ⊤) :
    AddSubmonoid.closure ((-A : Finset H) : Set H) = ⊤ := by
  have h : ∀ g ∈ AddSubmonoid.closure (A : Set H),
      -g ∈ AddSubmonoid.closure ((-A : Finset H) : Set H) := by
    intro g hg
    induction hg using AddSubmonoid.closure_induction with
    | mem g hg => exact AddSubmonoid.subset_closure (by simpa using hg)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [neg_add]
      exact add_mem ha hb
  refine (AddSubmonoid.eq_top_iff' _).2 fun g => ?_
  have := h (-g) (hgen ▸ AddSubmonoid.mem_top _)
  rwa [neg_neg] at this

/-- `|S + A| ≥ |S| + |A| / 2`, unless `S + A` is everything. -/
theorem card_add_ge {A : Finset H} (h0 : (0 : H) ∈ A)
    (hgen : AddSubmonoid.closure (A : Set H) = ⊤) {S : Finset H} (hS : S.Nonempty)
    (hSA : S + A ≠ univ) : #A + 2 * #S ≤ 2 * #(S + A) := by
  let N := Fintype.card H
  let T : Finset (Finset H × Finset H) :=
    (({A, -A} : Finset (Finset H)) ×ˢ univ).filter fun p => p.2.Nonempty ∧ p.2 + p.1 ≠ univ
  let g : Finset H × Finset H → ℕ := fun p => (#(p.2 + p.1) - #p.2) * (N + 1) + #p.2
  have hT : (A, S) ∈ T := by simp [T, hS, hSA]
  obtain ⟨⟨C, M⟩, hCM, hle⟩ := exists_min_image T g ⟨_, hT⟩
  have hC : ∀ C X, (C, X) ∈ T ↔ (C = A ∨ C = -A) ∧ X.Nonempty ∧ X + C ≠ univ := by
    intro C X
    simp [T]
  obtain ⟨hC1, hM, hMC⟩ := (hC C M).1 hCM
  have hC0 : ∀ C, C = A ∨ C = -A → (0 : H) ∈ C := by
    rintro C (rfl | rfl)
    · exact h0
    · simpa using h0
  have hCgen : AddSubmonoid.closure (C : Set H) = ⊤ := by
    rcases hC1 with rfl | rfl
    · exact hgen
    · exact closure_neg_eq_top hgen
  -- minimality of the pair `(growth, size)`
  have hmin : ∀ C' X, (C', X) ∈ T → #(M + C) + #X ≤ #(X + C') + #M ∧
      (#(X + C') + #M ≤ #(M + C) + #X → #M ≤ #X) := by
    intro C' X hX
    have h1 : (#(M + C) - #M) * (N + 1) + #M ≤ (#(X + C') - #X) * (N + 1) + #X := by
      have := hle _ hX
      simpa only [g] using this
    have h2 := card_le_card (subset_add_of_zero_mem (hC0 C hC1) M)
    have h3 := card_le_card (subset_add_of_zero_mem (hC0 C' ((hC C' X).1 hX).1) X)
    have h4 : #X ≤ N := card_le_univ X
    constructor
    · by_contra! h
      have h5 : #(X + C') - #X + 1 ≤ #(M + C) - #M := by omega
      have h6 := Nat.mul_le_mul_right (N + 1) h5
      rw [Nat.add_mul] at h6
      omega
    · intro h
      have h5 : #(X + C') - #X ≤ #(M + C) - #M := by omega
      have h6 := Nat.mul_le_mul_right (N + 1) h5
      omega
  have hbound := card_le_of_atom (hC0 C hC1) hCgen hM hMC
    (fun X hX hXC => (hmin C X ((hC C X).2 ⟨hC1, hX, hXC⟩)).1)
    (fun X hX hXC => (hmin C X ((hC C X).2 ⟨hC1, hX, hXC⟩)).2) (by
      -- the complement of `M + C` for the set `-C`
      have hsub : (M + C)ᶜ + -C ⊆ Mᶜ := by
        intro y hy
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hy
        rw [mem_compl] at hu ⊢
        intro h
        refine hu ?_
        have := add_mem_add h (mem_neg'.1 hv)
        simpa using this
      have hmem : (-C, (M + C)ᶜ) ∈ T := by
        refine (hC _ _).2 ⟨?_, ?_, ?_⟩
        · rcases hC1 with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_neg A)
        · rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
          exact hMC
        · intro h
          obtain ⟨m, hm⟩ := hM
          exact mem_compl.1 (hsub (h ▸ mem_univ m)) hm
      have h1 := card_le_card hsub
      have h2 := card_compl_add_card M
      have h3 := card_compl_add_card (M + C)
      have h4 := (hmin _ _ hmem).2 (by omega)
      omega)
  have hcard : #C = #A := by
    rcases hC1 with rfl | rfl
    · rfl
    · exact card_neg _
  have := (hmin A S hT).1
  omega

/-- The sums of at most `t` elements of `A`, if `0 ∈ A`. -/
def reach (A : Finset H) : ℕ → Finset H
  | 0 => {0}
  | t + 1 => reach A t + A

/-- If `2 c ≤ |A| + 1`, then `t` steps reach at least `1 + t c` elements or the whole group. -/
theorem card_reach {A : Finset H} (h0 : (0 : H) ∈ A)
    (hgen : AddSubmonoid.closure (A : Set H) = ⊤) {c : ℕ} (hc : 2 * c ≤ #A + 1) (t : ℕ) :
    reach A t = univ ∨ 1 + t * c ≤ #(reach A t) := by
  induction t with
  | zero => right; simp [reach]
  | succ t ih =>
    by_cases h : reach A (t + 1) = univ
    · exact Or.inl h
    · right
      have hne : ∀ t, (0 : H) ∈ reach A t := by
        intro t
        induction t with
        | zero => simp [reach]
        | succ t ih =>
          have := add_mem_add ih h0
          rwa [add_zero] at this
      have h1 := card_add_ge h0 hgen ⟨0, hne t⟩ h
      have h2 : 1 + t * c ≤ #(reach A t) := by
        refine ih.resolve_left fun h3 => h ?_
        rw [← univ_subset_iff, ← h3]
        exact subset_add_of_zero_mem h0 _
      change 1 + (t + 1) * c ≤ #(reach A t + A)
      rw [Nat.add_mul]
      omega

end BbkNonnegativeNumerators
