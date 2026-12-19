module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraPatch.lean
-- Import paths adapted for the shared package.

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
Section 4.1. A deterministic version of the patch argument.
Take the new points on the vertical axis. A finite family of forbidden
linear relations suffices to control all nonzero targets simultaneously.
-/

@[expose] public section

open Finset

namespace Erdos66

/-- Evaluation can be made faithful on a fixed family of linear forms as long
as there are fewer forms than elements of the coefficient field. -/
theorem exists_faithful_evaluation {J F V : Type*} [Fintype J] [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] (f : J → Module.Dual F V)
    (hc : Fintype.card J < Fintype.card F) :
    ∃ z : V, ∀ i, f i z = 0 → f i = 0 := by
  classical
  let I := {i : J // f i ≠ 0}
  let p := fun i : I ↦ LinearMap.ker (f i.val)
  have hne (i : I) : p i ≠ ⊤ := fun e ↦ i.property (LinearMap.ker_eq_top.mp e)
  have hc' := (Fintype.card_le_of_injective (fun i : I ↦ i.val) Subtype.val_injective).trans_lt hc
  have hcard : (univ : Finset I).card < ENat.card F := by
    rw [card_univ, ENat.card_eq_coe_fintype_card]
    exact_mod_cast hc'
  obtain ⟨z, hz⟩ := Set.ssubset_univ_iff_nonempty_compl.mp
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt univ p hne hcard)
  refine ⟨z, fun i hi ↦ ?_⟩
  by_contra h
  exact hz (Set.mem_iUnion.mpr ⟨⟨i, h⟩, Set.mem_iUnion.mpr ⟨mem_univ _, hi⟩⟩)

namespace Patch

variable {R I F : Type*} [Field F]

noncomputable def form (q : R × Bool) : Module.Dual F (R → F) :=
  if q.2 then LinearMap.proj q.1 else -(LinearMap.proj q.1)

theorem form_opposite (q : R × Bool) (z : R → F) :
    form (q.1, !q.2) z = -form q z := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [form]

section Probe
variable [DecidableEq R]

def probe (F : Type*) [Field F] (q : R × Bool) (i : R) : F :=
  if i = q.1 then (if q.2 then 1 else -1) else 0

theorem at_self (q : R × Bool) : form q (probe F q) = 1 := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [form, probe]

theorem at_other {q r : R × Bool} (hne : r.1 ≠ q.1) : form r (probe F q) = 0 := by
  unfold form
  split <;> simp [probe, hne]

theorem at_distinct {q r : R × Bool} (hne : r ≠ q) :
    form r (probe F q) = 0 ∨ form r (probe F q) = -1 := by
  by_cases h : r.1 = q.1
  · right
    rcases q with ⟨i, b⟩
    rcases r with ⟨j, d⟩
    change j = i at h
    subst j
    cases b <;> cases d <;> simp_all [form, probe]
  · exact Or.inl (at_other h)

end Probe

theorem forms_injective (h2 : (2 : F) ≠ 0) :
    Function.Injective (form (R := R) (F := F)) := by
  classical
  intro q r h
  by_contra hne
  have he : form q (probe F r) = 1 := by rw [h, at_self]
  rcases at_distinct (F := F) hne with hz | hn
  · exact zero_ne_one (hz.symm.trans he)
  · exact h2 (by rw [one_add_one_eq_two.symm, ← eq_neg_iff_add_eq_zero]; exact he.symm.trans hn)

/-- Equal formal two-term sums either cancel or have the same two indices. -/
theorem formal_pair {q r s t : R × Bool} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (h4 : (4 : F) ≠ 0) (h : form (F := F) q + form r = form s + form t)
    (hn : form (F := F) q + form r ≠ 0) : q = s ∨ q = t := by
  classical
  by_contra hc
  obtain ⟨hqs, hqt⟩ := not_or.mp hc
  have he := DFunLike.congr_fun h (probe F q)
  rw [LinearMap.add_apply, LinearMap.add_apply, at_self] at he
  have hr : form r (probe F q) = 0 ∨ form r (probe F q) = 1 := by
    by_cases e : r.1 = q.1
    · right
      rcases q with ⟨i, b⟩
      rcases r with ⟨j, d⟩
      change j = i at e
      subst j
      cases b <;> cases d <;> simp_all [form, probe]
    · exact Or.inl (at_other e)
  rcases hr with hr | hr <;>
    rcases at_distinct (F := F) (Ne.symm hqs) with hs | hs <;>
      rcases at_distinct (F := F) (Ne.symm hqt) with ht | ht <;>
        rw [hr, hs, ht] at he
  all_goals
    first
    | exact (one_ne_zero : (1 : F) ≠ 0) (by linear_combination he)
    | exact h2 (by linear_combination he)
    | exact h3 (by linear_combination he)
    | exact h4 (by linear_combination he)

abbrev Tests (R I : Type*) :=
  (R × Bool) ⊕ ((R × Bool) × (R × Bool)) ⊕
    ((R × Bool) × (R × Bool) × (R × Bool) × (R × Bool)) ⊕
    ((R × Bool) × (R × Bool) × (R × Bool) × I × I × I)

noncomputable def relation (A : I → F) : Tests R I → Module.Dual F (R → F)
  | .inl q => form q
  | .inr (.inl (q, r)) => form q - form r
  | .inr (.inr (.inl (q, r, s, t))) => (form q + form r) - (form s + form t)
  | .inr (.inr (.inr (q, r, s, i, j, l))) =>
    (A j - A l) • form q + (A l - A i) • form r + (A i - A j) • form s

structure Good (A : I → F) (z : R → F) : Prop where
  nz : ∀ q, form q z ≠ 0
  inj : Function.Injective (fun q ↦ form q z)
  pair : ∀ q r s t, form q z + form r z = form s z + form t z →
    form q z + form r z ≠ 0 → q = s ∨ q = t
  triple : ∀ q r s, q.1 ≠ r.1 → q.1 ≠ s.1 → ∀ i j l, A j ≠ A l →
    (A j - A l) * form q z + (A l - A i) * form r z + (A i - A j) * form s z ≠ 0

theorem exists_good [Fintype R] [Fintype I] [Fintype F] (A : I → F)
    (hc : Fintype.card (Tests R I) < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (h4 : (4 : F) ≠ 0) : ∃ z : R → F, Good A z := by
  classical
  obtain ⟨z, hz⟩ := exists_faithful_evaluation (relation (R := R) A) hc
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro q he
    have h : form q = (0 : Module.Dual F (R → F)) := hz (.inl q) he
    exact one_ne_zero (by rw [← at_self (F := F) q, h]; rfl)
  · intro q r he
    have h : form q - form r = (0 : Module.Dual F (R → F)) :=
      hz (.inr (.inl (q, r))) (sub_eq_zero.mpr he)
    exact forms_injective h2 (sub_eq_zero.mp h)
  · intro q r s t he hn
    have h : (form q + form r) - (form s + form t) = (0 : Module.Dual F (R → F)) :=
      hz (.inr (.inr (.inl (q, r, s, t)))) (sub_eq_zero.mpr he)
    exact formal_pair h2 h3 h4 (sub_eq_zero.mp h)
      (fun h0 ↦ hn (DFunLike.congr_fun h0 z))
  · intro q r s hqr hqs i j l hne he
    have h := hz (.inr (.inr (.inr (q, r, s, i, j, l)))) he
    have e := DFunLike.congr_fun h (probe F q)
    have hzero : A j - A l = 0 := by
      simpa only [relation, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, at_self,
        at_other hqr.symm, at_other hqs.symm, mul_one, mul_zero, add_zero,
        LinearMap.zero_apply] using e
    exact hne (sub_eq_zero.mp hzero)

section Bounds
variable {A : I → F} {z : R → F}

/-- At most two signed patch points can contribute as the first point of
a patch-patch sum at a nonzero vertical target. -/
theorem Good.pair_bound (h : Good A z) (b : F) (hb : b ≠ 0)
    (s : Finset (R × Bool)) (hs : ∀ q ∈ s, ∃ r, form q z + form r z = b) :
    s.card ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨q, hq⟩
  · simp [he]
  obtain ⟨r, hr⟩ := hs q hq
  refine (card_le_card (t := {q, r}) ?_).trans card_le_two
  intro x hx
  obtain ⟨y, hy⟩ := hs x hx
  exact mem_insert.mpr ((h.pair x y q r (hy.trans hr.symm) (hy ▸ hb)).imp_right
    (fun e ↦ mem_singleton.mpr e))

/-- On a fixed nonvertical target, at most two keys, hence at most four
signed points, can connect to any of the ordinary parabolas. -/
theorem Good.mixed_bound (h : Good A z) (x b : F) (s : Finset (R × Bool))
    (hs : ∀ q ∈ s, ∃ i, form q z + x * A i = b) : s.card ≤ 4 := by
  classical
  have hkeys : (s.image Prod.fst).card ≤ 2 := by
    by_contra! hc
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.mp hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
    obtain ⟨i, hi⟩ := hs q hq
    obtain ⟨j, hj⟩ := hs r hr
    obtain ⟨l, hl⟩ := hs t ht
    have hne : A j ≠ A l := by
      intro e
      rw [e] at hj
      exact hvw (congrArg Prod.fst (h.inj (add_right_cancel (hj.trans hl.symm))))
    apply h.triple q r t huv huw i j l hne
    rw [eq_sub_of_add_eq hi, eq_sub_of_add_eq hj, eq_sub_of_add_eq hl]
    ring
  have hsub : s ⊆ s.image Prod.fst ×ˢ (univ : Finset Bool) := by
    intro q hq
    exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_univ _⟩
  have hl := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_bool] at hl
  omega

end Bounds

section Slopes
variable [LinearOrder I]

/-- The same key is used at both ends of an unordered pair of slopes. -/
def orient (q : I × I) : (I × I) × Bool :=
  if q.1 < q.2 then (q, true) else (q.swap, false)

theorem orient_injective : Function.Injective (orient (I := I)) := by
  intro q r e
  unfold orient at e
  split at e <;> split at e <;> simp_all

theorem orient_swap (q : I × I) (hq : q.1 ≠ q.2) :
    orient q.swap = ((orient q).1, !(orient q).2) := by
  rcases lt_or_gt_of_ne hq with h | h
  · simp [orient, h, h.not_gt]
  · simp [orient, h, h.not_gt]

noncomputable def value (z : I × I → F) (q : I × I) : F := form (orient q) z

variable {A : I → F} {z : I × I → F}

theorem value_swap (z : I × I → F) (q : I × I) (hq : q.1 ≠ q.2) :
    value z q.swap = -value z q := by
  unfold value
  rw [orient_swap q hq, form_opposite]

theorem Good.value_injective (h : Good A z) : Function.Injective (value z) :=
  h.inj.comp orient_injective

theorem Good.zero_iff (h : Good A z) (q r : I × I) (hq : q.1 ≠ q.2) :
    value z q + value z r = 0 ↔ r = q.swap := by
  rw [add_comm, ← eq_neg_iff_add_eq_zero, ← value_swap z q hq, h.value_injective.eq_iff]

theorem Good.vertical_bound (h : Good A z) (b : F) (hb : b ≠ 0)
    (s : Finset (I × I)) (hs : ∀ q ∈ s, ∃ r, value z q + value z r = b) :
    s.card ≤ 2 := by
  classical
  rw [← card_image_of_injective s orient_injective]
  apply h.pair_bound b hb
  intro q hq
  obtain ⟨q, hmem, rfl⟩ := mem_image.mp hq
  obtain ⟨r, hr⟩ := hs q hmem
  exact ⟨orient r, hr⟩

theorem Good.ordinary_bound (h : Good A z) (x b : F) (s : Finset (I × I))
    (hs : ∀ q ∈ s, ∃ i, value z q + x * A i = b) : s.card ≤ 4 := by
  classical
  rw [← card_image_of_injective s orient_injective]
  apply h.mixed_bound x b
  intro q hq
  obtain ⟨q, hmem, rfl⟩ := mem_image.mp hq
  exact hs q hmem

end Slopes

/-- The size threshold depends only on the number of slopes, uniformly in A. -/
theorem exists_vertical_patch {m p : ℕ} [Fact p.Prime] (hp : 4 < p)
    (hc : Fintype.card (Tests (Fin m × Fin m) (Fin m)) < p) (A : Fin m → ZMod p) :
    ∃ z : Fin m × Fin m → ZMod p, Good A z := by
  have hn (j : ℕ) (hj : 0 < j) (hj' : j ≤ 4) : (j : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hj (hj'.trans_lt hp))
  apply exists_good A
  · rwa [ZMod.card]
  · simpa using hn 2 (by decide) (by decide)
  · simpa using hn 3 (by decide) (by decide)
  · simpa using hn 4 (by decide) (by decide)

end Patch
end Erdos66
