import Conjectures.ThinPartitionsOnOmega.Martin
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.NAry

/-!
# Thin subsets of the finitary coarse space of a permutation group

The definitions of Section 1 of the written proof, the bound (2.1) for the `F`-classes, and
Theorem 1.
-/

open Set
open Cardinal hiding univ

namespace ThinPartitionsOnOmega

/-! ### Definitions -/

/-- The finitary coarse structure `𝓔_G` on `ω` induced by a group `G` of permutations. Its members
contain the diagonal and are contained in `{(x, y) : y = x or y ∈ F x} ∪ (B × B)` for some finite
sets `F ⊆ G` and `B ⊆ ω`. -/
def coarse (G : Subgroup (Equiv.Perm ℕ)) : Set (Set (ℕ × ℕ)) :=
  {E | (∀ x, (x, x) ∈ E) ∧ ∃ F : Finset (Equiv.Perm ℕ), (F : Set (Equiv.Perm ℕ)) ⊆ G ∧
    ∃ B : Finset ℕ, E ⊆ {p | p.2 = p.1 ∨ ∃ g ∈ F, p.2 = g p.1} ∪ (B : Set ℕ) ×ˢ (B : Set ℕ)}

/-- `E(x) = {y : (x, y) ∈ E}`. -/
def ball (E : Set (ℕ × ℕ)) (x : ℕ) : Set ℕ := {y | (x, y) ∈ E}

/-- The set `T` is `m`-thin in `(ω, 𝓔_G)` if for every `E ∈ 𝓔_G` all but finitely many `x ∈ T`
satisfy `|E(x) ∩ T| ≤ m`. A thin set is a `1`-thin set. -/
def IsThin (G : Subgroup (Equiv.Perm ℕ)) (m : ℕ) (T : Set ℕ) : Prop :=
  ∀ E ∈ coarse G, {x | x ∈ T ∧ ¬ (ball E x ∩ T).encard ≤ m}.Finite

/-- The set `T` is a union of `n` thin sets. -/
def IsUnionOfThin (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) (T : Set ℕ) : Prop :=
  ∃ P : Fin n → Set ℕ, (∀ i, IsThin G 1 (P i)) ∧ T = ⋃ i, P i

/-- For a finite `F ⊆ G` the set `{(x, y) : y = x or y ∈ F x}` belongs to `𝓔_G`. -/
theorem mem_coarse {G : Subgroup (Equiv.Perm ℕ)} {F : Finset (Equiv.Perm ℕ)}
    (hF : (F : Set (Equiv.Perm ℕ)) ⊆ G) :
    {p : ℕ × ℕ | p.2 = p.1 ∨ ∃ g ∈ F, p.2 = g p.1} ∈ coarse G :=
  ⟨fun _ => .inl rfl, F, hF, ∅, subset_union_left⟩

/-! ### The `F`-classes -/

section Classes

variable {G : Subgroup (Equiv.Perm ℕ)} {T : Set ℕ}

/-- The points `x` and `y` of `T` are joined in the graph `Γ_F`. (Loops are allowed.) -/
def Adj (F : Finset G) (x y : T) : Prop := ∃ g ∈ F, (y : ℕ) = g.1 x ∨ (x : ℕ) = g.1 y

variable (T) in
/-- The points `x` and `y` lie in one `F`-class, that is, in one component of `Γ_F`. -/
def classes (F : Finset G) : Setoid T := Relation.EqvGen.setoid (Adj F)

/-- The points that can be reached from `x` by at most `k` steps in `Γ_F`. -/
def reach (F : Finset G) (x : T) : ℕ → Set T
  | 0 => {x}
  | k + 1 => reach F x k ∪ {y | ∃ z ∈ reach F x k, Adj F z y}

/-- The points that can be reached by at most `k` steps are in `F' x`, where the finite set
`F' ⊆ G` does not depend on `x`. -/
theorem reach_subset (F : Finset G) (k : ℕ) : ∃ W : Finset (Equiv.Perm ℕ),
    (W : Set (Equiv.Perm ℕ)) ⊆ G ∧ ∀ x y : T, y ∈ reach F x k → ∃ g ∈ W, (y : ℕ) = g x := by
  classical
  induction k with
  | zero =>
    refine ⟨{1}, by simp [G.one_mem], ?_⟩
    rintro x y rfl
    exact ⟨1, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨W, hW, h⟩ := ih
    refine ⟨W ∪ (Finset.image₂ (fun (g : G) w => g.1 * w) F W ∪
      Finset.image₂ (fun (g : G) w => g.1⁻¹ * w) F W), ?_, ?_⟩
    · intro g hg
      simp only [Finset.coe_union, Finset.coe_image₂, mem_union, mem_image2] at hg
      rcases hg with hg | ⟨a, -, w, hw, rfl⟩ | ⟨a, -, w, hw, rfl⟩
      · exact hW hg
      · exact G.mul_mem a.2 (hW hw)
      · exact G.mul_mem (G.inv_mem a.2) (hW hw)
    · rintro x y (hy | ⟨z, hz, a, ha, hy⟩)
      · obtain ⟨g, hg, h'⟩ := h x y hy
        exact ⟨g, Finset.mem_union_left _ hg, h'⟩
      · obtain ⟨w, hw, hz⟩ := h x z hz
        rcases hy with hy | hy
        · exact ⟨a.1 * w, Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image₂_of_mem ha hw)), by rw [hy, hz]; rfl⟩
        · refine ⟨a.1⁻¹ * w, Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image₂_of_mem ha hw)), ?_⟩
          rw [Equiv.Perm.mul_apply, ← hz, hy, ← Equiv.Perm.mul_apply, inv_mul_cancel]
          rfl

theorem reach_mono (F : Finset G) (x : T) : Monotone (reach F x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem reach_finite (F : Finset G) (x : T) (k : ℕ) : (reach F x k).Finite := by
  obtain ⟨W, -, h⟩ := reach_subset (T := T) F k
  refine Finite.of_finite_image ((W.finite_toSet.image fun g => g x.1).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨g, hg, h'⟩ := h x y hy
  exact ⟨g, hg, h'.symm⟩

/-- If a step adds nothing, then the whole class has been reached. -/
theorem class_subset_of_eq {F : Finset G} {x : T} {k : ℕ} (h : reach F x (k + 1) = reach F x k) :
    {y | classes T F x y} ⊆ reach F x k := by
  have h1 : ∀ a b, Adj F a b → a ∈ reach F x k → b ∈ reach F x k := fun a b hab ha =>
    h ▸ (.inr ⟨a, ha, hab⟩ : b ∈ reach F x (k + 1))
  have h2 : ∀ a b, Relation.EqvGen (Adj F) a b → (a ∈ reach F x k ↔ b ∈ reach F x k) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      exact ⟨h1 a b hab, h1 b a (by obtain ⟨g, hg, h⟩ := hab; exact ⟨g, hg, h.symm⟩)⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact fun y hy => (h2 x y hy).mp (reach_mono F x k.zero_le rfl)

theorem lt_ncard_reach {F : Finset G} {x : T} (k : ℕ)
    (h : ∀ j < k, reach F x (j + 1) ≠ reach F x j) : k < (reach F x k).ncard := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    refine (Nat.succ_le_of_lt (ih fun j hj => h j (hj.trans k.lt_succ_self))).trans_lt ?_
    exact ncard_lt_ncard ((reach_mono F x k.le_succ).lt_of_ne (h k k.lt_succ_self).symm)
      (reach_finite _ _ _)

/-- If at most `m` points are reached by `m` steps, then these points contain the class. -/
theorem class_subset {F : Finset G} {x : T} {m : ℕ} (h : (reach F x m).ncard ≤ m) :
    {y | classes T F x y} ⊆ reach F x m := by
  by_contra h'
  refine (lt_ncard_reach m fun j hj he => h' ?_).not_ge h
  exact (class_subset_of_eq he).trans (reach_mono F x hj.le)

/-- (2.1): if `T` is `m`-thin, then all `F`-classes are finite, and only finitely many points lie
in `F`-classes with more than `m` points. -/
theorem classSystem {m : ℕ} (hT : IsThin G m T) : ClassSystem m (classes (G := G) T) := by
  have hbad : ∀ F : Finset G, {x : T | m < (reach F x m).ncard}.Finite := by
    intro F
    obtain ⟨W, hW, h⟩ := reach_subset (T := T) F m
    refine Finite.of_finite_image ((hT _ (mem_coarse hW)).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, fun hle => not_le.mpr (show m < (reach F x m).ncard from hx) ?_⟩
    have h1 : Subtype.val '' reach F x m ⊆
        ball {p : ℕ × ℕ | p.2 = p.1 ∨ ∃ g ∈ W, p.2 = g p.1} x ∩ T := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨.inr (h x y hy), y.2⟩
    have h2 := (encard_le_encard h1).trans hle
    rw [Subtype.val_injective.encard_image, ← (reach_finite F x m).cast_ncard_eq] at h2
    exact_mod_cast h2
  refine ⟨fun F F' hF x y h => ?_, fun F x => ?_, fun F => (hbad F).subset fun x hx => ?_⟩
  · exact Relation.EqvGen.mono (r := Adj F) (p := Adj F')
      (fun a b ⟨g, hg, h⟩ => ⟨g, hF hg, h⟩) x y h
  · by_cases h : ∃ y, classes T F x y ∧ (reach F y m).ncard ≤ m
    · obtain ⟨y, hxy, hy⟩ := h
      refine (reach_finite F y m).subset fun z hz => class_subset hy ?_
      exact (classes T F).trans ((classes T F).symm hxy) hz
    · refine (hbad F).subset fun y hy => ?_
      by_contra h'
      exact h ⟨y, hy, not_lt.mp h'⟩
  · by_contra h
    have h : (reach F x m).ncard ≤ m := not_lt.mp h
    exact (((ncard_le_ncard (class_subset h) (reach_finite F x m)).trans h).trans_lt hx).false

end Classes

/-- **Theorem 1.** Let `κ` be an infinite cardinal such that `MA_κ(σ-linked)` holds, and let `G` be
a group of permutations of `ω` of cardinality at most `κ`. Then every `m`-thin set in `(ω, 𝓔_G)`,
`m ≥ 1`, is a union of `m` thin sets. -/
theorem isUnionOfThin_of_martin {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hMA : MartinSigmaLinked κ)
    (G : Subgroup (Equiv.Perm ℕ)) (hG : #G ≤ κ) {m : ℕ} (hm : 1 ≤ m) {T : Set ℕ}
    (hT : IsThin G m T) : IsUnionOfThin G m T := by
  classical
  obtain ⟨f, hf⟩ := exists_colouring (classSystem hT) hm hκ hG hMA
  refine ⟨fun i => {x | ∃ h : x ∈ T, f ⟨x, h⟩ = i}, ?_, ?_⟩
  · rintro i E ⟨-, F, hF, B, hE⟩
    let F₀ : Finset G := F.subtype (· ∈ G)
    refine (B.finite_toSet.union ((hf F₀).image Subtype.val)).subset ?_
    rintro x ⟨⟨hx, hxi⟩, hbad⟩
    by_contra hx'
    rw [mem_union, not_or] at hx'
    have key : ∀ y ∈ ball E x ∩ {x | ∃ h : x ∈ T, f ⟨x, h⟩ = i}, y = x := by
      rintro y ⟨hy, hyT, hyi⟩
      by_contra hne
      rcases hE hy with (h | ⟨g, hg, h⟩) | h
      · exact hne h
      · refine hx'.2 ⟨⟨x, hx⟩, ⟨⟨y, hyT⟩, by simpa using hne, ?_, hyi.trans hxi.symm⟩, rfl⟩
        exact .rel _ _ ⟨⟨g, hF hg⟩, Finset.mem_subtype.mpr hg, .inl h⟩
      · exact hx'.1 h.1
    refine hbad ?_
    rw [Nat.cast_one, encard_le_one_iff]
    exact fun a b ha hb => (key a ha).trans (key b hb).symm
  · ext x
    simp

end ThinPartitionsOnOmega
