import Conjectures.ShatteredMatchings.Separable
import Mathlib.Combinatorics.Compactness
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Zorn

/-!
# Posets of finite width: incomparability, stable sets and ends

Basic definitions for the proof that every poset of finite width has a spine. All sets are subsets
of one ambient partially ordered type `P`, and a poset is a subset `Q : Set P`. Statements about
the reversed order are obtained from `Pᵒᵈ`.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

/-- The poset is a union of finitely many chains (the colour classes of `c`). -/
class ChainCover (P : Type u) [PartialOrder P] : Prop where
  cover : ∃ (n : ℕ) (c : P → Fin n), ∀ x y, c x = c y → x ≤ y ∨ y ≤ x

/-- **Dilworth's theorem** for arbitrary posets: if all finite antichains have at most `w`
elements, then the poset is a union of `w` chains. -/
theorem dilworth {P : Type u} [PartialOrder P] (w : ℕ)
    (hw : ∀ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ w) :
    ∃ c : P → Fin w, ∀ x y, c x = c y → x ≤ y ∨ y ≤ x := by
  classical
  have h0 : ∀ s : Finset P, ∃ col : P → ℕ, (∀ x ∈ s, col x < w) ∧
      ∀ x ∈ s, ∀ y ∈ s, col x = col y → x ≤ y ∨ y ≤ x := by
    intro s
    refine ShatteredMatchings.dilworth s w fun T _ hT => ?_
    by_contra hcon
    push Not at hcon
    have := hw T fun x hx y hy hne h => hcon x hx y hy hne h
    omega
  choose col h1 h2 using h0
  have hpos : ∀ _ : P, 0 < w := fun x => (Nat.zero_le _).trans_lt (h1 {x} x (by simp))
  let g : Finset P → P → Fin w := fun s x =>
    if h : col s x < w then ⟨col s x, h⟩ else ⟨0, hpos x⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  refine ⟨χ, fun x y hxy => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hχ {x, y}
  have hx : x ∈ t := ht (by simp)
  have hy : y ∈ t := ht (by simp)
  rw [ht' x (by simp), ht' y (by simp)] at hxy
  simp only [g, h1 t x hx, h1 t y hy, dite_eq_left, Fin.mk.injEq] at hxy
  exact h2 t x hx y hy hxy

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}}

instance [h : ChainCover P] : ChainCover Pᵒᵈ :=
  ⟨by
    obtain ⟨n, c, hc⟩ := h.cover
    exact ⟨n, c, fun x y h => (hc x y h).symm⟩⟩

/-! ### Incomparability and stable sets -/

/-- `I x` is the set of all elements that are incomparable to `x`. -/
def I (x : P) : Set P := {y | ¬ x ≤ y ∧ ¬ y ≤ x}

lemma I_symm {x y : P} (h : y ∈ I x) : x ∈ I y := ⟨h.2, h.1⟩

lemma notMem_I_self (x : P) : x ∉ I x := fun h => h.1 le_rfl

lemma I_dual (x : P) : @I Pᵒᵈ _ x = @I P _ x := by
  ext y; exact and_comm

/-- `phi κ Q T` is the set of elements of `Q` that are incomparable to fewer than `κ` elements
of `T`. -/
def phi (κ : Cardinal.{u}) (Q T : Set P) : Set P := {x ∈ Q | #(I x ∩ T : Set P) < κ}

/-- `T` is `κ`-stable in `Q`. -/
def Stable (κ : Cardinal.{u}) (Q T : Set P) : Prop := phi κ Q T = T

/-- `Q` has a `κ`-stable subset. -/
def HasStable (κ : Cardinal.{u}) (Q : Set P) : Prop := ∃ T, Stable κ Q T

/-- `K` is admissible in `Q`. -/
def Admissible (κ : Cardinal.{u}) (Q K : Set P) : Prop :=
  K ⊆ phi κ Q K ∧ K ⊆ phi κ Q (phi κ Q K)

lemma phi_dual (Q T : Set P) : @phi Pᵒᵈ _ κ Q T = @phi P _ κ Q T :=
  congrArg (fun J : P → Set P => {x : P | x ∈ Q ∧ #(J x ∩ T : Set P) < κ})
    (show (@I Pᵒᵈ _ : P → Set P) = @I P _ from
      funext fun x : P => I_dual (P := P) x)

lemma stable_dual {Q T : Set P} : @Stable Pᵒᵈ _ κ Q T ↔ @Stable P _ κ Q T := by
  unfold Stable; rw [phi_dual]; rfl

lemma hasStable_dual {Q : Set P} : @HasStable Pᵒᵈ _ κ Q ↔ @HasStable P _ κ Q :=
  exists_congr fun _ => stable_dual

lemma admissible_dual {Q K : Set P} : @Admissible Pᵒᵈ _ κ Q K ↔ @Admissible P _ κ Q K := by
  unfold Admissible; rw [phi_dual]
  exact Iff.and Iff.rfl (by rw [phi_dual]; rfl)

lemma Stable.subset {Q T : Set P} (h : Stable κ Q T) : T ⊆ Q := by
  rw [← h]; exact fun _ hx => hx.1

lemma Stable.lt {Q T : Set P} (h : Stable κ Q T) {x : P} (hx : x ∈ T) :
    #(I x ∩ T : Set P) < κ := by
  have : x ∈ phi κ Q T := by rw [h]; exact hx
  exact this.2

lemma Stable.le {Q T : Set P} (h : Stable κ Q T) {x : P} (hx : x ∈ Q) (hx' : x ∉ T) :
    κ ≤ #(I x ∩ T : Set P) := by
  by_contra hlt
  exact hx' (h ▸ ⟨hx, not_le.1 hlt⟩)

lemma stable_of {Q T : Set P} (h : T ⊆ Q) (h1 : ∀ x ∈ T, #(I x ∩ T : Set P) < κ)
    (h2 : ∀ x ∈ Q, x ∉ T → κ ≤ #(I x ∩ T : Set P)) : Stable κ Q T := by
  ext x
  constructor
  · intro hx
    by_contra hx'
    exact absurd hx.2 (not_lt.2 (h2 x hx.1 hx'))
  · exact fun hx => ⟨h hx, h1 x hx⟩

/-! ### Cardinalities of subsets -/

lemma mono_card {A B : Set P} (h : A ⊆ B) : #A ≤ #B := mk_le_mk_of_subset h

lemma union_lt (hκ : ℵ₀ ≤ κ) {A B : Set P} (hA : #A < κ) (hB : #B < κ) :
    #(A ∪ B : Set P) < κ := (mk_union_le A B).trans_lt (add_lt_of_lt hκ hA hB)

lemma union_le' (hκ : ℵ₀ ≤ κ) {A B : Set P} (hA : #A ≤ κ) (hB : #B ≤ κ) :
    #(A ∪ B : Set P) ≤ κ := (mk_union_le A B).trans (add_le_of_le hκ hA hB)

lemma iUnion_fin_lt (hκ : ℵ₀ ≤ κ) {ι : Type*} [Finite ι] {A : ι → Set P} (h : ∀ i, #(A i) < κ) :
    #(⋃ i, A i : Set P) < κ := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ s : Finset ι, #(⋃ i ∈ s, A i : Set P) < κ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aleph0_pos.trans_le hκ
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact union_lt hκ (h a) ih
  simpa using h1 Finset.univ

lemma exists_colour_large (hκ : ℵ₀ ≤ κ) {n : ℕ} (c : P → Fin n) {X : Set P} (hX : κ ≤ #X) :
    ∃ i, κ ≤ #(X ∩ c ⁻¹' {i} : Set P) := by
  by_contra hcon
  push Not at hcon
  have h := iUnion_fin_lt hκ hcon
  have : (⋃ i, X ∩ c ⁻¹' {i} : Set P) = X := by
    ext x; simp
  rw [this] at h
  exact absurd hX (not_le.2 h)

/-! ### Ends -/

/-- The up-closure of a set. -/
def Up (e : Set P) : Set P := {u | ∃ t ∈ e, t ≤ u}
/-- The down-closure of a set. -/
def Dn (e : Set P) : Set P := {u | ∃ t ∈ e, u ≤ t}
/-- The strict lower bounds of a set. -/
def Lo (e : Set P) : Set P := {u | ∀ t ∈ e, u < t}
/-- The strict upper bounds of a set. -/
def Hi (e : Set P) : Set P := {u | ∀ t ∈ e, t < u}

/-- `e` is a `κ`-down-end: a nonempty chain all of whose tails have at least `κ` elements. For
`κ = ℵ₀` these are the nonempty chains without least element (`dEnd_aleph0_iff`). -/
def DEnd (κ : Cardinal.{u}) (e : Set P) : Prop :=
  e.Nonempty ∧ (∀ x ∈ e, ∀ y ∈ e, x ≤ y ∨ y ≤ x) ∧ ∀ t ∈ e, κ ≤ #(e ∩ Iic t : Set P)

/-- `e` is a `κ`-up-end: a nonempty chain all of whose tails have at least `κ` elements. -/
def UEnd (κ : Cardinal.{u}) (e : Set P) : Prop :=
  e.Nonempty ∧ (∀ x ∈ e, ∀ y ∈ e, x ≤ y ∨ y ≤ x) ∧ ∀ t ∈ e, κ ≤ #(e ∩ Ici t : Set P)

lemma dEnd_dual {e : Set P} : @DEnd Pᵒᵈ _ κ e ↔ @UEnd P _ κ e :=
  Iff.and Iff.rfl (Iff.and
    ⟨fun h x hx y hy => (h x hx y hy).symm, fun h x hx y hy => (h x hx y hy).symm⟩ Iff.rfl)

lemma uEnd_dual {e : Set P} : @UEnd Pᵒᵈ _ κ e ↔ @DEnd P _ κ e :=
  Iff.and Iff.rfl (Iff.and
    ⟨fun h x hx y hy => (h x hx y hy).symm, fun h x hx y hy => (h x hx y hy).symm⟩ Iff.rfl)

lemma subset_Up (e : Set P) : e ⊆ Up e := fun x hx => ⟨x, hx, le_rfl⟩
lemma subset_Dn (e : Set P) : e ⊆ Dn e := fun x hx => ⟨x, hx, le_rfl⟩

lemma Up_closed {e : Set P} {x y : P} (hx : x ∈ Up e) (h : x ≤ y) : y ∈ Up e := by
  obtain ⟨t, ht, h'⟩ := hx
  exact ⟨t, ht, h'.trans h⟩

lemma Dn_closed {e : Set P} {x y : P} (hx : x ∈ Dn e) (h : y ≤ x) : y ∈ Dn e := by
  obtain ⟨t, ht, h'⟩ := hx
  exact ⟨t, ht, h.trans h'⟩

lemma Up_subset {e f : Set P} (h : e ⊆ Up f) : Up e ⊆ Up f := fun _ ⟨_, ht, h'⟩ =>
  Up_closed (h ht) h'

lemma Dn_subset {e f : Set P} (h : e ⊆ Dn f) : Dn e ⊆ Dn f := fun _ ⟨_, ht, h'⟩ =>
  Dn_closed (h ht) h'

lemma Lo_closed {e : Set P} {x y : P} (hx : x ∈ Lo e) (h : y ≤ x) : y ∈ Lo e :=
  fun t ht => h.trans_lt (hx t ht)

lemma Lo_lt_Up {e : Set P} {x y : P} (hx : x ∈ Lo e) (hy : y ∈ Up e) : x < y := by
  obtain ⟨t, ht, h⟩ := hy
  exact (hx t ht).trans_le h

lemma lt_of_not_le {x y : P} (h : x ≤ y ∨ y ≤ x) (h' : ¬ y ≤ x) : x < y :=
  lt_of_le_not_ge (h.resolve_right h') h'

namespace DEnd

variable {e f : Set P}

lemma exists_lt (hκ : ℵ₀ ≤ κ) (h : DEnd κ e) {t : P} (ht : t ∈ e) : ∃ s ∈ e, s < t := by
  by_contra hcon
  push Not at hcon
  have h1 : (e ∩ Iic t : Set P) ⊆ {t} := fun x hx => by
    by_contra hne
    exact hcon x hx.1 (lt_of_le_of_ne hx.2 hne)
  have h2 := (h.2.2 t ht).trans (mono_card h1)
  rw [mk_singleton] at h2
  exact absurd (hκ.trans h2) (not_le.2 one_lt_aleph0)

lemma mono (h : DEnd κ e) {μ : Cardinal.{u}} (hμ : μ ≤ κ) : DEnd μ e :=
  ⟨h.1, h.2.1, fun t ht => hμ.trans (h.2.2 t ht)⟩

lemma card_Iio (hκ : ℵ₀ ≤ κ) (h : DEnd κ e) {t : P} (ht : t ∈ e) :
    κ ≤ #(e ∩ Iio t : Set P) := by
  obtain ⟨s, hs, hst⟩ := h.exists_lt hκ ht
  exact (h.2.2 s hs).trans (mono_card fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hst⟩)

lemma card_le (h : DEnd κ e) : κ ≤ #e := by
  obtain ⟨t, ht⟩ := h.1
  exact (h.2.2 t ht).trans (mono_card inter_subset_left)

/-- A common lower bound in a chain of finitely many terms. -/
lemma exists_lower (h : DEnd κ e) {ι : Type*} [Finite ι] (g : ι → P) (hg : ∀ i, g i ∈ e) :
    ∃ t ∈ e, ∀ i, t ≤ g i := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ s : Finset ι, ∃ t ∈ e, ∀ i ∈ s, t ≤ g i := by
    intro s
    induction s using Finset.induction_on with
    | empty => obtain ⟨t, ht⟩ := h.1; exact ⟨t, ht, by simp⟩
    | insert a s _ ih =>
      obtain ⟨t, ht, h2⟩ := ih
      rcases h.2.1 t ht (g a) (hg a) with h3 | h3
      · exact ⟨t, ht, by simpa [h3] using h2⟩
      · refine ⟨g a, hg a, fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact le_rfl
        · exact h3.trans (h2 i hi)
  obtain ⟨t, ht, h2⟩ := h1 Finset.univ
  exact ⟨t, ht, fun i => h2 i (Finset.mem_univ i)⟩

/-- Coinitial subsets of the terms with large tails are equivalent ends. -/
lemma of_subset (h : DEnd κ e) (hf : f ⊆ e)
    (hf' : ∀ t ∈ e, κ ≤ #(f ∩ Iic t : Set P)) (hκ : ℵ₀ ≤ κ) : DEnd κ f ∧ Up f = Up e := by
  have hne : ∀ t ∈ e, (f ∩ Iic t : Set P).Nonempty := fun t ht => by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
    exact ((aleph0_pos.trans_le hκ).trans_le (hf' t ht)).ne'
  refine ⟨⟨?_, fun x hx y hy => h.2.1 x (hf hx) y (hf hy), fun t ht => hf' t (hf ht)⟩, ?_⟩
  · obtain ⟨t, ht⟩ := h.1
    exact (hne t ht).mono inter_subset_left
  · refine (Up_subset (hf.trans (subset_Up e))).antisymm (Up_subset fun t ht => ?_)
    obtain ⟨s, hs⟩ := hne t ht
    exact ⟨s, hs.1, hs.2⟩

lemma tail (hκ : ℵ₀ ≤ κ) (h : DEnd κ e) {t : P} (ht : t ∈ e) :
    DEnd κ (e ∩ Iic t) ∧ Up (e ∩ Iic t) = Up e := by
  refine h.of_subset inter_subset_left (fun s hs => ?_) hκ
  rcases h.2.1 s hs t ht with h1 | h1
  · exact (h.2.2 s hs).trans (mono_card fun x hx => ⟨⟨hx.1, le_trans hx.2 h1⟩, hx.2⟩)
  · exact (h.2.2 t ht).trans (mono_card fun x hx => ⟨hx, le_trans hx.2 h1⟩)

/-- (3.3): an end is equivalent to its part in one of finitely many chains. -/
lemma colour (hκ : ℵ₀ ≤ κ) (h : DEnd κ e) {n : ℕ} (c : P → Fin n) :
    ∃ i, DEnd κ (e ∩ c ⁻¹' {i}) ∧ Up (e ∩ c ⁻¹' {i}) = Up e := by
  by_contra hcon
  have h1 : ∀ i, ∃ t ∈ e, #(e ∩ c ⁻¹' {i} ∩ Iic t : Set P) < κ := by
    intro i
    by_contra h2
    push Not at h2
    exact hcon ⟨i, h.of_subset inter_subset_left h2 hκ⟩
  choose g hg hg' using h1
  obtain ⟨t, ht, ht'⟩ := h.exists_lower g hg
  obtain ⟨i, hi⟩ := exists_colour_large hκ c (h.2.2 t ht)
  refine absurd (hi.trans (mono_card ?_)) (not_le.2 (hg' i))
  exact fun x hx => ⟨⟨hx.1.1, hx.2⟩, le_trans hx.1.2 (ht' i)⟩

/-- Among finitely many colours one occurs at arbitrarily low terms. -/
lemma colour_coinitial (h : DEnd κ e) {n : ℕ} (c : P → Fin n) {M : Set P}
    (hM : ∀ t ∈ e, ∃ m ∈ M, m ≤ t) :
    ∃ i, ∀ t ∈ e, ∃ m ∈ M, m ≤ t ∧ c m = i := by
  by_contra hcon
  push Not at hcon
  choose g hg hg' using hcon
  obtain ⟨t, ht, ht'⟩ := h.exists_lower g hg
  obtain ⟨m, hm, hmt⟩ := hM t ht
  exact hg' (c m) m hm (hmt.trans (ht' _)) rfl

lemma Lo_disjoint_Up {x : P} (hx : x ∈ Lo e) : x ∉ Up e := fun h => lt_irrefl _ (Lo_lt_Up hx h)

end DEnd

lemma Lo_eq_of_Up_eq {e f : Set P} (h : Up e = Up f) : Lo e = Lo f := by
  have key : ∀ {e f : Set P}, Up e = Up f → Lo e ⊆ Lo f := fun {e f} h x hx t ht =>
    Lo_lt_Up hx (h ▸ subset_Up f ht)
  exact (key h).antisymm (key h.symm)

/-- `x ∥ e` for a down-end `e`: `x` is neither above some term nor below all terms. -/
def ParD (x : P) (e : Set P) : Prop := x ∉ Up e ∧ x ∉ Lo e
/-- `x ∥ e` for an up-end `e`: `x` is neither below some term nor above all terms. -/
def ParU (x : P) (e : Set P) : Prop := x ∉ Dn e ∧ x ∉ Hi e

lemma ParD.congr {x : P} {e f : Set P} (h : Up e = Up f) (hx : ParD x e) : ParD x f := by
  unfold ParD; rw [← h, ← Lo_eq_of_Up_eq h]; exact hx

/-- (3.1): the third case means that `x` is incomparable to all low terms. -/
lemma ParD.tail {e : Set P} {x : P} (hx : ParD x e) :
    ∃ t ∈ e, ∀ s ∈ e, s ≤ t → s ∈ I x := by
  obtain ⟨h1, h2⟩ := hx
  simp only [Lo, mem_ofPred_eq, not_forall] at h2
  obtain ⟨t, ht, h2⟩ := h2
  refine ⟨t, ht, fun s hs hst => ⟨fun h3 => ?_, fun h3 => h1 ⟨s, hs, h3⟩⟩⟩
  refine h1 ⟨t, ht, ?_⟩
  by_contra h4
  exact h2 (lt_of_le_not_ge (h3.trans hst) h4)

lemma ParD.of_tail (hκ : ℵ₀ ≤ κ) {e : Set P} (h : DEnd κ e) {x t : P} (ht : t ∈ e)
    (hx : ∀ s ∈ e, s ≤ t → s ∈ I x) : ParD x e := by
  have := (h.tail hκ ht).2
  refine ⟨?_, fun h1 => (hx t ht le_rfl).1 (h1 t ht).le⟩
  rw [← this]
  rintro ⟨s, hs, hsx⟩
  exact (hx s hs.1 hs.2).2 hsx

/-- (3.2): a set with at least `κ` elements contains a `κ`-end. -/
lemma exists_end [hc : ChainCover P] (hκ : ℵ₀ ≤ κ) {X : Set P} (hX : κ ≤ #X) :
    ∃ e ⊆ X, DEnd κ e ∨ UEnd κ e := by
  obtain ⟨n, c, hc⟩ := hc.cover
  obtain ⟨i, hi⟩ := exists_colour_large hκ c hX
  set A : Set P := X ∩ c ⁻¹' {i}
  have hA : ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x := fun x hx y hy => hc x y (hx.2.trans hy.2.symm)
  let J : Set P := {a ∈ A | #(A ∩ Iio a : Set P) < κ}
  have hne : ∀ B : Set P, κ ≤ #B → B.Nonempty := fun B hB => by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
    exact ((aleph0_pos.trans_le hκ).trans_le hB).ne'
  by_cases hJ : κ ≤ #J
  · refine ⟨J, fun x hx => hx.1.1, Or.inr ⟨hne J hJ, fun x hx y hy => hA x hx.1 y hy.1, ?_⟩⟩
    intro t ht
    by_contra hlt
    have h1 : J ⊆ (A ∩ Iio t) ∪ (J ∩ Ici t) := fun x hx => by
      by_cases h : t ≤ x
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx.1, lt_of_not_le (hA x hx.1 t ht.1) h⟩
    exact absurd (hJ.trans (mono_card h1)) (not_le.2 (union_lt hκ ht.2 (not_le.1 hlt)))
  · have h1 : ∀ a ∈ A, a ∉ J → κ ≤ #((A \ J) ∩ Iio a : Set P) := by
      intro a ha haJ
      by_contra hlt
      have h2 : (A ∩ Iio a : Set P) ⊆ J ∪ ((A \ J) ∩ Iio a) := fun x hx => by
        by_cases h : x ∈ J
        · exact Or.inl h
        · exact Or.inr ⟨⟨hx.1, h⟩, hx.2⟩
      exact haJ ⟨ha, (mono_card h2).trans_lt (union_lt hκ (not_le.1 hJ) (not_le.1 hlt))⟩
    refine ⟨A \ J, fun x hx => hx.1.1, Or.inl ⟨?_, fun x hx y hy => hA x hx.1 y hy.1, ?_⟩⟩
    · by_contra h2
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h2
      exact hJ (hi.trans (mono_card h2))
    · exact fun t ht => (h1 t ht.1 ht.2).trans (mono_card fun x hx => ⟨hx.1, le_of_lt hx.2⟩)

/-- The `ℵ₀`-down-ends are the nonempty chains without least element. -/
lemma dEnd_aleph0_iff {e : Set P} : DEnd ℵ₀ e ↔
    e.Nonempty ∧ IsChain (· ≤ ·) e ∧ ∀ t ∈ e, ∃ s ∈ e, s < t := by
  constructor
  · exact fun h => ⟨h.1, fun x hx y hy _ => h.2.1 x hx y hy, fun t ht => h.exists_lt le_rfl ht⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x hx y hy => h2.total hx hy, fun t ht => ?_⟩
    rw [aleph0_le_mk_iff, infinite_coe_iff]
    intro hfin
    obtain ⟨m, hm⟩ := hfin.exists_minimal ⟨t, ht, le_rfl⟩
    obtain ⟨s, hs, hsm⟩ := h3 m hm.1.1
    exact absurd (hm.2 ⟨hs, hsm.le.trans hm.1.2⟩ hsm.le) (not_le_of_gt hsm)

end AharoniKormanFishBone
