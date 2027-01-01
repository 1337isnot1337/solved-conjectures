import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.Cofinite

/-!
# Maximal triangle-free colourings

The source is `results/maximal-triangle-free-colourings/COLUMNS.md`. A colouring of the edges
of the complete graph on `X` with natural numbers is stored as a symmetric function
`c : X → X → ℕ`; its values on the diagonal are never used.

This file has Theorem 1: the least number of vertices of a maximal triangle-free colouring
lies between the covering number of the meagre ideal and the continuum.
-/

namespace TriangleFreeColourings

open Set Cardinal Topology

universe u

variable {X : Type u}

/-- No three vertices have all three edges of one colour. -/
def TriangleFree (c : X → X → ℕ) : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z → c x y = c y z → c x z = c y z → False

/-- `d` colours the edges to a new vertex without creating a monochromatic triangle. -/
def Admissible (c : X → X → ℕ) (d : X → ℕ) : Prop :=
  ∀ x y, x ≠ y → d x = c x y → d y = c x y → False

/-- A triangle-free colouring which has no triangle-free extension by one vertex. -/
structure IsMaximal (c : X → X → ℕ) : Prop where
  symm : ∀ x y, c x y = c y x
  free : TriangleFree c
  maximal : ∀ d : X → ℕ, ¬Admissible c d

/-- The extension of `c` by one vertex whose edges are coloured by `d`. -/
def extend (c : X → X → ℕ) (d : X → ℕ) : Option X → Option X → ℕ
  | some x, some y => c x y
  | some x, none => d x
  | none, some y => d y
  | none, none => 0

/-- The extended colouring is triangle-free exactly when `d` is admissible. -/
theorem triangleFree_extend_iff {c : X → X → ℕ} (d : X → ℕ) :
    TriangleFree (extend c d) ↔ TriangleFree c ∧ Admissible c d := by
  constructor
  · intro h
    refine ⟨fun x y z hxy hyz hxz h1 h2 => h (some x) (some y) (some z) (by simpa) (by simpa)
      (by simpa) h1 h2, fun x y hxy h1 h2 => ?_⟩
    exact h (some x) (some y) none (by simpa) (by simp) (by simp) h2.symm (h1.trans h2.symm)
  · rintro ⟨hf, ha⟩ (_ | x) (_ | y) (_ | z) hxy hyz hxz h1 h2 <;>
      simp only [ne_eq, Option.some.injEq, not_true_eq_false, reduceCtorEq, not_false_eq_true]
        at hxy hyz hxz <;> simp only [extend] at h1 h2
    · exact ha y z hyz h1 h2
    · exact ha x z hxz (h1.trans h2.symm) h2.symm
    · exact ha x y hxy (h2.trans h1.symm) h1.symm
    · exact hf x y z hxy hyz hxz h1 h2

/-- The covering number of the meagre ideal, computed in Baire space. -/
noncomputable def covMeagre : Cardinal.{0} :=
  sInf {κ | ∃ F : Set (Set (ℕ → ℕ)), (∀ A ∈ F, IsMeagre A) ∧ ⋃₀ F = Set.univ ∧ #F = κ}

/-- Fewer than `cov(M)` dense open subsets of Baire space have a common point. -/
theorem nonempty_iInter_of_lt_covMeagre {ι : Type} (U : ι → Set (ℕ → ℕ))
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) (h : #ι < covMeagre) :
    (⋂ i, U i).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hmem : covMeagre ≤ #(range fun i => (U i)ᶜ) := by
    refine csInf_le' ⟨range fun i => (U i)ᶜ, ?_, ?_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact isMeagre_iff_countable_union_isNowhereDense.2
        ⟨{(U i)ᶜ}, by
          simp only [mem_singleton_iff, forall_eq]
          exact ((ho i).isClosed_compl.isNowhereDense_iff.2
            (interior_compl.trans (by rw [(hd i).closure_eq, compl_univ]))),
          countable_singleton _, by simp⟩
    · rw [sUnion_range, ← compl_iInter, hne, compl_empty]
  exact (hmem.trans mk_range_le).not_gt h

theorem aleph0_lt_covMeagre : ℵ₀ < covMeagre := by
  have hne : {κ : Cardinal.{0} | ∃ F : Set (Set (ℕ → ℕ)), (∀ A ∈ F, IsMeagre A) ∧
      ⋃₀ F = Set.univ ∧ #F = κ}.Nonempty := by
    refine ⟨_, range fun x : ℕ → ℕ => ({x} : Set (ℕ → ℕ)), ?_, ?_, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hx : IsNowhereDense ({x} : Set (ℕ → ℕ)) := by
        refine isClosed_singleton.isNowhereDense_iff.2 ?_
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨_, ⟨z, n, rfl⟩, hyz, hsub⟩ :=
          (PiNat.isTopologicalBasis_cylinders fun _ : ℕ => ℕ).isOpen_iff.1 isOpen_interior y hy
        have h1 : Function.update z n (z n) ∈ PiNat.cylinder z n := by simp
        have h2 : Function.update z n (z n + 1) ∈ PiNat.cylinder z n :=
          PiNat.update_mem_cylinder z n _
        have e1 := interior_subset (hsub h1)
        have e2 := interior_subset (hsub h2)
        rw [mem_singleton_iff] at e1 e2
        have := congrFun (e1.trans e2.symm) n
        simp at this
      exact isMeagre_iff_countable_union_isNowhereDense.2
        ⟨{{x}}, by simpa using hx, countable_singleton _, by simp⟩
    · exact eq_univ_of_forall fun x => ⟨{x}, ⟨x, rfl⟩, rfl⟩
  obtain ⟨F, hF, hcov, hcard⟩ := csInf_mem hne
  unfold covMeagre
  rw [← hcard]
  by_contra! hle
  have hc : F.Countable := le_aleph0_iff_set_countable.1 hle
  have : IsMeagre (Set.univ : Set (ℕ → ℕ)) := by
    have := hc.to_subtype
    rw [← hcov, sUnion_eq_iUnion]
    exact isMeagre_iUnion fun A => hF A.1 A.2
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty this

/-- An infinite set cannot be coloured without monochromatic triangles with finitely many
colours. -/
theorem finite_of_palette {c : X → X → ℕ} (hf : TriangleFree c)
    (F : Finset ℕ) : ∀ S : Set X, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∈ F) → S.Finite := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    intro S hS
    by_contra hinf
    obtain ⟨v, hv⟩ := (show S.Infinite from hinf).nonempty
    have hrest : (S \ {v}).Infinite := Set.Infinite.sdiff hinf (finite_singleton v)
    obtain ⟨i, hi, hsub⟩ : ∃ i ∈ F, {x ∈ S \ {v} | c v x = i}.Infinite := by
      by_contra! h
      refine hrest ((F.finite_toSet.biUnion fun i hi => h i hi).subset fun x hx => ?_)
      exact mem_biUnion (hS v hv x hx.1 (Ne.symm hx.2)) ⟨hx, rfl⟩
    refine hsub (ih (F.erase i) (Finset.erase_ssubset hi) _ fun x hx y hy hxy => ?_)
    refine Finset.mem_erase.2 ⟨fun h => ?_, hS x hx.1.1 y hy.1.1 hxy⟩
    refine hf v x y (Ne.symm hx.1.2) hxy (Ne.symm hy.1.2) ?_ ?_
    · rw [hx.2, h]
    · rw [hy.2, h]

/-- In an uncountable triangle-free colouring there are countably many centres such that
every other vertex sees infinitely many colours on the edges to them. -/
theorem exists_centres {c : X → X → ℕ} (hs : ∀ x y, c x y = c y x) (hf : TriangleFree c)
    (hX : ℵ₀ < #X) : ∃ Y : Set X, Y.Countable ∧ Y.Infinite ∧ ∀ x ∉ Y, (c x '' Y).Infinite := by
  classical
  by_contra! h
  have : Infinite X := infinite_iff.2 hX.le
  let Y₀ : Set X := range (Infinite.natEmbedding X)
  have hY₀ : Y₀.Infinite := infinite_range_of_injective (Infinite.natEmbedding X).injective
  let I := (ℵ_ 1 : Cardinal.{u}).ord.ToType
  have hI : #I = ℵ_ 1 := by simp [I]
  have hseg : ∀ i : I, (Iio i).Countable := fun i => by
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
    exact (Cardinal.mk_Iio_lt i (by simp [I])).trans_eq hI
  have key : ∀ i : I, ∀ prev : Iio i → X, ∃ x,
      x ∉ Y₀ ∪ range prev ∧ (c x '' (Y₀ ∪ range prev)).Finite := by
    intro i prev
    have : Countable (Iio i) := (hseg i).to_subtype
    obtain ⟨x, hx, hfin⟩ := h (Y₀ ∪ range prev)
      ((countable_range _).union (countable_range _)) (hY₀.mono subset_union_left)
    exact ⟨x, hx, not_infinite.1 (by exact fun h => h hfin)⟩
  let x : I → X := wellFounded_lt.fix fun i ih => (key i fun j => ih j.1 j.2).choose
  have hx : ∀ i, x i ∉ Y₀ ∪ range (fun j : Iio i => x j) ∧
      (c (x i) '' (Y₀ ∪ range fun j : Iio i => x j)).Finite := by
    intro i
    have e : x i = (key i fun j => x j.1).choose := WellFounded.fix_eq _ _ i
    rw [e]
    exact (key i fun j => x j.1).choose_spec
  have hne : ∀ i j : I, j < i → x j ≠ x i := fun i j hji e =>
    (hx i).1 (Or.inr ⟨⟨j, hji⟩, e⟩)
  have hinj : Function.Injective x := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (hne j i h), h, absurd e.symm (hne i j h)]
  let pal : I → Finset ℕ := fun i =>
    ((hx i).2.subset (image_mono subset_union_right) :
      (c (x i) '' range fun j : Iio i => x j).Finite).toFinset
  obtain ⟨F, hF⟩ : ∃ F, ¬(pal ⁻¹' {F}).Countable := by
    by_contra! h
    have : (Set.univ : Set I).Countable := by
      have e : (Set.univ : Set I) = ⋃ F, pal ⁻¹' {F} := by
        ext i; simp
      rw [e]
      exact countable_iUnion h
    rw [← le_aleph0_iff_set_countable, mk_univ, hI] at this
    exact this.not_gt aleph0_lt_aleph_one
  have hfin : (x '' (pal ⁻¹' {F})).Finite := by
    refine finite_of_palette hf F _ ?_
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    have key : ∀ a b : I, pal a = F → b < a → c (x a) (x b) ∈ F := by
      intro a b ha hba
      rw [← ha]
      exact (Set.Finite.mem_toFinset _).2 ⟨x b, ⟨⟨b, hba⟩, rfl⟩, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · rw [hs]; exact key j i hj h
    · exact absurd (congrArg x h) hij
    · exact key i j hi h
  exact hF (hfin.of_finite_image hinj.injOn).countable

/-- **Theorem 1**, lower bound: a maximal triangle-free colouring has at least `cov(M)`
vertices. -/
theorem covMeagre_le_mk {X : Type} {c : X → X → ℕ} (h : IsMaximal c) : covMeagre ≤ #X := by
  classical
  by_contra! hlt
  rcases le_or_gt #X ℵ₀ with hc | hc
  · have := mk_le_aleph0_iff.1 hc
    obtain ⟨d, hd⟩ := exists_injective_nat X
    exact h.maximal d fun x y hxy h1 h2 => hxy (hd (h1.trans h2.symm))
  obtain ⟨Y, hYc, hYi, hsee⟩ := exists_centres h.symm h.free hc
  have := hYc.to_subtype
  have := hYi.to_subtype
  obtain ⟨y⟩ : Nonempty (ℕ ≃ Y) := nonempty_equiv_of_countable
  -- the value `0` of a sequence stands for the extra symbol, and `k + 1` for `y k`
  let U : X ⊕ ℕ → Set (ℕ → ℕ) := Sum.elim
    (fun x => {s | x ∉ Y → ∃ n k, s n = k + 1 ∧ c x (y k) = n})
    (fun m => {s | ∃ n ≥ m, s n = 0})
  have hopen : ∀ n v : ℕ, IsOpen {s : ℕ → ℕ | s n = v} := fun n v =>
    (isOpen_discrete ({v} : Set ℕ)).preimage (continuous_apply (A := fun _ : ℕ => ℕ) n)
  have ho : ∀ i, IsOpen (U i) := by
    rintro (x | m)
    · by_cases hx : x ∈ Y
      · simp [U, hx]
      have e : U (Sum.inl x) = ⋃ n, ⋃ k, ⋃ _ : c x (y k) = n, {s | s n = k + 1} := by
        ext s; simp [U, hx, and_comm]
      rw [e]
      exact isOpen_iUnion fun n => isOpen_iUnion fun k => isOpen_iUnion fun _ => hopen _ _
    · have e : U (Sum.inr m) = ⋃ n, ⋃ _ : m ≤ n, {s | s n = 0} := by
        ext s; simp [U]
      rw [e]
      exact isOpen_iUnion fun n => isOpen_iUnion fun _ => hopen _ _
  have hdense : ∀ (V : Set (ℕ → ℕ)),
      (∀ (z : ℕ → ℕ) (N : ℕ), ∃ n ≥ N, ∃ v, Function.update z n v ∈ V) → Dense V := by
    intro V hV
    rw [(PiNat.isTopologicalBasis_cylinders fun _ : ℕ => ℕ).dense_iff]
    rintro _ ⟨z, N, rfl⟩ -
    obtain ⟨n, hn, v, hv⟩ := hV z N
    refine ⟨_, fun i hi => ?_, hv⟩
    exact Function.update_of_ne (by omega) _ _
  have hd : ∀ i, Dense (U i) := by
    rintro (x | m)
    · refine hdense _ fun z N => ?_
      by_cases hx : x ∈ Y
      · exact ⟨N, le_rfl, 0, fun h => absurd hx h⟩
      obtain ⟨n, ⟨w, hw, rfl⟩, hn⟩ := (hsee x hx).exists_gt N
      obtain ⟨k, hk⟩ := y.surjective ⟨w, hw⟩
      refine ⟨c x w, hn.le, k + 1, fun _ => ⟨c x w, k, Function.update_self .., ?_⟩⟩
      rw [hk]
    · exact hdense _ fun z N => ⟨max m N, le_max_right _ _, 0, max m N, le_max_left _ _,
        Function.update_self ..⟩
  have hcard : #(X ⊕ ℕ) < covMeagre := by
    rw [mk_sum, lift_id, lift_id, mk_nat]
    exact add_lt_of_lt aleph0_lt_covMeagre.le hlt aleph0_lt_covMeagre
  obtain ⟨s, hs⟩ := nonempty_iInter_of_lt_covMeagre U ho hd hcard
  rw [mem_iInter] at hs
  have hstar : {n | s n = 0}.Infinite := infinite_of_forall_exists_gt fun a => by
    obtain ⟨n, hn, h0⟩ := hs (Sum.inr (a + 1))
    exact ⟨n, h0, by omega⟩
  have hsee' : ∀ x ∉ Y, ∃ n k, s n = k + 1 ∧ c x (y k) = n := fun x hx => hs (Sum.inl x) hx
  choose nx kx hnx hkx using hsee'
  let star := hstar.natEmbedding _
  let d : X → ℕ := fun x => if hx : x ∈ Y then (star (y.symm ⟨x, hx⟩)).1 else nx x hx
  refine h.maximal d fun x x' hxx h1 h2 => ?_
  have h12 : d x = d x' := h1.trans h2.symm
  have mixed : ∀ a b : X, ∀ ha : a ∈ Y, ∀ hb : b ∉ Y, d a ≠ d b := by
    intro a b ha hb e
    simp only [d, dite_eq_left ha, dite_eq_right hb] at e
    have h0 : s (star (y.symm ⟨a, ha⟩)).1 = 0 := (star (y.symm ⟨a, ha⟩)).2
    rw [e, hnx b hb] at h0
    omega
  by_cases hx : x ∈ Y <;> by_cases hx' : x' ∈ Y
  · simp only [d, dite_eq_left hx, dite_eq_left hx'] at h12
    have := y.symm.injective (star.injective (Subtype.ext h12))
    exact hxx (congrArg Subtype.val this)
  · exact mixed x x' hx hx' h12
  · exact mixed x' x hx' hx h12.symm
  · have e1 : d x = nx x hx := dite_eq_right hx
    have e2 : d x' = nx x' hx' := dite_eq_right hx'
    have en : nx x hx = nx x' hx' := by rw [← e1, ← e2]; exact h12
    have ek : kx x hx = kx x' hx' := by
      have := hnx x hx
      rw [en, hnx x' hx'] at this
      omega
    have c1 : c x (y (kx x hx)) = c x x' := (hkx x hx).trans (e1.symm.trans h1)
    have c2 : c x' (y (kx x hx)) = c x x' := by
      rw [ek, hkx x' hx', ← e2]
      exact h2
    refine h.free x x' (y (kx x hx)) hxx (fun e => hx' (e ▸ (y _).2))
      (fun e => hx (e ▸ (y _).2)) c2.symm (c1.trans c2.symm)

/-- The first coordinate at which two binary sequences differ. -/
noncomputable def delta (x y : ℕ → Bool) : ℕ :=
  open Classical in if h : ∃ n, x n ≠ y n then Nat.find h else 0

theorem delta_spec {x y : ℕ → Bool} (h : x ≠ y) :
    x (delta x y) ≠ y (delta x y) ∧ ∀ m < delta x y, x m = y m := by
  classical
  have he : ∃ n, x n ≠ y n := Function.ne_iff.1 h
  rw [delta, dite_eq_left he]
  exact ⟨Nat.find_spec he, fun m hm => not_not.1 (Nat.find_min he hm)⟩

theorem delta_comm (x y : ℕ → Bool) : delta x y = delta y x := by
  classical
  by_cases h : x = y
  · rw [h]
  have h' := Ne.symm h
  obtain ⟨h1, h2⟩ := delta_spec h
  obtain ⟨h3, h4⟩ := delta_spec h'
  rcases lt_trichotomy (delta x y) (delta y x) with hl | he | hl
  exacts [absurd (h4 _ hl).symm h1, he, absurd (h2 _ hl).symm h3]

/-- **Theorem 1**, upper bound: the first-difference colouring of the binary sequences is
maximal triangle-free. -/
theorem isMaximal_delta : IsMaximal delta where
  symm := delta_comm
  free := by
    intro x y z hxy hyz hxz h1 h2
    have a := (delta_spec hxy).1
    have b := (delta_spec hyz).1
    have d := (delta_spec hxz).1
    rw [h1] at a
    rw [h2] at d
    revert a b d
    cases x (delta y z) <;> cases y (delta y z) <;> cases z (delta y z) <;> simp
  maximal := by
    intro d hd
    classical
    -- follow the binary tree, avoiding at level `n` the side which contains the colour `n`
    let pick : (n : ℕ) → (Fin n → Bool) → Bool := fun n p =>
      decide (∃ x : ℕ → Bool, (∀ i : Fin n, x i = p i) ∧ x n = false ∧ d x = n)
    let r : ℕ → Bool := wellFounded_lt.fix fun n ih => pick n fun i => ih i.1 i.2
    have hr : ∀ n, r n = pick n fun i => r i := fun n => WellFounded.fix_eq _ _ n
    set n := d r with hn
    have key := hr n
    by_cases hp : ∃ x : ℕ → Bool, (∀ i : Fin n, x i = r i) ∧ x n = false ∧ d x = n
    · have hrn : r n = true := key.trans (decide_eq_true hp)
      obtain ⟨x, hx, hxn, hdx⟩ := hp
      have hne : r ≠ x := fun e => by rw [e, hxn] at hrn; exact Bool.false_ne_true hrn
      have hdel : delta r x = n := by
        obtain ⟨h1, h2⟩ := delta_spec hne
        rcases lt_trichotomy (delta r x) n with h | h | h
        · exact absurd (hx ⟨_, h⟩).symm h1
        · exact h
        · have := h2 n h
          rw [hrn, hxn] at this
          exact absurd this (by simp)
      exact hd r x hne (hn.symm.trans hdel.symm) (hdx.trans hdel.symm)
    · have hrn : r n = false := key.trans (decide_eq_false hp)
      exact hp ⟨r, fun _ => rfl, hrn, hn.symm⟩

/-- **Theorem 1**: the least number of vertices of a maximal triangle-free colouring is at
least `cov(M)` and at most the continuum. -/
theorem maximal_bounds :
    (∀ (X : Type) (c : X → X → ℕ), IsMaximal c → covMeagre ≤ #X) ∧
      ∃ (X : Type) (c : X → X → ℕ), IsMaximal c ∧ #X = 𝔠 :=
  ⟨fun _ _ h => covMeagre_le_mk h, _, _, isMaximal_delta, by
    rw [mk_pi]; simp⟩

theorem covMeagre_le_continuum : covMeagre ≤ 𝔠 := by
  obtain ⟨X, c, h, hX⟩ := maximal_bounds.2
  exact hX ▸ covMeagre_le_mk h

/-- **Problem 5.5**: if `ℵ₁ < cov(M)`, in particular under `MA(ℵ₁)`, then every triangle-free
colouring on at most `ℵ₁` vertices extends. -/
theorem exists_extension_of_aleph_one_lt_covMeagre {X : Type} {c : X → X → ℕ}
    (hs : ∀ x y, c x y = c y x) (hf : TriangleFree c) (hX : #X ≤ ℵ_ 1) (h : ℵ_ 1 < covMeagre) :
    ∃ d : X → ℕ, TriangleFree (extend c d) := by
  by_contra! hc
  have hm : IsMaximal c := ⟨hs, hf, fun d hd => hc d ((triangleFree_extend_iff d).2 ⟨hf, hd⟩)⟩
  exact ((covMeagre_le_mk hm).trans hX).not_gt h

/-- **Problem 5.3**, the positive direction: under the continuum hypothesis there is a maximal
triangle-free colouring on `ℵ₁` vertices. -/
theorem exists_isMaximal_of_continuum_eq (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ (X : Type) (c : X → X → ℕ), IsMaximal c ∧ #X = ℵ_ 1 := by
  obtain ⟨X, c, h, hX⟩ := maximal_bounds.2
  exact ⟨X, c, h, hX.trans CH⟩

end TriangleFreeColourings
