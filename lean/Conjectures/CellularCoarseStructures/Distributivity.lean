import Conjectures.CellularCoarseStructures.Defs

/-!
# The distributivity number

Section 5.1 of the written proof: the facts about `𝔥` which are used.
-/

namespace CellularCoarseStructures

open Set Cardinal

/-- `A ⊆* B`. -/
def AlmostSub (A B : Set ℕ) : Prop := (A \ B).Finite

theorem AlmostSub.of_subset {A B : Set ℕ} (h : A ⊆ B) : AlmostSub A B := by
  simp [AlmostSub, sdiff_eq_empty.2 h]

theorem AlmostSub.refl (A : Set ℕ) : AlmostSub A A := .of_subset Subset.rfl

theorem AlmostSub.trans {A B C : Set ℕ} (h₁ : AlmostSub A B) (h₂ : AlmostSub B C) :
    AlmostSub A C := by
  refine (h₁.union h₂).subset fun x hx => ?_
  by_cases h : x ∈ B
  exacts [Or.inr ⟨h, hx.2⟩, Or.inl ⟨hx.1, h⟩]

theorem AlmostSub.infinite_inter {A B C : Set ℕ} (hA : A.Infinite) (hB : AlmostSub A B)
    (hC : AlmostSub A C) : (B ∩ C).Infinite := by
  refine ((hA.sdiff hB).sdiff hC).mono fun x hx => ⟨?_, ?_⟩
  · by_contra h
    exact hx.1.2 ⟨hx.1.1, h⟩
  · by_contra h
    exact hx.2 ⟨hx.1.1, h⟩

theorem AlmostSub.image {A B : Set ℕ} (h : AlmostSub A B) (σ : Equiv.Perm ℕ) :
    AlmostSub (σ '' A) (σ '' B) := by
  rw [AlmostSub, ← image_sdiff σ.injective]
  exact Finite.image σ h

/-- Dense open families of infinite subsets of `ℕ`. -/
structure DenseOpen (O : Set (Set ℕ)) : Prop where
  dense : ∀ A : Set ℕ, A.Infinite → ∃ B ⊆ A, B.Infinite ∧ B ∈ O
  mono : ∀ A ∈ O, ∀ B : Set ℕ, B.Infinite → AlmostSub B A → B ∈ O

/-- Every infinite set has an infinite subset in all members of the family. -/
def DenseInter {J : Type*} (O : J → Set (Set ℕ)) : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∃ B ⊆ A, B.Infinite ∧ ∀ j, B ∈ O j

/-- The distributivity number. -/
noncomputable def hh : Cardinal.{0} :=
  sInf {κ | ∃ F : Set (Set (Set ℕ)), #F = κ ∧ (∀ O ∈ F, DenseOpen O) ∧
    ¬ DenseInter (fun O : F => O.1)}

/-- A decreasing sequence of infinite sets has an infinite pseudo-intersection. -/
theorem exists_pseudoInter (A : ℕ → Set ℕ) (hA : ∀ n, (A n).Infinite)
    (hdec : ∀ n, A (n + 1) ⊆ A n) : ∃ B ⊆ A 0, B.Infinite ∧ ∀ n, AlmostSub B (A n) := by
  have hanti : Antitone A := antitone_nat_of_succ_le hdec
  have hex : ∀ n m : ℕ, ∃ a ∈ A n, m < a := fun n m => (hA n).exists_gt m
  choose next hmem hlt using hex
  let a : ℕ → ℕ := fun n => Nat.rec (next 0 0) (fun k prev => next (k + 1) prev) n
  have ha : ∀ n, a n ∈ A n := fun n => by cases n <;> exact hmem _ _
  have ham : StrictMono a := strictMono_nat_of_lt_succ fun n => hlt _ _
  refine ⟨range a, ?_, infinite_range_of_injective ham.injective, fun n => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hanti (Nat.zero_le k) (ha k)
  · refine ((finite_Iio n).image a).subset ?_
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨k, ?_, rfl⟩
    by_contra h
    exact hk (hanti (not_lt.1 h) (ha k))

/-- Countably many dense open families have a dense intersection. -/
theorem denseInter_nat (O : ℕ → Set (Set ℕ)) (hO : ∀ n, DenseOpen (O n)) : DenseInter O := by
  intro A hA
  have step : ∀ (n : ℕ) (C : {C : Set ℕ // C.Infinite}),
      ∃ D : {D : Set ℕ // D.Infinite}, D.1 ⊆ C.1 ∧ D.1 ∈ O n := by
    intro n C
    obtain ⟨D, hDC, hD, hDO⟩ := (hO n).dense C.1 C.2
    exact ⟨⟨D, hD⟩, hDC, hDO⟩
  choose f hsub hmem using step
  let C : ℕ → {C : Set ℕ // C.Infinite} := fun n => Nat.rec ⟨A, hA⟩ (fun k prev => f k prev) n
  obtain ⟨B, hB0, hB, hBn⟩ := exists_pseudoInter (fun n => (C n).1) (fun n => (C n).2)
    (fun n => hsub n (C n))
  exact ⟨B, hB0, hB, fun n => (hO n).mono _ (hmem n (C n)) B hB (hBn (n + 1))⟩

theorem denseInter_countable {J : Type*} [Countable J] (O : J → Set (Set ℕ))
    (hO : ∀ j, DenseOpen (O j)) : DenseInter O := by
  intro A hA
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨A, Subset.rfl, hA, fun j => (IsEmpty.false j).elim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat J
  obtain ⟨B, hBA, hB, h⟩ := denseInter_nat (fun n => O (e n)) (fun n => hO _) A hA
  refine ⟨B, hBA, hB, fun j => ?_⟩
  obtain ⟨n, rfl⟩ := he j
  exact h n

/-- There is a family of dense open families, of size at most `𝔠`, without dense
intersection. -/
theorem exists_not_denseInter :
    ∃ F : Set (Set (Set ℕ)), #F ≤ 𝔠 ∧ (∀ O ∈ F, DenseOpen O) ∧
      ¬ DenseInter (fun O : F => O.1) := by
  let O : Set ℕ → Set (Set ℕ) := fun A => {B | B.Infinite ∧ ¬ AlmostSub A B}
  refine ⟨range fun A : {A : Set ℕ // A.Infinite} => O A.1, ?_, ?_, fun h => ?_⟩
  · refine mk_range_le.trans ((mk_subtype_le _).trans ?_)
    simp
  · rintro _ ⟨⟨A, hA⟩, rfl⟩
    refine ⟨fun C hC => ?_, fun B hB B' hB' hsub => ⟨hB', fun h => hB.2 (h.trans hsub)⟩⟩
    -- two disjoint infinite subsets of `C`; `A` is almost contained in at most one
    let f := Nat.nth (· ∈ C)
    have hf : StrictMono f := Nat.nth_strictMono hC
    have hfC : ∀ n, f n ∈ C := fun n => Nat.nth_mem_of_infinite hC n
    have h2 : StrictMono fun n : ℕ => 2 * n := fun a b hab => by
      show 2 * a < 2 * b; omega
    have h3 : StrictMono fun n : ℕ => 2 * n + 1 := fun a b hab => by
      show 2 * a + 1 < 2 * b + 1; omega
    have hsubC : ∀ g : ℕ → ℕ, (range fun n => f (g n)) ⊆ C := by
      rintro g _ ⟨n, rfl⟩
      exact hfC _
    have hinf : ∀ g : ℕ → ℕ, StrictMono g → (range fun n => f (g n)).Infinite := fun g hg =>
      infinite_range_of_injective (hf.comp hg).injective
    by_cases h : AlmostSub A (range fun n => f (2 * n))
    · refine ⟨_, hsubC _, hinf _ h3, hinf _ h3, fun h' => ?_⟩
      refine AlmostSub.infinite_inter hA h h' (finite_empty.subset ?_)
      rintro _ ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
      have := hf.injective hn
      omega
    · exact ⟨_, hsubC _, hinf _ h2, hinf _ h2, h⟩
  · obtain ⟨B, -, hB, hmem⟩ := h Set.univ Set.infinite_univ
    exact (hmem ⟨O B, ⟨B, hB⟩, rfl⟩).2 (AlmostSub.refl B)

theorem exists_hh_family :
    ∃ F : Set (Set (Set ℕ)), #F = hh ∧ (∀ O ∈ F, DenseOpen O) ∧
      ¬ DenseInter (fun O : F => O.1) := by
  obtain ⟨F, -, h⟩ := exists_not_denseInter
  have hne : {κ : Cardinal.{0} | ∃ F : Set (Set (Set ℕ)), #F = κ ∧ (∀ O ∈ F, DenseOpen O) ∧
      ¬ DenseInter (fun O : F => O.1)}.Nonempty := ⟨_, F, rfl, h⟩
  exact csInf_mem hne

theorem hh_le_continuum : hh ≤ 𝔠 := by
  obtain ⟨F, hF, h⟩ := exists_not_denseInter
  exact (csInf_le' (s := {κ : Cardinal.{0} | ∃ F : Set (Set (Set ℕ)), #F = κ ∧
    (∀ O ∈ F, DenseOpen O) ∧ ¬ DenseInter (fun O : F => O.1)}) ⟨F, rfl, h⟩).trans hF

/-- Fewer than `𝔥` dense open families have a dense intersection. -/
theorem denseInter_of_lt_hh {J : Type} (O : J → Set (Set ℕ)) (hO : ∀ j, DenseOpen (O j))
    (hJ : #J < hh) : DenseInter O := by
  intro A hA
  have h : DenseInter (fun P : range O => P.1) := by
    by_contra hc
    refine hJ.not_ge (le_trans (csInf_le' ⟨range O, rfl, ?_, hc⟩) mk_range_le)
    rintro _ ⟨j, rfl⟩
    exact hO j
  obtain ⟨B, hBA, hB, hmem⟩ := h A hA
  exact ⟨B, hBA, hB, fun j => hmem ⟨O j, j, rfl⟩⟩

theorem aleph0_lt_hh : ℵ₀ < hh := by
  by_contra! h
  obtain ⟨F, hF, hO, hn⟩ := exists_hh_family
  have : Countable F := mk_le_aleph0_iff.1 (hF.le.trans h)
  exact hn (denseInter_countable _ fun O => hO O.1 O.2)

/-- The index set of an enumeration of length `𝔥`. -/
abbrev HIdx : Type := hh.ord.ToType

theorem mk_HIdx : #HIdx = hh := by simp [HIdx]

instance : Nonempty HIdx := by
  rw [← mk_ne_zero_iff, mk_HIdx]
  exact (aleph0_pos.trans aleph0_lt_hh).ne'

theorem mk_Iio_HIdx (i : HIdx) : #(Iio i) < hh :=
  (Cardinal.mk_Iio_lt i (by simp)).trans_eq mk_HIdx

theorem mk_Iic_HIdx (i : HIdx) : #(Iic i) < hh := by
  have : Iic i = insert i (Iio i) := by
    ext x; simp [le_iff_eq_or_lt]
  rw [this]
  refine mk_insert_le.trans_lt ?_
  exact add_lt_of_lt aleph0_lt_hh.le (mk_Iio_HIdx i) (one_lt_aleph0.trans aleph0_lt_hh)

instance : NoMaxOrder HIdx := by
  refine ⟨fun i => ?_⟩
  by_contra! h
  have huniv : Iic i = Set.univ := Set.eq_univ_of_forall h
  have := mk_Iic_HIdx i
  rw [huniv, mk_univ, mk_HIdx] at this
  exact lt_irrefl _ this

/-- A decreasing sequence of length `𝔥` of dense open families with empty intersection. -/
theorem exists_hh_sequence :
    ∃ O : HIdx → Set (Set ℕ), (∀ a, DenseOpen (O a)) ∧
      ∀ B : Set ℕ, B.Infinite → ∃ a, B ∉ O a := by
  obtain ⟨F, hF, hO, hn⟩ := exists_hh_family
  obtain ⟨e⟩ : Nonempty (HIdx ≃ F) := Cardinal.eq.1 (mk_HIdx.trans hF.symm)
  obtain ⟨A, hA, hbad⟩ : ∃ A : Set ℕ, A.Infinite ∧
      ∀ B ⊆ A, B.Infinite → ∃ a, B ∉ (e a).1 := by
    by_contra! hc
    refine hn fun A hA => ?_
    obtain ⟨B, hBA, hB, h⟩ := hc A hA
    refine ⟨B, hBA, hB, fun j => ?_⟩
    have := h (e.symm j)
    rwa [e.apply_symm_apply] at this
  -- transport the families into `A`
  let i := Nat.nth (· ∈ A)
  have him : StrictMono i := Nat.nth_strictMono hA
  have hiA : ∀ n, i n ∈ A := fun n => Nat.nth_mem_of_infinite hA n
  have hinf : ∀ B : Set ℕ, B.Infinite → (i '' B).Infinite := fun B hB =>
    hB.image him.injective.injOn
  refine ⟨fun a => {B | B.Infinite ∧ ∀ b ≤ a, i '' B ∈ (e b).1}, fun a => ⟨?_, ?_⟩, ?_⟩
  · intro C hC
    obtain ⟨D, hDC, hD, h⟩ := denseInter_of_lt_hh (fun b : Iic a => (e b.1).1)
      (fun b => hO _ (e b.1).2) (mk_Iic_HIdx a) (i '' C) (hinf C hC)
    have himg : i '' (i ⁻¹' D) = D := image_preimage_eq_of_subset
      (hDC.trans (image_subset_range _ _))
    have hpre : (i ⁻¹' D).Infinite := fun hf => hD (himg ▸ hf.image i)
    refine ⟨i ⁻¹' D, fun n hn => ?_, hpre, hpre, fun b hb => himg.symm ▸ h ⟨b, hb⟩⟩
    obtain ⟨m, hm, hmn⟩ := hDC hn
    rwa [← him.injective hmn]
  · rintro B ⟨-, hB⟩ C hC hCB
    refine ⟨hC, fun b hb => (hO _ (e b).2).mono _ (hB b hb) _ (hinf C hC) ?_⟩
    rw [AlmostSub, ← image_sdiff him.injective]
    exact Finite.image i hCB
  · intro B hB
    have hsub : i '' B ⊆ A := by
      rintro _ ⟨n, -, rfl⟩
      exact hiA n
    obtain ⟨a, ha⟩ := hbad _ hsub (hinf B hB)
    exact ⟨a, fun h => ha (h.2 a le_rfl)⟩

/-- `𝔥` has uncountable cofinality. -/
theorem exists_upperBound (a : ℕ → HIdx) : ∃ b : HIdx, ∀ n, a n < b := by
  by_contra! hc
  obtain ⟨F, hF, hO, hn⟩ := exists_hh_family
  obtain ⟨e⟩ : Nonempty (HIdx ≃ F) := Cardinal.eq.1 (mk_HIdx.trans hF.symm)
  -- the intersection of the families with index at most `a n`
  let P : ℕ → Set (Set ℕ) := fun n => {B | B.Infinite ∧ ∀ c : Iic (a n), B ∈ (e c.1).1}
  have hP : ∀ n, DenseOpen (P n) := by
    intro n
    refine ⟨fun C hC => ?_, fun B hB C hC hCB => ⟨hC, fun c =>
      (hO _ (e c.1).2).mono _ (hB.2 c) C hC hCB⟩⟩
    obtain ⟨D, hDC, hD, h⟩ := denseInter_of_lt_hh (fun c : Iic (a n) => (e c.1).1)
      (fun c => hO _ (e c.1).2) (mk_Iic_HIdx _) C hC
    exact ⟨D, hDC, hD, hD, h⟩
  refine hn fun A hA => ?_
  obtain ⟨B, hBA, hB, h⟩ := denseInter_nat P hP A hA
  refine ⟨B, hBA, hB, fun j => ?_⟩
  obtain ⟨n, hn'⟩ := hc (e.symm j)
  have := (h n).2 ⟨e.symm j, hn'⟩
  rwa [e.apply_symm_apply] at this

end CellularCoarseStructures
