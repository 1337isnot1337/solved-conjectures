import Conjectures.AharoniKormanFishBone.Singular
import Mathlib.Order.Setoid.Partition

/-!
# Every poset of finite width has a spine

A spine of a poset is a chain `C` for which there is a partition of the poset into antichains that
all meet `C`. This module proves the fish bone conjecture of Aharoni and Korman for posets of
finite width, without a restriction on the cardinality (`finite_width_has_spine`). It also proves
the existence of `κ`-stable sets for every infinite cardinal `κ` (`finite_width_has_stable`).

The files of the proof follow the written note
`results/aharoni-korman-fish-bone/PROOF.md`.

* `Basic`: Dilworth's theorem for infinite posets, stable and admissible sets, ends (Section 3).
* `Cutting`: Lemmas 3–6.
* `Counterexample`: Lemmas 7 and 8.
* `Bands`: Lemmas 9–13.
* `StableSets`: Lemma 14 and Theorem 2.
* `Partitions`: spine partitions and Lemma 16.
* `Room`: ends of both types, Lemma 15 and Proposition 17.
* `Good`: good ends, towers, Lemmas 18 and 19.
* `Cofinality`: Lemmas 20–22 and Proposition 23.
* `Gluing`: Lemma 24 and Corollary 25.
* `Towers`: Proposition 26.
* `Singular`: Proposition 27.
-/

universe u

namespace AharoniKormanFishBone

open Cardinal Set

/-- The induction on the cardinality in the proof of Theorem 1. -/
theorem spineUpTo_and_towerSplit (κ : Cardinal.{u}) :
    (ℵ₀ ≤ κ → SpineUpTo κ) ∧ (ℵ₀ < κ → TowerSplit κ) := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
  have hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν := fun ν hν => (ih ν hν).1
  have hS : ∀ ν < κ, ℵ₀ < ν → TowerSplit ν := fun ν hν => (ih ν hν).2
  have key : ℵ₀ < κ → SpineUpTo κ ∧ TowerSplit κ := fun hκ => by
    have h1 : ℵ₀ ≤ κ.ord.cof :=
      Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hκ.le))
    rcases h1.lt_or_eq with h | h
    · exact ⟨proposition_23_1 h hκ hM, proposition_23_2 h hκ hM⟩
    · exact ⟨proposition_27 hκ h.symm hM hS, proposition_26_split hκ h.symm hM hS⟩
  refine ⟨fun hκ => ?_, fun hκ => (key hκ).2⟩
  rcases hκ.lt_or_eq with h | rfl
  · exact (key h).1
  · exact fun P _ _ Q hQ => proposition_17 hQ

variable {P : Type u} [PartialOrder P]

/-- `C` is a spine: a chain that meets every member of some partition into antichains. -/
def IsSpine (C : Set P) : Prop :=
  IsChain (· ≤ ·) C ∧ ∃ 𝒜 : Set (Set P), Setoid.IsPartition 𝒜 ∧
    ∀ A ∈ 𝒜, IsAntichain (· ≤ ·) A ∧ (A ∩ C).Nonempty

/-- The poset has a spine if and only if the whole poset has a spine partition in the sense of
`SpinePartition`. -/
theorem exists_isSpine_iff : (∃ C : Set P, IsSpine C) ↔ HasSpine (univ : Set P) := by
  constructor
  · rintro ⟨C, hC, 𝒜, h𝒜, h⟩
    rcases isEmpty_or_nonempty P with hP | hP
    · exact ⟨id, fun x => hP.elim x, fun x => hP.elim x, fun x => hP.elim x, fun x => hP.elim x⟩
    choose A hA using fun x => (h𝒜.2 x).exists
    choose! c hc using fun A hA => (h A hA).2
    have hcls : ∀ A₁ ∈ 𝒜, ∀ x ∈ A₁, A x = A₁ := fun A₁ h1 x hx =>
      (h𝒜.2 x).unique (hA x) ⟨h1, hx⟩
    refine ⟨fun x => c (A x), fun _ _ => mem_univ _, fun x _ => ?_, fun x _ y _ => ?_,
      fun x _ y _ hxy hne => ?_⟩
    · rw [hcls _ (hA x).1 _ (hc _ (hA x).1).1]
    · exact hC.total (hc _ (hA x).1).2 (hc _ (hA y).1).2
    · have h1 : A y = A x := by
        rw [← hcls _ (hA y).1 _ (hc _ (hA y).1).1, ← hcls _ (hA x).1 _ (hc _ (hA x).1).1, hxy]
      have h2 := (h _ (hA x).1).1
      have hy : y ∈ A x := h1 ▸ (hA y).2
      exact ⟨h2 (hA x).2 hy hne, h2 hy (hA x).2 hne.symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨range f, ?_, (fun c => f ⁻¹' {c}) '' range f, ⟨?_, fun x => ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
      exact hf.chain x trivial y trivial
    · rintro ⟨_, ⟨x, rfl⟩, h⟩
      exact (h ▸ (rfl : x ∈ f ⁻¹' {f x}) : x ∈ (∅ : Set P))
    · refine ⟨f ⁻¹' {f x}, ⟨⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨⟨c, -, rfl⟩, hx⟩
      rw [show f x = c from hx]
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨fun a ha b hb hab => ?_, f x, hf.idem x trivial, x, rfl⟩
      exact (hf.anti a trivial b trivial (Eq.trans ha (Eq.symm hb)) hab).1

/-- Every subset of a union of finitely many chains has a spine partition. -/
theorem hasSpine [ChainCover P] (Q : Set P) : HasSpine Q :=
  (spineUpTo_and_towerSplit (max #Q ℵ₀)).1 (le_max_right _ _) P Q (le_max_left _ _)

/-- **Theorem 1**, the fish bone conjecture for posets of finite width: if all finite antichains
of `P` have at most `w` elements, then `P` has a spine. -/
theorem finite_width_has_spine (w : ℕ)
    (hw : ∀ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ w) :
    ∃ C : Set P, IsChain (· ≤ ·) C ∧ ∃ 𝒜 : Set (Set P), Setoid.IsPartition 𝒜 ∧
      ∀ A ∈ 𝒜, IsAntichain (· ≤ ·) A ∧ (A ∩ C).Nonempty := by
  have : ChainCover P := ⟨w, dilworth w hw⟩
  exact exists_isSpine_iff.2 (hasSpine univ)

/-- **Theorem 2**: if all finite antichains of `P` have at most `w` elements and `κ` is an
infinite cardinal, then there is a set `T` whose elements are exactly the elements of `P` that are
incomparable to fewer than `κ` elements of `T`. -/
theorem finite_width_has_stable (w : ℕ)
    (hw : ∀ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ w)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ T : Set P, ∀ x, x ∈ T ↔ #{y ∈ T | ¬ x ≤ y ∧ ¬ y ≤ x} < κ := by
  have : ChainCover P := ⟨w, dilworth w hw⟩
  obtain ⟨T, hT⟩ := theorem_2 hκ (univ : Set P)
  refine ⟨T, fun x => ?_⟩
  have h1 : {y ∈ T | ¬ x ≤ y ∧ ¬ y ≤ x} = I x ∩ T := by
    ext y
    exact and_comm
  rw [h1]
  exact ⟨fun h => hT.lt h, fun h => hT ▸ (⟨trivial, h⟩ : x ∈ phi κ univ T)⟩

/-- Theorem 1 with the bound on arbitrary antichains, as in the sources. Every member of the
partition meets the chain in exactly one element. -/
theorem exists_spine_of_mk_le (w : ℕ)
    (hw : ∀ A : Set P, IsAntichain (· ≤ ·) A → #A ≤ w) :
    ∃ C : Set P, IsChain (· ≤ ·) C ∧ ∃ 𝒜 : Set (Set P), Setoid.IsPartition 𝒜 ∧
      ∀ A ∈ 𝒜, IsAntichain (· ≤ ·) A ∧ ∃! c, c ∈ A ∩ C := by
  obtain ⟨C, hC, 𝒜, h𝒜, h⟩ := finite_width_has_spine (P := P) w fun s hs => by
    have h1 : #(s : Set P) ≤ w := hw s hs
    rw [show #(s : Set P) = s.card from Cardinal.mk_coe_finset] at h1
    exact_mod_cast h1
  refine ⟨C, hC, 𝒜, h𝒜, fun A hA => ⟨(h A hA).1, ?_⟩⟩
  obtain ⟨c, hc⟩ := (h A hA).2
  refine ⟨c, hc, fun d hd => ?_⟩
  by_contra hne
  rcases hC.total hd.2 hc.2 with h1 | h1
  · exact (h A hA).1 hd.1 hc.1 hne h1
  · exact (h A hA).1 hc.1 hd.1 (Ne.symm hne) h1

/-- `Light` follows from the hypotheses of Lemma 19 in the written note, where the graph on `Z` in
which incomparable elements are adjacent is connected. -/
theorem light_of_connected {κ : Cardinal.{u}} {Z : Set P}
    (hl : ∀ x ∈ Z, #(I x ∩ Z : Set P) < κ) (hc : ∀ x ∈ Z, comp Z x = Z) : Light κ Z where
  light := hl
  conn := fun L R hU hL hR => by
    obtain ⟨x, hx⟩ := hL
    have hxZ : x ∈ Z := hU ▸ Or.inl hx
    exact comp_conn (U := Z) (x := x) L R (hU.trans (hc x hxZ).symm) ⟨x, hx⟩ hR

end AharoniKormanFishBone
