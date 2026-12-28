import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.OrderIsoNat

/-!
# Ladder systems and club guessing at cofinality `ω`

Here `I` is a linear order, which in the main results is a well-order. The case of interest is a
regular cardinal (`IsRegularCardinalOrder I`), whose cofinality `cof I` is its cardinality. A point
`γ` of `I` has cofinality `ω` when `cof (Iio γ) = ℵ₀`. A ladder at `γ` is given by a strictly
increasing sequence with supremum `γ`.

The main result `exists_guessing_ladderSystem` is Shelah's club guessing theorem for points of
cofinality `ω` in a well-order of cofinality above `ω₁`.
`exists_guessing_ladderSystem_of_diamond` derives the same conclusion on `ω₁` from Jensen's diamond
principle.
-/

universe u

open Cardinal Order Set
open scoped Ordinal

namespace OrderedGroupSuitableSets

/-- A ladder system: every `γ` of cofinality `ω` is given a strictly increasing sequence with
supremum `γ`. Values at other points are irrelevant. -/
def IsLadderSystem {I : Type u} [LinearOrder I] (a : I → ℕ → I) : Prop :=
  ∀ γ, cof (Iio γ) = ℵ₀ → StrictMono (a γ) ∧ IsLUB (range (a γ)) γ

/-- The ladder system guesses clubs: every club contains the whole ladder of some point of
cofinality `ω`. -/
def GuessesClubs {I : Type u} [LinearOrder I] (a : I → ℕ → I) : Prop :=
  ∀ D : Set I, IsClub D → ∃ γ, cof (Iio γ) = ℵ₀ ∧ ∀ n, a γ n ∈ D

section Basic

variable {I : Type u} [LinearOrder I]

theorem lt_of_ladder {c : ℕ → I} {γ : I} (hc : StrictMono c) (h : IsLUB (range c) γ) (n : ℕ) :
    c n < γ :=
  (hc n.lt_succ_self).trans_le (h.1 ⟨_, rfl⟩)

theorem exists_ladder_gt {c : ℕ → I} {γ β : I} (h : IsLUB (range c) γ) (hβ : β < γ) :
    ∃ n, β < c n := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_isLUB_iff h).1 hβ
  exact ⟨n, hn⟩

/-- A strictly increasing sequence witnesses cofinality `ω`. -/
theorem cof_Iio_of_ladder {c : ℕ → I} {γ : I} (hc : StrictMono c) (h : IsLUB (range c) γ) :
    cof (Iio γ) = ℵ₀ := by
  have := lift_cof_congr_of_strictMono (α := ℕ) (β := Iio γ)
    (f := fun n => ⟨c n, lt_of_ladder hc h n⟩) (fun _ _ hmn => hc hmn) (by
      rintro ⟨β, hβ⟩
      obtain ⟨n, hn⟩ := exists_ladder_gt h hβ
      exact ⟨_, ⟨n, rfl⟩, hn.le⟩)
  simpa using this.symm

/-- From any sequence below `γ` with supremum `γ` one can extract a ladder, and its members can be
chosen above a given `β < γ`. -/
theorem exists_strictMono_subseq {c : ℕ → I} {γ β : I} (hlt : ∀ n, c n < γ)
    (h : IsLUB (range c) γ) (hβ : β < γ) :
    ∃ φ : ℕ → ℕ, StrictMono (c ∘ φ) ∧ IsLUB (range (c ∘ φ)) γ ∧ ∀ n, β < c (φ n) := by
  have key : ∀ (x : I), x < γ → ∀ n, ∃ m, x < c m ∧ c n ≤ c m := by
    intro x hx n
    obtain ⟨m, hm⟩ := exists_ladder_gt h (max_lt hx (hlt n))
    exact ⟨m, (le_max_left _ _).trans_lt hm, (le_max_right _ _).trans hm.le⟩
  choose g hg1 hg2 using key
  let φ : ℕ → ℕ := fun n => Nat.rec (g β hβ 0) (fun n IH => g (c IH) (hlt IH) (n + 1)) n
  have hs : ∀ n, φ (n + 1) = g (c (φ n)) (hlt _) (n + 1) := fun _ => rfl
  have hmono : StrictMono (c ∘ φ) := strictMono_nat_of_lt_succ fun n => by
    simp only [Function.comp, hs]; exact hg1 _ _ _
  have hge : ∀ n, c n ≤ c (φ n) := by
    rintro (_ | n)
    · exact hg2 _ _ _
    · rw [hs]; exact hg2 _ _ _
  refine ⟨φ, hmono, ⟨?_, fun b hb => h.2 ?_⟩, fun n => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (hlt _).le
  · rintro _ ⟨n, rfl⟩; exact (hge n).trans (hb ⟨n, rfl⟩)
  · exact (hg1 β hβ 0).trans_le (hmono.monotone (Nat.zero_le n))

/-- Every point of cofinality `ω` has a ladder. -/
theorem exists_ladder {γ : I} (h : cof (Iio γ) = ℵ₀) :
    ∃ c : ℕ → I, StrictMono c ∧ IsLUB (range c) γ := by
  obtain ⟨s, hs, hs'⟩ := exists_cof_eq (Iio γ)
  rw [h] at hs'
  have : Nonempty (Iio γ) := cof_ne_zero_iff.1 (by rw [h]; exact aleph0_ne_zero)
  have hsc : s.Countable := by rw [← le_aleph0_iff_set_countable, hs']
  obtain ⟨c, hc⟩ := hsc.exists_eq_range hs.nonempty
  have hno : NoTopOrder (Iio γ) := one_lt_cof_iff.1 (by rw [h]; exact one_lt_aleph0)
  have hL : IsLUB (range fun n => (c n : I)) γ := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact (c n).2.le, fun b hb => ?_⟩
    by_contra hbγ
    push Not at hbγ
    obtain ⟨y, hy⟩ := not_forall.1 (noTopOrder_iff.1 hno ⟨b, hbγ⟩)
    obtain ⟨x, hx, hyx⟩ := hs y
    rw [hc] at hx
    obtain ⟨n, rfl⟩ := hx
    exact hy (Subtype.coe_le_coe.1 ((Subtype.coe_le_coe.2 hyx).trans (hb ⟨n, rfl⟩)))
  obtain ⟨β⟩ := this
  obtain ⟨φ, h1, h2, -⟩ := exists_strictMono_subseq (fun n => (c n).2) hL β.2
  exact ⟨_, h1, h2⟩

theorem exists_isLadderSystem (I : Type u) [LinearOrder I] :
    ∃ a : I → ℕ → I, IsLadderSystem a := by
  classical
  refine ⟨fun γ : I => if h : cof (Iio γ) = ℵ₀ then (exists_ladder h).choose else fun _ => γ, ?_⟩
  intro γ h
  simpa only [h, dite_eq_left] using (exists_ladder h).choose_spec

end Basic

section Regular

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]

omit [WellFoundedLT I] in
theorem bddAbove_of_card_lt {s : Set I} (h : #s < cof I) : BddAbove s :=
  .of_not_isCofinal fun hs => (cof_le hs).not_gt h

omit [WellFoundedLT I] in
theorem bddAbove_range_nat (hI : ℵ₀ < cof I) (c : ℕ → I) : BddAbove (range c) :=
  bddAbove_of_card_lt (((countable_range c).le_aleph0).trans_lt hI)

omit [WellFoundedLT I] in
theorem noMaxOrder_of_cof (hI : ℵ₀ < cof I) : NoMaxOrder I := by
  have : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI).ne'
  exact (noTopOrder_iff_noMaxOrder I).1 (one_lt_cof_iff.1 (one_lt_aleph0.trans hI))

/-- Every bounded nonempty set in a well-order has a least upper bound. -/
theorem exists_isLUB {s : Set I} (h : BddAbove s) : ∃ x, IsLUB s x := by
  obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min (upperBounds s) h
  exact ⟨x, hx, fun y hy => not_lt.1 (hmin y hy)⟩

/-- In uncountable cofinality, a cofinal set contains a ladder at some point above a given `β`. -/
theorem exists_ladder_subset (hI : ℵ₀ < cof I) {F : Set I} (hF : IsCofinal F) (β : I) :
    ∃ (c : ℕ → I) (γ : I), StrictMono c ∧ IsLUB (range c) γ ∧ (∀ n, c n ∈ F) ∧ β < γ := by
  have := noMaxOrder_of_cof hI
  have key : ∀ x : I, ∃ y ∈ F, x < y := fun x => by
    obtain ⟨z, hz⟩ := exists_gt x
    obtain ⟨y, hy, hzy⟩ := hF z
    exact ⟨y, hy, hz.trans_le hzy⟩
  choose f hf hlt using key
  let c : ℕ → I := fun n => f^[n] (f β)
  have hs : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' _ _ _
  have hc : StrictMono c := strictMono_nat_of_lt_succ fun n => by rw [hs]; exact hlt _
  obtain ⟨γ, hγ⟩ := exists_isLUB (bddAbove_range_nat hI c)
  refine ⟨c, γ, hc, hγ, ?_, (hlt β).trans_le (hγ.1 ⟨0, rfl⟩)⟩
  rintro (_ | n)
  · exact hf _
  · rw [hs]; exact hf _

theorem card_Iio_lt_of_type {κ : Cardinal.{u}} (h : typeLT I ≤ κ.ord) (a : I) : #(Iio a) < κ := by
  have h1 : #(Iio a) = (Ordinal.typein (α := I) (· < ·) a).card :=
    (Ordinal.card_typein (r := (· < · : I → I → Prop)) a).symm
  rw [h1, ← lt_ord]
  exact (Ordinal.typein_lt_type (· < · : I → I → Prop) a).trans_le h

theorem card_Iio_lt [IsRegularCardinalOrder I] (a : I) : #(Iio a) < cof I :=
  card_Iio_lt_of_type IsRegularCardinalOrder.type_lt_le_ord_cof a

theorem card_Iic_lt [IsRegularCardinalOrder I] (hI : ℵ₀ < cof I) (a : I) :
    #(Iic a) < cof I := by
  have := noMaxOrder_of_cof hI
  obtain ⟨b, hb⟩ := exists_gt a
  exact (mk_le_mk_of_subset (Iic_subset_Iio.2 hb)).trans_lt (card_Iio_lt b)

end Regular

section Guessing

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]

/-- `lastBelow F α` is the largest element of `F` which is at most `α`, if there is one. -/
noncomputable def lastBelow (F : Set I) (α : I) : I :=
  open Classical in
  if h : ∃ x, IsGreatest (F ∩ Iic α) x then h.choose else α

theorem lastBelow_spec {F : Set I} (hF : IsClub F) {α b : I} (hb : b ∈ F) (hbα : b ≤ α) :
    IsGreatest (F ∩ Iic α) (lastBelow F α) := by
  have hex : ∃ x, IsGreatest (F ∩ Iic α) x := by
    obtain ⟨x, hx⟩ := exists_isLUB (s := F ∩ Iic α) ⟨α, fun _ h => h.2⟩
    exact ⟨x, ⟨hF.isLUB_mem inter_subset_left ⟨b, hb, hbα⟩ hx, hx.2 fun _ h => h.2⟩, hx.1⟩
  unfold lastBelow
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- `γ` is a limit point of `F` from below. -/
def IsLimitOf (F : Set I) (γ : I) : Prop := ∀ β < γ, ∃ x ∈ F, β < x ∧ x < γ

/-- The claim in Shelah's proof: for some club `F` through the least element `o`, the ladders pushed
down into `F` guess every club through `o`. -/
theorem exists_club_pushing (hI : ℵ₁ < cof I) (c : I → ℕ → I) (o : I) (ho : ∀ x, o ≤ x) :
    ∃ F : Set I, IsClub F ∧ o ∈ F ∧ ∀ D : Set I, IsClub D → o ∈ D →
      ∃ γ, cof (Iio γ) = ℵ₀ ∧ IsLimitOf F γ ∧ ∀ n, lastBelow F (c γ n) ∈ D := by
  classical
  have hI0 : ℵ₀ < cof I := aleph0_lt_aleph_one.trans hI
  by_contra hcon
  push Not at hcon
  -- a club that defeats `F`
  have hD : ∀ F : Set I, ∃ D : Set I, IsClub D ∧ o ∈ D ∧ (IsClub F → o ∈ F →
      ∀ γ, cof (Iio γ) = ℵ₀ → IsLimitOf F γ → ∃ n, lastBelow F (c γ n) ∉ D) := by
    intro F
    by_cases hF : IsClub F ∧ o ∈ F
    · obtain ⟨D, h1, h2, h3⟩ := hcon F hF.1 hF.2
      exact ⟨D, h1, h2, fun _ _ => h3⟩
    · exact ⟨univ, .univ, mem_univ _, fun h h' => (hF ⟨h, h'⟩).elim⟩
  choose D hDc hDo hDn using hD
  let J : Type u := (ℵ₁ : Cardinal.{u}).ord.ToType
  have hJcof : cof J = ℵ₁ := by
    rw [Ordinal.cof_toType]; exact isRegular_aleph_one.cof_ord
  have hJcard : #J = ℵ₁ := by rw [mk_toType, card_ord]
  have hJ0 : ℵ₀ < cof J := by rw [hJcof]; exact aleph0_lt_aleph_one
  have := noMaxOrder_of_cof hJ0
  let F : J → Set I := wellFounded_lt.fix fun i IH => ⋂ j : Iio i, IH j j.2 ∩ D (IH j j.2)
  have hFeq : ∀ i, F i = ⋂ j : Iio i, F j ∩ D (F j) := fun i => wellFounded_lt.fix_eq _ i
  have hsub : ∀ {i j}, i < j → F j ⊆ F i ∩ D (F i) := fun {i j} hij => by
    rw [hFeq j]; exact iInter_subset (fun k : Iio j => F k ∩ D (F k)) ⟨i, hij⟩
  have hanti : ∀ {i j}, i ≤ j → F j ⊆ F i := fun {i j} hij => by
    rcases hij.eq_or_lt with rfl | h
    · exact subset_rfl
    · exact (hsub h).trans inter_subset_left
  have hclub : ∀ i, IsClub (F i) ∧ o ∈ F i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i IH =>
      rw [hFeq i]
      refine ⟨IsClub.iInter hI0.ne' ?_ fun j => (IH j j.2).1.inter hI0.ne' (hDc _),
        mem_iInter.2 fun j => ⟨(IH j j.2).2, hDo _⟩⟩
      simp only [Cardinal.lift_id]
      exact ((mk_set_le _).trans_eq hJcard).trans_lt hI
  have hall : IsClub (⋂ i, F i) := by
    refine IsClub.iInter hI0.ne' ?_ fun i => (hclub i).1
    simp only [Cardinal.lift_id]
    rw [hJcard]; exact hI
  obtain ⟨d, γ, hd, hdγ, hdF, -⟩ := exists_ladder_subset hI0 hall.isCofinal o
  have hγ := cof_Iio_of_ladder hd hdγ
  have hlim : ∀ i, IsLimitOf (F i) γ := fun i β hβ => by
    obtain ⟨n, hn⟩ := exists_ladder_gt hdγ hβ
    exact ⟨d n, mem_iInter.1 (hdF n) i, hn, lt_of_ladder hd hdγ n⟩
  -- the projections stabilize
  have hspec : ∀ i α, IsGreatest (F i ∩ Iic α) (lastBelow (F i) α) := fun i α =>
    lastBelow_spec (hclub i).1 (hclub i).2 (ho α)
  have hstab : ∀ α, ∃ i, ∀ j, i ≤ j → lastBelow (F j) α = lastBelow (F i) α := by
    intro α
    obtain ⟨_, ⟨i, rfl⟩, hmin⟩ := wellFounded_lt.has_min (range fun i => lastBelow (F i) α)
      ⟨_, ⟨(exists_ladder_subset hJ0 IsCofinal.univ
        (cof_ne_zero_iff.1 (aleph0_pos.trans hJ0).ne').some).choose 0, rfl⟩⟩
    refine ⟨i, fun j hij => le_antisymm ?_ (not_lt.1 (hmin _ ⟨j, rfl⟩))⟩
    exact (hspec i α).2 ⟨hanti hij (hspec j α).1.1, (hspec j α).1.2⟩
  choose idx hidx using hstab
  obtain ⟨i, hi⟩ := bddAbove_range_nat hJ0 fun n => idx (c γ n)
  obtain ⟨j, hij⟩ := exists_gt i
  obtain ⟨n, hn⟩ := hDn (F i) (hclub i).1 (hclub i).2 γ hγ (hlim i)
  have hle : idx (c γ n) ≤ i := hi ⟨n, rfl⟩
  apply hn
  rw [hidx _ i hle, ← hidx _ j (hle.trans hij.le)]
  exact (hsub hij (hspec j _).1.1).2

/-- **Club guessing** (Shelah), for points of cofinality `ω` in a well-order of cofinality
above `ω₁`. -/
theorem exists_guessing_ladderSystem (hI : ℵ₁ < cof I) :
    ∃ a : I → ℕ → I, IsLadderSystem a ∧ GuessesClubs a := by
  classical
  have hI0 : ℵ₀ < cof I := aleph0_lt_aleph_one.trans hI
  have hne : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI0).ne'
  obtain ⟨o, -, ho'⟩ := wellFounded_lt.has_min (univ : Set I) univ_nonempty
  have ho : ∀ x, o ≤ x := fun x => not_lt.1 (ho' x (mem_univ x))
  obtain ⟨c, hc⟩ := exists_isLadderSystem I
  obtain ⟨F, hF, hoF, hguess⟩ := exists_club_pushing hI c o ho
  have hex : ∀ γ, ∃ a : ℕ → I, cof (Iio γ) = ℵ₀ → (StrictMono a ∧ IsLUB (range a) γ) ∧
      (IsLimitOf F γ → ∀ n, o < a n ∧ ∃ m, a n = lastBelow F (c γ m)) := by
    intro γ
    by_cases hγ : cof (Iio γ) = ℵ₀
    swap
    · exact ⟨fun _ => γ, fun h => (hγ h).elim⟩
    by_cases hl : IsLimitOf F γ
    swap
    · exact ⟨c γ, fun _ => ⟨hc γ hγ, fun h => (hl h).elim⟩⟩
    obtain ⟨hcm, hcl⟩ := hc γ hγ
    have hspec := fun α => lastBelow_spec hF hoF (ho α)
    have hlt : ∀ n, lastBelow F (c γ n) < γ := fun n =>
      (hspec _).1.2.trans_lt (lt_of_ladder hcm hcl n)
    have hlub : IsLUB (range fun n => lastBelow F (c γ n)) γ := by
      refine ⟨by rintro _ ⟨n, rfl⟩; exact (hlt n).le, fun b hb => ?_⟩
      by_contra hbγ
      push Not at hbγ
      obtain ⟨x, hx, hbx, hxγ⟩ := hl b hbγ
      obtain ⟨n, hn⟩ := exists_ladder_gt hcl hxγ
      exact ((hspec _).2 ⟨hx, hn.le⟩ |>.trans (hb ⟨n, rfl⟩)).not_gt hbx
    obtain ⟨φ, h1, h2, h3⟩ :=
      exists_strictMono_subseq hlt hlub ((ho _).trans_lt (lt_of_ladder hcm hcl 0))
    exact ⟨_, fun _ => ⟨⟨h1, h2⟩, fun _ n => ⟨h3 n, φ n, rfl⟩⟩⟩
  choose a ha using hex
  refine ⟨a, fun γ hγ => (ha γ hγ).1, fun D hD => ?_⟩
  obtain ⟨γ, hγ, hl, hn⟩ := hguess (insert o D)
    ⟨by rw [insert_eq]; exact (PartialOrder.dirSupClosed_singleton o).union hD.dirSupClosed,
      hD.isCofinal.mono (subset_insert _ _)⟩ (mem_insert _ _)
  refine ⟨γ, hγ, fun n => ?_⟩
  obtain ⟨h1, m, hm⟩ := (ha γ hγ).2 hl n
  have := hn m
  rw [← hm] at this
  exact this.resolve_left h1.ne'

/-- **Lemma 1** in terms of sets: for every point `γ` of cofinality `ω` there is a set `A γ` below
`γ`, cofinal in `γ` and of order type `ω`, such that every club contains one of the sets `A γ`. -/
theorem lemma_1 (hI : ℵ₁ < cof I) :
    ∃ A : I → Set I,
      (∀ γ, cof (Iio γ) = ℵ₀ → A γ ⊆ Iio γ ∧ (∀ β < γ, ∃ α ∈ A γ, β ≤ α) ∧
        typeLT (A γ) = Ordinal.omega0) ∧
      ∀ D : Set I, IsClub D → ∃ γ, cof (Iio γ) = ℵ₀ ∧ A γ ⊆ D := by
  obtain ⟨a, ha, hg⟩ := exists_guessing_ladderSystem hI
  refine ⟨fun γ => range (a γ), fun γ hγ => ⟨?_, fun β hβ => ?_, ?_⟩, fun D hD => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact lt_of_ladder (ha γ hγ).1 (ha γ hγ).2 n
  · obtain ⟨n, hn⟩ := exists_ladder_gt (ha γ hγ).2 hβ
    exact ⟨_, ⟨n, rfl⟩, hn.le⟩
  · have e := (ha γ hγ).1.orderIso
    have : Ordinal.lift.{u} (typeLT ℕ) = Ordinal.lift.{0} (typeLT (range (a γ))) :=
      Ordinal.lift_type_eq.2 ⟨e.toRelIsoLT⟩
    simpa using this.symm
  · obtain ⟨γ, hγ, h⟩ := hg D hD
    exact ⟨γ, hγ, by rintro _ ⟨n, rfl⟩; exact h n⟩

/-- Jensen's principle `◇` on `I`: some sequence of sets `S γ` guesses every subset `X` of `I`
at stationarily many `γ`. -/
def Diamond (I : Type u) [LinearOrder I] : Prop :=
  ∃ S : I → Set I, ∀ X : Set I, IsStationary {γ | X ∩ Iio γ = S γ}

omit [WellFoundedLT I] in
theorem isLimitOf_of_isLUB {F t : Set I} {γ : I} (ht : t ⊆ {γ | IsLimitOf F γ})
    (hγ : IsLUB t γ) : γ ∈ {γ | IsLimitOf F γ} := by
  intro β hβ
  obtain ⟨x, hx, hβx⟩ := (lt_isLUB_iff hγ).1 hβ
  obtain ⟨y, hy, h1, h2⟩ := ht hx β hβx
  exact ⟨y, hy, h1, h2.trans_le (hγ.1 hx)⟩

/-- On `ω₁`, the principle `◇` gives a ladder system that guesses clubs. -/
theorem exists_guessing_ladderSystem_of_diamond [IsRegularCardinalOrder I] (hI : cof I = ℵ₁)
    (hS : Diamond I) : ∃ a : I → ℕ → I, IsLadderSystem a ∧ GuessesClubs a := by
  classical
  have hI0 : ℵ₀ < cof I := by rw [hI]; exact aleph0_lt_aleph_one
  obtain ⟨S, hS⟩ := hS
  obtain ⟨c, hc⟩ := exists_isLadderSystem I
  let P : I → (ℕ → I) → Prop := fun γ a =>
    StrictMono a ∧ IsLUB (range a) γ ∧ ∀ n, a n ∈ S γ
  refine ⟨fun γ => if h : ∃ a, P γ a then h.choose else c γ, fun γ hγ => ?_, fun D hD => ?_⟩
  · by_cases h : ∃ a, P γ a
    · simp only [h, dite_eq_left]; exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · simp only [h, dite_eq_right, not_false_eq_true]; exact hc γ hγ
  have := noMaxOrder_of_cof hI0
  have hne : Nonempty I := cof_ne_zero_iff.1 (aleph0_pos.trans hI0).ne'
  obtain ⟨o, -, ho'⟩ := wellFounded_lt.has_min (univ : Set I) univ_nonempty
  have hlimclub : IsClub ({γ | IsLimitOf D γ} ∩ Ioi o) := by
    refine ⟨fun t ht hne _ γ hγ => ⟨isLimitOf_of_isLUB (ht.trans inter_subset_left) hγ, ?_⟩,
      fun β => ?_⟩
    · obtain ⟨x, hx⟩ := hne
      exact (ht hx).2.trans_le (hγ.1 hx)
    · obtain ⟨d, γ, hd, hdγ, hdD, hβ⟩ := exists_ladder_subset hI0 hD.isCofinal β
      refine ⟨γ, ⟨fun x hx => ?_, (not_lt.1 (ho' β (mem_univ _))).trans_lt hβ⟩, hβ.le⟩
      obtain ⟨n, hn⟩ := exists_ladder_gt hdγ hx
      exact ⟨d n, hdD n, hn, lt_of_ladder hd hdγ n⟩
  obtain ⟨γ, hγS, hγl, hoγ⟩ := hS D hlimclub
  have hγS : D ∩ Iio γ = S γ := hγS
  -- the countable set `D ∩ Iio γ` contains a ladder at `γ`
  have hcount : (D ∩ Iio γ).Countable := by
    have : (Iio γ).Countable := by
      rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff, ← hI]
      exact card_Iio_lt γ
    exact this.mono inter_subset_right
  obtain ⟨x, hx, -, hxγ⟩ := hγl o hoγ
  obtain ⟨f, hf⟩ := hcount.exists_eq_range ⟨x, hx, hxγ⟩
  have hfm : ∀ n, f n ∈ D ∩ Iio γ := fun n => hf ▸ mem_range_self n
  have hlub : IsLUB (range f) γ := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact (hfm n).2.le, fun b hb => ?_⟩
    by_contra hbγ
    push Not at hbγ
    obtain ⟨y, hy, hby, hyγ⟩ := hγl b hbγ
    exact (hb (hf ▸ ⟨hy, hyγ⟩)).not_gt hby
  obtain ⟨φ, h1, h2, -⟩ := exists_strictMono_subseq (fun n => (hfm n).2) hlub hoγ
  have h : ∃ a, P γ a := ⟨_, h1, h2, fun n => hγS ▸ hfm (φ n)⟩
  refine ⟨γ, cof_Iio_of_ladder h1 h2, fun n => ?_⟩
  simp only [h, dite_eq_left]
  have := h.choose_spec.2.2 n
  rw [← hγS] at this
  exact this.1

end Guessing

end OrderedGroupSuitableSets
