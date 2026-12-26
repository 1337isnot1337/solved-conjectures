import WildSevenTests
import WildElevenRows

/-!
# Collision weights on nine vertices

The heavy case assumes at least four collisions on every six-subset.
Counting four-point collisions inside the seven-, eight- and nine-sets
bounds the possible frequencies of the fifteen colours. The endpoint
counts follow the method in WildElevenRows.
-/

namespace WildFour.Factorization
open Finset Eleven

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
  {O : Finset V}

private theorem subset_bound {T : Finset V} {k m : ℕ} (hk : 4 ≤ k)
    (bound : ∀ B ⊆ O, B.card = k → m ≤ (F.collisions B).card) (sub : T ⊆ O) :
    T.card.choose k * m ≤ (T.card - 4).choose (k - 4) * (F.collisions T).card := by
  have low : (∑ _ ∈ T.powersetCard k, m) ≤
      ∑ B ∈ T.powersetCard k, (F.collisions B).card :=
    sum_le_sum fun B h => bound B ((mem_powersetCard.mp h).1.trans sub)
      (mem_powersetCard.mp h).2
  rwa [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ hk] at low

private theorem nine_weights (size : O.card = 9)
    (six : ∀ B ⊆ O, B.card = 6 → 4 ≤ (F.collisions B).card) :
    (∀ B ⊆ O, B.card = 7 → 10 ≤ (F.collisions B).card) ∧
    (∀ B ⊆ O, B.card = 8 → 20 ≤ (F.collisions B).card) ∧
    36 ≤ (F.collisions O).card := by
  have seven (B : Finset V) (sub : B ⊆ O) (sz : B.card = 7) :
      10 ≤ (F.collisions B).card := by
    have h := F.subset_bound (by decide) six sub
    rw [sz] at h
    change 7 * 4 ≤ 3 * _ at h
    omega
  refine ⟨seven, ?_, ?_⟩
  · intro B sub sz
    have h := F.subset_bound (by decide) seven sub
    rw [sz] at h
    change 8 * 10 ≤ 4 * _ at h
    omega
  · have h := F.subset_bound (by decide) seven (Subset.refl _)
    rw [size] at h
    change 36 * 10 ≤ 10 * _ at h
    omega

private theorem nine_frequencies [Fintype V] (nv : Fintype.card V = 16)
    (nc : Fintype.card C = 15) (size : O.card = 9) :
    (∀ c, (F.ends O c).card = 2 ∨ (F.ends O c).card = 4 ∨
      (F.ends O c).card = 6 ∨ (F.ends O c).card = 8) ∧
    (colours F O 4).card + 2 * (colours F O 6).card + 3 * (colours F O 8).card = 21 ∧
    (F.collisions O).card = (colours F O 4).card + 3 * (colours F O 6).card +
      6 * (colours F O 8).card := by
  have range (c : C) : (F.ends O c).card = 2 ∨ (F.ends O c).card = 4 ∨
      (F.ends O c).card = 6 ∨ (F.ends O c).card = 8 := by
    have := F.endpoints_range O c
    have := F.endpoints_even O c
    omega
  have sizes (c : C) : (F.ends O c).card = 2 +
      2 * (if (F.ends O c).card = 4 then 1 else 0) +
      4 * (if (F.ends O c).card = 6 then 1 else 0) +
      6 * (if (F.ends O c).card = 8 then 1 else 0) := by
    rcases range c with h | h | h | h <;> rw [h] <;> decide
  have weights (c : C) : (F.ends O c).card * ((F.ends O c).card - 2) =
      8 * (if (F.ends O c).card = 4 then 1 else 0) +
      24 * (if (F.ends O c).card = 6 then 1 else 0) +
      48 * (if (F.ends O c).card = 8 then 1 else 0) := by
    rcases range c with h | h | h | h <;> rw [h] <;> decide
  have s := sum_congr (s₁ := univ) rfl (fun c _ => sizes c)
  have w := sum_congr (s₁ := univ) rfl (fun c _ => weights c)
  rw [F.mass, size, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← card_filter, ← card_filter, ← card_filter, sum_const, nsmul_eq_mul,
    card_univ, nc] at s
  rw [← F.collision_mass, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← card_filter, ← card_filter, ← card_filter] at w
  refine ⟨range, ?_, ?_⟩ <;> unfold colours <;> omega

/-- If seven colours occur four times, two vertices meet all seven.
Deleting both leaves at most two edges of each such colour, except that
the colour of the deleted edge can have three. This would leave at most
nine collisions, contradicting the seven-set bound. -/
private theorem few_frequent (size : O.card = 9)
    (seven : ∀ B ⊆ O, B.card = 7 → 10 ≤ (F.collisions B).card)
    (range : ∀ c, (F.ends O c).card = 2 ∨ (F.ends O c).card = 4 ∨
      (F.ends O c).card = 6 ∨ (F.ends O c).card = 8)
    (balance : (colours F O 4).card + 2 * (colours F O 6).card +
      3 * (colours F O 8).card = 21) : (colours F O 8).card ≤ 6 := by
  classical
  by_contra big
  have freq : (colours F O 8).card = 7 := by omega
  have dichotomy (c : C) : (F.ends O c).card = 2 ∨ (F.ends O c).card = 8 := by
    rcases range c with h | h | h | h
    · exact Or.inl h
    · have := card_pos.mpr (show (colours F O 4).Nonempty from ⟨c, mem_colours.mpr h⟩)
      omega
    · have := card_pos.mpr (show (colours F O 6).Nonempty from ⟨c, mem_colours.mpr h⟩)
      omega
    · exact Or.inr h
  let D := (colours F O 8).biUnion fun c => O \ F.ends O c
  have missed : D.card ≤ 7 := by
    have bound (c : C) (hc : c ∈ colours F O 8) : (O \ F.ends O c).card = 1 := by
      rw [card_sdiff_of_subset (show F.ends O c ⊆ O from filter_subset _ _),
        size, mem_colours.mp hc]
    exact card_biUnion_le.trans (by rw [sum_const_nat bound, freq])
  have full {x : V} (h : x ∈ O \ D) (c : C) (hc : (F.ends O c).card = 8) :
      F.mate c x ∈ O := by
    obtain ⟨hx, out⟩ := mem_sdiff.mp h
    by_contra miss
    exact out (mem_biUnion.mpr ⟨c, mem_colours.mpr hc, mem_sdiff.mpr
      ⟨hx, fun mem => miss (mem_filter.mp mem).2⟩⟩)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp
    (show 1 < (O \ D).card from lt_of_lt_of_le (by omega : 1 < O.card - D.card)
      (le_card_sdiff D O))
  have xo := (mem_sdiff.mp hx).1
  have yo : y ∈ O.erase x := mem_erase.mpr ⟨ne.symm, (mem_sdiff.mp hy).1⟩
  let T := (O.erase x).erase y
  have sub : T ⊆ O := (erase_subset _ _).trans (erase_subset _ _)
  have lo := seven T sub (by unfold T; rw [card_erase_of_mem yo, card_erase_of_mem xo, size])
  have cap (c : C) (_ : c ∈ univ) :
      (F.ends T c).card * ((F.ends T c).card - 2) ≤
      8 * (if (F.ends O c).card = 8 then 1 else 0) +
      (if c = F.colour y x then 16 else 0) := by
    have first := erase_ends F xo c
    have second := erase_ends F yo c
    unfold T
    rcases dichotomy c with hc | hc
    · have bound : (F.ends ((O.erase x).erase y) c).card ≤ 2 := by omega
      rw [Nat.sub_eq_zero_of_le bound, mul_zero]
      exact Nat.zero_le _
    have link : c = F.colour y x ↔ F.mate c y = x :=
      eq_comm.trans (F.edge c _ _ ne.symm)
    rw [hc, ite_eq_left (full hx c hc)] at first
    simp only [mem_erase, full hy c hc, and_true] at second
    simp only [hc, link, ite_true]
    by_cases e : F.mate c y = x
    · simp [e] at second ⊢
      rw [show (F.ends ((O.erase x).erase y) c).card = 6 by omega]
    · simp [e] at second ⊢
      rw [show (F.ends ((O.erase x).erase y) c).card = 4 by omega]
  have total := sum_le_sum cap
  rw [← F.collision_mass, sum_add_distrib, ← mul_sum, ← card_filter,
    sum_ite_eq', ite_eq_left (mem_univ _)] at total
  unfold colours at freq
  omega

/-- Each colour on four internal edges has a single crossing edge. With
at most six such colours, some exterior centre avoids all of them. Each
singleton colour crosses to all seven centres. -/
private theorem low_centre [Fintype V] (nv : Fintype.card V = 16) (size : O.card = 9)
    (few : (colours F O 8).card ≤ 6) :
    ∃ e ∉ O, (∀ c, (F.ends O c).card = 8 → F.mate c e ∉ O) ∧
      ∀ c, (F.ends O c).card = 2 → F.mate c e ∈ O := by
  let D := (colours F O 8).biUnion fun c => Oᶜ.filter fun x => F.mate c x ∈ O
  have sz : Oᶜ.card = 7 := by rw [card_compl, nv, size]
  have small : D.card ≤ 6 := by
    have count (c : C) (hc : c ∈ colours F O 8) :
        (Oᶜ.filter fun x => F.mate c x ∈ O).card = 1 := by
      have h := F.cross O c
      rw [mem_colours.mp hc, size] at h
      omega
    exact card_biUnion_le.trans (by rw [sum_const_nat count, mul_one]; exact few)
  obtain ⟨e, he, out⟩ := exists_mem_notMem_of_card_lt_card (show D.card < Oᶜ.card by omega)
  refine ⟨e, mem_compl.mp he, fun c hc meet =>
    out (mem_biUnion.mpr ⟨c, mem_colours.mpr hc, mem_filter.mpr ⟨he, meet⟩⟩), ?_⟩
  intro c hc
  have count := F.cross O c
  rw [hc, size] at count
  have all := eq_of_subset_of_card_le
    (filter_subset (fun x => F.mate c x ∈ O) Oᶜ) (by omega)
  exact (mem_filter.mp (show e ∈ Oᶜ.filter (fun x => F.mate c x ∈ O) by rwa [all])).2

/-- The nine-vertex configurations tested in highten.cpp. Colour classes
are indexed by endpoint counts, twice their internal edge frequencies. -/
structure NineHeavy (O : Finset V) : Prop where
  size : O.card = 9
  palette : Fintype.card C = 15
  six : ∀ S ⊆ O, S.card = 6 → 4 ≤ (F.collisions S).card
  seven : ∀ B ⊆ O, B.card = 7 → 10 ≤ (F.collisions B).card
  eight : ∀ X ⊆ O, X.card = 8 → 20 ≤ (F.collisions X).card
  lower : 36 ≤ (F.collisions O).card
  range : ∀ c, (F.ends O c).card = 2 ∨ (F.ends O c).card = 4 ∨
    (F.ends O c).card = 6 ∨ (F.ends O c).card = 8
  balance : (colours F O 4).card + 2 * (colours F O 6).card + 3 * (colours F O 8).card = 21
  weight : (F.collisions O).card = (colours F O 4).card + 3 * (colours F O 6).card +
    6 * (colours F O 8).card
  deficit : (F.collisions O).card + (colours F O 4).card + (colours F O 6).card = 42
  narrow : (colours F O 4).card + (colours F O 6).card ≤ 6
  few : (colours F O 8).card ≤ 6

/-- External exclusion of the support, edge and single-centre assignments
in highten.cpp. Only the seven-sets through the selected centre are needed. -/
def NineHeavyTest : Prop :=
  ∀ O : Finset V, F.NineHeavy O → ∀ e ∉ O,
    (∀ c, (F.ends O c).card = 8 → F.mate c e ∉ O) →
    (∀ c, (F.ends O c).card = 2 → F.mate c e ∈ O) →
    (∀ S ⊆ O, S.card = 6 → 7 ≤ (F.collisions (insert e S)).card) → False

/-- The heavy exclusion leaves an ordinary six-set of weight three. -/
theorem nine_tight [Fintype V] (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.NineHeavyTest) (size : O.card = 9) (six : F.OrdinaryThree O)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    ∃ S ⊆ O, S.card = 6 ∧ (F.collisions S).card = 3 := by
  by_contra none
  have four (S : Finset V) (sub : S ⊆ O) (sz : S.card = 6) : 4 ≤ (F.collisions S).card := by
    have := six S sub sz
    have ne : (F.collisions S).card ≠ 3 := fun h => none ⟨S, sub, sz, h⟩
    omega
  obtain ⟨seven, eight, lower⟩ := F.nine_weights size four
  obtain ⟨range, balance, weight⟩ := F.nine_frequencies nv nc size
  have few := F.few_frequent size seven range balance
  have heavy : F.NineHeavy O :=
    ⟨size, nc, four, seven, eight, lower, range, balance, weight, by omega, by omega, few⟩
  obtain ⟨e, out, misses, singles⟩ := F.low_centre nv size few
  exact checks O heavy e out misses singles fun S sub sz => one S sub sz e out


/-! ## Weight changes in the support and edge tests

Use only natural numbers. The three negative terms from the corrections
on a triangle are on the left side of the identity.
-/

/-- Collisions containing the vertex x, counted by its incident colours. -/
def nineLoss (T : Finset V) (x : V) : ℕ :=
  ∑ c, if F.mate c x ∈ T then (F.ends T c).card / 2 - 1 else 0

/-- Number of repeated colours incident with both vertices. -/
def nineCommon (T : Finset V) (x y : V) : ℕ :=
  (univ.filter fun c => F.mate c x ∈ T ∧ F.mate c y ∈ T ∧ 4 ≤ (F.ends T c).card).card

/-- The surplus contribution of the edge xy beyond the common colour. -/
def nineExtra (T : Finset V) (x y : V) : ℕ :=
  (F.ends T (F.colour x y)).card / 2 - 2

/-- Whether a second edge of the colour of xy meets z. -/
def nineThird (T : Finset V) (x y z : V) : ℕ :=
  if F.mate (F.colour x y) z ∈ T then 1 else 0

/-- The vertex equation holds without a size assumption. -/
theorem nine_loss {x : V} (hx : x ∈ O) :
    (F.collisions (O.erase x)).card + F.nineLoss O x = (F.collisions O).card := by
  have point (c : C) :
      (F.ends (O.erase x) c).card * ((F.ends (O.erase x) c).card - 2) +
        8 * (if F.mate c x ∈ O then (F.ends O c).card / 2 - 1 else 0) =
      (F.ends O c).card * ((F.ends O c).card - 2) := by
    rw [erase_ends F hx c]
    split
    · let m := (F.ends (O.erase x) c).card
      have even : m % 2 = 0 := F.endpoints_even _ _
      change m * (m - 2) + 8 * ((m + 2) / 2 - 1) = (m + 2) * (m + 2 - 2)
      rw [Nat.add_sub_cancel, show 8 * ((m+2)/2-1) = 4*m by omega]
      by_cases h : m = 0
      · simp [h]
      have hmul := congrArg (m * ·) (Nat.sub_add_cancel (by omega : 2 ≤ m))
      nlinarith only [hmul]
    · simp
  have h := sum_congr (s₁ := univ) rfl (fun c _ => point c)
  rw [sum_add_distrib, ← mul_sum, ← F.collision_mass, ← F.collision_mass] at h
  unfold nineLoss
  omega

private def joint (T : Finset V) (x y : V) (c : C) : ℕ :=
  if F.mate c y = x then (F.ends T c).card / 2 - 1
  else if F.mate c x ∈ T ∧ F.mate c y ∈ T then 1 else 0

/-- A pair of distinct edges of colour c survives at y after deleting x
unless x lies on one of them. -/
private theorem joint_sum {x y : V} (hx : x ∈ O) (hy : y ∈ O) (xy : x ≠ y) :
    F.nineLoss (O.erase x) y + ∑ c, F.joint O x y c = F.nineLoss O y := by
  unfold nineLoss
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have remove := erase_ends F hx c
  have remain := erase_ends F (mem_erase.mpr ⟨xy.symm, hy⟩) c
  simp only [joint, mem_erase] at remain ⊢
  by_cases e : F.mate c y = x
  · simp [e, hx]
  by_cases hit : F.mate c y ∈ O
  · by_cases first : F.mate c x ∈ O <;> simp [e, hit, first] at remove remain ⊢ <;> omega
  simp [e, hit]

private theorem joint_value {x y : V} (hx : x ∈ O) (hy : y ∈ O) (xy : x ≠ y) :
    (∑ c, F.joint O x y c) = F.nineCommon O x y + F.nineExtra O x y := by
  classical
  have term (c : C) :
      F.joint O x y c =
        (if F.mate c x ∈ O ∧ F.mate c y ∈ O ∧ 4 ≤ (F.ends O c).card then 1 else 0) +
        (if c = F.colour x y then (F.ends O c).card / 2 - 2 else 0) := by
    have link : c = F.colour x y ↔ F.mate c y = x := by
      rw [F.symm x y, eq_comm, F.edge c y x xy.symm]
    rw [joint, link]
    by_cases e : F.mate c y = x
    · have both : F.mate c x ∈ O := by rw [← e, F.invol]; exact hy
      simp [e, hx, both]
      split <;> omega
    have remove := erase_ends F hx c
    have remain := erase_ends F (mem_erase.mpr ⟨xy.symm, hy⟩) c
    simp only [mem_erase] at remain
    by_cases h : F.mate c y ∈ O
    · by_cases g : F.mate c x ∈ O
      · simp [e, h, g] at remove remain ⊢
        omega
      simp [e, g]
    simp [e, h]
  have h := sum_congr (s₁ := univ) rfl (fun c _ => term c)
  rwa [sum_add_distrib, ← card_filter, sum_ite_eq', ite_eq_left (mem_univ _)] at h

/-- The pair equation in terms of losses, intersection, and surplus. -/
theorem nine_pair {x y : V} (hx : x ∈ O) (hy : y ∈ O) (xy : x ≠ y) :
    (F.collisions ((O.erase x).erase y)).card + F.nineLoss O x + F.nineLoss O y =
      (F.collisions O).card + F.nineCommon O x y + F.nineExtra O x y := by
  have d := F.nine_loss hx
  have e := F.nine_loss (mem_erase.mpr ⟨xy.symm, hy⟩)
  have k := F.joint_sum hx hy xy
  rw [F.joint_value hx hy xy] at k
  omega

/-- A collision covering three specified vertices has one edge among
the three, and its other edge contains the remaining vertex. -/
private theorem joint_change {x y z : V} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (∑ c, F.joint O y z c) = (∑ c, F.joint (O.erase x) y z c) +
      F.nineThird O x y z + F.nineThird O x z y + F.nineThird O y z x := by
  classical
  have term (c : C) :
      F.joint O y z c = F.joint (O.erase x) y z c +
        (if c = F.colour x y then (if F.mate c z ∈ O then 1 else 0) else 0) +
        (if c = F.colour x z then (if F.mate c y ∈ O then 1 else 0) else 0) +
        (if c = F.colour y z then (if F.mate c x ∈ O then 1 else 0) else 0) := by
    have edge {a b : V} (ab : a ≠ b) : c = F.colour a b ↔ F.mate c b = a := by
      rw [F.symm a b, eq_comm, F.edge c b a ab.symm]
    simp only [joint, edge xy, edge xz, edge yz, mem_erase]
    by_cases e : F.mate c z = y
    · have other : F.mate c y = z := by rw [← e, F.invol]
      have remove := erase_ends F hx c
      have remain := erase_ends F (mem_erase.mpr ⟨xz.symm, hz⟩) c
      simp [mem_erase, e, xy.symm, hy] at remain
      by_cases hit : F.mate c x ∈ O <;>
        simp [e, other, xy.symm, xz.symm, hit] at remove ⊢ <;> omega
    by_cases f : F.mate c y = x
    · have diff : F.mate c z ≠ x := fun g => yz (F.mate_inj c (f.trans g.symm))
      simp [e, f, diff, hx]
    by_cases g : F.mate c z = x
    · simp [xy, f, g, hx]
    simp [e, f, g]
  have h := sum_congr (s₁ := univ) rfl (fun c _ => term c)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h
  exact h

/-- Triple deletion in the support search. The indicator for the third
vertex is moved to the left for each of the three edge corrections. -/
theorem nine_triple {x y z : V} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (F.collisions (((O.erase x).erase y).erase z)).card +
        F.nineLoss O x + F.nineLoss O y + F.nineLoss O z +
        F.nineThird O x y z + F.nineThird O x z y + F.nineThird O y z x =
      (F.collisions O).card + F.nineCommon O x y + F.nineCommon O x z +
        F.nineCommon O y z + F.nineExtra O x y + F.nineExtra O x z + F.nineExtra O y z := by
  have hy' : y ∈ O.erase x := mem_erase.mpr ⟨xy.symm, hy⟩
  have hz' : z ∈ O.erase x := mem_erase.mpr ⟨xz.symm, hz⟩
  have base := F.nine_loss hx
  have pair := F.nine_pair hy' hz' yz
  have ycost := F.joint_sum hx hy xy
  have zcost := F.joint_sum hx hz xz
  have change := F.joint_change hx hy hz xy xz yz
  rw [F.joint_value hx hy xy] at ycost
  rw [F.joint_value hx hz xz] at zcost
  rw [F.joint_value hy hz yz, F.joint_value hy' hz' yz] at change
  omega

/-- Adding the exterior centre makes one collision per retained
matching edge of each retained spoke colour. Moving the omitted spokes
to the left gives the final test on each six-set in highten.cpp. -/
theorem nine_spokes_loss {S : Finset V} {e : V} (sub : S ⊆ O) (he : e ∉ O) :
    (F.collisions (insert e S)).card + (∑ x ∈ O \ S, (F.ends S (F.colour e x)).card / 2) =
      (F.collisions S).card + ∑ x ∈ O, (F.ends S (F.colour e x)).card / 2 := by
  have out : e ∉ S := fun h => he (sub h)
  have cost : F.nineLoss (insert e S) e = ∑ x ∈ S, (F.ends S (F.colour e x)).card / 2 := by
    simp only [nineLoss, mem_insert, F.ne, false_or, ← sum_filter]
    refine sum_bij (fun c _ => F.mate c e) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ eq => F.colour_mate_inj e eq) ?_ ?_
    · intro x hx
      have eq := (F.edge (F.colour e x) e x (fun h => out (h ▸ hx))).mp rfl
      exact ⟨F.colour e x, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hx⟩, eq⟩
    intro c hc
    have eq := (F.edge c e (F.mate c e) (F.ne c e).symm).mpr rfl
    rw [F.insert_count out c, ite_eq_left (mem_filter.mp hc).2, eq]
    omega
  have base := F.nine_loss (mem_insert_self e S)
  rw [erase_insert out, cost] at base
  rw [← sum_sdiff (f := fun x => (F.ends S (F.colour e x)).card / 2) sub]
  omega

end WildFour.Factorization
