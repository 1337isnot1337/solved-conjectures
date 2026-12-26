import WildSevenOne
import WildEightCapacity

/-!
# Prescribed candidates in a seven-set of weight six

The base has six doubled colours and nine single ones. Its nine exterior
stars have eighteen hits in total. After fixing the stars below two hits,
the total deficit bounds how many remaining stars can exceed two hits.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) {B G : Finset V} {p : ℕ}

/-- The additional six-set input when three points can be ineligible. -/
def RainbowFour (W : V → Prop) : Prop :=
  ∀ S : Finset V, S.card = 6 → (F.missing S).card = 0 →
    ∃ D ⊆ S, D.card = 4 ∧ ∀ x ∈ D, W x

variable [DecidableEq C]

/-- U contains all stars below two hits and possibly some with exactly two.
At a fixed position i any d+t unfilled colours include t spokes of
remaining two-hit stars. Distinct colours have distinct mates there. -/
def SixSpokeRule (B : Finset V) : Prop :=
  let r (x : V) := F.hits (F.star Bᶜ B x)
  ∀ U ⊆ Bᶜ, (∀ x ∈ U, r x ≤ 2) → (∀ x ∈ Bᶜ \ U, 2 ≤ r x) →
    let d := ∑ x ∈ U, (2 - r x)
    d ≤ 2 * U.card ∧
    (U.card < 3 → d + 1 ≤ 9 - U.card) ∧
    (U.card < 4 → d ≤ 5 → d + (4 - U.card) ≤ 9 - U.card) ∧
    #((Bᶜ \ U).filter fun x => 2 < r x) ≤ d ∧
    ∀ i ∈ B, #(univ.filter fun c => F.mate c i ∈ Bᶜ \ U) = 9 - U.card ∧
      ∀ D : Finset C, (∀ c ∈ D, F.mate c i ∈ Bᶜ \ U) →
        ∀ t : ℕ, d + t ≤ D.card →
          ∃ E ⊆ D, E.card = t ∧ ∀ c ∈ E, r (F.mate c i) = 2

theorem six_spoke_rule (nv : Fintype.card V = 16) (sz : B.card = 7)
    (hd : (F.doubles B).card = 6) : F.SixSpokeRule B := by
  let r (x : V) := F.hits (F.star Bᶜ B x)
  intro U sub low rest
  let d := ∑ x ∈ U, (2 - r x)
  let R := Bᶜ \ U
  let high := R.filter fun x => 2 < r x
  have total : ∑ x ∈ Bᶜ, r x = 18 := by rw [F.sum_hits Bᶜ sz, hd]
  have outside : Bᶜ.card = 9 := by rw [card_compl, nv, sz]
  have picked : d + ∑ x ∈ U, r x = 2 * U.card := by
    unfold d
    rw [← sum_add_distrib, sum_congr rfl (fun x hx => Nat.sub_add_cancel (low x hx)),
      sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have few : high.card ≤ d := by
    have bound := sum_le_sum (s := R) (fun x hx =>
      show 2 + (if 2 < r x then 1 else 0) ≤ r x by
        have h : 2 ≤ r x := rest x hx
        split <;> omega)
    rw [sum_add_distrib, ← card_filter, sum_const, nsmul_eq_mul, Nat.cast_id,
      mul_comm R.card] at bound
    change 2 * R.card + high.card ≤ ∑ x ∈ R, r x at bound
    have mass : ∑ x ∈ R, r x + ∑ x ∈ U, r x = 18 := (sum_sdiff sub).trans total
    have sizeR : R.card = 9 - U.card := (card_sdiff_of_subset sub).trans (by rw [outside])
    omega
  have small : d ≤ 2 * U.card := by omega
  refine ⟨small, ?_, ?_, few, ?_⟩
  · change U.card < 3 → d + 1 ≤ 9 - U.card
    omega
  · change U.card < 4 → d ≤ 5 → d + (4 - U.card) ≤ 9 - U.card
    omega
  intro i hi
  constructor
  · have count : #(univ.filter fun c => F.mate c i ∈ R) = R.card := by
      apply card_bij (fun c _ => F.mate c i)
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ eq => F.colour_mate_inj i eq
      intro x hx
      have ne : i ≠ x := fun e => mem_compl.mp (mem_sdiff.mp hx).1 (e ▸ hi)
      have eq := (F.edge (F.colour i x) i x ne).mp rfl
      exact ⟨F.colour i x, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hx⟩, eq⟩
    exact count.trans ((card_sdiff_of_subset sub).trans (by rw [outside]))
  intro D slots t many
  let level := D.filter fun c => r (F.mate c i) = 2
  have cover : (D \ level).card ≤ high.card := by
    refine card_le_card_of_injOn (fun c => F.mate c i) ?_ (F.colour_mate_inj i).injOn
    intro c hc
    obtain ⟨ins,out⟩ := mem_sdiff.mp hc
    have hx := slots c ins
    exact mem_filter.mpr ⟨hx, lt_of_le_of_ne (rest _ hx)
      (fun eq => out (mem_filter.mpr ⟨ins,eq.symm⟩))⟩
  have inside : level ⊆ D := filter_subset _ _
  rw [card_sdiff_of_subset inside] at cover
  change d + t ≤ D.card at many
  obtain ⟨E,sub,sz⟩ := exists_subset_card_eq (show t ≤ level.card by omega)
  exact ⟨E, sub.trans inside, sz, fun _ h => (mem_filter.mp (sub h)).2⟩

/-- The information supplied to the search at p eligible vertices.
For five vertices, the rainbow input also constrains six-sets containing
three eligible points. The six-candidate search does not use this field. -/
structure SixCandidateBase (p : ℕ) (B G : Finset V) : Prop where
  size : B.card = 7
  subset : G ⊆ B
  prescribed : G.card = p
  losing : ∀ x ∈ G, ¬ F.Winning x
  six : ∀ S : Finset V, S.card = 6 → (S \ G).card ≤ 2 → 2 ≤ (F.missing S).card
  rainbow : p = 5 → ∀ S : Finset V, S.card = 6 → (S \ G).card ≤ 3 → 1 ≤ (F.missing S).card
  weight : (F.collisions B).card = 6
  clean : F.NoTriple B
  doubles : (F.doubles B).card = 6
  palette : (F.missing B).card = 0
  cores : ∃ S ⊆ B, 3 ≤ S.card ∧ ∀ x ∈ S, F.Core (B.erase x)
  hits : ∑ x ∈ Bᶜ, F.hits (F.star Bᶜ B x) = 18
  spokes : F.SixSpokeRule B
  capacity : p = 5 → F.NineCapacity B

/-- External exclusion, with the number of eligible vertices specified. -/
structure SixCandidateTest (p : ℕ) : Prop where
  scope : p = 5 ∨ p = 6
  exclude : ∀ B G : Finset V, F.SixCandidateBase p B G → False

private theorem eligible_at_six (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : p = 5 → F.RainbowFour F.Winning)
    (test : F.SixCandidateTest p) (sz : B.card = 7) (wt : (F.collisions B).card = 6)
    (sub : G ⊆ B) (size : G.card = p) : ∃ x ∈ G, F.Winning x := by
  by_contra none
  have losing (x) (hx : x ∈ G) (win : F.Winning x) := none ⟨x,hx,win⟩
  have bound (S D : Finset V) (incl : D ⊆ S) (wins : ∀ x ∈ D, F.Winning x) :
      D.card ≤ (S \ G).card :=
    card_le_card fun x hx => mem_sdiff.mpr ⟨incl hx, fun h => losing x h (wins x hx)⟩
  have six (S : Finset V) (len : S.card = 6) (few : (S \ G).card ≤ 2) :
      2 ≤ (F.missing S).card := by
    by_contra! small
    obtain ⟨D,incl,num,wins⟩ := rich S len (by omega)
    have := bound S D incl wins
    omega
  have coarse (hp : p = 5) (S : Finset V) (len : S.card = 6) (few : (S \ G).card ≤ 3) :
      1 ≤ (F.missing S).card := by
    by_contra! small
    obtain ⟨D,incl,num,wins⟩ := rainbow hp S len (by omega)
    have := bound S D incl wins
    omega
  obtain ⟨palette,counts⟩ := F.seven_counts nc sz
  have clean : F.NoTriple B := by
    rcases F.seven_cases nc sz (by omega) with h | h
    · exact h.1
    omega
  have hd : (F.doubles B).card = 6 := by omega
  have few : (B \ G).card ≤ 2 := by
    rw [card_sdiff_of_subset sub, sz, size]
    have := test.scope
    omega
  have cores := F.three_cores nc sz clean hd (fun S incl len =>
    six S len ((card_le_card (sdiff_subset_sdiff_left _ incl)).trans few))
  exact test.exclude B G ⟨sz, sub, size, losing, six, coarse, wt, clean, hd, by omega,
    cores, by rw [F.sum_hits Bᶜ sz, hd], F.six_spoke_rule nv sz hd, fun _ => F.nine_capacity nv sz⟩

/-- Six candidates need only the three-winner input for rich six-sets. -/
theorem winner_of_six_candidates (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (test : F.SixCandidateTest 6)
    (sz : B.card = 7) (wt : (F.collisions B).card = 6)
    (sub : G ⊆ B) (size : G.card = 6) : ∃ x ∈ G, F.Winning x :=
  F.eligible_at_six nv nc rich (fun h => by contradiction) test sz wt sub size

/-- One winner lies among any p prescribed vertices of a weight-six base. -/
theorem winner_of_weight_six (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (test : F.SixCandidateTest p) (sz : B.card = 7) (wt : (F.collisions B).card = 6)
    (sub : G ⊆ B) (size : G.card = p) : ∃ x ∈ G, F.Winning x :=
  F.eligible_at_six nv nc rich (fun _ => rainbow) test sz wt sub size

/-- At least three winners for five candidates, or two for six candidates. -/
theorem many_at_weight_six (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (test : F.SixCandidateTest p) (sz : B.card = 7) (wt : (F.collisions B).card = 6) :
    ∃ D ⊆ B, D.card = 8 - p ∧ ∀ x ∈ D, F.Winning x := by
  classical
  let wins := B.filter F.Winning
  have inside : wins ⊆ B := filter_subset _ _
  have enough : 8 - p ≤ wins.card := by
    by_contra! few
    have spare : p ≤ (B \ wins).card := by
      rw [card_sdiff_of_subset inside, sz]
      omega
    obtain ⟨G,sub,size⟩ := exists_subset_card_eq spare
    obtain ⟨x,hx,win⟩ := F.winner_of_weight_six nv nc rich rainbow test sz wt
      (sub.trans sdiff_subset) size
    obtain ⟨hb,out⟩ := mem_sdiff.mp (sub hx)
    exact out (mem_filter.mpr ⟨hb,win⟩)
  obtain ⟨D,sub,size⟩ := exists_subset_card_eq enough
  exact ⟨D, sub.trans inside, size, fun _ h => (mem_filter.mp (sub h)).2⟩

end WildFour.Factorization
