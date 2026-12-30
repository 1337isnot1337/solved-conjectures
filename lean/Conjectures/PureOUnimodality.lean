import Conjectures.PureOUnimodality.Examples
import Conjectures.PureOUnimodality.Family
import Conjectures.PureOUnimodality.General
import Conjectures.PureOUnimodality.Twelve

/-!
# When pure O-sequences must be unimodal

Two questions of Migliore, Nagel and Zanello about the numbers `h l` of monomials of degree `l` that
divide a member of a finite set of monomials of degree `e` in `r` variables, all of which occur.

* `exists_nonunimodal_four_iff` (their Problem 4): a nonunimodal pure O-sequence of socle degree four
  and codimension `r` exists if and only if `r ≥ 13`. The example with the sequence
  `(1, 13, 75, 74, 77)` is `example_thirteen`.
* Problem 3 asks for the largest socle degree that forces unimodality in codimension `r`. There is no
  limit for `r ≤ 2` (`forces_of_le_two`), and the answer is `3` for `r ≥ 13`
  (`forces_iff_of_thirteen_le`) and `4` for `6 ≤ r ≤ 12` (`forces_iff_of_six_le`).
* For `r = 5, 4, 3` the answers `5`, `6`, `11` are proved from statements about finitely many socle
  degrees that rest on computations, and on a theorem of Boyle for `r = 3`. These are explicit
  hypotheses of `forces_five_iff`, `forces_four_iff` and `forces_three_iff`. The nonunimodal examples
  in all larger socle degrees are proved without hypotheses: `not_forces_three`, `not_forces_four`,
  `not_forces_five`, `not_forces_six`.

A monomial is an exponent vector `Fin n → ℕ`. Pure order ideals and unimodality are those of
`PureOTypeFive`. `IsPureO r e h` says that `h` is a pure O-sequence of codimension `r` and socle
degree `e`, and `Forces r e` that all of these are unimodal.
-/

namespace PureOUnimodality

open Finset

open PureOTypeFive (Unimodal)

/-! ### Socle degree four -/

/-- In at most twelve variables there is no fall from `h 2` to `h 3` with a rise to `h 4`. -/
theorem IsPureO.two_le_three {r : ℕ} (hr : r ≤ 12) {h : ℕ → ℕ} (hh : IsPureO r 4 h)
    (h34 : h 3 < h 4) : h 2 ≤ h 3 := by
  obtain ⟨S, -, hS, -, hf⟩ := exists_gen_of_isPureO (by norm_num) hh
  by_contra! h1
  have hT : Quartics (S.map (ren (Fin.castLEEmb hr))) := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    rw [ren_apply, Multiset.card_map, hS u hu]
  have h2 := no_dip (Fintype.card_fin 12) hT
  rw [sh_map, sh_map, card_map, card_map, card_map] at h2
  rw [hf, hf] at h1 h34
  exact (h2 h1).not_gt h34

/-- In codimension at most twelve all pure O-sequences of socle degree four are unimodal. -/
theorem forces_socle_four {r : ℕ} (hr : r ≤ 12) : Forces r 4 := fun h hh =>
  hh.unimodal fun a i h1 h2 h3 => by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∧ i = 3) with rfl | rfl | ⟨rfl, rfl⟩
    · rw [hh.zero_one (by norm_num)]
      exact hh.pos (by norm_num) (by norm_num)
    · exact hh.one_le_two (by norm_num)
    · exact hh.two_le_three hr h3

/-- In socle degree four, nonunimodal means a fall from `h 2` to `h 3` and a rise to `h 4`. -/
theorem not_unimodal_four_iff {r : ℕ} {h : ℕ → ℕ} (hh : IsPureO r 4 h) :
    ¬ Unimodal h ↔ h 3 < h 2 ∧ h 3 < h 4 := by
  refine ⟨fun hu => ?_, fun H => not_unimodal_of_dip (by norm_num) (by norm_num) H.1 H.2⟩
  obtain ⟨a, i, h1, h2, h3, h4⟩ := (not_unimodal_iff hh).1 hu
  have h5 := hh.one_le_two (by norm_num)
  have h6 := hh.zero_one (by norm_num)
  have h7 := hh.pos (by norm_num) (l := 1) (by norm_num)
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∧ i = 3) with rfl | rfl | ⟨rfl, rfl⟩
  · simp only [zero_add] at h3
    omega
  · simp only [Nat.reduceAdd] at h3
    omega
  · exact ⟨h3, h4⟩

/-- A finite example with prescribed sequence. -/
theorem isPureO_of_list {n r e : ℕ} (he : 1 ≤ e) (hr : 0 < r) {S : Finset (Multiset (Fin n))}
    {L : List ℕ} (h1 : L[1]? = some r)
    (h : Homog S e ∧ (List.range (e + 1)).map (hfun S e) = L) :
    IsPureO r e fun l => L.getD l 0 := by
  obtain ⟨hS, rfl⟩ := h
  have hval : ∀ l, ((List.range (e + 1)).map (hfun S e)).getD l 0 = hfun S e l := fun l => by
    by_cases hl : l ≤ e
    · simp [List.getD, List.getElem?_range (Nat.lt_succ_of_le hl)]
    · rw [List.getD, List.getElem?_eq_none (by simp; omega), Option.getD_none, hfun,
        ite_eq_right hl]
  have h2 : hfun S e 1 = r := by
    have := hval 1
    rwa [List.getD, h1, Option.getD_some, eq_comm] at this
  rw [funext hval, ← h2, hfun_one he hS]
  refine isPureO_of_gen he ?_ hS
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  rw [hfun_one he hS, hne] at h2
  simp [vs] at h2
  omega

theorem not_forces_of_dip {r e : ℕ} {h : ℕ → ℕ} (hh : IsPureO r e h) (a b c : ℕ) (hab : a < b)
    (hbc : b < c) (h1 : h b < h a) (h2 : h b < h c) : ¬ Forces r e :=
  fun hf => not_unimodal_of_dip hab hbc h1 h2 (hf h hh)

/-- `(1, 13, 75, 74, 77)` is a pure O-sequence of codimension thirteen and socle degree four. -/
theorem example_thirteen : IsPureO 13 4 fun l => [1, 13, 75, 74, 77].getD l 0 :=
  isPureO_of_list (by norm_num) (by norm_num) rfl quartics13_seq

/-- `(1, 6, 16, 23, 22, 23)` is a pure O-sequence of codimension six and socle degree five. -/
theorem example_six : IsPureO 6 5 fun l => [1, 6, 16, 23, 22, 23].getD l 0 :=
  isPureO_of_list (by norm_num) (by norm_num) rfl quintics6_seq

/-- `(1, 5, 14, 25, 29, 28, 30)` is a pure O-sequence of codimension five and socle degree six. -/
theorem example_five : IsPureO 5 6 fun l => [1, 5, 14, 25, 29, 28, 30].getD l 0 :=
  isPureO_of_list (by norm_num) (by norm_num) rfl sextics5_seq

/-- The answer to Problem 4: a nonunimodal pure O-sequence of socle degree four and codimension `r`
exists if and only if `r ≥ 13`. -/
theorem exists_nonunimodal_four_iff (r : ℕ) :
    (∃ h, IsPureO r 4 h ∧ ¬ Unimodal h) ↔ 13 ≤ r := by
  constructor
  · rintro ⟨h, hh, hu⟩
    by_contra! hr
    exact hu (forces_socle_four (by omega) h hh)
  · intro hr
    have := not_forces_mono hr
      (not_forces_of_dip example_thirteen 2 3 4 (by norm_num) (by norm_num) (by decide) (by decide))
    unfold Forces at this
    push Not at this
    exact this

/-- The set of the example in thirteen variables has `3 h₃ - 2 h₂ = 72`, and `34` of the `35` cubics
on its first five variables are divisors. -/
theorem quartics13_remark : lam quartics13 = 72 ∧
    ((sh quartics13).filter fun m => ∀ i ∈ m, i < 5).card = 34 := by
  refine ⟨?_, quartics13_cubics⟩
  have h : ∀ l, l ≤ 4 → ((List.range 5).map (hfun quartics13 4)).getD l 0 = hfun quartics13 4 l :=
    fun l hl => by simp [List.getD, List.getElem?_range (Nat.lt_succ_of_le hl)]
  have e3 : ∀ S : Finset (Multiset (Fin 13)), hfun S 4 3 = (sh S).card := fun _ => rfl
  have e2 : ∀ S : Finset (Multiset (Fin 13)), hfun S 4 2 = (sh (sh S)).card := fun _ => rfl
  have h3 := h 3 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [quartics13_seq.2, e3] at h3
  rw [quartics13_seq.2, e2] at h2
  rw [lam, ← h3, ← h2]
  norm_num

/-! ### The largest socle degree that forces unimodality -/

/-- In codimension at most two all pure O-sequences are unimodal. -/
theorem forces_of_le_two {r : ℕ} (hr : r ≤ 2) (e : ℕ) : Forces r e := (forces_two e).anti hr

/-- In three variables there are nonunimodal pure O-sequences in every socle degree at least
twelve. -/
theorem not_forces_three {e : ℕ} (he : 12 ≤ e) : ¬ Forces 3 e := by
  have h := isPureO_of_gen (by omega) ⟨_, mem_insert_self _ _⟩ (family_homog he)
  rw [← family, family_vs he, card_univ, Fintype.card_fin] at h
  obtain ⟨h1, h2, h3⟩ := family_dip he
  exact not_forces_of_dip h (e - 3) (e - 2) e (by omega) (by omega) (by omega) (by omega)

/-- In four variables there are nonunimodal pure O-sequences in every socle degree at least
seven. -/
theorem not_forces_four {e : ℕ} (he : 7 ≤ e) : ¬ Forces 4 e := by
  rcases (by omega : e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ 12 ≤ e) with
    rfl | rfl | rfl | rfl | rfl | he
  · exact not_forces_of_dip (isPureO_of_list (by norm_num) (by norm_num) rfl septics4_seq) 5 6 7
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact not_forces_of_dip (isPureO_of_list (by norm_num) (by norm_num) rfl capped8_seq) 6 7 8
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact not_forces_of_dip (isPureO_of_list (by norm_num) (by norm_num) rfl capped9_seq) 6 7 9
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact not_forces_of_dip (isPureO_of_list (by norm_num) (by norm_num) rfl capped10_seq) 7 8 10
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact not_forces_of_dip (isPureO_of_list (by norm_num) (by norm_num) rfl capped11_seq) 8 9 11
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact not_forces_succ (not_forces_three he)

/-- In five variables there are nonunimodal pure O-sequences in every socle degree at least six. -/
theorem not_forces_five {e : ℕ} (he : 6 ≤ e) : ¬ Forces 5 e := by
  rcases he.eq_or_lt with rfl | he
  · exact not_forces_of_dip example_five 4 5 6 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact not_forces_succ (not_forces_four he)

/-- In six or more variables there are nonunimodal pure O-sequences in every socle degree at least
five. -/
theorem not_forces_six {r e : ℕ} (hr : 6 ≤ r) (he : 5 ≤ e) : ¬ Forces r e := by
  refine not_forces_mono hr ?_
  rcases he.eq_or_lt with rfl | he
  · exact not_forces_of_dip example_six 3 4 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact not_forces_succ (not_forces_five he)

/-- The entry `3` of the table, for codimension at least thirteen. -/
theorem forces_iff_of_thirteen_le {r : ℕ} (hr : 13 ≤ r) (e : ℕ) : Forces r e ↔ e ≤ 3 := by
  refine ⟨fun hf => ?_, forces_of_le_three r⟩
  by_contra! he
  rcases (Nat.succ_le_of_lt he).eq_or_lt with rfl | he
  · obtain ⟨h, hh, hu⟩ := (exists_nonunimodal_four_iff r).2 hr
    exact hu (hf h hh)
  · exact not_forces_six (by omega) he hf

/-- The entry `4` of the table, for codimensions six to twelve. -/
theorem forces_iff_of_six_le {r : ℕ} (h6 : 6 ≤ r) (h12 : r ≤ 12) (e : ℕ) :
    Forces r e ↔ e ≤ 4 := by
  refine ⟨fun hf => ?_, fun he => ?_⟩
  · by_contra! he
    exact not_forces_six h6 he hf
  · rcases he.eq_or_lt with rfl | he
    · exact forces_socle_four h12
    · exact forces_of_le_three r (by omega)

/-- The entry `5` of the table, for codimension five. The hypothesis is the statement that the
computer search for five variables and socle degree five establishes. -/
theorem forces_five_iff (search : Forces 5 5) (e : ℕ) : Forces 5 e ↔ e ≤ 5 := by
  refine ⟨fun hf => ?_, fun he => ?_⟩
  · by_contra! he
    exact not_forces_five he hf
  · rcases (by omega : e = 5 ∨ e = 4 ∨ e ≤ 3) with rfl | rfl | he
    · exact search
    · exact forces_socle_four (by norm_num)
    · exact forces_of_le_three 5 he

/-- The entry `6` of the table, for codimension four. The hypotheses are the statement of the
computer search for five variables, which gives socle degree five also in four variables, and
Chuang's computation for four variables and socle degree six. -/
theorem forces_four_iff (search : Forces 5 5) (chuang : Forces 4 6) (e : ℕ) :
    Forces 4 e ↔ e ≤ 6 := by
  refine ⟨fun hf => ?_, fun he => ?_⟩
  · by_contra! he
    exact not_forces_four he hf
  · rcases he.eq_or_lt with rfl | he
    · exact chuang
    · exact ((forces_five_iff search e).2 (by omega)).anti (by norm_num)

/-- The entry `11` of the table, for codimension three. The hypotheses are Boyle's theorem for three
variables and socle degree at most nine, and alinamuliak's computations for the socle degrees ten and
eleven. -/
theorem forces_three_iff (boyle : ∀ e ≤ 9, Forces 3 e) (ten : Forces 3 10) (eleven : Forces 3 11)
    (e : ℕ) : Forces 3 e ↔ e ≤ 11 := by
  refine ⟨fun hf => ?_, fun he => ?_⟩
  · by_contra! he
    exact not_forces_three he hf
  · rcases (by omega : e ≤ 9 ∨ e = 10 ∨ e = 11) with he | rfl | rfl
    · exact boyle e he
    · exact ten
    · exact eleven

open PureOTypeFive (Unimodal)

/-- Problem 4 as asked: thirteen is the least codimension of a nonunimodal pure O-sequence of socle
degree four. -/
theorem isLeast_nonunimodal_four :
    IsLeast {r | ∃ h, IsPureO r 4 h ∧ ¬ Unimodal h} 13 :=
  ⟨(exists_nonunimodal_four_iff 13).2 le_rfl, fun r hr => (exists_nonunimodal_four_iff r).1 hr⟩

/-- For codimension three, Boyle's theorem is needed only for the socle degrees five to nine. -/
theorem forces_three_iff' (boyle : ∀ e, 5 ≤ e → e ≤ 9 → Forces 3 e) (ten : Forces 3 10)
    (eleven : Forces 3 11) (e : ℕ) : Forces 3 e ↔ e ≤ 11 :=
  forces_three_iff (fun e he => by
    rcases (by omega : 5 ≤ e ∨ e = 4 ∨ e ≤ 3) with h | rfl | h
    · exact boyle e h he
    · exact forces_socle_four (by norm_num)
    · exact forces_of_le_three 3 h) ten eleven e

/-- Socle degree five in codimension three also follows from the search in five variables. -/
theorem forces_three_iff_of_search (search : Forces 5 5) (boyle : ∀ e, 6 ≤ e → e ≤ 9 → Forces 3 e)
    (ten : Forces 3 10) (eleven : Forces 3 11) (e : ℕ) : Forces 3 e ↔ e ≤ 11 :=
  forces_three_iff' (fun e h5 h9 => by
    rcases h5.eq_or_lt with rfl | h
    · exact search.anti (by norm_num)
    · exact boyle e h h9) ten eleven e

end PureOUnimodality
