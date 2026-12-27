import WildSevenTests

/-!
# One exceptional vertex for nine ordinary vertices

Adapt the one-exception reduction in WildSevenOne and WildSevenTests.
On a base with one exception the exterior contains six more exceptions.
This lowers the quota of the first selection to three. The second
selection still fills to four stars.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

variable [Fintype V] {O B : Finset V}

/-- Conditions available before applying the finite exclusions. -/
structure NineInitial (O : Finset V) : Prop where
  size : O.card = 9
  losing : ∀ x ∈ O, ¬ F.Winning x
  six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
    2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card
  seven : ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card

theorem nine_initial (nc : Fintype.card C = 15) (rich : F.RichThree F.Winning)
    (tests : F.SevenTests F.Winning) (size : O.card = 9)
    (losing : ∀ x ∈ O, ¬ F.Winning x) : F.NineInitial O := by
  refine ⟨size, losing, ?_, ?_⟩
  · intro S sz few
    have missing : 2 ≤ (F.missing S).card := by
      by_contra small
      obtain ⟨D, sub, card, wins⟩ := rich S sz (by omega)
      have inc : D ⊆ S \ O := fun x hx => mem_sdiff.mpr ⟨sub hx, fun ordinary =>
        losing x ordinary (wins x hx)⟩
      have := card_le_card inc
      omega
    refine ⟨missing, ?_⟩
    by_cases core : F.Core S
    · rw [F.collisions_eq_doubles core.2.1, core.2.2]
    exact le_trans (by decide) (F.six_without_core nc sz missing core)
  intro B sub sz
  by_contra small
  obtain ⟨x, hx, win⟩ := F.winner_of_seven nc (F.rich_six_of_three rich) tests sz (by omega)
  exact losing _ (sub hx) win

variable [DecidableEq C]

/-- A seven-set of weight six with one exception. The quota uses
truncated subtraction, so only positive terms contribute. The last
field allows any partial selection to be extended while it has size
less than four. -/
structure NineOneBase (O B : Finset V) : Prop where
  size : B.card = 7
  exceptions : (B \ O).card = 1
  clean : F.NoTriple B
  doubles : (F.doubles B).card = 6
  palette : (F.missing B).card = 0
  cores : ∃ S ⊆ B, 3 ≤ S.card ∧ ∀ x ∈ S, F.Core (B.erase x)
  hits : ∑ x ∈ Bᶜ, F.hits (F.star Oᶜ B x) = 18
  flags : ∑ x ∈ Bᶜ, (F.star Oᶜ B x).e = 6
  quota : 3 ≤ ∑ x ∈ Bᶜ, F.weight false 6 (F.star Oᶜ B x) 0
  fill : ∀ D ⊆ Bᶜ, D.card < 4 → ∃ x ∈ Bᶜ \ D,
    (Bᶜ \ D).card * F.hits (F.star Oᶜ B x) ≤ 18 - ∑ y ∈ D, F.hits (F.star Oᶜ B y) ∧
      F.hits (F.star Oᶜ B x) ≤ 3

theorem nine_one_base (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (start : F.NineInitial O) (sz : B.card = 7) (exc : (B \ O).card = 1)
    (weight : (F.collisions B).card = 6) : F.NineOneBase O B := by
  obtain ⟨uses, counts⟩ := F.seven_counts nc sz
  have clean : F.NoTriple B := by
    rcases F.seven_cases nc sz (by omega) with h | h
    · exact h.1
    omega
  have doubles : (F.doubles B).card = 6 := by omega
  have cores := F.three_cores nc sz clean doubles (by
    intro S sub size
    have bound : (S \ O).card ≤ (B \ O).card := card_le_card (sdiff_subset_sdiff_left _ sub)
    exact (start.six _ size (by omega)).1)
  have hits := F.sum_hits Oᶜ sz
  rw [doubles] at hits
  have flags := F.flag_total Oᶜ B
  have inter : B ∩ Oᶜ = B \ O := by ext x; simp
  rw [card_sdiff, inter, card_compl, start.size, nv, exc] at flags
  have exterior : Bᶜ.card = 9 := by rw [card_compl, nv, sz]
  refine ⟨sz, exc, clean, doubles, by omega, cores, hits, flags, ?_, ?_⟩
  · have total := sum_le_sum (s := Bᶜ) fun x _ =>
      show 3 ≤ F.weight false 6 (F.star Oᶜ B x) 0 +
          F.hits (F.star Oᶜ B x) + (F.star Oᶜ B x).e by
        simp [Factorization.weight]
        omega
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, exterior, sum_add_distrib, sum_add_distrib,
      hits, flags] at total
    omega
  intro D sub few
  have many : 6 ≤ (Bᶜ \ D).card := by rw [card_sdiff_of_subset sub, exterior]; omega
  let r (x : V) := F.hits (F.star Oᶜ B x)
  obtain ⟨x, hx, least⟩ := exists_min_image (Bᶜ \ D) r (card_pos.mp (by omega))
  have small := sum_le_sum least
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at small
  have remaining := sum_sdiff sub (f := r)
  change ∑ x ∈ Bᶜ, r x = 6 * 3 at hits
  rw [hits] at remaining
  refine ⟨x, hx, by change (Bᶜ \ D).card * r x ≤ 18 - ∑ y ∈ D, r y; omega, ?_⟩
  have := Nat.mul_le_mul_right (r x) many
  change r x ≤ 3
  omega

/-- The external search treats d = 2 first. The other branch may
assume every ordinary six-set has weight at least three. -/
structure NineOneCheck : Prop where
  one6 : ∀ O : Finset V, F.NineInitial O →
    ∀ S ⊆ O, S.card = 6 → ∀ p ∉ O, (F.collisions (insert p S)).card = 6 →
    ((F.collisions S).card = 2 ∨ (3 ≤ (F.collisions S).card ∧ F.OrdinaryThree O)) →
    F.NineOneBase O (insert p S) → False

omit [DecidableEq C] in
omit [Fintype C] in
theorem nine_exterior_roles (nv : Fintype.card V = 16) {O T : Finset V} (size : O.card = 9)
    (sub : T ⊆ O) (a b : ℕ) :
    (∑ x ∈ Tᶜ, if x ∈ O then a else b) = (9 - T.card) * a + 7 * b := by
  have ord : Tᶜ.filter (· ∈ O) = O \ T := by
    ext x
    simp [and_comm]
  have exc : Tᶜ.filter (· ∉ O) = Oᶜ := by
    ext x
    simp only [mem_filter, mem_compl]
    exact ⟨And.right, fun h => ⟨fun ht => h (sub ht), h⟩⟩
  rw [sum_ite, ord, exc, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_sdiff_of_subset sub, card_compl, nv, size]
  rfl

variable {S : Finset V}

omit [DecidableEq C] in
theorem nine_extension_lower {a b : ℕ}
    (ord : ∀ B ⊆ O, B.card = 7 → a ≤ (F.collisions B).card)
    (sub : S ⊆ O) (sz : S.card = 6)
    (exc : ∀ x ∉ O, b ≤ (F.collisions (insert x S)).card) :
    ∀ x ∈ Sᶜ, (if x ∈ O then a else b) ≤ (F.collisions (insert x S)).card := by
  intro x hx
  split
  · rename_i h
    exact ord _ (insert_subset_iff.mpr ⟨h, sub⟩)
      (by rw [card_insert_of_notMem (mem_compl.mp hx), sz])
  · exact exc x (by assumption)

private theorem nine_exceptional_lower (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.NineOneCheck) (start : F.NineInitial O) {S : Finset V}
    (sub : S ⊆ O) (sz : S.card = 6)
    (phase : (F.collisions S).card = 2 ∨ (3 ≤ (F.collisions S).card ∧ F.OrdinaryThree O)) :
    ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card := by
  intro x hx
  have size : (insert x S).card = 7 := by
    rw [card_insert_of_notMem (fun h => hx (sub h)), sz]
  have exc : (insert x S \ O).card = 1 := by
    rw [insert_sdiff_of_notMem _ hx, sdiff_eq_empty_iff_subset.mpr sub,
      insert_empty_eq, card_singleton]
  have lower := F.seven_minimum nc size
  by_contra small
  have weight : (F.collisions (insert x S)).card = 6 := by omega
  exact checks.one6 _ start _ sub sz x hx weight phase (F.nine_one_base nv nc start size exc weight)

/-- First use only the d = 2 part of the first search. Three extensions
of weight at least eight and seven of weight at least seven cannot have
total weight 72. -/
theorem nine_ordinary_three (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.NineOneCheck) (start : F.NineInitial O) : F.OrdinaryThree O := by
  intro S sub sz
  have lower := (start.six _ sz (by rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty]; decide)).2
  by_contra small
  have exc := F.nine_exceptional_lower nv nc checks start sub sz (Or.inl (by omega))
  have lower := sum_le_sum (F.nine_extension_lower start.seven sub sz exc)
  rw [nine_exterior_roles nv start.size sub, F.extension_six_sum nv sz, sz] at lower
  omega

/-- Now the stronger branch of the first search applies to all ordinary
six-sets. -/
theorem nine_one_exception_seven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.NineOneCheck) (start : F.NineInitial O) (six : F.OrdinaryThree O) :
    ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card :=
  fun _ sub sz => F.nine_exceptional_lower nv nc checks start sub sz (Or.inr ⟨six _ sub sz, six⟩)

end WildFour.Factorization
