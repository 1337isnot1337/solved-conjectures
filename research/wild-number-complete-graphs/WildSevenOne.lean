import WildSevenRows

/-!
# Bases with one exception

The prior fourteen-colour and rainbow-six results give three winning
vertices in every six-set using at least fourteen colours. We use this
hypothesis both for the older seven-set reduction and for six-sets
containing up to two exceptions. For a base of weight six we verify
the star quota and the averaging rule used to fill out four stars.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

/-- The older six-set input with the multiplicity needed here. -/
def RichThree (W : V → Prop) : Prop :=
  ∀ S : Finset V, S.card = 6 → (F.missing S).card ≤ 1 →
    ∃ D ⊆ S, D.card = 3 ∧ ∀ x ∈ D, W x

theorem rich_six_of_three {W : V → Prop} (rich : F.RichThree W) : F.RichSix W := by
  intro S sz few
  obtain ⟨D, sub, card, wins⟩ := rich S sz few
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ⟨x, sub hx, wins _ hx⟩

variable [Fintype V] {O B : Finset V}

/-- Conditions available before applying any of the three new tests. -/
structure TenInitial (O : Finset V) : Prop where
  size : O.card = 10
  losing : ∀ x ∈ O, ¬ F.Winning x
  six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
    2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card
  seven : ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card

theorem ten_initial (nc : Fintype.card C = 15) (rich : F.RichThree F.Winning)
    (tests : F.SevenTests F.Winning) (size : O.card = 10)
    (losing : ∀ x ∈ O, ¬ F.Winning x) : F.TenInitial O := by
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
structure OneBase (O B : Finset V) : Prop where
  size : B.card = 7
  exceptions : (B \ O).card = 1
  clean : F.NoTriple B
  doubles : (F.doubles B).card = 6
  palette : (F.missing B).card = 0
  cores : ∃ S ⊆ B, 3 ≤ S.card ∧ ∀ x ∈ S, F.Core (B.erase x)
  hits : ∑ x ∈ Bᶜ, F.hits (F.star Oᶜ B x) = 18
  flags : ∑ x ∈ Bᶜ, (F.star Oᶜ B x).e = 5
  quota : 4 ≤ ∑ x ∈ Bᶜ, F.weight false 6 (F.star Oᶜ B x) 0
  fill : ∀ D ⊆ Bᶜ, D.card < 4 → ∃ x ∈ Bᶜ \ D,
    (Bᶜ \ D).card * F.hits (F.star Oᶜ B x) ≤ 18 - ∑ y ∈ D, F.hits (F.star Oᶜ B y) ∧
      F.hits (F.star Oᶜ B x) ≤ 3

theorem one_base (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (start : F.TenInitial O) (sz : B.card = 7) (exc : (B \ O).card = 1)
    (weight : (F.collisions B).card = 6) : F.OneBase O B := by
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

end WildFour.Factorization
