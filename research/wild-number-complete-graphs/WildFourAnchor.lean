import WildFourBase
import WildFourIncidence

/-!
# A seven-set with at most one exceptional vertex

If an ordinary two-double six-set has no suitable ordinary extension,
one can adjoin one of three exceptions. The incidence deficit bounds
the roles of all the remaining exterior vertices.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C] (F : Factorization V C)
variable {E T : Finset V}

/-- Each originally missing colour either occurs on the new star or stays missing. -/
theorem missing_insert (E : Finset V) {x : V} (hx : x ∉ T) :
    F.carries (F.star E T x) + (F.missing (insert x T)).card = (F.missing T).card := by
  have eq : F.missing (insert x T) =
      (F.missing T).filter (fun c => c ∉ (F.star E T x).used) := by
    ext c
    simp only [missing, mem_filter, mem_univ, true_and, F.insert_count hx, F.mem_used E hx]
    by_cases h : F.mate c x ∈ T <;> simp [h]
  rw [eq]
  exact card_filter_add_card_filter_not _

private theorem clean_insert {x : V} (hx : x ∉ T) (ht : F.NoTriple T)
    (safe : F.hits (F.star E T x) = 0) : F.NoTriple (insert x T) := by
  intro c
  rw [F.insert_count hx]
  rcases ht c with h0 | h2 | h4
  · rw [h0]
    split <;> decide
  · rw [h2]
    split <;> decide
  · have out : F.mate c x ∉ T := by
      intro hm
      have he : c ∈ (F.doubles T).filter (fun d => d ∈ (F.star E T x).used) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4⟩, (F.mem_used E hx c).mpr hm⟩
      exact notMem_empty _ (card_eq_zero.mp safe ▸ he)
    rw [h4, ite_eq_right out]
    decide

variable [Fintype V]

/-- On a two-double core, compare the missing colours used by a star
with twice the number of doubled colours it uses, allowing an exception. -/
def Allowed (q : ℕ) (s : Star T C) : Prop :=
  F.carries s ≤ 2 * (F.hits s + s.e) ∧ 2 * (F.hits s + s.e) ≤ F.carries s + (2*q-4)

/-- Either one can adjoin an ordinary point, or an exceptional point gives
a six-double base. With two exceptions the inequalities are exact. -/
theorem anchor_family (hc : Fintype.card C = 15) (he : E.card = 2 ∨ E.card = 3)
    (hT : Disjoint E T) (hcore : F.Core T) :
    (∃ x ∉ T, x ∉ E ∧ ∃ p ∈ E, ∃ n, F.Base p (insert x T) n ∧ (n = 6 ∨ n = 7)) ∨
    (∃ a ∈ E, ∃ p ∈ E, F.Base p (insert a T) 6 ∧
      ∀ x ∉ T, F.Allowed E.card (F.star E T x)) := by
  have miss : (F.missing T).card = 2 := by
    have h := F.relation hcore.2.1
    rw [hcore.1, hc, hcore.2.2] at h
    omega
  have cap (x : V) : F.carries (F.star E T x) ≤ 2 :=
    (card_filter_le _ _).trans miss.le
  have extend (x p : V) (hx : x ∉ T) (hp : p ∉ insert x T)
      (safe : F.hits (F.star E T x) = 0) :
      F.Base p (insert x T) (8 - F.carries (F.star E T x)) := by
    have clean := F.clean_insert hx hcore.2.1 safe
    have h7 : (insert x T).card = 7 := by rw [card_insert_of_notMem hx, hcore.1]
    refine ⟨hp, h7, clean, ?_, x, mem_insert_self _ _, by rwa [erase_insert hx]⟩
    have h := F.relation clean
    rw [h7, hc] at h
    have all := F.missing_insert E hx
    omega
  by_cases good : ∃ x ∈ Tᶜ, x ∉ E ∧ F.hits (F.star E T x) = 0 ∧ 0 < F.carries (F.star E T x)
  · obtain ⟨x, hx, ordinary, safe, uses⟩ := good
    have dis : Disjoint E (insert x T) := disjoint_insert_right.mpr ⟨ordinary,hT⟩
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < E.card by omega)
    left
    refine ⟨x, mem_compl.mp hx, ordinary, p, hp, _, extend x p (mem_compl.mp hx)
      (disjoint_left.mp dis hp) safe, ?_⟩
    have := cap x
    omega
  -- The left side sums to 12, the right side to 2 * (4 + |E|).
  have upper (x : V) (hx : x ∈ Tᶜ) :
      F.carries (F.star E T x) ≤ 2 * (F.hits (F.star E T x) + (F.star E T x).e) := by
    have := cap x
    by_cases he : x ∈ E
    · rw [show (F.star E T x).e = 1 by simp [Star.e, star, he]]
      omega
    · have low (safe : F.hits (F.star E T x) = 0) :
          ¬0 < F.carries (F.star E T x) := fun h => good ⟨x, hx, he, safe, h⟩
      by_cases h : F.hits (F.star E T x) = 0
      · have := low h
        omega
      · omega
  let slack (x : V) :=
    2 * (F.hits (F.star E T x) + (F.star E T x).e) - F.carries (F.star E T x)
  have total : ∑ x ∈ Tᶜ, slack x = 2 * E.card - 4 := by
    have eq (x : V) (hx : x ∈ Tᶜ) : slack x + F.carries (F.star E T x) =
        2 * (F.hits (F.star E T x) + (F.star E T x).e) :=
      Nat.sub_add_cancel (upper x hx)
    have h := sum_congr rfl eq
    rw [sum_add_distrib, F.sum_carries, miss, ← mul_sum, sum_add_distrib, F.sum_hits_all,
      F.flag_total, hcore.1, hcore.2.2, sdiff_eq_self_of_disjoint hT] at h
    omega
  have get : ∃ a ∈ E, slack a = 0 := by
    by_contra fail
    have lower (x : V) (_ : x ∈ Tᶜ) : (F.star E T x).e ≤ slack x := by
      by_cases hx : x ∈ E
      · have nz : slack x ≠ 0 := fun hz => fail ⟨x,hx,hz⟩
        rw [show (F.star E T x).e = 1 by simp [Star.e, star, hx]]
        omega
      · simp [Star.e, star, hx]
    have h := sum_le_sum lower
    rw [F.flag_total, sdiff_eq_self_of_disjoint hT, total] at h
    omega
  obtain ⟨a,ha,hzero⟩ := get
  have out := disjoint_left.mp hT ha
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (E.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨pa, hp⟩ := mem_erase.mp hp
  have hp' : p ∉ insert a T := by simp [pa, disjoint_left.mp hT hp]
  unfold slack at hzero
  rw [show (F.star E T a).e = 1 by simp [Star.e, star, ha]] at hzero
  have := cap a
  have base := extend a p out hp' (by omega)
  rw [show 8 - F.carries (F.star E T a) = 6 by omega] at base
  right
  refine ⟨a, ha, p, hp, base, ?_⟩
  intro x hx
  have h := mem_compl.mpr hx
  have le := (single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) h).trans total.le
  unfold slack at le
  exact ⟨upper x h, by omega⟩

/-- For an ordinary starting core the seven vertices can contain at most
one of the three possible winners. In the exceptional case the admissible
slack at any remaining exterior centre is at most two. -/
theorem anchor_three (hc : Fintype.card C = 15) (he : E.card = 3)
    (hT : Disjoint E T) (hcore : F.Core T) :
    (∃ U p n, p ∈ E ∧ Disjoint E U ∧ F.Base p U n ∧ (n = 6 ∨ n = 7)) ∨
    (∃ U p a, p ∈ E ∧ E ∩ U = {a} ∧ F.Base p U 6 ∧ F.Core (U.erase a) ∧
      ∀ x ∉ U, F.Allowed 3 (F.star E (U.erase a) x)) := by
  rcases F.anchor_family hc (.inr he) hT hcore with
      ⟨x, _, ordinary, p, hp, n, base, hn⟩ | ⟨a, ha, p, hp, base, bound⟩
  · exact .inl ⟨insert x T, p, n, hp, disjoint_insert_right.mpr ⟨ordinary,hT⟩, base, hn⟩
  have out := disjoint_left.mp hT ha
  right
  refine ⟨insert a T, p, a, hp, ?_, base, ?_, ?_⟩
  · ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => h.resolve_right (disjoint_left.mp hT hx),
      fun e => ⟨e.symm ▸ ha, .inl e⟩⟩
  · rwa [erase_insert out]
  · intro x hx
    rw [erase_insert out, ← he]
    exact bound x (fun ht => hx (mem_insert_of_mem ht))

end WildFour.Factorization
