import WildFourFamily
import WildFourIncidence

/-!
# The quotas for three possible winning deletions

The number of exterior exceptions depends on the family. Case S0
contains two exceptions and discards the other, at cost at most three.
-/
namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
    {E U : Finset V} {forced : Bool} {p x y : V} {n : ℕ}

theorem missing_card (hc : Fintype.card C = 15) (h : F.Base p U n) :
    (F.missing U).card + 6 = n := by
  have hv := F.relation h.2.2.1
  rw [h.2.1, h.2.2.2.1, hc] at hv
  omega

variable [DecidableEq C]

theorem carries_le (hc : Fintype.card C = 15) (h : F.Base p U n) (hn : n ≤ 7)
    (s : Star U C) : F.carries s ≤ 1 :=
  (card_filter_le _ _).trans (by have := F.missing_card hc h; omega)

omit [DecidableEq V] [Fintype C] [DecidableEq C] in
private theorem flag_bound (s : Star U C) : s.e ≤ 1 := by
  unfold Star.e
  cases s.exceptional <;> decide

/-- All three weights of an excluded star vanish after truncation. -/
theorem dropped (hc : Fintype.card C = 15) (h : F.Base p U n) (hn : n = 6 ∨ n = 7)
    (s : Star U C) (hr : ¬ F.Role forced n s) (i : Fin 3) : F.weight forced n s i = 0 := by
  have hc' := F.carries_le hc h (by omega) s
  have he := flag_bound s
  unfold Role at hr
  simp only [weight]
  cases forced <;> simp at hr ⊢ <;> split_ifs at hr ⊢ <;> omega

/-- The accepted roles guarantee that the arithmetic in all active
weight coordinates is nonnegative, so the truncations have no effect. -/
theorem role_bounds (n : ℕ) (s : Star U C) (hr : F.Role forced n s) :
    (n = 6 → F.hits s + (if forced then 3 else 1)*s.e ≤ 2) ∧
    (n = 7 → F.hits s + s.e ≤ 2 + F.carries s ∧ F.hits s + s.e ≤ 3 ∧
      F.hits s + 2*s.e ≤ 3 + F.carries s) := by
  unfold Role at hr
  cases forced <;> simp at hr ⊢ <;> split_ifs at hr ⊢ <;> omega

/-- The second group consists of noncarriers, and only ordinary
three-hit carriers can be deferred to the last group. -/
theorem groups (hc : Fintype.card C = 15) (h : F.Base p U 7)
    (s : Star U C) (hr : F.Role false 7 s) :
    0 < F.weight false 7 s 0 ∨
    (F.weight false 7 s 0 = 0 ∧ 0 < F.weight false 7 s 1 ∧ F.carries s = 0) ∨
    (F.weight false 7 s 0 = 0 ∧ F.weight false 7 s 1 = 0 ∧ 0 < F.weight false 7 s 2 ∧
      s.e = 0 ∧ F.hits s = 3 ∧ F.carries s = 1) := by
  have := F.carries_le hc h le_rfl s
  simp [Role] at hr
  simp [weight]
  omega

variable [Fintype V]

open scoped Classical in
noncomputable def selected (E U : Finset V) (forced : Bool) (n : ℕ) : Finset V :=
  Uᶜ.filter fun x => F.Role forced n (F.star E U x)

open scoped Classical in
noncomputable def quiet (E U : Finset V) (n : ℕ) : Finset V :=
  Uᶜ.filter fun x => F.absent n (F.star E U x)

private theorem quiet_iff {c : C} (hm : F.missing U = {c}) :
    x ∈ F.quiet E U 7 ↔ x ∉ U ∧ F.mate c x ∉ U := by
  classical
  rw [quiet, mem_filter, mem_compl]
  refine and_congr_right fun hx => ?_
  by_cases h : F.mate c x ∈ U <;> simp [absent, carries, hm, F.mem_used E hx, h]

/-- In the seven-double case exactly two centres lack the missing colour. -/
theorem quiet_card (E : Finset V) (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (h : F.Base p U 7) : (F.quiet E U 7).card = 2 := by
  obtain ⟨c, hm⟩ := card_eq_one.mp (show (F.missing U).card = 1 by
    have := F.missing_card hc h
    omega)
  have cross := F.cross U c
  have hz := (mem_filter.mp (show c ∈ F.missing U by rw [hm]; exact mem_singleton_self c)).2
  have he : F.quiet E U 7 = Uᶜ.filter (fun x => F.mate c x ∉ U) := by
    ext x
    rw [F.quiet_iff hm, mem_filter, mem_compl]
  have split := card_filter_add_card_filter_not (s := Uᶜ) (fun x => F.mate c x ∈ U)
  rw [card_compl, hv, h.2.1, ← he] at split
  rw [hz, h.2.1] at cross
  omega

/-- A pair of noncarriers must be joined by the unique missing colour. -/
theorem forced_join (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (h : F.Base p U 7) (hx : x ∈ F.quiet E U 7) (hy : y ∈ F.quiet E U 7) (hne : x ≠ y) :
    F.colour x y ∈ F.missing U := by
  obtain ⟨c, hm⟩ := card_eq_one.mp (show (F.missing U).card = 1 by
    have := F.missing_card hc h
    omega)
  have hm' : F.mate c x ∈ F.quiet E U 7 := by
    obtain ⟨hx, hmx⟩ := (F.quiet_iff hm).mp hx
    exact (F.quiet_iff hm).mpr ⟨hmx, by rwa [F.invol]⟩
  rw [hm, mem_singleton, F.edge c x y hne]
  by_contra ne
  have h3 := two_lt_card.mpr ⟨x, hx, y, hy, F.mate c x, hm', hne, (F.ne c x).symm, Ne.symm ne⟩
  exact h3.ne (F.quiet_card E hv hc h).symm

omit [Fintype V] in
/-- The three totals before allowing for exceptional centres are 4, 6 and 13.
This calculation works for any choice of the exceptional flags. -/
theorem seven_quotas {α : Type*} (forced : Bool) (E : Finset α) (s : α → Star U C) (h9 : E.card = 9)
    (hr : ∑ x ∈ E, F.hits (s x) = 21) (hc : ∑ x ∈ E, F.carries (s x) = 7) :
    4 ≤ (∑ x ∈ E, F.weight forced 7 (s x) 0) + ∑ x ∈ E, (s x).e ∧
    6 ≤ (∑ x ∈ E, F.weight forced 7 (s x) 1) + ∑ x ∈ E, (s x).e ∧
    13 ≤ (∑ x ∈ E, F.weight forced 7 (s x) 2) + 2 * ∑ x ∈ E, (s x).e := by
  have q0 := sum_le_sum (s := E) fun x _ =>
    show 2 + F.carries (s x) ≤ F.weight forced 7 (s x) 0 + F.hits (s x) + (s x).e by
      simp [weight]
      omega
  have q1 := sum_le_sum (s := E) fun x _ =>
    show 3 ≤ F.weight forced 7 (s x) 1 + F.hits (s x) + (s x).e by
      simp [weight]
      omega
  have q2 := sum_le_sum (s := E) fun x _ =>
    show 3 + F.carries (s x) ≤ F.weight forced 7 (s x) 2 + F.hits (s x) + 2 * (s x).e by
      simp [weight]
      omega
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, h9, hr, hc]
    at q0 q1 q2
  omega

/-- Retaining only the selected stars still meets every search quota. -/
theorem selected_quota (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (f : Family) (h : F.Base p U f.n)
    (count : (E ∩ U).card = f.flags) (i : Fin 3) :
    f.target i ≤ ∑ x ∈ F.selected E U f.forced f.n, F.weight f.forced f.n (F.star E U x) i := by
  classical
  rw [sum_subset (show F.selected E U f.forced f.n ⊆ Uᶜ from filter_subset ..)
    (fun x hx hnsel => F.dropped hc h f.six_or_seven (F.star E U x)
      (fun hr => hnsel (mem_filter.mpr ⟨hx,hr⟩)) i)]
  have hE : (Uᶜ).card = 9 := by rw [card_compl, hv, h.2.1]
  have hr := F.sum_hits E h.2.1
  rw [h.2.2.2.1] at hr
  have flags := F.flag_total E U
  rw [card_sdiff, inter_comm U E, he, count] at flags
  rcases f.six_or_seven with hn | hn
  · rw [hn] at hr ⊢
    by_cases hi : i = 0
    · subst i
      have q := sum_le_sum (s := Uᶜ) fun x _ =>
        show 3 ≤ F.weight f.forced 6 (F.star E U x) 0 + F.hits (F.star E U x) +
            (if f.forced then 3 else 1) * (F.star E U x).e by
          simp only [weight, ite_true]
          omega
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, hE, hr, flags] at q
      cases f <;> simp [Family.n, Family.target, Family.flags, Family.forced] at q hn ⊢ <;> omega
    simp [Family.target, hn, hi]
  · rw [hn] at hr ⊢
    have hc' := F.sum_carries E U
    rw [h.2.1, show (F.missing U).card = 1 by have := F.missing_card hc h; omega] at hc'
    have q := F.seven_quotas f.forced Uᶜ (F.star E U) hE hr hc'
    rw [flags] at q
    cases f <;> simp [Family.n] at hn
    all_goals
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simp [Family.target, Family.n, Family.flags] at q ⊢ <;> omega

end WildFour.Factorization
