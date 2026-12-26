import GrekosDensityDefs

/-!
# Representation supports and transfer along pairs of tuples

This is the representation step of the density argument. It uses
GrekosGroupOrders.card_filter_le_of_not_mem, as in GrekosUniformUnused.
Here a position can lose some labels. Matching the full label sets
before trimming lets us charge that loss only once.
-/

namespace GrekosDensity
open GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums mem_sums_diff card_filter_le_of_not_mem)
open Finset

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
  {T A : Set H} {pool : Finset H} {S : Fin n → Finset H}
  {I : Finset (Fin n)} {U : Finset (Row H n)}
  {M : Row H n → Finset (Grid m)} {f : Entry H n m}
  {loss loss' : Quota}

/-- A valid entry admits a representation using at most m−1 distinct
members of the finite guard. Every other member can be deleted. -/
private theorem entry_support (guard : Finset H) {x : H}
    (hx : x ∈ Sums A m ∧ x ∉ Sums (↑guard : Set H) m) :
    ∃ L : Finset H, L.card ≤ m - 1 ∧
      ∀ c ∈ guard, c ∉ L → x ∈ Sums (A \ {c}) m := by
  obtain ⟨⟨s, hs, hA, rfl⟩, hout⟩ := hx
  refine ⟨(s.filter (· ∈ guard)).toFinset,
    (Multiset.toFinset_card_le _).trans (card_filter_le_of_not_mem hs hout), ?_⟩
  intro c hc hn
  refine mem_sums_diff hs hA ?_
  rintro _ hy rfl
  exact hn (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hy, hc⟩))

omit [AddCommGroup H] in
/-- Count incidences of the distinct positive inputs with the supports
of representations. One position has at most the average number. -/
private theorem sparse_position {t : Row H n} (hinj : Function.Injective t)
    (hI : I.Nonempty) (W : Finset (Grid m)) (F : Grid m → Finset H)
    (hF : ∀ w ∈ W, (F w).card ≤ m - 1) :
    ∃ i ∈ I, I.card * (W.filter fun w => t i ∈ F w).card ≤ (m-1)*W.card := by
  have per (w) (hw : w ∈ W) :
      (I.filter fun i => t i ∈ F w).card ≤ m-1 :=
    (card_le_card_of_injOn t (fun _ hi => (mem_filter.mp hi).2) hinj.injOn).trans (hF w hw)
  have total : (∑ i ∈ I, (W.filter fun w => t i ∈ F w).card) ≤ (m-1)*W.card := by
    rw [mul_comm]
    calc
      _ = ∑ w ∈ W, (I.filter fun i => t i ∈ F w).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ _ := by
        simpa only [nsmul_eq_mul, Nat.cast_id] using sum_le_card_nsmul W _ (m-1) per
  apply exists_le_of_sum_le (f := fun i => I.card * (W.filter fun w => t i ∈ F w).card)
    (g := fun _ => (m-1)*W.card) hI
  rw [← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id]
  exact Nat.mul_le_mul_left _ total

/-- Passing from k labels to r survivors keeps at least one label.
When all P positions are available, it retains at least the fraction
(P − (m−1))/P of the previous quota. -/
private theorem remaining_labels {p k b r : ℕ} (hm : 2 ≤ m) (hp : m ≤ p)
    (hk : 0 < k) (hpart : b + r = k) (hcost : p*b ≤ (m-1)*k)
    (hold : loss.1 ≤ loss.2*k) (step : LossStep m p loss loss') :
    0 < r ∧ loss'.1 ≤ loss'.2*r := by
  have small : b < k := Nat.lt_of_mul_lt_mul_left
    (hcost.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : m-1 < p) hk))
  refine ⟨by omega, ?_⟩
  rcases step with rfl | ⟨rfl, rfl⟩
  · exact Nat.zero_le _
  · have retain : keep m * k ≤ P m * r := by
      have hsplit := congrArg (P m * ·) hpart
      rw [Nat.mul_add] at hsplit
      rw [keep, Nat.sub_mul]
      omega
    change keep m * loss.1 ≤ P m * loss.2 * r
    calc
      _ ≤ keep m * (loss.2 * k) := Nat.mul_le_mul_left _ hold
      _ = loss.2 * (keep m * k) := mul_left_comm _ _ _
      _ ≤ loss.2 * (P m * r) := Nat.mul_le_mul_left _ retain
      _ = _ := by rw [mul_left_comm, mul_assoc]

/-- The same-label pair rule gives one bad deletion c and a large set of
first tuples. For every surviving label both the original entry and its
translate by c have representations avoiding c. -/
theorem candidate (hS : GoodSides T A m n (N m) S) (hm : 2 ≤ m)
    (rule : PairRule m S) (hI : m ≤ I.card) (hU : U ⊆ Fintype.piFinset S)
    (hM : ∀ t ∈ U, (M t).Nonempty ∧ loss.1 ≤ loss.2 * (M t).card)
    (valid : Valid (guardSet pool S) A m U M f)
    (pos : Positive I f) (step : LossStep m I.card loss loss')
    (small : 2 * Q m n I.card * discarded m n ≤ U.card^2) :
    ∃ (c : H) (V : Finset (Row H n)) (M' : Row H n → Finset (Grid m)),
      Bad T A m c ∧ V ⊆ U ∧ U.card^2 ≤ 2 * Q m n I.card * R m I.card * V.card ∧
      (∀ t ∈ V, (M' t).Nonempty ∧ loss'.1 ≤ loss'.2 * (M' t).card) ∧
      ∀ t ∈ V, ∀ w ∈ M' t, f t w ∈ Sums (A \ {c}) m ∧
        f t w + c ∈ Sums (A \ {c}) (m+1) := by
  have nonempty : I.Nonempty := card_pos.mp (by omega)
  have hinj (t) (ht : t ∈ U) : Function.Injective t := by
    have mem := Fintype.mem_piFinset.mp (hU ht)
    intro i j eq
    by_contra h
    exact disjoint_left.mp (hS.2.2 i j h) (mem i) (eq ▸ mem j)
  choose! F hF avoid using
    fun t ht w hw => entry_support _ (valid t ht w hw)
  let banned t := (M t).biUnion (F t)
  have bound (t) (ht : t ∈ U) : (banned t).card ≤ m * G m := by
    have hs : (M t).card ≤ G m := (card_le_univ _).trans_eq (card_grid m)
    calc
      _ ≤ ∑ w ∈ M t, (F t w).card := card_biUnion_le
      _ ≤ (M t).card * (m-1) := by
        simpa only [nsmul_eq_mul, Nat.cast_id] using sum_le_card_nsmul (M t) _ (m-1) (hF t ht)
      _ ≤ _ := by
        rw [mul_comm]
        exact Nat.mul_le_mul (Nat.sub_le _ _) hs
  let inst : Nonempty (Fin n) := ⟨nonempty.choose⟩
  choose! i hi cheap using
    fun t ht => sparse_position (hinj t ht) nonempty (M t) (F t) (hF t ht)
  obtain ⟨c, V, ⟨k, hk⟩, hVU, hcount, pairs⟩ :=
    rule I U M i banned nonempty hU hi bound small
  have hc : c ∈ guardSet pool S :=
    mem_union.mpr (.inr (mem_biUnion.mpr ⟨k, mem_univ _, hk⟩))
  let next (t : Row H n) := Function.update t (i t) c
  let kept t := (M t).filter fun w => c ∉ F (next t) w
  refine ⟨c, V, kept, hS.2.1 k c hk, hVU, hcount, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, _, hnext, eqM, eqi⟩ := pairs t ht
    have he : next t (i t) = c := Function.update_self _ _ _
    have rate := cheap (next t) hnext
    change M (next t) = M t at eqM
    change i (next t) = i t at eqi
    rw [eqi, eqM, he] at rate
    obtain ⟨hne, hloss⟩ := hM t (hVU ht)
    rw [← card_pos]
    exact remaining_labels hm hI (card_pos.mpr hne)
      (card_filter_add_card_filter_not (fun w => c ∈ F (next t) w)) rate hloss step
  · intro t ht w hw
    obtain ⟨hne, hfree, hnext, eqM, _⟩ := pairs t ht
    obtain ⟨hwt, hw'⟩ := mem_filter.mp hw
    have htu := hVU ht
    refine ⟨avoid t htu w hwt c hc (fun h => hfree (mem_biUnion.mpr ⟨w, hwt, h⟩)), ?_⟩
    have hwt' : w ∈ M (next t) := by
      rw [show M (next t) = M t from eqM]
      exact hwt
    obtain ⟨s, hs, ha, he⟩ := avoid (next t) hnext w hwt' c hc hw'
    have mem : t (i t) ∈ A := (hS.2.1 _ _ (Fintype.mem_piFinset.mp (hU htu) (i t))).1
    refine ⟨t (i t) ::ₘ s, by simp [hs], ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨mem, Ne.symm hne⟩
      · exact ha x hx
    · rw [Multiset.sum_cons, he, add_comm]
      exact pos t w (i t) (hi t htu) c

end GrekosDensity
