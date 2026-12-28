import Conjectures.DistinctSizeFractionalFamilies.Exceptional
import Conjectures.DistinctSizeFractionalFamilies.Growth

/-!
# The upper bound (Lemma 4 and the first half of Theorem 1)
-/

namespace DistinctSizeFractionalFamilies

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

section
variable {θ : ℝ} {I : Finset ℕ} {P : ℕ → Finset α}

omit [Fintype α] in
/-- Inequality (4.2): passing from `P p ∩ P v` to a larger index `w` raises the potential by at
least one on average. -/
theorem potential_gain (hθ : 0 < θ) (S : PetalSystem θ I P) {p v w : ℕ} (hp : p ∈ I) (hv : v ∈ I)
    (hw : w ∈ I) (hpv : p < v) (hvw : v < w) {y₀ : α} (h1 : y₀ ∈ P p) (h2 : y₀ ∈ P v)
    (h3 : y₀ ∈ P w) :
    ((P p ∩ P v).card : ℝ) ≤ ∑ y ∈ P p ∩ P v,
      (psi (((w : ℝ) - p) / ((first I P p y : ℝ) - p)) -
        psi (((v : ℝ) - p) / ((first I P p y : ℝ) - p))) := by
  classical
  obtain ⟨g1, g2⟩ := growth hθ S hp hv hw hpv hvw h1 h2 h3
  set R := P p ∩ P v with hR
  have hspec : ∀ y ∈ R, p < first I P p y ∧ first I P p y ≤ v := by
    intro y hy
    obtain ⟨-, a, -, b⟩ := first_spec hv hpv (mem_inter.1 hy).2
    exact ⟨a, b⟩
  have hex : ∃ M : ℕ, R.card ≤ 2 * (R.filter fun y => first I P p y - p ≤ M).card := by
    refine ⟨v, ?_⟩
    rw [filter_true_of_mem fun y hy => by have := hspec y hy; omega]
    omega
  set M := Nat.find hex with hM
  have hM1 : R.card ≤ 2 * (R.filter fun y => first I P p y - p ≤ M).card := Nat.find_spec hex
  have hM2 : R.card ≤ 2 * (R.filter fun y => M ≤ first I P p y - p).card := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, filter_true_of_mem fun y _ => Nat.zero_le _]; omega
    · have a := Nat.find_min hex (show M - 1 < M by omega)
      have b := card_filter_add_card_filter_not (s := R) (fun y => first I P p y - p ≤ M - 1)
      have c : (R.filter fun y => ¬ first I P p y - p ≤ M - 1) =
          R.filter fun y => M ≤ first I P p y - p := filter_congr fun y _ => by omega
      rw [c] at b
      omega
  have hg := g2 M hM1
  have hfpos : (0 : ℝ) < (v : ℝ) - p := sub_pos.2 (by exact_mod_cast hpv)
  have hpt : ∀ y ∈ R, (if M ≤ first I P p y - p then (2 : ℝ) else 0) ≤
      psi (((w : ℝ) - p) / ((first I P p y : ℝ) - p)) -
        psi (((v : ℝ) - p) / ((first I P p y : ℝ) - p)) := by
    intro y hy
    obtain ⟨a, b⟩ := hspec y hy
    have a' : (0 : ℝ) < (first I P p y : ℝ) - p := sub_pos.2 (by exact_mod_cast a)
    have b' : (first I P p y : ℝ) - p ≤ (v : ℝ) - p := by
      have : (first I P p y : ℝ) ≤ v := by exact_mod_cast b
      linarith
    have hz : 1 ≤ ((v : ℝ) - p) / ((first I P p y : ℝ) - p) := (one_le_div a').2 b'
    split_ifs with c
    · have c' : (M : ℝ) ≤ (first I P p y : ℝ) - p := by
        rw [← Nat.cast_sub a.le]; exact_mod_cast c
      have := psi_step hz (z' := ((w : ℝ) - p) / ((first I P p y : ℝ) - p))
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right g1 a'.le)
        (by
          rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) a']
          have hw0 : 0 ≤ (w : ℝ) - p := by linarith
          have : ((v : ℝ) - p) ^ 2 ≤ 12 * ((first I P p y : ℝ) - p) * ((w : ℝ) - p) :=
            hg.trans (by gcongr)
          calc _ ≤ 12 * ((first I P p y : ℝ) - p) * ((w : ℝ) - p) * ((first I P p y : ℝ) - p) :=
                mul_le_mul_of_nonneg_right this a'.le
            _ = _ := by ring)
      linarith
    · have := psi_mono hz (z' := ((w : ℝ) - p) / ((first I P p y : ℝ) - p))
        (div_le_div_of_nonneg_right (by linarith) a'.le)
      linarith
  refine le_trans ?_ (sum_le_sum hpt)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast hM2

/-- The indices `u ≤ T` above `p` whose petals contain `y`. -/
def above (I : Finset ℕ) (P : ℕ → Finset α) (p T : ℕ) (y : α) : Finset ℕ :=
  I.filter fun u => p < u ∧ u ≤ T ∧ y ∈ P u

/-- The largest element of `above I P p T y`, or `0`. -/
def last (I : Finset ℕ) (P : ℕ → Finset α) (p T : ℕ) (y : α) : ℕ := (above I P p T y).sup id

/-- The bound for the number of petals containing `y`, up to averaging. -/
noncomputable def charge (I : Finset ℕ) (P : ℕ → Finset α) (p T : ℕ) (y : α) : ℝ :=
  if last I P p T y = 0 then 0
  else 1 + psi (((last I P p T y : ℝ) - p) / ((first I P p y : ℝ) - p))

omit [Fintype α] in
theorem charge_congr {p T T' : ℕ} {y : α} (h : above I P p T y = above I P p T' y) :
    charge I P p T y = charge I P p T' y := by
  have h' : last I P p T y = last I P p T' y := by rw [last, last, h]
  rw [charge, charge, h']

omit [Fintype α] in
theorem mem_above {p T u : ℕ} {y : α} :
    u ∈ above I P p T y ↔ u ∈ I ∧ p < u ∧ u ≤ T ∧ y ∈ P u := by
  simp [above]

omit [Fintype α] in
theorem last_mem {p T : ℕ} {y : α} (h : last I P p T y ≠ 0) :
    last I P p T y ∈ above I P p T y := by
  have hne : (above I P p T y).Nonempty := by
    by_contra h'
    apply h
    rw [last, not_nonempty_iff_eq_empty.1 h']; rfl
  obtain ⟨u, hu, he⟩ := exists_mem_eq_sup _ hne id
  rw [last, he]; exact hu

omit [Fintype α] in
theorem le_last {p T u : ℕ} {y : α} (h : u ∈ above I P p T y) : u ≤ last I P p T y :=
  le_sup (f := id) h

omit [Fintype α] in
/-- The induction behind Lemma 4, on the threshold `T`. -/
theorem sum_above_le (hθ : 0 < θ) (S : PetalSystem θ I P) {p : ℕ} (hp : p ∈ I) (T : ℕ) :
    ∑ y ∈ P p, ((above I P p T y).card : ℝ) ≤ ∑ y ∈ P p, charge I P p T y := by
  classical
  induction T with
  | zero =>
    have h : ∀ y, above I P p 0 y = ∅ := by
      intro y; ext u; rw [mem_above]; simp only [notMem_empty, iff_false]; omega
    refine sum_le_sum fun y _ => ?_
    simp [charge, last, h]
  | succ T ih =>
    by_cases hv : T + 1 ∈ I ∧ p < T + 1
    swap
    · have h : ∀ y, above I P p (T + 1) y = above I P p T y := by
        intro y; ext u; rw [mem_above, mem_above]
        constructor
        · rintro ⟨a, b, c, d⟩
          refine ⟨a, b, ?_, d⟩
          rcases eq_or_lt_of_le c with e | e
          · subst e; exact absurd ⟨a, b⟩ hv
          · omega
        · rintro ⟨a, b, c, d⟩
          exact ⟨a, b, by omega, d⟩
      simp only [h, fun y => charge_congr (h y)]
      exact ih
    obtain ⟨hvI, hpv⟩ := hv
    set v := T + 1 with hvdef
    have hin : ∀ y, y ∈ P v → above I P p v y = insert v (above I P p T y) := by
      intro y hy; ext u; rw [mem_insert, mem_above, mem_above]
      constructor
      · rintro ⟨a, b, c, d⟩
        rcases eq_or_lt_of_le c with e | e
        · exact Or.inl e
        · exact Or.inr ⟨a, b, by omega, d⟩
      · rintro (rfl | ⟨a, b, c, d⟩)
        · exact ⟨hvI, hpv, le_rfl, hy⟩
        · exact ⟨a, b, by omega, d⟩
    have hout : ∀ y, y ∉ P v → above I P p v y = above I P p T y := by
      intro y hy; ext u; rw [mem_above, mem_above]
      constructor
      · rintro ⟨a, b, c, d⟩
        refine ⟨a, b, ?_, d⟩
        rcases eq_or_lt_of_le c with e | e
        · subst e; exact absurd d hy
        · omega
      · rintro ⟨a, b, c, d⟩
        exact ⟨a, b, by omega, d⟩
    have hlastv : ∀ y, y ∈ P v → last I P p v y = v := by
      intro y hy
      apply le_antisymm
      · exact Finset.sup_le fun u hu => (mem_above.1 hu).2.2.1
      · exact le_last (mem_above.2 ⟨hvI, hpv, le_rfl, hy⟩)
    have hvpos : v ≠ 0 := by omega
    -- the gain on `P p ∩ P v`
    have hgain : ((P p ∩ P v).card : ℝ) ≤
        ∑ y ∈ P p ∩ P v, (charge I P p v y - charge I P p T y) := by
      have hmaps : ∀ y ∈ P p ∩ P v, last I P p T y ∈ (P p ∩ P v).image (last I P p T) :=
        fun y hy => mem_image_of_mem _ hy
      rw [← sum_fiberwise_of_maps_to hmaps, card_eq_sum_card_fiberwise hmaps]
      push_cast
      refine sum_le_sum fun u hu => ?_
      obtain ⟨y₀, hy₀, he⟩ := mem_image.1 hu
      obtain ⟨hy₀p, hy₀v⟩ := mem_inter.1 hy₀
      by_cases hu0 : u = 0
      · rw [← nsmul_one, ← sum_const]
        refine sum_le_sum fun y hy => ?_
        obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
        have hyv := (mem_inter.1 hy1).2
        obtain ⟨-, a, -, b⟩ := first_spec hvI hpv hyv
        have a' : (0 : ℝ) < (first I P p y : ℝ) - p := sub_pos.2 (by exact_mod_cast a)
        have b' : (first I P p y : ℝ) ≤ v := by exact_mod_cast b
        have := psi_nonneg ((one_le_div a').2 (show (first I P p y : ℝ) - p ≤ (v : ℝ) - p by
          linarith))
        simp only [charge, hlastv y hyv, hy2, hu0, ite_eq_right hvpos, ite_true]
        linarith
      · have hlm := last_mem (he ▸ hu0 : last I P p T y₀ ≠ 0)
        rw [he] at hlm
        obtain ⟨huI, hpu, huT, hy₀u⟩ := mem_above.1 hlm
        have huv : u < v := by omega
        have hsub := S.triple p hp u huI v hvI hpu huv y₀ hy₀p hy₀u hy₀v
        have hfib : (P p ∩ P v).filter (fun y => last I P p T y = u) = P p ∩ P u := by
          ext y
          rw [mem_filter, mem_inter, mem_inter]
          constructor
          · rintro ⟨⟨a, b⟩, c⟩
            have := last_mem (c ▸ hu0 : last I P p T y ≠ 0)
            rw [c] at this
            exact ⟨a, (mem_above.1 this).2.2.2⟩
          · rintro ⟨a, b⟩
            refine ⟨⟨a, hsub (mem_inter.2 ⟨a, b⟩)⟩, ?_⟩
            have hle := le_last (mem_above.2 ⟨huI, hpu, huT, b⟩)
            rcases eq_or_lt_of_le hle with e | e
            · exact e.symm
            · exfalso
              have hm := last_mem (show last I P p T y ≠ 0 by omega)
              obtain ⟨c1, c2, c3, c4⟩ := mem_above.1 hm
              have hs := S.triple p hp u huI _ c1 hpu e y a b c4
              have := le_last (mem_above.2 ⟨c1, c2, c3, hs (mem_inter.2 ⟨hy₀p, hy₀u⟩)⟩)
              omega
        have hg := potential_gain hθ S hp huI hvI hpu huv hy₀p hy₀u hy₀v
        rw [← hfib] at hg
        refine hg.trans (sum_le_sum fun y hy => ?_)
        obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
        have hyv := (mem_inter.1 hy1).2
        simp only [charge, hlastv y hyv, hy2, ite_eq_right hvpos, ite_eq_right hu0]
        linarith
    have hsplit : ∀ g : α → ℝ, ∑ y ∈ P p, g y = ∑ y ∈ P p ∩ P v, g y + ∑ y ∈ P p \ P v, g y := by
      intro g; rw [add_comm, ← sum_sdiff (inter_subset_left : P p ∩ P v ⊆ P p), sdiff_inter_self_left]
    have hL : ∑ y ∈ P p, ((above I P p v y).card : ℝ) =
        ∑ y ∈ P p, ((above I P p T y).card : ℝ) + (P p ∩ P v).card := by
      rw [hsplit, hsplit (fun y => ((above I P p T y).card : ℝ))]
      have e1 : ∑ y ∈ P p \ P v, ((above I P p v y).card : ℝ) =
          ∑ y ∈ P p \ P v, ((above I P p T y).card : ℝ) :=
        sum_congr rfl fun y hy => by rw [hout y (mem_sdiff.1 hy).2]
      have e2 : ∑ y ∈ P p ∩ P v, ((above I P p v y).card : ℝ) =
          ∑ y ∈ P p ∩ P v, (((above I P p T y).card : ℝ) + 1) :=
        sum_congr rfl fun y hy => by
          rw [hin y (mem_inter.1 hy).2, card_insert_of_notMem]
          · push_cast; rfl
          · intro h; have := (mem_above.1 h).2.2.1; omega
      rw [e1, e2, sum_add_distrib, sum_const, nsmul_one]; ring
    have hR : ∑ y ∈ P p, charge I P p v y =
        ∑ y ∈ P p, charge I P p T y +
          ∑ y ∈ P p ∩ P v, (charge I P p v y - charge I P p T y) := by
      rw [hsplit, hsplit (charge I P p T), sum_sub_distrib]
      have e1 : ∑ y ∈ P p \ P v, charge I P p v y = ∑ y ∈ P p \ P v, charge I P p T y :=
        sum_congr rfl fun y hy => charge_congr (hout y (mem_sdiff.1 hy).2)
      rw [e1]; ring
    rw [hL, hR]
    linarith

omit [Fintype α] in
/-- **Lemma 4.** The number of later petals containing a point of `P p` is at most `1 + ψ(n)` on
average, when all indices are at most `n`. -/
theorem sum_later_le (hθ : 0 < θ) (S : PetalSystem θ I P) {n : ℕ} (hn : ∀ i ∈ I, i ≤ n)
    {p : ℕ} (hp : p ∈ I) :
    ∑ u ∈ I.filter (p < ·), ((P p ∩ P u).card : ℝ) ≤ (1 + psi n) * (P p).card := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (S.pos p hp).trans_le (hn p hp)
  have h0 := psi_nonneg hn1
  have e : ∑ u ∈ I.filter (p < ·), ((P p ∩ P u).card : ℝ) =
      ∑ y ∈ P p, ((above I P p n y).card : ℝ) := by
    have a : ∀ y, ((above I P p n y).card : ℝ) =
        ∑ u ∈ I.filter (p < ·), if y ∈ P u then 1 else 0 := by
      intro y
      rw [← sum_filter, sum_const, nsmul_one, filter_filter, above]
      congr 2
      exact filter_congr fun u hu => by have := hn u hu; tauto
    simp_rw [a]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_ite_mem, sum_const, nsmul_one]
  rw [e]
  refine (sum_above_le hθ S hp n).trans ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y _ => ?_
  unfold charge
  split_ifs with h
  · linarith
  · obtain ⟨c1, c2, c3, c4⟩ := mem_above.1 (last_mem h)
    obtain ⟨-, a, -, b⟩ := first_spec c1 c2 c4
    have a' : (1 : ℝ) ≤ (first I P p y : ℝ) - p := by
      have : ((p + 1 : ℕ) : ℝ) ≤ first I P p y := by exact_mod_cast a
      push_cast at this; linarith
    have b' : (first I P p y : ℝ) ≤ last I P p n y := by exact_mod_cast b
    have c' : (last I P p n y : ℝ) ≤ n := by exact_mod_cast c3
    have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := psi_mono ((one_le_div (by linarith)).2 (show (first I P p y : ℝ) - p ≤
      (last I P p n y : ℝ) - p by linarith)) (z' := n)
      ((div_le_self (by linarith) a').trans (by linarith))
    linarith

/-- The sum of a finite set of positive integers. -/
theorem sq_card_le_two_sum (I : Finset ℕ) (hI : ∀ i ∈ I, 0 < i) :
    I.card ^ 2 ≤ 2 * ∑ i ∈ I, i := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [card_insert_of_notMem ha, sum_insert ha]
    have h1 := ih fun i hi => hI i (mem_insert_of_mem hi)
    have h2 : s.card ≤ a - 1 := by
      have : s ⊆ Ioo 0 a := fun i hi => mem_Ioo.2 ⟨hI i (mem_insert_of_mem hi), hs i hi⟩
      simpa using card_le_card this
    have h3 := hI a (mem_insert_self _ _)
    have h4 : s.card + 1 ≤ a := by omega
    nlinarith

/-- The number of members of a petal system. -/
theorem petalSystem_card (hθ : 0 < θ) (hθ1 : θ < 1) (S : PetalSystem θ I P)
    (hn : ∀ i ∈ I, i ≤ Fintype.card α) :
    (1 - θ) * (I.card : ℝ) ^ 2 ≤ 2 * (3 + 2 * psi (Fintype.card α)) * Fintype.card α := by
  classical
  set n := Fintype.card α
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · by_cases h : n = 0
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      have := psi_nonneg this
      rw [card_empty, Nat.cast_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (S.pos i₀ hi₀).trans_le (hn i₀ hi₀)
  have h0 := psi_nonneg hn1
  set tot : ℝ := ∑ p ∈ I, ((P p).card : ℝ) with htot
  set k : α → ℝ := fun y => ∑ p ∈ I, if y ∈ P p then 1 else 0 with hk
  have hk1 : ∑ y, k y = tot := by
    simp only [hk]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]
  have hk2 : ∑ y, k y ^ 2 = ∑ p ∈ I, ∑ q ∈ I, ((P p ∩ P q).card : ℝ) := by
    simp only [hk, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    have : ∀ x : α, (((if x ∈ P u then 1 else 0) * if x ∈ P u' then 1 else 0 : ℝ)) =
        if x ∈ P u ∩ P u' then 1 else 0 := by
      intro x
      by_cases a : x ∈ P u <;> by_cases b : x ∈ P u' <;> simp [a, b]
    simp_rw [this]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]
  have hlater : ∑ p ∈ I, ∑ q ∈ I.filter (p < ·), ((P p ∩ P q).card : ℝ) ≤ (1 + psi n) * tot := by
    rw [htot, mul_sum]
    exact sum_le_sum fun p hp => sum_later_le hθ S hn hp
  have hsym : ∑ p ∈ I, ∑ q ∈ I.filter (· < p), ((P p ∩ P q).card : ℝ) =
      ∑ p ∈ I, ∑ q ∈ I.filter (p < ·), ((P p ∩ P q).card : ℝ) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [inter_comm]
  have hsplit : ∑ p ∈ I, ∑ q ∈ I, ((P p ∩ P q).card : ℝ) =
      tot + ∑ p ∈ I, ∑ q ∈ I.filter (p < ·), ((P p ∩ P q).card : ℝ) +
        ∑ p ∈ I, ∑ q ∈ I.filter (· < p), ((P p ∩ P q).card : ℝ) := by
    rw [htot, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have : ((P p).card : ℝ) = ∑ q ∈ I, if p = q then ((P p ∩ P q).card : ℝ) else 0 := by
      rw [sum_ite_eq, ite_eq_left hp, inter_self]
    rw [this, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have hsq : ∑ y, k y ^ 2 ≤ (3 + 2 * psi n) * tot := by
    rw [hk2, hsplit, hsym]; linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α)) (f := k)
  rw [hk1, card_univ] at hcs
  have htot0 : 0 ≤ tot := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have htotle : tot ≤ (3 + 2 * psi n) * n := by
    rcases htot0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have : tot * tot ≤ ((3 + 2 * psi n) * n) * tot := by
        have := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)
        nlinarith
      exact le_of_mul_le_mul_right this h
  have hsize : tot = (1 - θ) * ∑ p ∈ I, (p : ℝ) := by
    rw [htot, mul_sum]; exact sum_congr rfl fun p hp => S.card p hp
  have hI : (I.card : ℝ) ^ 2 ≤ 2 * ∑ p ∈ I, (p : ℝ) := by
    have h : ((I.card ^ 2 : ℕ) : ℝ) ≤ ((2 * ∑ i ∈ I, i : ℕ) : ℝ) :=
      Nat.cast_le.2 (sq_card_le_two_sum I S.pos)
    push_cast at h
    exact h
  have := mul_le_mul_of_nonneg_left hI (sub_nonneg.2 hθ1.le)
  linarith

end

/-- **Upper bound of Theorem 1**, explicit form. It uses only intersections of two and three
members. -/
theorem upper_bound_explicit {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) {r : ℕ} (hr : 3 ≤ r)
    (F : Finset (Finset α)) (hF : IsClosedIntersecting θ r F) (hd : DistinctSizes F) :
    (F.card : ℝ) ≤ √(2 * (3 + 2 * psi (Fintype.card α)) * Fintype.card α / (1 - θ)) +
      2 * √(3 * (1 - θ) * Fintype.card α / θ) + 2 := by
  classical
  set F' := F.erase ∅ with hF'
  have hsub : F' ⊆ F := erase_subset _ _
  have h3 : IsClosedIntersecting θ 3 F' := hF.mono hr hsub
  have hd' : DistinctSizes F' := hd.mono hsub
  obtain ⟨P, S⟩ := exists_petalSystem hθ h3 hd' (notMem_erase _ _)
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hθ1R : (θ : ℝ) < 1 := by exact_mod_cast hθ1
  have h1 := petalSystem_card hθR hθ1R S (by
    intro i hi
    obtain ⟨A, -, rfl⟩ := mem_image.1 hi
    exact card_le_univ A)
  have hc : ((F'.filter (IsNormal θ F')).image card).card = (F'.filter (IsNormal θ F')).card :=
    card_image_of_injOn fun A hA B hB => hd' A (mem_filter.1 hA).1 B (mem_filter.1 hB).1
  rw [hc] at h1
  have h2 := exceptional_family_bound hθ hθ1 (F'.filter fun A => ¬ IsNormal θ F' A)
    (hd'.mono (filter_subset _ _)) (by
      intro A hA B hB
      obtain ⟨a, b⟩ := mem_filter.1 hA
      exact isExceptional_of_not_isNormal h3 hd' a b B (mem_filter.1 hB).1)
  have h4 := card_filter_add_card_filter_not (s := F') (IsNormal θ F')
  have h5 : F.card ≤ F'.card + 1 := by
    have := pred_card_le_card_erase (s := F) (a := ∅)
    rw [← hF'] at this
    omega
  have h6 : (F.card : ℝ) ≤ (F'.filter (IsNormal θ F')).card +
      (F'.filter fun A => ¬ IsNormal θ F' A).card + 1 := by
    exact_mod_cast h4 ▸ h5
  have h7 : ((F'.filter (IsNormal θ F')).card : ℝ) ≤
      √(2 * (3 + 2 * psi (Fintype.card α)) * Fintype.card α / (1 - θ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (sub_pos.2 hθ1R), mul_comm]
    exact h1
  linarith

end DistinctSizeFractionalFamilies
