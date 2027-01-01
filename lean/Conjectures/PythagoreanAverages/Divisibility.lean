import Conjectures.PythagoreanAverages.Labels
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Pythagorean averages: probabilities of divisibility

Upper bounds for the number of points of the square or of a triangle at which a form is
divisible by a prime (uniformly up to the maximal size of the forms), by the square of a
prime, or by a high power of a fixed prime.
-/

namespace PythagoreanAverages

open Finset

/-- The number of points of a finite set that satisfy a predicate, as a real number. -/
noncomputable def cnt (s : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P] : ℝ :=
  ((s.filter P).card : ℝ)

theorem cnt_nonneg (s : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P] : 0 ≤ cnt s P :=
  Nat.cast_nonneg _

theorem cnt_mono {s t : Finset (ℕ × ℕ)} (hst : s ⊆ t) {P Q : ℕ × ℕ → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ x ∈ s, P x → Q x) : cnt s P ≤ cnt t Q := by
  unfold cnt
  exact_mod_cast card_le_card fun x hx =>
    mem_filter.mpr ⟨hst (mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩

theorem cnt_or_le (s : Finset (ℕ × ℕ)) (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    cnt s (fun x => P x ∨ Q x) ≤ cnt s P + cnt s Q := by
  unfold cnt
  rw [filter_or]
  exact_mod_cast card_union_le _ _

/-- The union bound. -/
theorem cnt_exists_le {ι : Type*} (s : Finset (ℕ × ℕ)) (I : Finset ι) (P : ι → ℕ × ℕ → Prop)
    [∀ i, DecidablePred (P i)] [DecidablePred fun x => ∃ i ∈ I, P i x] :
    cnt s (fun x => ∃ i ∈ I, P i x) ≤ ∑ i ∈ I, cnt s (P i) := by
  classical
  unfold cnt
  have h : s.filter (fun x => ∃ i ∈ I, P i x) ⊆ I.biUnion fun i => s.filter (P i) := by
    intro x hx
    obtain ⟨h1, i, hi, h2⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨h1, h2⟩⟩
  exact_mod_cast (card_le_card h).trans card_biUnion_le

theorem nat_div_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

/-- The bound for a single prime on the square, below `N`. -/
theorem cnt_dvd_box_le (a : Quad) {p : ℕ} (hp : p.Prime) {N : ℕ} (hpN : p ≤ N) :
    cnt (box N) (fun x => (p : ℤ) ∣ a.eval x.1 x.2) ≤ 4 * (N : ℝ) ^ 2 / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h : cnt (box N) (fun x => (p : ℤ) ∣ a.eval x.1 x.2) ≤
      ((N * (2 * (N / p + 1)) : ℕ) : ℝ) := by
    unfold cnt; exact_mod_cast card_eval_dvd_box_le a hp N
  refine h.trans ?_
  push_cast
  have h1 := nat_div_le N p
  have h2 : 1 ≤ (N : ℝ) / p := (one_le_div hp0).mpr (by exact_mod_cast hpN)
  calc (N : ℝ) * (2 * (((N / p : ℕ) : ℝ) + 1)) ≤ N * (2 * (N / p + N / p)) := by gcongr
    _ = 4 * (N : ℝ) ^ 2 / p := by ring

/-- The bound for a single prime on the triangle, valid for every prime. -/
theorem cnt_dvd_tri_le (a : Quad) {c : ℕ} (hc : a.slope ≤ c) {p : ℕ} (hp : p.Prime) {N : ℕ} :
    cnt (tri c N) (fun x => p ∣ a.val x.1 x.2) ≤ 80 * (N : ℝ) ^ 2 / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hev : ∀ x ∈ tri c N, p ∣ a.val x.1 x.2 → (p : ℤ) ∣ a.eval x.1 x.2 := by
    intro x hx h
    rw [← a.cast_val hc (mem_tri.mp hx).2]; exact_mod_cast h
  have hzero : (∀ x ∈ tri c N, ¬ p ∣ a.val x.1 x.2) →
      cnt (tri c N) (fun x => p ∣ a.val x.1 x.2) ≤ 80 * (N : ℝ) ^ 2 / p := by
    intro h
    rw [cnt, filter_false_of_mem h]
    simp; positivity
  have hpos : ∀ x ∈ tri c N, 0 < a.val x.1 x.2 := fun x hx =>
    a.val_pos hc (mem_tri.mp hx).2 (mem_tri.mp hx).1.2.1
  by_cases hpN : p ≤ N
  · refine ((cnt_mono (tri_subset_box c N) hev).trans (cnt_dvd_box_le a hp hpN)).trans ?_
    gcongr; norm_num
  have hlin : a ≠ .mul → p ≤ 3 * N → cnt (tri c N) (fun x => p ∣ a.val x.1 x.2) ≤
      80 * (N : ℝ) ^ 2 / p := by
    intro ha hp3
    refine (cnt_mono (tri_subset_box c N) hev).trans ?_
    have h : cnt (box N) (fun x => (p : ℤ) ∣ a.eval x.1 x.2) ≤
        ((N * (2 * (N / p + 1)) : ℕ) : ℝ) := by
      unfold cnt; exact_mod_cast card_eval_dvd_box_le a hp N
    refine h.trans ?_
    rw [Nat.div_eq_of_lt (by omega), le_div_iff₀ hp0]
    have : (p : ℝ) ≤ 3 * N := by exact_mod_cast hp3
    push_cast
    nlinarith [sq_nonneg (N : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  cases a
  · refine hzero fun x hx h => ?_
    have h1 := mem_tri.mp hx
    rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd h1.1.1.1 h; omega
    · have := Nat.le_of_dvd h1.1.2.1 h; omega
  · by_cases hp3 : p ≤ 3 * N
    · exact hlin (by decide) hp3
    refine hzero fun x hx h => ?_
    have h1 := mem_tri.mp hx
    have h2 : x.2 < x.1 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hc) h1.2
    simp only [Quad.val] at h
    rw [Nat.sq_sub_sq] at h
    rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega
  · by_cases hp3 : p ≤ 2 * N ^ 2
    · refine (cnt_mono (tri_subset_box c N) hev).trans ?_
      rw [le_div_iff₀ hp0, mul_comm]
      have := card_prime_dvd_add_le hp hp3
      unfold cnt; exact_mod_cast this
    refine hzero fun x hx h => ?_
    have h1 := mem_tri.mp hx
    have := Nat.le_of_dvd (hpos x hx) h
    have := Quad.add.val_le h1.1.1.2 h1.1.2.2
    omega
  · by_cases hp3 : p ≤ 3 * N
    · exact hlin (by decide) hp3
    refine hzero fun x hx h => ?_
    have h1 := mem_tri.mp hx
    have h2 : 2 * x.2 < x.1 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h1.2
    simp only [Quad.val] at h
    rw [show 4 * x.2 ^ 2 = (2 * x.2) ^ 2 by ring, Nat.sq_sub_sq] at h
    rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega

theorem card_sq_dvd_le (a : Quad) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (N : ℕ) :
    ((box N).filter fun x => ¬ (p ∣ x.1 ∧ p ∣ x.2) ∧ ((p : ℤ) ^ 2) ∣ a.eval x.1 x.2).card ≤
      N * (2 * (N / p ^ 2 + 1)) := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  by_cases ha : a = .mul
  · subst ha
    have hU : (box N).filter (fun x => ¬ (p ∣ x.1 ∧ p ∣ x.2) ∧
          ((p : ℤ) ^ 2) ∣ Quad.mul.eval x.1 x.2) ⊆
        (box N).filter (fun x => p ^ 2 ∣ x.1) ∪ (box N).filter (fun x => p ^ 2 ∣ x.2) := by
      intro x hx
      obtain ⟨h1, h0, h2⟩ := mem_filter.mp hx
      have h3 : p ^ 2 ∣ x.1 * x.2 := by simp only [Quad.eval] at h2; exact_mod_cast h2
      by_cases h4 : p ∣ x.1
      · have h5 : ¬ p ∣ x.2 := fun h => h0 ⟨h4, h⟩
        exact mem_union_left _ (mem_filter.mpr ⟨h1, Nat.Coprime.dvd_of_dvd_mul_right
          (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h5)) h3⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1, Nat.Coprime.dvd_of_dvd_mul_left
          (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h4)) h3⟩)
    have h1 := (card_le_card hU).trans (card_union_le _ _)
    have h2 := card_dvd_fst N (p ^ 2)
    have h3 := card_dvd_snd N (p ^ 2)
    nlinarith
  · refine card_box_filter_le N _ _ fun n _ => ?_
    refine card_le_of_congr_or _ (filter_subset _ _) ?_
    intro x hx y hy
    obtain ⟨_, h0, h1⟩ := mem_filter.mp hx
    obtain ⟨_, _, h2⟩ := mem_filter.mp hy
    simp only at h0 h1 h2
    have hx0 : ¬ p ∣ x := fun h =>
      h0 (dvd_both_of_coef ha hp hp7 (dvd_trans (dvd_pow_self _ two_ne_zero) h1) (Or.inl h))
    simp only [Quad.eval_eq ha] at h1 h2
    have h3 : (p : ℤ) ^ 2 ∣ ((x : ℤ) - y) * (x + y) := by
      have := dvd_sub h1 h2
      convert this using 1; ring
    push_cast
    by_cases h4 : (p : ℤ) ∣ (x : ℤ) - y
    · left
      have h5 : ¬ (p : ℤ) ∣ (x : ℤ) + y := fun h5 => by
        have h6 : (p : ℤ) ∣ (2 * x : ℕ) := by
          have := dvd_add h4 h5
          convert this using 1; push_cast; ring
        have h7 : p ∣ 2 * x := by exact_mod_cast h6
        rcases hp.dvd_mul.mp h7 with h | h
        · have := Nat.le_of_dvd (by norm_num) h; omega
        · exact hx0 h
      exact hpi.pow_dvd_of_dvd_mul_right 2 h5 h3
    · right
      exact hpi.pow_dvd_of_dvd_mul_left 2 h4 h3

theorem card_both_dvd (N p : ℕ) :
    ((box N).filter fun x => p ∣ x.1 ∧ p ∣ x.2).card = (N / p) ^ 2 := by
  have h : (box N).filter (fun x => p ∣ x.1 ∧ p ∣ x.2) =
      ((Ioc 0 N).filter (p ∣ ·)) ×ˢ ((Ioc 0 N).filter (p ∣ ·)) := by
    ext x
    simp only [mem_filter, mem_box, mem_product, mem_Ioc]
    have : ∀ k : ℕ, 1 ≤ k ↔ 0 < k := fun k => Iff.rfl
    simp only [this]; tauto
  rw [h, card_product, Nat.Ioc_filter_dvd_card_eq_div, sq]

/-- The exceptional event at a prime: a square factor in one of the three forms or a common
factor of the two coordinates. -/
def BadAt (q : Fin 3 → Quad) (p : ℕ) (x : ℕ × ℕ) : Prop :=
  (p ∣ x.1 ∧ p ∣ x.2) ∨ ∃ j, ¬ (p ∣ x.1 ∧ p ∣ x.2) ∧ ((p : ℤ) ^ 2) ∣ (q j).eval x.1 x.2

instance (q : Fin 3 → Quad) (p : ℕ) : DecidablePred (BadAt q p) := fun x => by
  unfold BadAt; infer_instance

theorem cnt_badAt_le (q : Fin 3 → Quad) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {N : ℕ}
    (hpN : p ^ 2 ≤ N) : cnt (box N) (BadAt q p) ≤ 13 * (N : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : cnt (box N) (fun x => p ∣ x.1 ∧ p ∣ x.2) ≤ (N : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
    unfold cnt
    rw [card_both_dvd, ← div_pow]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_div_le N p) 2
  have h2 : ∀ j, cnt (box N) (fun x => ¬ (p ∣ x.1 ∧ p ∣ x.2) ∧
      ((p : ℤ) ^ 2) ∣ (q j).eval x.1 x.2) ≤ 4 * (N : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
    intro j
    have h : cnt (box N) (fun x => ¬ (p ∣ x.1 ∧ p ∣ x.2) ∧
        ((p : ℤ) ^ 2) ∣ (q j).eval x.1 x.2) ≤ ((N * (2 * (N / p ^ 2 + 1)) : ℕ) : ℝ) := by
      unfold cnt; exact_mod_cast card_sq_dvd_le (q j) hp hp7 N
    refine h.trans ?_
    have h3 := nat_div_le N (p ^ 2)
    have h4 : 1 ≤ (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hpN)
    push_cast at h3 h4 ⊢
    calc (N : ℝ) * (2 * (((N / p ^ 2 : ℕ) : ℝ) + 1)) ≤
        N * (2 * (N / (p : ℝ) ^ 2 + N / (p : ℝ) ^ 2)) := by gcongr
      _ = 4 * (N : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring
  have h3 : cnt (box N) (BadAt q p) ≤ cnt (box N) (fun x => p ∣ x.1 ∧ p ∣ x.2) +
      ∑ j : Fin 3, cnt (box N) (fun x => ¬ (p ∣ x.1 ∧ p ∣ x.2) ∧
        ((p : ℤ) ^ 2) ∣ (q j).eval x.1 x.2) := by
    refine le_trans ?_ ((cnt_or_le _ _ _).trans
      (add_le_add_right (cnt_exists_le (box N) (univ : Finset (Fin 3)) _) _))
    exact cnt_mono (subset_refl _) fun x _ h => by simpa [BadAt] using h
  have h4 := sum_le_sum fun (j : Fin 3) (_ : j ∈ univ) => h2 j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have e : 13 * (N : ℝ) ^ 2 / (p : ℝ) ^ 2 = (N : ℝ) ^ 2 / (p : ℝ) ^ 2 +
      ((3 : ℕ) : ℝ) * (4 * (N : ℝ) ^ 2 / (p : ℝ) ^ 2) := by push_cast; ring
  rw [e]; linarith

/-- Off the exceptional event the exponent of `p` in each form is read off from the label. -/
theorem factorization_eq_label {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {N : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ tri c N) (hbad : ¬ BadAt q p x) (j : Fin 3) :
    ((q j).val x.1 x.2).factorization p = if label q p x = j.succ then 1 else 0 := by
  have h1 := mem_tri.mp hx
  have hpos := (q j).val_pos (hc j) h1.2 h1.1.2.1
  have hcast := (q j).cast_val (hc j) h1.2
  simp only [BadAt, not_or, not_exists, not_and] at hbad
  obtain ⟨hb0, hb⟩ := hbad
  have hb0' : ¬ (p ∣ x.1 ∧ p ∣ x.2) := fun h => hb0 h.1 h.2
  have hdvd : p ∣ (q j).val x.1 x.2 ↔ (p : ℤ) ∣ (q j).eval x.1 x.2 := by
    rw [← hcast]; exact Int.natCast_dvd_natCast.symm
  have hsq : ¬ p ^ 2 ∣ (q j).val x.1 x.2 := fun h =>
    hb j (fun h1 h2 => hb0' ⟨h1, h2⟩) (by rw [← hcast]; exact_mod_cast h)
  have h2 : ((q j).val x.1 x.2).factorization p < 2 := by
    by_contra h
    exact hsq ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega))
  have h3 : p ∣ (q j).val x.1 x.2 ↔ 1 ≤ ((q j).val x.1 x.2).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hpos.ne', pow_one]
  have h4 := label_eq_succ_iff hq hp hp7 x j
  split_ifs with h <;> rw [h4] at h
  · have := h3.mp (hdvd.mpr h.2); omega
  · have : ¬ p ∣ (q j).val x.1 x.2 := fun h' => h ⟨hb0', hdvd.mp h'⟩
    rw [h3] at this; omega

/-- High powers of a prime rarely divide a form. -/
theorem cnt_pow_dvd_le (a : Quad) {p : ℕ} (hp : p.Prime) {N k : ℕ} (hpN : p ^ k ≤ N) :
    cnt (box N) (fun x => ((p : ℤ) ^ (2 * k)) ∣ a.eval x.1 x.2) ≤
      4 * (N : ℝ) ^ 2 / (p : ℝ) ^ k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h : cnt (box N) (fun x => ((p : ℤ) ^ (2 * k)) ∣ a.eval x.1 x.2) ≤
      ((N * (2 * (N / p ^ k + 1)) : ℕ) : ℝ) := by
    unfold cnt
    norm_cast
    by_cases ha : a = .mul
    · subst ha
      have hU : (box N).filter (fun x => ((p : ℤ) ^ (2 * k)) ∣ Quad.mul.eval x.1 x.2) ⊆
          (box N).filter (fun x => p ^ k ∣ x.1) ∪ (box N).filter (fun x => p ^ k ∣ x.2) := by
        intro x hx
        obtain ⟨h1, h2⟩ := mem_filter.mp hx
        rcases pow_dvd_or_pow_dvd (Nat.prime_iff_prime_int.mp hp) h2 with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨h1, by exact_mod_cast h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨h1, by exact_mod_cast h⟩)
      have h1 := (card_le_card hU).trans (card_union_le _ _)
      have h2 := card_dvd_fst N (p ^ k)
      have h3 := card_dvd_snd N (p ^ k)
      push_cast at h1 ⊢
      nlinarith
    · have := card_primePow_dvd_le ha hp N k
      push_cast at this ⊢
      exact this
  refine h.trans ?_
  have h3 := nat_div_le N (p ^ k)
  have h4 : 1 ≤ (N : ℝ) / ((p ^ k : ℕ) : ℝ) :=
    (one_le_div (by exact_mod_cast pow_pos hp.pos k)).mpr (by exact_mod_cast hpN)
  push_cast at h3 h4 ⊢
  calc (N : ℝ) * (2 * (((N / p ^ k : ℕ) : ℝ) + 1)) ≤
      N * (2 * (N / (p : ℝ) ^ k + N / (p : ℝ) ^ k)) := by gcongr
    _ = 4 * (N : ℝ) ^ 2 / (p : ℝ) ^ k := by ring

end PythagoreanAverages
