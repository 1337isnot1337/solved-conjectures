import Conjectures.ChromaticTuranSecondLayer.Edge
import Conjectures.ChromaticTuranSecondLayer.Compare
import Conjectures.ChromaticTuranSecondLayer.JoinShape

/-!
# The second coefficient of a spectral maximizer

Among all saturated rule systems with the same number of vertices, the second coefficient at
`g = 1 / r` is smallest exactly when the forest has component sizes as equal as possible, the part
sizes and part degrees take two consecutive values, and no slack occurs in the cost estimate.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

section Line

/-- The distance of an integer square from the chord through `q` and `q + 1`. -/
def chord (q x : ℤ) : ℤ := (x - q) * (x - q - 1)

lemma chord_nonneg (q x : ℤ) : 0 ≤ chord q x := by
  unfold chord
  rcases le_or_gt x q with h | h
  · nlinarith
  · nlinarith [show q + 1 ≤ x by omega]

lemma chord_eq_zero {q x : ℤ} : chord q x = 0 ↔ x = q ∨ x = q + 1 := by
  unfold chord
  rw [mul_eq_zero]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- The value of the quadratic part at the chords. -/
noncomputable def baseQuad (B t r s m : ℝ) (q u : ℤ) : ℝ :=
  B * t * ((2 * u + 1) * (s + m) - r * (u * (u + 1))) + B * (1 - t) * s
    + (1 - t) * (1 + t - B * t) * ((2 * q + 1) * m - r * (q * (q + 1)))

lemma quad_decomp {ι : Type*} [Fintype ι] {e d : ι → ℤ} {s m : ℤ} {r : ℕ} (hs : ∑ i, e i = s)
    (hm : ∑ i, d i = m) (hr : Fintype.card ι = r) (B t : ℝ) (q u : ℤ) :
    B * ∑ i, ((e i : ℝ) + t * d i) ^ 2 + (1 - t ^ 2) * ∑ i, (d i : ℝ) ^ 2
      = baseQuad B t r s m q u + (B * t * ((∑ i, chord u (e i + d i) : ℤ) : ℝ)
        + B * (1 - t) * ((∑ i, chord 0 (e i) : ℤ) : ℝ)
        + (1 - t) * (1 + t - B * t) * ((∑ i, chord q (d i) : ℤ) : ℝ)) := by
  have h1 : ∀ (f : ι → ℤ) (v : ℤ), ∑ i, f i = v → ∀ q : ℤ, ((∑ i, chord q (f i) : ℤ) : ℝ)
      = ∑ i, (f i : ℝ) ^ 2 - ((2 * q + 1) * v - r * (q * (q + 1))) := by
    intro f v hv q
    have h2 : (∑ i, (f i : ℝ)) = v := by rw [← hv]; push_cast; rfl
    rw [← h2, ← hr, mul_sum, ← nsmul_eq_mul (Fintype.card ι), ← card_univ, ← sum_const,
      ← sum_sub_distrib, ← sum_sub_distrib]
    push_cast
    exact sum_congr rfl fun i _ => by unfold chord; push_cast; ring
  rw [h1 _ (s + m) (by rw [sum_add_distrib, hs, hm]), h1 _ _ hs, h1 _ _ hm]
  have h3 : ∑ i, ((e i : ℝ) + t * d i) ^ 2 = ∑ i, (e i : ℝ) ^ 2 + 2 * t * ∑ i, (e i : ℝ) * d i
      + t ^ 2 * ∑ i, (d i : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, ((e i + d i : ℤ) : ℝ) ^ 2 = ∑ i, (e i : ℝ) ^ 2 + 2 * ∑ i, (e i : ℝ) * d i
      + ∑ i, (d i : ℝ) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [h3, h4, baseQuad]
  push_cast
  ring

/-- The slope and the constant of the chord of the tree cost through `q` and `q + 1`. -/
noncomputable def costLine (t : ℝ) (q : ℕ) (c : ℝ) : ℝ :=
  if q = 0 then (2 + 2 * t) * c else 2 * (2 * q + 1) * c + (2 * t - 2 * q * (q + 1))

lemma treeCost_line {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (q c : ℕ) : costLine t q c ≤ treeCost t c ∧
    (treeCost t c ≤ costLine t q c ↔ c = q ∨ c = q + 1) := by
  have hq : (q = 0) ∨ (1 : ℝ) ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  have hsq : ∀ q c : ℕ, ((c : ℝ) - q) * (c - q - 1) = (chord q c : ℤ) := fun q c => by
    unfold chord; push_cast; ring
  have hch : ∀ q c : ℕ, chord (q : ℤ) c = 0 ↔ c = q ∨ c = q + 1 := fun q c => by
    rw [chord_eq_zero]; omega
  have hpos : ∀ q c : ℕ, ¬ (c = q ∨ c = q + 1) → (1 : ℝ) ≤ (chord q c : ℤ) := fun q c h => by
    have := chord_nonneg q c
    have h2 := (hch q c).not.2 h
    exact_mod_cast (show 1 ≤ chord q c by omega)
  by_cases h : c = q ∨ c = q + 1
  · have h3 : treeCost t c = costLine t q c := by
      have h4 := hsq q c
      rw [(hch q c).2 h] at h4
      unfold treeCost costLine
      rcases h with h | h
      · subst h
        by_cases h5 : c = 0
        · subst h5; simp
        · simp only [h5, ite_false]; ring
      · subst h
        by_cases h5 : q = 0
        · subst h5; simp
        · simp only [h5, ite_false, Nat.succ_ne_zero]; push_cast; ring
    exact ⟨h3.ge, iff_of_true h3.le h⟩
  · have h3 : costLine t q c < treeCost t c := by
      have h4 := hpos q c h
      rw [← hsq] at h4
      unfold treeCost costLine
      by_cases h5 : q = 0
      · subst h5
        have h6 : c ≠ 0 := fun h6 => h (Or.inl h6)
        have h7 : (2 : ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
        simp only [h6, ite_true, ite_false]
        nlinarith
      · have hq1 := hq.resolve_left h5
        by_cases h6 : c = 0
        · subst h6
          simp only [h5, ite_true, ite_false, Nat.cast_zero]
          nlinarith
        · simp only [h5, h6, ite_false]
          nlinarith
    exact ⟨h3.le, iff_of_false (not_le.2 h3) h⟩

lemma sum_costLine {ι : Type*} (A : Finset ι) (c : ι → ℕ) (t : ℝ) (q : ℕ) :
    ∑ b ∈ A, costLine t q (c b) = if q = 0 then (2 + 2 * t) * (∑ b ∈ A, c b : ℕ)
      else 2 * (2 * q + 1) * (∑ b ∈ A, c b : ℕ) + #A * (2 * t - 2 * q * (q + 1)) := by
  unfold costLine
  split_ifs
  · rw [← mul_sum]; push_cast; rfl
  · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; push_cast; rfl

end Line

section Values

/-- The ratio of the two leading coordinates at `g = 1 / r`. -/
noncomputable def tr (r : ℕ) : ℝ := ((r : ℝ) - 2) / (r - 1)

lemma tr_pos {r : ℕ} (hr : 3 ≤ r) : 0 < tr r := by
  have : (3 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (by linarith)

lemma tr_lt {r : ℕ} (hr : 3 ≤ r) : tr r < 1 := by
  have : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rw [tr, div_lt_one (by linarith)]; linarith

lemma sizeForm_cast {ι : Type*} [Fintype ι] {r k p : ℕ} (hr : 3 ≤ r) (P d : ι → ℕ) (M2 J : ℤ) :
    (sizeForm r k p P d M2 J : ℝ) = r * (r - 1) ^ 2 *
      ((1 - 1 / r) * ∑ i, ((((P i : ℤ) - p : ℤ) : ℝ) + tr r * ((d i : ℤ) : ℝ)) ^ 2
        + (1 - tr r ^ 2) * ∑ i, ((d i : ℤ) : ℝ) ^ 2
        + (M2 - 2 * tr r * J - ∑ i, (d i : ℝ) ^ 2) + tr r ^ 2 * k) := by
  have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (r : ℝ) ≠ 0 := by linarith
  have h2 : (r : ℝ) - 1 ≠ 0 := by linarith
  have h4 : ∑ i, ((((P i : ℤ) - p : ℤ) : ℝ) + tr r * ((d i : ℤ) : ℝ)) ^ 2
      = ∑ i, ((P i : ℝ) - p) ^ 2 + 2 * tr r * ∑ i, ((P i : ℝ) - p) * d i
        + tr r ^ 2 * ∑ i, (d i : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [h4, sizeForm, intForm, tr]
  push_cast
  field_simp
  ring

end Values

section Extremal

variable {r k : ℕ}

lemma block_cost (t : ℝ) (c : ℕ) : (blockMiss c : ℝ) - 2 * t * blockGain c
    = 2 * treeCost t c - 2 * (2 + 4 * t) * c + ∑ i ∈ parts c, (dg c i : ℝ) ^ 2 := by
  unfold blockMiss blockGain treeCost
  split_ifs with h
  · subst h; push_cast; ring
  · push_cast; ring

/-- The extremal sizes lie on all the chords. -/
lemma extremal_value (h : 4 * k ≤ 3 * r) (hr : 3 ≤ r) {n : ℕ} (hn : 4 * r + k ≤ n) :
    ∃ q u : ℤ, (∀ b : Fin (r - k), ∀ i ∈ parts (len r k b), (dg (len r k b) i : ℤ) = q ∨
      (dg (len r k b) i : ℤ) = q + 1) ∧ (∀ b : Fin (r - k), ∀ i ∈ parts (len r k b),
      ((extra (len r k) ((n - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = u ∨
      ((extra (len r k) ((n - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = u + 1) ∧
    (sizeForm r k ((n - k) / r) (fun x : PartIdx (len r k) => fullSize (len r k) (ordSize r k n) x.1 x.2.1)
      (fun x => dg (len r k x.1) x.2.1) (∑ b, blockMiss (len r k b)) (∑ b, blockGain (len r k b)) : ℝ)
      = r * (r - 1) ^ 2 * (baseQuad (1 - 1 / r) (tr r) r (((n - k) % r : ℕ) : ℤ) ((2 * k : ℕ) : ℤ) q u
        + (2 * ∑ b : Fin (r - k), costLine (tr r) (k / (r - k)) (len r k b)
          - 2 * (2 + 4 * tr r) * k) + tr r ^ 2 * k) := by
  have hr0 : 0 < r := by omega
  obtain ⟨q, hq, u, -, hu⟩ := extra_add_dg h ((n - k) % r)
  have hq1 : ∀ b : Fin (r - k), ∀ i ∈ parts (len r k b), (dg (len r k b) i : ℤ) = (q : ℕ) ∨
      (dg (len r k b) i : ℤ) = (q : ℕ) + 1 := fun b i hi => by have := hq b i hi; omega
  have hu1 : ∀ b : Fin (r - k), ∀ i ∈ parts (len r k b),
      ((extra (len r k) ((n - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = (u : ℕ) ∨
      ((extra (len r k) ((n - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = (u : ℕ) + 1 :=
    fun b i hi => by have := hu b i hi; omega
  refine ⟨q, u, hq1, hu1, ?_⟩
  rw [sizeForm_cast hr]
  congr 1
  have he : ∀ x : PartIdx (len r k), ((fullSize (len r k) (ordSize r k n) x.1 x.2.1 : ℤ)
      - ((n - k) / r : ℕ)) = (extra (len r k) ((n - k) % r) x.1 x.2.1 : ℤ) := fun x => by
    rw [(fullSize_extremal h hn hr0 _ _).1]; push_cast; ring
  simp only [he]
  have hs : ∑ x : PartIdx (len r k), (extra (len r k) ((n - k) % r) x.1 x.2.1 : ℤ)
      = (((n - k) % r : ℕ) : ℤ) := by
    rw [sum_partIdx fun b i => (extra (len r k) ((n - k) % r) b i : ℤ)]
    have := sum_extra (c := len r k) (len_le h) (s := (n - k) % r)
      (by rw [len_sum_succ (by omega)]; exact (Nat.mod_lt _ hr0).le)
    exact_mod_cast this
  have hd : ∑ x : PartIdx (len r k), (dg (len r k x.1) x.2.1 : ℤ) = ((2 * k : ℕ) : ℤ) := by
    rw [sum_partIdx fun b i => (dg (len r k b) i : ℤ)]
    have : ∑ b, ∑ i ∈ parts (len r k b), dg (len r k b) i = 2 * k := by
      rw [sum_congr rfl fun b _ => sum_dg (len_le h b), ← mul_sum, len_sum (by omega)]
    exact_mod_cast this
  have hc : Fintype.card (PartIdx (len r k)) = r := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    rw [sum_congr rfl fun b _ => card_parts (len_le h b)]
    exact len_sum_succ (by omega)
  have h3 := quad_decomp hs hd hc (1 - 1 / r) (tr r) q u
  have z1 : ∑ x : PartIdx (len r k), chord u ((extra (len r k) ((n - k) % r) x.1 x.2.1 : ℤ)
      + dg (len r k x.1) x.2.1) = 0 := sum_eq_zero fun x _ =>
    chord_eq_zero.2 (by have := hu1 x.1 x.2.1 x.2.2; push_cast at this; exact this)
  have z2 : ∑ x : PartIdx (len r k), chord 0 (extra (len r k) ((n - k) % r) x.1 x.2.1 : ℤ) = 0 :=
    sum_eq_zero fun x _ => chord_eq_zero.2 (by
      have := extra_le (c := len r k) ((n - k) % r) x.1 x.2.1; omega)
  have z3 : ∑ x : PartIdx (len r k), chord q (dg (len r k x.1) x.2.1 : ℤ) = 0 :=
    sum_eq_zero fun x _ => chord_eq_zero.2 (hq1 x.1 x.2.1 x.2.2)
  rw [z1, z2, z3] at h3
  rw [h3]
  have h4 : ((∑ b, blockMiss (len r k b) : ℤ) : ℝ) - 2 * tr r * ((∑ b, blockGain (len r k b) : ℤ) : ℝ)
      - ∑ x : PartIdx (len r k), (dg (len r k x.1) x.2.1 : ℝ) ^ 2
      = 2 * ∑ b : Fin (r - k), costLine (tr r) (k / (r - k)) (len r k b) - 2 * (2 + 4 * tr r) * k := by
    have h5 : ∀ b : Fin (r - k), costLine (tr r) (k / (r - k)) (len r k b) = treeCost (tr r) (len r k b) :=
      fun b => le_antisymm (treeCost_line (tr_pos hr) (tr_lt hr) _ _).1
        ((treeCost_line (tr_pos hr) (tr_lt hr) _ _).2.2 (len_cases b))
    rw [sum_partIdx fun b i => (dg (len r k b) i : ℝ) ^ 2, sum_congr rfl fun b _ => h5 b]
    push_cast
    rw [mul_sum, ← sum_sub_distrib, sum_congr rfl fun b _ => block_cost (tr r) (len r k b),
      sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, len_sum (by omega)]
    ring
  rw [h4]
  push_cast
  ring

end Extremal

section Rule

open scoped Classical

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)}

/-- **The optimal rule systems.** -/
theorem optimal_rule (h : RuleSys T root S) (p : Picks T root S) {r k n : ℕ} (hr : 3 ≤ r)
    (hk : 4 * k ≤ 3 * r) (hn : 4 * r + k ≤ n) (hP : Fintype.card P = r) (hT : #T.edgeFinset = k)
    (hR : Fintype.card R = n - k) {J : ℤ} (hJ : (J : ℝ) = gain T root S)
    (hle : sizeForm r k ((n - k) / r) (size root) (fun i => #(inc T i)) (miss2 T root S) J
      ≤ sizeForm r k ((n - k) / r)
        (fun x : PartIdx (len r k) => fullSize (len r k) (ordSize r k n) x.1 x.2.1)
        (fun x => dg (len r k x.1) x.2.1) (∑ b, blockMiss (len r k b)) (∑ b, blockGain (len r k b))) :
    Tightened p ∧ (∀ C ∈ comps T, #C - 1 = k / (r - k) ∨ #C - 1 = k / (r - k) + 1) ∧
      (∀ i, size root i = (n - k) / r ∨ size root i = (n - k) / r + 1) ∧
      ∃ q u : ℤ, (∀ b : Fin (r - k), ∀ i ∈ parts (len r k b), (dg (len r k b) i : ℤ) = q ∨
        (dg (len r k b) i : ℤ) = q + 1) ∧ (∀ b : Fin (r - k), ∀ i ∈ parts (len r k b),
        ((extra (len r k) ((n - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = u ∨
        ((extra (len r k) ((n - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = u + 1) ∧
      (∀ i, (#(inc T i) : ℤ) = q ∨ (#(inc T i) : ℤ) = q + 1) ∧
      ∀ i, (size root i : ℤ) - ((n - k) / r : ℕ) + #(inc T i) = u ∨
        (size root i : ℤ) - ((n - k) / r : ℕ) + #(inc T i) = u + 1 := by
  have hr0 : 0 < r := by omega
  obtain ⟨q, u, hq, hu, hv⟩ := extremal_value hk hr hn
  have hle' := (Int.cast_le (R := ℝ)).2 hle
  rw [hv, sizeForm_cast hr] at hle'
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have t0 := tr_pos hr
  have t1 := tr_lt hr
  have hB : (0 : ℝ) < 1 - 1 / r := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hB1 : (1 : ℝ) - 1 / r ≤ 1 := by have : (0 : ℝ) ≤ 1 / r := by positivity
                                       linarith
  have hpos : (0 : ℝ) < r * (r - 1) ^ 2 := by
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have hle2 := le_of_mul_le_mul_left hle' hpos
  have hs : ∑ i, ((size root i : ℤ) - ((n - k) / r : ℕ)) = (((n - k) % r : ℕ) : ℤ) := by
    rw [sum_sub_distrib, ← Nat.cast_sum, sum_size, hR, sum_const, card_univ, hP, nsmul_eq_mul]
    have := Nat.div_add_mod (n - k) r
    have h2 : ((n - k : ℕ) : ℤ) = r * ((n - k) / r : ℕ) + ((n - k) % r : ℕ) := by exact_mod_cast this.symm
    rw [h2]; ring
  have hd : ∑ i, (#(inc T i) : ℤ) = ((2 * k : ℕ) : ℤ) := by rw [← Nat.cast_sum, sum_inc, hT]
  rw [quad_decomp hs hd hP (1 - 1 / r) (tr r) q u] at hle2
  have hcb := cost_bound h p (tr r)
  rw [hT, ← hJ] at hcb
  have hsl := p.slack_nonneg h t0.le t1.le
  have hline := sum_le_sum fun C (_ : C ∈ comps T) =>
    (treeCost_line t0 t1 (k / (r - k)) (#C - 1)).1
  have hcard := card_comps h.acyclic
  rw [hT, hP] at hcard
  have hlen : ∑ C ∈ comps T, costLine (tr r) (k / (r - k)) ((#C - 1 : ℕ) : ℝ)
      = ∑ b : Fin (r - k), costLine (tr r) (k / (r - k)) (len r k b) := by
    rw [sum_costLine (comps T) fun C => #C - 1, sum_costLine, sum_size_comps h.acyclic,
      len_sum (by omega), hT, show #(comps T) = r - k by omega, card_univ, Fintype.card_fin]
  have n1 : ∀ (f : P → ℤ) (v : ℤ), (0 : ℝ) ≤ ((∑ i, chord v (f i) : ℤ) : ℝ) := fun f v => by
    exact_mod_cast sum_nonneg fun i _ => chord_nonneg v (f i)
  have c1 : 0 < (1 - 1 / (r : ℝ)) * tr r := by positivity
  have c2 : 0 < (1 - 1 / (r : ℝ)) * (1 - tr r) := mul_pos hB (by linarith)
  have c3 : 0 < (1 - tr r) * (1 + tr r - (1 - 1 / (r : ℝ)) * tr r) := by
    refine mul_pos (by linarith) ?_
    have := mul_le_mul_of_nonneg_right hB1 t0.le
    linarith
  have m1 := mul_nonneg c1.le (n1 (fun i => (size root i : ℤ) - ((n - k) / r : ℕ) + #(inc T i)) u)
  have m2 := mul_nonneg c2.le (n1 (fun i => (size root i : ℤ) - ((n - k) / r : ℕ)) 0)
  have m3 := mul_nonneg c3.le (n1 (fun i => (#(inc T i) : ℤ)) q)
  have zero : ∀ (f : P → ℤ) (v : ℤ) (c : ℝ), 0 < c → c * ((∑ i, chord v (f i) : ℤ) : ℝ) ≤ 0 →
      ∀ i, f i = v ∨ f i = v + 1 := by
    intro f v c hc h1 i
    have h2 : ((∑ i, chord v (f i) : ℤ) : ℝ) ≤ 0 := by
      by_contra hcon
      exact absurd h1 (not_le.2 (mul_pos hc (not_le.1 hcon)))
    have h3 : ∑ i, chord v (f i) ≤ 0 := by exact_mod_cast h2
    have h4 := (sum_eq_zero_iff_of_nonneg fun i _ => chord_nonneg v (f i)).1
      (le_antisymm h3 (sum_nonneg fun i _ => chord_nonneg v (f i))) i (mem_univ _)
    exact chord_eq_zero.1 h4
  have e1 : ∑ i, ((#(inc T i) : ℤ) : ℝ) ^ 2 = ∑ i, (#(inc T i) : ℝ) ^ 2 := by push_cast; rfl
  simp only [Int.cast_natCast] at hle2 m1 m2 m3 hcb
  refine ⟨tightened h p t0 t1 (by linarith), ?_, fun i => ?_, q, u, hq, hu,
    zero (fun i => (#(inc T i) : ℤ)) q _ c3 (by linarith),
    zero (fun i => (size root i : ℤ) - ((n - k) / r : ℕ) + #(inc T i)) u _ c1 (by linarith)⟩
  · have h5 : ∑ C ∈ comps T, (treeCost (tr r) (#C - 1) - costLine (tr r) (k / (r - k)) ((#C - 1 : ℕ) : ℝ))
        ≤ 0 := by
      rw [sum_sub_distrib]; linarith
    intro C hC
    have h6 := (sum_eq_zero_iff_of_nonneg fun C _ =>
      sub_nonneg.2 (treeCost_line t0 t1 (k / (r - k)) (#C - 1)).1).1
      (le_antisymm h5 (sum_nonneg fun C _ =>
        sub_nonneg.2 (treeCost_line t0 t1 (k / (r - k)) (#C - 1)).1)) C hC
    exact (treeCost_line t0 t1 (k / (r - k)) (#C - 1)).2.1 (sub_eq_zero.1 h6).le
  · have h6 := zero (fun i => (size root i : ℤ) - ((n - k) / r : ℕ)) 0 _ c2 (by linarith) i
    omega

end Rule

end ChromaticTuranSecondLayer
