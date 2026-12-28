import Conjectures.ErdosAdjacentGcdPermutations.Glue
import Conjectures.ErdosAdjacentGcdPermutations.UpperFinite

/-!
# One permutation attains the supremum (Appendix B.4)

The scaled partitions of levels `0, 1, 2, …` are combined into one partition.  Stage `j` passes from
level `j` to level `j + 1` one residue class modulo a prime `q j > j + 1` at a time, above higher
and higher thresholds.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology
open scoped ENNReal

/-- A scaled partition for every level `j`, with the limit `C j` of its cost ratio. -/
structure Levels (R : ℕ → Part) (M : ℕ → ℕ) (C : ℕ → ℝ) (q : ℕ → ℕ) : Prop where
  scaled : ∀ j, (R j).Scaled j (M j)
  dens : ∀ j, (R j).dens j = C j
  le : ∀ j, C j ≤ 2
  prime : ∀ j, (q j).Prime
  lt : ∀ j, j + 1 < q j

/-- The state before class `m` of stage `j` is processed, where `t` bounds the thresholds used so
far. -/
structure Inv (R : ℕ → Part) (C : ℕ → ℝ) (q : ℕ → ℕ) (j m : ℕ) (P : Part) (t : ℕ) : Prop where
  lt : m < q j
  rp_nxt : ∀ n, P.nxt n ≠ 0 → rp (j + 1) (P.nxt n) = rp (j + 1) n
  same : ∀ n, 0 < n → t ≤ rp (j + 1) n → m ≤ rp (j + 1) n % q j → P.Same (R j) n
  same' : ∀ n, 0 < n → t ≤ rp (j + 1) n → rp (j + 1) n % q j < m → P.Same (R (j + 1)) n
  lim : Tendsto (fun u : ℕ => (P.H u : ℝ) / u) atTop
    (𝓝 ((1 - m / q j) * C j + m / q j * C (j + 1)))

/-- The next pair of stage and class. -/
def next (q : ℕ → ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.2 + 1 < q x.1 then (x.1, x.2 + 1) else (x.1 + 1, 0)

variable {R : ℕ → Part} {M : ℕ → ℕ} {C : ℕ → ℝ} {q : ℕ → ℕ}

lemma Part.Scaled.rp_nxt_mono {P : Part} {j M : ℕ} (h : P.Scaled j M) {j' : ℕ} (hj : j ≤ j') (n : ℕ)
    (hn : P.nxt n ≠ 0) : rp j' (P.nxt n) = rp j' n := (h.mono hj).rp_nxt n hn

lemma Part.Scaled.rp_le_lab {P : Part} {j M : ℕ} (h : P.Scaled j M) {n : ℕ} (hn : 0 < n) :
    rp j n ≤ P.lab n := by
  have hs := (sp_smooth j n).1
  conv_rhs => rw [← rp_mul_sp j n]
  rw [h.lab_mul _ _ (rp_rough j hn) hs]
  exact Nat.le_mul_of_pos_right _ (h.lab_pos hs)

/-- One replacement. -/
lemma Levels.step (h : Levels R M C q) {j m : ℕ} {P : Part} {t : ℕ} (hI : Inv R C q j m P t) :
    ∃ P' : Part, ∃ t' : ℕ, t < t' ∧
      (∀ n, 0 < n → P.Same P' n ∨ (t' ≤ P.lab n ∧ t' ≤ P'.lab n)) ∧
      (∀ u : ℕ, t' ≤ u → (P'.H u : ℝ) ≤ (max (C j) (C (j + 1)) + 4 / q j) * u) ∧
      Inv R C q (next q (j, m)).1 (next q (j, m)).2 P' t' := by
  have hq := h.prime j
  have hq0 : (0 : ℝ) < q j := by exact_mod_cast hq.pos
  have hqj := h.lt j
  have hS0 : (R j).Scaled (j + 1) (M j) := (h.scaled j).mono (Nat.le_succ j)
  have hS1 := h.scaled (j + 1)
  have hd0 : (R j).dens (j + 1) = C j := ((h.scaled j).dens_mono (Nat.le_succ j)).trans (h.dens j)
  have hd1 := h.dens (j + 1)
  -- the two estimates that determine the threshold
  have ev1 : ∀ᶠ u : ℕ in atTop, (P.H u : ℝ) / u < max (C j) (C (j + 1)) + 1 / q j := by
    refine hI.lim.eventually_lt_const ?_
    have h1 : (m : ℝ) / q j ≤ 1 := by
      rw [div_le_one hq0]
      exact_mod_cast hI.lt.le
    have h2 : 0 ≤ (m : ℝ) / q j := by positivity
    have h3 : (0 : ℝ) < 1 / q j := by positivity
    nlinarith [le_max_left (C j) (C (j + 1)), le_max_right (C j) (C (j + 1))]
  have ev2 : ∀ᶠ u : ℕ in atTop,
      ((R (j + 1)).cst (fun n => rp (j + 1) n % q j = m ∧ 0 ≤ rp (j + 1) n) u : ℝ) / u <
        3 / q j := by
    refine (hS1.class_tendsto hq hqj hI.lt 0).eventually_lt_const ?_
    rw [hd1]
    have := h.le (j + 1)
    gcongr
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (ev1.and ev2)
  set T := max T₀ (t + 1) with hT
  have hTt : t < T := lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _)
  let E : ℕ → Prop := fun n => rp (j + 1) n % q j = m ∧ T ≤ rp (j + 1) n
  have h0 : ¬ E 0 := fun hE => by
    have h1 : rp (j + 1) 0 = 0 := by simp [rp]
    have := hE.2
    omega
  have hP : ∀ n, P.nxt n ≠ 0 → (E (P.nxt n) ↔ E n) := fun n hn => by
    simp only [E, hI.rp_nxt n hn]
  have hQ : ∀ n, (R (j + 1)).nxt n ≠ 0 → (E ((R (j + 1)).nxt n) ↔ E n) := fun n hn => by
    simp only [E, hS1.rp_nxt n hn]
  have hold : ∀ n, 0 < n → E n → P.Same (R j) n := fun n hn hE =>
    hI.same n hn (hTt.le.trans hE.2) hE.1.ge
  set P' := Part.glue P (R (j + 1)) E h0 hP hQ with hP'
  have hon : ∀ {n}, E n → P'.Same (R (j + 1)) n := fun hn => Part.glue_on hn
  have hoff : ∀ {n}, ¬ E n → P'.Same P n := fun hn => Part.glue_off hn
  have hH : ∀ u, P'.H u + (R j).cst E u = P.H u + (R (j + 1)).cst E u := by
    intro u
    rw [← Part.cst_congr (P := P) (Q := R j) (E := E)
      (fun n hn hE => ⟨(hold n hn hE).1, (hold n hn hE).2.1⟩) u]
    exact Part.glue_H u
  have hrp : ∀ n, P'.nxt n ≠ 0 → rp (j + 1) (P'.nxt n) = rp (j + 1) n := by
    intro n hn
    by_cases hE : E n
    · rw [(hon hE).1] at hn ⊢
      exact hS1.rp_nxt n hn
    · rw [(hoff hE).1] at hn ⊢
      exact hI.rp_nxt n hn
  have hlim : Tendsto (fun u : ℕ => (P'.H u : ℝ) / u) atTop
      (𝓝 ((1 - (m + 1 : ℕ) / q j) * C j + (m + 1 : ℕ) / q j * C (j + 1))) := by
    have l1 := hS0.class_tendsto hq hqj hI.lt T
    have l2 := hS1.class_tendsto hq hqj hI.lt T
    rw [hd0] at l1
    rw [hd1] at l2
    have l3 := (hI.lim.add l2).sub l1
    have e : (1 - (m : ℝ) / q j) * C j + m / q j * C (j + 1) + C (j + 1) / q j - C j / q j =
        (1 - (m + 1 : ℕ) / q j) * C j + (m + 1 : ℕ) / q j * C (j + 1) := by
      push_cast
      ring
    rw [e] at l3
    refine l3.congr fun u => ?_
    have := hH u
    have h1 : (P'.H u : ℝ) + (R j).cst E u = P.H u + (R (j + 1)).cst E u := by exact_mod_cast this
    rw [← add_div, ← sub_div]
    congr 1
    linarith
  refine ⟨P', T, hTt, fun n hn => ?_, fun u hu => ?_, ?_⟩
  · by_cases hE : E n
    · refine Or.inr ⟨?_, ?_⟩
      · rw [(hold n hn hE).2.1]
        exact hE.2.trans (hS0.rp_le_lab hn)
      · rw [(hon hE).2.1]
        exact hE.2.trans (hS1.rp_le_lab hn)
    · obtain ⟨a, b, c⟩ := hoff hE
      exact Or.inl ⟨a.symm, b.symm, c.symm⟩
  · obtain ⟨h1, h2⟩ := hT₀ u ((le_max_left _ _).trans hu)
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
    rw [div_lt_iff₀ hu0] at h1 h2
    have h3 : (R (j + 1)).cst E u ≤
        (R (j + 1)).cst (fun n => rp (j + 1) n % q j = m ∧ 0 ≤ rp (j + 1) n) u :=
      Part.cst_mono _ (fun n hn => ⟨hn.1, Nat.zero_le _⟩) u
    have h4 : P'.H u ≤ P.H u +
        (R (j + 1)).cst (fun n => rp (j + 1) n % q j = m ∧ 0 ≤ rp (j + 1) n) u := by
      have := hH u
      omega
    have h5 : (P'.H u : ℝ) ≤ P.H u +
        (R (j + 1)).cst (fun n => rp (j + 1) n % q j = m ∧ 0 ≤ rp (j + 1) n) u := by
      exact_mod_cast h4
    have e : (max (C j) (C (j + 1)) + 4 / (q j : ℝ)) * u =
        (max (C j) (C (j + 1)) + 1 / q j) * u + 3 / q j * u := by ring
    rw [e]
    linarith
  · by_cases hm : m + 1 < q j
    · have e : next q (j, m) = (j, m + 1) := ite_eq_left hm
      rw [e]
      change Inv R C q j (m + 1) P' T
      refine ⟨hm, hrp, fun n hn ht hr => ?_, fun n hn ht hr => ?_, hlim⟩
      · have hE : ¬ E n := fun hE => by have := hE.1; omega
        exact (hoff hE).trans (hI.same n hn (hTt.le.trans ht) (by omega))
      · by_cases hE : E n
        · exact hon hE
        · have h1 : rp (j + 1) n % q j ≠ m := fun h1 => hE ⟨h1, ht⟩
          exact (hoff hE).trans (hI.same' n hn (hTt.le.trans ht) (by omega))
    · have e : next q (j, m) = (j + 1, 0) := ite_eq_right hm
      have hmq : m + 1 = q j := by have := hI.lt; omega
      rw [e]
      change Inv R C q (j + 1) 0 P' T
      refine ⟨(h.prime _).pos, fun n hn => ?_, fun n hn ht _ => ?_,
        fun n _ _ hr => absurd hr (Nat.not_lt_zero _), ?_⟩
      · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (by rw [h0, P'.zero])
        rw [← rp_rp (Nat.le_succ (j + 1)) (Nat.pos_of_ne_zero hn), hrp n hn,
          rp_rp (Nat.le_succ (j + 1)) hn0]
      · have h1 : T ≤ rp (j + 1) n := ht.trans (rp_anti (Nat.le_succ (j + 1)) hn)
        by_cases hE : E n
        · exact hon hE
        · have h2 : rp (j + 1) n % q j ≠ m := fun h2 => hE ⟨h2, h1⟩
          have h3 := Nat.mod_lt (rp (j + 1) n) hq.pos
          exact (hoff hE).trans (hI.same' n hn (hTt.le.trans h1) (by omega))
      · rw [hmq, div_self hq0.ne'] at hlim
        simpa using hlim

lemma next_iterate_stage (hq : ∀ j, 0 < q j) (J : ℕ) : ∃ k, (next q)^[k] (0, 0) = (J, 0) := by
  induction J with
  | zero => exact ⟨0, rfl⟩
  | succ J ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : ∀ m, m < q J → (next q)^[k + m] (0, 0) = (J, m) := by
      intro m
      induction m with
      | zero => exact fun _ => hk
      | succ m ih =>
        intro hm
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega)]
        exact ite_eq_left hm
    refine ⟨k + (q J - 1) + 1, ?_⟩
    rw [Function.iterate_succ_apply', h1 _ (by have := hq J; omega)]
    exact ite_eq_right (by dsimp only; omega)

lemma next_stage_mono (x : ℕ × ℕ) : x.1 ≤ (next q x).1 := by
  unfold next
  split_ifs
  · exact le_rfl
  · exact Nat.le_succ _

/-- All stages together: one partition whose cost ratio has limit superior at most every bound that
the `C j` eventually satisfy. -/
theorem Levels.combine (h : Levels R M C q) {D : ℝ}
    (hC : ∀ D' > D, ∀ᶠ j in atTop, C j ≤ D') :
    ∃ P : Part, ∀ D' > D, ∀ᶠ u : ℕ in atTop, (P.H u : ℝ) ≤ D' * u := by
  have h0 : Inv R C q 0 0 (R 0) 0 := by
    refine ⟨(h.prime 0).pos, fun n hn => (h.scaled 0).rp_nxt_mono (Nat.zero_le _) n hn,
      fun n _ _ _ => ⟨rfl, rfl, rfl⟩, fun n _ _ hr => absurd hr (Nat.not_lt_zero _), ?_⟩
    have := (h.scaled 0).H_tendsto
    rw [h.dens 0] at this
    simpa using this
  let St := { x : (ℕ × ℕ) × Part × ℕ // Inv R C q x.1.1 x.1.2 x.2.1 x.2.2 }
  have hstep : ∀ x : St, ∃ y : St, y.1.1 = next q x.1.1 ∧ x.1.2.2 < y.1.2.2 ∧
      (∀ n, 0 < n → x.1.2.1.Same y.1.2.1 n ∨
        (y.1.2.2 ≤ x.1.2.1.lab n ∧ y.1.2.2 ≤ y.1.2.1.lab n)) ∧
      (∀ u : ℕ, y.1.2.2 ≤ u → (y.1.2.1.H u : ℝ) ≤
        (max (C x.1.1.1) (C (x.1.1.1 + 1)) + 4 / q x.1.1.1) * u) := by
    rintro ⟨⟨⟨j, m⟩, P, t⟩, hx⟩
    obtain ⟨P', t', h1, h2, h3, h4⟩ := h.step hx
    exact ⟨⟨(next q (j, m), P', t'), h4⟩, rfl, h1, h2, h3⟩
  choose f hf using hstep
  let s : ℕ → St := fun k => f^[k] ⟨((0, 0), R 0, 0), h0⟩
  have hs : ∀ k, s (k + 1) = f (s k) := fun k => Function.iterate_succ_apply' f k _
  have hidx : ∀ k, (s k).1.1 = (next q)^[k] (0, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hs, (hf _).1, ih, Function.iterate_succ_apply']
  have hchain : Part.Chain (fun k => (s k).1.2.1) (fun k => (s k).1.2.2) := by
    refine ⟨strictMono_nat_of_lt_succ fun k => ?_, fun k n hn => ?_⟩
    · rw [hs]
      exact (hf _).2.1
    · rw [hs]
      exact (hf _).2.2.1 n hn
  have hmono : Monotone fun k => (s k).1.1.1 := monotone_nat_of_le_succ fun k => by
    rw [hs, (hf _).1]
    exact next_stage_mono _
  refine ⟨hchain.lim, hchain.lim_bound
    (d := fun k => max (C (s k).1.1.1) (C ((s k).1.1.1 + 1)) + 4 / q (s k).1.1.1)
    (fun D' hD' => ?_) fun k u hu => ?_⟩
  · obtain ⟨J, hJ⟩ := eventually_atTop.1 (hC ((D + D') / 2) (by linarith))
    obtain ⟨J', hJ'⟩ := exists_nat_gt (8 / (D' - D))
    obtain ⟨K, hK⟩ := next_iterate_stage (q := q) (fun j => (h.prime j).pos) (max J J')
    refine ⟨K, fun k hk => ?_⟩
    have h1 : max J J' ≤ (s k).1.1.1 := by
      have h2 : (s K).1.1.1 ≤ (s k).1.1.1 := hmono hk
      rwa [hidx K, hK] at h2
    set j := (s k).1.1.1
    have h2 := hJ j ((le_max_left _ _).trans h1)
    have h3 := hJ (j + 1) (((le_max_left _ _).trans h1).trans (Nat.le_succ j))
    have h4 : 8 / (D' - D) < q j := by
      refine hJ'.trans_le ?_
      have := h.lt j
      exact_mod_cast ((le_max_right _ _).trans h1).trans (by omega : j ≤ q j)
    have hpos : 0 < D' - D := by linarith
    have h5 : 4 / (q j : ℝ) ≤ (D' - D) / 2 := by
      have hq0 : (0 : ℝ) < q j := by exact_mod_cast (h.prime j).pos
      rw [div_lt_iff₀ hpos] at h4
      rw [div_le_iff₀ hq0]
      linarith
    have h6 := max_le h2 h3
    linarith
  · rw [hs] at hu ⊢
    exact (hf _).2.2.2 u hu

/-- **Appendix B.4**: one permutation attains the supremum `γ`. -/
theorem exists_L_eq_gam : ∃ a : Equiv.Perm ℕ+, L a = gam := by
  have hM : ∀ j : ℕ, ∃ M, 1 ≤ M ∧ (0 < j → tauB j M ≤ 1 / j) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1, le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨M, h1, h2⟩ := exists_tauB_le hj
      exact ⟨M, h1, fun _ => h2⟩
  choose M hM1 hM2 using hM
  choose R hR1 hR2 using fun j => exists_scaled j (hM1 j)
  choose q hq1 hq2 using fun j => Nat.exists_infinite_primes (j + 2)
  have hL : Levels R M (fun j => CB j (M j)) q := ⟨hR1, hR2, fun j => CB_le, hq2, fun j => hq1 j⟩
  have htop : gam ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper_bound one_pos (hM1 1))
  have hpos : 0 < gam := by
    refine lt_of_lt_of_le ?_ (lower_bound 1 (hM1 1))
    have := one_le_CB 1 (M 1)
    exact ENNReal.ofReal_pos.2 (by positivity)
  set G := gam.toReal
  have hG : 0 < G := ENNReal.toReal_pos hpos.ne' htop
  have hbound : ∀ j : ℕ, 0 < j → CB j (M j) ≤ (1 + 2 / j) * (1 / G) + 2 * (1 / j) := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hQ := QB_pos j (hM1 j)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (upper_bound hj (hM1 j))
    rw [ENNReal.toReal_ofReal (by positivity), le_div_iff₀ hQ] at h1
    have h2 : QB j (M j) ≤ (1 + 2 / j) * (1 / G) := by
      rw [mul_one_div, le_div_iff₀ hG]
      linarith
    have h3 := hM2 j hj
    unfold CB
    linarith
  have hlim : Tendsto (fun j : ℕ => (1 + 2 / (j : ℝ)) * (1 / G) + 2 * (1 / j)) atTop
      (𝓝 (1 / G)) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
    have h2 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    simpa using ((h1.const_add 1).mul_const (1 / G)).add (h2.const_mul 2)
  obtain ⟨P, hP⟩ := hL.combine (D := 1 / G) fun D' hD' => by
    filter_upwards [hlim.eventually_lt_const hD', eventually_gt_atTop 0] with j h1 h2
    exact (hbound j h2).trans h1.le
  obtain ⟨π, hπ⟩ := P.realize (by positivity) hP
  rw [one_div_one_div, ENNReal.ofReal_toReal htop] at hπ
  exact ⟨π, le_antisymm (le_iSup L π) hπ⟩

end ErdosAdjacentGcdPermutations
