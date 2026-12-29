import Conjectures.CantorMahlerKoksma.Gadget
import Conjectures.CantorMahlerKoksma.Criterion

/-!
# The infinite digit construction

A scheme lists the degrees, scales and digit positions of all stages. Between two stages a long block
of digits is free. Every choice of the free digits gives a point whose distances to the algebraic
numbers of the stages are known up to constants.
-/

namespace CantorMahlerKoksma

open Finset Filter Topology

noncomputable section

/-- Positions of the stages. The gadget of degree `k` is `G k`. -/
structure Scheme (b : ℕ) (A : Finset ℕ) (c : ℕ) (U Λ s R : ℕ → ℝ)
    (G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)) where
  k : ℕ → ℕ+
  x : ℕ → ℕ
  t : ℕ → ℕ
  a : ℕ → ℕ
  xmod : ∀ j, x j ≡ (G (k j)).ρ [MOD (G (k j)).L]
  tdvd : ∀ j, (G (k j)).L ∣ t j
  tpos : ∀ j, 0 < t j
  tnear : ∀ j, |(t j : ℝ) - U (k j) * x j| ≤ (G (k j)).L
  anear : ∀ j, |(a j : ℝ) - (R (k j) * x j - √(x j))| ≤ (G (k j)).L
  advd : ∀ j, (G (k j)).L ∣ a j
  ta : ∀ j, t j < a j
  aT : ∀ j, a j + 2 ≤ t (j + 1)
  dig_mem : ∀ j i, (G (k j)).dig (x j) i ∈ A
  supp : ∀ j i, (G (k j)).dig (x j) i ≠ (G (k j)).bg i → t j < i ∧ i < a j

namespace Scheme

variable {b c : ℕ} {A : Finset ℕ} {U Λ s R : ℕ → ℝ}
  {G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)} (P : Scheme b A c U Λ s R G)

theorem t_strictMono : StrictMono P.t :=
  strictMono_nat_of_lt_succ fun j => by have := P.ta j; have := P.aT j; omega

/-- The stage to which a position belongs. -/
def stage (i : ℕ) : ℕ := Nat.findGreatest (fun j => P.t j ≤ i) i

theorem stage_eq {i j : ℕ} (h1 : P.t j ≤ i) (h2 : i < P.t (j + 1)) : P.stage i = j := by
  have hj : j ≤ i := (P.t_strictMono.id_le j).trans h1
  refine le_antisymm ?_ (Nat.le_findGreatest hj h1)
  by_contra hcon
  have h3 : P.t (P.stage i) ≤ i := Nat.findGreatest_spec (P := fun j => P.t j ≤ i) hj h1
  have h4 : P.t (j + 1) ≤ P.t (P.stage i) := P.t_strictMono.monotone (by omega)
  omega

/-- A position is free when it lies in the block between two stages. -/
def Free (i : ℕ) : Prop := P.t 0 ≤ i ∧ P.a (P.stage i) + 2 ≤ i

open Classical in
/-- The digits of the point with free digits `ω`. -/
def digits (ω : ℕ → A) (i : ℕ) : ℕ :=
  if P.Free i then ω i
  else if i < P.t 0 then (G (P.k 0)).bg i
  else if i = P.t (P.stage i) ∨ i = P.a (P.stage i) then (G (P.k (P.stage i))).bg 0 + c
  else (G (P.k (P.stage i))).dig (P.x (P.stage i)) i

/-- The point with free digits `ω`. -/
def point (ω : ℕ → A) : ℝ := val b fun i => (P.digits ω i : ℝ)

theorem digits_mem (ω : ℕ → A) (i : ℕ) : P.digits ω i ∈ A := by
  unfold digits
  split_ifs
  exacts [(ω i).2, (G _).bg_mem _, (G _).bg_top, P.dig_mem _ _]

theorem digits_free {i : ℕ} (h : P.Free i) (ω : ℕ → A) : P.digits ω i = ω i := by
  unfold digits; rw [ite_eq_left h]

theorem digits_fixed {i : ℕ} (h : ¬ P.Free i) (ω ω' : ℕ → A) : P.digits ω i = P.digits ω' i := by
  unfold digits; rw [ite_eq_right h, ite_eq_right h]

/-- The digits in stage `j` up to the guard digit. -/
theorem digits_stage (j : ℕ) {i : ℕ} (h1 : P.t j ≤ i) (h2 : i ≤ P.a j + 1) (ω : ℕ → A) :
    P.digits ω i = if i = P.t j ∨ i = P.a j then (G (P.k j)).bg 0 + c
      else (G (P.k j)).dig (P.x j) i := by
  have hs : P.stage i = j := P.stage_eq h1 (by have := P.aT j; omega)
  have hf : ¬ P.Free i := by unfold Free; rw [hs]; omega
  have h0 : P.t 0 ≤ P.t j := P.t_strictMono.monotone (Nat.zero_le _)
  unfold digits
  rw [ite_eq_right hf, ite_eq_right (by omega : ¬ i < P.t 0), hs]

/-- The digits before stage `j`, continued by the background. -/
def startDig (ω : ℕ → A) (j i : ℕ) : ℕ := if i ≤ P.t j then P.digits ω i else (G (P.k j)).bg i

variable (h : DigitCondition b A c)
include h

theorem digits_lt (ω : ℕ → A) (i : ℕ) : P.digits ω i < b := h.subset _ (P.digits_mem ω i)

theorem start (ω : ℕ → A) (j : ℕ) :
    Start b c (G (P.k j)).L (G (P.k j)).ρ (U (P.k j)) (G (P.k j)).bg (P.x j) (P.t j)
      (P.startDig ω j) where
  hx := P.xmod j
  dvd := P.tdvd j
  pos := P.tpos j
  near := P.tnear j
  lt i := by
    unfold startDig; split_ifs
    exacts [P.digits_lt h ω i, h.subset _ ((G _).bg_mem _)]
  top := by
    unfold startDig
    rw [ite_eq_left le_rfl, P.digits_stage j le_rfl (by have := P.ta j; omega)]
    simp
  after i hi := by unfold startDig; rw [ite_eq_right (by omega)]

omit h in
theorem val_skip (hb : 2 ≤ b) {e : ℕ → ℝ} {C : ℝ} (he : ∀ i, |e i| ≤ C) (n : ℕ)
    (h0 : ∀ i, 1 ≤ i → i ≤ n → e i = 0) : val b e = val b (fun i => e (i + n)) / (b : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih fun i h1 h2 => h0 i h1 (by omega), val_step hb (e := fun i => e (i + n)) fun i => he _,
      show 1 + n = n + 1 by ring, h0 (n + 1) (by omega) le_rfl, zero_add, pow_succ, div_div,
      mul_comm (b : ℝ)]
    congr 2
    funext i; congr 1; ring

/-- The point against the rational carrying the corrections of stage `j`. -/
theorem point_sub (ω : ℕ → A) (j : ℕ) :
    |P.point ω - val b (fun i => ((if i ≤ P.t j then P.startDig ω j i
      else (G (P.k j)).dig (P.x j) i : ℕ) : ℝ)) - c / (b : ℝ) ^ P.a j| ≤
      1 / 2 / (b : ℝ) ^ P.a j := by
  have hb := h.two_le
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set D' : ℕ → ℕ := fun i => if i ≤ P.t j then P.startDig ω j i else (G (P.k j)).dig (P.x j) i
    with hD'
  have hD'lt : ∀ i, D' i < b := fun i => by
    simp only [hD']; split_ifs
    exacts [(P.start h ω j).lt i, h.subset _ (P.dig_mem _ _)]
  have hta := P.ta j
  have ha0 : 0 < P.a j := by omega
  -- the difference sequence
  set e : ℕ → ℝ := fun i => (P.digits ω i : ℝ) - D' i with he
  have e0 : ∀ i, 1 ≤ i → i ≤ P.a j - 1 → e i = 0 := by
    intro i _ h2
    simp only [he, hD', startDig]
    split_ifs with hi
    · simp
    · rw [P.digits_stage j (by omega) (by omega), ite_eq_right (by omega), sub_self]
  have hbg : ∀ i, P.a j ≤ i → (G (P.k j)).dig (P.x j) i = (G (P.k j)).bg i := fun i hi => by
    by_contra hne; have := (P.supp j i hne).2; omega
  have hper : ∀ m i, (G (P.k j)).bg (i + (G (P.k j)).L * m) = (G (P.k j)).bg i := by
    intro m; induction m with
    | zero => simp
    | succ m ih => intro i; rw [mul_add, mul_one, ← add_assoc, (G (P.k j)).bg_per, ih]
  have e1 : e (P.a j) = c := by
    simp only [he, hD']
    rw [ite_eq_right (by omega), P.digits_stage j (by omega) (by omega), ite_eq_left (Or.inr rfl),
      hbg _ le_rfl]
    obtain ⟨m, hm⟩ := P.advd j
    have := hper m 0
    rw [zero_add, ← hm] at this
    rw [this]; push_cast; ring
  have e2 : e (P.a j + 1) = 0 := by
    simp only [he, hD']
    rw [ite_eq_right (by omega), P.digits_stage j (by omega) (by omega), ite_eq_right (by omega),
      sub_self]
  have hbd : ∀ i, |e i| ≤ b - 1 := by
    intro i
    have a1 := digit_abs (P.digits_lt h ω) i
    have a2 := digit_abs hD'lt i
    rw [Nat.abs_cast] at a1 a2
    have a3 : (0 : ℝ) ≤ P.digits ω i := by positivity
    have a4 : (0 : ℝ) ≤ D' i := by positivity
    simp only [he]; rw [abs_le]; constructor <;> linarith
  have hdiff : P.point ω - val b (fun i => (D' i : ℝ)) = val b e := by
    rw [point, ← val_sub hb (digit_abs (P.digits_lt h ω)) (digit_abs hD'lt)]
  have hw := abs_val_le hb (e := fun i => e (i + (P.a j + 1))) fun i => hbd _
  set w := val b fun i => e (i + (P.a j + 1)) with hwd
  have hval : val b e = c / (b : ℝ) ^ P.a j + w / (b * (b : ℝ) ^ P.a j) := by
    rw [val_skip hb hbd (P.a j - 1) e0, val_step hb (e := fun i => e (i + (P.a j - 1))) fun i => hbd _,
      show 1 + (P.a j - 1) = P.a j by omega, e1]
    have hs1 : (fun i => e (i + 1 + (P.a j - 1))) = fun i => e (i + P.a j) := by
      funext i; congr 1; omega
    rw [hs1, val_step hb (e := fun i => e (i + P.a j)) fun i => hbd _, show 1 + P.a j = P.a j + 1 by ring,
      e2, zero_add]
    have hs2 : (fun i => e (i + 1 + P.a j)) = fun i => e (i + (P.a j + 1)) := by
      funext i; congr 1; omega
    rw [hs2, ← hwd]
    have : (b : ℝ) ^ P.a j = (b : ℝ) ^ (P.a j - 1) * b := by rw [← pow_succ]; congr 1; omega
    rw [this]; field_simp
  rw [hdiff, hval, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < b * (b : ℝ) ^ P.a j),
    div_div]
  gcongr

theorem point_mem (ω : ℕ → A) : 0 ≤ P.point ω ∧ P.point ω ≤ 1 := val_mem h.two_le (P.digits_lt h ω)

omit h in
theorem point_mem_digitSet (ω : ℕ → A) : P.point ω ∈ digitSet b A :=
  ⟨P.digits ω, P.digits_mem ω, rfl⟩

/-- The algebraic number of stage `j`. -/
def alphaS (ω : ℕ → A) (j : ℕ) : ℝ := (G (P.k j)).alpha (P.x j) (P.t j) (P.startDig ω j)

/-- The primitive minimal polynomial of the algebraic number of stage `j`. -/
def polyS (ω : ℕ → A) (j : ℕ) : Polynomial ℤ := intMinpoly (P.alphaS ω j)

/-- **Distances to the marked algebraic numbers.** -/
theorem dist_alpha (k : ℕ+) : ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ P : Scheme b A c U Λ s R G,
    ∀ j, P.k j = k → x0 ≤ P.x j → ∀ ω : ℕ → A,
    (b : ℝ) ^ (-R k * P.x j + √(P.x j) - κ) ≤ |P.point ω - P.alphaS ω j| ∧
      |P.point ω - P.alphaS ω j| ≤ (b : ℝ) ^ (-R k * P.x j + √(P.x j) + κ) ∧
      |P.point ω - P.alphaS ω j| ≤ (c + 1) / (b : ℝ) ^ P.a j := by
  have hb := h.two_le
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast h.pos
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  obtain ⟨κ1, k1, x1, h1⟩ := (G k).close
  obtain ⟨κ2, k2, h2⟩ := exists_rpow_ge hb1 (c + 1 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_ge ((κ1 + (G k).L + 2) ^ 2)
  refine ⟨κ2 + (G k).L + 2, by positivity, max x1 n, fun P j hj hx ω => ?_⟩
  have hS := P.start h ω j
  have hcl := h1 (P.x j) (P.t j) (P.startDig ω j) (by omega) (by rw [← hj]; exact hS)
  have hps := P.point_sub h ω j
  have han := abs_le.1 (P.anear j)
  have hal : P.alphaS ω j = (G k).alpha (P.x j) (P.t j) (P.startDig ω j) := by
    unfold alphaS; rw [hj]
  rw [← hal] at hcl
  rw [hj] at hps han
  set r' := val b fun i => ((if i ≤ P.t j then P.startDig ω j i else (G k).dig (P.x j) i : ℕ) : ℝ)
  have hsq : κ1 + (G k).L + 2 ≤ √(P.x j) := by
    refine Real.le_sqrt_of_sq_le (hn.trans ?_)
    exact_mod_cast (le_max_right _ _).trans hx
  have hpow : ((b : ℝ) ^ P.a j)⁻¹ = (b : ℝ) ^ (-(P.a j : ℝ)) := by
    rw [Real.rpow_neg hb0.le, Real.rpow_natCast]
  set q := ((b : ℝ) ^ P.a j)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hcl' : |r' - P.alphaS ω j| ≤ q / 4 := by
    calc _ ≤ (b : ℝ) ^ (-(P.a j : ℝ) - 2) := hcl.trans (mono (by linarith))
      _ = q / b ^ 2 := by rw [Real.rpow_sub hb0, ← hpow]; norm_num
      _ ≤ q / 4 := by gcongr; nlinarith
  rw [div_eq_mul_inv, div_eq_mul_inv _ ((b : ℝ) ^ P.a j), ← hq] at hps
  have e : P.point ω - P.alphaS ω j = (P.point ω - r' - c * q) + (r' - P.alphaS ω j) + c * q := by ring
  obtain ⟨a1, a2⟩ := abs_le.1 hps
  obtain ⟨a3, a4⟩ := abs_le.1 hcl'
  have hcq : q ≤ c * q := le_mul_of_one_le_left hq0.le hc1
  have lower : q / 4 ≤ |P.point ω - P.alphaS ω j| := by
    refine le_trans ?_ (le_abs_self _); rw [e]; linarith
  have upper : |P.point ω - P.alphaS ω j| ≤ (c + 1) * q := by
    rw [e, abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, by rw [div_eq_mul_inv]; exact upper⟩
  · calc _ ≤ (b : ℝ) ^ (-(P.a j : ℝ) - 2) := mono (by linarith)
      _ = q / b ^ 2 := by rw [Real.rpow_sub hb0, ← hpow]; norm_num
      _ ≤ q / 4 := by gcongr; nlinarith
      _ ≤ _ := lower
  · calc _ ≤ (c + 1) * q := upper
      _ ≤ (b : ℝ) ^ κ2 * (b : ℝ) ^ (-(P.a j : ℝ)) := by rw [← hpow]; gcongr
      _ = (b : ℝ) ^ (κ2 + -(P.a j : ℝ)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)

theorem polyS_natDegree (k : ℕ+) : ∃ x0 : ℕ, ∀ P : Scheme b A c U Λ s R G, ∀ j, P.k j = k →
    x0 ≤ P.x j → ∀ ω : ℕ → A, (P.polyS ω j).natDegree = k := by
  obtain ⟨κ, -, x0, h2⟩ := (G k).split
  refine ⟨x0, fun P j hj hx ω => ?_⟩
  obtain ⟨Z, D, N, g, hsp⟩ := h2 (P.x j) (P.t j) (P.startDig ω j) hx
    (by rw [← hj]; exact P.start h ω j)
  have hal : P.alphaS ω j = (G k).alpha (P.x j) (P.t j) (P.startDig ω j) := by
    unfold alphaS; rw [hj]
  rw [← hal] at hsp
  exact hsp.deg

/-- **The marked approximations.** -/
theorem marked (k : ℕ+) {V Δ : ℝ} (hR : R k = Λ k * (V + 1)) (hs : ((k : ℕ) - 1 : ℝ) * s k = Λ k * Δ)
    (hsR : s k < R k) : ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ P : Scheme b A c U Λ s R G,
      ∀ j, P.k j = k → x0 ≤ P.x j → ∀ ω : ℕ → A, Marked b k (Λ k) V Δ κ (P.point ω) (P.x j)
        (P.alphaS ω j) (P.polyS ω j) := by
  have hb := h.two_le
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hk0 : (k : ℕ) ≠ 0 := k.ne_zero
  obtain ⟨κ1, k1, x1, h1⟩ := dist_alpha (G := G) h k
  obtain ⟨κ2, k2, x2, h2⟩ := (G k).split
  obtain ⟨κ3, k3, h3⟩ := Split.height_bounds hb1 hk0 κ2
  obtain ⟨κ4, k4, h4⟩ := Split.value_bounds hb1 hk0 κ2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_sqrt (ε := R k - s k) (by linarith) (κ1 + κ2 + 1)))
  refine ⟨κ1 + κ3 + κ4, by positivity, max x1 (max x2 n), fun P j hj hx ω => ?_⟩
  obtain ⟨d1, d2, -⟩ := h1 P j hj (by omega) ω
  obtain ⟨Z, D, N, g, hsp⟩ := h2 (P.x j) (P.t j) (P.startDig ω j) (by omega)
    (by rw [← hj]; exact P.start h ω j)
  have hal : P.alphaS ω j = (G k).alpha (P.x j) (P.t j) (P.startDig ω j) := by
    unfold alphaS; rw [hj]
  rw [← hal] at hsp
  obtain ⟨b1, b2⟩ := h3 hsp
  have hnx := hn (P.x j) (by omega)
  have hhalf : |P.point ω - P.alphaS ω j| ≤ (b : ℝ) ^ (-s k * P.x j - κ2) / 2 := by
    calc _ ≤ (b : ℝ) ^ (-s k * P.x j - κ2 - 1) := d2.trans (mono (by linarith))
      _ = (b : ℝ) ^ (-s k * P.x j - κ2) / b := by rw [Real.rpow_sub hb0, Real.rpow_one]
      _ ≤ _ := by gcongr
  obtain ⟨v1, v2⟩ := h4 hsp _ hhalf
  rw [hs] at v1 v2
  exact {
    irr := hsp.irr
    deg := hsp.deg
    root := hsp.root
    height_ge := (mono (by linarith)).trans b1
    height_le := b2.trans (mono (by linarith))
    dist_ge := by
      rw [← hR]
      refine (mono ?_).trans d1
      have := Real.sqrt_nonneg (P.x j : ℝ)
      linarith
    dist_le := by rw [← hR]; exact d2.trans (mono (by linarith))
    val_ge := le_trans (by gcongr; exacts [hb1.le, by linarith]) v1
    val_le := v2.trans (by gcongr; exacts [hb1.le, by linarith])
    other := fun γ hγ hne => by
      have g1 := hsp.other_root hb1 hγ hne
      have g2 := abs_sub_le γ (P.point ω) (P.alphaS ω j)
      rw [abs_sub_comm γ (P.point ω)] at g2
      linarith }

end Scheme

end

end CantorMahlerKoksma
