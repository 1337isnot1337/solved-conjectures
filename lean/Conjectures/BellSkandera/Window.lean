import Conjectures.BellSkandera.Approx
import Conjectures.BellSkandera.LinearBound

/-!
# Bell–Skandera: cells for the ratio of consecutive normalized coefficients

`Window p k m n B q` collects what is used about two consecutive coefficients `m = a_p`,
`n = a_{p+1}` of a polynomial of degree `p + k`: `B = m / C(p + k, p)`, the ratio `q` of the
normalized coefficients, and three lower bounds for `B` in terms of `q`.

For `q` in a cell `[z, u]` the inequality `minShadow (p + 1) n ≤ m` follows either from the
discrete approximation (`Window.approx_cell`, checked by `cellChk`) or from a linear shadow bound
(`Window.linear_cell`, checked by `linChk`). A successful `cellChk` propagates to larger `p` and
`k` (`cellChk_sound`), which leaves only finitely many pairs `(p, k)` to check.
-/

namespace BellSkandera

open Finset

/-- Data of two consecutive coefficients `m = a_p`, `n = a_{p+1}` in degree `p + k`. -/
structure Window (p k m n : ℕ) (B q : ℝ) : Prop where
  hm : (m : ℝ) = B * (p + k).choose p
  hn : (p + 1 : ℝ) * n = k * q * m
  hB : 0 < B
  hq : 0 < q
  h1 : q ^ p ≤ B
  h2 : 87 / 50 * q ^ p ≤ B * q
  h3 : (1159 / 500 : ℝ) ^ (p + k) * q ^ p ≤ B * (1 + q) ^ (p + k)

/-- `β` is an admissible factor for ratios up to `u` in degree `d`. -/
def Adm (d : ℕ) (u β : ℝ) : Prop :=
  0 ≤ β ∧ (β * u ≤ 87 / 50 ∨ β * (1 + u) ^ d ≤ (1159 / 500 : ℝ) ^ d)

lemma Window.low {p k m n : ℕ} {B q u β : ℝ} (w : Window p k m n B q) (hu : q ≤ u)
    (hβ : Adm (p + k) u β) : β * q ^ p ≤ B := by
  obtain ⟨h0, h | h⟩ := hβ
  · refine le_of_mul_le_mul_right ?_ w.hq
    refine le_trans ?_ w.h2
    calc β * q ^ p * q = β * q * q ^ p := by ring
      _ ≤ 87 / 50 * q ^ p := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hu h0).trans h) (pow_nonneg w.hq.le _)
  · have hq1 : 0 < (1 + q) ^ (p + k) := pow_pos (by linarith [w.hq]) _
    refine le_of_mul_le_mul_right ?_ hq1
    refine le_trans ?_ w.h3
    have h5 : (1 + q) ^ (p + k) ≤ (1 + u) ^ (p + k) :=
      pow_le_pow_left₀ (by linarith [w.hq]) (by linarith) _
    calc β * q ^ p * (1 + q) ^ (p + k) = β * (1 + q) ^ (p + k) * q ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h5 h0).trans h) (pow_nonneg w.hq.le _)

/-! ### The discrete approximation on a cell -/

/-- One factor of `C(p + l + k z, p) / (z ^ p C(p + k, p))`. -/
noncomputable def fac (k : ℕ) (l z : ℝ) (i : ℕ) : ℝ := (k * z + l + (i + 1)) / (z * (k + (i + 1)))

lemma fac_nonneg {k i : ℕ} {l z : ℝ} (hl : 0 ≤ l) (hz : 0 < z) : 0 ≤ fac k l z i := by
  unfold fac; positivity

lemma rb_add (x : ℝ) (p : ℕ) : rb (p + x) p = ∏ i ∈ range p, (x + (i + 1)) / (i + 1) := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    have h := rb_shift (p + x) p
    have hp : (0 : ℝ) < p + 1 := by positivity
    rw [prod_range_succ, ← ih, show ((p + 1 : ℕ) : ℝ) + x = p + x + 1 by push_cast; ring,
      mul_div_assoc', eq_div_iff hp.ne', h]
    ring

lemma Window.approx {p k m n : ℕ} {B q l : ℝ} (w : Window p k m n B q) (hp : 1 ≤ p)
    (ha : Approx p l) (hl : 0 ≤ l) (h : (∏ i ∈ range p, fac k l q i) * q ^ p ≤ B) :
    minShadow (p + 1) n ≤ m := by
  have hq := w.hq
  refine ha.minShadow_le hp hl (y := p + (k * q + l)) (by have : 0 ≤ k * q := by positivity
                                                          linarith) ?_ ?_
  · rw [w.hm, ← rb_nat, Nat.cast_add, rb_add, rb_add]
    have : ∏ i ∈ range p, (k * q + l + ((i : ℝ) + 1)) / (i + 1) =
        (∏ i ∈ range p, fac k l q i) * q ^ p * ∏ i ∈ range p, ((k : ℝ) + (i + 1)) / (i + 1) := by
      rw [show q ^ p = ∏ i ∈ range p, q by simp, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      unfold fac; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h (prod_nonneg fun i _ => by positivity)
  · rw [w.hn]; exact le_of_eq (by ring)

lemma fac_anti {k i : ℕ} {l z q : ℝ} (hl : 0 ≤ l) (hz : 0 < z) (hzq : z ≤ q) :
    fac k l q i ≤ fac k l z i := by
  have hq : 0 < q := hz.trans_le hzq
  unfold fac
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (l + (i + 1)) * (k + (i + 1)) * z ≤ (l + (i + 1)) * (k + (i + 1)) * q :=
    mul_le_mul_of_nonneg_left hzq (by positivity)
  linarith

lemma Window.approx_cell {p k m n : ℕ} {B q l z u β : ℝ} (w : Window p k m n B q) (hp : 1 ≤ p)
    (ha : Approx p l) (hl : 0 ≤ l) (hz : 0 < z) (hzq : z ≤ q) (hqu : q ≤ u)
    (hβ : Adm (p + k) u β) (h : ∏ i ∈ range p, fac k l z i ≤ β) :
    minShadow (p + 1) n ≤ m := by
  refine w.approx hp ha hl (le_trans ?_ (w.low hqu hβ))
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h) (pow_nonneg w.hq.le _)
  exact prod_le_prod₀ (fun i _ => fac_nonneg hl w.hq) fun i _ => fac_anti hl hz hzq

/-! ### The checker for the discrete approximation

Cell endpoints are `zn / 1000`, `un / 1000`, and the loss is `L / 4`. -/

/-- Numerator of a factor. -/
def nm (L k zn i : ℕ) : ℕ := 4 * k * zn + 1000 * L + 4000 * (i + 1)
/-- Denominator of a factor. -/
def dn (k zn i : ℕ) : ℕ := 4 * zn * (k + (i + 1))

/-- Product of the numerators; with `pl` the factors less than `1` are replaced by `1`. -/
def nProd (pl : Bool) (L k zn : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => nProd pl L k zn p * bif pl then max (nm L k zn p) (dn k zn p) else nm L k zn p

/-- Product of the denominators. -/
def dProd (k zn : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => dProd k zn p * dn k zn p

/-- The check for one cell. With `ray` the check also covers all larger ranks, and with `pl` all
larger `k`. -/
def cellChk (pl ray : Bool) (L k p : ℕ) (c : ℕ × ℕ) : Bool :=
  decide (0 < c.1) &&
  ((Nat.ble (nProd pl L k c.1 p * c.2) (dProd k c.1 p * 1740) &&
      (!ray || (Nat.ble 1000 c.1 && Nat.ble (nm L k c.1 p) (dn k c.1 p)))) ||
    (Nat.ble (1000 + c.2) 2318 &&
      Nat.ble (nProd pl L k c.1 p * (1000 + c.2) ^ (p + k)) (dProd k c.1 p * 2318 ^ (p + k)) &&
      (!ray || (Nat.ble ((1000 + c.2) * 1000) (2318 * c.1) &&
        Nat.ble (nm L k c.1 p * (1000 + c.2)) (2318 * dn k c.1 p)))))

lemma fac_eq (L k zn i : ℕ) (hz : 0 < zn) :
    fac k (L / 4) (zn / 1000) i = (nm L k zn i : ℝ) / dn k zn i := by
  have : (0 : ℝ) < zn := by exact_mod_cast hz
  unfold fac nm dn; push_cast; field_simp; ring

/-- The factor used in the check. -/
noncomputable def gfac (pl : Bool) (L k zn i : ℕ) : ℝ :=
  bif pl then max 1 (fac k (L / 4) (zn / 1000) i) else fac k (L / 4) (zn / 1000) i

lemma dn_pos {k zn i : ℕ} (hz : 0 < zn) : 0 < dn k zn i := by unfold dn; positivity

lemma dProd_pos {k zn : ℕ} (hz : 0 < zn) (p : ℕ) : 0 < dProd k zn p := by
  induction p with
  | zero => exact one_pos
  | succ p ih => exact Nat.mul_pos ih (dn_pos hz)

lemma prod_gfac (pl : Bool) (L k zn : ℕ) (hz : 0 < zn) (p : ℕ) :
    ∏ i ∈ range p, gfac pl L k zn i = (nProd pl L k zn p : ℝ) / dProd k zn p := by
  induction p with
  | zero => simp [nProd, dProd]
  | succ p ih =>
    have hd : (0 : ℝ) < dn k zn p := by exact_mod_cast dn_pos hz
    rw [prod_range_succ, ih, nProd, dProd, gfac, fac_eq _ _ _ _ hz]
    cases pl
    · simp only [Bool.cond_false]; push_cast; rw [div_mul_div_comm]
    · simp only [Bool.cond_true]; push_cast
      rw [← div_mul_div_comm, ← max_div_div_right hd.le, div_self hd.ne', max_comm]

lemma gfac_nonneg (pl : Bool) (L k zn i : ℕ) (hz : 0 < zn) : 0 ≤ gfac pl L k zn i := by
  have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
  have h : 0 ≤ fac k (L / 4) (zn / 1000) i := fac_nonneg (by positivity) (by positivity)
  cases pl
  · exact h
  · exact le_max_of_le_right h

lemma fac_le_gfac {pl : Bool} {L k k0 zn i : ℕ} (hz : 0 < zn)
    (hk : k = k0 ∨ pl = true ∧ k0 ≤ k) :
    fac k (L / 4) (zn / 1000) i ≤ gfac pl L k0 zn i := by
  rcases hk with rfl | ⟨rfl, hk⟩
  · cases pl
    · exact le_rfl
    · exact le_max_right _ _
  have hz' : (0 : ℝ) < zn / 1000 := by
    have : (0 : ℝ) < zn := by exact_mod_cast hz
    positivity
  have hk' : (k0 : ℝ) ≤ k := by exact_mod_cast hk
  change _ ≤ max 1 _
  set z : ℝ := zn / 1000
  set l : ℝ := (L : ℝ) / 4
  by_cases h : fac k l z i ≤ 1
  · exact le_max_of_le_left h
  · refine le_max_of_le_right ?_
    push Not at h
    unfold fac at h ⊢
    rw [lt_div_iff₀ (by positivity), one_mul] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 0 ≤ (k - k0) * z * ((l + (i + 1)) - z * (i + 1)) :=
      mul_nonneg (mul_nonneg (by linarith) hz'.le) (by linarith)
    linarith

/-- Soundness of the check, including its propagation to larger ranks and larger `k`. -/
theorem cellChk_sound {pl ray : Bool} {L k0 p0 k p : ℕ} {c : ℕ × ℕ}
    (h : cellChk pl ray L k0 p0 c = true) (hp : p = p0 ∨ ray = true ∧ p0 ≤ p)
    (hk : k = k0 ∨ pl = true ∧ k0 ≤ k) :
    0 < c.1 ∧ ∃ β, Adm (p + k) (c.2 / 1000) β ∧
      ∏ i ∈ range p, fac k (L / 4) (c.1 / 1000) i ≤ β := by
  obtain ⟨zn, un⟩ := c
  simp only [cellChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Bool.not_eq_true'] at h
  obtain ⟨hz, h⟩ := h
  refine ⟨hz, ?_⟩
  have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
  have hD : (0 : ℝ) < dProd k0 zn p0 := by exact_mod_cast dProd_pos hz p0
  have hkk : k0 ≤ k := by rcases hk with rfl | ⟨-, h⟩ <;> omega
  have hpp : p0 ≤ p := by rcases hp with rfl | ⟨-, h⟩ <;> omega
  -- a general propagation principle
  have main : ∀ γ : ℝ, 1 ≤ γ → (ray = true → ∀ i, p0 ≤ i → gfac pl L k0 zn i ≤ γ) →
      ∏ i ∈ range p, fac k (L / 4) (zn / 1000) i ≤
        (nProd pl L k0 zn p0 : ℝ) / dProd k0 zn p0 * γ ^ (p - p0) := by
    intro γ hγ hstep
    have h1 : ∏ i ∈ range p, fac k (L / 4) (zn / 1000) i ≤ ∏ i ∈ range p, gfac pl L k0 zn i :=
      prod_le_prod₀ (fun i _ => fac_nonneg (by positivity) (by positivity))
        fun i _ => fac_le_gfac hz hk
    refine h1.trans ?_
    rcases hp with rfl | ⟨hray, hp0⟩
    · rw [prod_gfac _ _ _ _ hz, Nat.sub_self, pow_zero, mul_one]
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hp0
      rw [Nat.add_sub_cancel_left, prod_range_add, prod_gfac _ _ _ _ hz]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∏ x ∈ range e, gfac pl L k0 zn (p0 + x) ≤ ∏ _x ∈ range e, γ :=
            prod_le_prod₀ (fun i _ => gfac_nonneg _ _ _ _ _ hz)
              fun i _ => hstep hray _ (Nat.le_add_right _ _)
        _ = γ ^ e := by simp
  have gle : ∀ γ : ℝ, 1 ≤ γ → ∀ i, fac k0 (L / 4) (zn / 1000) i ≤ γ → gfac pl L k0 zn i ≤ γ := by
    intro γ hγ i hi
    cases pl
    · exact hi
    · exact max_le hγ hi
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · refine ⟨(nProd pl L k0 zn p0 : ℝ) / dProd k0 zn p0, ⟨by positivity, Or.inl ?_⟩, ?_⟩
    · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (nProd pl L k0 zn p0 : ℝ) * un ≤ dProd k0 zn p0 * 1740 := by exact_mod_cast h1
      linarith
    · have := main 1 le_rfl (fun hr i hi => gle 1 le_rfl i ?_)
      · simpa using this
      rcases h2 with h2 | ⟨h2, h3⟩
      · rw [hr] at h2; exact absurd h2 (by decide)
      rw [fac_eq _ _ _ _ hz, div_le_one (by exact_mod_cast dn_pos hz)]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
      have : nm L k0 zn (p0 + e) ≤ dn k0 zn (p0 + e) := by
        have h4 := Nat.mul_le_mul_right (4 * e) h2
        calc nm L k0 zn (p0 + e) = nm L k0 zn p0 + 1000 * (4 * e) := by unfold nm; ring
          _ ≤ dn k0 zn p0 + zn * (4 * e) := Nat.add_le_add h3 h4
          _ = _ := by unfold dn; ring
      exact_mod_cast this
  · set γ : ℝ := 2318 / (1000 + un) with hγdef
    have hun : (0 : ℝ) < 1000 + un := by positivity
    have hγ1 : 1 ≤ γ := by
      rw [hγdef, one_le_div hun]; exact_mod_cast h1
    refine ⟨γ ^ (p + k), ⟨by positivity, Or.inr ?_⟩, ?_⟩
    · rw [← mul_pow]
      refine le_of_eq ?_
      congr 1; rw [hγdef]; field_simp; norm_num
    · refine (main γ hγ1 (fun hr i hi => gle γ hγ1 i ?_)).trans ?_
      · rcases h3 with h3 | ⟨h3, h4⟩
        · rw [hr] at h3; exact absurd h3 (by decide)
        rw [fac_eq _ _ _ _ hz, hγdef, div_le_div_iff₀ (by exact_mod_cast dn_pos hz) hun]
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
        have : nm L k0 zn (p0 + e) * (1000 + un) ≤ 2318 * dn k0 zn (p0 + e) := by
          have h5 := Nat.mul_le_mul_right (4 * e) h3
          calc nm L k0 zn (p0 + e) * (1000 + un)
              = nm L k0 zn p0 * (1000 + un) + (1000 + un) * 1000 * (4 * e) := by unfold nm; ring
            _ ≤ 2318 * dn k0 zn p0 + 2318 * zn * (4 * e) := Nat.add_le_add h4 h5
            _ = _ := by unfold dn; ring
        exact_mod_cast this
      · have h5 : (nProd pl L k0 zn p0 : ℝ) / dProd k0 zn p0 ≤ γ ^ (p0 + k0) := by
          rw [hγdef, div_pow, div_le_div_iff₀ hD (by positivity)]
          have : (nProd pl L k0 zn p0 : ℝ) * (1000 + un) ^ (p0 + k0) ≤
            dProd k0 zn p0 * 2318 ^ (p0 + k0) := by exact_mod_cast h2
          linarith
        calc _ ≤ γ ^ (p0 + k0) * γ ^ (p - p0) := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = γ ^ (p0 + k0 + (p - p0)) := by rw [← pow_add]
          _ ≤ _ := pow_le_pow_right₀ hγ1 (by omega)

/-! ### The linear bound on a cell -/

lemma weighted_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (p + 1) * y * x ^ p ≤ p * x ^ (p + 1) + y ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hy
    have h2 : 0 ≤ (p + 1) * x ^ p * (x - y) ^ 2 := by positivity
    push_cast
    calc ((p : ℝ) + 1 + 1) * y * x ^ (p + 1)
        = y * ((p + 1) * y * x ^ p) - (p + 1) * x ^ p * (x - y) ^ 2
          - p * x ^ (p + 1) * y + (p + 1) * x ^ (p + 2) := by ring
      _ ≤ y * (p * x ^ (p + 1) + y ^ (p + 1)) - 0 - p * x ^ (p + 1) * y
          + (p + 1) * x ^ (p + 2) := by linarith
      _ = _ := by ring

/-- `x ^ p (E - F x)` is at least the smaller of its endpoint values. -/
lemma unimodal {E F z q u W : ℝ} {p : ℕ} (hp : 1 ≤ p) (hF : 0 ≤ F) (hz : 0 ≤ z) (hzq : z ≤ q)
    (hqu : q ≤ u) (h1 : W ≤ z ^ p * (E - F * z)) (h2 : W ≤ u ^ p * (E - F * u)) :
    W ≤ q ^ p * (E - F * q) := by
  have hq : 0 ≤ q := hz.trans hzq
  have hu : 0 ≤ u := hq.trans hqu
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rcases le_total (F * (p + 1) * q) (p * E) with h | h
  · refine h1.trans ?_
    have a1 := weighted_pow hz hq p
    have a2 : 0 ≤ (p * E - F * (p + 1) * q) * (q ^ p - z ^ p) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (pow_le_pow_left₀ hz hzq p))
    have a3 := mul_le_mul_of_nonneg_left a1 hF
    refine le_of_mul_le_mul_left ?_ hp'
    have e1 : (p : ℝ) * (q ^ p * (E - F * q)) - p * (z ^ p * (E - F * z)) =
      (p * E - F * (p + 1) * q) * (q ^ p - z ^ p) +
        (F * (p * z ^ (p + 1) + q ^ (p + 1)) - F * ((p + 1) * q * z ^ p)) := by ring
    linarith
  · refine h2.trans ?_
    have a1 := weighted_pow hu hq p
    have a2 : 0 ≤ (F * (p + 1) * q - p * E) * (u ^ p - q ^ p) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (pow_le_pow_left₀ hq hqu p))
    have a3 := mul_le_mul_of_nonneg_left a1 hF
    refine le_of_mul_le_mul_left ?_ hp'
    have e1 : (p : ℝ) * (q ^ p * (E - F * q)) - p * (u ^ p * (E - F * u)) =
      (F * (p + 1) * q - p * E) * (u ^ p - q ^ p) +
        (F * (p * u ^ (p + 1) + q ^ (p + 1)) - F * ((p + 1) * q * u ^ p)) := by ring
    linarith

lemma Window.linear_cell {p k m n a b P : ℕ} {B q z u β : ℝ} (w : Window p k m n B q)
    (hp : 1 ≤ p) (hb : 0 < b) (hP : ∀ n, b * minShadow (p + 1) n ≤ a * n + P)
    (hz : 0 ≤ z) (hzq : z ≤ q) (hqu : q ≤ u) (hβ : Adm (p + k) u β)
    (h0 : (a * k : ℝ) * u ≤ b * (p + 1))
    (h1 : (P * (p + 1) : ℝ) ≤ β * (p + k).choose p * (z ^ p * (b * (p + 1) - a * k * z)))
    (h2 : (P * (p + 1) : ℝ) ≤ β * (p + k).choose p * (u ^ p * (b * (p + 1) - a * k * u))) :
    minShadow (p + 1) n ≤ m := by
  set U : ℝ := (((p + k).choose p : ℕ) : ℝ)
  have hU : 0 ≤ U := by positivity
  have hβU : 0 ≤ β * U := mul_nonneg hβ.1 hU
  have hx : ∀ x : ℝ, β * U * (x ^ p * (b * (p + 1) - a * k * x)) =
      x ^ p * (β * U * (b * (p + 1)) - β * U * (a * k) * x) := by intro x; ring
  rw [hx] at h1 h2
  have h3 := unimodal hp (by positivity : 0 ≤ β * U * (a * k)) hz hzq hqu h1 h2
  have hlow := w.low hqu hβ
  have hpos : 0 ≤ (b * (p + 1) - a * k * q : ℝ) := by
    have := mul_le_mul_of_nonneg_left hqu (by positivity : (0 : ℝ) ≤ a * k)
    linarith
  have h4 : (P * (p + 1) : ℝ) ≤ m * (b * (p + 1) - a * k * q) := by
    refine h3.trans ?_
    calc _ = (β * q ^ p) * U * (b * (p + 1) - a * k * q) := by ring
      _ ≤ B * U * (b * (p + 1) - a * k * q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hU) hpos
      _ = _ := by rw [← w.hm]
  have h5 : ((b * minShadow (p + 1) n : ℕ) : ℝ) ≤ ((a * n + P : ℕ) : ℝ) := by
    exact_mod_cast hP n
  push_cast at h5
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have h6 : (b : ℝ) * (p + 1) * minShadow (p + 1) n ≤ b * (p + 1) * m := by
    have h7 := mul_le_mul_of_nonneg_right h5 hp1.le
    have h8 : (a : ℝ) * ((p + 1) * n) = a * (k * q * m) := by rw [w.hn]
    linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact_mod_cast le_of_mul_le_mul_left h6 (by positivity)

/-- The check of the linear bound on a cell, for `U = C(p + k, p)` and the constant `P`. -/
def linChk (p k U a b P : ℕ) (c : ℕ × ℕ) : Bool :=
  Nat.ble (a * k * c.2) (b * (p + 1) * 1000) &&
  ((Nat.ble (P * (p + 1) * (c.2 * 1000 ^ (p + 1)))
        (1740 * U * (c.1 ^ p * (b * (p + 1) * 1000 - a * k * c.1))) &&
      Nat.ble (P * (p + 1) * (c.2 * 1000 ^ (p + 1)))
        (1740 * U * (c.2 ^ p * (b * (p + 1) * 1000 - a * k * c.2)))) ||
    (Nat.ble (P * (p + 1) * ((1000 + c.2) ^ (p + k) * 1000 ^ (p + 1)))
        (2318 ^ (p + k) * U * (c.1 ^ p * (b * (p + 1) * 1000 - a * k * c.1))) &&
      Nat.ble (P * (p + 1) * ((1000 + c.2) ^ (p + k) * 1000 ^ (p + 1)))
        (2318 ^ (p + k) * U * (c.2 ^ p * (b * (p + 1) * 1000 - a * k * c.2)))))

lemma linChk_sound {p k m n a b P : ℕ} {c : ℕ × ℕ} {B q : ℝ} (w : Window p k m n B q)
    (hp : 1 ≤ p) (hb : 0 < b) (hP : ∀ n, b * minShadow (p + 1) n ≤ a * n + P)
    (hc : 0 < c.1) (hzq : (c.1 / 1000 : ℝ) ≤ q) (hqu : q ≤ c.2 / 1000)
    (h : linChk p k ((p + k).choose p) a b P c = true) : minShadow (p + 1) n ≤ m := by
  obtain ⟨zn, un⟩ := c
  simp only [linChk, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h⟩ := h
  have hzu : (zn : ℝ) ≤ un := by
    have := hzq.trans hqu
    rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
  have hzu' : zn ≤ un := by exact_mod_cast hzu
  have hun : 0 < un := lt_of_lt_of_le hc hzu'
  have hun' : (0 : ℝ) < un := by exact_mod_cast hun
  have h0z : a * k * zn ≤ b * (p + 1) * 1000 := (Nat.mul_le_mul_left _ hzu').trans h0
  have h0' : (a * k : ℝ) * un ≤ b * (p + 1) * 1000 := by exact_mod_cast h0
  set U := (p + k).choose p
  -- translation of one comparison
  have tr : ∀ N D x : ℕ, 0 < D → a * k * x ≤ b * (p + 1) * 1000 →
      P * (p + 1) * (D * 1000 ^ (p + 1)) ≤ N * U * (x ^ p * (b * (p + 1) * 1000 - a * k * x)) →
      (P * (p + 1) : ℝ) ≤ (N / D : ℝ) * U *
        ((x / 1000 : ℝ) ^ p * (b * (p + 1) - a * k * (x / 1000))) := by
    intro N D x hD hx hle
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h1 : ((P * (p + 1) * (D * 1000 ^ (p + 1)) : ℕ) : ℝ) ≤
        ((N * U * (x ^ p * (b * (p + 1) * 1000 - a * k * x)) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast [Nat.cast_sub hx] at h1
    have hpos : (0 : ℝ) < D * 1000 ^ (p + 1) := by positivity
    refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hpos
    rw [div_pow, pow_succ]; field_simp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have t1 := tr 1740 un zn hun h0z h1
    have t2 := tr 1740 un un hun h0 h2
    refine w.linear_cell hp hb hP (by positivity) hzq hqu (β := 1740 / un) ⟨by positivity, Or.inl ?_⟩
      (by linarith) (by exact_mod_cast t1) (by exact_mod_cast t2)
    rw [div_mul_div_comm, mul_comm, mul_div_mul_left _ _ hun'.ne']; norm_num
  · have t1 := tr (2318 ^ (p + k)) ((1000 + un) ^ (p + k)) zn (by positivity) h0z h1
    have t2 := tr (2318 ^ (p + k)) ((1000 + un) ^ (p + k)) un (by positivity) h0 h2
    push_cast at t1 t2
    refine w.linear_cell hp hb hP (by positivity) hzq hqu
      (β := 2318 ^ (p + k) / (1000 + un) ^ (p + k)) ⟨by positivity, Or.inr (le_of_eq ?_)⟩
      (by linarith) t1 t2
    rw [← div_pow, ← mul_pow]; congr 1; field_simp; norm_num

end BellSkandera
