import Conjectures.LetacUnfairDice.Common
import Conjectures.LetacUnfairDice.Mahler

/-!
# The case `a + b = 1`: return paths
-/

namespace LetacUnfairDice

open Finset Polynomial

set_option linter.unusedSectionVars false

/-- The weights along a return path: `w₀ = 1`, `w_{n+1} = 1 - a w_n`. -/
noncomputable def wseq (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 - a * wseq a n

lemma wseq_closed (a : ℝ) (n : ℕ) : wseq a n * (1 + a) = 1 - (-a) ^ (n + 1) := by
  induction n with
  | zero => simp [wseq]
  | succ n ih =>
    simp only [wseq]
    rw [pow_succ]
    linear_combination (-a) * ih

lemma wseq_inj (a : ℝ) (ha : 0 < a) (ha1 : a < 1) {m n : ℕ} (h : wseq a m = wseq a n) :
    m = n := by
  have h1 := wseq_closed a m; have h2 := wseq_closed a n
  rw [h] at h1
  have h3 : (-a) ^ (m + 1) = (-a) ^ (n + 1) := by linarith
  have h4 : a ^ (m + 1) = a ^ (n + 1) := by
    have := congrArg abs h3
    simpa [abs_pow, abs_of_pos ha] using this
  have := pow_right_injective₀ ha (ne_of_lt ha1) h4
  omega

lemma algA (a b M : ℝ) (hab : a + b = 1) (hM : M = 1 - a * b) (ha : 0 < a) (hb : 0 < b)
    (h : 1 - b * M < M ^ 2) : M ^ 2 < b := by
  have hb' : b = 1 - a := by linarith
  subst hb'; subst hM
  have e1 : 1 - (1 - a) * (1 - a * (1 - a)) - (1 - a * (1 - a)) ^ 2
      = (1 - a) * (a - (1 - a) * (1 - a * (1 - a))) := by ring
  have e2 : (1 - a) - (1 - a * (1 - a)) ^ 2 = a * ((1 - a) * (1 - a * (1 - a)) - a) := by ring
  have h1 : a - (1 - a) * (1 - a * (1 - a)) < 0 := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

lemma alg_collision (b M r s w c : ℝ) (hb : 0 < b) (hs : 0 < s) (hc : 0 < c) (_hw0 : 0 < w)
    (hcol : w = r + s - 2 * b * r * s) (hwc : w * c = 1 - r * b) (hr : r ≤ M) (hwM : w ≤ M)
    (hcM : c ≤ M) (hcon : M ^ 2 ≤ 1 - b * M) : b * M = 1 / 2 := by
  have hM0 : 0 < M := lt_of_lt_of_le hc hcM
  have h1 : w * c ≤ M * M := mul_le_mul hwM hcM hc.le hM0.le
  have h2 : r * b ≤ M * b := mul_le_mul_of_nonneg_right hr hb.le
  have hrM : r = M := by
    by_contra hne
    have : r < M := lt_of_le_of_ne hr hne
    have : r * b < M * b := mul_lt_mul_of_pos_right this hb
    nlinarith
  have hwM' : w = M := by
    by_contra hne
    have : w < M := lt_of_le_of_ne hwM hne
    have : w * c < M * c := mul_lt_mul_of_pos_right this hc
    have : M * c ≤ M * M := mul_le_mul_of_nonneg_left hcM hM0.le
    nlinarith
  have : s * (1 - 2 * b * M) = 0 := by rw [hrM, hwM'] at hcol; linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

namespace Setup

variable (W : Setup)

section CaseA

variable (hF : W.HasFrac) (hle : W.amin ≤ W.bmin) (hone : W.amin + W.bmin = 1)
include hF hle hone

lemma caseA_first : W.a W.dS = W.amin ∧ W.b W.dT = W.bmin := by
  obtain ⟨hS, hT, hsum, -, -⟩ := W.first_frac hF
  have := W.amin_le hS; have := W.bmin_le hT
  constructor <;> linarith

/-- Claim (3): `1 - bM < M²`. -/
lemma claim3 : 1 - W.bmin * W.M < W.M ^ 2 := by
  obtain ⟨hS, hT, -, -, hbT⟩ := W.first_frac hF
  obtain ⟨-, hdT⟩ := W.caseA_first hF hle hone
  obtain ⟨-, ha2, hb1, -⟩ := W.basic_ineq hF hle
  have hb2 : 1 / 2 < W.bmin := by linarith
  have hb0 := W.bmin_pos
  set ψ : ℤ → ℤ := fun i => (W.pt (i, W.dT)).1
  have hmaps : Set.MapsTo ψ W.S (W.S.erase (W.S.max' W.hS)) := by
    intro i hi
    rw [mem_coe] at hi ⊢
    rcases e : W.pt (i, W.dT) with ⟨p, h⟩
    obtain ⟨hp, -, -, -, -, -⟩ := W.pt_row hi hT (W.lt_one_of_ne' hi hT hbT) e
    simp only [ψ, e]
    exact mem_erase.mpr ⟨W.omit_col hF hi e, hp⟩
  have hcard : (W.S.erase (W.S.max' W.hS)).card < W.S.card :=
    card_erase_lt_of_mem (W.S.max'_mem W.hS)
  obtain ⟨i1, hi1, i2, hi2, hne, hψ⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases e1 : W.pt (i1, W.dT) with ⟨p, h1⟩
  rcases e2 : W.pt (i2, W.dT) with ⟨p', h2⟩
  have hpp : p = p' := by simp only [ψ, e1, e2] at hψ; exact hψ
  subst hpp
  obtain ⟨hp, hh1, -, hw1, -, -⟩ := W.pt_row hi1 hT (W.lt_one_of_ne' hi1 hT hbT) e1
  obtain ⟨-, hh2, -, hw2, -, -⟩ := W.pt_row hi2 hT (W.lt_one_of_ne' hi2 hT hbT) e2
  obtain ⟨-, -, hcross, hform, ha12, hb12⟩ := W.collision_col hT hbT hi1 hi2 hne e1 e2
  rw [hdT] at hform hw1 hw2
  have r1 := W.ha1 i1 hi1; have r2 := W.ha1 i2 hi2
  have r10 := W.ha0 i1 hi1; have r20 := W.ha0 i2 hi2
  have hap0 := W.ha0 p hp
  have hwlt : W.a p < 1 := by
    rw [hform]; nlinarith [mul_pos r10 r20, mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr r2)]
  have hwM := W.frac_a_le_M hF hle hp hwlt
  by_contra hcon
  push Not at hcon
  have hbM : W.bmin * W.M ≠ 1 / 2 := by
    apply ne_half_of_integral
    unfold M
    exact W.int_bmin.mul (isIntegral_one.sub (W.int_amin.mul W.int_bmin))
  -- a fractional input whose partner is fractional
  have key : (W.a i1 < 1 ∧ W.b h1 < 1) ∨ (W.a i2 < 1 ∧ W.b h2 < 1) := by
    have hb1' := W.hb1 h1 hh1; have hb2' := W.hb1 h2 hh2
    have hb10 := W.hb0 h1 hh1; have hb20 := W.hb0 h2 hh2
    rcases lt_or_eq_of_le r1 with h1lt | h1eq
    · rcases lt_or_eq_of_le r2 with h2lt | h2eq
      · rcases lt_or_eq_of_le hb1' with c1 | c1
        · exact Or.inl ⟨h1lt, c1⟩
        · rcases lt_or_eq_of_le hb2' with c2 | c2
          · exact Or.inr ⟨h2lt, c2⟩
          · exact absurd (c1.trans c2.symm) hb12
      · -- i2 is a unit, so the partner of i1 is fractional
        left; refine ⟨h1lt, ?_⟩
        rcases lt_or_eq_of_le hb1' with c1 | c1
        · exact c1
        · rw [h2eq, c1] at hcross; nlinarith [mul_pos r10 hb20]
    · right
      have h2lt : W.a i2 < 1 := lt_of_le_of_ne r2 (by rw [← h1eq]; exact (Ne.symm ha12))
      refine ⟨h2lt, ?_⟩
      rcases lt_or_eq_of_le hb2' with c2 | c2
      · exact c2
      · rw [h1eq, c2] at hcross; nlinarith [mul_pos r20 hb10]
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact hbM (alg_collision W.bmin W.M (W.a i1) (W.a i2) (W.a p) (W.b h1) hb0 r20
      (W.hb0 h1 hh1) hap0 hform (by linarith) (W.frac_a_le_M hF hle hi1 k1) hwM
      (W.frac_b_le_M hF hle hh1 k2) hcon)
  · exact hbM (alg_collision W.bmin W.M (W.a i2) (W.a i1) (W.a p) (W.b h2) hb0 r10
      (W.hb0 h2 hh2) hap0 (by rw [hform]; ring) (by linarith) (W.frac_a_le_M hF hle hi2 k1) hwM
      (W.frac_b_le_M hF hle hh2 k2) hcon)

lemma caseA_bound : W.M ^ 2 < W.bmin ∧ W.amin < 7 / 16 := by
  have h := algA W.amin W.bmin W.M hone rfl W.amin_pos W.bmin_pos (W.claim3 hF hle hone)
  have := (W.M_bounds hF hle).1
  constructor
  · exact h
  · nlinarith

/-- In row `dS`, a fractional image has a unit first partner. -/
lemma rowd_frac {j p h : ℤ} (hj : j ∈ W.T) (hpt : W.pt (W.dS, j) = (p, h)) (hh1 : W.b h < 1) :
    W.a p = 1 ∧ W.b h = 1 - W.amin * W.b j := by
  obtain ⟨hS, -, -, hlt, -⟩ := W.first_frac hF
  obtain ⟨hdS, -⟩ := W.caseA_first hF hle hone
  obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hS hj (W.lt_one_of_ne hS hj hlt) hpt
  rw [hdS] at hw
  have hbig : W.M ^ 2 < W.a p * W.b h := by
    rw [hw]; have := (W.caseA_bound hF hle hone).1
    have := W.hb1 j hj; have := W.amin_pos; nlinarith
  have hlt1 : W.a p * W.b h < 1 := by
    rw [hw]; have := W.hb0 j hj; have := W.amin_pos; nlinarith
  rcases W.big_prod hF hle hp hh hbig hlt1 with h1 | h1
  · rw [h1, one_mul] at hw; exact ⟨h1, hw⟩
  · exact absurd h1 (ne_of_lt hh1)

lemma rowd_inj {j k p q h : ℤ} (hj : j ∈ W.T) (hk : k ∈ W.T) (hjk : j ≠ k)
    (h1 : W.pt (W.dS, j) = (p, h)) (h2 : W.pt (W.dS, k) = (q, h)) (hh1 : W.b h < 1) : False := by
  obtain ⟨hS, -, -, hlt, -⟩ := W.first_frac hF
  obtain ⟨-, -, -, -, -, hapq⟩ := W.collision hS hlt hj hk hjk h1 h2
  rw [(W.rowd_frac hF hle hone hj h1 hh1).1, (W.rowd_frac hF hle hone hk h2 hh1).1] at hapq
  exact hapq rfl

/-- The row map of `dS`. -/
noncomputable def phiD (j : ℤ) : ℤ := (W.pt (W.dS, j)).2

lemma phiD_mem {j : ℤ} (hj : j ∈ W.T) : W.phiD j ∈ W.T := by
  obtain ⟨hS, -, -, hlt, -⟩ := W.first_frac hF
  rcases e : W.pt (W.dS, j) with ⟨p, h⟩
  obtain ⟨-, hh, -, -, -, -⟩ := W.pt_row hS hj (W.lt_one_of_ne hS hj hlt) e
  simp only [phiD, e]; exact hh

lemma iter_mem {v : ℤ} (hv : v ∈ W.T) (n : ℕ) : W.phiD^[n] v ∈ W.T := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact W.phiD_mem hF hle hone ih

lemma phiD_frac {j : ℤ} (hj : j ∈ W.T) (h1 : W.b (W.phiD j) < 1) :
    W.b (W.phiD j) = 1 - W.amin * W.b j := by
  rcases e : W.pt (W.dS, j) with ⟨p, h⟩
  have e' : W.phiD j = h := by simp [phiD, e]
  rw [e'] at h1 ⊢
  exact (W.rowd_frac hF hle hone hj e h1).2

lemma return_exists {v : ℤ} (hv : v ∈ W.T) (hv1 : W.b v = 1) :
    ∃ n, 1 ≤ n ∧ W.b (W.phiD^[n] v) = 1 := by
  by_contra hcon
  push Not at hcon
  have ha := W.amin_pos
  have ha1 : W.amin < 1 := by have := (W.basic_ineq hF hle).2.1; linarith
  have hw : ∀ n, W.b (W.phiD^[n] v) = wseq W.amin n := by
    intro n
    induction n with
    | zero => simp [wseq, hv1]
    | succ n ih =>
      have hm := W.iter_mem hF hle hone hv (n + 1)
      have hlt : W.b (W.phiD^[n + 1] v) < 1 :=
        lt_of_le_of_ne (W.hb1 _ hm) (hcon (n + 1) (by omega))
      rw [Function.iterate_succ_apply'] at hlt ⊢
      rw [W.phiD_frac hF hle hone (W.iter_mem hF hle hone hv n) hlt, ih]
      rfl
  have hinj : Function.Injective (fun n => W.phiD^[n] v) := by
    intro m n hmn
    simp only at hmn
    have := congrArg W.b hmn
    rw [hw, hw] at this
    exact wseq_inj W.amin ha ha1 this
  exact (Set.infinite_of_injective_forall_mem hinj (fun n => W.iter_mem hF hle hone hv n))
    (W.T.finite_toSet)

/-- The case `a + b = 1` is impossible. -/
theorem caseA_false : False := by
  classical
  have ha := W.amin_pos
  obtain ⟨-, ha2, -, -⟩ := W.basic_ineq hF hle
  have ha1 : W.amin < 1 := by linarith
  have ha716 := (W.caseA_bound hF hle hone).2
  set V := W.B 1
  -- the return time
  have hex : ∀ v ∈ V, ∃ n, 1 ≤ n ∧ W.phiD^[n] v ∈ V := by
    intro v hv
    obtain ⟨hvT, hv1⟩ := W.mem_B.mp hv
    obtain ⟨n, hn, hb⟩ := W.return_exists hF hle hone hvT hv1
    exact ⟨n, hn, W.mem_B.mpr ⟨W.iter_mem hF hle hone hvT n, hb⟩⟩
  let kk : ℤ → ℕ := fun v => if h : v ∈ V then Nat.find (hex v h) else 0
  have kk_spec : ∀ v ∈ V, 1 ≤ kk v ∧ W.phiD^[kk v] v ∈ V ∧
      ∀ n, 1 ≤ n → n < kk v → W.phiD^[n] v ∉ V := by
    intro v hv
    have hk : kk v = Nat.find (hex v hv) := by simp only [kk, hv, dite_true]
    rw [hk]
    refine ⟨(Nat.find_spec (hex v hv)).1, (Nat.find_spec (hex v hv)).2, ?_⟩
    intro n hn hlt hmem
    exact Nat.find_min (hex v hv) hlt ⟨hn, hmem⟩
  have kk_w : ∀ v ∈ V, ∀ n < kk v, W.b (W.phiD^[n] v) = wseq W.amin n := by
    intro v hv n hn
    obtain ⟨hvT, hv1⟩ := W.mem_B.mp hv
    induction n with
    | zero => simp [wseq, hv1]
    | succ n ih =>
      have hm := W.iter_mem hF hle hone hvT (n + 1)
      have hnot := (kk_spec v hv).2.2 (n + 1) (by omega) hn
      have hlt : W.b (W.phiD^[n + 1] v) < 1 := by
        refine lt_of_le_of_ne (W.hb1 _ hm) ?_
        intro h1; exact hnot (W.mem_B.mpr ⟨hm, h1⟩)
      rw [Function.iterate_succ_apply'] at hlt ⊢
      rw [W.phiD_frac hF hle hone (W.iter_mem hF hle hone hvT n) hlt, ih (by omega)]
      rfl
  -- the return map misses max T
  set ρ : ℤ → ℤ := fun v => W.phiD^[kk v] v
  have hmaps : Set.MapsTo ρ V (V.erase (W.T.max' W.hT)) := by
    intro v hv
    rw [mem_coe] at hv ⊢
    obtain ⟨hk1, hkV, -⟩ := kk_spec v hv
    refine mem_erase.mpr ⟨?_, hkV⟩
    have hρ : ρ v = W.phiD (W.phiD^[kk v - 1] v) := by
      simp only [ρ]
      rw [← Function.iterate_succ_apply' W.phiD]
      congr 1; omega
    rw [hρ]
    rcases e : W.pt (W.dS, W.phiD^[kk v - 1] v) with ⟨p, h⟩
    have : W.phiD (W.phiD^[kk v - 1] v) = h := by simp [phiD, e]
    rw [this]
    exact W.omit_row hF (W.iter_mem hF hle hone (W.mem_B.mp hv).1 _) e
  obtain ⟨v, hv, v', hv', hne, hρ⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (card_erase_lt_of_mem
      (W.mem_B.mpr ⟨W.T.max'_mem W.hT, W.a_max.2⟩)) hmaps
  obtain ⟨hk1, hkV, -⟩ := kk_spec v hv
  obtain ⟨hk1', hkV', -⟩ := kk_spec v' hv'
  set m := kk v - 1 with hm
  set n := kk v' - 1 with hn
  set u := W.phiD^[m] v
  set u' := W.phiD^[n] v'
  have hvT := (W.mem_B.mp hv).1; have hvT' := (W.mem_B.mp hv').1
  have huT : u ∈ W.T := W.iter_mem hF hle hone hvT m
  have huT' : u' ∈ W.T := W.iter_mem hF hle hone hvT' n
  have hρu : ρ v = W.phiD u := by
    simp only [ρ, u]; rw [← Function.iterate_succ_apply' W.phiD]; congr 1; omega
  have hρu' : ρ v' = W.phiD u' := by
    simp only [ρ, u']; rw [← Function.iterate_succ_apply' W.phiD]; congr 1; omega
  have hbu : W.b u = wseq W.amin m := kk_w v hv m (by omega)
  have hbu' : W.b u' = wseq W.amin n := kk_w v' hv' n (by omega)
  -- the penultimate labels differ
  have huu : u ≠ u' := by
    intro huu
    have hmn : m = n := wseq_inj W.amin ha ha1 (by rw [← hbu, ← hbu', huu])
    have back : ∀ r ≤ m, W.phiD^[m - r] v = W.phiD^[m - r] v' := by
      intro r
      induction r with
      | zero => intro _; simp only [Nat.sub_zero]; show u = W.phiD^[m] v'; rw [hmn]; exact huu
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        set t := m - (r + 1)
        have ht : m - r = t + 1 := by omega
        rw [ht, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1
        by_contra hneq
        have hmem := W.iter_mem hF hle hone hvT (t + 1)
        have hnot := (kk_spec v hv).2.2 (t + 1) (by omega) (by omega)
        have hlt : W.b (W.phiD^[t + 1] v) < 1 := by
          refine lt_of_le_of_ne (W.hb1 _ hmem) ?_
          intro h1'; exact hnot (W.mem_B.mpr ⟨hmem, h1'⟩)
        rw [Function.iterate_succ_apply'] at hlt
        rcases e1 : W.pt (W.dS, W.phiD^[t] v) with ⟨p, h⟩
        rcases e2 : W.pt (W.dS, W.phiD^[t] v') with ⟨q, h'⟩
        have f1 : W.phiD (W.phiD^[t] v) = h := by simp [phiD, e1]
        have f2 : W.phiD (W.phiD^[t] v') = h' := by simp [phiD, e2]
        rw [f1, f2] at h1; rw [f1] at hlt
        subst h1
        exact W.rowd_inj hF hle hone (W.iter_mem hF hle hone hvT t)
          (W.iter_mem hF hle hone hvT' t) hneq e1 e2 hlt
    have := back m le_rfl
    simp only [Nat.sub_self, Function.iterate_zero, id_eq] at this
    exact hne this
  -- collision at the common unit image
  obtain ⟨hS, -, -, hlt, -⟩ := W.first_frac hF
  obtain ⟨hdS, -⟩ := W.caseA_first hF hle hone
  rcases e1 : W.pt (W.dS, u) with ⟨p, h⟩
  rcases e2 : W.pt (W.dS, u') with ⟨q, h'⟩
  have f1 : W.phiD u = h := by simp [phiD, e1]
  have f2 : W.phiD u' = h' := by simp [phiD, e2]
  have hhh : h = h' := by rw [← f1, ← f2, ← hρu, ← hρu', hρ]
  subst hhh
  obtain ⟨-, -, -, hform, hbne, -⟩ := W.collision hS hlt huT huT' huu e1 e2
  have hh1 : W.b h = 1 := by
    have := (W.mem_B.mp hkV); rw [← f1, ← hρu]; exact this.2
  rw [hh1, hdS, hbu, hbu'] at hform
  rw [hbu, hbu'] at hbne
  have hmn : m ≠ n := fun h => hbne (by rw [h])
  have hwpos : ∀ k, 0 < wseq W.amin k := by
    intro k
    have hc := wseq_closed W.amin k
    have : (W.amin) ^ (k + 1) < 1 := pow_lt_one₀ ha.le ha1 (by omega)
    have : |(-W.amin) ^ (k + 1)| < 1 := by rw [abs_pow, abs_neg, abs_of_pos ha]; exact this
    have := le_abs_self ((-W.amin) ^ (k + 1))
    have h2 : 0 < wseq W.amin k * (1 + W.amin) := by rw [hc]; linarith
    by_contra hneg; push Not at hneg
    nlinarith
  have hm0 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this] at hform
    simp only [wseq] at hform
    have := hwpos n
    nlinarith
  have hn0 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    rw [this] at hform
    simp only [wseq] at hform
    have := hwpos m
    nlinarith
  -- the polynomial obstruction
  have root : ∀ m n : ℕ, wseq W.amin m + wseq W.amin n - 2 * W.amin * wseq W.amin m *
      wseq W.amin n = 1 → aeval (-W.amin) (Lpoly m n) = 0 := by
    intro m n heq
    have hA := wseq_closed W.amin m
    have hB := wseq_closed W.amin n
    simp only [Lpoly, map_add, map_sub, map_mul, map_one, map_pow, aeval_X,
      map_ofNat]
    set x := -W.amin
    set P := x ^ (m + 1)
    set Q := x ^ (n + 1)
    have hP2 : x ^ (m + 2) = P * x := by rw [pow_succ]
    have hQ2 : x ^ (n + 2) = Q * x := by rw [pow_succ]
    have hPQ : x ^ (m + n + 3) = P * Q * x := by simp only [P, Q, ← pow_add, ← pow_succ]; ring_nf
    rw [hP2, hQ2, hPQ]
    linear_combination (-(1 - W.amin) - 2 * W.amin * Q) * hA
      + (-(1 - W.amin) - 2 * W.amin * (1 - (1 + W.amin) * wseq W.amin m)) * hB
      + (1 + W.amin) ^ 2 * heq
  rcases lt_or_gt_of_ne hmn with hlt' | hlt'
  · exact path_obstruction W.amin ha ha716 W.int_amin m n hm0 hlt' (root m n (by linarith))
  · exact path_obstruction W.amin ha ha716 W.int_amin n m hn0 hlt' (root n m (by linarith))

end CaseA

end Setup

end LetacUnfairDice
