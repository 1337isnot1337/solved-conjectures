import Conjectures.CillerueloQuasiSidon.StageLineInsBase
import Conjectures.CillerueloQuasiSidon.StagePlaneInsertion
import Mathlib.Tactic

/-!
# The boundary at the insertion of a line over a four-position stage

`exists_line_insertion`: a stage `s` with the layout `TwoLineLayout` (five lower positions: label,
plane, `1`, a line of the plane `𝔽_Q²` with digits `planeDigit Q dQ`, and the line of slope its
global label of `𝔽_L²`), with steps `stepFun n Y`, `Y = ⌊X 2^W / (2 L)⌋` for the indices `X` of the
older stage, is preceded by a four-position stage `r` (`ExtraLayout` with the digits
`planeDigit Q dQ`, radices `lineRad p P Q`), obtained from a `LineBase` stage by `Stage.restep` to
the steps of `exists_insertion_steps_avoid` (`F = 2L`), such that the sum is injective on the
retained pairs of `(r, s)`. This is the analogue of `exists_plane_insertion` one position higher.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 4000000 in
/-- **The insertion of a line over a four-position stage.** See the module docstring. -/
theorem exists_line_insertion (p P Q L M Z W n K c c' c₂ : ℕ) [Fact p.Prime] [Fact P.Prime]
    [Fact Q.Prime] [Fact L.Prime] (hp3 : 3 ≤ p) (ε : ℝ) (d dQ : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hn : 2 ≤ n) (hcpc : c + n ≤ p) (hcpc' : c' + n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + n)) (Set.Ico c' (c' + n))) (hWn : 448 * n * n ≤ 2 ^ W) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ s : Stage, s.h = h + W → s.W = W → s.n = n →
      TwoLineLayout p P M d c' Q L (Stage.planeDigit Q dQ) s →
      s.X0 = 2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L)) →
      s.step = stepFun n (2 ^ h / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)) →
      (∀ i < n, ∀ w, s.shift i w ≤ s.X0 ^ 2) →
      (∀ j < n, ∀ i < n, ∀ w x (z : Fin s.Z),
        Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
        Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).2.val : ℝ) / s.P -
          ((z.val : ℕ) : ℝ) / s.M) s.ρ) →
      (∀ (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
        ∃ st, LineBase p P M Z Q d dQ W ε n K c c' c₂ h τ ordOf st) →
      ∀ cc : ℕ → ℕ, (∀ l < n, (cc l).Prime ∧ (2 * L) ^ 2 * n.factorial < cc l ∧
        32 * n * n ≤ cc l) →
      ∃ r : Stage, r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 512 * (K : ℝ) ∧
        r.frac = 1 / n + 1 / n + 2 * ε ∧ LineTarget p P M Z Q d dQ n c c₂ cc r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
  classical
  have hLp : L.Prime := Fact.out
  have : NeZero L := ⟨hLp.ne_zero⟩
  have hLpos : 0 < L := hLp.pos
  have hW3 : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · rw [h] at hWn
      have : 448 ≤ 448 * n * n := by nlinarith
      omega
    · exact h
  have hn4 : n ≤ 4 ^ W := by
    have h1 : n ≤ 2 ^ W := by
      have : n ≤ 448 * n * n := by nlinarith
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  have hQpos := (Fact.out : Q.Prime).pos
  set D := 32 * p * (4 * Q * P) with hDdef
  set U := 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) with hUdef
  have hppos : 0 < p := by omega
  have hPpos := (Fact.out : P.Prime).pos
  have hD : 0 < D := by positivity
  have hU : 0 < U := by positivity
  have hDD : D * D = 256 * U := by rw [hDdef, hUdef]; ring
  obtain ⟨A₀, hA₀⟩ := exists_insertion_steps_avoid (2 * L) n n (2 ^ W) (by omega) (by omega) (by omega)
    hWn
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C := A₀ + 2 * L * N₀ + 16 * L * 2 ^ W + 4 * L * L + 8 * L + 1 with hCdef
  refine ⟨D * C, fun h hhC s s_h s_W s_n hlay s_X s_step s_shift s_off hbase cc hcc => ?_⟩
  set X0 := 2 ^ h / D with hX0
  set X1 := 2 ^ (h + W) / D with hX1
  have hCX : C ≤ X0 := (Nat.le_div_iff_mul_le hD).2
    (by rw [mul_comm]; exact le_trans hhC (Nat.lt_two_pow_self).le)
  have hXA₀ : A₀ ≤ X0 := by omega
  have hXN : 2 * L * N₀ ≤ X0 := by omega
  have hXW : 16 * L * 2 ^ W ≤ X0 := by omega
  have hXQ : 4 * L * L ≤ X0 := by omega
  have hX8 : 8 * L ≤ X0 := by omega
  have hXpos : 0 < X0 := by omega
  have h2W : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  have hmul : X0 * 2 ^ W ≤ X1 := X0_mul_le D h W hD
  have hX01 : X0 ≤ X1 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hmul
  have hX1up : X1 ≤ 2 * (X0 * 2 ^ W) := by
    have h1 : X1 < 2 ^ W * (X0 + 1) := by
      obtain ⟨-, h2⟩ := div_bounds (2 ^ h) D hD
      rw [← hX0] at h2
      rw [hX1, Nat.div_lt_iff_lt_mul hD, pow_add]
      calc 2 ^ h * 2 ^ W < (X0 + 1) * D * 2 ^ W := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2 ^ W * (X0 + 1) * D := by ring
    have h3 : 2 ^ W ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_left _ hXpos
    have e : 2 ^ W * (X0 + 1) = X0 * 2 ^ W + 2 ^ W := by ring
    omega
  have hsq : ∀ h' : ℕ, (2 ^ h' / D) * D * ((2 ^ h' / D) * D) ≤ 4 ^ h' := by
    intro h'
    have h1 := Nat.div_mul_le_self (2 ^ h') D
    have h4 : (4 : ℕ) ^ h' = 2 ^ h' * 2 ^ h' := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul h1 h1
  have hsqU : ∀ h' : ℕ, 64 * U * ((2 ^ h' / D) * (2 ^ h' / D)) ≤ 4 ^ h' := by
    intro h'
    refine le_trans ?_ (hsq h')
    calc 64 * U * ((2 ^ h' / D) * (2 ^ h' / D)) ≤ 256 * U * ((2 ^ h' / D) * (2 ^ h' / D)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (2 ^ h' / D) * D * ((2 ^ h' / D) * D) := by rw [← hDD]; ring
  have hsq0 : 64 * U * (X0 * X0) ≤ 4 ^ h := hsqU h
  have hsq1 : 64 * U * (X1 * X1) ≤ 4 ^ (h + W) := hsqU (h + W)
  -- the new steps
  set Y := X0 * 2 ^ W / (2 * L) with hY
  have hYN : N₀ ≤ Y := by
    rw [hY, Nat.le_div_iff_mul_le (by omega)]
    calc N₀ * (2 * L) = 2 * L * N₀ := by ring
      _ ≤ X0 := hXN
      _ ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
  have hY1 : Y * (2 * L) ≤ X0 * 2 ^ W := Nat.div_mul_le_self _ _
  have hY2 : X0 * 2 ^ W < (Y + 1) * (2 * L) := (div_bounds (X0 * 2 ^ W) (2 * L) (by omega)).2
  obtain ⟨hb, -⟩ := stepFun_spec (hN₀ Y hYN)
  have hbinj := (stepFun_spec (hN₀ Y hYN)).2
  set b := stepFun n Y with hbdef
  have hbF : ∀ j < n, X0 * 2 ^ W < 2 * L * b j ∧ 2 * L * b j ≤ 4 * (X0 * 2 ^ W) := by
    intro j hj
    obtain ⟨-, h1, h2⟩ := hb j hj
    constructor
    · refine lt_of_lt_of_le hY2 ?_
      rw [mul_comm (Y + 1)]
      exact Nat.mul_le_mul_left _ h1
    · calc 2 * L * b j ≤ 2 * L * (4 * Y) := Nat.mul_le_mul_left _ h2
        _ = 4 * (Y * (2 * L)) := by ring
        _ ≤ 4 * (X0 * 2 ^ W) := Nat.mul_le_mul_left _ hY1
  -- the old steps
  set E : ℕ → Finset ℤ := fun j => diffSet (diffSet (lineSet L ((c' + j : ℕ) : ZMod L))) with hE
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hA₀ X0 hXA₀ b E
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hbF j hj
      exact ⟨(hb j hj).1, h1, by rw [mul_assoc 4]; exact h2⟩)
    (fun j hj => ⟨le_trans (card_line_diff_diff L _) (by omega),
      fun x hx => lineSet_diff_diff_bound hx⟩) n cc le_rfl hcc
  set a : ℕ → ℕ := fun i => stepZ ((2 * L) ^ 2 * n.factorial) z (i + 1) with ha
  have haR : ∀ i < n, X0 ≤ a i ∧ a i ≤ 2 * X0 := fun i hi =>
    hz1 (i + 1) (by omega) (by omega)
  have hacop : ∀ i < n, ∀ j < n, i ≠ j → Nat.Coprime (a i) (a j) := fun i hi j hj hij =>
    hz2 (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hF2 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
  have hunit : ∀ i < n, ∀ j < n, IsUnit ((a i : ℕ) : ZMod (4 * L ^ 2 * b j)) ∧
      Separated (4 * L ^ 2 * b j) (a i) X0 (E j) := by
    intro i hi j hj
    have := hz3 j hj (i + 1) (by omega) (by omega)
    rw [← hF2]
    exact this
  -- shifts and τ
  set T := 8 * L * (X0 * 2 ^ W) + 1 with hT
  have hLT : ∀ j < n, 4 * L ^ 2 * b j ≤ 8 * L * (X0 * 2 ^ W) := by
    intro j hj
    calc 4 * L ^ 2 * b j = 2 * L * (2 * L * b j) := by ring
      _ ≤ 2 * L * (4 * (X0 * 2 ^ W)) := Nat.mul_le_mul_left _ (hbF j hj).2
      _ = 8 * L * (X0 * 2 ^ W) := by ring
  have hLlo : ∀ j < n, 2 * L * (X0 * 2 ^ W) ≤ 4 * L ^ 2 * b j := by
    intro j hj
    calc 2 * L * (X0 * 2 ^ W) ≤ 2 * L * (2 * L * b j) := Nat.mul_le_mul_left _ (hbF j hj).1.le
      _ = 4 * L ^ 2 * b j := by ring
  set Aq := 4 ^ h / U + 1 with hAq
  have hlineu : ∀ m : ZMod L, ∀ u ∈ lineSet L m, 0 ≤ u ∧ u < 4 * (L : ℤ) ^ 2 := by
    intro m u hu
    have q := lineSet_bounds hu
    exact ⟨q.1, by nlinarith⟩
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n X0 X0 T (4 * L ^ 2) Aq a b (fun j => lineSet L ((c' + j : ℕ) : ZMod L))
      (Nat.succ_pos _) le_rfl hn4 (fun i hi j hj => (hunit i hi j hj).1)
      (fun i hi j hj => (hunit i hi j hj).2)
      (fun j hj => ⟨Nat.mul_pos (by positivity) (hb j hj).1.pos, by
        have := hLT j hj; omega⟩)
      (fun j hj => by
        refine le_trans ?_ (hLlo j hj)
        calc X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * L * (X0 * 2 ^ W) := Nat.le_mul_of_pos_left _ (by omega))
      (fun j hj u hu => by
        refine ⟨(hlineu _ u hu).1, lt_of_lt_of_le (hlineu _ u hu).2 ?_⟩
        have h1 : 4 * L ^ 2 ≤ 4 * L ^ 2 * b j := Nat.le_mul_of_pos_right _ (hb j hj).1.pos
        exact_mod_cast h1)
      (fun j hj => by
        have h1 := card_line_diff L ((c' + j : ℕ) : ZMod L)
        have h2 := hLlo j hj
        calc 4 * X0 * (diffSet (lineSet L ((c' + j : ℕ) : ZMod L))).card * 2 ^ W
            ≤ 4 * X0 * (4 * L) * 2 ^ W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ = 8 * (2 * L * (X0 * 2 ^ W)) := by ring
          _ ≤ 10 * (4 * L ^ 2 * b j) := Nat.mul_le_mul (by norm_num) h2)
  set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  obtain ⟨s0, r_h, r_W, r_n, r_Z, -, r_X, rc, off1, off2, r_Aq, r_Cv, r_frac⟩ :=
    hbase (fun g j k => τ (g - c) (j - c') k) ordOf
  have es_X : s0.X0 = X0 := r_X
  have es_Aq : s0.Aq = Aq := r_Aq
  -- the older stage
  have hshb : ∀ i < n, ∀ w, shift' i w ≤ 8 * L * (X0 * 2 ^ W) := by
    intro i hi w
    have := hsh i hi w
    simp only [hshift', hi, ite_true]
    omega
  have hupS : ∀ i < s0.n, ∀ w, ∀ x < s0.X0, 2 * (a i * x + shift' i w) < s0.Aq := by
    intro i hi w x hx
    rw [r_n] at hi
    rw [es_X] at hx
    rw [es_Aq]
    have h1 : a i * x ≤ 2 * (X0 * X0) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul (haR i hi).2 hx.le
    have h2 : shift' i w ≤ X0 * X0 := by
      refine le_trans (hshb i hi w) ?_
      have : 8 * L * 2 ^ W ≤ X0 := le_trans (by
        exact Nat.mul_le_mul_right _ (by omega)) hXW
      calc 8 * L * (X0 * 2 ^ W) = (8 * L * 2 ^ W) * X0 := by ring
        _ ≤ X0 * X0 := Nat.mul_le_mul_right _ this
    have h3 : 2 * (a i * x + shift' i w) ≤ 4 ^ h / U := by
      rw [Nat.le_div_iff_mul_le hU]
      have h4 : 2 * (a i * x + shift' i w) ≤ 64 * (X0 * X0) := by omega
      calc 2 * (a i * x + shift' i w) * U ≤ 64 * (X0 * X0) * U := Nat.mul_le_mul_right _ h4
        _ = 64 * U * (X0 * X0) := by ring
        _ ≤ 4 ^ h := hsq0
    omega
  set r : Stage := s0.restep a shift' (by rw [es_X, r_n]; exact fun i hi => (haR i hi).1)
    (by rw [r_n]; exact hacop) hupS with hrdef
  -- the given younger stage
  have hXX : s.X0 = X1 / (4 * L) := by
    rw [s_X, hX1, Nat.div_div_eq_div_mul]
  set X' := X1 / (4 * L) with hX'
  have hX'mul : X' * (4 * L) ≤ X1 := Nat.div_mul_le_self _ _
  have hbL : ∀ j < n, L * b j ≤ 2 * X1 := by
    intro j hj
    have h1 := (hbF j hj).2
    have h2 : 2 * L * b j = 2 * (L * b j) := by ring
    omega
  have eP : r.P = P := rc.hP
  have eM : r.M = M := rc.hM
  have hrW : r.W = W := r_W
  have hrn : r.n = n := r_n
  have hrX : r.X0 = X0 := es_X
  have hrA : r.Aq = Aq := es_Aq
  have rc' : ExtraLayout p P M d c Q (Stage.planeDigit Q dQ) r :=
    rc.restep a shift' _ _ hupS
  have htarget : LineTarget p P M Z Q d dQ n c c₂ cc r := by
    refine ⟨rc', r_Z, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s0.X0 = 2 ^ s0.h / (32 * p * (4 * Q * P))
      rw [es_X, r_h]
    · intro i hi
      change s0.X0 ≤ a i ∧ a i ≤ 4 * s0.X0
      rw [es_X]
      exact ⟨(haR i hi).1, le_trans (haR i hi).2 (by omega)⟩
    · intro l hl i hi
      exact hz4 l hl (i + 1) (by omega) (by omega)
    · intro i hi w
      change shift' i w ≤ s0.X0 ^ 2
      rw [es_X]
      refine le_trans (hshb i hi w) ?_
      have : 8 * L * 2 ^ W ≤ X0 := le_trans (Nat.mul_le_mul_right _ (by omega)) hXW
      calc 8 * L * (X0 * 2 ^ W) = (8 * L * 2 ^ W) * X0 := by ring
        _ ≤ X0 * X0 := Nat.mul_le_mul_right _ this
        _ = X0 ^ 2 := (sq _).symm
    · change s0.Aq = 4 ^ s0.h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) + 1
      rw [r_h]
      exact es_Aq
    · intro i hi j hj1 hj2 w x z'
      exact off2 i hi j hj1 hj2 w x z'
  refine ⟨r, r_h, r_W, r_n, eP, rc.hjA, r_Cv, r_frac, htarget, fun μ μ' ν ν' hc hc' hsum => ?_⟩
  have : Fact r.P.Prime := ⟨by rw [eP]; exact Fact.out⟩
  have hs0 : ExtraLayout p r.P r.M d c Q (Stage.planeDigit Q dQ) r := by
    rw [eP, eM]
    exact rc'
  have hlayr : TwoLineLayout p r.P r.M d c' Q L (Stage.planeDigit Q dQ) s := by
    rw [eP, eM]
    exact hlay
  have hs : OlderStage p r.P r.M d c (lineRad p r.P Q) 4 r (Stage.lineOth r) := hs0.older
  have ht : YoungerStage p r.P r.M d c' (4 * L ^ 2) r.U₂ (lineRad p r.P Q) 4 s
      (fun ν => s.digit ν 4) (Stage.lineOth s) := by
    have eU : r.U₂ = U := rc.hU
    rw [eP, eM, eU]
    exact hlay.youngerIns
  have hcpr : c + r.n ≤ p := by rw [hrn]; exact hcpc
  have hcpr' : c' + r.n ≤ p := by rw [hrn]; exact hcpc'
  have hdisjr : Disjoint (Set.Ico c (c + r.n)) (Set.Ico c' (c' + r.n)) := by rw [hrn]; exact hdisj
  have hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < Q, ∀ y < Q, ∀ x' < Q, ∀ y' < Q,
      Stage.planeDigit Q dQ i x + Stage.planeDigit Q dQ j y =
        Stage.planeDigit Q dQ i x' + Stage.planeDigit Q dQ j y' → x = x' ∧ y = y' :=
    fun i hi j hj hij x hx y hy x' hx' y' hy' e =>
      Stage.planeDigit_add_decode hdetQ hi hj hij hx hy hx' hy' e
  have htW : s.W = r.W := by rw [s_W, hrW]
  have htn : s.n = r.n := by rw [s_n, hrn]
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hshs : ∀ i < n, r.shift i = shift i := by
    intro i hi
    funext w
    show shift' i w = shift i w
    simp only [hshift', hi, ite_true]
  have hdig : ∀ ν : s.Mk, s.Valid ν →
      ((s.digit ν 4 : ℕ) : ℤ) ∈ lineSet L ((c' + ν.1.1 : ℕ) : ZMod L) ∧ s.digit ν 4 < 4 * L ^ 2 :=
    fun ν hν => hlay.digit4_mem hν
  have hbs : ∀ j, s.step j = b j := fun j => congrFun s_step j
  refine Stage.crs_inj_of r s p c c' hp3 d (4 * L ^ 2) (fun ν => s.digit ν 4)
    (fun j => lineSet L ((c' + j : ℕ) : ZMod L)) (lineRad p r.P Q) 4 (Stage.lineOth r)
    (Stage.lineOth s) hs ht
    (fun μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum =>
      TwoLineLayout.hdec_ins hs0 hlayr htn hcpr hcpr' hd hdisjr μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum)
    htW.ge htn hcpr hcpr' hdisjr (hdet' _ eP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ m wordE idxE levE τ (by rw [hrW]; exact hlev) (by rw [hrX]; exact hidx)
    hdist (by rw [hrW, hrX]; exact hcomp) (by rw [hrn]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [hrn]
    intro j hj
    rw [hbs]
    exact Nat.mul_pos (by positivity) (hb j hj).1.pos
  · rw [hrn]
    intro i hi j hj
    rw [hbs]
    exact (hunit i hi j hj).1
  · rw [hrn, hrX]
    intro i hi j hj
    rw [hbs]
    exact (hunit i hi j hj).2
  · rw [hrn, hrX]
    intro j hj
    rw [hbs]
    refine le_trans ?_ (hLlo j hj)
    calc X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 * L * (X0 * 2 ^ W) := Nat.le_mul_of_pos_left _ (by omega)
  · rw [hrn]
    intro j hj u hu
    refine ⟨(hlineu _ u hu).1, lt_of_lt_of_le (hlineu _ u hu).2 ?_⟩
    have h1 : 4 * L ^ 2 ≤ 4 * L ^ 2 * b j := Nat.le_mul_of_pos_right _ (hb j hj).1.pos
    rw [hbs]
    exact_mod_cast h1
  · intro ν hν
    exact (hdig ν hν).1
  · -- the word scale
    intro μ ν av bv hav hμ hbv hν
    have q := r.mem_marks.1 hμ
    have q' := s.mem_marks.1 hν
    have hi : μ.1.1 < n := hrn ▸ q.1
    have hj : ν.1.1 < n := s_n ▸ q'.1
    have hr4 := (hdig ν ⟨bv, hbv, hν⟩).2
    have hx : μ.2.2.1 < X0 := hrX ▸ q.2.2.2.1
    have hy : ν.2.2.1 < X' := hXX ▸ q'.2.2.2.1
    have hav' : av < W := hrW ▸ hav
    have hw : 2 * μ.2.1 < 3 * 4 ^ av := q.2.2.1.2
    have h4a : 4 * 4 ^ av ≤ 4 ^ W := by
      calc 4 * 4 ^ av = 4 ^ (av + 1) := by ring
        _ ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) hav'
    have h8w : 8 * μ.2.1 < 3 * 4 ^ W := by omega
    have hUA : U * Aq ≤ 2 * 4 ^ h := by
      have := s0.hAq_le
      rwa [rc.hU, es_Aq, r_h] at this
    have hBq : 4 ^ (h + W) ≤ U * (4 * L ^ 2 * s.Aq) := by
      have := s.hAq_ge
      rw [hlay.hU, s_h] at this
      rwa [← mul_assoc]
    set Z4 := 4 ^ (h + W) with hZ4
    have hZ4' : Z4 = 4 ^ h * 4 ^ W := by rw [hZ4, pow_add]
    have h1 : U * Aq * μ.2.1 * 8 < 6 * Z4 := by
      have h2 : U * Aq * μ.2.1 ≤ 2 * 4 ^ h * μ.2.1 := Nat.mul_le_mul_right _ hUA
      have h3 : 4 ^ h * (8 * μ.2.1) < 4 ^ h * (3 * 4 ^ W) :=
        Nat.mul_lt_mul_of_pos_left h8w (by positivity)
      calc U * Aq * μ.2.1 * 8 ≤ 2 * 4 ^ h * μ.2.1 * 8 := Nat.mul_le_mul_right _ h2
        _ = 2 * (4 ^ h * (8 * μ.2.1)) := by ring
        _ < 2 * (4 ^ h * (3 * 4 ^ W)) := Nat.mul_lt_mul_of_pos_left h3 (by norm_num)
        _ = 6 * Z4 := by rw [hZ4']; ring
    have e1 : a μ.1.1 * μ.2.2.1 ≤ 2 * (X1 * X1) := by
      calc a μ.1.1 * μ.2.2.1 ≤ (2 * X0) * X0 := Nat.mul_le_mul (haR _ hi).2 hx.le
        _ = 2 * (X0 * X0) := by ring
        _ ≤ 2 * (X1 * X1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hX01 hX01)
    have e2 : shift' μ.1.1 μ.2.1 ≤ X1 * X1 := by
      refine le_trans (hshb _ hi _) ?_
      have : 8 * L ≤ X1 := le_trans hX8 hX01
      calc 8 * L * (X0 * 2 ^ W) ≤ 8 * L * X1 := Nat.mul_le_mul_left _ hmul
        _ ≤ X1 * X1 := Nat.mul_le_mul_right _ this
    have e3 : s.digit ν 4 ≤ X1 * X1 := by
      have h5 : 4 * L ^ 2 ≤ X1 := by
        have : 4 * L ^ 2 = 4 * L * L := by ring
        omega
      have h6 : X1 ≤ X1 * X1 := Nat.le_mul_self _
      omega
    have e4 : 4 * L ^ 2 * (b ν.1.1 * ν.2.2.1) ≤ 2 * (X1 * X1) := by
      have h5 : 4 * L * ν.2.2.1 ≤ X1 := by
        refine le_trans ?_ hX'mul
        rw [mul_comm X']; exact Nat.mul_le_mul_left _ hy.le
      calc 4 * L ^ 2 * (b ν.1.1 * ν.2.2.1) = (L * b ν.1.1) * (4 * L * ν.2.2.1) := by ring
        _ ≤ (2 * X1) * X1 := Nat.mul_le_mul (hbL _ hj) h5
        _ = 2 * (X1 * X1) := by ring
    have e5 : 4 * L ^ 2 * s.shift ν.1.1 ν.2.1 ≤ X1 * X1 := by
      have h5 : 2 * L * X' ≤ X1 := by
        have : X' * (4 * L) = 2 * (2 * L * X') := by ring
        omega
      have h6 := s_shift _ hj ν.2.1
      rw [hXX] at h6
      calc 4 * L ^ 2 * s.shift ν.1.1 ν.2.1 ≤ 4 * L ^ 2 * X' ^ 2 := Nat.mul_le_mul_left _ h6
        _ = (2 * L * X') * (2 * L * X') := by ring
        _ ≤ X1 * X1 := Nat.mul_le_mul h5 h5
    have hrest : a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 4 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1) ≤ 7 * (X1 * X1) := by
      rw [Nat.mul_add (4 * L ^ 2)]
      omega
    have hUrest : 64 * (U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 4 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1))) ≤ 7 * Z4 := by
      calc _ ≤ 64 * (U * (7 * (X1 * X1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest)
        _ = 7 * (64 * U * (X1 * X1)) := by ring
        _ ≤ 7 * Z4 := Nat.mul_le_mul_left _ hsq1
    rw [hbs]
    show r.Aq * μ.2.1 + a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 4 +
      4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1) < 4 * L ^ 2 * s.Aq
    rw [hrA]
    refine Nat.lt_of_mul_lt_mul_left (a := U) ?_
    have e : U * (Aq * μ.2.1 + a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 4 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1)) = U * Aq * μ.2.1 +
        U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 4 +
          4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1)) := by ring
    rw [e]
    have : 0 < Z4 := by positivity
    generalize U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 4 +
      4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1)) = R at hUrest ⊢
    generalize U * (4 * L ^ 2 * s.Aq) = B at hBq ⊢
    generalize U * Aq * μ.2.1 = A' at h1 ⊢
    omega
  · rw [hrn]
    intro i hi j hj k hk k' hk' hne hobs
    rw [hshs i hi, hrA, hbs] at hobs
    exact hτsep i hi j hj k hk k' hk' hne hobs
  · rw [hrn]
    intro i hi j hj k hk z'
    have := off1 i hi (c' + j) (by omega) (by omega) (wordE k) (idxE k) z'
    simp only [hord k hk, Nat.add_sub_cancel_left] at this ⊢
    exact this
  · intro j hj σ hσ i hi w x z'
    obtain rfl : σ = 0 := by
      have : s.S = 1 := hlay.hS
      omega
    rw [s_n] at hj
    rw [hrn] at hi
    exact s_off j hj i hi w x z'


end CillerueloQuasiSidon
