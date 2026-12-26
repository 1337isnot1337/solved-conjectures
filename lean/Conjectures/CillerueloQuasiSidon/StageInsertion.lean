import Conjectures.CillerueloQuasiSidon.StageLine
import Conjectures.CillerueloQuasiSidon.InsertionSteps
import Conjectures.CillerueloQuasiSidon.StageGeneration
import Mathlib.Tactic

/-!
# The boundary at the insertion of a line position, with its arithmetic

`exists_insertion_boundary` produces two consecutive concrete stages with injectivity on the
retained pairs across the insertion of a line position of size `(2L)^2`:

* the older stage is a stage of `exists_stage` at height `h` whose steps are replaced
  (`Stage.restep`) by the steps `1 + 4 L² n! (z + i)` of `exists_insertion_steps` and whose shifts
  come from `exists_shifts_tau` with `S i = lineSet L i`;
* the younger stage is a stage of `exists_stage` at height `h + W` with the line appended
  (`Stage.addLine`), steps `stepFun n ⌊X0 2^W / (2L)⌋`, number of indices `⌊X1 / (4L)⌋`
  (`X1 = ⌊2^{h+W} / (32 p P)⌋`), shifts zero and volume constant `512 K`.

The hypothesis `448 n² ≤ 2^W` is that of `exists_insertion_steps`. What is not covered: the ordinary
boundary before the older stage (its steps are not primes) and the boundaries after the younger one
(both stages carry the line).
-/

open Finset

namespace CillerueloQuasiSidon

/-- A stage with other progression steps and shifts. -/
def Stage.restep (s : Stage) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ)
    (h1 : ∀ i < s.n, s.X0 ≤ step i)
    (h2 : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (h3 : ∀ i < s.n, ∀ w, ∀ x < s.X0, 2 * (step i * x + shift i w) < s.Aq) : Stage :=
  { s with step := step, shift := shift, hXstep := h1, hcop := h2, hup := h3 }

/-- The packed points of a line lie in `[0, 2 L²)`. -/
lemma lineSet_bounds {L : ℕ} [NeZero L] {m : ZMod L} {u : ℤ} (hu : u ∈ lineSet L m) :
    0 ≤ u ∧ u < 2 * (L : ℤ) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
  rw [Finset.mem_range] at hk
  have hv := ZMod.val_lt (m * (k : ZMod L))
  refine ⟨by positivity, ?_⟩
  have h1 : (k : ℤ) + 1 ≤ L := by exact_mod_cast hk
  have h2 : (((m * (k : ZMod L)).val : ℕ) : ℤ) + 1 ≤ L := by exact_mod_cast hv
  nlinarith

lemma lineSet_diff_diff_bound {L : ℕ} [NeZero L] {m : ZMod L} {d : ℤ}
    (hd : d ∈ diffSet (diffSet (lineSet L m))) : |d| ≤ (((2 * L) ^ 2 : ℕ) : ℤ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_diffSet.1 hd
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ := mem_diffSet.1 ha
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_diffSet.1 hb
  have q1 := lineSet_bounds ha1
  have q2 := lineSet_bounds ha2
  have q3 := lineSet_bounds hb1
  have q4 := lineSet_bounds hb2
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

set_option maxHeartbeats 4000000 in
/-- **The insertion boundary.** See the module docstring. `cl r = (r % 3) n` are the label
classes. -/
theorem exists_insertion_boundary (W : ℕ) (hW3 : 3 ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n)
    (hKpos : 0 < K) (hWn : 448 * n * n ≤ 2 ^ W) (L : ℕ) (hLp : L.Prime) (hnL : p ≤ L) (r : ℕ) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∃ s t : Stage,
      s.h = h ∧ t.h = h + W ∧ s.W = W ∧ t.W = W ∧ s.n = n ∧ t.n = n ∧ t.T = 4 ∧
      s.Cv = 64 * (K : ℝ) ∧ t.Cv = 512 * (K : ℝ) ∧
      s.frac = 1 / n + 2 * ε ∧ t.frac = 1 / n + 1 / n + 2 * ε ∧
      ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
        s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν' := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact L.Prime := ⟨hLp⟩
  have : NeZero L := ⟨hLp.ne_zero⟩
  have hLpos : 0 < L := hLp.pos
  have hn4 : n ≤ 4 ^ W := by
    have h1 : n ≤ 2 ^ W := by
      have : n ≤ 448 * n * n := by nlinarith
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  obtain ⟨P, M, Z, d, hPp, -, hZ, hZM, hdet, H⟩ := exists_stage W (by omega) ε hε p hp hp3 0
  have : Fact P.Prime := ⟨hPp⟩
  set D := 32 * p * P with hDdef
  set U := 16 * p ^ 2 * P ^ 2 with hUdef
  have hppos : 0 < p := by omega
  have hPpos := hPp.pos
  have hD : 0 < D := by positivity
  have hU : 0 < U := by positivity
  have hDD : D * D = 64 * U := by rw [hDdef, hUdef]; ring
  set cl : ℕ → ℕ := fun s => (s % 3) * n with hcl
  have hclp : ∀ s, cl s + n ≤ p := by
    intro s
    have : (s % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    simp only [hcl]; omega
  have hcld : ∀ s t, s % 3 ≠ t % 3 →
      Disjoint (Set.Ico (cl s) (cl s + n)) (Set.Ico (cl t) (cl t + n)) :=
    fun s t h => disjoint_Ico_class h
  obtain ⟨g0, hg0⟩ := H n (cl r) K hn (hclp r) hK (cl (r + 1)) n (cl (r + 2)) n (hclp _) (hclp _)
    (hcld r (r + 1) (by omega)) (hcld r (r + 2) (by omega)) (hcld (r + 1) (r + 2) (by omega))
  obtain ⟨g1, hg1⟩ := H n (cl (r + 1)) K hn (hclp _) hK (cl (r + 2)) n (cl r) n (hclp _) (hclp _)
    (hcld (r + 1) (r + 2) (by omega)) (hcld (r + 1) r (by omega)) (hcld (r + 2) r (by omega))
  obtain ⟨A₀, hA₀⟩ := exists_insertion_steps (2 * L) n n (2 ^ W) (by omega) (by omega) (by omega)
    hWn
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C := A₀ + 2 * L * N₀ + 16 * L * 2 ^ W + 4 * L * L + 8 * L + 1 with hCdef
  refine ⟨max (max g0 g1) (D * C), fun h hh => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨hh0, hh1⟩, hhC⟩ := hh
  -- the numbers of indices
  set X0 := 2 ^ h / D with hX0
  set X1 := 2 ^ (h + W) / D with hX1
  have hCX : C ≤ X0 := (Nat.le_div_iff_mul_le hD).2
    (by rw [mul_comm]; exact le_trans hhC (Nat.lt_two_pow_self).le)
  have hXA₀ : A₀ ≤ X0 := by omega
  have hXN : 2 * L * N₀ ≤ X0 := by omega
  have hXW : 16 * L * 2 ^ W ≤ X0 := by omega
  have hXL : 4 * L * L ≤ X0 := by omega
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
    refine le_trans (le_of_eq ?_) (hsq h')
    rw [← hDD]; ring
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
  set E : ℕ → Finset ℤ := fun j => diffSet (diffSet (lineSet L ((cl (r + 1) + j : ℕ) : ZMod L))) with hE
  obtain ⟨z, hz1, hz2, hz3⟩ := hA₀ X0 hXA₀ b E
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hbF j hj
      exact ⟨(hb j hj).1, h1, by rw [mul_assoc 4]; exact h2⟩)
    (fun j hj => ⟨le_trans (card_line_diff_diff L _) (by omega),
      fun x hx => lineSet_diff_diff_bound hx⟩)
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
  have hQT : ∀ j < n, 4 * L ^ 2 * b j ≤ 8 * L * (X0 * 2 ^ W) := by
    intro j hj
    calc 4 * L ^ 2 * b j = 2 * L * (2 * L * b j) := by ring
      _ ≤ 2 * L * (4 * (X0 * 2 ^ W)) := Nat.mul_le_mul_left _ (hbF j hj).2
      _ = 8 * L * (X0 * 2 ^ W) := by ring
  have hQlo : ∀ j < n, 2 * L * (X0 * 2 ^ W) ≤ 4 * L ^ 2 * b j := by
    intro j hj
    calc 2 * L * (X0 * 2 ^ W) ≤ 2 * L * (2 * L * b j) := Nat.mul_le_mul_left _ (hbF j hj).1.le
      _ = 4 * L ^ 2 * b j := by ring
  set Aq := 4 ^ h / U + 1 with hAq
  have hlineu : ∀ m : ZMod L, ∀ u ∈ lineSet L m, 0 ≤ u ∧ u < 4 * (L : ℤ) ^ 2 := by
    intro m u hu
    have q := lineSet_bounds hu
    exact ⟨q.1, by nlinarith⟩
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n X0 X0 T (4 * L ^ 2) Aq a b (fun j => lineSet L ((cl (r + 1) + j : ℕ) : ZMod L))
      (Nat.succ_pos _) le_rfl hn4 (fun i hi j hj => (hunit i hi j hj).1)
      (fun i hi j hj => (hunit i hi j hj).2)
      (fun j hj => ⟨Nat.mul_pos (by positivity) (hb j hj).1.pos, by
        have := hQT j hj; omega⟩)
      (fun j hj => by
        refine le_trans ?_ (hQlo j hj)
        calc X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * L * (X0 * 2 ^ W) := Nat.le_mul_of_pos_left _ (by omega))
      (fun j hj u hu => by
        refine ⟨(hlineu _ u hu).1, lt_of_lt_of_le (hlineu _ u hu).2 ?_⟩
        have h1 : 4 * L ^ 2 ≤ 4 * L ^ 2 * b j := Nat.le_mul_of_pos_right _ (hb j hj).1.pos
        exact_mod_cast h1)
      (fun j hj => by
        have h1 := card_line_diff L ((cl (r + 1) + j : ℕ) : ZMod L)
        have h2 := hQlo j hj
        calc 4 * X0 * (diffSet (lineSet L ((cl (r + 1) + j : ℕ) : ZMod L))).card * 2 ^ W
            ≤ 4 * X0 * (4 * L) * 2 ^ W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ = 8 * (2 * L * (X0 * 2 ^ W)) := by ring
          _ ≤ 10 * (4 * L ^ 2 * b j) := Nat.mul_le_mul (by norm_num) h2)
  set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
  -- the two stages of `exists_stage`
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  set τ' : ℕ → ℕ → ℕ → ℝ := fun g j k => τ (g - cl r) (j - cl (r + 1)) k with hτ'
  obtain ⟨s0, s_h, s_W, s_n, s_S, s_T, s_P, s_M, -, -, -, s_Cv, -, s_U, s_X, s_rad, s_dir,
    s_lab, -, -, s_frac, off1, -, s_jL, s_jA, s_jS, s_sec, s_b, s_ρ, s_Aq⟩ :=
    hg0 h hh0 (fun _ _ => 0) τ' ordOf (fun _ _ => Nat.zero_le _)
  obtain ⟨t0, t_h, t_W, t_n, t_S, t_T, t_P, t_M, -, t_ε, t_η, -, t_shift, t_U, t_X, t_rad,
    t_dir, t_lab, -, -, -, -, off2, t_jL, t_jA, t_jS, t_sec, t_b, t_ρ, t_Aq⟩ :=
    hg1 (h + W) (by omega) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0)
      (fun _ _ => Nat.zero_le _)
  have es_X : s0.X0 = X0 := s_X
  have es_Aq : s0.Aq = Aq := s_Aq
  -- the older stage
  have hshb : ∀ i < n, ∀ w, shift' i w ≤ 8 * L * (X0 * 2 ^ W) := by
    intro i hi w
    have := hsh i hi w
    simp only [hshift', hi, ite_true]
    omega
  have hupS : ∀ i < s0.n, ∀ w, ∀ x < s0.X0, 2 * (a i * x + shift' i w) < s0.Aq := by
    intro i hi w x hx
    rw [s_n] at hi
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
  set s : Stage := s0.restep a shift' (by rw [es_X, s_n]; exact fun i hi => (haR i hi).1)
    (by rw [s_n]; exact hacop) hupS with hsdef
  -- the younger stage
  set X' := X1 / (4 * L) with hX'
  have et_X : t0.X0 = X1 := t_X
  have hX'1 : 1 ≤ X' := by
    rw [hX', Nat.le_div_iff_mul_le (by omega)]
    omega
  have hX'mul : X' * (4 * L) ≤ X1 := Nat.div_mul_le_self _ _
  have hX'lo : X1 ≤ 8 * L * X' := by
    have h1 := (div_bounds X1 (4 * L) (by omega)).2
    rw [← hX'] at h1
    have h2 : (X' + 1) * (4 * L) = 4 * L * X' + 4 * L := by ring
    have h3 : 4 * L ≤ 4 * L * X' := Nat.le_mul_of_pos_right _ hX'1
    have h4 : 8 * L * X' = 4 * L * X' + 4 * L * X' := by ring
    omega
  have hX'Y : X' ≤ Y := by
    rw [hY, Nat.le_div_iff_mul_le (by omega)]
    have h1 : X' * (2 * L) * 2 = X' * (4 * L) := by ring
    omega
  have hbL : ∀ j < n, L * b j ≤ 2 * X1 := by
    intro j hj
    have h1 := (hbF j hj).2
    have h2 : 2 * L * b j = 2 * (L * b j) := by ring
    omega
  have hUt : t0.U₂ * (4 * L ^ 2) ≤ 4 ^ t0.h := by
    rw [t_U, t_h]
    refine le_trans ?_ (le_trans hsq0 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h1 : 4 * L ^ 2 ≤ 64 * (X0 * X0) := by
      have h2 : L ^ 2 ≤ X0 * X0 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    calc U * (4 * L ^ 2) ≤ U * (64 * (X0 * X0)) := Nat.mul_le_mul_left _ h1
      _ = 64 * U * (X0 * X0) := by ring
  have hupT : ∀ i < t0.n, ∀ w : ℕ, ∀ x < X', 2 * (b i * x + (fun _ _ => 0 : ℕ → ℕ → ℕ) i w) <
      4 ^ t0.h / (t0.U₂ * (4 * L ^ 2)) + 1 := by
    intro i hi w x hx
    rw [t_n] at hi
    rw [t_U, t_h]
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    have h1 : 4 * L * x ≤ X1 := by
      refine le_trans ?_ hX'mul
      rw [mul_comm X']; exact Nat.mul_le_mul_left _ hx.le
    have h2 := hbL i hi
    calc 2 * (b i * x + 0) * (U * (4 * L ^ 2))
        = 2 * U * ((L * b i) * (4 * L * x)) := by ring
      _ ≤ 2 * U * ((2 * X1) * X1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      _ = 4 * U * (X1 * X1) := by ring
      _ ≤ 64 * U * (X1 * X1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ 4 ^ (h + W) := hsq1
  have hvol1 : 2 ^ (h + W) ≤ 512 * K * (n * 1 * X' * P * L) := by
    have h1 : 2 ^ (h + W) < (X1 + 1) * D := (div_bounds (2 ^ (h + W)) D hD).2
    have h2 : (X1 + 1) * D ≤ 2 * X1 * D := Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * X1 * D ≤ 2 * (8 * L * X') * D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX'lo)
    have h4 : 2 * (8 * L * X') * D = 512 * (p * (X' * P * L)) := by rw [hDdef]; ring
    have h5 : p * (X' * P * L) ≤ K * n * (X' * P * L) := Nat.mul_le_mul_right _ hK
    have h6 : 512 * (K * n * (X' * P * L)) = 512 * K * (n * 1 * X' * P * L) := by ring
    omega
  have hvol2 : n * 1 * X' * P * L ≤ 512 * K * 2 ^ (h + W) := by
    have h1 : X1 * D ≤ 2 ^ (h + W) := Nat.div_mul_le_self _ _
    have h2 : n * 1 * X' * P * L ≤ p * (X' * (4 * L)) * P := by
      have : n * 1 * X' * P * L = n * (X' * L) * P := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_left _ (by omega)))
    have h3 : p * (X' * (4 * L)) * P ≤ p * X1 * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX'mul)
    have h4 : p * X1 * P ≤ X1 * D := by
      have : X1 * D = 32 * (p * X1 * P) := by rw [hDdef]; ring
      omega
    have h5 : 2 ^ (h + W) ≤ 512 * K * 2 ^ (h + W) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hCvpos : (0 : ℝ) < 512 * (K : ℝ) := by
    have : (0 : ℝ) < K := by exact_mod_cast hKpos
    positivity
  set t : Stage := t0.addLine t_T t_jL t_jA t_jS (cl (r + 1)) L (by rw [t_n]; have := hclp (r + 1); omega) X' b (fun _ _ => 0)
    (512 * (K : ℝ)) hCvpos hX'1 (by rw [et_X]; exact le_trans (Nat.div_le_self _ _) le_rfl)
    (by rw [t_n]; exact fun i hi => le_trans hX'Y (hb i hi).2.1.le)
    (by
      rw [t_n]
      exact fun i hi j hj hij => (Nat.coprime_primes (hb i hi).1 (hb j hj).1).2
        (fun e => hij (hbinj i hi j hj e)))
    hUt hupT
    (by rw [t_h, t_n, t_S, t_P]; exact_mod_cast hvol1)
    (by rw [t_h, t_n, t_S, t_P]; exact_mod_cast hvol2) with htdef
  have hsfrac : s.frac = 1 / n + 2 * ε := s_frac
  have htfrac : t.frac = 1 / n + 1 / n + 2 * ε := by
    have e : t.frac = 1 / t0.n + (if t0.S = 1 then (0 : ℝ) else 1 / t0.S) + 1 / t0.n + 2 * t0.ε :=
      rfl
    rw [e, t_n, t_S, t_ε]
    simp
  refine ⟨s, t, s_h, t_h, s_W, t_W, s_n, t_n, rfl, s_Cv, rfl, hsfrac, htfrac,
    fun μ μ' ν ν' hc hc' hsum => ?_⟩
  -- the lower layouts
  have eP : s.P = P := s_P
  have eM : s.M = M := s_M
  have hs0 : LayoutCore p s.P s.M d (cl r) s := by
    rw [eP, eM]
    exact
      { hP := s_P, hM := s_M, hS := s_S, hT := s_T, hU := s_U, hrad := s_rad, hdir := s_dir,
        hlab := s_lab, hjL := s_jL, hjA := s_jA, hjS := s_jS,
        hsec := fun i => congrFun s_sec i, hb := s_b,
        hρ := by
          show s0.ρ = stageDelta / (2 * M * 2 ^ s0.W)
          rw [s_ρ, s_W] }
  have htc : LayoutCore p P M d (cl (r + 1)) t0 :=
    { hP := t_P, hM := t_M, hS := t_S, hT := t_T, hU := t_U, hrad := t_rad, hdir := t_dir,
      hlab := t_lab, hjL := t_jL, hjA := t_jA, hjS := t_jS,
      hsec := fun i => congrFun t_sec i, hb := t_b, hρ := by rw [t_ρ, t_W] }
  have hs : OlderStage p s.P s.M d (cl r) (simpleRad p s.P) 2 s (fun _ _ => 0) := by
    have := hs0.older
    exact this
  have ht : YoungerStage p s.P s.M d (cl (r + 1)) (4 * L ^ 2) s.U₂ (simpleRad p s.P) 2 t
      (fun ν => t.digit ν 3) (fun _ _ => 0) := by
    have eU : s.U₂ = t0.U₂ := by
      show s0.U₂ = t0.U₂
      rw [s_U, t_U]
    rw [eP, eM, eU]
    exact YoungerStage.addLine t0 _ _ _ _ (cl (r + 1)) L _ X' b _ _ _ _ _ _ _ _ _ _ _ htc
  have htW : t.W = s.W := by
    show t0.W = s0.W
    rw [t_W, s_W]
  have htn : t.n = s.n := by
    show t0.n = s0.n
    rw [t_n, s_n]
  have hsn : s.n = n := s_n
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hshs : ∀ i < n, s.shift i = shift i := by
    intro i hi
    funext w
    show shift' i w = shift i w
    simp only [hshift', hi, ite_true]
  have hsW : s.W = W := s_W
  have hsX : s.X0 = X0 := es_X
  have hsA : s.Aq = Aq := es_Aq
  refine Stage.crs_inj_of s t p (cl r) (cl (r + 1)) hp3 d (4 * L ^ 2) (fun ν => t.digit ν 3)
    (fun j => lineSet L ((cl (r + 1) + j : ℕ) : ZMod L)) (simpleRad p s.P) 2 (fun _ _ => 0) (fun _ _ => 0) hs ht
    (fun _ _ _ _ _ _ _ _ _ _ _ k h1 h2 => by omega) htW.ge htn (by rw [hsn]; exact hclp r)
    (by rw [hsn]; exact hclp _) (by rw [hsn]; exact hcld r (r + 1) (by omega)) (hdet' _ eP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ m wordE idxE levE τ (by rw [hsW]; exact hlev) (by rw [hsX]; exact hidx)
    hdist (by rw [hsW, hsX]; exact hcomp) (by rw [hsn]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [hsn]
    exact fun j hj => Nat.mul_pos (by positivity) (hb j hj).1.pos
  · rw [hsn]
    exact fun i hi j hj => (hunit i hi j hj).1
  · rw [hsn, hsX]
    exact fun i hi j hj => (hunit i hi j hj).2
  · rw [hsn, hsX]
    intro j hj
    refine le_trans ?_ (hQlo j hj)
    calc X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 * L * (X0 * 2 ^ W) := Nat.le_mul_of_pos_left _ (by omega)
  · rw [hsn]
    intro j hj u hu
    refine ⟨(hlineu _ u hu).1, lt_of_lt_of_le (hlineu _ u hu).2 ?_⟩
    have h1 : 4 * L ^ 2 ≤ 4 * L ^ 2 * b j := Nat.le_mul_of_pos_right _ (hb j hj).1.pos
    exact_mod_cast h1
  · intro ν hν
    exact (Stage.addLine_digit_mem t0 _ _ _ _ (cl (r + 1)) L _ X' b _ _ _ _ _ _ _ _ _ _ _ hν).1
  · -- the word scale
    intro μ ν av bv hav hμ hbv hν
    have q := s.mem_marks.1 hμ
    have q' := t.mem_marks.1 hν
    have hi : μ.1.1 < n := hsn ▸ q.1
    have hj : ν.1.1 < n := by
      have := q'.1
      rwa [htn, hsn] at this
    have hr4 := (Stage.addLine_digit_mem t0 _ _ _ _ (cl (r + 1)) L _ X' b _ _ _ _ _ _ _ _ _ _ _
      (⟨bv, hbv, hν⟩ : t.Valid ν)).2
    change t.digit ν 3 < 4 * L ^ 2 at hr4
    have hx : μ.2.2.1 < X0 := hsX ▸ q.2.2.2.1
    have hy : ν.2.2.1 < X' := q'.2.2.2.1
    have hav' : av < W := hsW ▸ hav
    have hw : 2 * μ.2.1 < 3 * 4 ^ av := q.2.2.1.2
    have h4a : 4 * 4 ^ av ≤ 4 ^ W := by
      calc 4 * 4 ^ av = 4 ^ (av + 1) := by ring
        _ ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) hav'
    have h8w : 8 * μ.2.1 < 3 * 4 ^ W := by omega
    have hUA : U * Aq ≤ 2 * 4 ^ h := by
      have := s0.hAq_le
      rwa [s_U, es_Aq, s_h] at this
    have hBq : 4 ^ (h + W) ≤ U * (4 * L ^ 2 * t.Aq) := by
      have e : t.U₂ = U * (4 * L ^ 2) := by
        show t0.U₂ * (4 * L ^ 2) = _
        rw [t_U]
      have := t.hAq_ge
      rw [e, show t.h = h + W from t_h] at this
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
    have e3 : t.digit ν 3 ≤ X1 * X1 := by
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
    have hrest : a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1) ≤ 6 * (X1 * X1) := by omega
    have hUrest : 64 * (U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1))) ≤ 6 * Z4 := by
      calc _ ≤ 64 * (U * (6 * (X1 * X1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest)
        _ = 6 * (64 * U * (X1 * X1)) := by ring
        _ ≤ 6 * Z4 := Nat.mul_le_mul_left _ hsq1
    show s.Aq * μ.2.1 + a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
      4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + 0) < 4 * L ^ 2 * t.Aq
    rw [hsA, add_zero]
    refine Nat.lt_of_mul_lt_mul_left (a := U) ?_
    have e : U * (Aq * μ.2.1 + a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1)) = U * Aq * μ.2.1 +
        U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
          4 * L ^ 2 * (b ν.1.1 * ν.2.2.1)) := by ring
    rw [e]
    have : 0 < Z4 := by positivity
    generalize U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
      4 * L ^ 2 * (b ν.1.1 * ν.2.2.1)) = R at hUrest ⊢
    generalize U * (4 * L ^ 2 * t.Aq) = B at hBq ⊢
    generalize U * Aq * μ.2.1 = A' at h1 ⊢
    omega
  · rw [hsn]
    intro i hi j hj k hk k' hk' hne hobs
    rw [hshs i hi] at hobs
    rw [show s.Aq = Aq from hsA] at hobs
    exact hτsep i hi j hj k hk k' hk' hne hobs
  · rw [hsn]
    intro i hi j hj k hk z'
    have := off1 i hi (cl (r + 1) + j) (Nat.le_add_right _ _) (by omega) (wordE k) (idxE k) z'
    simp only [hτ', hord k hk, Nat.add_sub_cancel_left] at this
    exact this
  · intro j hj σ hσ i hi w x z'
    obtain rfl : σ = 0 := by
      have : t.S = 1 := htc.hS
      omega
    rw [htn, hsn] at hj
    rw [hsn] at hi
    exact off2 j hj (cl r + i) (Nat.le_add_right _ _) (by omega) w x z'

end CillerueloQuasiSidon
