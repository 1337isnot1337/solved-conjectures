import Conjectures.CillerueloQuasiSidon.StageTwoLineLayout
import Conjectures.CillerueloQuasiSidon.StageLineInsData
import Mathlib.Tactic

/-!
# The younger stage of the insertion of a line over four positions exists

`ClassData.twoLineStage`: from class data, for every large level `h` and any shifts `shift`,
`τ`, `ordOf`, there is a five-position stage `s` (a `TwoLineLayout` stage) at level `h + W` with
`X0 = ⌊2^{h+W}/(32p(4QP)(4L))⌋`, steps `stepFun n ⌊⌊2^h/(32p(4QP))⌋ 2^W/(2L)⌋`, the given shifts, the
offsets of `τ` towards the class `c₁` and the accuracy towards the class `c` of the older stage.
These are the hypotheses on the younger stage of `exists_line_insertion`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem ClassData.twoLineStage {p P M Z Q L : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact P.Prime] [Fact Q.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W)
    (hp3 : 3 ≤ p) (hK : p ≤ K * n)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (c' c₁ c : ℕ) (h0 : c' + n ≤ p) (h1 : c₁ + n ≤ p) (h2 : c + n ≤ p) (hcL : c' + n ≤ L)
    (d1 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₁ (c₁ + n)))
    (d2 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c (c + n)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c (c + n))) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L))) ^ 2) →
      ∃ s : Stage, s.h = h + W ∧ s.W = W ∧ s.n = n ∧ s.Z = Z ∧ s.ε = ε ∧
        TwoLineLayout p P M d c' Q L (Stage.planeDigit Q dQ) s ∧
        s.X0 = 2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L)) ∧
        s.step = stepFun n (2 ^ h / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)) ∧
        s.shift = shift ∧ s.Cv = 1024 * (K : ℝ) ∧ s.frac = 1 / n + 1 / n + 1 / n + 2 * ε ∧
        s.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
        (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (c' + i) j (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        (∀ j < n, ∀ i < n, ∀ w x (z : Fin s.Z),
          Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
          Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).2.val : ℝ) / s.P -
            ((z.val : ℕ) : ℝ) / s.M) s.ρ) := by
  classical
  have hLp : L.Prime := Fact.out
  have hLpos : 0 < L := hLp.pos
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hQpos : 0 < Q := (Fact.out : Q.Prime).pos
  have hppos : 0 < p := by omega
  set D := 32 * p * (4 * Q * P) with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨g₁, hg₁⟩ := hC.lineBase hW3 hp3 hK hdetQ c' c₁ c h0 h1 h2 d1 d2 d3
  obtain ⟨g₂, hb⟩ := boundary_hyps_large W n p (4 * Q * P) hW3 hD
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C := 2 * L * N₀ + 4 * L + 1 with hCdef
  refine ⟨g₁ + g₂ + D * C, fun h hh shift τ ordOf hshift => ?_⟩
  set X0 := 2 ^ h / D with hX0
  set X1 := 2 ^ (h + W) / D with hX1
  have hCX : C ≤ X0 := (Nat.le_div_iff_mul_le hD).2
    (by rw [mul_comm]; exact le_trans (by omega) (Nat.lt_two_pow_self).le)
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
  set a := 2 ^ (h + W) / (D * (4 * L)) with ha
  have haX : a = X1 / (4 * L) := by rw [ha, hX1, Nat.div_div_eq_div_mul]
  have haB : a * (4 * L) ≤ X1 := by rw [haX]; exact Nat.div_mul_le_self _ _
  have ha1 : 1 ≤ a := by
    rw [haX, Nat.le_div_iff_mul_le (by omega)]
    have : 4 * L ≤ X0 := by omega
    omega
  set Y := X0 * 2 ^ W / (2 * L) with hY
  have hYN : N₀ ≤ Y := by
    rw [hY, Nat.le_div_iff_mul_le (by omega)]
    calc N₀ * (2 * L) = 2 * L * N₀ := by ring
      _ ≤ X0 := by omega
      _ ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
  have hYA : Y * (2 * L) ≤ X1 := le_trans (Nat.div_mul_le_self _ _) hmul
  have haY : a ≤ Y := by
    rw [haX, hY]
    calc X1 / (4 * L) ≤ (2 * (X0 * 2 ^ W)) / (4 * L) := Nat.div_le_div_right hX1up
      _ = (X0 * 2 ^ W) / (2 * L) := by
        rw [show 4 * L = 2 * (2 * L) by ring]
        exact Nat.mul_div_mul_left _ _ (by norm_num)
  obtain ⟨hstep, hinj⟩ := stepFun_spec (hN₀ Y hYN)
  obtain ⟨b1, -, -, -⟩ := hb (h + W) (by omega)
  obtain ⟨st, e_h, e_W, e_n, e_Z, e_ε, e_X, lay, off1, off2, e_Aq, e_Cv, e_frac⟩ :=
    hg₁ (h + W) (by omega) τ ordOf
  have hn2 : 2 ≤ n := e_n ▸ st.hn
  have hcL' : c' + st.n ≤ L := by rw [e_n]; exact hcL
  have hsh : ∀ i w, shift i w ≤ a ^ 2 := by simpa [ha] using hshift
  have hsq : X1 * D * (X1 * D) ≤ 4 ^ (h + W) := by
    have h1 := Nat.div_mul_le_self (2 ^ (h + W)) D
    have h4 : (4 : ℕ) ^ (h + W) = 2 ^ (h + W) * 2 ^ (h + W) := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul h1 h1
  set U := 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) with hUdef
  have hDD : D * D = 256 * U := by rw [hDdef, hUdef]; ring
  have hstU : st.U₂ = U := by rw [lay.hU]
  have hUL : st.U₂ * (4 * L ^ 2) ≤ 4 ^ st.h := by
    rw [hstU, e_h]
    have : 0 < X1 := by omega
    have h5 : 256 * U * (X1 * X1) ≤ 4 ^ (h + W) := by
      calc 256 * U * (X1 * X1) = X1 * D * (X1 * D) := by rw [← hDD]; ring
        _ ≤ _ := hsq
    have hLX : L ≤ X1 := by omega
    calc U * (4 * L ^ 2) = U * (4 * (L * L)) := by ring
      _ ≤ U * (4 * (X1 * X1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hLX hLX))
      _ ≤ 256 * U * (X1 * X1) := by
        have : 0 ≤ U * (X1 * X1) := Nat.zero_le _
        calc U * (4 * (X1 * X1)) = 4 * (U * (X1 * X1)) := by ring
          _ ≤ 256 * (U * (X1 * X1)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = _ := by ring
      _ ≤ _ := h5
  have hup : ∀ i < st.n, ∀ w, ∀ x < a,
      2 * (stepFun n Y i * x + shift i w) < 4 ^ st.h / (st.U₂ * (4 * L ^ 2)) + 1 := by
    intro i hi w x hx
    rw [e_n] at hi
    rw [hstU, e_h]
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    have e1 : stepFun n Y i * x ≤ 4 * Y * a :=
      Nat.mul_le_mul (le_trans (hstep i hi).2.2 le_rfl) hx.le
    have e2 : (4 * Y * a) * (8 * L * L) ≤ 4 * (X1 * X1) := by
      calc (4 * Y * a) * (8 * L * L) = 4 * ((Y * (2 * L)) * (a * (4 * L))) := by ring
        _ ≤ 4 * (X1 * X1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hYA haB)
    have e3 : a * a * (8 * L * L) ≤ X1 * X1 := by
      calc a * a * (8 * L * L) ≤ a * a * (16 * L * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = (a * (4 * L)) * (a * (4 * L)) := by ring
        _ ≤ X1 * X1 := Nat.mul_le_mul haB haB
    have e4 : (stepFun n Y i * x + shift i w) * (8 * L * L) ≤ 5 * (X1 * X1) := by
      have : shift i w ≤ a * a := by have := hsh i w; rw [sq] at this; exact this
      calc (stepFun n Y i * x + shift i w) * (8 * L * L)
          ≤ (4 * Y * a + a * a) * (8 * L * L) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add e1 this)
        _ = (4 * Y * a) * (8 * L * L) + a * a * (8 * L * L) := by ring
        _ ≤ 5 * (X1 * X1) := by omega
    have h5 : 256 * U * (X1 * X1) ≤ 4 ^ (h + W) := by
      calc 256 * U * (X1 * X1) = X1 * D * (X1 * D) := by rw [← hDD]; ring
        _ ≤ _ := hsq
    calc 2 * (stepFun n Y i * x + shift i w) * (U * (4 * L ^ 2))
        = ((stepFun n Y i * x + shift i w) * (8 * L * L)) * U := by ring
      _ ≤ (5 * (X1 * X1)) * U := Nat.mul_le_mul_right _ e4
      _ ≤ 256 * U * (X1 * X1) := by
        calc (5 * (X1 * X1)) * U = 5 * (U * (X1 * X1)) := by ring
          _ ≤ 256 * (U * (X1 * X1)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = _ := by ring
      _ ≤ _ := h5
  have hprodb : (∏ k ∈ range st.T, (st.b k : ℝ)) = Q := by
    rw [lay.hT]
    simp [lay.hb]
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with e | e
    · rw [e, zero_mul] at hK; omega
    · exact e
  have hvl : 2 ^ (h + W) < (a + 1) * (D * (4 * L)) :=
    (div_bounds (2 ^ (h + W)) (D * (4 * L)) (by positivity)).2
  have hvu : a * (D * (4 * L)) ≤ 2 ^ (h + W) :=
    (div_bounds (2 ^ (h + W)) (D * (4 * L)) (by positivity)).1
  have hvol1 : 2 ^ (h + W) ≤ 1024 * K * (n * 1 * a * P * (Q * L)) := by
    have h3 : 2 * a * (D * (4 * L)) = 1024 * (p * (a * P * (Q * L))) := by rw [hDdef]; ring
    have h4 : p * (a * P * (Q * L)) ≤ K * n * (a * P * (Q * L)) := Nat.mul_le_mul_right _ hK
    have h5 : 1024 * K * (n * 1 * a * P * (Q * L)) = 1024 * (K * n * (a * P * (Q * L))) := by ring
    have h6 : (a + 1) * (D * (4 * L)) ≤ 2 * a * (D * (4 * L)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hvol2 : n * 1 * a * P * (Q * L) ≤ 1024 * K * 2 ^ (h + W) := by
    have h1 : n * 1 * a * P * (Q * L) ≤ a * (D * (4 * L)) := by
      have e1 : n * 1 * a * P * (Q * L) = n * (a * P * (Q * L)) := by ring
      have e2 : a * (D * (4 * L)) = 512 * p * (a * P * (Q * L)) := by rw [hDdef]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ (h + W) ≤ 1024 * K * 2 ^ (h + W) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hCvpos : (0 : ℝ) < 1024 * (K : ℝ) := by
    have : (0 : ℝ) < K := by exact_mod_cast hKpos
    positivity
  have hXstep : ∀ i < st.n, a ≤ stepFun n Y i := by
    rw [e_n]; exact fun i hi => le_trans haY (hstep i hi).2.1.le
  have hcop : ∀ i < st.n, ∀ j < st.n, i ≠ j →
      Nat.Coprime (stepFun n Y i) (stepFun n Y j) := by
    rw [e_n]
    exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
      (fun e => hij (hinj i hi j hj e))
  have hX0le : a ≤ st.X0 := by
    rw [e_X]
    calc a ≤ X1 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) haB
      _ = _ := rfl
  have hvol_ge : (2 : ℝ) ^ st.h ≤ 1024 * (K : ℝ) *
      ((st.n : ℝ) * st.S * (a : ℝ) * st.P * ((∏ k ∈ range st.T, (st.b k : ℝ)) * L)) := by
    rw [hprodb, e_n, lay.hS, lay.hP, e_h]; exact_mod_cast hvol1
  have hvol_le : (st.n : ℝ) * st.S * (a : ℝ) * st.P * ((∏ k ∈ range st.T, (st.b k : ℝ)) * L) ≤
      1024 * (K : ℝ) * 2 ^ st.h := by
    rw [hprodb, e_n, lay.hS, lay.hP, e_h]; exact_mod_cast hvol2
  refine ⟨st.appendLine c' L hcL' a (stepFun n Y) shift (1024 * (K : ℝ)) hCvpos (by omega) hX0le
    hXstep hcop hUL hup hvol_ge hvol_le, e_h, e_W, e_n, e_Z, e_ε,
    Stage.appendLine_twoLineLayout st lay hcL' _ _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, ?_,
    ?_, off1,
    fun j hj i hi w x z => off2 j hj (c + i) (by omega) (by omega) w x z⟩
  swap
  · show 4 ^ st.h / (st.U₂ * (4 * L ^ 2)) + 1 = _
    rw [hstU, e_h]
  have hf := e_frac
  simp only [Stage.frac] at hf
  show 1 / (st.n : ℝ) + (if st.S = 1 then (0 : ℝ) else 1 / (st.S : ℝ)) + (st.η + 1 / (st.n : ℝ)) +
    2 * st.ε = 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε
  rw [lay.hS, e_n, e_ε] at *
  simp only [ite_true] at hf ⊢
  linarith

/-- **The younger five-position stage and the older stage of the insertion, from class data.**
For every large level `h`, shifts, `τ`, `ordOf` and every system `cc` of large primes there are the
younger stage `s` (`TwoLineLayout`, level `h + W`, offsets of `τ` towards the class `c₁`) and the
older stage `r` (`LineTarget`, level `h`, accuracy towards the class `c₂`) with the sum injective
on the retained pairs of `Stage.Crs r s`. -/
theorem exists_line_insertion_pair (p P Q L M Z W n K c c' c₁ c₂ : ℕ) [Fact p.Prime]
    [Fact P.Prime] [Fact Q.Prime] [Fact L.Prime] (hp3 : 3 ≤ p) (ε : ℝ) (d dQ : ℕ → ℤ × ℤ)
    (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W) (hK : p ≤ K * n)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hn : 2 ≤ n) (hcpc : c + n ≤ p) (hcpc' : c' + n ≤ p) (hcp₁ : c₁ + n ≤ p)
    (hcp₂ : c₂ + n ≤ p) (hcL : c' + n ≤ L)
    (hdisj : Disjoint (Set.Ico c (c + n)) (Set.Ico c' (c' + n)))
    (hd1 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₁ (c₁ + n)))
    (hd2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (hd3 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₂ (c₂ + n)))
    (hd4 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c (c + n)))
    (hWn : 448 * n * n ≤ 2 ^ W) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L))) ^ 2) →
      ∀ cc : ℕ → ℕ, (∀ l < n, (cc l).Prime ∧ (2 * L) ^ 2 * n.factorial < cc l ∧
        32 * n * n ≤ cc l) →
      ∃ s r : Stage, s.h = h + W ∧ s.W = W ∧ s.n = n ∧ s.shift = shift ∧
        s.Cv = 1024 * (K : ℝ) ∧ s.frac = 1 / n + 1 / n + 1 / n + 2 * ε ∧ s.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧ s.X0 =
          2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L)) ∧
        s.step = stepFun n (2 ^ h / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)) ∧
        TwoLineLayout p P M d c' Q L (Stage.planeDigit Q dQ) s ∧
        (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (c' + i) j (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 512 * (K : ℝ) ∧
        r.frac = 1 / n + 1 / n + 2 * ε ∧ LineTarget p P M Z Q d dQ n c c₂ cc r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
  obtain ⟨g, hg⟩ := hC.twoLineStage (Q := Q) (L := L) (dQ := dQ) hW3 hp3 hK hdetQ c' c₁ c hcpc'
    hcp₁ hcpc hcL hd1 hdisj.symm hd4
  obtain ⟨H, hH⟩ := exists_line_insertion_of_classData p P Q L M Z W n K c c' c₂ hp3 ε d dQ hC hW3
    hK hdet hdetQ hn hcpc hcpc' hcp₂ hdisj hd2 hd3 hWn
  refine ⟨max g H, fun h hh shift τ ordOf hsh cc hcc => ?_⟩
  obtain ⟨s, s_h, s_W, s_n, -, -, lay, s_X, s_step, s_shift, s_Cv, s_frac, s_Aq, off1, off2⟩ :=
    hg h (le_trans (le_max_left _ _) hh) shift τ ordOf hsh
  obtain ⟨r, hr⟩ := hH h (le_trans (le_max_right _ _) hh) s s_h s_W s_n lay s_X s_step
    (fun i hi w => s_shift ▸ s_X ▸ hsh i w) off2 cc hcc
  exact ⟨s, r, s_h, s_W, s_n, s_shift, s_Cv, s_frac, s_Aq, s_X, s_step, lay, off1, hr⟩

end CillerueloQuasiSidon
