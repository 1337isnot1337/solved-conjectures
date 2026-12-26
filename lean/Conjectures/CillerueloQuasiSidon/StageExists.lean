import Conjectures.CillerueloQuasiSidon.StageMarks
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Conjectures.CillerueloQuasiSidon.PlaneOffsets
import Conjectures.CillerueloQuasiSidon.CrossArith
import Conjectures.CillerueloQuasiSidon.RolesFinal

/-!
# Concrete stages: the layout of one generation (positions.md)

`exists_stage` constructs a `Stage` (the record of `StageMarks`, with all its arithmetic fields) of
the layout of one generation of positions.md without inserted lines: three lower positions (the
principal label as the point `(x, x^2)` of `𝔽_p^2` packed in radix `(2p)^2`, the active plane in
radix `(2P)^2`, and the secondary label position of radix `1`), `n` labels
`x = c + i`, `i < n`, in the class `[c, c + n)` of `[0, p)`, and no further positions.

For given width `W`, accuracy `ε` and odd prime `p`, it provides one plane prime `P`, one code
`(M, Z)` and one family of directions `d` for all stages of the generation. Then for every class
`[c, c + n)` with `p ≤ K n`, for neighbouring classes `[c₁, c₁ + n₁)` (the younger stage) and
`[c₂, c₂ + n₂)` (the older stage), all pairwise disjoint, every bound `B` on the shifts and every
large first level `h`, and every family of shifts `shift i w < B`, numbers `τ` and enumeration
`ordOf` of the old inputs, a stage exists with the shifts `shift`, `Cv = 64 K`, directions
`d_{c+i}` and
* the in-stage offsets of the coding lemma towards partners of its own class (`hoffX`, `hoffY`);
* the offsets of planes.md towards the younger class: in the basis `(d_{c+i}, d_j)` the offset is
  near `((z + τ_{c+i, j, ordOf w x}) / M, 0)`;
* the offsets towards the older class: in the basis `(d_j, d_{c+i})` the offset is near `(0, z / M)`.

These are the offset hypotheses `hoffC` of `cross_inj`. The parameters of the stage come from
`roles_coding_lemma`, `exists_plane_offsets` (directions for all `p` labels, with one target per
partner label), `many_primes` (`n` coprime prime steps in `(X0, 4 X0]`) and
`X0 = ⌊2^h / (32 p P)⌋`.

What this does not give (the relation `Stage.Crs` and its injectivity are in `StageCrs`, `StageInj`):
the boundaries with an
inserted line position (`F₂ > 1`), the change of the active plane, the boundaries of the stage with
two labels, the consolidation, and the schedule of positions.md. Growth of the number of labels `n` happens between
generations, not between stages of one generation.
-/

open Finset

namespace CillerueloQuasiSidon


section arith

/-- `X0 = ⌊2^h / D⌋`: `X0 * D ≤ 2^h < (X0 + 1) * D`. -/
lemma div_bounds (a D : ℕ) (hD : 0 < D) : a / D * D ≤ a ∧ a < (a / D + 1) * D := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have h1 := Nat.div_add_mod a D
  have h2 := Nat.mod_lt a hD
  nlinarith

/-- The radices of the simplest layout. -/
def simpleRad (p P : ℕ) (k : ℕ) : ℕ := if k = 0 then 4 * p ^ 2 else if k = 1 then 4 * P ^ 2 else 1

lemma prod_simpleRad (p P : ℕ) : ∏ k ∈ range 3, simpleRad p P k = 16 * p ^ 2 * P ^ 2 := by
  simp [simpleRad, Finset.prod_range_succ]; ring

/-- The radices with a secondary label position `jS` of radix `RS`, the positions between `1` and
`jS` being trivial. -/
def secRad (p P jS RS k : ℕ) : ℕ :=
  if k = 0 then 4 * p ^ 2 else if k = 1 then 4 * P ^ 2 else if k = jS then RS else 1

lemma prod_secRad (p P jS RS : ℕ) (hjS : 2 ≤ jS) :
    ∏ k ∈ range (jS + 1), secRad p P jS RS k = 16 * p ^ 2 * P ^ 2 * RS := by
  have key : ∀ m, 2 ≤ m → m ≤ jS → ∏ k ∈ range m, secRad p P jS RS k = 16 * p ^ 2 * P ^ 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      simp [secRad, Finset.prod_range_succ]; ring
    | succ m hm ih =>
      intro h
      rw [Finset.prod_range_succ, ih (by omega)]
      have h0 : m ≠ 0 := by omega
      have h1 : m ≠ 1 := by omega
      have h2 : m ≠ jS := by omega
      simp [secRad, h0, h1, h2]
  have h0 : jS ≠ 0 := by omega
  have h1 : jS ≠ 1 := by omega
  rw [Finset.prod_range_succ, key jS hjS le_rfl]
  simp [secRad, h0, h1]

/-- `n` distinct primes in `(X0, 4 X0]`, as a function of the index. -/
lemma exists_prime_steps (n X0 : ℕ) (h : n ≤ ((Ioc X0 (4 * X0)).filter Nat.Prime).card) :
    ∃ step : ℕ → ℕ, (∀ i < n, (step i).Prime ∧ X0 < step i ∧ step i ≤ 4 * X0) ∧
      ∀ i < n, ∀ j < n, step i = step j → i = j := by
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq h
  set emb := t.orderEmbOfFin htc with hemb
  refine ⟨fun i => if hi : i < n then emb ⟨i, hi⟩ else 0, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · simp only [hi, dite_true]
    have := ht (t.orderEmbOfFin_mem htc ⟨i, hi⟩)
    simp only [mem_filter, mem_Ioc] at this
    exact ⟨this.2, this.1.1, this.1.2⟩
  · simp only [hi, hj, dite_true] at hij
    have := emb.injective hij
    simpa using this

open scoped Classical in
/-- The canonical steps of a stage: `n` distinct primes in `(X0, 4 X0]`, when they exist. -/
noncomputable def stepFun (n X0 : ℕ) : ℕ → ℕ :=
  if h : n ≤ ((Ioc X0 (4 * X0)).filter Nat.Prime).card then
    (exists_prime_steps n X0 h).choose else fun _ => 0

lemma stepFun_spec {n X0 : ℕ} (h : n ≤ ((Ioc X0 (4 * X0)).filter Nat.Prime).card) :
    (∀ i < n, (stepFun n X0 i).Prime ∧ X0 < stepFun n X0 i ∧ stepFun n X0 i ≤ 4 * X0) ∧
      ∀ i < n, ∀ j < n, stepFun n X0 i = stepFun n X0 j → i = j := by
  simp only [stepFun, h, dite_true]
  exact (exists_prime_steps n X0 h).choose_spec

/-- The level of a word as an element of `Fin W`. -/
def levFin (W : ℕ) (hW : 1 ≤ W) (w : ℕ) : Fin W :=
  if h : Nat.log 4 w < W then ⟨Nat.log 4 w, h⟩ else ⟨0, hW⟩

lemma levFin_eq {W : ℕ} (hW : 1 ≤ W) {a : Fin W} {w : ℕ} (h : IsLevel a w) :
    levFin W hW w = a := by
  have := log_of_isLevel h
  have hl : Nat.log 4 w < W := by rw [this]; exact a.isLt
  simp only [levFin, hl, dite_true]
  ext
  exact this

/-- The target in the coordinates of the partner `j` of the label `i`: the odd code for a younger
partner, the swapped even code for an older one. -/
noncomputable def planeTarget {W H Z M : ℕ} (Xc Yc : Fin W → Fin H → Fin Z → ZMod M × ZMod M)
    (σ τ : Fin H) (i w : ℕ) (a : Fin W) (z : Fin Z) (j : ℕ) : ℝ × ℝ :=
  if i < j then (((Xc a σ z).1.val : ℝ) / M, (((Xc a σ z).2.val : ℝ) + oddFrac a w / 4) / M)
  else (((Yc a τ z).2.val : ℝ) / M, (((Yc a τ z).1.val : ℝ) + evenFrac a w / 4) / M)

end arith

set_option maxHeartbeats 4000000 in
/-- **Concrete stages with a secondary label position.** One plane prime, one code and one family of
`Nd` directions serve stages with any label prime `p`, any class `[c, c + n)` of directions (the label
of `i` being `c + i` modulo `p`) and with any number `S ≤ H` of secondary labels. The secondary label position is
position `jS` (the last one), of radix `RS`, with digits `sd`; `E` is the factor by which the number of
progression indices is divided, `S ≤ E ≤ K' S` and `RS ≤ E²`. `exists_stage` is the case of one
secondary label; `exists_two_label_boundaries` uses it with `jS = 3` and `S > 1`. -/
theorem exists_sec_stage (W : ℕ) (hW : 1 ≤ W) (ε : ℝ) (hε : 0 < ε) (B H Nd : ℕ) :
    ∃ (P M Z : ℕ) (d : ℕ → ℤ × ℤ) (hPp : P.Prime), B < P ∧ 0 < Z ∧ Z ≤ M ∧
    (haveI := Fact.mk hPp; ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0) ∧
    ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n c K : ℕ), 2 ≤ n → n ≤ p → c + n ≤ Nd → p ≤ K * n →
    ∀ (c₁ n₁ c₂ n₂ : ℕ), c₁ + n₁ ≤ Nd → c₂ + n₂ ≤ Nd →
      Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n₁)) →
      Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n₂)) →
      Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)) →
    ∀ (S E K' jS RS : ℕ) (sd : ℕ → ℕ), 1 ≤ S → S ≤ H → S ≤ E → E ≤ K' * S → 2 ≤ jS → 0 < RS →
      RS ≤ E ^ 2 → (∀ i < S, 2 * sd i < RS) →
      (∀ i < S, ∀ j < S, ∀ k < S, ∀ l < S, sd i + sd j = sd k + sd l →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
      (ordOf : ℕ → ℕ → ℕ), (∀ i w, shift i w ≤ (2 ^ h / (32 * p * P * E)) ^ 2) →
      ∃ s : Stage, s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = S ∧ s.T = jS + 1 ∧ s.P = P ∧ s.M = M ∧
        s.Z = Z ∧ s.ε = ε ∧ s.η = 0 ∧ s.Cv = 64 * (K : ℝ) * K' ∧ s.shift = shift ∧
        s.U₂ = 16 * p ^ 2 * P ^ 2 * RS ∧ s.X0 = 2 ^ h / (32 * p * P * E) ∧
        s.rad = secRad p P jS RS ∧ (∀ i, s.dir i = dirZ s.P d (c + i)) ∧
        (∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) ∧
        s.step = stepFun n s.X0 ∧
        (∀ i < n, (s.step i).Prime ∧ s.X0 < s.step i ∧ s.step i ≤ 4 * s.X0) ∧
        s.frac = 1 / n + (if S = 1 then (0 : ℝ) else 1 / S) + 2 * ε ∧
        (∀ i < n, ∀ σ < S, ∀ j, c₁ ≤ j → j < c₁ + n₁ → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        (∀ i < n, ∀ σ < S, ∀ j, c₂ ≤ j → j < c₂ + n₂ → ∀ w x (z : Fin s.Z),
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i σ w x z)).1.val : ℝ) / s.P) s.ρ ∧
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i σ w x z)).2.val : ℝ) / s.P -
            ((z.val : ℕ) : ℝ) / s.M) s.ρ) ∧
        s.jL = 0 ∧ s.jA = 1 ∧ s.jS = jS ∧ s.secDig = sd ∧ (∀ k, s.b k = 1) ∧
        s.ρ = stageDelta / (2 * M * 2 ^ W) ∧ s.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * RS) + 1 := by
  obtain ⟨M, Z, hM1, hZ, hZM, hMZ, X, Y, Bad, hXi, hYi, hBad, hord, hswap, hrec⟩ :=
    roles_coding_lemma W (max H 2) ε hε 1
  have hMpos : 0 < M := by omega
  have hδ := Stage.delta_bounds
  have hδpos : (0 : ℝ) < stageDelta := by unfold stageDelta; positivity
  set ρ : ℝ := stageDelta / (2 * M * 2 ^ W) with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨d, P₀, hd⟩ := exists_plane_offsets Nd ρ hρ
  obtain ⟨P, hPge, hP⟩ := Nat.exists_infinite_primes (max (max P₀ B) (M * 2 ^ W * 10 ^ 13) + 1)
  have : Fact P.Prime := ⟨hP⟩
  have hP0 : P₀ ≤ P :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_of_succ_le hPge)
  have hPB : B < P := lt_of_lt_of_le
    (Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_left _ _))) hPge
  have hPM : M * 2 ^ W * 10 ^ 13 + 1 ≤ P :=
    le_trans (Nat.succ_le_succ (le_max_right _ _)) hPge
  obtain ⟨hdet, hv⟩ := hd P hP0
  choose vOff hvOff using hv
  refine ⟨P, M, Z, d, hP, hPB, hZ, hZM, hdet, fun p hp hp3 n c K hn hnp hcn hK c₁ n₁ c₂ n₂ h1lt
    h2lt dN dP dNP S E K' jS RS sd hS1 hSH hSE hEK hjS hRS hRSE hsd hsddec => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N₀, hN₀⟩ := many_primes n
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp at hK; omega
    · exact h0
  set D := 32 * p * P * E with hDdef
  have hEpos : 0 < E := lt_of_lt_of_le hS1 hSE
  have hK'pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h0 | h0
    · subst h0; simp at hEK; omega
    · exact h0
  have hppos : 0 < p := by omega
  have hPpos : 0 < P := hP.pos
  have hD : 0 < D := by positivity
  set C := max N₀ 1 with hC
  refine ⟨D * C, fun h hh shift τ ordOf hshift => ?_⟩
  have h2h : D * C ≤ 2 ^ h := le_trans hh (Nat.lt_two_pow_self).le
  set X0 := 2 ^ h / D with hX0def
  have hCX : C ≤ X0 := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact h2h)
  have hX1 : 1 ≤ X0 := le_trans (le_max_right _ _) hCX
  have hXN : N₀ ≤ X0 := le_trans (le_max_left _ _) hCX
  obtain ⟨hXD1, hXD2⟩ := div_bounds (2 ^ h) D hD
  rw [← hX0def] at hXD1 hXD2
  obtain ⟨hstep, hstepinj⟩ := stepFun_spec (hN₀ X0 hXN)
  set step := stepFun n X0 with hstepdef
  -- word scale
  set U := 16 * p ^ 2 * P ^ 2 * RS with hUdef
  have hUpos : 0 < U := by positivity
  set Aq := 4 ^ h / U + 1 with hAqdef
  obtain ⟨hA1, hA2⟩ := div_bounds (4 ^ h) U hUpos
  have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
  have hXD : X0 * D * (X0 * D) ≤ 4 ^ h := by rw [h4]; exact Nat.mul_le_mul hXD1 hXD1
  have hDD : 64 * U ≤ D * D := by
    have e1 : 64 * U = 1024 * p ^ 2 * P ^ 2 * RS := by rw [hUdef]; ring
    have e2 : D * D = 1024 * p ^ 2 * P ^ 2 * E ^ 2 := by rw [hDdef]; ring
    rw [e1, e2]
    exact Nat.mul_le_mul_left _ hRSE
  have hUle : U ≤ 4 ^ h := by
    have h1 : D * D ≤ X0 * D * (X0 * D) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hX1) (Nat.le_mul_of_pos_left _ hX1)
    omega
  have hAq_ge : 4 ^ h ≤ U * Aq := by rw [hAqdef, mul_comm]; exact hA2.le
  have hAq_le : U * Aq ≤ 2 * 4 ^ h := by
    have : U * (4 ^ h / U) ≤ 4 ^ h := Nat.mul_div_le _ _
    rw [hAqdef, mul_add, mul_one]; omega
  have hbig : 64 * (X0 * X0) < Aq := by
    refine Nat.lt_of_mul_lt_mul_left (a := U) ?_
    have : U * (64 * (X0 * X0)) ≤ X0 * D * (X0 * D) := by
      have e1 : (X0 * D) * (X0 * D) = X0 * X0 * (D * D) := by ring
      have e2 : U * (64 * (X0 * X0)) = X0 * X0 * (64 * U) := by ring
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hDD
    calc U * (64 * (X0 * X0)) ≤ X0 * D * (X0 * D) := this
      _ ≤ 4 ^ h := hXD
      _ < U * Aq := by rw [hAqdef, mul_comm]; exact hA2
  have hup : ∀ i < n, ∀ w, ∀ x < X0, 2 * (step i * x + shift i w) < Aq := by
    intro i hi w x hx
    have h1 := (hstep i hi).2.2
    have h2 : shift i w ≤ X0 * X0 := (hshift i w).trans (le_of_eq (sq X0))
    have h3 : step i * x ≤ 4 * (X0 * X0) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul h1 hx.le
    have h4 : X0 ≤ X0 * X0 := Nat.le_mul_self X0
    generalize X0 * X0 = Y at *
    omega
  -- travel counts
  set R : ℕ → ℕ := fun a => ⌊stageDelta * P / (M * 2 ^ a)⌋₊ with hRdef
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hR_hi : ∀ a < W, (R a : ℝ) * M * 2 ^ a ≤ stageDelta * P := by
    intro a ha
    have h2a : (0 : ℝ) < M * 2 ^ a := by positivity
    have := Nat.floor_le (show 0 ≤ stageDelta * P / (M * 2 ^ a) by positivity)
    calc (R a : ℝ) * M * 2 ^ a = R a * (M * 2 ^ a) := by ring
      _ ≤ stageDelta * P / (M * 2 ^ a) * (M * 2 ^ a) := mul_le_mul_of_nonneg_right this h2a.le
      _ = stageDelta * P := by field_simp
  have hR_lo : ∀ a < W, stageDelta * P ≤ 2 * ((R a : ℝ) * M * 2 ^ a) := by
    intro a ha
    have h2a : (0 : ℝ) < M * 2 ^ a := by positivity
    set x : ℝ := stageDelta * P / (M * 2 ^ a) with hx
    have hxP : x * (M * 2 ^ a) = stageDelta * P := by rw [hx]; field_simp
    have hP1 : (M : ℝ) * 2 ^ W * 10 ^ 13 + 1 ≤ P := by exact_mod_cast hPM
    have hx1 : 1 ≤ x := by
      rw [hx, le_div_iff₀ h2a]
      have h2 : (2 : ℝ) ^ a ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) ha.le
      have h5 : (M : ℝ) * 2 ^ a * 10 ^ 13 ≤ P := by
        have : (M : ℝ) * 2 ^ a ≤ M * 2 ^ W := mul_le_mul_of_nonneg_left h2 hMR.le
        nlinarith
      unfold stageDelta
      have : (1 / 10 ^ 13 : ℝ) * P = P / 10 ^ 13 := by ring
      rw [one_mul, this, le_div_iff₀ (by norm_num)]
      linarith
    have hfl : 1 ≤ R a := (Nat.one_le_floor_iff _).2 hx1
    have hlt : x < R a + 1 := Nat.lt_floor_add_one x
    have hfl' : (1 : ℝ) ≤ R a := by exact_mod_cast hfl
    have : x ≤ 2 * R a := by linarith
    calc stageDelta * P = x * (M * 2 ^ a) := hxP.symm
      _ ≤ 2 * R a * (M * 2 ^ a) := mul_le_mul_of_nonneg_right this h2a.le
      _ = 2 * ((R a : ℝ) * M * 2 ^ a) := by ring
  have hρ' : 2 * (M : ℝ) * ρ * 2 ^ W ≤ stageDelta := by
    rw [hρdef]; field_simp; exact le_refl _
  -- labels
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hinjf : Set.InjOn (fun i : ℕ => ((c + i : ℕ) : ZMod p)) {i | i < n} := by
    intro i hi j hj hij
    have hi' : i < p := by have : i < n := hi; omega
    have hj' : j < p := by have : j < n := hj; omega
    have hij : ((c + i : ℕ) : ZMod p) = ((c + j : ℕ) : ZMod p) := hij
    rw [Nat.cast_add, Nat.cast_add] at hij
    have := (ZMod.natCast_eq_natCast_iff' i j p).1 (add_left_cancel hij)
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  have : NeZero p := ⟨hppos.ne'⟩
  -- offsets
  have hHS : max S 2 ≤ max H 2 := max_le_max hSH le_rfl
  set ι : Fin (max S 2) → Fin (max H 2) := Fin.castLE hHS with hι
  have hιinj : Function.Injective ι := Fin.castLE_injective hHS
  set X' : Fin W → Fin (max S 2) → Fin Z → ZMod M × ZMod M := fun a i => X a (ι i) with hX'
  set Y' : Fin W → Fin (max S 2) → Fin Z → ZMod M × ZMod M := fun a i => Y a (ι i) with hY'
  set tagσ : ℕ → Fin (max S 2) := fun σ =>
    if h : σ < S then ⟨σ, lt_of_lt_of_le h (le_max_left _ _)⟩
    else ⟨0, lt_of_lt_of_le two_pos (le_max_right _ _)⟩ with htagσ
  set tagτ : ℕ → Fin (max S 2) := fun σ =>
    if S = 1 then ⟨1, lt_of_lt_of_le one_lt_two (le_max_right _ _)⟩ else tagσ σ with htagτ
  have htag : ∀ σ : Fin (max S 2), σ.val < S → tagσ σ.val = σ := by
    intro σ hσ
    exact Fin.ext (by simp only [htagσ, hσ, dite_true])
  set θ : ℕ → ℕ → ℕ → ℕ → Fin Z → ℕ → ℝ × ℝ := fun i σ w x z j =>
    if c ≤ j ∧ j < c + n then planeTarget X' Y' (tagσ σ) (tagτ σ) i w (levFin W hW w) z (j - c)
    else if c₁ ≤ j ∧ j < c₁ + n₁ then
      ((((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / M, 0)
    else (((z.val : ℕ) : ℝ) / M, 0) with hθ
  set off : ℕ → ℕ → ℕ → ℕ → Fin Z → ZMod P × ZMod P := fun i σ w x z =>
    if hi : i < n then vOff (c + i) (by omega) (θ i σ w x z) else 0 with hoff
  have hcp : ∀ i, i < n → c + i < Nd := fun i hi => by omega
  have hoffe : ∀ i (hi : i < n) σ w x z,
      off i σ w x z = vOff (c + i) (hcp i hi) (θ i σ w x z) := by
    intro i hi σ w x z
    simp only [hoff, hi, dite_true]
  have hθown : ∀ i σ j w x z, j < n → θ i σ w x z (c + j) =
      planeTarget X' Y' (tagσ σ) (tagτ σ) i w (levFin W hW w) z j := by
    intro i σ j w x z hj
    have h1 : c ≤ c + j ∧ c + j < c + n := ⟨by omega, by omega⟩
    simp only [hθ, h1, and_self, ite_true, Nat.add_sub_cancel_left]
  have hCvpos : (0 : ℝ) < 64 * (K : ℝ) * K' := by
    have : (0 : ℝ) < K := by exact_mod_cast hKpos
    have : (0 : ℝ) < K' := by exact_mod_cast hK'pos
    positivity
  refine ⟨{
    h := h, W := W, n := n, S := S, T := jS + 1, jL := 0, jA := 1, jS := jS, U₂ := U, Aq := Aq,
    X0 := X0, M := M, Z := Z, P := P, rad := secRad p P jS RS, step := step, shift := shift,
    labDig := fun i => ptPack p (labelPt (((c + i : ℕ)) : ZMod p)), secDig := sd,
    b := fun _ => 1, dg := fun _ _ _ => 0, dir := fun i => dirZ P d (c + i), off := off,
    Xc := X', Yc := Y', Bad := fun a b i j => Bad a b (ι i) (ι j), R := R,
    ρ := ρ, η := 0, ε := ε, Cv := 64 * (K : ℝ) * K', hP := hP, hM := hMpos, hZ := hZ, hZM := hZM,
    hMZ := hMZ, hn := hn, hS := hS1, hη := le_rfl, hε := hε.le,
    hCv := hCvpos,
    hjL := by omega, hjA := by omega, hjS := by omega, hLA := by omega,
    hLS := by omega, hAS := by omega,
    hU := by rw [prod_secRad p P jS RS hjS], hAq_ge := hAq_ge, hAq_le := hAq_le, hX0 := hX1,
    hXstep := fun i hi => (hstep i hi).2.1.le,
    hcop := fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
      (fun e => hij (hstepinj i hi j hj e)),
    hup := hup,
    hlab := fun i _ => by
      show 2 * ptPack p (labelPt (((c + i : ℕ)) : ZMod p)) < secRad p P jS RS 0
      simp only [secRad, ite_true]
      exact ptPack_double_lt _,
    hlab_dec := fun i hi j hj k hk l hl h => by
      have := labelPt_decode h2ne (fun i : ℕ => ((c + i : ℕ) : ZMod p)) {i | i < n} hinjf
        hi hj hk hl (ptPack_add_decode h)
      exact this,
    hsec := fun i hi => by
      have h0 : jS ≠ 0 := by omega
      have h1 : jS ≠ 1 := by omega
      simpa [secRad, h0, h1] using hsd i hi,
    hsec_dec := hsddec,
    hradA := by simp [secRad],
    hb := fun _ => one_pos, hb_spec := ⟨rfl, rfl, rfl⟩,
    hdg := fun k _ h1 h2 h3 i _ _ _ => by
      show 2 * 0 < secRad p P jS RS k
      simp [secRad, h1, h2, h3],
    hdg_inj := fun k _ _ _ _ _ _ c₁ hc₁ c₂ hc₂ _ => by omega,
    hdet := fun i hi j hj hij => hdet (c + i) (hcp i hi) (c + j) (hcp j hj) (by omega),
    hR_hi := hR_hi, hR_lo := hR_lo, hρ := hρ',
    horder := fun a b a' b' i j i' j' => hord a b a' b' (ι i) (ι j) (ι i') (ι j'),
    hswap := fun a b a' b' i j z z' w w' hij => hswap a b a' b' (ι i) (ι j) z z' w w'
      (fun e => hij (hιinj e)),
    hrec := fun a b i j z z' w w' hij => hrec a b (ι i) (ι j) z z' w w' (fun e => hij (hιinj e)),
    hXinj := fun a i => hXi a (ι i), hYinj := fun a i => hYi a (ι i),
    hBad := fun a b i j => hBad a b (ι i) (ι j),
    hincompat := fun i hi => ?_,
    hoffX := ?_, hoffY := ?_, hvol_ge := ?_, hvol_le := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), rfl, hstep, ?_, ?_, ?_, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl, rfl⟩
  · simp
  · intro i hi j hj hij σ hσ a w hw x hx z
    have e := levFin_eq hW hw
    have key := hvOff (c + i) (hcp i hi) (θ i σ w x z) (c + j) (hcp j hj) (by omega)
    rw [hθown i σ j w x z hj, e, htag σ hσ] at key
    simp only [planeTarget, hij, ite_true] at key
    rw [hoffe i hi]
    exact key
  · intro i hi j hj hji σ τf hσ hτ a w hw x hx z
    have hτ' : tagτ σ = τf := by
      apply Fin.ext
      rw [hτ]
      simp only [htagτ]
      split_ifs with h1
      · rfl
      · rw [htag σ hσ]
    have e := levFin_eq hW hw
    have key := hvOff (c + i) (hcp i hi) (θ i σ w x z) (c + j) (hcp j hj) (by omega)
    have key2 := offset_swapped (hdet (c + i) (hcp i hi) (c + j) (hcp j hj) (by omega)) _ _ ρ key
    rw [hθown i σ j w x z hj, e, hτ'] at key2
    have hnl : ¬ i < j := by omega
    simp only [planeTarget, hnl, ite_false] at key2
    rw [hoffe i hi]
    exact key2
  · have : 2 ^ h ≤ 64 * K * K' * (n * S * X0 * P) := by
      have h1 : (X0 + 1) * D ≤ 2 * X0 * D := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * X0 * D = 64 * X0 * P * (p * E) := by rw [hDdef]; ring
      have h3 : p * E ≤ (K * n) * (K' * S) := Nat.mul_le_mul hK hEK
      have h4 : 64 * X0 * P * ((K * n) * (K' * S)) = 64 * K * K' * (n * S * X0 * P) := by ring
      have h5 := Nat.mul_le_mul_left (64 * X0 * P) h3
      omega
    have h3 : (2 : ℝ) ^ h ≤ 64 * K * K' * ((n : ℝ) * S * X0 * P) := by exact_mod_cast this
    simpa using h3
  · have : n * S * X0 * P ≤ 64 * K * K' * 2 ^ h := by
      have h2 : X0 * D = 32 * (X0 * P * (p * E)) := by rw [hDdef]; ring
      have h4 : n * S * X0 * P ≤ X0 * P * (p * E) := by
        have e : n * S * X0 * P = X0 * P * (n * S) := by ring
        rw [e]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hnp hSE)
      have h5 : 1 ≤ 64 * K * K' := Nat.mul_pos (Nat.mul_pos (by norm_num) hKpos) hK'pos
      have h6 := Nat.le_mul_of_pos_left (2 ^ h) h5
      omega
    have h3 : ((n : ℝ) * S * X0 * P) ≤ 64 * K * K' * 2 ^ h := by exact_mod_cast this
    simpa using h3
  · simp [Stage.frac]
  · intro i hi σ _ j hj1 hj2 w x z
    have hn1 : ¬ (c ≤ j ∧ j < c + n) := fun hh => Set.disjoint_left.1 dN
      (show j ∈ Set.Ico c (c + n) from ⟨hh.1, hh.2⟩) (show j ∈ Set.Ico c₁ (c₁ + n₁) from ⟨hj1, hj2⟩)
    have key := hvOff (c + i) (hcp i hi) (θ i σ w x z) j (by omega) (by
      intro hh; exact hn1 ⟨by omega, by omega⟩)
    have : θ i σ w x z j = ((((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / M, 0) := by
      simp only [hθ, hn1, ite_false, hj1, hj2, and_self, ite_true]
    rw [this] at key
    dsimp only
    rw [hoffe i hi]
    simpa using key
  · intro i hi σ _ j hj1 hj2 w x z
    have hn1 : ¬ (c ≤ j ∧ j < c + n) := fun hh => Set.disjoint_left.1 dP
      (show j ∈ Set.Ico c (c + n) from ⟨hh.1, hh.2⟩) (show j ∈ Set.Ico c₂ (c₂ + n₂) from ⟨hj1, hj2⟩)
    have hn2 : ¬ (c₁ ≤ j ∧ j < c₁ + n₁) := fun hh => Set.disjoint_left.1 dNP
      (show j ∈ Set.Ico c₁ (c₁ + n₁) from ⟨hh.1, hh.2⟩)
      (show j ∈ Set.Ico c₂ (c₂ + n₂) from ⟨hj1, hj2⟩)
    have key := hvOff (c + i) (hcp i hi) (θ i σ w x z) j (by omega) (by
      intro hh; exact hn1 ⟨by omega, by omega⟩)
    have key2 := offset_swapped (hdet (c + i) (hcp i hi) j (by omega) (by
      intro hh; exact hn1 ⟨by omega, by omega⟩)) _ _ ρ key
    have : θ i σ w x z j = (((z.val : ℕ) : ℝ) / M, 0) := by
      simp only [hθ, hn1, hn2, ite_false]
    rw [this] at key2
    dsimp only
    rw [hoffe i hi]
    simpa using key2

/-- **Concrete stages of the simplest layout.** See the module docstring. -/
theorem exists_stage (W : ℕ) (hW : 1 ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (B : ℕ) :
    ∃ (P M Z : ℕ) (d : ℕ → ℤ × ℤ) (hPp : P.Prime), B < P ∧ 0 < Z ∧ Z ≤ M ∧
    (haveI := Fact.mk hPp; ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0) ∧
    ∀ (n c K : ℕ), 2 ≤ n → c + n ≤ p → p ≤ K * n →
    ∀ (c₁ n₁ c₂ n₂ : ℕ), c₁ + n₁ ≤ p → c₂ + n₂ ≤ p →
      Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n₁)) →
      Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n₂)) →
      Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)) →
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
      (ordOf : ℕ → ℕ → ℕ), (∀ i w, shift i w ≤ (2 ^ h / (32 * p * P)) ^ 2) →
      ∃ s : Stage, s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = 1 ∧ s.T = 3 ∧ s.P = P ∧ s.M = M ∧
        s.Z = Z ∧ s.ε = ε ∧ s.η = 0 ∧ s.Cv = 64 * (K : ℝ) ∧ s.shift = shift ∧
        s.U₂ = 16 * p ^ 2 * P ^ 2 ∧ s.X0 = 2 ^ h / (32 * p * P) ∧
        s.rad = simpleRad p P ∧ (∀ i, s.dir i = dirZ s.P d (c + i)) ∧
        (∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) ∧
        s.step = stepFun n s.X0 ∧
        (∀ i < n, (s.step i).Prime ∧ s.X0 < s.step i ∧ s.step i ≤ 4 * s.X0) ∧
        s.frac = 1 / n + 2 * ε ∧
        (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n₁ → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        (∀ i < n, ∀ j, c₂ ≤ j → j < c₂ + n₂ → ∀ w x (z : Fin s.Z),
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i 0 w x z)).2.val : ℝ) / s.P -
            ((z.val : ℕ) : ℝ) / s.M) s.ρ) ∧
        s.jL = 0 ∧ s.jA = 1 ∧ s.jS = 2 ∧ s.secDig = (fun _ => 0) ∧ (∀ k, s.b k = 1) ∧
        s.ρ = stageDelta / (2 * M * 2 ^ W) ∧ s.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2) + 1 := by
  obtain ⟨P, M, Z, d, hPp, hB, hZ, hZM, hdet, H⟩ := exists_sec_stage W hW ε hε B 1 p
  refine ⟨P, M, Z, d, hPp, hB, hZ, hZM, hdet, fun n c K hn hcn hK c₁ n₁ c₂ n₂ h1 h2 d1 d2 d3 => ?_⟩
  obtain ⟨h₀, H'⟩ := H p hp hp3 n c K hn (by omega) hcn hK c₁ n₁ c₂ n₂ h1 h2 d1 d2 d3 1 1 1 2 1 (fun _ => 0) le_rfl
    le_rfl le_rfl le_rfl le_rfl one_pos (by norm_num) (fun _ _ => by norm_num)
    (fun i hi j hj k hk l hl _ => by omega)
  refine ⟨h₀, fun h hh shift τ ordOf hshift => ?_⟩
  obtain ⟨s, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
    e19, e20, o1, o2, f1, f2, f3, f4, f5, f6, f7⟩ := H' h hh shift τ ordOf (by
      simpa only [mul_one] using hshift)
  have hrad : secRad p P 2 1 = simpleRad p P := by
    funext k
    simp only [secRad, simpleRad]
    split_ifs <;> rfl
  refine ⟨s, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, by simpa using e11, e12, by simpa using e13,
    by simpa using e14, e15.trans hrad, e16, e17, e18, e19, by simpa using e20,
    fun i hi => o1 i hi 0 one_pos, fun i hi => o2 i hi 0 one_pos, f1, f2, f3, f4, f5, f6,
    by simpa using f7⟩

end CillerueloQuasiSidon
