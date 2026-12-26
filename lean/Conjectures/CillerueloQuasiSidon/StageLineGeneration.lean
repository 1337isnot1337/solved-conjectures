import Conjectures.CillerueloQuasiSidon.StageLines
import Conjectures.CillerueloQuasiSidon.StageGeneration
import Mathlib.Tactic

/-!
# A chain of line stages with fixed generation parameters

`exists_line_generation`: the analogue of `exists_generation` for stages with a line position.
For fixed width `W`, accuracy `ε`, plane prime `p`, line prime `L ≥ p` and number of labels `n`
with `3 n ≤ p`, there is an infinite chain of `LineLayout` stages (`T = 4`), with first levels
`h₀ + s W`, labels in the classes `[(s % 3) n, (s % 3) n + n)`, and injectivity of the sum on the
retained pairs `Stage.Crs` of every two consecutive stages (ordinary boundaries, `F₂ = 1`).

Each stage is the stage of `exists_stage` with a line position appended by `Stage.addLine`, with
indices `X0 = ⌊2^h / (128 p P L)⌋`. As for `exists_generation`, this is **not** a `StageSeq`, and
the chain is not connected here to the younger stage of `exists_insertion_boundary`, whose steps
and shifts are different.
-/

open Finset

namespace CillerueloQuasiSidon

/-- **A chain of line stages of one generation.** See the module docstring. -/
theorem exists_line_generation (W : ℕ) (hW3 : 3 ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n) (hn4 : n ≤ 4 ^ W)
    (L : ℕ) (hLp : L.Prime) (hpL : p ≤ L) :
    ∃ H : ℕ, ∀ h₀, H ≤ h₀ → ∃ St : ℕ → Stage,
      (∀ s, (St s).h = h₀ + s * W ∧ (St s).W = W ∧ (St s).n = n ∧ (St s).T = 4 ∧
        (St s).Cv = 512 * (K : ℝ) ∧ (St s).frac = 1 / n + 1 / n + 2 * ε) ∧
      (∀ s (μ μ' : (St s).Mk) (ν ν' : (St (s + 1)).Mk), Stage.Crs (St s) (St (s + 1)) μ ν →
        Stage.Crs (St s) (St (s + 1)) μ' ν' →
        (St s).val μ + (St (s + 1)).val ν = (St s).val μ' + (St (s + 1)).val ν' →
        μ = μ' ∧ ν = ν') := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact L.Prime := ⟨hLp⟩
  obtain ⟨P, M, Z, d, hPp, -, hZ, hZM, hdet, H⟩ := exists_stage W (by omega) ε hε p hp hp3 0
  have : Fact P.Prime := ⟨hPp⟩
  have hPpos := hPp.pos
  have hLpos := hLp.pos
  have hppos : 0 < p := by omega
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, zero_mul] at hK
      omega
    · exact h
  set U := 16 * p ^ 2 * P ^ 2 with hUdef
  set D := 32 * p * (4 * L * P) with hDdef
  have hD : 0 < D := by positivity
  have hU : 0 < U := by positivity
  set cl : ℕ → ℕ := fun s => (s % 3) * n with hcl
  have hclp : ∀ s, cl s + n ≤ p := by
    intro s
    have : (s % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    simp only [hcl]; omega
  have hcld : ∀ s t, s % 3 ≠ t % 3 →
      Disjoint (Set.Ico (cl s) (cl s + n)) (Set.Ico (cl t) (cl t + n)) :=
    fun s t h => disjoint_Ico_class h
  obtain ⟨g0, hg0⟩ := H n (cl 0) K hn (hclp 0) hK (cl 1) n (cl 2) n (hclp _) (hclp _)
    (hcld 0 1 (by omega)) (hcld 0 2 (by omega)) (hcld 1 2 (by omega))
  obtain ⟨g1, hg1⟩ := H n (cl 1) K hn (hclp 1) hK (cl 2) n (cl 3) n (hclp _) (hclp _)
    (hcld 1 2 (by omega)) (hcld 1 3 (by omega)) (hcld 2 3 (by omega))
  obtain ⟨g2, hg2⟩ := H n (cl 2) K hn (hclp 2) hK (cl 3) n (cl 4) n (hclp _) (hclp _)
    (hcld 2 3 (by omega)) (hcld 2 4 (by omega)) (hcld 3 4 (by omega))
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n p (4 * L * P) hW3 hD
  refine ⟨max (max g0 g1) (max g2 h₁), fun h₀ hh₀ => ?_⟩
  -- one line stage with its boundary data
  have one : ∀ s, ∃ st : Stage, ∃ (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (st.h = h₀ + s * W ∧ st.W = W ∧ st.n = n ∧ st.T = 4 ∧ st.Cv = 512 * (K : ℝ) ∧
        st.frac = 1 / n + 1 / n + 2 * ε) ∧ LineLayout p P M d (cl s) L st ∧ st.Z = Z ∧
      st.X0 = 2 ^ (h₀ + s * W) / D ∧ st.step = stepFun n (2 ^ (h₀ + s * W) / D) ∧
      (∀ i < n, (st.step i).Prime ∧ 2 ^ (h₀ + s * W) / D < st.step i ∧
        st.step i ≤ 4 * (2 ^ (h₀ + s * W) / D)) ∧
      (∀ i < n, ∀ w, st.shift i w ≤ (2 ^ (h₀ + s * W) / D) ^ 2) ∧
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < st.X0) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < st.X0,
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n (2 ^ (h₀ + s * W + W) / D) j) (st.step i)
            (fun w => ((st.Aq * w : ℕ) : ℤ)) (st.shift i) (wordE k) (idxE k) u =
          obs (1 * stepFun n (2 ^ (h₀ + s * W + W) / D) j) (st.step i)
            (fun w => ((st.Aq * w : ℕ) : ℤ)) (st.shift i) (wordE k') (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|) ∧
      (4 * st.X0 < 2 ^ (h₀ + s * W + W) / D) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, ∀ (z : Fin st.Z),
        Near (((crd (st.dir i) (dirZ st.P d (cl (s + 1) + j))
          (st.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / st.P -
          (((z.val : ℕ) : ℝ) + τ i j k) / st.M) st.ρ ∧
        Near (((crd (st.dir i) (dirZ st.P d (cl (s + 1) + j))
          (st.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) / st.P) st.ρ) ∧
      (∀ i < n, ∀ j, cl (s + 2) ≤ j → j < cl (s + 2) + n → ∀ w x (z : Fin st.Z),
        Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
        Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
          ((z.val : ℕ) : ℝ) / st.M) st.ρ) := by
    intro s
    set h := h₀ + s * W with hh
    have hH : max (max g0 g1) (max g2 h₁) ≤ h := le_trans hh₀ (Nat.le_add_right _ _)
    simp only [max_le_iff] at hH
    obtain ⟨⟨H0, H1⟩, H2, Hb⟩ := hH
    obtain ⟨b1, b2, b3, b4⟩ := hb h Hb
    obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
      exists_boundary_data W n p (4 * L * P) h (4 ^ h / (U * (4 * L ^ 2)) + 1) hD hn4 b1 b2 b3 b4
    set X := 2 ^ h / D with hX
    set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
    have hsh' : ∀ i < n, ∀ w, shift' i w ≤ X ^ 2 := by
      intro i hi w
      simp only [hshift', hi, ite_true]
      exact hsh i hi w
    set ordOf : ℕ → ℕ → ℕ := fun w x =>
      if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
    have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
      intro k hk
      have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
      have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
      obtain ⟨q1, q2, q3⟩ := hex.choose_spec
      rw [e]
      exact hdist _ q1 _ hk q2 q3
    set τ' : ℕ → ℕ → ℕ → ℝ := fun g j k => τ (g - cl s) (j - cl (s + 1)) k with hτ'
    -- the base stage, from the class `s % 3`
    have hcl3 : ∀ a, cl (s % 3 + a) = cl (s + a) := by
      intro a
      simp only [hcl]
      rw [Nat.mod_add_mod]
    have hcl0 : cl (s % 3) = cl s := by simpa using hcl3 0
    have hbase : ∃ st : Stage, st.h = h ∧ st.W = W ∧ st.n = n ∧ st.S = 1 ∧ st.T = 3 ∧ st.P = P ∧
        st.M = M ∧ st.Z = Z ∧ st.ε = ε ∧ st.U₂ = U ∧ st.X0 = 2 ^ h / (32 * p * P) ∧
        st.rad = simpleRad p P ∧ (∀ i, st.dir i = dirZ st.P d (cl s + i)) ∧
        (∀ i, st.labDig i = ptPack p (labelPt (((cl s + i : ℕ)) : ZMod p))) ∧
        (∀ i < n, ∀ j, cl (s + 1) ≤ j → j < cl (s + 1) + n → ∀ w x (z : Fin st.Z),
          Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).1.val : ℝ) / st.P -
            (((z.val : ℕ) : ℝ) + τ' (cl s + i) j (ordOf w x)) / st.M) st.ρ ∧
          Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).2.val : ℝ) / st.P) st.ρ) ∧
        (∀ i < n, ∀ j, cl (s + 2) ≤ j → j < cl (s + 2) + n → ∀ w x (z : Fin st.Z),
          Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
          Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
            ((z.val : ℕ) : ℝ) / st.M) st.ρ) ∧
        st.jL = 0 ∧ st.jA = 1 ∧ st.jS = 2 ∧ st.secDig = (fun _ => 0) ∧ (∀ k, st.b k = 1) ∧
        st.ρ = stageDelta / (2 * M * 2 ^ W) := by
      rw [← hcl0, ← hcl3 1, ← hcl3 2]
      have hr : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      have pick : ∀ g c c₁ c₂ : ℕ, (∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
          (ordOf : ℕ → ℕ → ℕ), (∀ i w, shift i w ≤ (2 ^ h / (32 * p * P)) ^ 2) →
          ∃ s : Stage, s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = 1 ∧ s.T = 3 ∧ s.P = P ∧ s.M = M ∧
            s.Z = Z ∧ s.ε = ε ∧ s.η = 0 ∧ s.Cv = 64 * (K : ℝ) ∧ s.shift = shift ∧
            s.U₂ = 16 * p ^ 2 * P ^ 2 ∧ s.X0 = 2 ^ h / (32 * p * P) ∧
            s.rad = simpleRad p P ∧ (∀ i, s.dir i = dirZ s.P d (c + i)) ∧
            (∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) ∧
            s.step = stepFun n s.X0 ∧
            (∀ i < n, (s.step i).Prime ∧ s.X0 < s.step i ∧ s.step i ≤ 4 * s.X0) ∧
            s.frac = 1 / n + 2 * ε ∧
            (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n → ∀ w x (z : Fin s.Z),
              Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).1.val : ℝ) / s.P -
                (((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / s.M) s.ρ ∧
              Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
            (∀ i < n, ∀ j, c₂ ≤ j → j < c₂ + n → ∀ w x (z : Fin s.Z),
              Near (((crd (dirZ s.P d j) (s.dir i) (s.off i 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
              Near (((crd (dirZ s.P d j) (s.dir i) (s.off i 0 w x z)).2.val : ℝ) / s.P -
                ((z.val : ℕ) : ℝ) / s.M) s.ρ) ∧
            s.jL = 0 ∧ s.jA = 1 ∧ s.jS = 2 ∧ s.secDig = (fun _ => 0) ∧ (∀ k, s.b k = 1) ∧
            s.ρ = stageDelta / (2 * M * 2 ^ W) ∧ s.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2) + 1) →
          g ≤ h → ∃ st : Stage, st.h = h ∧ st.W = W ∧ st.n = n ∧ st.S = 1 ∧ st.T = 3 ∧
            st.P = P ∧ st.M = M ∧ st.Z = Z ∧ st.ε = ε ∧ st.U₂ = U ∧
            st.X0 = 2 ^ h / (32 * p * P) ∧ st.rad = simpleRad p P ∧
            (∀ i, st.dir i = dirZ st.P d (c + i)) ∧
            (∀ i, st.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) ∧
            (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n → ∀ w x (z : Fin st.Z),
              Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).1.val : ℝ) / st.P -
                (((z.val : ℕ) : ℝ) + τ' (c + i) j (ordOf w x)) / st.M) st.ρ ∧
              Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).2.val : ℝ) / st.P)
                st.ρ) ∧
            (∀ i < n, ∀ j, c₂ ≤ j → j < c₂ + n → ∀ w x (z : Fin st.Z),
              Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P)
                st.ρ ∧
              Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
                ((z.val : ℕ) : ℝ) / st.M) st.ρ) ∧
            st.jL = 0 ∧ st.jA = 1 ∧ st.jS = 2 ∧ st.secDig = (fun _ => 0) ∧ (∀ k, st.b k = 1) ∧
            st.ρ = stageDelta / (2 * M * 2 ^ W) := by
        intro g c c₁ c₂ hg hgh
        obtain ⟨st, e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, e_ε, -, -, -, e_U, e_X, e_rad,
          e_dir, e_lab, -, -, -, off1, off2, e_jL, e_jA, e_jS, e_sec, e_b, e_ρ, -⟩ :=
          hg h hgh (fun _ _ => 0) τ' ordOf (fun _ _ => Nat.zero_le _)
        exact ⟨st, e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, e_ε, e_U, e_X, e_rad, e_dir, e_lab,
          off1, off2, e_jL, e_jA, e_jS, e_sec, e_b, e_ρ⟩
      rcases hr with hr | hr | hr
      · rw [hr]; exact pick g0 _ _ _ hg0 H0
      · rw [hr]; exact pick g1 _ _ _ hg1 H1
      · rw [hr]; exact pick g2 _ _ _ hg2 H2
    obtain ⟨s0, s_h, s_W, s_n, s_S, s_T, s_P, s_M, s_Z, s_ε, s_U, s_X, s_rad, s_dir, s_lab,
      off1, off2, s_jL, s_jA, s_jS, s_sec, s_b, s_ρ⟩ := hbase
    obtain ⟨hstep, hinj⟩ := stepFun_spec b1
    have hXpos : 0 < X := by
      rcases Nat.eq_zero_or_pos X with h0 | h0
      · have q := hstep 0 (by omega)
        rw [h0] at q
        omega
      · exact h0
    have hXD : X * D ≤ 2 ^ h := Nat.div_mul_le_self _ _
    have hsq : X * D * (X * D) ≤ 4 ^ h := by
      have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
      rw [h4]; exact Nat.mul_le_mul hXD hXD
    have hUD : 10 * (U * (4 * L ^ 2)) ≤ D * D := by
      have : D * D = 256 * (U * (4 * L ^ 2)) := by rw [hDdef, hUdef]; ring
      omega
    have hbig : 10 * (X * X) * (U * (4 * L ^ 2)) ≤ 4 ^ h := by
      calc 10 * (X * X) * (U * (4 * L ^ 2)) = (X * X) * (10 * (U * (4 * L ^ 2))) := by ring
        _ ≤ (X * X) * (D * D) := Nat.mul_le_mul_left _ hUD
        _ = X * D * (X * D) := by ring
        _ ≤ 4 ^ h := hsq
    have hUh : s0.U₂ * (4 * L ^ 2) ≤ 4 ^ s0.h := by
      rw [s_U, s_h]
      refine le_trans ?_ hbig
      have : 0 < X * X := Nat.mul_pos hXpos hXpos
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hup : ∀ i < s0.n, ∀ w : ℕ, ∀ x < X, 2 * (stepFun n X i * x + shift' i w) <
        4 ^ s0.h / (s0.U₂ * (4 * L ^ 2)) + 1 := by
      intro i hi w x hx
      rw [s_n] at hi
      rw [s_U, s_h]
      refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      refine le_trans (Nat.mul_le_mul_right _ ?_) hbig
      have h1 : stepFun n X i * x ≤ 4 * (X * X) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul (hstep i hi).2.2 hx.le
      have h2 := hsh' i hi w
      rw [sq] at h2
      omega
    have hvol1 : 2 ^ h ≤ 512 * K * (n * 1 * X * P * L) := by
      have h1 : 2 ^ h < (X + 1) * D := (div_bounds (2 ^ h) D hD).2
      have h2 : (X + 1) * D ≤ 2 * X * D := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * X * D = 256 * (p * (X * P * L)) := by rw [hDdef]; ring
      have h4 : p * (X * P * L) ≤ K * n * (X * P * L) := Nat.mul_le_mul_right _ hK
      have h5 : 512 * K * (n * 1 * X * P * L) = 512 * (K * n * (X * P * L)) := by ring
      omega
    have hvol2 : n * 1 * X * P * L ≤ 512 * K * 2 ^ h := by
      have h1 : n * 1 * X * P * L ≤ X * D := by
        have e1 : n * 1 * X * P * L = n * (X * P * L) := by ring
        have e2 : X * D = 128 * p * (X * P * L) := by rw [hDdef]; ring
        rw [e1, e2]
        exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ h ≤ 512 * K * 2 ^ h := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hCvpos : (0 : ℝ) < 512 * (K : ℝ) := by
      have : (0 : ℝ) < K := by exact_mod_cast hKpos
      positivity
    have hnL : cl s + s0.n ≤ L := by rw [s_n]; exact le_trans (hclp s) hpL
    have hX0le : X ≤ s0.X0 := by
      rw [s_X]
      refine Nat.div_le_div_left ?_ (by positivity)
      have e : D = 32 * p * P * (4 * L) := by rw [hDdef]; ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (by omega)
    set st : Stage := s0.addLine s_T s_jL s_jA s_jS (cl s) L hnL X (stepFun n X) shift'
      (512 * (K : ℝ)) hCvpos hXpos hX0le
      (by rw [s_n]; exact fun i hi => (hstep i hi).2.1.le)
      (by
        rw [s_n]
        exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
          (fun e => hij (hinj i hi j hj e)))
      hUh hup
      (by rw [s_h, s_n, s_S, s_P]; exact_mod_cast hvol1)
      (by rw [s_h, s_n, s_S, s_P]; exact_mod_cast hvol2) with hst
    have hcore : LayoutCore p P M d (cl s) s0 :=
      { hP := s_P, hM := s_M, hS := s_S, hT := s_T, hU := s_U, hrad := s_rad, hdir := s_dir,
        hlab := s_lab, hjL := s_jL, hjA := s_jA, hjS := s_jS,
        hsec := fun i => congrFun s_sec i, hb := s_b, hρ := by rw [s_ρ, s_W] }
    have hLay : LineLayout p P M d (cl s) L st :=
      Stage.addLine_lineLayout s0 _ _ _ _ (cl s) L _ X _ _ _ _ _ _ _ _ _ _ _ _ hcore
    have hfrac : st.frac = 1 / n + 1 / n + 2 * ε := by
      have e : st.frac = 1 / s0.n + (if s0.S = 1 then (0 : ℝ) else 1 / s0.S) + 1 / s0.n +
          2 * s0.ε := rfl
      rw [e, s_n, s_S, s_ε]
      simp
    have hsheq : ∀ i < n, st.shift i = shift i := by
      intro i hi
      funext w
      show shift' i w = shift i w
      simp only [hshift', hi, ite_true]
    have hAq : st.Aq = 4 ^ h / (U * (4 * L ^ 2)) + 1 := by
      show 4 ^ s0.h / (s0.U₂ * (4 * L ^ 2)) + 1 = _
      rw [s_h, s_U]
    refine ⟨st, m, wordE, idxE, levE, τ, ⟨s_h, s_W, s_n, rfl, rfl, hfrac⟩, hLay, s_Z, rfl, rfl,
      hstep, hsh', hlev, hidx, hdist, hcomp, hτr, ?_, b3, ?_, off2⟩
    · intro i hi j hj k hk k' hk' hne hobs
      rw [hsheq i hi, hAq] at hobs
      exact hτsep i hi j hj k hk k' hk' hne hobs
    · intro i hi j hj k hk z
      have := off1 i hi (cl (s + 1) + j) (Nat.le_add_right _ _) (by omega) (wordE k) (idxE k) z
      simp only [hτ', hord k hk, Nat.add_sub_cancel_left] at this
      exact this
  choose St m wordE idxE levE τ hbasic hL hZs hX0s hsteps hstepP hshb hlev hidx hdist hcomp hτr
    hτsep hgap off1 off2 using one
  refine ⟨St, hbasic, fun s μ μ' ν ν' hc hc' hsum => ?_⟩
  have eP : (St s).P = P := (hL s).hP
  have eM : (St s).M = M := (hL s).hM
  have eW : (St s).W = W := (hbasic s).2.1
  have en : (St s).n = n := (hbasic s).2.2.1
  have : Fact (St s).P.Prime := ⟨by rw [eP]; exact hPp⟩
  have eh1 : (St (s + 1)).h = (St s).h + (St s).W := by
    rw [(hbasic (s + 1)).1, (hbasic s).1, eW]; ring
  have eX1 : h₀ + (s + 1) * W = h₀ + s * W + W := by ring
  set X1 := 2 ^ (h₀ + s * W + W) / D with hX1def
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hs : LineLayout p (St s).P (St s).M d (cl s) L (St s) := by
    rw [eP, eM]
    exact hL s
  have ht : LineLayout p (St s).P (St s).M d (cl (s + 1)) L (St (s + 1)) := by
    rw [eP, eM]
    exact hL (s + 1)
  have hcl3 : cl (s + 1 + 2) = cl s := by
    simp only [hcl]
    rw [show s + 1 + 2 = s + 3 by ring, Nat.add_mod_right]
  have hX1 : X1 * (64 * p * (St s).P * L) ≤ 2 ^ ((St s).h + (St s).W) := by
    rw [eP, (hbasic s).1, eW]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.div_mul_le_self _ D)
    have e : D = 64 * p * P * L * 2 := by rw [hDdef]; ring
    omega
  have hstX : (St s).X0 = 2 ^ (h₀ + s * W) / D := hX0s s
  refine Stage.crs_inj_lines (St s) (St (s + 1)) p (cl s) (cl (s + 1)) L hp3 d hs ht
    (by rw [(hbasic (s + 1)).2.1, eW]) (by rw [(hbasic (s + 1)).2.2.1, en]) eh1
    (by rw [en]; exact hclp s) (by rw [en]; exact hclp _) hpL
    (by rw [en]; exact hcld s (s + 1) (by omega)) (hdet' _ eP) X1 hX1
    (hgap s) ?_ ?_ ?_ ?_ ?_ (m s) (wordE s) (idxE s) (levE s) (τ s)
    (by rw [eW]; exact hlev s) (hidx s) (hdist s) (by rw [eW]; exact hcomp s)
    (by rw [en]; exact hτr s) ?_ (by rw [en]; exact off1 s) ?_ hc hc' hsum
  · rw [en, hstX]
    exact fun i hi => ⟨(hstepP s i hi).1.pos, (hstepP s i hi).2.2⟩
  · rw [en]
    intro j hj
    have := hstepP (s + 1) j hj
    rwa [eX1] at this
  · rw [en, hstX]
    exact hshb s
  · rw [en]
    intro j hj w
    have := hshb (s + 1) j hj w
    rwa [eX1] at this
  · rw [hX0s (s + 1), eX1]
  · rw [en, hsteps (s + 1), eX1]
    exact hτsep s
  · intro j hj i hi w x z
    rw [(hbasic (s + 1)).2.2.1] at hj
    rw [en] at hi
    exact off2 (s + 1) j hj (cl s + i) (by rw [hcl3]; omega) (by rw [hcl3]; omega) w x z

end CillerueloQuasiSidon
