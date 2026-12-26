import Conjectures.CillerueloQuasiSidon.StageLineGeneration
import Conjectures.CillerueloQuasiSidon.StageInsertion
import Mathlib.Tactic

/-!
# The boundary into the insertion stage, the insertion boundary and the chain of line stages

`exists_insertion_line_chain`: an ordinary stage `e` of the layout (prime steps), an older stage `s`
of the layout without a line (special steps of `exists_insertion_steps_avoid`, which avoid the
steps of `e`), followed by an infinite chain `St` of line stages, with injectivity of
the sum on the retained pairs `Stage.Crs` of `(e, s)` (an ordinary boundary, `F₂ = 1`, the older
steps being units modulo the younger ones by the avoidance), of `(s, St 0)` (the insertion boundary,
`F₂ = 4 L²`) and
of every `(St k, St (k+1))` (ordinary boundaries, `F₂ = 1`).

Unlike `exists_insertion_boundary` and `exists_line_generation`, the two constructions are joined:
the line stage `St k` has level `h + (k+1) W` and `Y k = ⌊2^{h + k W} / (32 p P)⌋ · 2^W / (2 L)`
indices, prime steps in `(Y k, 4 Y k]`, and the shifts of its boundary with `St (k+1)`; `St 0` is
both the younger stage of the insertion and the first stage of the chain.

The chain keeps `W`, `n`, `ε` constant; `e` has level `h - W`. Nothing here precedes `e` or follows
the chain, and the two ends are not joined to other generations.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 4000000 in
/-- **The insertion boundary followed by the chain of line stages.** See the module docstring. -/
theorem exists_insertion_line_chain (W : ℕ) (hW3 : 3 ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n)
    (hKpos : 1 ≤ K) (hWn : 448 * n * n ≤ 2 ^ W) (L : ℕ) (hLp : L.Prime) (hpL : p ≤ L) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∃ (e s : Stage) (St : ℕ → Stage),
      (e.h + W = h ∧ e.W = W ∧ e.n = n ∧ e.T = 3 ∧ e.Cv = 64 * (K : ℝ) ∧
        e.frac = 1 / n + 2 * ε) ∧
      (s.h = h ∧ s.W = W ∧ s.n = n ∧ s.T = 3 ∧ s.Cv = 64 * (K : ℝ) ∧ s.frac = 1 / n + 2 * ε) ∧
      (∀ k, (St k).h = h + (k + 1) * W ∧ (St k).W = W ∧ (St k).n = n ∧ (St k).T = 4 ∧
        (St k).Cv = 512 * (K : ℝ) ∧ (St k).frac = 1 / n + 1 / n + 2 * ε) ∧
      (∀ (μ μ' : e.Mk) (ν ν' : s.Mk), Stage.Crs e s μ ν → Stage.Crs e s μ' ν' →
        e.val μ + s.val ν = e.val μ' + s.val ν' → μ = μ' ∧ ν = ν') ∧
      (∀ (μ μ' : s.Mk) (ν ν' : (St 0).Mk), Stage.Crs s (St 0) μ ν → Stage.Crs s (St 0) μ' ν' →
        s.val μ + (St 0).val ν = s.val μ' + (St 0).val ν' → μ = μ' ∧ ν = ν') ∧
      (∀ k (μ μ' : (St k).Mk) (ν ν' : (St (k + 1)).Mk), Stage.Crs (St k) (St (k + 1)) μ ν →
        Stage.Crs (St k) (St (k + 1)) μ' ν' →
        (St k).val μ + (St (k + 1)).val ν = (St k).val μ' + (St (k + 1)).val ν' →
        μ = μ' ∧ ν = ν') := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact L.Prime := ⟨hLp⟩
  have hLpos : 0 < L := hLp.pos
  have hn4 : n ≤ 4 ^ W := by
    have h1 : n ≤ 2 ^ W := by
      have : n ≤ 448 * n * n := by nlinarith
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  obtain ⟨P, M, Z, d, hPp, -, hZ, hZM, hdet, H⟩ := exists_stage W (by omega) ε hε p hp hp3 0
  have : Fact P.Prime := ⟨hPp⟩
  have hPpos := hPp.pos
  have hppos : 0 < p := by omega
  set D := 32 * p * P with hDdef
  set U := 16 * p ^ 2 * P ^ 2 with hUdef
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
  obtain ⟨g0, hg0⟩ := H n (cl 0) K hn (hclp 0) hK (cl 1) n (cl 2) n (hclp _) (hclp _)
    (hcld 0 1 (by omega)) (hcld 0 2 (by omega)) (hcld 1 2 (by omega))
  obtain ⟨g1, hg1⟩ := H n (cl 1) K hn (hclp 1) hK (cl 2) n (cl 3) n (hclp _) (hclp _)
    (hcld 1 2 (by omega)) (hcld 1 3 (by omega)) (hcld 2 3 (by omega))
  obtain ⟨g2, hg2⟩ := H n (cl 2) K hn (hclp 2) hK (cl 3) n (cl 4) n (hclp _) (hclp _)
    (hcld 2 3 (by omega)) (hcld 2 4 (by omega)) (hcld 3 4 (by omega))
  obtain ⟨A₀, hA₀⟩ := exists_insertion_steps_avoid (2 * L) n n (2 ^ W) (by omega) (by omega) (by omega)
    hWn
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C' := N₀ + 16 * 4 ^ W + 1 with hC'
  set C := A₀ + 2 * L * C' + 16 * L * 2 ^ W + 4 * L * L + 8 * L + 1 with hCdef
  set Ce := N₀ + 4 * L * L * n.factorial + 32 * n * n + 2 ^ (W + 2) + 1 with hCe
  refine ⟨max (max g0 g1) (max (g2 + W) (D * (C + Ce) + W)), fun h₀ hh₀ => ?_⟩
  have hHh := hh₀
  simp only [max_le_iff] at hHh
  obtain ⟨⟨hh0, -⟩, hhg2, hhC2⟩ := hHh
  have hhC : D * C ≤ h₀ := by
    have := Nat.mul_le_mul_left D (Nat.le_add_right C Ce)
    omega
  have h2W : 8 ≤ 2 ^ W := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW3
  have h4W : 4 ^ W = 2 ^ W * 2 ^ W := by rw [← mul_pow]; norm_num
  have hsq : ∀ h' : ℕ, (2 ^ h' / D) * D * ((2 ^ h' / D) * D) ≤ 4 ^ h' := by
    intro h'
    have h1 := Nat.div_mul_le_self (2 ^ h') D
    have h4 : (4 : ℕ) ^ h' = 2 ^ h' * 2 ^ h' := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul h1 h1
  have hsqU : ∀ h' : ℕ, 64 * U * ((2 ^ h' / D) * (2 ^ h' / D)) ≤ 4 ^ h' := by
    intro h'
    refine le_trans (le_of_eq ?_) (hsq h')
    rw [← hDD]; ring
  -- the numbers of indices of the line stages
  set A : ℕ → ℕ := fun k => 2 ^ (h₀ + k * W) / D with hAdef
  set Y : ℕ → ℕ := fun k => A k * 2 ^ W / (2 * L) with hYdef
  have hCA : ∀ k, C ≤ A k := by
    intro k
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    rw [mul_comm]
    exact le_trans hhC (le_trans (Nat.lt_two_pow_self).le
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hY1 : ∀ k, Y k * (2 * L) ≤ A k * 2 ^ W := fun k => Nat.div_mul_le_self _ _
  have hY2 : ∀ k, A k * 2 ^ W < (Y k + 1) * (2 * L) := fun k =>
    (div_bounds (A k * 2 ^ W) (2 * L) (by omega)).2
  have hYC : ∀ k, C' ≤ Y k := by
    intro k
    show C' ≤ A k * 2 ^ W / (2 * L)
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 2 * L * C' ≤ A k := le_trans (by omega) (hCA k)
    calc C' * (2 * L) = 2 * L * C' := by ring
      _ ≤ A k := h1
      _ ≤ A k * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
  have hYpos : ∀ k, 0 < Y k := fun k => lt_of_lt_of_le (by omega) (hYC k)
  have hYA : ∀ k, Y k * (2 * L) ≤ A (k + 1) := by
    intro k
    refine le_trans (hY1 k) ?_
    have := X0_mul_le D (h₀ + k * W) W hD
    have e : h₀ + k * W + W = h₀ + (k + 1) * W := by ring
    rwa [e] at this
  have hAup : ∀ k, A (k + 1) * 2 ^ W ≤ 2 ^ W * (A k * 2 ^ W + 2 ^ W) := by
    intro k
    have h1 : A (k + 1) < 2 ^ W * (A k + 1) := by
      obtain ⟨-, h2⟩ := div_bounds (2 ^ (h₀ + k * W)) D hD
      show 2 ^ (h₀ + (k + 1) * W) / D < 2 ^ W * (2 ^ (h₀ + k * W) / D + 1)
      rw [Nat.div_lt_iff_lt_mul hD, show h₀ + (k + 1) * W = h₀ + k * W + W by ring, pow_add]
      calc 2 ^ (h₀ + k * W) * 2 ^ W
          < (2 ^ (h₀ + k * W) / D + 1) * D * 2 ^ W := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2 ^ W * (2 ^ (h₀ + k * W) / D + 1) * D := by ring
    have e : 2 ^ W * (A k + 1) = A k * 2 ^ W + 2 ^ W := by ring
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hYgrow : ∀ k, Y k * 2 ^ W ≤ Y (k + 1) := by
    intro k
    show Y k * 2 ^ W ≤ A (k + 1) * 2 ^ W / (2 * L)
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc Y k * 2 ^ W * (2 * L) = (Y k * (2 * L)) * 2 ^ W := by ring
      _ ≤ A (k + 1) * 2 ^ W := Nat.mul_le_mul_right _ (hYA k)
  have hYstep : ∀ k, Y (k + 1) ≤ 2 ^ W * (Y k + 1) + 4 ^ W := by
    intro k
    have h1 : Y (k + 1) * (2 * L) ≤ (2 ^ W * (Y k + 1) + 4 ^ W) * (2 * L) := by
      refine le_trans (hY1 (k + 1)) (le_trans (hAup k) ?_)
      have h2 : A k * 2 ^ W ≤ (Y k + 1) * (2 * L) := (hY2 k).le
      have h3 : 2 ^ W * 2 ^ W ≤ 2 ^ W * 2 ^ W * (2 * L) := Nat.le_mul_of_pos_right _ (by omega)
      calc 2 ^ W * (A k * 2 ^ W + 2 ^ W) = 2 ^ W * (A k * 2 ^ W) + 2 ^ W * 2 ^ W := by ring
        _ ≤ 2 ^ W * ((Y k + 1) * (2 * L)) + 2 ^ W * 2 ^ W * (2 * L) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h2) h3
        _ = (2 ^ W * (Y k + 1) + 4 ^ W) * (2 * L) := by rw [h4W]; ring
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hYsq : ∀ k, 4 * Y (k + 1) + 1 ≤ Y k * Y k := by
    intro k
    have h1 := hYstep k
    have h2 : 16 * 4 ^ W ≤ Y k := le_trans (by omega) (hYC k)
    have h3 : 2 ^ W ≤ 4 ^ W := Nat.pow_le_pow_left (by norm_num) W
    have h5 : 16 * 4 ^ W * Y k ≤ Y k * Y k := Nat.mul_le_mul_right _ h2
    have h6 : 2 ^ W * Y k ≤ 4 ^ W * Y k := Nat.mul_le_mul_right _ h3
    have h7 : 4 ^ W ≤ 4 ^ W * Y k := Nat.le_mul_of_pos_right _ (hYpos k)
    have e : 2 ^ W * (Y k + 1) = 2 ^ W * Y k + 2 ^ W := by ring
    have e2 : 16 * 4 ^ W * Y k = 16 * (4 ^ W * Y k) := by ring
    have h8 : 1 ≤ 4 ^ W := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hprimes : ∀ k, n ≤ ((Ioc (Y k) (4 * Y k)).filter Nat.Prime).card := fun k =>
    hN₀ _ (le_trans (by omega) (hYC k))
  -- one line stage with its boundary data
  have one : ∀ s, ∃ st : Stage, ∃ (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (st.h = h₀ + (s + 1) * W ∧ st.W = W ∧ st.n = n ∧ st.T = 4 ∧ st.Cv = 512 * (K : ℝ) ∧
        st.frac = 1 / n + 1 / n + 2 * ε) ∧ LineLayout p P M d (cl (s + 1)) L st ∧ st.Z = Z ∧
      st.X0 = Y s ∧ st.step = stepFun n (Y s) ∧
      (∀ i < n, (st.step i).Prime ∧ Y s < st.step i ∧ st.step i ≤ 4 * Y s) ∧
      (∀ i < n, ∀ w, st.shift i w ≤ Y s ^ 2) ∧
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < st.X0) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < st.X0,
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n (Y (s + 1)) j) (st.step i)
            (fun w => ((st.Aq * w : ℕ) : ℤ)) (st.shift i) (wordE k) (idxE k) u =
          obs (1 * stepFun n (Y (s + 1)) j) (st.step i)
            (fun w => ((st.Aq * w : ℕ) : ℤ)) (st.shift i) (wordE k') (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|) ∧
      (4 * st.X0 < Y (s + 1)) ∧
      st.U₂ = U * (4 * L ^ 2) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, ∀ (z : Fin st.Z),
        Near (((crd (st.dir i) (dirZ st.P d (cl (s + 2) + j))
          (st.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / st.P -
          (((z.val : ℕ) : ℝ) + τ i j k) / st.M) st.ρ ∧
        Near (((crd (st.dir i) (dirZ st.P d (cl (s + 2) + j))
          (st.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) / st.P) st.ρ) ∧
      (∀ i < n, ∀ j, cl s ≤ j → j < cl s + n → ∀ w x (z : Fin st.Z),
        Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
        Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
          ((z.val : ℕ) : ℝ) / st.M) st.ρ) := by
    intro s
    set h := h₀ + (s + 1) * W with hh
    have hH : max (max g0 g1) (max (g2 + W) (D * (C + Ce) + W)) ≤ h := le_trans hh₀ (Nat.le_add_right _ _)
    simp only [max_le_iff] at hH
    obtain ⟨⟨H0, H1⟩, H2', -⟩ := hH
    have H2 : g2 ≤ h := by omega
    set t := s + 1 with ht
    obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
      exists_boundary_data_of W n (Y s) (Y (s + 1)) (4 ^ h / (U * (4 * L ^ 2)) + 1) hn4
        (hprimes s) (hprimes (s + 1)) (hYgrow s)
        (by
          have h1 := hYgrow s
          have h2 : 8 * Y s ≤ Y s * 2 ^ W := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ h2W
          have := hYpos s
          omega)
        (hYsq s)
    set X := Y s with hX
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
    set τ' : ℕ → ℕ → ℕ → ℝ := fun g j k => τ (g - cl t) (j - cl (t + 1)) k with hτ'
    -- the base stage, from the class `s % 3`
    have hcl3 : ∀ a, cl (t % 3 + a) = cl (t + a) := by
      intro a
      simp only [hcl]
      rw [Nat.mod_add_mod]
    have hcl0 : cl (t % 3) = cl t := by simpa using hcl3 0
    have hbase : ∃ st : Stage, st.h = h ∧ st.W = W ∧ st.n = n ∧ st.S = 1 ∧ st.T = 3 ∧ st.P = P ∧
        st.M = M ∧ st.Z = Z ∧ st.ε = ε ∧ st.U₂ = U ∧ st.X0 = 2 ^ h / (32 * p * P) ∧
        st.rad = simpleRad p P ∧ (∀ i, st.dir i = dirZ st.P d (cl t + i)) ∧
        (∀ i, st.labDig i = ptPack p (labelPt (((cl t + i : ℕ)) : ZMod p))) ∧
        (∀ i < n, ∀ j, cl (t + 1) ≤ j → j < cl (t + 1) + n → ∀ w x (z : Fin st.Z),
          Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).1.val : ℝ) / st.P -
            (((z.val : ℕ) : ℝ) + τ' (cl t + i) j (ordOf w x)) / st.M) st.ρ ∧
          Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).2.val : ℝ) / st.P) st.ρ) ∧
        (∀ i < n, ∀ j, cl (t + 2) ≤ j → j < cl (t + 2) + n → ∀ w x (z : Fin st.Z),
          Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
          Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
            ((z.val : ℕ) : ℝ) / st.M) st.ρ) ∧
        st.jL = 0 ∧ st.jA = 1 ∧ st.jS = 2 ∧ st.secDig = (fun _ => 0) ∧ (∀ k, st.b k = 1) ∧
        st.ρ = stageDelta / (2 * M * 2 ^ W) := by
      rw [← hcl0, ← hcl3 1, ← hcl3 2]
      have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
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
    obtain ⟨hstep, hinj⟩ := stepFun_spec (hprimes s)
    have hXpos : 0 < X := hYpos s
    have hXA : X * (2 * L) * D ≤ 2 ^ h :=
      le_trans (Nat.mul_le_mul_right _ (hYA s)) (Nat.div_mul_le_self _ _)
    have hbig : 10 * (X * X) * (U * (4 * L ^ 2)) ≤ 4 ^ h := by
      have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
      have h5 : X * (2 * L) * D * (X * (2 * L) * D) ≤ 4 ^ h := by
        rw [h4]; exact Nat.mul_le_mul hXA hXA
      have e : X * (2 * L) * D * (X * (2 * L) * D) = 64 * ((X * X) * (U * (4 * L ^ 2))) := by
        calc X * (2 * L) * D * (X * (2 * L) * D) = (X * X) * (4 * L ^ 2) * (D * D) := by ring
          _ = 64 * ((X * X) * (U * (4 * L ^ 2))) := by rw [hDD]; ring
      have e2 : 10 * (X * X) * (U * (4 * L ^ 2)) = 10 * ((X * X) * (U * (4 * L ^ 2))) := by ring
      omega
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
      have h1 : 2 ^ (h₀ + s * W) < (A s + 1) * D := (div_bounds (2 ^ (h₀ + s * W)) D hD).2
      have h2 : 2 ^ h = 2 ^ (h₀ + s * W) * 2 ^ W := by
        rw [← pow_add, hh, show h₀ + (s + 1) * W = h₀ + s * W + W by ring]
      have hA1 : 1 ≤ A s := le_trans (by omega) (hCA s)
      have h3 : A s * 2 ^ W ≤ 4 * L * X := by
        have h31 : A s * 2 ^ W < (X + 1) * (2 * L) := hY2 s
        have h32 : (X + 1) * (2 * L) ≤ 2 * X * (2 * L) := Nat.mul_le_mul_right _ (by omega)
        have e : 2 * X * (2 * L) = 4 * L * X := by ring
        omega
      have h4 : 2 ^ h ≤ 2 * (A s * 2 ^ W) * D := by
        rw [h2]
        calc 2 ^ (h₀ + s * W) * 2 ^ W ≤ (2 * A s) * D * 2 ^ W :=
              Nat.mul_le_mul_right _ (le_trans h1.le (Nat.mul_le_mul_right _ (by omega)))
          _ = 2 * (A s * 2 ^ W) * D := by ring
      have h5 : 2 * (4 * L * X) * D = 256 * (p * (X * P * L)) := by rw [hDdef]; ring
      have h6 : 2 * (A s * 2 ^ W) * D ≤ 2 * (4 * L * X) * D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
      have h7 : p * (X * P * L) ≤ K * n * (X * P * L) := Nat.mul_le_mul_right _ hK
      have h8 : 512 * K * (n * 1 * X * P * L) = 512 * (K * n * (X * P * L)) := by ring
      omega
    have hvol2 : n * 1 * X * P * L ≤ 512 * K * 2 ^ h := by
      have h1 : n * 1 * X * P * L ≤ X * (2 * L) * D := by
        have e1 : n * 1 * X * P * L = n * (X * P * L) := by ring
        have e2 : X * (2 * L) * D = 64 * p * (X * P * L) := by rw [hDdef]; ring
        rw [e1, e2]
        exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ h ≤ 512 * K * 2 ^ h := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hCvpos : (0 : ℝ) < 512 * (K : ℝ) := by
      have : (0 : ℝ) < K := by exact_mod_cast hKpos
      positivity
    have hnL : cl t + s0.n ≤ L := by rw [s_n]; exact le_trans (hclp t) hpL
    have hX0le : X ≤ s0.X0 := by
      rw [s_X]
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * L)) (hYA s)
    set st : Stage := s0.addLine s_T s_jL s_jA s_jS (cl t) L hnL X (stepFun n X) shift'
      (512 * (K : ℝ)) hCvpos hXpos hX0le
      (by rw [s_n]; exact fun i hi => (hstep i hi).2.1.le)
      (by
        rw [s_n]
        exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
          (fun e => hij (hinj i hi j hj e)))
      hUh hup
      (by rw [s_h, s_n, s_S, s_P]; exact_mod_cast hvol1)
      (by rw [s_h, s_n, s_S, s_P]; exact_mod_cast hvol2) with hst
    have hcore : LayoutCore p P M d (cl t) s0 :=
      { hP := s_P, hM := s_M, hS := s_S, hT := s_T, hU := s_U, hrad := s_rad, hdir := s_dir,
        hlab := s_lab, hjL := s_jL, hjA := s_jA, hjS := s_jS,
        hsec := fun i => congrFun s_sec i, hb := s_b, hρ := by rw [s_ρ, s_W] }
    have hLay : LineLayout p P M d (cl t) L st :=
      Stage.addLine_lineLayout s0 _ _ _ _ (cl t) L _ X _ _ _ _ _ _ _ _ _ _ _ _ hcore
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
      hstep, hsh', hlev, hidx, hdist, hcomp, hτr, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj k hk k' hk' hne hobs
      rw [hsheq i hi, hAq] at hobs
      exact hτsep i hi j hj k hk k' hk' hne hobs
    · have h1 := hYgrow s
      have h2 : 8 * Y s ≤ Y s * 2 ^ W := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ h2W
      have := hYpos s
      change 4 * Y s < Y (s + 1)
      omega
    · show s0.U₂ * (4 * L ^ 2) = _
      rw [s_U]
    · intro i hi j hj k hk z
      have := off1 i hi (cl (t + 1) + j) (Nat.le_add_right _ _) (by omega) (wordE k) (idxE k) z
      simp only [hτ', hord k hk, Nat.add_sub_cancel_left] at this
      exact this
    · intro i hi j hj1 hj2 w x z
      have e : cl (t + 2) = cl s := by
        simp only [hcl, ht]
        rw [show s + 1 + 2 = s + 3 by ring, Nat.add_mod_right]
      exact off2 i hi j (by rw [e]; exact hj1) (by rw [e]; exact hj2) w x z

  choose St m wordE idxE levE τ hbasic hL hZs hX0s hsteps hstepP hshbL hlev hidx hdist hcomp hτr
    hτsep hgap hU2 off1 off2 using one
  have hchain : ∀ k (μ μ' : (St k).Mk) (ν ν' : (St (k + 1)).Mk),
      Stage.Crs (St k) (St (k + 1)) μ ν → Stage.Crs (St k) (St (k + 1)) μ' ν' →
      (St k).val μ + (St (k + 1)).val ν = (St k).val μ' + (St (k + 1)).val ν' →
      μ = μ' ∧ ν = ν' := by
    intro s μ μ' ν ν' hc hc' hsum
    have eP : (St s).P = P := (hL s).hP
    have eM : (St s).M = M := (hL s).hM
    have eW : (St s).W = W := (hbasic s).2.1
    have en : (St s).n = n := (hbasic s).2.2.1
    have : Fact (St s).P.Prime := ⟨by rw [eP]; exact hPp⟩
    have eh1 : (St (s + 1)).h = (St s).h + (St s).W := by
      rw [(hbasic (s + 1)).1, (hbasic s).1, eW]; ring
    set X1 := Y (s + 1) with hX1def
    have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
        det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
      intro q _ e
      subst e
      exact hdet
    have hs : LineLayout p (St s).P (St s).M d (cl (s + 1)) L (St s) := by
      rw [eP, eM]
      exact hL s
    have ht : LineLayout p (St s).P (St s).M d (cl (s + 2)) L (St (s + 1)) := by
      rw [eP, eM]
      exact hL (s + 1)
    have hcl3 : cl (s + 3) = cl s := by
      simp only [hcl]
      rw [Nat.add_mod_right]
    have hX1 : X1 * (64 * p * (St s).P * L) ≤ 2 ^ ((St s).h + (St s).W) := by
      rw [eP, (hbasic s).1, eW, show h₀ + (s + 1) * W + W = h₀ + (s + 2) * W by ring]
      have e : X1 * (64 * p * P * L) = Y (s + 1) * (2 * L) * D := by rw [hX1def, hDdef]; ring
      rw [e]
      exact le_trans (Nat.mul_le_mul_right _ (hYA (s + 1))) (Nat.div_mul_le_self _ _)
    have hstX : (St s).X0 = Y s := hX0s s
    refine Stage.crs_inj_lines (St s) (St (s + 1)) p (cl (s + 1)) (cl (s + 2)) L hp3 d hs ht
      (by rw [(hbasic (s + 1)).2.1, eW]) (by rw [(hbasic (s + 1)).2.2.1, en]) eh1
      (by rw [en]; exact hclp _) (by rw [en]; exact hclp _) hpL
      (by rw [en]; exact hcld (s + 1) (s + 2) (by omega)) (hdet' _ eP) X1 hX1
      (hgap s) ?_ ?_ ?_ ?_ ?_ (m s) (wordE s) (idxE s) (levE s) (τ s)
      (by rw [eW]; exact hlev s) (hidx s) (hdist s) (by rw [eW]; exact hcomp s)
      (by rw [en]; exact hτr s) ?_ (by rw [en]; exact off1 s) ?_ hc hc' hsum
    · rw [en, hstX]
      exact fun i hi => ⟨(hstepP s i hi).1.pos, (hstepP s i hi).2.2⟩
    · rw [en]
      exact hstepP (s + 1)
    · rw [en, hstX]
      exact hshbL s
    · rw [en]
      exact hshbL (s + 1)
    · rw [hX0s (s + 1)]
    · rw [en, hsteps (s + 1)]
      exact hτsep s
    · intro j hj i hi w x z
      rw [(hbasic (s + 1)).2.2.1] at hj
      rw [en] at hi
      exact off2 (s + 1) j hj (cl (s + 1) + i) (Nat.le_add_right _ _) (by omega) w x z
  -- the insertion boundary: the older stage `s` against `St 0`
  set h := h₀ with hhdef
  set X0 := A 0 with hX0
  have eA0 : X0 = 2 ^ h / D := by simp [hX0, hAdef, hhdef]
  set X1 := 2 ^ (h + W) / D with hX1
  have hCX : C ≤ X0 := hCA 0
  have hXA₀ : A₀ ≤ X0 := by omega
  have hXW : 16 * L * 2 ^ W ≤ X0 := by omega
  have hXL : 4 * L * L ≤ X0 := by omega
  have hX8 : 8 * L ≤ X0 := by omega
  have hXpos : 0 < X0 := by omega
  have h2W1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  have hmul : X0 * 2 ^ W ≤ X1 := by rw [eA0]; exact X0_mul_le D h W hD
  have hX01 : X0 ≤ X1 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hmul
  have hsq0 : 64 * U * (X0 * X0) ≤ 4 ^ h := by rw [eA0]; exact hsqU h
  have hsq1 : 64 * U * (X1 * X1) ≤ 4 ^ (h + W) := hsqU (h + W)
  set Y0 := Y 0 with hY
  have hY1' : Y0 * (2 * L) ≤ X0 * 2 ^ W := hY1 0
  have hY2' : X0 * 2 ^ W < (Y0 + 1) * (2 * L) := hY2 0
  obtain ⟨hb, -⟩ := stepFun_spec (hprimes 0)
  set b := stepFun n Y0 with hbdef
  have hbF : ∀ j < n, X0 * 2 ^ W < 2 * L * b j ∧ 2 * L * b j ≤ 4 * (X0 * 2 ^ W) := by
    intro j hj
    obtain ⟨-, h1, h2⟩ := hb j hj
    constructor
    · refine lt_of_lt_of_le hY2' ?_
      rw [mul_comm (Y0 + 1)]
      exact Nat.mul_le_mul_left _ h1
    · calc 2 * L * b j ≤ 2 * L * (4 * Y0) := Nat.mul_le_mul_left _ h2
        _ = 4 * (Y0 * (2 * L)) := by ring
        _ ≤ 4 * (X0 * 2 ^ W) := Nat.mul_le_mul_left _ hY1'
  -- the earlier stage: its numbers of indices and steps
  set he := h₀ - W with hhe
  have hhe' : h₀ = he + W := by omega
  set Xe := 2 ^ he / D with hXe
  have hCeX : Ce ≤ Xe := by
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    rw [mul_comm]
    have := Nat.mul_add D C Ce
    exact le_trans (by omega) (Nat.lt_two_pow_self).le
  have hCeN : N₀ + 1 ≤ Ce ∧ 4 * L * L * n.factorial + 1 ≤ Ce ∧ 32 * n * n ≤ Ce ∧
      2 ^ (W + 2) ≤ Ce := by
    have := Nat.zero_le (4 * L * L * n.factorial)
    have := Nat.zero_le (32 * n * n)
    have := Nat.zero_le (2 ^ (W + 2))
    rw [hCe]
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨hCeN1, hCeN2, hCeN3, hCeN4⟩ := hCeN
  have hXeN : N₀ ≤ Xe := by omega
  have hXe1 : 1 ≤ Xe := by omega
  have hXeW : 2 ^ (W + 2) ≤ Xe := by omega
  have hmulE : Xe * 2 ^ W ≤ X0 := by
    have := X0_mul_le D he W hD
    rw [← hhe', ← eA0] at this
    exact this
  have hprimesE : n ≤ ((Ioc Xe (4 * Xe)).filter Nat.Prime).card := hN₀ Xe hXeN
  obtain ⟨hstepE, hinjE⟩ := stepFun_spec hprimesE
  set cE := stepFun n Xe with hcE
  -- the old steps
  set E : ℕ → Finset ℤ := fun j => diffSet (diffSet (lineSet L ((cl 1 + j : ℕ) : ZMod L))) with hE
  obtain ⟨z, hz1, hz2, hz3, hzc⟩ := hA₀ X0 hXA₀ b E
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hbF j hj
      exact ⟨(hb j hj).1, h1, by rw [mul_assoc 4]; exact h2⟩)
    (fun j hj => ⟨le_trans (card_line_diff_diff L _) (by omega),
      fun x hx => lineSet_diff_diff_bound hx⟩) n cE le_rfl
    (fun l hl => ⟨(hstepE l hl).1, by
      have h1 := (hstepE l hl).2.1
      have h2 : (2 * L) ^ 2 * n.factorial = 4 * L * L * n.factorial := by ring
      omega, by have := (hstepE l hl).2.1; omega⟩)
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
    exists_shifts_tau W n n X0 X0 T (4 * L ^ 2) Aq a b (fun j => lineSet L ((cl 1 + j : ℕ) : ZMod L))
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
        have h1 := card_line_diff L ((cl 1 + j : ℕ) : ZMod L)
        have h2 := hQlo j hj
        calc 4 * X0 * (diffSet (lineSet L ((cl 1 + j : ℕ) : ZMod L))).card * 2 ^ W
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
  set τ' : ℕ → ℕ → ℕ → ℝ := fun g j k => τ (g - cl 0) (j - cl 1) k with hτ'
  obtain ⟨s0, s_h, s_W, s_n, s_S, s_T, s_P, s_M, -, -, -, s_Cv, -, s_U, s_X, s_rad, s_dir,
    s_lab, -, -, s_frac, off1, offS2, s_jL, s_jA, s_jS, s_sec, s_b, s_ρ, s_Aq⟩ :=
    hg0 h hh0 (fun _ _ => 0) τ' ordOf (fun _ _ => Nat.zero_le _)
  have es_X : s0.X0 = X0 := by rw [s_X, eA0]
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
  set t : Stage := St 0 with htdef
  have hsfrac : s.frac = 1 / n + 2 * ε := s_frac
  -- the lower layouts
  have eP : s.P = P := s_P
  have eM : s.M = M := s_M

  -- the boundary of the earlier stage `e` into `s`
  have hdzE : ∀ d ∈ diffSet (diffSet ({0} : Finset ℤ)), d = 0 := by
    intro d hd
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hd
    simpa using hd
  have haE : ∀ j < n, X0 ≤ a j ∧ a j ≤ 2 * X0 := haR
  have hX0up : X0 < 2 ^ W * (Xe + 1) := by
    obtain ⟨-, h2⟩ := div_bounds (2 ^ he) D hD
    rw [← hXe] at h2
    have e : h = he + W := hhe'
    rw [eA0, e, Nat.div_lt_iff_lt_mul hD, pow_add]
    calc 2 ^ he * 2 ^ W < (Xe + 1) * D * 2 ^ W := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 2 ^ W * (Xe + 1) * D := by ring
  have hXeX0 : Xe ≤ X0 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hmulE
  have h2X0 : 2 * X0 ≤ Xe * Xe := by
    have h1 : 2 * X0 ≤ 2 * (2 ^ W * (Xe + 1)) := by omega
    have h2 : 2 * (2 ^ W * (Xe + 1)) ≤ 2 ^ (W + 2) * Xe := by
      have : 2 ^ (W + 2) = 4 * 2 ^ W := by ring
      rw [this]
      nlinarith
    have h3 : 2 ^ (W + 2) * Xe ≤ Xe * Xe := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hXeW
    omega
  obtain ⟨shiftE, mE, wordEE, idxEE, levEE, τE, hshE, hlevE, hidxE, hdistE, hcompE, hτrE, hτsepE⟩ :=
    exists_shifts_tau W n n Xe Xe (Xe * Xe + 1) 1 (4 ^ he / U + 1) cE a (fun _ => {0})
      (Nat.succ_pos _) le_rfl hn4
      (fun i hi j hj => by
        rw [one_mul, ZMod.isUnit_iff_coprime]
        exact (Nat.Prime.coprime_iff_not_dvd (hstepE i hi).1).2 (hzc i hi (j + 1) (by omega) (by omega)))
      (fun i hi j hj d hd hne k hk => by
        exact absurd (by rw [hdzE d hd]; simp) hne)
      (fun j hj => ⟨by have := (haR j hj).1; omega, by have := (haR j hj).2; omega⟩)
      (fun j hj => by have := (haR j hj).1; omega)
      (fun j hj r hr => by
        rw [Finset.mem_singleton] at hr
        subst hr
        exact ⟨le_rfl, by have := (haR j hj).1; push_cast; omega⟩)
      (fun j hj => by
        show 4 * Xe * (diffSet {0}).card * 2 ^ W ≤ 10 * (1 * a j)
        rw [diffSet_singleton_zero, Finset.card_singleton]
        have e : 4 * Xe * 1 * 2 ^ W = 4 * (Xe * 2 ^ W) := by ring
        have := (haR j hj).1
        omega)
  set shiftE' : ℕ → ℕ → ℕ := fun i w => if i < n then shiftE i w else 0 with hshiftE'
  have hshE' : ∀ i w, shiftE' i w ≤ Xe ^ 2 := by
    intro i w
    simp only [hshiftE']
    split_ifs with hi
    · have := hshE i hi w; rw [sq]; omega
    · exact Nat.zero_le _
  set ordOfE : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < mE ∧ wordEE k = w ∧ idxEE k = x then h.choose else 0 with hordOfE
  have hordE : ∀ k < mE, ordOfE (wordEE k) (idxEE k) = k := by
    intro k hk
    have hex : ∃ k', k' < mE ∧ wordEE k' = wordEE k ∧ idxEE k' = idxEE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOfE (wordEE k) (idxEE k) = hex.choose := by simp only [hordOfE, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdistE _ q1 _ hk q2 q3
  have hg2' : g2 ≤ he := by omega
  obtain ⟨e0, e_h, e_W, e_n, e_S, e_T, e_P, e_M, -, -, -, e_Cv, e_shift, e_U, e_X, e_rad, e_dir,
    e_lab, e_step, -, e_frac, offE1, -, e_jL, e_jA, e_jS, e_sec, e_b, e_ρ, e_Aq⟩ :=
    hg2 he hg2' shiftE' (fun g j k => τE (g - cl 2) (j - cl 0) k) ordOfE hshE'
  have e3 : cl 3 = cl 0 := rfl
  have eEs_X : e0.X0 = Xe := e_X
  have hcoreE : LayoutCore p P M d (cl 2) e0 :=
    { hP := e_P, hM := e_M, hS := e_S, hT := e_T, hU := e_U, hrad := e_rad, hdir := e_dir,
      hlab := e_lab, hjL := e_jL, hjA := e_jA, hjS := e_jS,
      hsec := fun i => congrFun e_sec i, hb := e_b, hρ := by rw [e_ρ, e_W] }
  have hcoreS : LayoutCore p P M d (cl 0) s :=
    { hP := s_P, hM := s_M, hS := s_S, hT := s_T, hU := s_U, hrad := s_rad, hdir := s_dir,
      hlab := s_lab, hjL := s_jL, hjA := s_jA, hjS := s_jS,
      hsec := fun i => congrFun s_sec i, hb := s_b,
      hρ := by
        show s0.ρ = stageDelta / (2 * M * 2 ^ s0.W)
        rw [s_ρ, s_W] }
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hs0 : LayoutCore p s.P s.M d (cl 0) s := by
    rw [eP, eM]
    exact hcoreS
  have hEs : ∀ (μ μ' : e0.Mk) (ν ν' : s.Mk), Stage.Crs e0 s μ ν → Stage.Crs e0 s μ' ν' →
      e0.val μ + s.val ν = e0.val μ' + s.val ν' → μ = μ' ∧ ν = ν' := by
    intro μ μ' ν ν' hc hc' hsum
    have hsW' : s.W = e0.W := (s_W : s.W = W).trans e_W.symm
    have hsn' : s.n = e0.n := (s_n : s.n = n).trans e_n.symm
    have hen : e0.n = n := e_n
    have hsstep : ∀ j, s.step j = a j := fun j => rfl
    have hsX' : s.X0 = X0 := es_X
    have hstepE' : e0.step = cE := by rw [e_step, e_X]
    have hshe : ∀ i < n, e0.shift i = shiftE i := by
      intro i hi
      funext w
      rw [e_shift]
      simp only [hshiftE', hi, ite_true]
    refine Stage.crs_inj_of e0 s p (cl 2) (cl 0) hp3 d 1 (fun _ => 0) (fun _ => {0})
      (simpleRad p e0.P) 2 (fun _ _ => 0) (fun _ _ => 0) (by rw [e_P, e_M]; exact hcoreE.older)
      (by rw [e_P, e_M, e_U]; exact hcoreS.younger (by exact s_U)) (fun _ _ _ _ _ _ _ _ _ _ _ k h1 h2 => by omega)
      hsW'.ge hsn' (by rw [hen]; exact hclp 2) (by rw [hen]; exact hclp 0)
      (by rw [hen]; exact hcld 2 0 (by omega)) (hdet' _ e_P) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      mE wordEE idxEE levEE τE (by rw [e_W]; exact hlevE) (by rw [eEs_X]; exact hidxE) hdistE
      (by rw [e_W, eEs_X]; exact hcompE) (by rw [hen]; exact hτrE) ?_ ?_ ?_ hc hc' hsum
    · intro j hj
      rw [hen] at hj
      show 0 < 1 * a j
      have := (haR j hj).1
      omega
    · intro i hi j hj
      rw [hen] at hi hj
      show IsUnit ((e0.step i : ℕ) : ZMod (1 * a j))
      rw [one_mul, hstepE', ZMod.isUnit_iff_coprime]
      exact (Nat.Prime.coprime_iff_not_dvd (hstepE i hi).1).2 (hzc i hi (j + 1) (by omega) (by omega))
    · rw [hen]
      intro i hi j hj d' hd' hne
      rw [hdzE d' hd'] at hne
      exact absurd Int.cast_zero hne
    · intro j hj
      rw [hen] at hj
      show e0.X0 ≤ 1 * a j
      rw [eEs_X]
      have := (haR j hj).1
      omega
    · intro j hj u hu
      rw [hen] at hj
      rw [Finset.mem_singleton] at hu
      subst hu
      have := (haR j hj).1
      exact ⟨le_rfl, by show (0 : ℤ) < ((1 * a j : ℕ) : ℤ); push_cast; omega⟩
    · intro ν _
      simp
    · intro μ ν av bv hav hμ hbv hν
      have q := e0.mem_marks.1 hμ
      have q' := s.mem_marks.1 hν
      have hi : μ.1.1 < n := hen ▸ q.1
      have hj : ν.1.1 < n := by
        have := q'.1
        rwa [hsn', hen] at this
      have hy : ν.2.2.1 < s.X0 := q'.2.2.2.1
      have hshs : s.shift ν.1.1 ν.2.1 ≤ X0 * X0 := by
        show shift' ν.1.1 ν.2.1 ≤ X0 * X0
        refine le_trans (hshb _ hj _) ?_
        have : 8 * L * 2 ^ W ≤ X0 := le_trans (by
          exact Nat.mul_le_mul_right _ (by omega)) hXW
        calc 8 * L * (X0 * 2 ^ W) = (8 * L * 2 ^ W) * X0 := by ring
          _ ≤ X0 * X0 := Nat.mul_le_mul_right _ this
      have hUe : e0.U₂ = U := e_U
      have hBqe : 4 ^ (e0.h + e0.W) ≤ e0.U₂ * s.Aq := by
        have := s0.hAq_ge
        rw [s_U, s_h] at this
        have e1 : e0.h + e0.W = h := by rw [e_h, e_W]; omega
        rw [e1, hUe]
        exact this
      have hX1e : s.X0 * D ≤ 2 ^ (e0.h + e0.W) := by
        have e1 : e0.h + e0.W = h := by rw [e_h, e_W]; omega
        rw [e1, hsX', eA0]
        exact Nat.div_mul_le_self _ _
      exact below_arith e0.U₂ e0.Aq s.Aq D e0.h e0.W e0.X0 s.X0 av _ _ _ _ _ _ _
        (by rw [hUe]; exact le_of_eq hDD.symm) e0.hAq_le hBqe hX1e
        (by rw [eEs_X, hsX']; exact hXeX0)
        hav q.2.2.1.2
        (by rw [hstepE', eEs_X]; exact (hstepE _ hi).2.2) q.2.2.2.1
        (by rw [hshe _ hi, eEs_X]; have := hshE _ hi μ.2.1; omega)
        (by rw [hsstep, hsX']; have := (haR _ hj).2; omega) hy (by rw [hsX']; exact hshs)
    · intro i hi j hj k hk k' hk' hne hobs
      rw [hen] at hi hj
      rw [hshe i hi, hstepE', hsstep, e_Aq] at hobs
      exact hτsepE i hi j hj k hk k' hk' hne hobs
    · intro i hi j hj k hk z
      rw [hen] at hi hj
      have := offE1 i hi (cl 0 + j) (by rw [e3]; omega) (by rw [e3]; omega) (wordEE k) (idxEE k) z
      simp only [hordE k hk, Nat.add_sub_cancel_left] at this
      exact this
    · intro j hj σ hσ i hi w x z
      obtain rfl : σ = 0 := by
        have : s.S = 1 := s_S
        omega
      rw [hsn', hen] at hj
      rw [hen] at hi
      exact offS2 j hj (cl 2 + i) (by omega) (by omega) w x z
  refine ⟨e0, s, St, ⟨by rw [e_h]; exact hhe'.symm, e_W, e_n, e_T, e_Cv, e_frac⟩, ⟨s_h, s_W, s_n, s_T, s_Cv, hsfrac⟩, hbasic, hEs,
    fun μ μ' ν ν' hc hc' hsum => ?_, hchain⟩
  have hs : OlderStage p s.P s.M d (cl 0) (simpleRad p s.P) 2 s (fun _ _ => 0) := by
    have := hs0.older
    exact this
  have eU : s.U₂ = U := s_U
  have htL : LineLayout p P M d (cl 1) L t := hL 0
  have ht : YoungerStage p s.P s.M d (cl 1) (4 * L ^ 2) s.U₂ (simpleRad p s.P) 2 t
      (fun ν => t.digit ν 3) (fun _ _ => 0) := by
    rw [eP, eM, eU]
    exact htL.youngerIns hUdef
  have htX : t.X0 = Y0 := hX0s 0
  have htb : t.step = b := hsteps 0
  have htU : t.U₂ = U * (4 * L ^ 2) := hU2 0
  have hth : t.h = h + W := by
    rw [(hbasic 0).1]; ring
  have htW : t.W = s.W := by
    rw [(hbasic 0).2.1]; exact s_W.symm
  have htn : t.n = s.n := by
    rw [(hbasic 0).2.2.1]; exact s_n.symm
  have hsn : s.n = n := s_n
  have hshs : ∀ i < n, s.shift i = shift i := by
    intro i hi
    funext w
    show shift' i w = shift i w
    simp only [hshift', hi, ite_true]
  have hsW : s.W = W := s_W
  have hsX : s.X0 = X0 := es_X
  have hsA : s.Aq = Aq := es_Aq
  refine Stage.crs_inj_of s t p (cl 0) (cl 1) hp3 d (4 * L ^ 2) (fun ν => t.digit ν 3)
    (fun j => lineSet L ((cl 1 + j : ℕ) : ZMod L)) (simpleRad p s.P) 2 (fun _ _ => 0) (fun _ _ => 0) hs ht
    (fun _ _ _ _ _ _ _ _ _ _ _ k h1 h2 => by omega) htW.ge htn (by rw [hsn]; exact hclp 0)
    (by rw [hsn]; exact hclp _) (by rw [hsn]; exact hcld 0 1 (by omega)) (hdet' _ eP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ m wordE idxE levE τ (by rw [hsW]; exact hlev) (by rw [hsX]; exact hidx)
    hdist (by rw [hsW, hsX]; exact hcomp) (by rw [hsn]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [hsn, htb]
    exact fun j hj => Nat.mul_pos (by positivity) (hb j hj).1.pos
  · rw [hsn, htb]
    exact fun i hi j hj => (hunit i hi j hj).1
  · rw [hsn, hsX, htb]
    exact fun i hi j hj => (hunit i hi j hj).2
  · rw [hsn, hsX, htb]
    intro j hj
    refine le_trans ?_ (hQlo j hj)
    calc X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 * L * (X0 * 2 ^ W) := Nat.le_mul_of_pos_left _ (by omega)
  · rw [hsn, htb]
    intro j hj u hu
    refine ⟨(hlineu _ u hu).1, lt_of_lt_of_le (hlineu _ u hu).2 ?_⟩
    have h1 : 4 * L ^ 2 ≤ 4 * L ^ 2 * b j := Nat.le_mul_of_pos_right _ (hb j hj).1.pos
    exact_mod_cast h1
  · intro ν hν
    exact (Stage.LineLayout_digit3_mem htL hν).1
  · -- the word scale
    intro μ ν av bv hav hμ hbv hν
    have q := s.mem_marks.1 hμ
    have q' := t.mem_marks.1 hν
    have hi : μ.1.1 < n := hsn ▸ q.1
    have hj : ν.1.1 < n := by
      have := q'.1
      rwa [htn, hsn] at this
    have hr4 := (Stage.LineLayout_digit3_mem htL (⟨bv, hbv, hν⟩ : t.Valid ν)).2
    have hx : μ.2.2.1 < X0 := hsX ▸ q.2.2.2.1
    have hy : ν.2.2.1 < Y0 := htX ▸ q'.2.2.2.1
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
      have := t.hAq_ge
      rw [htU, hth] at this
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
    have hLY : 2 * L * Y0 ≤ X1 := by
      rw [mul_comm]; exact le_trans hY1' hmul
    have e4 : 4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) ≤ 5 * (X1 * X1) := by
      have h5 : b ν.1.1 * ν.2.2.1 ≤ 4 * (Y0 * Y0) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul (hb _ hj).2.2 hy.le
      have h6 : t.shift ν.1.1 ν.2.1 ≤ Y0 * Y0 := by
        have := hshbL 0 ν.1.1 hj ν.2.1
        rwa [sq] at this
      calc 4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1)
          ≤ 4 * L ^ 2 * (5 * (Y0 * Y0)) := Nat.mul_le_mul_left _ (by omega)
        _ = 5 * ((2 * L * Y0) * (2 * L * Y0)) := by ring
        _ ≤ 5 * (X1 * X1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hLY hLY)
    have hrest : a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) ≤ 9 * (X1 * X1) := by omega
    have hUrest : 64 * (U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1))) ≤ 9 * Z4 := by
      calc _ ≤ 64 * (U * (9 * (X1 * X1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest)
        _ = 9 * (64 * U * (X1 * X1)) := by ring
        _ ≤ 9 * Z4 := Nat.mul_le_mul_left _ hsq1
    have htbν : t.step ν.1.1 = b ν.1.1 := congrFun htb _
    have hstepa : s.step μ.1.1 = a μ.1.1 := rfl
    have hshifta : s.shift μ.1.1 μ.2.1 = shift' μ.1.1 μ.2.1 := rfl
    show s.Aq * μ.2.1 + s.step μ.1.1 * μ.2.2.1 + s.shift μ.1.1 μ.2.1 + t.digit ν 3 +
      4 * L ^ 2 * (t.step ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) < 4 * L ^ 2 * t.Aq
    rw [hsA, hstepa, hshifta, htbν]
    refine Nat.lt_of_mul_lt_mul_left (a := U) ?_
    have e : U * (Aq * μ.2.1 + a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
        4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1)) = U * Aq * μ.2.1 +
        U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
          4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1)) := by ring
    rw [e]
    have : 0 < Z4 := by positivity
    generalize U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + t.digit ν 3 +
      4 * L ^ 2 * (b ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1)) = R at hUrest ⊢
    generalize U * (4 * L ^ 2 * t.Aq) = B at hBq ⊢
    generalize U * Aq * μ.2.1 = A' at h1 ⊢
    omega
  · rw [hsn, htb]
    intro i hi j hj k hk k' hk' hne hobs
    rw [hshs i hi] at hobs
    rw [show s.Aq = Aq from hsA] at hobs
    exact hτsep i hi j hj k hk k' hk' hne hobs
  · rw [hsn]
    intro i hi j hj k hk z'
    have := off1 i hi (cl 1 + j) (Nat.le_add_right _ _) (by omega) (wordE k) (idxE k) z'
    simp only [hτ', hord k hk, Nat.add_sub_cancel_left] at this
    exact this
  · intro j hj σ hσ i hi w x z'
    obtain rfl : σ = 0 := by
      have : t.S = 1 := htL.hS
      omega
    rw [htn, hsn] at hj
    rw [hsn] at hi
    exact off2 0 j hj (cl 0 + i) (Nat.le_add_right _ _) (by omega) w x z'

end CillerueloQuasiSidon
