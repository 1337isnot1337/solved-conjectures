import Conjectures.PolynomialRemovalThresholdsDense.Construction

/-!
# The lower bound for the polynomial removal threshold

Theorem 1 of the written proof: `δ_poly(H) ≥ 1 - 2/χ_c(H)` for every non-bipartite graph `H`.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

universe u

/-- An injective tuple in `W` can be numbered increasingly by an injection of `W` into
`{1, …, |W|}`. -/
theorem exists_labelling {W : Type*} [Fintype W] {g : ℕ} {c : ℕ → W}
    (hc : Set.InjOn c {i | i < g}) :
    ∃ l : W → ℕ, Function.Injective l ∧ (∀ v, l v ≤ Fintype.card W) ∧ ∀ i < g, l (c i) = i + 1 := by
  classical
  have hg : g ≤ Fintype.card W := by
    have := card_le_card_of_injOn (s := range g) (t := univ) c (fun _ _ => by simp)
      (fun i hi j hj h => hc (by simpa using hi) (by simpa using hj) h)
    simpa using this
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · refine ⟨fun v => Fintype.equivFin W v, fun u v h => (Fintype.equivFin W).injective (Fin.ext h),
      fun v => (Fintype.equivFin W v).2.le, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have : Nonempty W := ⟨c 0⟩
  let f : W → ℕ := fun v => Function.invFunOn c {i | i < g} v + 1
  have hf : ∀ i < g, f (c i) = i + 1 := fun i hi => by
    have h1 : c i ∈ c '' {i | i < g} := ⟨i, hi, rfl⟩
    have := hc (Function.invFunOn_mem h1) hi (Function.invFunOn_eq h1)
    simp only [f, this]
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := W) (β := ℕ)
    (t := Icc 1 (Fintype.card W)) (by simp) (s := (range g).image c) (f := f) (by
      intro x hx
      simp only [mem_image, mem_range, exists_exists_and_eq_and] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hf i hi, mem_Icc]
      omega) (by
      intro x hx y hy h
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      rw [hf i hi, hf j hj] at h
      rw [Nat.succ_injective h])
  refine ⟨fun v => e v, fun u v h => e.injective (Subtype.ext h), fun v => (mem_Icc.1 (e v).2).2,
    fun i hi => ?_⟩
  exact (he _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)).trans (hf i hi)

/-- `m e^{-B √(log m)}` is not bounded. -/
theorem growth (B D K : ℝ) (hD : 0 < D) :
    ∃ m : ℕ, 2 ≤ m ∧ K < D * Real.exp (-B * √(Real.log m)) * m := by
  set R := max (B + 1) (max (K / D) 1) with hR
  have h1 : B + 1 ≤ R := le_max_left _ _
  have h2 : K / D ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.exp (R ^ 2))
  have hm2 : (2 : ℝ) ≤ m := by
    have : (1 : ℝ) + 1 ≤ Real.exp (R ^ 2) := by
      have := Real.add_one_le_exp (R ^ 2)
      nlinarith
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hL : R ^ 2 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hm0]; exact hm
  have hs : R ≤ √(Real.log m) := Real.le_sqrt_of_sq_le hL
  have hss : √(Real.log m) * √(Real.log m) = Real.log m :=
    Real.mul_self_sqrt ((sq_nonneg R).trans hL)
  refine ⟨m, by exact_mod_cast hm2, ?_⟩
  set s := √(Real.log m)
  have e : Real.exp (-B * s) * m = Real.exp (s * (s - B)) := by
    calc Real.exp (-B * s) * m = Real.exp (-B * s) * Real.exp (Real.log m) := by
          rw [Real.exp_log hm0]
      _ = _ := by rw [← Real.exp_add, ← hss]; congr 1; ring
  rw [mul_assoc, e, ← div_lt_iff₀' hD]
  have h4 : s ≤ s * (s - B) := by nlinarith
  linarith [Real.add_one_le_exp (s * (s - B))]

section

variable {W Z : Type*} [Fintype W] [Fintype Z] {H : SimpleGraph W} {r : ℝ}
  {θ : W → UnitAddCircle} {lam : Z → W → ℕ} {X : Finset ℕ}

open Classical in
theorem card_host (M N : ℕ) : Fintype.card ((W × (Z → Fin M)) × Option (Fin N)) =
    Fintype.card W * M ^ Fintype.card Z * (N + 1) := by simp

open Classical in
theorem host_minDegree [Nonempty W] (hr : 0 < r) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {γ : ℝ}
    (h : γ * (N + 1) ≤ N - (2 * N / r + 1)) :
    γ * Fintype.card ((W × (Z → Fin M)) × Option (Fin N)) ≤
      (host H r θ lam X M N hr).minDegree := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨x, hx⟩ := (host H r θ lam X M N hr).exists_minimal_degree_vertex
  rw [hx]
  refine le_trans ?_ (host_degree hr hN x)
  have e : (Fintype.card ((W × (Z → Fin M)) × Option (Fin N)) : ℝ) =
      Fintype.card (W × (Z → Fin M)) * (N + 1) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; push_cast; ring
  rw [e]
  calc γ * (Fintype.card (W × (Z → Fin M)) * (N + 1) : ℝ) =
      Fintype.card (W × (Z → Fin M)) * (γ * (N + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end

/-- The numerical part: `n = h M^k (N + 1)` with `M = (h + 1) m + 1` and
`ε = (m x)^k / n²`, where `x ≥ m E`. -/
theorem epsilon_bounds {h m x k N M : ℕ} {E : ℝ} (hh : 0 < h) (hm : 0 < m) (hx : x ≤ m)
    (hE : 0 < E) (hxE : m * E ≤ x) (hM : M = (h + 1) * m + 1) {n : ℝ}
    (hn : n = h * M ^ k * (N + 1)) :
    0 < n ∧ (((m * x) ^ k : ℕ) : ℝ) / n ^ 2 ≤ 1 ∧
      E ^ k * (1 / (h * (N + 1) * (h + 2) ^ k) ^ 2) ≤ (((m * x) ^ k : ℕ) : ℝ) / n ^ 2 := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx' : (x : ℝ) ≤ m := by exact_mod_cast hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM' : (M : ℝ) = (h + 1) * m + 1 := by rw [hM]; push_cast; ring
  have hMm : (M : ℝ) ≤ (h + 2) * m := by rw [hM']; linarith
  have hmM : (m : ℝ) ≤ M := by rw [hM']; nlinarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hnpos : 0 < n := by rw [hn]; positivity
  refine ⟨hnpos, ?_, ?_⟩
  · have hnm : (m : ℝ) ^ k ≤ n := by
      rw [hn]
      calc (m : ℝ) ^ k = 1 * m ^ k * 1 := by ring
        _ ≤ h * M ^ k * (N + 1) := by gcongr; linarith
    rw [div_le_one (by positivity)]
    push_cast
    calc ((m : ℝ) * x) ^ k ≤ (m * m) ^ k := by gcongr
      _ = (m ^ k) ^ 2 := by rw [mul_pow]; ring
      _ ≤ n ^ 2 := by gcongr
  · set A : ℝ := h * (N + 1) * (h + 2) ^ k with hA
    have hA0 : 0 < A := by positivity
    have hnA : n ≤ A * m ^ k := by
      rw [hn]
      calc (h : ℝ) * M ^ k * (N + 1) ≤ h * ((h + 2) * m) ^ k * (N + 1) := by gcongr
        _ = A * m ^ k := by rw [hA, mul_pow]; ring
    clear_value A
    rw [le_div_iff₀ (by positivity)]
    push_cast
    calc E ^ k * (1 / A ^ 2) * n ^ 2 ≤ E ^ k * (1 / A ^ 2) * (A * m ^ k) ^ 2 := by gcongr
      _ = (m * (m * E)) ^ k := by
          rw [mul_pow, mul_pow (m : ℝ), mul_pow (m : ℝ) E]
          field_simp
      _ ≤ (m * x) ^ k := by gcongr

open Classical in
/-- The graph `G` for one value of `m`, with all its properties. -/
theorem host_package {W Z : Type u} [Fintype W] [Fintype Z] {H : SimpleGraph W} {r : ℝ}
    {θ : W → UnitAddCircle} {lam : Z → W → ℕ} {X : Finset ℕ} {g m N : ℕ} {E γ : ℝ} (hr : 2 < r)
    (hθ : IsCircularColouring H r θ) (hE : ∃ u v, H.Adj u v)
    (hmin : ∀ ℓ c, IsDiwalk (Tight H r θ) ℓ c → g ≤ ℓ)
    (hmax : ∀ φ, IsCircularColouring H r φ → ∃ ℓ ≤ g, ∃ c, IsDiwalk (Tight H r φ) ℓ c)
    {cyc : Z → ℕ → W} (hcyc : ∀ c, IsDicycle (Tight H r θ) g c → ∃ ζ, ∀ i ≤ g, cyc ζ i = c i)
    (hcyc0 : ∀ ζ, cyc ζ g = cyc ζ 0) (hlam1 : ∀ ζ, Function.Injective (lam ζ))
    (hlam2 : ∀ ζ v, lam ζ v ≤ Fintype.card W) (hl : ∀ ζ, ∀ i < g, lam ζ (cyc ζ i) = i + 1)
    (hg : 3 ≤ g) (hgh : g ≤ Fintype.card W) (hm : 2 ≤ m) (hX1 : X ⊆ Icc 1 m) (hE0 : 0 < E)
    (hX2 : m * E ≤ X.card) (hX3 : MeanFree (Fintype.card W) X) (hN0 : 0 < N)
    (hN1 : γ * (N + 1) ≤ N - (2 * N / r + 1)) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (ε : ℝ), 0 < Fintype.card V ∧
      ε ≤ 1 ∧ E ^ Fintype.card Z * (1 / (Fintype.card W * (N + 1) *
        (Fintype.card W + 2) ^ Fintype.card Z) ^ 2) ≤ ε ∧
      γ * Fintype.card V ≤ G.minDegree ∧
      HasDisjointCopies H G (ε * (Fintype.card V : ℝ) ^ 2) ∧
      (G.labelledCopyCount H : ℝ) * m ≤
        (Fintype.card W ^ g * Fintype.card Z) * (Fintype.card V : ℝ) ^ Fintype.card W := by
  have hh0 : 0 < Fintype.card W := by omega
  have : Nonempty W := Fintype.card_pos_iff.1 hh0
  have hr0 : 0 < r := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = (Fintype.card W + 1) * m + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by omega
  obtain ⟨b1, b2, b3⟩ := epsilon_bounds (n := Fintype.card ((W × (Z → Fin M)) × Option (Fin N)))
    (k := Fintype.card Z) (N := N) hh0 (by omega : 0 < m)
    (by simpa using card_le_card hX1) hE0 hX2 hM (by rw [card_host]; push_cast; rfl)
  refine ⟨(W × (Z → Fin M)) × Option (Fin N), inferInstance, host H r θ lam X M N hr0, _,
    by exact_mod_cast b1, b2, b3, host_minDegree hr0 hM0 hN0 hN1, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact host_disjointCopies hr0 hX1 hlam1 hlam2 hM hE
  · have h2 := card_copies_le (N := N) hr hθ hmin hmax hcyc hcyc0 hl hg hgh hX3 hM0
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast (by rw [hM]; nlinarith : m ≤ M)
    refine (mul_le_mul_of_nonneg_left hmM (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast h2

open Classical in
/-- Graphs with large minimum degree, many edge-disjoint copies of `H` and few copies of `H`. -/
theorem exists_bad_graphs {W : Type u} [Fintype W] (H : SimpleGraph W) (hH : ¬ H.IsBipartite)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 - 2 / circularChromaticNumber H) :
    ∃ (k : ℕ) (A C K : ℝ), 0 < A ∧ 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (ε : ℝ), 0 < Fintype.card V ∧
        ε ≤ 1 ∧ Real.exp (-C * √(Real.log m)) ^ k * (1 / A ^ 2) ≤ ε ∧
        γ * Fintype.card V ≤ G.minDegree ∧
        HasDisjointCopies H G (ε * (Fintype.card V : ℝ) ^ 2) ∧
        (G.labelledCopyCount H : ℝ) * m ≤ K * (Fintype.card V : ℝ) ^ Fintype.card W := by
  have hr := two_lt_circularChromaticNumber_iff.2 hH
  set r := circularChromaticNumber H with hrdef
  have hr0 : 0 < r := by linarith
  have hE : ∃ u v, H.Adj u v := by
    by_contra hne
    push Not at hne
    exact hH ⟨Coloring.mk (fun _ => 0) fun {x y} h => absurd h (hne x y)⟩
  obtain ⟨θ, g, hθ, ⟨c₀, hc₀⟩, hmin, hmax⟩ := exists_max_girth hr
  have hg : 3 ≤ g := three_le_of_diwalk hr hc₀.1
  have hgh : g ≤ Fintype.card W := by
    have := card_le_card_of_injOn (s := range g) (t := univ) c₀ (fun _ _ => by simp)
      (fun i hi j hj h => hc₀.2 (by simpa using hi) (by simpa using hj) h)
    simpa using this
  have : Nonempty W := ⟨c₀ 0⟩
  -- the index type of the shortest directed cycles
  let ext : (Fin g → W) → ℕ → W := fun c i => c ⟨i % g, Nat.mod_lt _ (by omega)⟩
  let Z := {c : Fin g → W // IsDicycle (Tight H r θ) g (ext c)}
  let cyc : Z → ℕ → W := fun ζ => ext ζ.1
  have hext : ∀ c : ℕ → W, c g = c 0 → ∀ i ≤ g, ext (fun i => c i) i = c i := by
    intro c hc i hi
    simp only [ext]
    rcases hi.lt_or_eq with h | rfl
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_self, hc]
  have hcyc : ∀ c, IsDicycle (Tight H r θ) g c → ∃ ζ : Z, ∀ i ≤ g, cyc ζ i = c i := by
    intro c hc
    have h := hext c hc.1.2.1
    refine ⟨⟨fun i => c i, ⟨hc.1.1, ?_, fun i hi => ?_⟩, fun i hi j hj he => ?_⟩, h⟩
    · rw [h g le_rfl, h 0 (by omega), hc.1.2.1]
    · rw [h i hi.le, h (i + 1) hi]; exact hc.1.2.2 i hi
    · rw [h i (le_of_lt hi), h j (le_of_lt hj)] at he
      exact hc.2 hi hj he
  choose lam hlam1 hlam2 hlam3 using fun ζ : Z => exists_labelling ζ.2.2
  obtain ⟨C, hC, hB⟩ := lemma_6 (Fintype.card W)
  -- the number of sets `B_t`
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 + γ) / (1 - 2 / r - γ))
  have hgap : 0 < 1 - 2 / r - γ := by linarith
  rw [div_le_iff₀ hgap] at hN
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hN; linarith
    · exact h
  have hN1 : γ * (N + 1) ≤ N - (2 * N / r + 1) := by
    have : (2 : ℝ) * N / r = N * (2 / r) := by ring
    rw [this]; nlinarith
  have hh0 : 0 < Fintype.card W := by omega
  refine ⟨Fintype.card Z, Fintype.card W * (N + 1) * (Fintype.card W + 2) ^ Fintype.card Z, C,
    Fintype.card W ^ g * Fintype.card Z, by positivity, hC, fun m hm => ?_⟩
  obtain ⟨X, hX1, hX2, hX3⟩ := hB m hm
  exact host_package hr hθ hE hmin hmax hcyc (fun ζ => ζ.2.1.2.1) hlam1 hlam2 hlam3 hg hgh hm hX1
    (Real.exp_pos _) hX2 hX3 hN0 hN1

/-- **Theorem 1.** Every non-bipartite graph `H` satisfies `δ_poly(H) ≥ 1 - 2/χ_c(H)`. -/
theorem theorem_1 {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : ¬ H.IsBipartite) :
    1 - 2 / circularChromaticNumber H ≤ polyRemovalThreshold H := by
  classical
  refine le_csInf ⟨1, one_mem_polyRemovalSet H⟩ ?_
  rintro γ ⟨hγ0, -, μ, hμ, hpoly⟩
  by_contra hlt
  obtain ⟨k, A, C, K, hA, hC, hbad⟩ := exists_bad_graphs H hH hγ0 (not_le.1 hlt)
  obtain ⟨m, hm2, hm⟩ := growth (k * C / μ) (μ * (1 / A ^ 2) ^ (1 / μ)) K (by positivity)
  obtain ⟨V, _, G, ε, hV, hε1, hε2, hdeg, hdis, hcop⟩ := hbad m hm2
  set E := Real.exp (-C * √(Real.log m)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε2
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have h1 := removalDensity_mul_le G hdeg hdis
  have h3 : removalDensity ε H γ * m ≤ K := by
    have hp : (0 : ℝ) < (Fintype.card V : ℝ) ^ Fintype.card W := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    calc removalDensity ε H γ * m * (Fintype.card V : ℝ) ^ Fintype.card W
        = removalDensity ε H γ * (Fintype.card V : ℝ) ^ Fintype.card W * m := by ring
      _ ≤ G.labelledCopyCount H * m := by gcongr
      _ ≤ _ := hcop
  have h4 := hpoly ε hε0 hε1
  have h5 : μ * (1 / A ^ 2) ^ (1 / μ) * Real.exp (-(k * C / μ) * √(Real.log m)) ≤
      μ * ε ^ (1 / μ) := by
    have e : Real.exp (-(k * C / μ) * √(Real.log m)) = (E ^ k) ^ (1 / μ) := by
      rw [hEdef, ← Real.exp_nat_mul, ← Real.exp_mul]
      congr 1; ring
    rw [e, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), mul_comm (1 / A ^ 2)]
    gcongr
  have h6 := (mul_le_mul_of_nonneg_right (h5.trans h4) (Nat.cast_nonneg m)).trans h3
  exact absurd hm (not_lt.2 h6)

end PolynomialRemovalThresholdsDense
