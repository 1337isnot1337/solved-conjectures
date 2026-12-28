import Conjectures.SmallClassUniversal.Host
import Conjectures.SmallClassUniversal.NoHost
import Conjectures.SmallClassUniversal.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Bounded-degree universal graphs and the number of balls

Lehner's Problem 35.3 asks for a small class of graphs of maximum degree at most `3` that has no
countable host of finite maximum degree.  A class is small if the number of isomorphism types of
balls of radius `r` is bounded by an exponential function of `r`.

* `SmallClassUniversal.exists_host` (in `Host`): Theorem 1.  Every class with at most `C ^ r` ball
  types for all `r ≥ 1` has a host of finite maximum degree, with an explicit degree bound, that
  contains all members as induced subgraphs.
* `no_small_class_without_host`: the answer to the problem, for balls counted without roots.
* `exists_class_without_host`: Theorem 2.  An exponential bound is the best possible.
* `host_iff_exponential`: the corollary.
* `exists_class_without_weak_hosts`: the class of Theorem 2 has a member that none of countably many
  given graphs of finite maximum degree contains, even in the weaker sense of Petrunin.
-/

namespace SmallClassUniversal

open Filter
open scoped ENNReal

/-! ### The growth condition -/

theorem frequently_of_limsup {f : ℕ → ℕ}
    (hlim : limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop = ⊤) (C N : ℕ) :
    ∃ r ≥ N, C ^ r ≤ f r := by
  have h1 : (C : ℝ≥0∞) < limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop := by
    rw [hlim]; exact ENNReal.natCast_lt_top C
  obtain ⟨r, hr, h2⟩ := (frequently_atTop.1 (frequently_lt_of_lt_limsup (by isBoundedDefault) h1))
    (N + 1)
  refine ⟨r, by omega, ?_⟩
  have h3 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h4 := (ENNReal.le_rpow_inv_iff h3).1 (by simpa only [one_div] using h2.le)
  rw [ENNReal.rpow_natCast] at h4
  exact_mod_cast h4

theorem limsup_eq_top {f : ℕ → ℕ} (hf : ¬ ∃ C : ℝ, ∀ r ≥ 1, (f r : ℝ) ≤ C ^ r) :
    limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop = ⊤ := by
  by_contra hne
  obtain ⟨B, hB⟩ := ENNReal.exists_nat_gt hne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hB (by isBoundedDefault))
  refine hf ⟨((B + 1 + ∑ r ∈ Finset.range N, f r : ℕ) : ℝ), fun r hr => ?_⟩
  rcases Nat.lt_or_ge r N with h | h
  · have h1 : f r ≤ B + 1 + ∑ r ∈ Finset.range N, f r :=
      (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h)).trans
        (Nat.le_add_left _ _)
    exact_mod_cast h1.trans (Nat.le_self_pow (by omega) _)
  · have h3 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have h4 := (ENNReal.rpow_inv_le_iff h3).1 (by simpa only [one_div] using (hN r h).le)
    rw [ENNReal.rpow_natCast] at h4
    have h5 : f r ≤ B ^ r := by exact_mod_cast h4
    exact_mod_cast h5.trans (Nat.pow_le_pow_left (by omega) _)

/-! ### Theorem 2 -/

theorem four_pow_le {r : ℕ} (hr : 24 ≤ r) : (4 * (r + 2) ^ 2) ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ 2 r]
    have h1 : 5 * (r + 1 + 2) ^ 2 ≤ 7 * (r + 2) ^ 2 := by nlinarith
    have h2 : (5 * (r + 1 + 2) ^ 2) ^ 2 ≤ (7 * (r + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith

/-- The arithmetic behind the bound on the number of ball types. -/
theorem count_bound {f h ρ : ℕ → ℕ} (hf : Monotone f) (hf2 : ∀ r, 2 ^ r ≤ f r)
    (hh : ∀ k, h k = 20 * (ρ k + 1)) (hρ : ∀ k, 2 * ρ k + 1 ≤ ρ (k + 1)) (hρ0 : ∀ k, 24 ≤ ρ k)
    (hfρ : ∀ k, ((k + 2) ^ 400) ^ ρ k ≤ f (ρ k)) (n r : ℕ) (hr : ρ n ≤ r) :
    (∏ k ∈ Finset.range (n + 1), (k + 2) ^ (2 * h k)) *
      (∑ k ∈ Finset.range (n + 1), 2 ^ (h k + 1) + (r + 2) ^ 2) ≤ f r := by
  have hstep : ∀ k, 2 * h k ≤ h (k + 1) := fun k => by have := hρ k; rw [hh, hh]; omega
  have hpos : ∀ k, 20 ≤ h k := fun k => by rw [hh]; omega
  have h1 : ∀ n, ∑ k ∈ Finset.range (n + 1), h k ≤ 2 * h n := by
    intro n
    induction n with
    | zero => simp; omega
    | succ n ih => rw [Finset.sum_range_succ]; have := hstep n; omega
  have h2 : ∀ n, ∑ k ∈ Finset.range (n + 1), 2 ^ (h k + 1) ≤ 2 ^ (h n + 2) := by
    intro n
    induction n with
    | zero => simp [pow_succ]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h3 : 2 ^ (h n + 2) ≤ 2 ^ (h (n + 1) + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by have := hstep n; have := hpos n; omega)
      have h4 : 2 ^ (h (n + 1) + 2) = 2 * 2 ^ (h (n + 1) + 1) := by rw [← pow_succ']
      omega
  have h3 : ∏ k ∈ Finset.range (n + 1), (k + 2) ^ (2 * h k) ≤ (n + 2) ^ (4 * h n) := by
    calc ∏ k ∈ Finset.range (n + 1), (k + 2) ^ (2 * h k)
        ≤ ∏ k ∈ Finset.range (n + 1), (n + 2) ^ (2 * h k) :=
          Finset.prod_le_prod fun k hk => Nat.pow_le_pow_left
            (by have := Finset.mem_range.1 hk; omega) _
      _ = (n + 2) ^ (2 * ∑ k ∈ Finset.range (n + 1), h k) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by have := h1 n; omega)
  have h4 : ∑ k ∈ Finset.range (n + 1), 2 ^ (h k + 1) + (r + 2) ^ 2 ≤
      (n + 2) ^ h n * (4 * (r + 2) ^ 2) := by
    have h5 : 2 ^ h n ≤ (n + 2) ^ h n := Nat.pow_le_pow_left (by omega) _
    have h6 : 2 ^ 20 ≤ 2 ^ h n := Nat.pow_le_pow_right (by norm_num) (hpos n)
    have h7 := h2 n
    have h8 : 2 ^ (h n + 2) = 4 * 2 ^ h n := by rw [pow_add]; ring
    have h9 : 4 ≤ (r + 2) ^ 2 := by nlinarith
    calc _ ≤ 4 * 2 ^ h n + (r + 2) ^ 2 := by omega
      _ ≤ 2 ^ h n * (4 * (r + 2) ^ 2) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ h5
  have h5 : ((n + 2) ^ (5 * h n)) ^ 2 ≤ f r := by
    refine le_trans ?_ ((hfρ n).trans (hf hr))
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by have := hρ0 n; rw [hh]; omega)
  have h6 : (4 * (r + 2) ^ 2) ^ 2 ≤ f r := (four_pow_le ((hρ0 n).trans hr)).trans (hf2 r)
  refine (Nat.mul_le_mul h3 h4).trans ?_
  have h7 : (n + 2) ^ (4 * h n) * ((n + 2) ^ h n * (4 * (r + 2) ^ 2)) =
      (n + 2) ^ (5 * h n) * (4 * (r + 2) ^ 2) := by
    rw [← mul_assoc, ← pow_add]; congr 2; ring
  rw [h7]
  refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).1 ?_
  rw [mul_pow, sq (f r)]
  exact Nat.mul_le_mul h5 h6

/-- The last member of an increasing sequence that is at most `r`. -/
theorem exists_last_le {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {r : ℕ} (hr : ρ 0 ≤ r) :
    ∃ n, ρ n ≤ r ∧ ∀ k, n + 1 ≤ k → r < ρ k := by
  have hex : ∃ k, r < ρ k := ⟨r + 1, (Nat.lt_succ_self r).trans_le hρ.le_apply⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0] at this; omega
  refine ⟨n, Nat.le_of_not_lt (Nat.find_min hex (by omega)), fun k hk => ?_⟩
  have h3 := Nat.find_spec hex
  rw [hn] at h3
  exact h3.trans_le (hρ.monotone hk)

/-- The class of Theorem 2, with the conclusion for countably many possible hosts. -/
theorem exists_class_without_hosts (f : ℕ → ℕ) (hf : Monotone f) (hf2 : ∀ r, 2 ^ r ≤ f r)
    (hlim : limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop = ⊤) :
    ∃ 𝒢 : Set Gph,
      (∀ g ∈ 𝒢, g.graph.Connected ∧ MaxDegLE g.graph 3 ∧ ∃ v, (g.graph.neighborSet v).encard = 3) ∧
      (∀ᶠ r in atTop, BallCountLE 𝒢 r (f r)) ∧
      ∀ H : ℕ → Gph, (∀ l, FiniteMaxDeg (H l).graph) →
        ∃ g ∈ 𝒢, ∀ l, ¬ g.graph.IsContained (H l).graph := by
  choose ch hch1 hch2 using fun i N : ℕ => frequently_of_limsup hlim ((i + 2) ^ 400) N
  -- the radii
  let ρ : ℕ → ℕ := fun n => Nat.rec (ch 0 24) (fun i x => ch (i + 1) (2 * x + 2 * i + 24)) n
  have hρs : ∀ k, 2 * ρ k + 2 * k + 24 ≤ ρ (k + 1) := fun k => hch1 _ _
  have hρ0 : ∀ k, 24 ≤ ρ k ∧ 2 * k + 2 ≤ ρ k := by
    intro k
    cases k with
    | zero => have : 24 ≤ ρ 0 := hch1 _ _
              omega
    | succ k => have := hρs k; omega
  have hfρ : ∀ k, ((k + 2) ^ 400) ^ ρ k ≤ f (ρ k) := by
    intro k
    cases k with
    | zero => exact hch2 _ _
    | succ k => exact hch2 _ _
  have hmono : StrictMono ρ := strictMono_nat_of_lt_succ fun k => by have := hρs k; omega
  let s : ℕ → ℕ := fun k => 2 * (ρ k + 1)
  let h : ℕ → ℕ := fun k => 10 * s k
  have hh : ∀ k, h k = 20 * (ρ k + 1) := fun k => by simp only [h, s]; ring
  choose F hF1 hF2 using fun k : ℕ => exists_unpackable (D := k + 1) (s := s k) (by omega)
    (by have := (hρ0 k).2; simp only [s]; omega)
  refine ⟨chainClass (h := h) F, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨chain_connected _, chain_maxDeg _, _, chain_degree_three _⟩
  · filter_upwards [eventually_ge_atTop (ρ 0)] with r hr
    obtain ⟨n, h1, h2⟩ := exists_last_le hmono hr
    have h3 := ballCount_chains (h := h) F (s := s) hF1 (I := n + 1) (r := r)
      (fun k hk => by have := h2 k hk; simp only [s]; omega)
      (fun k hk => by have := h2 k hk; rw [hh]; omega)
    refine h3.mono ?_
    exact_mod_cast count_bound hf hf2 hh (fun k => by have := hρs k; omega) (fun k => (hρ0 k).1)
      hfρ n r h1
  · intro H hH
    exact no_hosts (fun k => rfl) (fun k => by
      have h1 := (hρ0 k).2
      have h2 := hh k
      change k + 1 ≤ h k
      omega) hF2 H hH

/-- **Theorem 2.**  Let `f` be nondecreasing with `f r ≥ 2 ^ r` and `limsup f(r)^(1/r) = ∞`.  Then
there is a class of connected graphs of maximum degree `3` with at most `f r` types of rooted balls
of radius `r` for all large `r` that has no host of finite maximum degree. -/
theorem exists_class_without_host (f : ℕ → ℕ) (hf : Monotone f) (hf2 : ∀ r, 2 ^ r ≤ f r)
    (hlim : limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop = ⊤) :
    ∃ 𝒢 : Set Gph,
      (∀ g ∈ 𝒢, g.graph.Connected ∧ MaxDegLE g.graph 3 ∧ ∃ v, (g.graph.neighborSet v).encard = 3) ∧
      (∀ᶠ r in atTop, BallCountLE 𝒢 r (f r)) ∧
      ¬ ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsContained H.graph := by
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_class_without_hosts f hf hf2 hlim
  refine ⟨𝒢, h1, h2, ?_⟩
  rintro ⟨H, hH, hc⟩
  obtain ⟨g, hg, hn⟩ := h3 (fun _ => H) (fun _ => hH)
  exact hn 0 (hc g hg)

/-! ### The corollary and the answer to the problem -/

/-- A class of bounded degree whose ball counts are eventually at most `C ^ r` has a host. -/
theorem exists_host_of_eventually {d : ℕ} {C : ℝ} (𝒢 : Set Gph)
    (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph d) (hβ : ∀ᶠ r in atTop, BallCountLE 𝒢 r (C ^ r)) :
    ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsIndContained H.graph := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hβ
  let S : ℝ := ∑ r ∈ Finset.range N, (Nat.card (BallType 𝒢 r) : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hC := abs_nonneg C
  have hlf : ∀ g ∈ 𝒢, ∀ v, (g.graph.neighborSet v).Finite := fun g hg v =>
    Set.finite_of_encard_le_coe (hd g hg v)
  refine (exists_host (C := |C| + 1 + S) (by linarith) 𝒢 hlf fun r hr => ?_).1
  refine ⟨finite_ballType hd r, ?_⟩
  rcases Nat.lt_or_ge r N with h | h
  · have h1 : (Nat.card (BallType 𝒢 r) : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun r => (Nat.card (BallType 𝒢 r) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 h)
    exact (h1.trans (by linarith)).trans (le_self_pow₀ (by linarith) (by omega))
  · refine (hN r h).2.trans ((le_abs_self _).trans ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ hC (by linarith) r

/-- **Corollary.**  Let `f` be nondecreasing with `f r ≥ 2 ^ r`.  Every class of graphs of maximum
degree at most `3` with at most `f r` ball types for all large `r` has a host of finite maximum
degree if and only if `f r ≤ C ^ r` for some `C` and all `r ≥ 1`. -/
theorem host_iff_exponential (f : ℕ → ℕ) (hf : Monotone f) (hf2 : ∀ r, 2 ^ r ≤ f r) :
    (∀ 𝒢 : Set Gph, (∀ g ∈ 𝒢, MaxDegLE g.graph 3) → (∀ᶠ r in atTop, BallCountLE 𝒢 r (f r)) →
      ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsContained H.graph) ↔
    ∃ C : ℝ, ∀ r ≥ 1, (f r : ℝ) ≤ C ^ r := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨𝒢, h1, h2, h3⟩ := exists_class_without_host f hf hf2 (limsup_eq_top hc)
    exact h3 (h 𝒢 (fun g hg => (h1 g hg).2.1) h2)
  · rintro ⟨C, hC⟩ 𝒢 hd hβ
    obtain ⟨H, h1, h2⟩ := exists_host_of_eventually (C := C) 𝒢 hd (by
      filter_upwards [hβ, eventually_ge_atTop 1] with r hr hr1 using hr.mono (hC r hr1))
    exact ⟨H, h1, fun g hg => (h2 g hg).isContained⟩

/-- **The answer to Lehner's Problem 35.3.**  If the number of isomorphism types of balls of radius
`r`, counted without their roots, in a class of graphs of maximum degree at most `3` is bounded by
an exponential function of `r`, then the class has a host of finite maximum degree.  It contains
all members as induced subgraphs. -/
theorem no_small_class_without_host (𝒢 : Set Gph) (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph 3)
    (hsmall : ∃ A C : ℝ, ∀ r, UnrootedCountLE 𝒢 r (A * C ^ r)) :
    ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsIndContained H.graph := by
  obtain ⟨A, C, h⟩ := hsmall
  refine exists_host_of_eventually (C := 4 * ((|A| + 1) * |C|)) 𝒢 hd ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine (ballCountLE_of_unrooted hd (h r)).mono ?_
  have h1 : A * C ^ r ≤ (|A| + 1) ^ r * |C| ^ r := by
    calc A * C ^ r ≤ |A * C ^ r| := le_abs_self _
      _ = |A| * |C| ^ r := by rw [abs_mul, abs_pow]
      _ ≤ (|A| + 1) ^ r * |C| ^ r := by
        have h2 := abs_nonneg A
        have h3 : |A| ≤ (|A| + 1) ^ r :=
          (by linarith : |A| ≤ |A| + 1).trans (le_self_pow₀ (by linarith) (by omega))
        gcongr
  rw [mul_pow, mul_pow]
  push_cast
  norm_num
  exact h1

/-! ### Weaker maps -/

/-- Petrunin's weaker notion of containment: a map between the vertex sets that takes every value at
most `K` times and sends adjacent vertices to vertices at distance at most `K`. -/
def WeaklyContained {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (K : ℕ) : Prop :=
  ∃ φ : V → W, (∀ w, (φ ⁻¹' {w}).encard ≤ K) ∧ ∀ a b, G.Adj a b → H.edist (φ a) (φ b) ≤ K

/-- The graph `H^(K)`: `K` copies of every vertex, joined if the vertices have distance at most
`K`. -/
def blowUp {W : Type} (H : SimpleGraph W) (K : ℕ) : SimpleGraph (W × Fin K) where
  Adj x y := x ≠ y ∧ H.edist x.1 y.1 ≤ K
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem blowUp_finiteMaxDeg {W : Type} {H : SimpleGraph W} (hH : FiniteMaxDeg H) (K : ℕ) :
    FiniteMaxDeg (blowUp H K) := by
  obtain ⟨D, hD⟩ := hH
  refine ⟨(D + 1) ^ K * K, fun x => ?_⟩
  have hfin : (ball H x.1 K).Finite := Set.finite_of_encard_le_coe (encard_ball_le hD x.1 K)
  have hsub : (blowUp H K).neighborSet x ⊆ ball H x.1 K ×ˢ (Set.univ : Set (Fin K)) :=
    fun y hy => ⟨hy.2, Set.mem_univ _⟩
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  push_cast
  gcongr
  exact_mod_cast encard_ball_le hD x.1 K

theorem isContained_blowUp {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : ℕ}
    (h : WeaklyContained G H K) : G.IsContained (blowUp H K) := by
  classical
  obtain ⟨φ, h1, h2⟩ := h
  have h3 : ∀ w, ∃ e : (φ ⁻¹' {w} : Set V) → Fin K, Function.Injective e := by
    intro w
    have hfin := (Set.finite_of_encard_le_coe (h1 w)).fintype
    have hc : Fintype.card (φ ⁻¹' {w} : Set V) ≤ Fintype.card (Fin K) := by
      have h4 := h1 w
      rw [Set.encard, ENat.card_eq_coe_fintype_card] at h4
      rw [Fintype.card_fin]
      exact_mod_cast h4
    exact ⟨_, (Function.Embedding.nonempty_of_card_le hc).some.injective⟩
  choose e he using h3
  have hinj : Function.Injective fun v => (φ v, e (φ v) ⟨v, rfl⟩) := by
    intro a b hab
    have h4 : φ a = φ b := congrArg Prod.fst hab
    have key : ∀ w (ha : φ a = w) (hb : φ b = w), e w ⟨a, ha⟩ = e w ⟨b, hb⟩ → a = b :=
      fun w ha hb h => congrArg Subtype.val (he w h)
    refine key (φ b) h4 rfl ?_
    have h5 : e (φ a) ⟨a, rfl⟩ = e (φ b) ⟨b, rfl⟩ := congrArg Prod.snd hab
    rw [← h5]
    have h6 : ∀ w (h : φ a = w), e w ⟨a, h⟩ = e (φ a) ⟨a, rfl⟩ := by rintro _ rfl; rfl
    exact h6 _ h4
  exact ⟨⟨⟨_, fun {a b} hab => ⟨fun h => hab.ne (hinj h), h2 a b hab⟩⟩, hinj⟩⟩

/-- **Several hosts and weaker maps.**  The class of Theorem 2 can be chosen such that for every
sequence `H 0, H 1, …` of countable graphs of finite maximum degree some member has no map to any
`H l` that takes every value at most `K` times and sends adjacent vertices to vertices at distance
at most `K`, for any `K`. -/
theorem exists_class_without_weak_hosts (f : ℕ → ℕ) (hf : Monotone f) (hf2 : ∀ r, 2 ^ r ≤ f r)
    (hlim : limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop = ⊤) :
    ∃ 𝒢 : Set Gph,
      (∀ g ∈ 𝒢, g.graph.Connected ∧ MaxDegLE g.graph 3 ∧ ∃ v, (g.graph.neighborSet v).encard = 3) ∧
      (∀ᶠ r in atTop, BallCountLE 𝒢 r (f r)) ∧
      ∀ H : ℕ → Gph, (∀ l, FiniteMaxDeg (H l).graph) →
        ∃ g ∈ 𝒢, ∀ l K, ¬ WeaklyContained g.graph (H l).graph K := by
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_class_without_hosts f hf hf2 hlim
  refine ⟨𝒢, h1, h2, fun H hH => ?_⟩
  obtain ⟨g, hg, hn⟩ := h3
    (fun n => ⟨(H n.unpair.1).V × Fin n.unpair.2, blowUp (H n.unpair.1).graph n.unpair.2⟩)
    (fun n => blowUp_finiteMaxDeg (hH _) _)
  refine ⟨g, hg, fun l K hK => hn (Nat.pair l K) ?_⟩
  have key : ∀ q : ℕ × ℕ, q = (l, K) → g.graph.IsContained (blowUp (H q.1).graph q.2) := by
    rintro _ rfl; exact isContained_blowUp hK
  exact key _ (Nat.unpair_pair l K)

section Further

/-! ### Consequences of Theorem 2 stated in the text -/

/-- Theorem 2 for balls counted without their roots. -/
theorem exists_class_without_host_unrooted (f : ℕ → ℕ) (hf : Monotone f) (hf2 : ∀ r, 2 ^ r ≤ f r)
    (hlim : limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop = ⊤) :
    ∃ 𝒢 : Set Gph,
      (∀ g ∈ 𝒢, g.graph.Connected ∧ MaxDegLE g.graph 3 ∧ ∃ v, (g.graph.neighborSet v).encard = 3) ∧
      (∀ᶠ r in atTop, UnrootedCountLE 𝒢 r (f r)) ∧
      ¬ ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsContained H.graph := by
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_class_without_host f hf hf2 hlim
  exact ⟨𝒢, h1, h2.mono fun r hr => UnrootedCountLE.of_rooted hr, h3⟩

/-- **The second convention of the text.**  A bound that is exponential in the largest possible size
of a ball does not suffice: some class of connected graphs of maximum degree `3` with at most
`2 ^ 2 ^ r` ball types for all large `r` has no host of finite maximum degree. -/
theorem double_exponential_not_enough :
    ∃ 𝒢 : Set Gph, (∀ g ∈ 𝒢, g.graph.Connected ∧ MaxDegLE g.graph 3) ∧
      (∀ᶠ r in atTop, BallCountLE 𝒢 r (2 ^ 2 ^ r)) ∧
      ¬ ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsContained H.graph := by
  have hlim : ¬ ∃ C : ℝ, ∀ r ≥ 1, ((2 ^ 2 ^ r : ℕ) : ℝ) ≤ C ^ r := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |C|
    have h1 := hC (2 * n + 5) (by omega)
    have h2 : C ^ (2 * n + 5) ≤ ((2 ^ n) ^ (2 * n + 5) : ℕ) := by
      have h3 : |C| ≤ ((2 ^ n : ℕ) : ℝ) :=
        hn.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      calc C ^ (2 * n + 5) ≤ |C| ^ (2 * n + 5) := by rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((2 ^ n : ℕ) : ℝ) ^ (2 * n + 5) := pow_le_pow_left₀ (abs_nonneg C) h3 _
        _ = _ := by push_cast; rfl
    have h4 : 2 ^ 2 ^ (2 * n + 5) ≤ (2 ^ n) ^ (2 * n + 5) := by exact_mod_cast h1.trans h2
    rw [← pow_mul, Nat.pow_le_pow_iff_right (by norm_num)] at h4
    have h5 : n < 2 ^ n := Nat.lt_two_pow_self
    have h6 : 2 ^ (2 * n + 5) = 32 * (2 ^ n * 2 ^ n) := by rw [pow_add, two_mul, pow_add]; ring
    nlinarith
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_class_without_host (fun r => 2 ^ 2 ^ r)
    (fun a b hab => Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hab))
    (fun r => Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le) (limsup_eq_top hlim)
  exact ⟨𝒢, fun g hg => ⟨(h1 g hg).1, (h1 g hg).2.1⟩,
    h2.mono fun r hr => hr.mono (by push_cast; exact le_rfl), h3⟩

/-- **Good radii are not enough.**  Some class of connected graphs of maximum degree `3` has at most
`2 ^ r` ball types of radius `r` for infinitely many `r`, but no host of finite maximum degree. -/
theorem exponential_at_infinitely_many_radii_not_enough :
    ∃ 𝒢 : Set Gph, (∀ g ∈ 𝒢, g.graph.Connected ∧ MaxDegLE g.graph 3) ∧
      (∃ᶠ r in atTop, BallCountLE 𝒢 r (2 ^ r)) ∧
      ¬ ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsContained H.graph := by
  let e : ℕ → ℕ := fun r => max r
    (((Finset.range (r + 1)).filter fun i => i.factorial ≤ r).sup fun i => i * i.factorial)
  have he : ∀ i, i * i.factorial ≤ e i.factorial := fun i => by
    refine le_trans ?_ (le_max_right _ _)
    have hi : i ∈ (Finset.range (i.factorial + 1)).filter fun j => j.factorial ≤ i.factorial := by
      simp only [Finset.mem_filter, Finset.mem_range, le_refl, and_true]
      exact Nat.lt_succ_of_le i.self_le_factorial
    exact Finset.le_sup (f := fun i => i * i.factorial) hi
  have he2 : ∀ i, e (i * i.factorial) = i * i.factorial := fun i => by
    refine max_eq_left (Finset.sup_le fun j hj => ?_)
    have h1 := (Finset.mem_filter.1 hj).2
    have hji : j ≤ i := by
      by_contra hc
      have h2 := Nat.factorial_le (Nat.succ_le_of_lt (Nat.lt_of_not_le hc))
      rw [Nat.succ_eq_add_one, Nat.factorial_succ, Nat.add_mul, one_mul] at h2
      have := i.factorial_pos
      omega
    exact Nat.mul_le_mul hji (Nat.factorial_le hji)
  have hmono : Monotone e := fun a b hab => max_le_max hab (Finset.sup_mono fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega)
  have hlim : ¬ ∃ C : ℝ, ∀ r ≥ 1, ((2 ^ e r : ℕ) : ℝ) ≤ C ^ r := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |C|
    have hp := n.factorial_pos
    have h1 := hC n.factorial hp
    have h2 : C ^ n.factorial < ((2 ^ n) ^ n.factorial : ℕ) := by
      have h3 : |C| < ((2 ^ n : ℕ) : ℝ) :=
        hn.trans (by exact_mod_cast Nat.lt_two_pow_self (n := n))
      calc C ^ n.factorial ≤ |C| ^ n.factorial := by rw [← abs_pow]; exact le_abs_self _
        _ < ((2 ^ n : ℕ) : ℝ) ^ n.factorial := pow_lt_pow_left₀ h3 (abs_nonneg C) hp.ne'
        _ = _ := by push_cast; rfl
    have h4 : 2 ^ e n.factorial < (2 ^ n) ^ n.factorial := by exact_mod_cast h1.trans_lt h2
    rw [← pow_mul, Nat.pow_lt_pow_iff_right (by norm_num)] at h4
    exact absurd (he n) (Nat.not_le.2 h4)
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_class_without_host (fun r => 2 ^ e r)
    (fun a b hab => Nat.pow_le_pow_right (by norm_num) (hmono hab))
    (fun r => Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)) (limsup_eq_top hlim)
  refine ⟨𝒢, fun g hg => ⟨(h1 g hg).1, (h1 g hg).2.1⟩, ?_, h3⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine frequently_atTop.2 fun a => ⟨(a + N) * (a + N).factorial, ?_, ?_⟩
  · exact (Nat.le_add_right a N).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  · refine (hN _ ((Nat.le_add_left N a).trans
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))).mono ?_
    rw [he2]; push_cast; exact le_rfl

end Further

end SmallClassUniversal
