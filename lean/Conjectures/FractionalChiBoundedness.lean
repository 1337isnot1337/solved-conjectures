import Conjectures.FractionalChiBoundedness.Basic
import Conjectures.FractionalChiBoundedness.Primes
import Conjectures.FractionalChiBoundedness.Shift
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A small fractional chromatic number does not make a χ-bounded class polynomially χ-bounded

Two questions of Tung Nguyen (Problem 16 of the 2026 Barbados Graph Theory Workshop) ask whether a
bound for the fractional chromatic number helps to bound the chromatic number in a hereditary
class. Both answers are no.

* `theorem_1`: for a prime `p`, `k ≥ p` and `ε > 0` there is a finite graph with clique number `p`,
  chromatic number larger than `k` and fractional chromatic number at most `p + ε`, whose induced
  subgraphs with clique number `m < p` have chromatic number at most `(m + 2 choose 3)`.
* `corollary_2`, `exists_class_question1`, `not_question1`: the answer to question 1.
* `corollary_3`, `exists_class_question2`, `not_question2`, `not_question2_poly`: the answers to
  both forms of question 2.
* `exists_graph`, `exists_class_with_bounding_function`: the claims of Section 5 of the written
  proof. Every function `f` with `f 1 = 1` and `f n ≥ (3n + 1 choose 3)` for `n ≥ 2`, with infinite
  values allowed, is the optimal χ-bounding function of a hereditary class whose graphs have
  fractional chromatic number at most `(3ω + 1 choose 3)`.

The graphs are not those of the written proof. That proof uses a digraph on a sphere, Dold's
theorem, a compactness argument and the partite construction of Nešetřil and Rödl. Here the
digraph is a shift graph with levels (`Conjectures.FractionalChiBoundedness.Shift`), Ramsey's
theorem replaces Dold's theorem, and a random order replaces the random projection. No published
theorem is assumed.
-/

namespace FractionalChiBoundedness

open Finset SimpleGraph

/-! ### The graphs -/

/-- The graphs of `Shift.lean` with their three properties. -/
theorem exists_order {p k : ℕ} (hp : 2 ≤ p) (hk : p ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (_ : Finite V) (D : Graded V),
      (∀ S : Set (ZMod p), 1 ∈ S → ¬ (D.graph p S).Colorable k) ∧
      (∀ (S : Set (ZMod p)) (n : ℕ), n ≤ k + 1 → (∀ l, 1 ≤ l → l < n → (l : ZMod p) ∈ S) →
        n ≤ (D.graph p S).cliqueNum) ∧
      FinGraph.chif ⟨V, D.graph p {x | x ≠ 0}⟩ ≤ p + ε := by
  classical
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * k / ε)
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
    exact_mod_cast this
  set r := 2 * k + q * p with hr'
  have hr : k < r := by
    have := Nat.mul_pos hq0 (show 0 < p by omega)
    omega
  -- the residue `1` alone is enough, by monotonicity
  obtain ⟨N₀, hN₀⟩ := Vert.exists_not_colorable (p := p) (S := {1}) hr rfl
  set N := max N₀ (r + k)
  refine ⟨Vert r N k, inferInstance, Vert.order hr, fun S hS h => ?_, fun S n hn hS => ?_, ?_⟩
  · exact hN₀ N (le_max_left _ _)
      (h.mono_left (Graded.graph_mono _ (Set.singleton_subset_iff.2 hS)))
  · exact Vert.le_cliqueNum hr (le_max_right _ _) hn hS
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hrR : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le k).trans_lt hr
  have hNR : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := FinGraph.chif_le_of_family (Ω := Equiv.Perm (Fin N))
    ⟨Vert r N k, (Vert.order hr).graph p {x | x ≠ 0}⟩ (fun _ => (r : ℝ) / (q * N.factorial))
    (fun σ => ((Vert.good p q σ : Finset (Vert r N k)) : Set (Vert r N k)))
    (fun _ => by positivity) (fun σ _ => Vert.good_indep hr (by omega) hr' σ) fun v => by
      have h1 := Vert.card_good hr (by omega) hr' v
      have h2 : (r : ℝ) * (univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ Vert.good p q σ).card =
          q * N.factorial := by exact_mod_cast h1
      refine le_of_eq ?_
      simp only [Set.indicator_apply, mem_coe]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      field_simp
      linarith
  refine h.trans ?_
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (N.factorial : ℝ) * (r / (q * N.factorial)) = p + 2 * k / q := by
    rw [hr']
    push_cast
    field_simp
    ring
  rw [h3]
  have h4 : 2 * (k : ℝ) / q ≤ ε := by
    rw [div_le_iff₀ hqR]
    rw [div_lt_iff₀ hε] at hq
    linarith
  linarith

/-- The properties of the graph `H` in Theorem 1. -/
structure Theorem1Graph (p k : ℕ) (ε : ℝ) (H : FinGraph) : Prop where
  omega_eq : H.omega = p
  lt_chi : k < H.chi
  chif_le : H.chif ≤ p + ε
  chi_le : ∀ G : FinGraph, G.Induced H → G.omega < p → G.chi ≤ (G.omega + 2).choose 3

/-- **Theorem 1.** For a prime `p`, `k ≥ p` and `ε > 0` there is a finite graph `H` with
`ω(H) = p`, `χ(H) > k` and `χ_f(H) ≤ p + ε` such that `χ(G) ≤ (m + 2 choose 3)` for every induced
subgraph `G` with clique number `m < p`. -/
theorem theorem_1 {p k : ℕ} (hp : p.Prime) (hk : p ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : FinGraph, H.omega = p ∧ k < H.chi ∧ H.chif ≤ p + ε ∧
      ∀ G : FinGraph, G.Induced H → G.omega < p → G.chi ≤ (G.omega + 2).choose 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨V, _, D, h1, h2, h3⟩ := exists_order hp.two_le hk hε
  refine ⟨⟨V, D.graph p {x | x ≠ 0}⟩, le_antisymm D.cliqueNum_le (h2 _ p (by omega) ?_), ?_, h3, ?_⟩
  · intro l hl hlp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hl h) (by omega)
  · by_contra! h
    exact h1 _ (by simp) (FinGraph.chi_le_iff.1 h)
  · rintro G ⟨f⟩ hG
    have e := D.eq_graph_comap f
    rw [FinGraph.omega, e] at hG
    have h := (D.comap f.toEmbedding).colorable hG
    rw [← e] at h
    exact FinGraph.chi_le_iff.2 h

theorem exists_theorem1Graph {p k : ℕ} (hp : p.Prime) (hk : p ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ H, Theorem1Graph p k ε H := by
  obtain ⟨H, h1, h2, h3, h4⟩ := theorem_1 hp hk hε
  exact ⟨H, h1, h2, h3, h4⟩

/-- For `k ≥ n ≥ 2` there is a finite graph with clique number `n`, chromatic number `k` and
fractional chromatic number at most `3n` such that `χ(G) ≤ (3m + 1 choose 3)` for every induced
subgraph `G` with clique number `m < n`. -/
theorem exists_graph {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    ∃ H : FinGraph, H.omega = n ∧ H.chi = k ∧ H.chif ≤ 3 * n ∧
      ∀ G : FinGraph, G.Induced H → G.omega < n → G.chi ≤ (3 * G.omega + 1).choose 3 := by
  obtain ⟨p, hp, hp1, hp2⟩ := exists_prime_two_mul_three_mul hn
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 1 < p := hp.one_lt
  obtain ⟨V, _, D, h1, h2, h3⟩ := exists_order (k := max p k) hp.two_le (le_max_left _ _)
    (zero_lt_one' ℝ)
  let H₀ : FinGraph := ⟨V, D.graph p (near p n)⟩
  have hval : ∀ l < n, (l : ZMod p).val = l := fun l hl => ZMod.val_natCast_of_lt (by omega)
  have hmem : ∀ l, 1 ≤ l → l < n → (l : ZMod p) ∈ near p n := fun l hl hln => by
    refine ⟨fun h => ?_, .inl (by rwa [hval l hln])⟩
    have := hval l hln
    rw [h, ZMod.val_zero] at this
    omega
  have homega : H₀.omega = n :=
    le_antisymm (Graded.cliqueNum_near_le (by omega) hp1.le D) (h2 _ n (by omega) hmem)
  have hchi : k ≤ H₀.chi := by
    by_contra! h
    exact h1 (near p n) (by simpa using hmem 1 le_rfl (by omega))
      (FinGraph.chi_le_iff.1 (h.le.trans (le_max_right _ _)))
  have hchif : H₀.chif ≤ 3 * n := by
    have h4 : H₀.chif ≤ FinGraph.chif ⟨V, D.graph p {x | x ≠ 0}⟩ := by
      classical
      have := Fintype.ofFinite V
      rw [FinGraph.chif, FinGraph.chif, FractionalErdosHajnal.fracChromaticNumber_eq,
        FractionalErdosHajnal.fracChromaticNumber_eq]
      refine csInf_le_csInf (FractionalErdosHajnal.bddBelow_weights _)
        ⟨_, FractionalErdosHajnal.exists_fracColoring_of_colorable
          (D.graph p {x | x ≠ 0}).colorable_of_fintype⟩ ?_
      rintro r ⟨w, hw, hr⟩
      exact ⟨w, ⟨hw.1, fun I hI a ha b hb hab h =>
        hw.2.1 I hI ha hb hab (D.graph_mono (Graded.near_subset p n) h), hw.2.2⟩, hr⟩
    refine h4.trans (h3.trans ?_)
    exact_mod_cast (show p + 1 ≤ 3 * n by omega)
  obtain ⟨H, hH, h5, h6⟩ := H₀.exists_induced_chi_eq (k := k) (homega.le.trans hk) hchi
  refine ⟨H, h5.trans homega, h6, hH.chif_le.trans hchif, fun G hG hGn => ?_⟩
  obtain ⟨f⟩ := hG.trans hH
  have e := D.eq_graph_comap f
  rw [FinGraph.omega, e] at hGn
  have h := (D.comap f.toEmbedding).colorable_near hp1 hp2 hGn
  rw [← e] at h
  exact FinGraph.chi_le_iff.2 h

/-! ### Question 1 -/

/-- Question 1: if `𝒢` is a χ-bounded hereditary class and `χ_f(G) ≤ ω(G)^d` for all `G ∈ 𝒢` and
some `d ≥ 1`, is `𝒢` polynomially χ-bounded? -/
def Question1 : Prop :=
  ∀ 𝒢 : Set FinGraph, IsHereditary 𝒢 → IsChiBounded 𝒢 →
    (∃ d : ℕ, 1 ≤ d ∧ ∀ G ∈ 𝒢, G.chif ≤ (G.omega : ℝ) ^ d) → IsPolyChiBounded 𝒢

theorem choose_le_cube {m : ℕ} (hm : 1 ≤ m) : (m + 2).choose 3 ≤ m ^ 3 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h : (m + 1 + 2).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 := Nat.choose_succ_succ _ _
    have h2 : (m + 2).choose 2 ≤ 3 * m ^ 2 := by
      rw [Nat.choose_two_right]
      refine Nat.div_le_of_le_mul ?_
      simp only [show m + 2 - 1 = m + 1 by omega]
      nlinarith
    nlinarith

theorem chif_le_pow {G : FinGraph} {d : ℕ} (hd : d ≠ 0)
    (h : 1 ≤ G.omega → G.chif ≤ (G.omega : ℝ) ^ d) : G.chif ≤ (G.omega : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos G.omega with h0 | h0
  · refine G.chif_le_chi.trans ?_
    rw [FinGraph.chi_eq_zero h0, h0, Nat.cast_zero, zero_pow hd]
  · exact h h0

theorem eval_lt_two_pow (P : Polynomial ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, P.eval (n : ℝ) < 2 ^ n := by
  have h : (fun n : ℕ => P.eval (n : ℝ)) =o[Filter.atTop] fun n : ℕ => (2 : ℝ) ^ n := by
    simp only [Polynomial.eval_eq_sum_range]
    have h : ∀ i ∈ range (P.natDegree + 1), (fun n : ℕ => P.coeff i * (n : ℝ) ^ i)
        =o[Filter.atTop] fun n : ℕ => (2 : ℝ) ^ n := fun i _ =>
      (isLittleO_pow_const_const_pow_of_one_lt i one_lt_two).const_mul_left _
    exact Asymptotics.IsLittleO.fun_sum h
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h.def (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [Real.norm_of_nonneg h2.le] at h1
  linarith [(Real.le_norm_self _).trans h1]

/-- **Corollary 2.** Let `H p` be a graph from Theorem 1 with `k = 2 ^ p` and `ε = 1` for each prime
`p`. The class of all induced subgraphs of these graphs is hereditary and χ-bounded, its graphs
satisfy `χ_f ≤ ω³`, and it is not polynomially χ-bounded. -/
theorem corollary_2 (H : ℕ → FinGraph) (hH : ∀ p, p.Prime → Theorem1Graph p (2 ^ p) 1 (H p)) :
    let 𝒢 := inducedClosure {K | ∃ p, p.Prime ∧ K = H p}
    IsHereditary 𝒢 ∧ IsChiBounded 𝒢 ∧ (∀ G ∈ 𝒢, G.chif ≤ (G.omega : ℝ) ^ 3) ∧
      ¬ IsPolyChiBounded 𝒢 := by
  intro 𝒢
  refine ⟨inducedClosure_hereditary _, ⟨fun m => max ((m + 2).choose 3) (H m).chi, ?_⟩, ?_, ?_⟩
  · rintro G ⟨_, ⟨p, hp, rfl⟩, hG⟩
    have h1 := hG.omega_le
    rw [(hH p hp).omega_eq] at h1
    rcases h1.lt_or_eq with h | h
    · exact ((hH p hp).chi_le G hG h).trans (le_max_left _ _)
    · exact (h ▸ hG.chi_le).trans (le_max_right _ _)
  · rintro G ⟨_, ⟨p, hp, rfl⟩, hG⟩
    refine chif_le_pow (by norm_num) fun hpos => ?_
    have h1 := hG.omega_le
    rw [(hH p hp).omega_eq] at h1
    rcases h1.lt_or_eq with h | h
    · refine G.chif_le_chi.trans ?_
      exact_mod_cast ((hH p hp).chi_le G hG h).trans (choose_le_cube hpos)
    · refine (hG.chif_le.trans (hH p hp).chif_le).trans ?_
      have h2 : 2 ≤ G.omega := h ▸ hp.two_le
      rw [← h]
      exact_mod_cast (show G.omega + 1 ≤ G.omega ^ 3 by nlinarith [Nat.mul_le_mul h2 h2])
  · rintro ⟨P, hP⟩
    obtain ⟨n₀, hn₀⟩ := eval_lt_two_pow P
    obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes n₀
    have h1 := hP (H p) ⟨H p, ⟨p, hp, rfl⟩, FinGraph.Induced.refl _⟩
    rw [(hH p hp).omega_eq] at h1
    have h2 : (2 : ℝ) ^ p < (H p).chi := by exact_mod_cast (hH p hp).lt_chi
    linarith [hn₀ p hpn]

/-- The class of Corollary 2. -/
theorem exists_class_question1 : ∃ 𝒢 : Set FinGraph, IsHereditary 𝒢 ∧ IsChiBounded 𝒢 ∧
    (∀ G ∈ 𝒢, G.chif ≤ (G.omega : ℝ) ^ 3) ∧ ¬ IsPolyChiBounded 𝒢 := by
  have h1 : ∀ p : ℕ, ∃ H, p.Prime → Theorem1Graph p (2 ^ p) 1 H := fun p => by
    by_cases hp : p.Prime
    · obtain ⟨H, hH⟩ := exists_theorem1Graph hp (Nat.lt_two_pow_self (n := p)).le one_pos
      exact ⟨H, fun _ => hH⟩
    · exact ⟨⟨Fin 0, ⊥⟩, fun h => (hp h).elim⟩
  choose H hH using h1
  exact ⟨_, corollary_2 H hH⟩

/-- The answer to question 1 is no. -/
theorem not_question1 : ¬ Question1 := by
  intro h
  obtain ⟨𝒢, h2, h3, h4, h5⟩ := exists_class_question1
  exact h5 (h 𝒢 h2 h3 ⟨3, by norm_num, h4⟩)

/-! ### Question 2 -/

/-- The triangle-free graphs of the class have bounded chromatic number. -/
def TriangleFreeBounded (𝒢 : Set FinGraph) : Prop :=
  ∃ c : ℕ, ∀ G ∈ 𝒢, G.G.CliqueFree 3 → G.chi ≤ c

/-- Question 2: if `𝒢` is a `χ_f`-bounded hereditary class whose triangle-free graphs have bounded
chromatic number, is `𝒢` χ-bounded? -/
def Question2 : Prop :=
  ∀ 𝒢 : Set FinGraph, IsHereditary 𝒢 → IsFracChiBounded 𝒢 → TriangleFreeBounded 𝒢 →
    IsChiBounded 𝒢

/-- The polynomial form of question 2: if `𝒢` is a polynomially `χ_f`-bounded hereditary class whose
triangle-free graphs have bounded chromatic number, is `𝒢` polynomially χ-bounded? -/
def Question2Poly : Prop :=
  ∀ 𝒢 : Set FinGraph, IsHereditary 𝒢 → IsPolyFracChiBounded 𝒢 → TriangleFreeBounded 𝒢 →
    IsPolyChiBounded 𝒢

/-- **Corollary 3.** Let `H k` be a graph from Theorem 1 with `p = 3` and `ε = 1` for each `k ≥ 3`.
The graphs in the class of all induced subgraphs of these graphs have `ω ≤ 3`, `χ_f ≤ 4` and
`χ_f ≤ ω²`, the triangle-free ones have `χ ≤ 4`, and `χ` is unbounded. So the class is not
χ-bounded. -/
theorem corollary_3 (H : ℕ → FinGraph) (hH : ∀ k, 3 ≤ k → Theorem1Graph 3 k 1 (H k)) :
    let 𝒢 := inducedClosure {K | ∃ k, 3 ≤ k ∧ K = H k}
    IsHereditary 𝒢 ∧ (∀ G ∈ 𝒢, G.omega ≤ 3 ∧ G.chif ≤ 4 ∧ G.chif ≤ (G.omega : ℝ) ^ 2) ∧
      (∀ G ∈ 𝒢, G.G.CliqueFree 3 → G.chi ≤ 4) ∧ (∀ c : ℕ, ∃ G ∈ 𝒢, c < G.chi) ∧
      ¬ IsChiBounded 𝒢 := by
  intro 𝒢
  have hom : ∀ G ∈ 𝒢, G.omega ≤ 3 := by
    rintro G ⟨_, ⟨k, hk, rfl⟩, hG⟩
    exact hG.omega_le.trans (hH k hk).omega_eq.le
  have hfour : ∀ G ∈ 𝒢, G.chif ≤ 4 := by
    rintro G ⟨_, ⟨k, hk, rfl⟩, hG⟩
    exact (hG.chif_le.trans (hH k hk).chif_le).trans (by norm_num)
  have hsmall : ∀ G ∈ 𝒢, G.omega < 3 → G.chi ≤ (G.omega + 2).choose 3 := by
    rintro G ⟨_, ⟨k, hk, rfl⟩, hG⟩ h
    exact (hH k hk).chi_le G hG h
  have hunb : ∀ c : ℕ, ∃ G ∈ 𝒢, c < G.chi := fun c =>
    ⟨H (max c 3), ⟨_, ⟨_, le_max_right _ _, rfl⟩, FinGraph.Induced.refl _⟩,
      (le_max_left _ _).trans_lt (hH _ (le_max_right _ _)).lt_chi⟩
  refine ⟨inducedClosure_hereditary _, fun G hG => ⟨hom G hG, hfour G hG, ?_⟩, ?_, hunb, ?_⟩
  · refine chif_le_pow two_ne_zero fun hpos => ?_
    have h3 := hom G hG
    rcases h3.lt_or_eq with h | h
    · refine G.chif_le_chi.trans ?_
      have h4 := hsmall G hG h
      obtain h5 | h5 : G.omega = 1 ∨ G.omega = 2 := by omega
      · rw [h5] at h4 ⊢
        exact_mod_cast h4
      · rw [h5] at h4 ⊢
        exact_mod_cast h4
    · rw [h]
      exact (hfour G hG).trans (by norm_num)
  · intro G hG hfree
    have h : G.omega < 3 := by
      by_contra! h
      obtain ⟨s, hs⟩ := G.G.exists_isNClique_cliqueNum
      exact hfree.mono h s hs
    refine (hsmall G hG h).trans ?_
    exact Nat.choose_le_choose 3 (show G.omega + 2 ≤ 4 by omega)
  · rintro ⟨f, hf⟩
    obtain ⟨G, hG, hc⟩ := hunb ((range 4).sup f)
    exact absurd ((hf G hG).trans (le_sup (f := f) (mem_range.2 (Nat.lt_succ_of_le (hom G hG)))))
      (not_le.2 hc)

/-- The class of Corollary 3. -/
theorem exists_class_question2 : ∃ 𝒢 : Set FinGraph, IsHereditary 𝒢 ∧
    (∀ G ∈ 𝒢, G.omega ≤ 3 ∧ G.chif ≤ 4 ∧ G.chif ≤ (G.omega : ℝ) ^ 2) ∧
      (∀ G ∈ 𝒢, G.G.CliqueFree 3 → G.chi ≤ 4) ∧ (∀ c : ℕ, ∃ G ∈ 𝒢, c < G.chi) ∧
      ¬ IsChiBounded 𝒢 := by
  have h1 : ∀ k : ℕ, ∃ H, 3 ≤ k → Theorem1Graph 3 k 1 H := fun k => by
    by_cases hk : 3 ≤ k
    · obtain ⟨H, hH⟩ := exists_theorem1Graph Nat.prime_three hk one_pos
      exact ⟨H, fun _ => hH⟩
    · exact ⟨⟨Fin 0, ⊥⟩, fun h => (hk h).elim⟩
  choose H hH using h1
  exact ⟨_, corollary_3 H hH⟩

theorem IsPolyChiBounded.isChiBounded {𝒢 : Set FinGraph} (h : IsPolyChiBounded 𝒢) :
    IsChiBounded 𝒢 := by
  obtain ⟨P, hP⟩ := h
  exact ⟨fun n => ⌊P.eval (n : ℝ)⌋₊, fun G hG => Nat.le_floor (hP G hG)⟩

/-- The answer to question 2 is no. -/
theorem not_question2 : ¬ Question2 := by
  intro h
  obtain ⟨𝒢, h1, h2, h3, -, h5⟩ := exists_class_question2
  exact h5 (h 𝒢 h1 ⟨fun _ => 4, fun G hG => (h2 G hG).2.1⟩ ⟨4, h3⟩)

/-- The answer to the polynomial form of question 2 is no. -/
theorem not_question2_poly : ¬ Question2Poly := by
  intro h
  obtain ⟨𝒢, h1, h2, h3, -, h5⟩ := exists_class_question2
  refine h5 (h 𝒢 h1 ⟨Polynomial.X ^ 2, fun G hG => ?_⟩ ⟨4, h3⟩).isChiBounded
  simpa using (h2 G hG).2.2

/-! ### All χ-bounding functions -/

/-- The optimal χ-bounding function of a class: the supremum of the chromatic numbers of its graphs
with clique number `n`. -/
noncomputable def boundingFunction (𝒢 : Set FinGraph) (n : ℕ) : ℕ∞ :=
  ⨆ G ∈ {G ∈ 𝒢 | G.omega = n}, (G.chi : ℕ∞)

theorem three_mul_le_choose {n : ℕ} (hn : 2 ≤ n) : 3 * n ≤ (3 * n + 1).choose 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : (3 * n + 1 + 1).choose 3 = (3 * n + 1).choose 2 + (3 * n + 1).choose 3 :=
      Nat.choose_succ_succ _ _
    have h2 : 3 ≤ (3 * n + 1).choose 2 := Nat.choose_le_choose 2 (show 3 ≤ 3 * n + 1 by omega)
    have h3 : (3 * n + 1 + 1).choose 3 ≤ (3 * (n + 1) + 1).choose 3 :=
      Nat.choose_le_choose 3 (by omega)
    omega

/-- Every function `f` with `f 1 = 1` and `f n ≥ (3n + 1 choose 3)` for `n ≥ 2`, possibly with
infinite values, is the optimal χ-bounding function of a hereditary class in which
`χ_f(G) ≤ (3ω(G) + 1 choose 3)`. -/
theorem exists_class_with_bounding_function (f : ℕ → ℕ∞) (h1 : f 1 = 1)
    (hf : ∀ n, 2 ≤ n → ((3 * n + 1).choose 3 : ℕ∞) ≤ f n) :
    ∃ 𝒢 : Set FinGraph, IsHereditary 𝒢 ∧ (∀ n, 1 ≤ n → boundingFunction 𝒢 n = f n) ∧
      ∀ G ∈ 𝒢, G.chif ≤ (3 * G.omega + 1).choose 3 := by
  have hex : ∀ n k : ℕ, ∃ H : FinGraph, 2 ≤ n → n ≤ k → H.omega = n ∧ H.chi = k ∧ H.chif ≤ 3 * n ∧
      ∀ G : FinGraph, G.Induced H → G.omega < n → G.chi ≤ (3 * G.omega + 1).choose 3 := by
    intro n k
    by_cases h : 2 ≤ n ∧ n ≤ k
    · obtain ⟨H, hH⟩ := exists_graph h.1 h.2
      exact ⟨H, fun _ _ => hH⟩
    · exact ⟨⟨Fin 0, ⊥⟩, fun h2 h3 => (h ⟨h2, h3⟩).elim⟩
  choose H hH using hex
  have hle : ∀ n, 2 ≤ n → n ≤ (3 * n + 1).choose 3 := fun n hn =>
    (show n ≤ 3 * n by omega).trans (three_mul_le_choose hn)
  refine ⟨inducedClosure {K | ∃ n k : ℕ, 2 ≤ n ∧ n ≤ k ∧ (k : ℕ∞) ≤ f n ∧ K = H n k},
    inducedClosure_hereditary _, fun n hn => ?_, ?_⟩
  · refine le_antisymm (iSup₂_le ?_) ?_
    · rintro G ⟨⟨_, ⟨n', k, hn', hk, hkf, rfl⟩, hG⟩, rfl⟩
      obtain ⟨e1, e2, -, e4⟩ := hH n' k hn' hk
      rcases hn.lt_or_eq with h | h
      · rcases hG.omega_le.lt_or_eq with h' | h'
        · exact le_trans (by exact_mod_cast e4 G hG (e1 ▸ h')) (hf _ h)
        · rw [h', e1]
          exact le_trans (by exact_mod_cast hG.chi_le.trans e2.le) hkf
      · rw [← h, h1]
        exact_mod_cast FinGraph.chi_le_one h.symm
    · rcases hn.lt_or_eq with h | rfl
      · refine ENat.forall_natCast_le_iff_le.1 fun k hk => ?_
        have hk' : ((max k n : ℕ) : ℕ∞) ≤ f n := by
          rcases max_choice k n with h' | h' <;> rw [h']
          · exact hk
          · exact le_trans (by exact_mod_cast hle n h) (hf n h)
        obtain ⟨e1, e2, -, -⟩ := hH n (max k n) h (le_max_right _ _)
        refine le_trans ?_ (le_iSup₂ (f := fun (G : FinGraph) (_ : G ∈ _) => (G.chi : ℕ∞))
          (H n (max k n))
          ⟨⟨_, ⟨n, _, h, le_max_right _ _, hk', rfl⟩, FinGraph.Induced.refl _⟩, e1⟩)
        rw [e2]
        exact_mod_cast le_max_left k n
      · -- a single vertex
        obtain ⟨e1, -, -, -⟩ := hH 2 2 le_rfl le_rfl
        have hne : Nonempty (H 2 2).V := by
          by_contra h
          rw [not_nonempty_iff] at h
          rw [FinGraph.omega, cliqueNum_of_isEmpty] at e1
          omega
        obtain ⟨v⟩ := hne
        let K : FinGraph := ⟨Fin 1, ⊥⟩
        have hK : K.Induced (H 2 2) :=
          ⟨⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩, by simp [K]⟩⟩
        have hK1 : K.omega = 1 := cliqueNum_bot (Fin 1)
        rw [h1]
        refine le_trans ?_ (le_iSup₂ (f := fun (G : FinGraph) (_ : G ∈ _) => (G.chi : ℕ∞)) K
          ⟨⟨_, ⟨2, 2, le_rfl, le_rfl,
            le_trans (by exact_mod_cast hle 2 le_rfl) (hf 2 le_rfl), rfl⟩, hK⟩, hK1⟩)
        exact_mod_cast hK1 ▸ K.omega_le_chi
  · rintro G ⟨_, ⟨n, k, hn, hk, -, rfl⟩, hG⟩
    obtain ⟨e1, -, e3, e4⟩ := hH n k hn hk
    rcases hG.omega_le.lt_or_eq with h | h
    · exact G.chif_le_chi.trans (by exact_mod_cast e4 G hG (e1 ▸ h))
    · refine (hG.chif_le.trans e3).trans ?_
      rw [h, e1]
      exact_mod_cast three_mul_le_choose hn

open FractionalErdosHajnal

/-- The clique number is at most the fractional chromatic number. -/
theorem FinGraph.omega_le_chif (G : FinGraph) : (G.omega : ℝ) ≤ G.chif := by
  classical
  have := Fintype.ofFinite G.V
  obtain ⟨C, hC⟩ := G.G.exists_isNClique_cliqueNum
  have h := le_fracChromaticNumber G.G (fun v => if v ∈ C then 1 else 0)
    (fun v => by split_ifs <;> norm_num) 1 one_pos fun I hI => by
      rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
      have h1 : (I ∩ C).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        by_contra hxy
        exact hI (mem_inter.1 hx).1 (mem_inter.1 hy).1 hxy
          (hC.isClique (mem_inter.1 hx).2 (mem_inter.1 hy).2 hxy)
      exact_mod_cast h1
  simpa [FinGraph.omega, FinGraph.chif, hC.card_eq] using h

/-- In Theorem 1 the bound for the fractional chromatic number is sharp up to `ε`. -/
theorem Theorem1Graph.le_chif {p k : ℕ} {ε : ℝ} {H : FinGraph} (h : Theorem1Graph p k ε H) :
    (p : ℝ) ≤ H.chif := h.omega_eq ▸ H.omega_le_chif

/-- Test of the definitions: for the complete graph on `n` vertices all three numbers are `n`. -/
theorem top_numbers (n : ℕ) : (⟨Fin n, ⊤⟩ : FinGraph).omega = n ∧
    (⟨Fin n, ⊤⟩ : FinGraph).chi = n ∧ (⟨Fin n, ⊤⟩ : FinGraph).chif = n := by
  refine ⟨?_, ?_, fracChromaticNumber_top n⟩
  · simp [FinGraph.omega]
  · simp [FinGraph.chi]

end FractionalChiBoundedness
