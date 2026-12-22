import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# The density Folkman reduction

A uniform hitting-set hypothesis implies the density bound. The hypothesis
remains an input. The proofs also cover the vertex lower bound, balanced
clique blow-ups and two estimates on the relay construction.
-/

namespace FolkmanDensity

open Finset

/-! ## 1. Basic graph definitions and complement duality -/

/-- A finite vertex set `S` is independent in `G` if no two vertices in `S` are adjacent. -/
def IsIndepSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- A finite vertex set `S` is a clique in `G` if every two distinct vertices in `S` are adjacent. -/
def IsClique {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

/-- `G` contains an independent set of cardinality `k`. -/
def HasIndepSetOfSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ IsIndepSet G S

/-- `G` contains a clique of cardinality `k`. -/
def HasCliqueOfSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ IsClique G S

/-- The independence number of `G` equals `k`. -/
def IndepNumEq {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasIndepSetOfSize G k ∧ ∀ S : Finset V, IsIndepSet G S → S.card ≤ k

/-- `G` contains no `k`-clique (`K_k`-free). -/
def IsCliqueFree {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, IsClique G S → S.card < k

/-- The clique number of `G` equals `k`. -/
def CliqueNumEq {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasCliqueOfSize G k ∧ IsCliqueFree G (k + 1)

/-- `H` meets every independent set of size `k` in `G`. -/
def HitsIndepSets {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (H : Finset V) : Prop :=
  ∀ S : Finset V, S.card = k → IsIndepSet G S → (H ∩ S).Nonempty

/-- `W` contains no independent set of size `k` in `G`. -/
def AvoidsIndepSet {V : Type*} (G : SimpleGraph V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ W → S.card = k → ¬ IsIndepSet G S

/-- `W` contains no `k`-clique in `G`. -/
def AvoidsClique {V : Type*} (G : SimpleGraph V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ W → S.card = k → ¬ IsClique G S

theorem isIndepSet_compl_iff_isClique {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsIndepSet Gᶜ S ↔ IsClique G S := by
  constructor
  · intro h u hu v hv huv
    by_contra hna
    exact h u hu v hv ((SimpleGraph.compl_adj G u v).2 ⟨huv, hna⟩)
  · intro h u hu v hv hadj
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (h u hu v hv hadj.1)

theorem isClique_compl_iff_isIndepSet {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsClique Gᶜ S ↔ IsIndepSet G S := by
  constructor
  · intro h u hu v hv hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    have hc := h u hu v hv hne
    rw [SimpleGraph.compl_adj] at hc
    exact hc.2 hadj
  · intro h u hu v hv huv
    rw [SimpleGraph.compl_adj]
    exact ⟨huv, h u hu v hv⟩

theorem indepNumEq_iff_cliqueNumEq_compl {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IndepNumEq G k ↔ CliqueNumEq Gᶜ k := by
  constructor
  · rintro ⟨⟨S, hcard, hind⟩, hmax⟩
    refine ⟨⟨S, hcard, (isClique_compl_iff_isIndepSet G S).2 hind⟩, ?_⟩
    intro T hcl
    exact Nat.lt_succ_of_le (hmax T ((isClique_compl_iff_isIndepSet G T).1 hcl))
  · rintro ⟨⟨S, hcard, hcl⟩, hfree⟩
    refine ⟨⟨S, hcard, (isClique_compl_iff_isIndepSet G S).1 hcl⟩, ?_⟩
    intro T hind
    exact Nat.lt_succ_iff.mp (hfree T ((isClique_compl_iff_isIndepSet G T).2 hind))

theorem hitsIndepSets_iff_compl_avoids {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (H : Finset V) :
    HitsIndepSets G k H ↔ AvoidsIndepSet G k Hᶜ := by
  constructor
  · intro h S hsub hcard hind
    obtain ⟨v, hv⟩ := h S hcard hind
    rw [Finset.mem_inter] at hv
    have hvc : v ∈ Hᶜ := hsub hv.2
    rw [Finset.mem_compl] at hvc
    exact hvc hv.1
  · intro h S hcard hind
    by_contra hempty
    have hsub : S ⊆ Hᶜ := by
      intro v hvS
      rw [Finset.mem_compl]
      intro hvH
      exact hempty ⟨v, Finset.mem_inter.2 ⟨hvH, hvS⟩⟩
    exact h S hsub hcard hind

/-- Complement duality for Erdős–Rogers avoidance (`lines.md`): avoiding an independent
`k`-set in `G` is identical to avoiding a `k`-clique in `Gᶜ`. -/
theorem avoidsIndepSet_iff_compl_avoidsClique {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (W : Finset V) :
    AvoidsIndepSet G k W ↔ AvoidsClique Gᶜ k W := by
  constructor <;> intro h S hsub hcard hprop
  · exact h S hsub hcard ((isClique_compl_iff_isIndepSet G S).1 hprop)
  · exact h S hsub hcard ((isClique_compl_iff_isIndepSet G S).2 hprop)

/-! ## 2. Vertex Folkman and Density Folkman witnesses (`density-folkman.md`) -/

/-- `G` witnesses the vertex Folkman property `G → (K_k)_r^v` while being `K_{k+1}`-free. -/
def IsVertexFolkmanWitness {V : Type*} (G : SimpleGraph V) (r k : ℕ) : Prop :=
  IsCliqueFree G (k + 1) ∧
  ∀ c : V → Fin r, ∃ a : Fin r, ∃ S : Finset V,
    S.card = k ∧ IsClique G S ∧ ∀ v ∈ S, c v = a

/-- `G` witnesses the density Folkman property for `CP₁(1/r, k)`: `G` is `K_{k+1}`-free
and every subset of vertices of density at least `1/r` contains a `k`-clique. -/
def IsDensityFolkmanWitness {V : Type*} [Fintype V] (G : SimpleGraph V) (r k : ℕ) : Prop :=
  IsCliqueFree G (k + 1) ∧
  ∀ W : Finset V, Fintype.card V ≤ r * W.card →
    ∃ S : Finset V, S ⊆ W ∧ S.card = k ∧ IsClique G S

/-- Lower bound `r * (k - 1) + 1 ≤ F(r, k, k+1)` (`density-folkman.md`):
every vertex Folkman witness on `Fin n` has at least `r * (k - 1) + 1` vertices. -/
theorem vertexFolkman_lower_bound {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (hW : IsVertexFolkmanWitness G r k) :
    r * (k - 1) + 1 ≤ n := by
  by_contra hlt
  have hn : n ≤ r * (k - 1) := by omega
  let c : Fin n → Fin r := fun i => ⟨i.val % r, Nat.mod_lt _ hr⟩
  obtain ⟨a, S, hcard, _, hmono⟩ := hW.2 c
  let f : Fin n → ℕ := fun i => i.val / r
  have hinj : Set.InjOn f (S : Set (Fin n)) := by
    intro u hu v hv huv
    have hu' : u.val % r = a.val := congrArg Fin.val (hmono u hu)
    have hv' : v.val % r = a.val := congrArg Fin.val (hmono v hv)
    apply Fin.ext
    have h1 := Nat.div_add_mod u.val r
    have h2 := Nat.div_add_mod v.val r
    dsimp [f] at huv
    exact h1.symm.trans ((congrArg₂ (· + ·) (congrArg (r * ·) huv) (hu'.trans hv'.symm)).trans h2)
  have hsub : S.image f ⊆ Finset.range (k - 1) := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨u, _, rfl⟩
    rw [Finset.mem_range]
    have hult : u.val < r * (k - 1) := lt_of_lt_of_le u.isLt hn
    exact Nat.div_lt_of_lt_mul hult
  have hle : S.card ≤ k - 1 := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (k - 1)).card := Finset.card_le_card hsub
      _ = k - 1 := Finset.card_range (k - 1)
  omega

/-- Middle inequality `F(r, k, k+1) ≤ CP₁(1/r, k)` (`density-folkman.md`):
every density Folkman witness is automatically a vertex Folkman witness. -/
theorem densityFolkman_implies_vertexFolkman {V : Type*} [Fintype V] [DecidableEq V]
    {r k : ℕ} (hr : 1 ≤ r) (G : SimpleGraph V) (hD : IsDensityFolkmanWitness G r k) :
    IsVertexFolkmanWitness G r k := by
  refine ⟨hD.1, ?_⟩
  intro c
  let fiber : Fin r → Finset V := fun a => Finset.univ.filter (fun v => c v = a)
  have hsum : ∑ a : Fin r, (fiber a).card = Fintype.card V := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) fiber := by
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro v hva hvb
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
      exact hab (hva.symm.trans hvb)
    have hunion : (Finset.univ : Finset (Fin r)).biUnion fiber = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fiber,
        Finset.mem_filter]
      exact ⟨c v, rfl⟩
    calc ∑ a : Fin r, (fiber a).card
        = ((Finset.univ : Finset (Fin r)).biUnion fiber).card :=
            (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset V).card := by rw [hunion]
      _ = Fintype.card V := Finset.card_univ
  have hex : ∃ a : Fin r, Fintype.card V ≤ r * (fiber a).card := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have hlt : ∑ a : Fin r, r * (fiber a).card < ∑ _a : Fin r, Fintype.card V :=
      Finset.sum_lt_sum_of_nonempty hne (fun a _ => hall a)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a, ha⟩ := hex
  obtain ⟨S, hsub, hcard, hcl⟩ := hD.2 (fiber a) ha
  refine ⟨a, S, hcard, hcl, ?_⟩
  intro v hv
  have hv' := hsub hv
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
  exact hv'

/-! ## 3. Uniform Hitting Theorem → Density Folkman Upper Bound & Disproof of Conjecture 1 -/

/-- Statement of the Uniform Hitting Theorem from `lines.md`:
there exist absolute constants `C ≥ 1` and `A ≥ 0` such that for all `2 ≤ s ≤ n`,
there is an `n`-vertex graph with `α(G) = s` and every subset avoiding independent
`s`-sets has size at most `C * n^(2/3) * s^(1/3) * (log(2s))^A`. -/
def UniformHittingSpec (C A : ℝ) : Prop :=
  1 ≤ C ∧ 0 ≤ A ∧
  ∀ n s : ℕ, 2 ≤ s → s ≤ n →
    ∃ G : SimpleGraph (Fin n),
      IndepNumEq G s ∧
      ∀ W : Finset (Fin n), AvoidsIndepSet G s W →
        (W.card : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * (s : ℝ) ^ ((1 : ℝ) / 3) *
          (Real.log (2 * (s : ℝ))) ^ A

private lemma one_lt_log_two_mul {k : ℕ} (hk : 2 ≤ k) :
    1 < Real.log (2 * (k : ℝ)) := by
  have hk4 : (4 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp : Real.exp 1 < 2 * (k : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hk4
  exact (Real.lt_log_iff_exp_lt (by linarith)).2 hexp

/-- Core analytic inequality from `density-folkman.md`: choosing
`n = r * ⌈(2C)^3 * r^2 * k * (log(2k))^(3A)⌉` yields
`C * n^(2/3) * k^(1/3) * (log(2k))^A ≤ n / (2r)`. -/
theorem hitting_bound_le_half_density {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A)
    {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    let L : ℝ := Real.log (2 * (k : ℝ))
    let M : ℕ := ⌈(2 * C) ^ 3 * (r : ℝ) ^ 2 * (k : ℝ) * L ^ (3 * A)⌉₊
    let n : ℕ := r * M
    C * (n : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 3) * L ^ A ≤
      (n : ℝ) / (2 * (r : ℝ)) := by
  intro L M n
  have hL1 : 1 < L := one_lt_log_two_mul hk
  have hLpos : 0 < L := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hCpos : (0 : ℝ) < C := by linarith
  have hXleM : (2 * C) ^ 3 * (r : ℝ) ^ 2 * (k : ℝ) * L ^ (3 * A) ≤ (M : ℝ) :=
    Nat.le_ceil _
  have hLAge1 : 1 ≤ L ^ (3 * A) := Real.one_le_rpow (le_of_lt hL1) (by linarith)
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have hXpos : 0 < (2 * C) ^ 3 * (r : ℝ) ^ 2 * (k : ℝ) * L ^ (3 * A) := by positivity
    linarith
  have hn_eq : (n : ℝ) = (r : ℝ) * (M : ℝ) := by exact_mod_cast rfl
  have hnpos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; positivity
  have hkey : (2 * C * (r : ℝ)) ^ 3 * (k : ℝ) * L ^ (3 * A) ≤ (n : ℝ) := by
    have h1 : (2 * C * (r : ℝ)) ^ 3 * (k : ℝ) * L ^ (3 * A) =
        (r : ℝ) * ((2 * C) ^ 3 * (r : ℝ) ^ 2 * (k : ℝ) * L ^ (3 * A)) := by ring
    rw [h1, hn_eq]
    exact mul_le_mul_of_nonneg_left hXleM (le_of_lt hrpos)
  have hcube : ((2 * C * (r : ℝ)) ^ 3 * (n : ℝ) ^ 2 * (k : ℝ) * L ^ (3 * A)) ≤
      (n : ℝ) ^ 3 := by
    have h2 := mul_le_mul_of_nonneg_left hkey (sq_nonneg (n : ℝ))
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hcube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  have hLHS : ((2 * C * (r : ℝ)) ^ 3 * (n : ℝ) ^ 2 * (k : ℝ) * L ^ (3 * A)) ^ ((1 : ℝ) / 3) =
      (2 * C * (r : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 3) * L ^ A := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have h1 : ((2 * C * (r : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) = 2 * C * (r : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h2 : ((n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
      norm_num
    have h3 : (L ^ (3 * A)) ^ ((1 : ℝ) / 3) = L ^ A := by
      rw [← Real.rpow_mul (le_of_lt hLpos)]
      congr 1
      ring
    rw [h1, h2, h3]
  have hRHS : ((n : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    norm_num
  rw [hLHS, hRHS] at hrpow
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Main reduction from `density-folkman.md`: assuming `UniformHittingSpec C A`,
there is an explicit constant `B` such that for all `r, k ≥ 2`, there is an `n`-vertex
graph `G` with `r ∣ n`, `n ≤ B * r^3 * k * (log(2k))^B`, and `G` is both a density
Folkman witness `CP₁(1/r, k)` and a vertex Folkman witness `F(r, k, k+1)`. -/
theorem densityFolkman_upper_bound_of_uniformHitting {C A : ℝ}
    (hU : UniformHittingSpec C A) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
        ∃ n : ℕ, r ∣ n ∧
          r * (k - 1) + 1 ≤ n ∧
          (n : ℝ) ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B ∧
          ∃ G : SimpleGraph (Fin n),
            CliqueNumEq G k ∧
            IsDensityFolkmanWitness G r k ∧
            IsVertexFolkmanWitness G r k := by
  rcases hU with ⟨hC, hA, hGraph⟩
  let B : ℕ := max 1 (max ⌈16 * C ^ 3⌉₊ ⌈3 * A⌉₊)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro r k hr hk
  let L : ℝ := Real.log (2 * (k : ℝ))
  have hL1 : 1 < L := one_lt_log_two_mul hk
  have hLpos : 0 < L := by linarith
  let X : ℝ := (2 * C) ^ 3 * (r : ℝ) ^ 2 * (k : ℝ) * L ^ (3 * A)
  let M : ℕ := ⌈X⌉₊
  let n : ℕ := r * M
  have hXk : (k : ℝ) ≤ X := by
    have hLA : 1 ≤ L ^ (3 * A) := Real.one_le_rpow hL1.le (by positivity)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hC1 : (1 : ℝ) ≤ 2 * C := by linarith
    have hmul : 1 ≤ (2 * C) ^ 3 * (r : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1) (one_le_pow₀ hr1)
    calc
      (k : ℝ) = 1 * (k : ℝ) * 1 := by ring
      _ ≤ X := mul_le_mul (mul_le_mul_of_nonneg_right hmul (by positivity)) hLA
        zero_le_one (by positivity)
  have hXge1 : 1 ≤ X :=
    le_trans (by exact_mod_cast (show 1 ≤ k by omega)) hXk
  have hkn : k ≤ n := by
    have hkM : k ≤ M := by
      exact_mod_cast le_trans hXk (Nat.le_ceil X)
    calc k ≤ 1 * M := by omega
      _ ≤ r * M := Nat.mul_le_mul_right M (by omega)
  obtain ⟨G0, hAlpha, hAvoid⟩ := hGraph n k hk hkn
  have hClEq : CliqueNumEq G0ᶜ k := (indepNumEq_iff_cliqueNumEq_compl G0 k).1 hAlpha
  have hDens : IsDensityFolkmanWitness G0ᶜ r k := by
    refine ⟨hClEq.2, ?_⟩
    intro W hWcard
    by_contra hno
    have hAvCl : AvoidsClique G0ᶜ k W := by
      intro S hsub hcard hcl
      exact hno ⟨S, hsub, hcard, hcl⟩
    have hAvInd : AvoidsIndepSet G0 k W :=
      (avoidsIndepSet_iff_compl_avoidsClique G0 k W).2 hAvCl
    have hWle := hAvoid W hAvInd
    have hHit := hitting_bound_le_half_density hC hA hr hk
    have hWleHalf : (W.card : ℝ) ≤ (n : ℝ) / (2 * (r : ℝ)) := le_trans hWle hHit
    have hWge : (n : ℝ) ≤ (r : ℝ) * (W.card : ℝ) := by
      have : Fintype.card (Fin n) ≤ r * W.card := hWcard
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have h1 : 2 * (r : ℝ) * (W.card : ℝ) ≤ (n : ℝ) := by
      rwa [le_div_iff₀ (by positivity), mul_comm (W.card : ℝ)] at hWleHalf
    linarith
  have hVert : IsVertexFolkmanWitness G0ᶜ r k :=
    densityFolkman_implies_vertexFolkman (by omega) G0ᶜ hDens
  have hLow : r * (k - 1) + 1 ≤ n :=
    vertexFolkman_lower_bound (by omega) (by omega) G0ᶜ hVert
  have hUp : (n : ℝ) ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * L ^ B := by
    have hMlt : (M : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have hMle2X : (M : ℝ) ≤ 2 * X := by linarith
    have hn_eq : (n : ℝ) = (r : ℝ) * (M : ℝ) := by exact_mod_cast rfl
    have h16B : 16 * C ^ 3 ≤ (B : ℝ) := by
      have h1 : 16 * C ^ 3 ≤ (⌈16 * C ^ 3⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈16 * C ^ 3⌉₊ : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_right 1 _)
      linarith
    have h3AB : 3 * A ≤ (B : ℝ) := by
      have h1 : 3 * A ≤ (⌈3 * A⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈3 * A⌉₊ : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right 1 _)
      linarith
    have hLpow : L ^ (3 * A) ≤ L ^ B := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) h3AB
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc (n : ℝ) = (r : ℝ) * (M : ℝ) := hn_eq
      _ ≤ (r : ℝ) * (2 * X) := mul_le_mul_of_nonneg_left hMle2X hr0
      _ = (16 * C ^ 3) * (r : ℝ) ^ 3 * (k : ℝ) * L ^ (3 * A) := by dsimp [X]; ring
      _ ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * L ^ (3 * A) := by
          have : 0 ≤ (r : ℝ) ^ 3 * (k : ℝ) * L ^ (3 * A) := by positivity
          nlinarith
      _ ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * L ^ B := by
          exact mul_le_mul_of_nonneg_left hLpow (by positivity)
  exact ⟨n, dvd_mul_right r M, hLow, hUp, G0ᶜ, hClEq, hDens, hVert⟩

/-- Elementary polylogarithmic vs polynomial domination: for any `B ≥ 1`, `r ≥ 2`, and
`ε ∈ (0, 1)`, for all sufficiently large `k` we have
`B * r^3 * k * (log(2k))^B < k^(2 - ε)` — refuting Hàn–Rödl–Szabó Conjecture 1. -/
theorem polylog_lt_rpow_counterexample (B r : ℕ) (hB : 1 ≤ B) (hr : 2 ≤ r)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B <
        (k : ℝ) ^ (2 - ε) := by
  let δ : ℝ := (1 - ε) / (2 * (B : ℝ))
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let D : ℝ := (B : ℝ) * (r : ℝ) ^ 3 * ((1 / δ) ^ B) * (2 : ℝ) ^ ((1 - ε) / 2)
  have hDpos : 0 < D := by dsimp [D]; positivity
  let K₀ : ℕ := max 2 (⌈(D + 1) ^ (2 / (1 - ε))⌉₊ + 1)
  refine ⟨K₀, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h2kpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  -- Bound `log(2k) ≤ (1/δ) * (2k)^δ` using `log t ≤ t` at `t = (2k)^δ`.
  have hlog : Real.log (2 * (k : ℝ)) ≤ (1 / δ) * (2 * (k : ℝ)) ^ δ := by
    have htpos : 0 < (2 * (k : ℝ)) ^ δ := Real.rpow_pos_of_pos h2kpos δ
    have h1 : Real.log ((2 * (k : ℝ)) ^ δ) ≤ (2 * (k : ℝ)) ^ δ := by
      linarith [Real.log_le_sub_one_of_pos htpos]
    rw [Real.log_rpow h2kpos] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδpos]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * (k : ℝ)) := by
    linarith [one_lt_log_two_mul hk2]
  have hlogB : (Real.log (2 * (k : ℝ))) ^ B ≤
      (1 / δ) ^ B * (2 * (k : ℝ)) ^ ((1 - ε) / 2) := by
    calc (Real.log (2 * (k : ℝ))) ^ B
        ≤ ((1 / δ) * (2 * (k : ℝ)) ^ δ) ^ B := pow_le_pow_left₀ hlog_nonneg hlog B
      _ = (1 / δ) ^ B * ((2 * (k : ℝ)) ^ δ) ^ B := mul_pow _ _ _
      _ = (1 / δ) ^ B * (2 * (k : ℝ)) ^ ((1 - ε) / 2) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h2kpos)]
          congr 1
          dsimp [δ]
          field_simp [ne_of_gt hBpos]
  have hDlt : D < (k : ℝ) ^ ((1 - ε) / 2) := by
    have hk_big : (D + 1) ^ (2 / (1 - ε)) < (k : ℝ) := by
      have hceil : ⌈(D + 1) ^ (2 / (1 - ε))⌉₊ < k := by
        have : ⌈(D + 1) ^ (2 / (1 - ε))⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
        omega
      have h1 : (D + 1) ^ (2 / (1 - ε)) ≤ (⌈(D + 1) ^ (2 / (1 - ε))⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(D + 1) ^ (2 / (1 - ε))⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast hceil
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hk_big (show (0 : ℝ) < (1 - ε) / 2 by linarith)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp : (2 / (1 - ε)) * ((1 - ε) / 2) = 1 := by
      have hne : 1 - ε ≠ 0 := by linarith
      field_simp [hne]
    rw [hexp, Real.rpow_one] at hpow
    linarith
  calc (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B
      ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * ((1 / δ) ^ B * (2 * (k : ℝ)) ^ ((1 - ε) / 2)) :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
    _ = D * (k : ℝ) * (k : ℝ) ^ ((1 - ε) / 2) := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hkpos)]
        dsimp [D]
        ring
    _ < (k : ℝ) ^ ((1 - ε) / 2) * (k : ℝ) * (k : ℝ) ^ ((1 - ε) / 2) := by
        have hpos : 0 < (k : ℝ) * (k : ℝ) ^ ((1 - ε) / 2) := by positivity
        nlinarith
    _ = (k : ℝ) ^ (2 - ε) := by
        have h1 : (k : ℝ) ^ ((1 - ε) / 2) * (k : ℝ) * (k : ℝ) ^ ((1 - ε) / 2) =
            (k : ℝ) ^ ((1 - ε) / 2) * (k : ℝ) ^ ((1 - ε) / 2) * (k : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; ring
        rw [h1, ← Real.rpow_add hkpos, ← Real.rpow_add hkpos]
        congr 1
        ring

/-! ## 4. Balanced clique blow-up lemma (`lines.md`, Section 6) -/

/-- Clique blow-up of `G₀` along a projection `π : V → V₀`: distinct vertices in the same
fiber are joined (forming cliques), and vertices in distinct fibers inherit the edges of `G₀`. -/
def cliqueBlowup {V V₀ : Type*} (G₀ : SimpleGraph V₀) (π : V → V₀) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (π u = π v ∨ G₀.Adj (π u) (π v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (fun a => a.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Any independent set in `cliqueBlowup G₀ π` maps injectively under `π` to an
independent set in `G₀`. -/
theorem isIndepSet_cliqueBlowup_image {V V₀ : Type*} [DecidableEq V₀]
    (G₀ : SimpleGraph V₀) (π : V → V₀) (S : Finset V)
    (hS : IsIndepSet (cliqueBlowup G₀ π) S) :
    Set.InjOn π (S : Set V) ∧ IsIndepSet G₀ (S.image π) := by
  constructor
  · intro u hu v hv hEq
    by_contra hne
    exact hS u hu v hv ⟨hne, Or.inl hEq⟩
  · intro x hx y hy hadj
    rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨v, hv, rfl⟩
    have hne : u ≠ v := fun h => hadj.ne (congrArg π h)
    exact hS u hu v hv ⟨hne, Or.inr hadj⟩

/-- Surjective clique blow-ups preserve the exact independence number (`lines.md`, Section 6). -/
theorem indepNumEq_cliqueBlowup {V V₀ : Type*} [DecidableEq V] [DecidableEq V₀]
    (G₀ : SimpleGraph V₀) (π : V → V₀) (hsurj : Function.Surjective π) (s : ℕ) :
    IndepNumEq (cliqueBlowup G₀ π) s ↔ IndepNumEq G₀ s := by
  constructor
  · rintro ⟨⟨S, hcard, hind⟩, hmax⟩
    obtain ⟨hinj, himg⟩ := isIndepSet_cliqueBlowup_image G₀ π S hind
    refine ⟨⟨S.image π, by rw [Finset.card_image_of_injOn hinj, hcard], himg⟩, ?_⟩
    intro T hT
    choose σ hσ using hsurj
    have hσ_inj : Set.InjOn σ (T : Set V₀) := by
      intro x _ y _ hxy
      rw [← hσ x, ← hσ y, hxy]
    have hLift : IsIndepSet (cliqueBlowup G₀ π) (T.image σ) := by
      intro u hu v hv hadj
      rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨y, hy, rfl⟩
      rcases hadj with ⟨hne, hEq | hAdj⟩
      · rw [hσ x, hσ y] at hEq
        exact hne (congrArg σ hEq)
      · rw [hσ x, hσ y] at hAdj
        exact hT x hx y hy hAdj
    have hle := hmax (T.image σ) hLift
    rwa [Finset.card_image_of_injOn hσ_inj] at hle
  · rintro ⟨⟨T, hcard, hT⟩, hmax⟩
    choose σ hσ using hsurj
    have hσ_inj : Set.InjOn σ (T : Set V₀) := by
      intro x _ y _ hxy
      rw [← hσ x, ← hσ y, hxy]
    have hLift : IsIndepSet (cliqueBlowup G₀ π) (T.image σ) := by
      intro u hu v hv hadj
      rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨y, hy, rfl⟩
      rcases hadj with ⟨hne, hEq | hAdj⟩
      · rw [hσ x, hσ y] at hEq
        exact hne (congrArg σ hEq)
      · rw [hσ x, hσ y] at hAdj
        exact hT x hx y hy hAdj
    refine ⟨⟨T.image σ, by rw [Finset.card_image_of_injOn hσ_inj, hcard], hLift⟩, ?_⟩
    intro S hS
    obtain ⟨hinj, himg⟩ := isIndepSet_cliqueBlowup_image G₀ π S hS
    calc S.card = (S.image π).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ s := hmax (S.image π) himg

/-- Any set `W` avoiding independent `s`-sets in `cliqueBlowup G₀ π` projects to a set
`W.image π` avoiding independent `s`-sets in `G₀` (`lines.md`, Section 6). -/
theorem avoidsIndepSet_cliqueBlowup_image {V V₀ : Type*} [DecidableEq V] [DecidableEq V₀]
    (G₀ : SimpleGraph V₀) (π : V → V₀) (s : ℕ) (W : Finset V)
    (hW : AvoidsIndepSet (cliqueBlowup G₀ π) s W) :
    AvoidsIndepSet G₀ s (W.image π) := by
  intro T hsub hcard hT
  have hpre : ∀ x ∈ T, ∃ u ∈ W, π u = x := fun x hx => Finset.mem_image.1 (hsub hx)
  classical
  -- Choose representatives only for the vertices in T.
  let S : Finset V := T.attach.image (fun x => (hpre x.1 x.2).choose)
  have hSsub : S ⊆ W := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨x, _, rfl⟩
    exact (hpre x.1 x.2).choose_spec.1
  have hinj : Set.InjOn (fun x : {x // x ∈ T} => (hpre x.1 x.2).choose)
      (T.attach : Set {x // x ∈ T}) := by
    intro x _ y _ hxy
    apply Subtype.ext
    have hx := (hpre x.1 x.2).choose_spec.2
    have hy := (hpre y.1 y.2).choose_spec.2
    exact hx.symm.trans ((congrArg π hxy).trans hy)
  have hScard : S.card = s := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hcard]
  have hSind : IsIndepSet (cliqueBlowup G₀ π) S := by
    intro u hu v hv hadj
    rcases Finset.mem_image.1 hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y, _, rfl⟩
    have hx := (hpre x.1 x.2).choose_spec.2
    have hy := (hpre y.1 y.2).choose_spec.2
    rcases hadj with ⟨hne, hEq | hAdj⟩
    · rw [hx, hy] at hEq
      have hxy : x = y := Subtype.ext hEq
      exact hne (by subst hxy; rfl)
    · rw [hx, hy] at hAdj
      exact hT x.1 x.2 y.1 y.2 hAdj
  exact hW S hSsub hScard hSind

/-- Balanced modulo projection `Fin n → Fin n₀` has fibers of size at most `⌈n / n₀⌉`,
bounding `W.card ≤ ((n + n₀ - 1) / n₀) * (W.image π).card` (`lines.md`, Section 6). -/
theorem card_le_balanced_blowup_image {n n₀ : ℕ} (hn₀ : 0 < n₀) (W : Finset (Fin n)) :
    let π : Fin n → Fin n₀ := fun i => ⟨i.val % n₀, Nat.mod_lt _ hn₀⟩
    W.card ≤ ((n + n₀ - 1) / n₀) * (W.image π).card := by
  intro π
  let M : ℕ := (n + n₀ - 1) / n₀
  have hfiber : ∀ a ∈ W.image π, (W.filter (fun i => π i = a)).card ≤ M := by
    intro a _
    let F := W.filter (fun i => π i = a)
    let f : Fin n → ℕ := fun i => i.val / n₀
    have hinj : Set.InjOn f (F : Set (Fin n)) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have hu' : u.val % n₀ = a.val := congrArg Fin.val hu.2
      have hv' : v.val % n₀ = a.val := congrArg Fin.val hv.2
      apply Fin.ext
      have h1 := Nat.div_add_mod u.val n₀
      have h2 := Nat.div_add_mod v.val n₀
      dsimp [f] at huv
      exact h1.symm.trans ((congrArg₂ (· + ·) (congrArg (n₀ * ·) huv) (hu'.trans hv'.symm)).trans h2)
    have hsub : F.image f ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨u, _, rfl⟩
      rw [Finset.mem_range]
      dsimp [f, M]
      have hlt : u.val < n := u.isLt
      have hle : u.val + n₀ ≤ n + n₀ - 1 := by omega
      have hdiv : u.val / n₀ + 1 ≤ (n + n₀ - 1) / n₀ := by
        calc u.val / n₀ + 1 = (u.val + n₀) / n₀ := (Nat.add_div_right u.val hn₀).symm
          _ ≤ (n + n₀ - 1) / n₀ := Nat.div_le_div_right hle
      omega
    calc F.card = (F.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range M).card := Finset.card_le_card hsub
      _ = M := Finset.card_range M
  calc W.card = ∑ a ∈ W.image π, (W.filter (fun i => π i = a)).card :=
        (Finset.card_eq_sum_card_image π W)
    _ ≤ ∑ _a ∈ W.image π, M := Finset.sum_le_sum hfiber
    _ = (W.image π).card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ = M * (W.image π).card := Nat.mul_comm _ _

/-! ## 5. Failed-route unit accounting lemma (`routing.md`, Section 5) -/

/-- For a sender with `b₀` ordinary units and `b₀ + 1` active slots, where each
unavailable unit `j ∈ U` forbids active slots `j.castSucc` and `j.succ`,
if `U` is nonempty then at least `U.card + 1` active slots are forbidden, leaving
at most `b₀ - U.card` available active slots (`routing.md`, Section 5). -/
theorem sender_active_forbidden_card {b₀ : ℕ} (U : Finset (Fin b₀)) (hU : U.Nonempty) :
    U.card + 1 ≤ (U.image Fin.castSucc ∪ U.image Fin.succ).card := by
  let m : Fin b₀ := U.max' hU
  have hmU : m ∈ U := Finset.max'_mem U hU
  have hsucc_mem : m.succ ∈ U.image Fin.succ := Finset.mem_image_of_mem _ hmU
  have hsucc_not : m.succ ∉ U.image Fin.castSucc := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨x, hx, hEq⟩
    have hxle : x ≤ m := Finset.le_max' U x hx
    have hval : x.val = m.val + 1 := congrArg Fin.val hEq
    have : x.val ≤ m.val := hxle
    omega
  have hsub : insert m.succ (U.image Fin.castSucc) ⊆ U.image Fin.castSucc ∪ U.image Fin.succ := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact Finset.mem_union_right _ hsucc_mem
    · exact Finset.mem_union_left _ hz'
  calc U.card + 1 = (U.image Fin.castSucc).card + 1 := by
        rw [Finset.card_image_of_injective U (Fin.castSucc_injective _)]
    _ = (insert m.succ (U.image Fin.castSucc)).card := (Finset.card_insert_of_notMem hsucc_not).symm
    _ ≤ (U.image Fin.castSucc ∪ U.image Fin.succ).card := Finset.card_le_card hsub

/-- Active slots forbidden in a relay with `b₀` ordinary units (0-indexed) and `b₀` active slots:
unit `0` forbids active slot `0`, and each positive unit `j` (`j.val ≥ 1`) forbids active slots
`j - 1` and `j` (`routing.md`, Section 5). -/
def relayForbiddenActive {b₀ : ℕ} (U : Finset (Fin b₀)) : Finset (Fin b₀) :=
  U ∪ (U.filter (fun j => 0 < j.val)).image (fun j => ⟨j.val - 1, by omega⟩)

/-- A relay always loses at least `U.card` active slots, so its active contribution is at most
`b₀ - U.card` (`routing.md`, Section 5). -/
theorem relay_active_forbidden_ge {b₀ : ℕ} (U : Finset (Fin b₀)) :
    U.card ≤ (relayForbiddenActive U).card :=
  Finset.card_le_card Finset.subset_union_left

/-- Triggered nonfull relay accounting (`routing.md`, Section 5):
in a triggered relay unit `0` is available (`⟨0, hb⟩ ∉ U`). Consequently:
- In ordinary mode, unit `0` plus `U` are forbidden, leaving at most `b₀ - U.card - 1` units.
- In active mode, any nonfull subset `A ⊆ Fin b₀` disjoint from `relayForbiddenActive U`
  has cardinality `A.card ≤ b₀ - U.card - 1`. -/
theorem triggered_nonfull_relay_active_bound {b₀ : ℕ} (hb : 0 < b₀)
    (U A : Finset (Fin b₀))
    (htrig : (⟨0, hb⟩ : Fin b₀) ∉ U)
    (hnonfull : A.card < b₀)
    (hdisj : Disjoint A (relayForbiddenActive U)) :
    A.card + U.card + 1 ≤ b₀ := by
  by_cases hU : U.Nonempty
  · let m : Fin b₀ := U.min' hU
    have hmU : m ∈ U := Finset.min'_mem U hU
    have hm_pos : 0 < m.val := by
      by_contra h0
      have hmz : m = ⟨0, hb⟩ := Fin.ext (show m.val = 0 by omega)
      exact htrig (hmz ▸ hmU)
    let pred : Fin b₀ := ⟨m.val - 1, by omega⟩
    have hpred_mem : pred ∈ relayForbiddenActive U := by
      apply Finset.mem_union_right
      refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨hmU, hm_pos⟩, rfl⟩
    have hpred_not : pred ∉ U := by
      intro hmem
      have hle : m ≤ pred := Finset.min'_le U pred hmem
      have : m.val ≤ m.val - 1 := hle
      omega
    have hforb : U.card + 1 ≤ (relayForbiddenActive U).card := by
      have hsub : insert pred U ⊆ relayForbiddenActive U := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact hpred_mem
        · exact Finset.mem_union_left _ hz'
      calc U.card + 1 = (insert pred U).card := (Finset.card_insert_of_notMem hpred_not).symm
        _ ≤ (relayForbiddenActive U).card := Finset.card_le_card hsub
    have htot : A.card + (relayForbiddenActive U).card ≤ b₀ := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (A ∪ relayForbiddenActive U).card ≤ (Finset.univ : Finset (Fin b₀)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = b₀ := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    simp only [Finset.card_empty, add_zero]
    omega

end FolkmanDensity
