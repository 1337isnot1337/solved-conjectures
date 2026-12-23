import Conjectures.AFKKRandomInducedSubgraphs
import Conjectures.LocRamProb
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Partition.Finpartition

/-!
# Conjectures 2.8 and 5.1 of Alon, Friedgut, Kalai and Kindler, and a regular version

Formalization of Sections 4 and 5 of `results/afkk-random-induced-subgraphs/proof.md`. The graphs
come from `Conjectures.AFKKRandomInducedSubgraphs`, which proves the construction and disproves
Conjecture 2.9. The source is arXiv:2208.06858v2.

* `epsStar_eq_zero`, `not_AFKKConjecture28`: Conjecture 2.8 (page 7) is false. The conjecture is
  stated for a class of admissible laws, and is disproved for the positively associated laws, for
  the strictly positively associated laws, and for the binomial law alone.
* `not_AFKKConjecture51`: Conjecture 5.1 (page 16) is false, also in the weaker form
  `AFKKConjecture51Weak` with a cover in place of a partition and `⌊τ n⌋` blockers.
* `regular_version`: the failure of the gap in regular graphs of degree half their order, with
  independence ratio exactly `1/16384`.

The definitions `IsFairLaw`, `IsPositivelyAssociated`, `alphaStar`, `epsStar` and
`AFKKConjecture51` follow the shape of the definitions in the public formalization of the source
paper, google-deepmind/formal-papers-2022, `arxiv/2208.06858` (commit d343daaa, Apache-2.0),
restated here on top of the local definitions. No proof is taken from there.
-/

namespace AFKKSamplingConsequences

open Finset AFKKRandomInducedSubgraphs

noncomputable section

/-! ## The padded graphs with their failure probability -/

/-- The graphs `H_j` of Section 4: `8192 K` vertices, independence number `K ≥ 2^j`, and failure
probability at most `η_j = 2^{-(j+8)^3}` for a uniformly random vertex subset. In contrast to
`padded_graphs`, the failure probability is part of the statement. -/
theorem padded_graphs_fail (j : ℕ) :
    ∃ (N K : ℕ) (H : SimpleGraph (Fin N)), N = 8192 * K ∧ 2 ^ j ≤ K ∧ upper H K ∧
      (∃ I : Finset (Fin N), H.IsIndepSet (I : Set (Fin N)) ∧ I.card = K) ∧
      Pfail H K (1 / 2) ≤ eta j ∧ (K : ℝ) * eta j ≤ (1 / 2) ^ j := by
  obtain ⟨n, G, K, hup, hex, hfail, hK1, hK2, hR⟩ := level_fin (1 / 2) (by norm_num) (by norm_num) j
  have hK : 1 ≤ K := le_trans Nat.one_le_two_pow hK1
  have hn : n ≤ 8192 * K := by
    have := RR_le j
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have : (n : ℝ) ≤ 8192 * K := by nlinarith
    exact_mod_cast this
  let e : Fin n ⊕ Fin (8192 * K - n) ≃ Fin (8192 * K) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  refine ⟨8192 * K, K, (pad G (8192 * K - n)).comap e.symm, rfl, hK1,
    upper_comap e _ K (upper_pad G K _ hK hup), exists_comap e _ K ?_, ?_, ?_⟩
  · obtain ⟨I, hI, hc⟩ := hex
    obtain ⟨J, hJ, hJc, -⟩ := succ_pad G K (8192 * K - n) (fun _ => true)
      ⟨I, hI, hc, fun _ _ => rfl⟩
    exact ⟨J, hJ, hJc⟩
  · rw [Pfail_comap]
    refine le_trans (Pfail_pad_le G K _ (by norm_num) (by norm_num)) (le_trans ?_ hfail)
    exact Pfail_anti G K (le_trans (by norm_num) (pp_ge (1 / 2) (by norm_num) j))
      (pp_le (1 / 2) (by norm_num) j) (by norm_num)
  · have hK2' : (K : ℝ) ≤ 2 ^ (2 * j ^ 2 + 51 * j) := by exact_mod_cast hK2
    calc (K : ℝ) * eta j ≤ 2 ^ (2 * j ^ 2 + 51 * j) * (1 / 2) ^ hh j :=
          mul_le_mul_of_nonneg_right hK2' (by unfold eta; positivity)
      _ ≤ (1 / 2) ^ j := by
          apply pow_half_bound
          unfold hh
          ring_nf; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]

/-! ## Conjecture 2.8: the definitions of the source -/

/-- The probability of the family `𝒜` of subsets of `[r]` under the law `D`. -/
def prob {r : ℕ} (D : Finset (Fin r) → ℝ) (𝒜 : Finset (Finset (Fin r))) : ℝ := ∑ R ∈ 𝒜, D R

/-- `D` is a probability law on the subsets `R` of `[r]` under which every `i ∈ [r]` belongs to `R`
with probability `1/2`. -/
structure IsFairLaw (r : ℕ) (D : Finset (Fin r) → ℝ) : Prop where
  nonneg : ∀ R, 0 ≤ D R
  total : ∑ R, D R = 1
  marginal : ∀ i, prob D (univ.filter fun R => i ∈ R) = 1 / 2

/-- Fair laws under which any two increasing events are non-negatively correlated. -/
def IsPositivelyAssociated (r : ℕ) (D : Finset (Fin r) → ℝ) : Prop :=
  IsFairLaw r D ∧ ∀ 𝒜 ℬ : Finset (Finset (Fin r)),
    IsUpperSet (𝒜 : Set (Finset (Fin r))) → IsUpperSet (ℬ : Set (Finset (Fin r))) →
      prob D 𝒜 * prob D ℬ ≤ prob D (𝒜 ∩ ℬ)

/-- Fair laws under which any two nontrivial increasing events have strictly positive covariance.
The empty and the full event are excluded, since their covariance with any event is zero. -/
def IsStrictlyPositivelyAssociated (r : ℕ) (D : Finset (Fin r) → ℝ) : Prop :=
  IsFairLaw r D ∧ ∀ 𝒜 ℬ : Finset (Finset (Fin r)),
    IsUpperSet (𝒜 : Set (Finset (Fin r))) → IsUpperSet (ℬ : Set (Finset (Fin r))) →
      𝒜.Nonempty → 𝒜 ≠ univ → ℬ.Nonempty → ℬ ≠ univ →
        prob D 𝒜 * prob D ℬ < prob D (𝒜 ∩ ℬ)

/-- The binomial law: all subsets of `[r]` are equally likely. -/
def IsBinomial (r : ℕ) (D : Finset (Fin r) → ℝ) : Prop := ∀ R, D R = (1 / 2) ^ r

/-- `ᾱ(G)` for a graph on `n` vertices, the maximum of `μ(I)` over independent
sets `I`, with `μ` uniform on the vertices. -/
def barAlpha {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := (G.indepNum : ℝ) / n

/-- The union of the parts `V_i`, `i ∈ R`. -/
def partUnion {n r : ℕ} (P : Fin r → Finset (Fin n)) (R : Finset (Fin r)) : Finset (Fin n) :=
  R.biUnion P

/-- `E_{R∼D}[max_I μ(I ∩ ⋃_{i∈R} V_i)]`, with `I` ranging over the independent sets of `G`. The
maximum is the independence number of the induced graph divided by `n`, see
`induce_indepNum_eq_sup`. -/
def lawValue {n r : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin r) → ℝ)
    (P : Fin r → Finset (Fin n)) : ℝ :=
  ∑ R, D R * (((G.induce (partUnion P R : Set (Fin n))).indepNum : ℝ) / n)

/-- `α*(G)`: the supremum of `E_{R∼D}[max_I μ(I ∩ ⋃_{i∈R} V_i)]` over all `r`, all laws `D` on the
subsets of `[r]` in the class `𝒟`, and all partitions of the vertices into sets `V_1, …, V_r`,
some of which may be empty. -/
def alphaStar (𝒟 : ∀ r : ℕ, (Finset (Fin r) → ℝ) → Prop) {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {x | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (P : Fin r → Finset (Fin n)),
    𝒟 r D ∧ (∀ v, ∃! i, v ∈ P i) ∧ x = lawValue G D P}

/-- `ε*(a) = inf {ᾱ(G) - α*(G) : ᾱ(G) ≥ a}`, over all finite graphs with at least one vertex. -/
def epsStar (𝒟 : ∀ r : ℕ, (Finset (Fin r) → ℝ) → Prop) (a : ℝ) : ℝ :=
  sInf {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    0 < n ∧ a ≤ barAlpha G ∧ x = barAlpha G - alphaStar 𝒟 G}

/-- Conjecture 2.8 of Alon, Friedgut, Kalai and Kindler (arXiv:2208.06858v2, page 7):
"`ε*(α) > 0` for all `α ∈ (0, 1/2)`".

The source defines `D_r` as the "distributions on subsets `R` of some finite set `[r]`, such that
every `i ∈ [r]` belongs to `R` independently with probability `1/2`, and all these events are
positively correlated", `α*(G)` as the maximum over `r`, `D ∈ D_r` and `V(G) = ⋃ V_i` of
`E_{R∼D}[max_I μ(I ∩ ⋃_{i∈R} V_i)]`, and `ε*(α) = inf {ᾱ(G) - α*(G) : ᾱ(G) ≥ α}`. The class `𝒟` of
admissible laws is a parameter, since the description of `D_r` can be read in several ways. -/
def AFKKConjecture28 (𝒟 : ∀ r : ℕ, (Finset (Fin r) → ℝ) → Prop) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 / 2 → 0 < epsStar 𝒟 a

/-- The independence number of `G[U]` is the maximum of `|I ∩ U|` over the independent sets `I`
of `G`. -/
theorem induce_indepNum_eq_sup {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    [DecidablePred fun I : Finset (Fin n) => G.IsIndepSet (I : Set (Fin n))] :
    (G.induce (U : Set (Fin n))).indepNum =
      (univ.filter fun I : Finset (Fin n) => G.IsIndepSet (I : Set (Fin n))).sup
        fun I => (I ∩ U).card := by
  have hU : toFin (fun v => decide (v ∈ U)) = U := by ext v; simp [toFin]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (G.induce (U : Set (Fin n))).exists_isNIndepSet_indepNum
    have hind : G.IsIndepSet ((s.map (Function.Embedding.subtype _) : Finset (Fin n)) :
        Set (Fin n)) := by
      intro x hx y hy hxy hadj
      simp only [coe_map, Function.Embedding.coe_subtype, Set.mem_image, mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hs.isIndepSet (mem_coe.2 hx') (mem_coe.2 hy') (fun h => hxy (congrArg _ h)) hadj
    have hsub : s.map (Function.Embedding.subtype _) ∩ U =
        s.map (Function.Embedding.subtype _) := by
      rw [inter_eq_left]
      intro x hx
      obtain ⟨x', -, rfl⟩ := mem_map.1 hx
      exact x'.2
    have h := le_sup (f := fun I : Finset (Fin n) => (I ∩ U).card)
      (mem_filter (p := fun I : Finset (Fin n) => G.IsIndepSet (I : Set (Fin n))).2
        ⟨mem_univ (s.map (Function.Embedding.subtype _)), hind⟩)
    simp only [hsub, card_map, hs.card_eq] at h
    exact h
  · refine Finset.sup_le fun I hI => ?_
    have h := le_induce_indepNum G (I ∩ U).card (fun v => decide (v ∈ U))
      ⟨I ∩ U, fun x hx y hy hxy => (mem_filter.1 hI).2 (mem_inter.1 hx).1 (mem_inter.1 hy).1 hxy,
        rfl, fun v hv => by simpa using (mem_inter.1 hv).2⟩
    rwa [hU] at h

theorem lawValue_le {n r : ℕ} (G : SimpleGraph (Fin n)) {D : Finset (Fin r) → ℝ}
    (hD : IsFairLaw r D) (P : Fin r → Finset (Fin n)) : lawValue G D P ≤ barAlpha G := by
  have hup : upper G G.indepNum := fun I hI => hI.card_le_indepNum
  calc lawValue G D P ≤ ∑ R, D R * barAlpha G := by
        refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (hD.nonneg R)
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast induce_indepNum_le G _ hup _) (Nat.cast_nonneg n)
    _ = barAlpha G := by rw [← sum_mul, hD.total, one_mul]

variable {𝒟 : ∀ r : ℕ, (Finset (Fin r) → ℝ) → Prop}

theorem le_alphaStar (h𝒟 : ∀ r D, 𝒟 r D → IsFairLaw r D) {n r : ℕ} (G : SimpleGraph (Fin n))
    {D : Finset (Fin r) → ℝ} (hD : 𝒟 r D) {P : Fin r → Finset (Fin n)}
    (hP : ∀ v, ∃! i, v ∈ P i) : lawValue G D P ≤ alphaStar 𝒟 G :=
  le_csSup ⟨barAlpha G, by rintro x ⟨r, D, P, hD, -, rfl⟩; exact lawValue_le G (h𝒟 r D hD) P⟩
    ⟨r, D, P, hD, hP, rfl⟩

theorem alphaStar_le (h𝒟 : ∀ r D, 𝒟 r D → IsFairLaw r D) {n : ℕ} (G : SimpleGraph (Fin n)) :
    alphaStar 𝒟 G ≤ barAlpha G := by
  refine Real.sSup_le ?_ (by unfold barAlpha; positivity)
  rintro x ⟨r, D, P, hD, -, rfl⟩
  exact lawValue_le G (h𝒟 r D hD) P

/-! ## Independent sampling mixed with a common coin -/

/-- With probability `1 - t` a uniformly random subset of `[r]`, and with probability `t` a common
fair coin that selects all of `[r]` or nothing. -/
def mixLaw (r : ℕ) (t : ℝ) (R : Finset (Fin r)) : ℝ :=
  (1 - t) * (1 / 2) ^ r + ((if R = univ then t / 2 else 0) + if R = ∅ then t / 2 else 0)

theorem prob_mixLaw (r : ℕ) (t : ℝ) (𝒜 : Finset (Finset (Fin r))) :
    prob (mixLaw r t) 𝒜 = (1 - t) * (𝒜.card * (1 / 2) ^ r) +
      ((if univ ∈ 𝒜 then t / 2 else 0) + if ∅ ∈ 𝒜 then t / 2 else 0) := by
  unfold prob mixLaw
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', sum_ite_eq']
  ring

theorem card_filter_mem {r : ℕ} (i : Fin r) :
    ((univ.filter fun R : Finset (Fin r) => i ∈ R).card : ℝ) * (1 / 2) ^ r = 1 / 2 := by
  have h1 : (univ.filter fun R : Finset (Fin r) => i ∈ R).card =
      (univ.filter fun R : Finset (Fin r) => ¬ i ∈ R).card := by
    refine card_bij' (fun R _ => Rᶜ) (fun R _ => Rᶜ) ?_ ?_ ?_ ?_ <;> simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin r))))
    (fun R => i ∈ R)
  rw [← h1, card_univ, Fintype.card_finset, Fintype.card_fin] at h2
  have h3 : ((univ.filter fun R : Finset (Fin r) => i ∈ R).card : ℝ) = 2 ^ r / 2 := by
    have : (((univ.filter fun R : Finset (Fin r) => i ∈ R).card +
      (univ.filter fun R : Finset (Fin r) => i ∈ R).card : ℕ) : ℝ) = 2 ^ r := by
        rw [h2]; push_cast; ring
    push_cast at this; linarith
  rw [h3, one_div, inv_pow]
  field_simp

theorem isFairLaw_mixLaw (r : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsFairLaw r (mixLaw r t) where
  nonneg R := by
    have : 0 ≤ 1 - t := by linarith
    unfold mixLaw
    refine add_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> linarith
  total := by
    have h := prob_mixLaw r t univ
    unfold prob at h
    rw [h, card_univ, Fintype.card_finset, Fintype.card_fin]
    simp only [mem_univ, ite_true]
    push_cast
    rw [← mul_pow]
    norm_num
  marginal i := by
    rw [prob_mixLaw, card_filter_mem]
    simp only [mem_filter, mem_univ, true_and, ite_true, notMem_empty, ite_false]
    ring

/-- Harris's inequality for the uniform measure, in the normalization used here. -/
theorem harris_card {r : ℕ} {𝒜 ℬ : Finset (Finset (Fin r))}
    (h𝒜 : IsUpperSet (𝒜 : Set (Finset (Fin r)))) (hℬ : IsUpperSet (ℬ : Set (Finset (Fin r)))) :
    ((𝒜.card : ℝ) * (1 / 2) ^ r) * ((ℬ.card : ℝ) * (1 / 2) ^ r) ≤
      ((𝒜 ∩ ℬ).card : ℝ) * (1 / 2) ^ r := by
  have h := h𝒜.le_card_inter_finset hℬ
  rw [Fintype.card_fin] at h
  have h' : (𝒜.card : ℝ) * ℬ.card ≤ 2 ^ r * (𝒜 ∩ ℬ).card := by exact_mod_cast h
  have e : (2 : ℝ) ^ r * (1 / 2) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc _ = ((𝒜.card : ℝ) * ℬ.card) * ((1 / 2) ^ r * (1 / 2) ^ r) := by ring
    _ ≤ (2 ^ r * (𝒜 ∩ ℬ).card) * ((1 / 2) ^ r * (1 / 2) ^ r) :=
        mul_le_mul_of_nonneg_right h' (by positivity)
    _ = (2 ^ r * (1 / 2) ^ r) * (((𝒜 ∩ ℬ).card : ℝ) * (1 / 2) ^ r) := by ring
    _ = _ := by rw [e, one_mul]

theorem upper_nontrivial {r : ℕ} {𝒜 : Finset (Finset (Fin r))}
    (h𝒜 : IsUpperSet (𝒜 : Set (Finset (Fin r)))) (hne : 𝒜.Nonempty) (hun : 𝒜 ≠ univ) :
    univ ∈ 𝒜 ∧ ∅ ∉ 𝒜 := by
  obtain ⟨R, hR⟩ := hne
  exact ⟨h𝒜 (subset_univ R) hR,
    fun h => hun (eq_univ_iff_forall.2 fun S => h𝒜 (empty_subset S) h)⟩

/-- For `0 ≤ t ≤ 1` the covariance of two nontrivial increasing events under the mixture is at
least `t²/4`. -/
theorem mixLaw_covariance {r : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {𝒜 ℬ : Finset (Finset (Fin r))}
    (h𝒜 : IsUpperSet (𝒜 : Set (Finset (Fin r)))) (hℬ : IsUpperSet (ℬ : Set (Finset (Fin r))))
    (hA : 𝒜.Nonempty) (hA' : 𝒜 ≠ univ) (hB : ℬ.Nonempty) (hB' : ℬ ≠ univ) :
    prob (mixLaw r t) 𝒜 * prob (mixLaw r t) ℬ + t ^ 2 / 4 ≤ prob (mixLaw r t) (𝒜 ∩ ℬ) := by
  obtain ⟨a1, a2⟩ := upper_nontrivial h𝒜 hA hA'
  obtain ⟨b1, b2⟩ := upper_nontrivial hℬ hB hB'
  have hc := harris_card h𝒜 hℬ
  have le1 : ∀ 𝒞 : Finset (Finset (Fin r)), (𝒞.card : ℝ) * (1 / 2) ^ r ≤ 1 := fun 𝒞 => by
    have h : (𝒞.card : ℝ) ≤ 2 ^ r := by
      have := card_le_univ 𝒞
      rw [Fintype.card_finset, Fintype.card_fin] at this
      exact_mod_cast this
    calc (𝒞.card : ℝ) * (1 / 2) ^ r ≤ 2 ^ r * (1 / 2) ^ r :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hx1 := le1 𝒜
  have hy1 := le1 ℬ
  have hx0 : 0 ≤ (𝒜.card : ℝ) * (1 / 2) ^ r := by positivity
  have hy0 : 0 ≤ (ℬ.card : ℝ) * (1 / 2) ^ r := by positivity
  rw [prob_mixLaw, prob_mixLaw, prob_mixLaw, ite_eq_left a1, ite_eq_right a2,
    ite_eq_left b1, ite_eq_right b2,
    ite_eq_left (mem_inter.2 ⟨a1, b1⟩), ite_eq_right fun h => a2 (mem_inter.1 h).1]
  generalize (𝒜.card : ℝ) * (1 / 2) ^ r = x at *
  generalize (ℬ.card : ℝ) * (1 / 2) ^ r = y at *
  generalize ((𝒜 ∩ ℬ).card : ℝ) * (1 / 2) ^ r = z at *
  have hz : (1 - t) * (x * y) ≤ (1 - t) * z := mul_le_mul_of_nonneg_left hc (by linarith)
  have hq : 0 ≤ (1 - t) * t * (x * y + (1 - x) * (1 - y)) := by
    have : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg hx0 hy0
    have := mul_nonneg (sub_nonneg.2 h1) h0
    positivity
  nlinarith

theorem strict_mixLaw (r : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    IsStrictlyPositivelyAssociated r (mixLaw r t) :=
  ⟨isFairLaw_mixLaw r h0.le h1, fun 𝒜 ℬ h𝒜 hℬ hA hA' hB hB' => by
    have := mixLaw_covariance h0.le h1 h𝒜 hℬ hA hA' hB hB'
    have : 0 < t ^ 2 := by positivity
    linarith⟩

theorem IsStrictlyPositivelyAssociated.positivelyAssociated {r : ℕ} {D : Finset (Fin r) → ℝ}
    (h : IsStrictlyPositivelyAssociated r D) : IsPositivelyAssociated r D := by
  refine ⟨h.1, fun 𝒜 ℬ h𝒜 hℬ => ?_⟩
  have htot : prob D univ = 1 := h.1.total
  rcases 𝒜.eq_empty_or_nonempty with rfl | hA
  · simp [prob]
  rcases ℬ.eq_empty_or_nonempty with rfl | hB
  · simp [prob]
  by_cases hA' : 𝒜 = univ
  · rw [hA', htot, univ_inter, one_mul]
  by_cases hB' : ℬ = univ
  · rw [hB', htot, inter_univ, mul_one]
  exact (h.2 𝒜 ℬ h𝒜 hℬ hA hA' hB hB').le

/-- Under a strictly positively associated law the events `i ∈ R` and `k ∈ R` have strictly
positive covariance: they occur together with probability more than `1/4`. -/
theorem IsStrictlyPositivelyAssociated.pair {r : ℕ} {D : Finset (Fin r) → ℝ}
    (h : IsStrictlyPositivelyAssociated r D) (i k : Fin r) :
    1 / 4 < prob D (univ.filter fun R => i ∈ R ∧ k ∈ R) := by
  have up : ∀ i : Fin r, IsUpperSet ((univ.filter fun R : Finset (Fin r) => i ∈ R :
      Finset (Finset (Fin r))) : Set (Finset (Fin r))) := fun i R S hRS hR => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hR ⊢
    exact hRS hR
  have ne : ∀ i : Fin r, (univ.filter fun R : Finset (Fin r) => i ∈ R).Nonempty :=
    fun i => ⟨univ, by simp⟩
  have nu : ∀ i : Fin r, (univ.filter fun R : Finset (Fin r) => i ∈ R) ≠ univ := fun i hi => by
    have := hi ▸ mem_univ (∅ : Finset (Fin r))
    simp at this
  have := h.2 _ _ (up i) (up k) (ne i) (nu i) (ne k) (nu k)
  rw [h.1.marginal, h.1.marginal, ← filter_and] at this
  linarith

theorem mixLaw_zero (r : ℕ) (R : Finset (Fin r)) : mixLaw r 0 R = (1 / 2) ^ r := by
  simp [mixLaw]

theorem isBinomial_iff {r : ℕ} {D : Finset (Fin r) → ℝ} : IsBinomial r D ↔ D = mixLaw r 0 :=
  ⟨fun h => funext fun R => by rw [h, mixLaw_zero], fun h R => by rw [h, mixLaw_zero]⟩

/-- The value of the mixture on the partition into single vertices. The change from independent
sampling costs at most the factor `1 - t`. -/
theorem lawValue_mixLaw_ge {n : ℕ} (G : SimpleGraph (Fin n)) {t : ℝ} (h0 : 0 ≤ t) :
    (1 - t) * (expectedIndep G (1 / 2) / n) ≤ lawValue G (mixLaw n t) fun i => {i} := by
  have hw : ∀ W : Finset (Fin n),
      (1 / 2 : ℝ) ^ W.card * (1 - 1 / 2) ^ (Fintype.card (Fin n) - W.card) = (1 / 2) ^ n := by
    intro W
    have := card_le_univ W
    rw [Fintype.card_fin] at this ⊢
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' this]
  unfold expectedIndep lawValue
  rw [sum_div, mul_sum]
  refine sum_le_sum fun W _ => ?_
  have hU : partUnion (fun i : Fin n => {i}) W = W := by
    ext v; simp [partUnion]
  rw [hw, hU, mul_div_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold mixLaw
  have : 0 ≤ (if W = univ then t / 2 else 0) + if W = ∅ then t / 2 else 0 := by
    refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith
  linarith

/-- The gap closes at independence ratio exactly `1/8192`. The class `𝒟` only has to contain, for
every `r ≥ 1`, one of the mixtures with common-coin probability `t ≤ 1/r²`. -/
theorem gap_arbitrarily_small (h𝒟 : ∀ r D, 𝒟 r D → IsFairLaw r D)
    (hmix : ∀ r : ℕ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / (r : ℝ) ^ 2 ∧ 𝒟 r (mixLaw r t))
    {e : ℝ} (he : 0 < e) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ barAlpha G = 1 / 8192 ∧
      barAlpha G - alphaStar 𝒟 G < e := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one he (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨N, K, H, hN, hK, hup, hex, hfail, hKη⟩ := padded_graphs_fail j
  have hα := indepNum_eq_of H K hup hex
  have hK1 : 2 ^ j ≤ (K : ℝ) := by exact_mod_cast hK
  have hj1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hNr : (N : ℝ) = 8192 * K := by rw [hN]; push_cast; ring
  have hN0 : 0 < N := by have : 0 < 2 ^ j := by positivity
                         omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hKpos : (0 : ℝ) < K := by linarith
  have hbar : barAlpha H = 1 / 8192 := by
    unfold barAlpha; rw [hα, hNr]; field_simp
  refine ⟨N, H, hN0, hbar, ?_⟩
  obtain ⟨t, ht0, ht1, htD⟩ := hmix N hN0
  have h1 := le_alphaStar h𝒟 H htD (P := fun i => {i}) (fun v => ⟨v, by simp, by simp [eq_comm]⟩)
  have h2 := lawValue_mixLaw_ge H ht0
  have hE := expectedIndep_ge H K (p := 1 / 2) (by norm_num) (by norm_num)
  have hEN : 1 / 8192 - (1 / 2) ^ j / N ≤ expectedIndep H (1 / 2) / N := by
    rw [show (1 / 8192 : ℝ) = K / N by rw [hNr]; field_simp, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    have := mul_le_mul_of_nonneg_left hfail (Nat.cast_nonneg (α := ℝ) K)
    linarith
  have htN : t ≤ 1 / N := ht1.trans (one_div_le_one_div_of_le hNpos (by nlinarith))
  have ht : t ≤ 1 := htN.trans ((div_le_one hNpos).2 (by linarith))
  have hhalf : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hinv : 1 / (N : ℝ) ≤ (1 / 2) ^ j / 8192 := by
    rw [hNr, one_div_pow, div_div, one_div_le_one_div (by linarith) (by linarith)]
    linarith
  have hx : (1 / 2 : ℝ) ^ j / N ≤ (1 / 2) ^ j / 8192 :=
    div_le_div_of_nonneg_left hhalf.le (by norm_num) (by linarith)
  have h3 : (1 - t) * (1 / 8192 - (1 / 2) ^ j / N) ≤ alphaStar 𝒟 H :=
    (mul_le_mul_of_nonneg_left hEN (by linarith)).trans (h2.trans h1)
  have h4 : 0 ≤ t * ((1 / 2 : ℝ) ^ j / N) := by positivity
  rw [hbar]
  nlinarith

/-- `ε*(a) = 0` for every `a ≤ 1/8192`, for every class of fair laws that contains, for each
`r ≥ 1`, one of the mixtures with common-coin probability `t ≤ 1/r²`. -/
theorem epsStar_eq_zero (h𝒟 : ∀ r D, 𝒟 r D → IsFairLaw r D)
    (hmix : ∀ r : ℕ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / (r : ℝ) ^ 2 ∧ 𝒟 r (mixLaw r t))
    {a : ℝ} (ha : a ≤ 1 / 8192) : epsStar 𝒟 a = 0 := by
  have hlow : ∀ x ∈ {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < n ∧ a ≤ barAlpha G ∧ x = barAlpha G - alphaStar 𝒟 G}, 0 ≤ x := by
    rintro x ⟨n, G, -, -, rfl⟩
    exact sub_nonneg.2 (alphaStar_le h𝒟 G)
  refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) (Real.sInf_nonneg hlow)
  obtain ⟨n, G, hn, hG, hgap⟩ := gap_arbitrarily_small h𝒟 hmix he
  rw [zero_add]
  exact (csInf_le ⟨0, hlow⟩ ⟨n, G, hn, ha.trans hG.ge, rfl⟩).trans_lt hgap

/-- Conjecture 2.8 is false for every class of fair laws that contains, for each `r ≥ 1`, one of the
mixtures with common-coin probability `t ≤ 1/r²`. With `t = 0` this is the binomial law. -/
theorem not_AFKKConjecture28_of_class (h𝒟 : ∀ r D, 𝒟 r D → IsFairLaw r D)
    (hmix : ∀ r : ℕ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / (r : ℝ) ^ 2 ∧ 𝒟 r (mixLaw r t)) :
    ¬ AFKKConjecture28 𝒟 := fun h =>
  (h (1 / 8192) (by norm_num) (by norm_num)).ne' (epsStar_eq_zero h𝒟 hmix le_rfl)

/-- The mixture with common-coin probability `1/r²` is strictly positively associated. -/
theorem strict_mixLaw_sq (r : ℕ) (hr : 0 < r) :
    IsStrictlyPositivelyAssociated r (mixLaw r (1 / (r : ℝ) ^ 2)) := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact strict_mixLaw r (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ h))

/-- **Conjecture 2.8 is false** when "positively correlated" means that any two increasing events
have non-negative covariance. -/
theorem not_AFKKConjecture28 : ¬ AFKKConjecture28 IsPositivelyAssociated :=
  not_AFKKConjecture28_of_class (fun _ _ h => h.1) fun r hr =>
    ⟨1 / (r : ℝ) ^ 2, by positivity, le_rfl, (strict_mixLaw_sq r hr).positivelyAssociated⟩

/-- **Conjecture 2.8 is false** when "positively correlated" means that any two nontrivial
increasing events have strictly positive covariance. -/
theorem not_AFKKConjecture28_strict : ¬ AFKKConjecture28 IsStrictlyPositivelyAssociated :=
  not_AFKKConjecture28_of_class (fun _ _ h => h.1) fun r hr =>
    ⟨1 / (r : ℝ) ^ 2, by positivity, le_rfl, strict_mixLaw_sq r hr⟩

/-- **Conjecture 2.8 is false** when the only admissible laws are the binomial ones, that is, when
"independently" is taken literally. -/
theorem not_AFKKConjecture28_binomial : ¬ AFKKConjecture28 IsBinomial :=
  not_AFKKConjecture28_of_class
    (fun r _ h => isBinomial_iff.1 h ▸ isFairLaw_mixLaw r le_rfl zero_le_one) fun r _ =>
    ⟨0, le_rfl, by positivity, isBinomial_iff.2 rfl⟩

/-! ## Conjecture 5.1 -/

/-- The maximal independent sets of `G` of size at least `(a - e) n`. -/
def nearMaxFamily {n : ℕ} (G : SimpleGraph (Fin n)) (a e : ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun I : Finset (Fin n) =>
    Maximal (fun J : Finset (Fin n) => G.IsIndepSet (J : Set (Fin n))) I ∧
      (a - e) * n ≤ (I.card : ℝ)

/-- `ℬ` consists of pairwise disjoint sets of size `B`, each intersecting every member of `𝒞`. -/
def IsBlockerFamily {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (B : ℕ)
    (ℬ : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ ℬ, S.card = B) ∧ (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    ∀ S ∈ ℬ, ∀ I ∈ 𝒞, (S ∩ I).Nonempty

/-- Conjecture 5.1 of Alon, Friedgut, Kalai and Kindler (arXiv:2208.06858v2, page 16): "For every
`α > 0` there exists a positive integer `B` and `τ > 0` and `τ 4^{-B} > δ > 0`, and `ε > 0` such
that the following holds for sufficiently large `n`. Let `G` be a graph on `n` vertices, where the
maximum independent sets are of size `α n`, and let `𝓘` be the family of all maximal independent
sets in `G` of size at least `(α - ε) n`. Then `𝓘` can be partitioned into at most `2^{δ n}` parts,
where for each part `𝓘_j` there exists a family of `τ n` pairwise disjoint sets of size `B` that
each intersect every element in `𝓘_j`."

A family of `τ n` sets is read as a family of at least `τ n` sets, as `τ n` need not be an
integer. -/
def AFKKConjecture51 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℕ, 0 < B ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧ δ < τ * (1 / 4) ^ B ∧
    ∃ e : ℝ, 0 < e ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ G : SimpleGraph (Fin n),
      (G.indepNum : ℝ) = a * n →
        ∃ 𝒬 : Finpartition (nearMaxFamily G a e), (𝒬.parts.card : ℝ) ≤ (2 : ℝ) ^ (δ * n) ∧
          ∀ 𝒞 ∈ 𝒬.parts, ∃ ℬ : Finset (Finset (Fin n)),
            τ * n ≤ (ℬ.card : ℝ) ∧ IsBlockerFamily 𝒞 B ℬ

/-- A weaker form of Conjecture 5.1: the parts only have to cover the family, and only `⌊τ n⌋`
blockers are required for each part. -/
def AFKKConjecture51Weak : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℕ, 0 < B ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧ δ < τ * (1 / 4) ^ B ∧
    ∃ e : ℝ, 0 < e ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ G : SimpleGraph (Fin n),
      (G.indepNum : ℝ) = a * n →
        ∃ 𝒬 : Finset (Finset (Finset (Fin n))),
          (∀ I ∈ nearMaxFamily G a e, ∃ 𝒞 ∈ 𝒬, I ∈ 𝒞) ∧
          (𝒬.card : ℝ) ≤ (2 : ℝ) ^ (δ * n) ∧
          ∀ 𝒞 ∈ 𝒬, ∃ ℬ : Finset (Finset (Fin n)),
            ⌊τ * n⌋₊ ≤ ℬ.card ∧ IsBlockerFamily 𝒞 B ℬ

theorem AFKKConjecture51.weak (h : AFKKConjecture51) : AFKKConjecture51Weak := by
  intro a ha
  obtain ⟨B, hB, τ, hτ, δ, hδ, hδτ, e, he, n₀, hG⟩ := h a ha
  refine ⟨B, hB, τ, hτ, δ, hδ, hδτ, e, he, n₀, fun n hn G hα => ?_⟩
  obtain ⟨𝒬, hcard, hbl⟩ := hG n hn G hα
  refine ⟨𝒬.parts, fun I hI => 𝒬.exists_mem hI, hcard, fun 𝒞 h𝒞 => ?_⟩
  obtain ⟨ℬ, h1, h2⟩ := hbl 𝒞 h𝒞
  exact ⟨ℬ, Nat.floor_le_of_le h1, h2⟩

/-- The two notations for the expectation over fair independent bits agree. -/
theorem ex_eq_locRam {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ) (f : (V → Bool) → ℝ) :
    ex (bern p) f = LocRam.ex (fun _ => p) f := rfl

/-- A uniformly random set meets every member of a family `ℬ` of pairwise disjoint sets of size `B`
with probability `(1 - 2^{-B})^{|ℬ|}`. -/
theorem prob_meets_all {V : Type*} [Fintype V] [DecidableEq V] (ℬ : Finset (Finset V)) (B : ℕ)
    (hB : ∀ S ∈ ℬ, S.card = B) (hd : (ℬ : Set (Finset V)).PairwiseDisjoint id) :
    ex (bern (1 / 2)) (fun b : V → Bool => ind (∀ S ∈ ℬ, ∃ v ∈ S, b v = true)) =
      (1 - (1 / 2) ^ B) ^ ℬ.card := by
  have h1 : (fun b : V → Bool => ind (∀ S ∈ ℬ, ∃ v ∈ S, b v = true)) =
      fun b => ∏ S ∈ ℬ, (1 - if ∀ v ∈ S, b v = false then (1 : ℝ) else 0) := by
    funext b
    by_cases h : ∀ S ∈ ℬ, ∃ v ∈ S, b v = true
    · rw [ind_pos h]
      refine (prod_eq_one fun S hS => ?_).symm
      obtain ⟨v, hv, hbv⟩ := h S hS
      rw [ite_eq_right fun h' => by simp [h' v hv] at hbv, sub_zero]
    · rw [ind_neg h]
      push Not at h
      obtain ⟨S, hS, hbS⟩ := h
      refine (prod_eq_zero hS ?_).symm
      rw [ite_eq_left fun v hv => by simpa using hbS v hv, sub_self]
  rw [h1, ex_eq_locRam, LocRam.ex_prod_blocks ℬ id (fun S hS T hT hne => hd hS hT hne)
    (fun S b => 1 - if ∀ v ∈ S, b v = false then (1 : ℝ) else 0), prod_congr rfl, prod_const]
  · intro S hS
    rw [LocRam.ex_sub, LocRam.ex_const, LocRam.ex_cylinder S fun _ => false]
    simp only [Bool.false_eq_true, ite_false, prod_const, hB S hS]
    norm_num
  · intro S _ x y hxy
    have : (∀ v ∈ S, x v = false) ↔ ∀ v ∈ S, y v = false :=
      forall₂_congr fun v hv => by rw [hxy v hv]
    simp only [this]

/-- The union bound of Section 4: if the members of `𝒬` cover the independent sets of size `K` and
each of them has at least `m` pairwise disjoint blockers of size `B`, a uniformly random set
contains an independent set of size `K` with probability at most `|𝒬| (1 - 2^{-B})^m`. -/
theorem success_le_of_blockers {N : ℕ} (H : SimpleGraph (Fin N)) (K B m : ℕ)
    (𝒬 : Finset (Finset (Finset (Fin N))))
    (hcov : ∀ I : Finset (Fin N), H.IsIndepSet (I : Set (Fin N)) → I.card = K → ∃ 𝒞 ∈ 𝒬, I ∈ 𝒞)
    (hbl : ∀ 𝒞 ∈ 𝒬, ∃ ℬ : Finset (Finset (Fin N)), m ≤ ℬ.card ∧ IsBlockerFamily 𝒞 B ℬ) :
    1 - Pfail H K (1 / 2) ≤ 𝒬.card * (1 - (1 / 2 : ℝ) ^ B) ^ m := by
  choose! ℬ hm hℬ using hbl
  rw [← ex_ind_succ]
  have hstep : ∀ b : Fin N → Bool, ind (succ H K b) ≤
      ∑ 𝒞 ∈ 𝒬, ind (∀ S ∈ ℬ 𝒞, ∃ v ∈ S, b v = true) := fun b => by
    refine (ind_mono ?_).trans (ind_exists_le 𝒬 _)
    rintro ⟨I, hI, hc, hb⟩
    obtain ⟨𝒞, h𝒞, hI𝒞⟩ := hcov I hI hc
    refine ⟨𝒞, h𝒞, fun S hS => ?_⟩
    obtain ⟨v, hv⟩ := (hℬ 𝒞 h𝒞).2.2 S hS I hI𝒞
    exact ⟨v, (mem_inter.1 hv).1, hb v (mem_inter.1 hv).2⟩
  refine (ex_mono (bern_nonneg (by norm_num) (by norm_num)) hstep).trans ?_
  rw [ex_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun 𝒞 h𝒞 => ?_
  rw [prob_meets_all (ℬ 𝒞) B (hℬ 𝒞 h𝒞).1 (hℬ 𝒞 h𝒞).2.1]
  have h1 : (1 / 2 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) < (1 / 2) ^ B := by positivity
  exact pow_le_pow_of_le_one (by linarith) (by linarith) (hm 𝒞 h𝒞)

/-- The numerical estimate of Section 4: the bound is less than `1/2` once
`(τ 2^{-B} - δ) N ≥ 2`. -/
theorem blocker_bound_small {B N : ℕ} {τ δ : ℝ} (hδ : 0 < δ)
    (hN : 2 ≤ (τ * (1 / 2) ^ B - δ) * N) :
    (2 : ℝ) ^ (δ * N) * (1 - (1 / 2 : ℝ) ^ B) ^ ⌊τ * N⌋₊ < 1 / 2 := by
  set x : ℝ := (1 / 2) ^ B with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hm : τ * N - 1 < ⌊τ * N⌋₊ := Nat.sub_one_lt_floor _
  have h1 : (2 : ℝ) ^ (δ * N) ≤ Real.exp (δ * N) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_of_le_one_left (by positivity) this)
  have h2 : (1 - x) ^ ⌊τ * N⌋₊ ≤ Real.exp (-x * ⌊τ * N⌋₊) := by
    rw [mul_comm (-x), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
  calc _ ≤ Real.exp (δ * N) * Real.exp (-x * ⌊τ * N⌋₊) :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    _ = Real.exp (δ * N + -x * ⌊τ * N⌋₊) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
    _ < 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num)
          (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))])

/-- The weaker form of Conjecture 5.1 fails at independence ratio `1/8192`. -/
theorem not_AFKKConjecture51Weak : ¬ AFKKConjecture51Weak := by
  intro h
  obtain ⟨B, hB, τ, hτ, δ, hδ, hδτ, e, he, n₀, hG⟩ := h (1 / 8192) (by norm_num)
  have hc : 0 < τ * (1 / 2) ^ B - δ := by
    have : (1 / 4 : ℝ) ^ B ≤ (1 / 2) ^ B := pow_le_pow_left₀ (by norm_num) (by norm_num) B
    have := mul_le_mul_of_nonneg_left this hτ.le
    linarith
  obtain ⟨j, hj⟩ := exists_nat_ge (max (n₀ : ℝ) (2 / (τ * (1 / 2) ^ B - δ)))
  obtain ⟨N, K, H, hN, hK, hup, hex, hfail, -⟩ := padded_graphs_fail j
  have hα := indepNum_eq_of H K hup hex
  have hjN : j ≤ N := by have := (Nat.lt_two_pow_self (n := j)).le; omega
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  have hNr : (N : ℝ) = 8192 * K := by rw [hN]; push_cast; ring
  have hn₀ : n₀ ≤ N := by exact_mod_cast (le_max_left _ _).trans (hj.trans hjN')
  obtain ⟨𝒬, hcov, hcard, hbl⟩ := hG N hn₀ H (by rw [hα, hNr]; ring)
  have hs := success_le_of_blockers H K B ⌊τ * N⌋₊ 𝒬 (fun I hI hc' => hcov I ?_) hbl
  · have hx1 : (1 / 2 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 := hs.trans (mul_le_mul_of_nonneg_right hcard (pow_nonneg (sub_nonneg.2 hx1) _))
    have h2 := blocker_bound_small (B := B) (N := N) (τ := τ) hδ (by
      have := (div_le_iff₀ hc).1 ((le_max_right _ _).trans (hj.trans hjN'))
      linarith)
    have h3 : eta j ≤ 1 / 2 := by
      unfold eta hh
      exact pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    linarith
  · simp only [nearMaxFamily, mem_filter, mem_univ, true_and]
    refine ⟨⟨hI, fun J hJ hIJ => ?_⟩, ?_⟩
    · exact (eq_of_subset_of_card_le hIJ (hc' ▸ hup J hJ)).ge
    · rw [hc', hNr]
      have : 0 ≤ e * (8192 * (K : ℝ)) := by positivity
      linarith

/-- **Conjecture 5.1 is false.** -/
theorem not_AFKKConjecture51 : ¬ AFKKConjecture51 := fun h => not_AFKKConjecture51Weak h.weak

/-! ## The regular version -/

section Switching

variable {W V : Type*}

/-- The two-layer switching graph of `D` (Bai, Chang and Yan, arXiv:2608.18963v1, Lemma 3.1). Each
layer induces `D`. Vertices in opposite layers are joined exactly when the underlying vertices of
`D` are equal or nonadjacent; as `D` has no loops this means that they are not joined in `D`. -/
def switching (D : SimpleGraph W) : SimpleGraph (Bool × W) where
  Adj x y := (x.1 = y.1 ∧ D.Adj x.2 y.2) ∨ (x.1 ≠ y.1 ∧ ¬ D.Adj x.2 y.2)
  symm := ⟨fun x y h => by rwa [eq_comm, D.adj_comm, ne_comm] at h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The disjoint union of three copies of `H`. -/
def threeCopies (H : SimpleGraph V) : SimpleGraph (Fin 3 × V) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x.2 h.2⟩

variable [Fintype W] [Fintype V] [DecidableEq V]

/-- The switching graph of `D` is regular, and its degree is the order of `D`, half its own. -/
theorem card_neighbors_switching (D : SimpleGraph W) (x : Bool × W)
    [DecidablePred ((switching D).Adj x)] :
    (univ.filter fun y => (switching D).Adj x y).card = Fintype.card W := by
  classical
  obtain ⟨l, w⟩ := x
  have h := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun v => D.Adj w v)
  rw [card_univ] at h
  rw [← h, card_filter, Fintype.sum_prod_type, Fintype.sum_bool, card_filter, card_filter]
  cases l <;> simp [switching, add_comm]

theorem card_eq_sum_fibres {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (I : Finset (ι × X)) : I.card = ∑ i, (univ.filter fun x => (i, x) ∈ I).card := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type' fun i x => if (i, x) ∈ I then 1 else 0]
  simp

theorem fibre_le (H : SimpleGraph V) {K : ℕ} (hH : upper H K) {I : Finset (Fin 3 × V)}
    (hI : (threeCopies H).IsIndepSet (I : Set (Fin 3 × V))) (i : Fin 3) :
    (univ.filter fun v => (i, v) ∈ I).card ≤ K := by
  refine hH _ fun u hu v hv huv hadj => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
  exact hI (mem_coe.2 hu) (mem_coe.2 hv) (fun h => huv (congrArg Prod.snd h)) ⟨rfl, hadj⟩

theorem upper_threeCopies (H : SimpleGraph V) {K : ℕ} (hH : upper H K) :
    upper (threeCopies H) (3 * K) := fun I hI => by
  rw [card_eq_sum_fibres, Fin.sum_univ_three]
  linarith [fibre_le H hH hI 0, fibre_le H hH hI 1, fibre_le H hH hI 2]

/-- An independent set of three copies that lies in one copy has at most `K` vertices. -/
theorem card_le_of_one_copy (H : SimpleGraph V) {K : ℕ} (hH : upper H K) {I : Finset (Fin 3 × V)}
    (hI : (threeCopies H).IsIndepSet (I : Set (Fin 3 × V))) (i : Fin 3) (hi : ∀ x ∈ I, x.1 = i) :
    I.card ≤ K := by
  rw [card_eq_sum_fibres, sum_eq_single i]
  · exact fibre_le H hH hI i
  · intro k _ hk
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun v _ hv => hk (hi _ hv)
  · simp

/-- Section 5, upper bound: an independent set in one layer has at most `3K` vertices, and one that
uses both layers has at most `2K`. -/
theorem upper_switching (H : SimpleGraph V) {K : ℕ} (hH : upper H K) :
    upper (switching (threeCopies H)) (3 * K) := by
  intro I hI
  have hlayer : ∀ l : Bool, (threeCopies H).IsIndepSet
      ((univ.filter fun x => (l, x) ∈ I : Finset (Fin 3 × V)) : Set (Fin 3 × V)) := by
    intro l x hx y hy hxy hadj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact hI (mem_coe.2 hx) (mem_coe.2 hy) (fun h => hxy (congrArg Prod.snd h))
      (Or.inl ⟨rfl, hadj⟩)
  have hcross : ∀ x y, (true, x) ∈ I → (false, y) ∈ I → (threeCopies H).Adj x y := by
    intro x y hx hy
    by_contra h
    exact hI (mem_coe.2 hx) (mem_coe.2 hy) (by simp) (Or.inr ⟨by simp, h⟩)
  rw [card_eq_sum_fibres, Fintype.sum_bool]
  rcases (univ.filter fun x => (true, x) ∈ I).eq_empty_or_nonempty with h1 | ⟨x, hx⟩
  · rw [h1, card_empty, zero_add]
    exact upper_threeCopies H hH _ (hlayer false)
  rcases (univ.filter fun x => (false, x) ∈ I).eq_empty_or_nonempty with h2 | ⟨y, hy⟩
  · rw [h2, card_empty, add_zero]
    exact upper_threeCopies H hH _ (hlayer true)
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have e1 := card_le_of_one_copy H hH (hlayer true) y.1 fun z hz =>
    (hcross z y (by simpa using hz) hy).1
  have e2 := card_le_of_one_copy H hH (hlayer false) x.1 fun z hz =>
    (hcross x z hx (by simpa using hz)).1.symm
  linarith

/-- Section 5, lower bound: if each of the three copies in the first layer (`false`) retains an
independent set of size `K`, the first layer retains one of size `3K`. -/
theorem succ_switching (H : SimpleGraph V) (K : ℕ) (b : Bool × (Fin 3 × V) → Bool)
    (h : ∀ i, succ H K fun v => b (false, (i, v))) :
    succ (switching (threeCopies H)) (3 * K) b := by
  choose I hI hc hb using h
  refine ⟨univ.filter fun x => x.1 = false ∧ x.2.2 ∈ I x.2.1, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hadj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rcases hadj with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · refine hI x.2.1 (mem_coe.2 hx.2) (mem_coe.2 (h1 ▸ hy.2)) (fun h => hxy ?_) h2
      exact Prod.ext (hx.1.trans hy.1.symm) (Prod.ext h1 h)
    · exact h1 (hx.1.trans hy.1.symm)
  · rw [card_eq_sum_fibres, Fintype.sum_bool]
    simp only [mem_filter, mem_univ, true_and, Bool.true_eq_false, false_and, filter_false,
      card_empty, zero_add]
    rw [card_eq_sum_fibres]
    simp [hc]
  · rintro ⟨l, i, v⟩ hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨rfl, hv⟩ := hx
    exact hb i v hv

end Switching

/-- Restricting independent bits along an injective map. -/
theorem ex_comp_injective {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : ℝ) (φ : X → Y) (hφ : Function.Injective φ) (F : (X → Bool) → ℝ) :
    ex (bern p) (fun b : Y → Bool => F fun x => b (φ x)) = ex (bern p) F := by
  classical
  let e : X ⊕ ↥(Set.range φ)ᶜ ≃ Y :=
    ((Equiv.ofInjective φ hφ).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  rw [← ex_inl (β := ↥(Set.range φ)ᶜ) (bern p) (bern_sum p) F]
  unfold ex
  symm
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun b => ?_
  congr 1
  · exact (Equiv.prod_comp e.symm fun v => bern p (b v)).symm
  · refine congrArg F (funext fun x => ?_)
    have : e.symm (φ x) = Sum.inl x := e.symm_apply_eq.2 (by simp [e])
    simp [this]

/-- The failure probability of the switching graph is at most three times that of `H`. -/
theorem Pfail_switching_le {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (K : ℕ)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Pfail (switching (threeCopies H)) (3 * K) p ≤ 3 * Pfail H K p := by
  have hstep : ∀ b : Bool × (Fin 3 × V) → Bool, ind (¬ succ (switching (threeCopies H)) (3 * K) b) ≤
      ∑ i : Fin 3, ind (¬ succ H K fun v => b (false, (i, v))) := fun b => by
    refine (ind_mono fun h => ?_).trans (ind_exists_le univ _)
    by_contra hc
    push Not at hc
    exact h (succ_switching H K b fun i => hc i (mem_univ i))
  unfold Pfail
  refine (ex_mono (bern_nonneg h0 h1) hstep).trans ?_
  rw [ex_sum, sum_congr rfl fun i _ => ex_comp_injective p (fun v : V => (false, (i, v)))
    (fun u v h => by simpa using h) fun b => ind (¬ succ H K b)]
  simp

open scoped Classical in
/-- The regular graphs of Section 5, with explicit bounds: a graph on `16384 K` vertices, regular of
degree `8192 K`, with independence number `K ≥ 2^j`. A uniformly random vertex subset contains an
independent set of size `K` with probability at least `1 - 3 · 2^{-(j+8)^3}`, and the expected
loss is at most `9 · 2^{-j}`. -/
theorem regular_graphs (j : ℕ) :
    ∃ (K : ℕ) (G : SimpleGraph (Fin (16384 * K))), 2 ^ j ≤ K ∧ G.indepNum = K ∧
      G.IsRegularOfDegree (8192 * K) ∧
      1 - 3 * (1 / 2 : ℝ) ^ ((j + 8) ^ 3) ≤
        retainProb (1 / 2) (fun W : Finset (Fin (16384 * K)) =>
          ∃ I ⊆ W, G.IsIndepSet (I : Set (Fin (16384 * K))) ∧ I.card = G.indepNum) ∧
      (G.indepNum : ℝ) - expectedIndep G (1 / 2) ≤ 9 * (1 / 2) ^ j := by
  obtain ⟨N, K, H, hN, hK, hup, hex, hfail, hKη⟩ := padded_graphs_fail j
  have hcard : Fintype.card (Bool × (Fin 3 × Fin N)) = 16384 * (3 * K) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  let e := Fintype.equivFinOfCardEq hcard
  let S := switching (threeCopies H)
  have hupS := upper_comap e S _ (upper_switching H hup)
  have hexS := exists_comap e S (3 * K) (by
    obtain ⟨I, hI, hc⟩ := hex
    obtain ⟨J, hJ, hJc, -⟩ := succ_switching H K (fun _ => true)
      fun i => ⟨I, hI, hc, fun _ _ => rfl⟩
    exact ⟨J, hJ, hJc⟩)
  have hα := indepNum_eq_of _ _ hupS hexS
  have hPf : Pfail (S.comap e.symm) (3 * K) (1 / 2) ≤ 3 * eta j := by
    rw [Pfail_comap]
    exact (Pfail_switching_le H K (by norm_num) (by norm_num)).trans (by linarith)
  refine ⟨3 * K, S.comap e.symm, by omega, hα, fun v => ?_, ?_, ?_⟩
  · have h := card_neighbors_switching (threeCopies H) (e.symm v)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, show 8192 * (3 * K) = 3 * N by omega, ← h]
    refine card_equiv e.symm fun y => ?_
    simp [S]
  · rw [retainProb_eq, hα]
    refine le_trans ?_ (ex_mono (bern_nonneg (by norm_num) (by norm_num)) fun b =>
      ind_mono (P := succ (S.comap e.symm) (3 * K) b) fun ⟨I, hI, hc, hb⟩ =>
        ⟨I, fun v hv => by simp [toFin, hb v hv], hI, hc⟩)
    rw [ex_ind_succ]
    exact sub_le_sub_left hPf 1
  · rw [hα]
    have hE := expectedIndep_ge (S.comap e.symm) (3 * K) (p := 1 / 2) (by norm_num) (by norm_num)
    have := mul_le_mul_of_nonneg_left hPf (Nat.cast_nonneg (α := ℝ) (3 * K))
    push_cast at *
    linarith

theorem retainProb_le_one {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (E : Finset V → Prop) [DecidablePred E] : retainProb p E ≤ 1 := by
  rw [retainProb_eq, ← ex_one (J := V) (bern p) (bern_sum p)]
  exact ex_mono (bern_nonneg h0 h1) fun _ => ind_le_one _

theorem expectedIndep_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) : expectedIndep G p ≤ G.indepNum := by
  have h := ex_bern_eq_sum p fun W : Finset V => ((G.induce (W : Set V)).indepNum : ℝ)
  unfold expectedIndep
  rw [← h]
  refine (ex_mono (H' := fun _ => (G.indepNum : ℝ) * 1) (bern_nonneg h0 h1) fun b => ?_).trans ?_
  · rw [mul_one]
    exact_mod_cast induce_indepNum_le G _ (fun I hI => hI.card_le_indepNum) _
  · rw [ex_const_mul, ex_one _ (bern_sum _), mul_one]

open scoped Classical in
/-- **The regular version** (Section 5). There are graphs `G_j` on `n_j` vertices, regular of degree
exactly `n_j / 2`, with independence ratio exactly `1/16384` and independence number tending to
infinity, such that the probability that a uniformly random vertex subset contains an independent
set of the maximum size `α(G_j)` tends to one, and the expected unnormalized loss
`α(G_j) - E α(G_j[W])` tends to zero. -/
theorem regular_version :
    ∃ (n : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (n j))),
      (∀ j, ∃ d, n j = 2 * d ∧ (G j).IsRegularOfDegree d) ∧
      (∀ j, 0 < n j ∧ ((G j).indepNum : ℝ) / n j = 1 / 16384) ∧
      Filter.Tendsto (fun j => (G j).indepNum) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun j => retainProb (1 / 2) (fun W : Finset (Fin (n j)) =>
        ∃ I ⊆ W, (G j).IsIndepSet (I : Set (Fin (n j))) ∧ I.card = (G j).indepNum))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun j => ((G j).indepNum : ℝ) - expectedIndep (G j) (1 / 2))
        Filter.atTop (nhds 0) := by
  choose K G hK hα hreg hprob hloss using regular_graphs
  have hK0 : ∀ j, 0 < K j := fun j => lt_of_lt_of_le (by positivity) (hK j)
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨fun j => 16384 * K j, G, fun j => ⟨8192 * K j, by ring, hreg j⟩, fun j => ⟨?_, ?_⟩,
    ?_, ?_, ?_⟩
  · have := hK0 j; positivity
  · have : (0 : ℝ) < K j := by exact_mod_cast hK0 j
    rw [hα]; push_cast; field_simp
  · refine Filter.tendsto_atTop_mono (fun j => ?_) Filter.tendsto_id
    rw [hα]
    exact (Nat.lt_two_pow_self).le.trans (hK j)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j => 1 - 3 * (1 / 2 : ℝ) ^ j)
      (by simpa using (hgeo.const_mul 3).const_sub 1) tendsto_const_nhds (fun j => ?_) fun j => ?_
    · have hm : ∀ m, j ≤ m → (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ j := fun m hm =>
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have := hm _ ((Nat.le_add_right j 8).trans (Nat.le_self_pow three_ne_zero (j + 8)))
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left this (by norm_num)) 1).trans (hprob j)
    · exact retainProb_le_one (by norm_num) (by norm_num) _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun j => 9 * (1 / 2 : ℝ) ^ j)
      tendsto_const_nhds (by simpa using hgeo.const_mul 9) (fun j => ?_) hloss
    exact sub_nonneg.2 (expectedIndep_le (G j) (by norm_num) (by norm_num))

end

end AFKKSamplingConsequences
