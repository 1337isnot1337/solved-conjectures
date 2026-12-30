import Conjectures.BoundedDegreeComplementRigidity.Sharp
import Conjectures.BoundedDegreeComplementRigidity.Stress
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Conjectures.RandomGraphRigidity.Closure

/-!
# Complements of bounded-degree graphs are rigid in high dimension

Let `F` be a graph on `n` vertices with maximum degree at most `D`.  This file proves the results of
`results/bounded-degree-complement-rigidity`:

* `complement_rigid`: Theorem 1, the three cases in which the complement of `F` is generically
  `(n - 1 - k)`-rigid;
* `rig_compl_ge` and `rig_compl_asymptotic`: Corollary 2;
* `isRigid_of_minDegree` and `remaining_case`: Corollary 3 and the case that it leaves open;
* `maxwellSharp_of_regular` and `maxwellSharp_of_card_edges`: Corollaries 4 and 5;
* `rig_compl_regular`: the exact value for `D`-regular graphs with `n ≥ 4 D - 1`;
* `rig_le_maxwell`: the rigidity dimension is at most the Maxwell dimension.

The lemmas are in the submodules: `isRigid_compl_iff` (Lemma 6), `dimVar_isotropic_le` and
`dimVar_component_le` (Lemma 7), `isRigid_compl_of_dim` (Lemma 8), `dimVar_Xset_le`
(Proposition 10), `dimVar_blockSet` (its sharpness) and `exists_balance` (Lemma 11).  Lemma 9 is
`dimVar_Xset_le_mul` below.

`IsRigid d G` is the definition of `Conjectures.CodegreeRigidity`: every framework of `G` in `ℝ^d`
whose coordinates are algebraically independent over `ℚ` is infinitesimally rigid.
-/

open Finset Module Matrix

namespace BoundedDegreeComplementRigidity

open CodegreeRigidity (Cfg IsGen InfRigid IsRigid rk rs R)

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Theorem 1 -/

section Main

variable (F : SimpleGraph V) [DecidableRel F.Adj]

theorem two_mul_card_edges_le {D : ℕ} (hD : F.maxDegree ≤ D) :
    2 * #F.edgeFinset ≤ Fintype.card V * D := by
  rw [← F.sum_degrees_eq_twice_card_edges, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => (F.degree_le_maxDegree i).trans hD

/-- **Lemma 9.** -/
theorem dimVar_Xset_le_mul {D ρ : ℕ} (hD : F.maxDegree ≤ D) (hX : (Xset F ρ).Nonempty) :
    ∃ t : ℕ, dimVar (Xset F ρ) = t ∧ t ≤ D * ρ := by
  obtain ⟨t, h1, h2⟩ := dimVar_Xset_le F (fun i => (F.degree_le_maxDegree i).trans hD) hX
  refine ⟨t, h1, ?_⟩
  have h3 : (0 : ℝ) ≤ D * ρ * (ρ / (2 * Fintype.card V)) := by positivity
  have h4 : (t : ℝ) ≤ D * ρ := by linarith
  exact_mod_cast h4

/-- The reduction after Lemma 8: only the ranks below `2k` have to be considered. -/
theorem rigid_of_bound {k D : ℕ} (hn : k + 2 ≤ Fintype.card V) (hD : F.maxDegree ≤ D)
    (he : 2 * #F.edgeFinset ≤ k * (k + 1))
    (h : ∀ ρ t : ℕ, 1 ≤ ρ → ρ < 2 * k → ρ ≤ Fintype.card V →
      (t : ℝ) ≤ D * ρ * (1 - ρ / (2 * Fintype.card V)) → t ≤ cod k ρ) :
    IsRigid (Fintype.card V - 1 - k) Fᶜ := by
  refine isRigid_compl_of_dim (k := k) F (by omega) fun ρ hρ hX => ?_
  by_cases h1 : 2 * k ≤ ρ
  · obtain ⟨t, h2, h3⟩ := dimVar_Xset_le_card F hX
    rw [h2]
    have := two_mul_cod_large h1
    exact_mod_cast (show t ≤ cod k ρ by omega)
  · obtain ⟨t, h2, h3⟩ := dimVar_Xset_le F (fun i => (F.degree_le_maxDegree i).trans hD) hX
    rw [h2]
    have h4 : ρ ≤ Fintype.card V := by
      obtain ⟨w, hw⟩ := hX
      rw [← hw.2]; exact rank_le_card_height _
    exact_mod_cast h ρ t hρ (by omega) h4 h3

theorem le_cod {k ρ t : ℕ} (h : ρ < 2 * k) (ht : (t : ℝ) ≤ ρ * (4 * k + 2 - ρ) / 8) :
    t ≤ cod k ρ := by
  have h1 : (ρ : ℝ) + 1 ≤ 2 * k := by exact_mod_cast h
  rcases Nat.even_or_odd ρ with h2 | h2
  · have := cod_eq_even h.le h2
    exact_mod_cast ht.trans_eq this.symm
  · have := cod_eq_odd h.le h2
    have h3 : (t : ℝ) ≤ cod k ρ := by rw [this]; linarith
    exact_mod_cast h3

/-- **Theorem 1.**  Let `k ≥ 1` and `n ≥ k + 2`, and let `F` be a graph on `n` vertices with maximum
degree at most `D`, where `D ≥ 1`.  Then the complement of `F` is generically `(n - 1 - k)`-rigid if
* (i) `2 D ≤ k` and `n D ≤ k (k + 1)`, or
* (ii) `4 D ≤ k + 1` and `2 e(F) ≤ k (k + 1)`, or
* (iii) `2 D = k + 1` and `n ≤ 2 k`, and in addition `9 n < 32 D` or `D ≤ 4`. -/
theorem complement_rigid {k D : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ Fintype.card V) (hD1 : 1 ≤ D)
    (hD : F.maxDegree ≤ D)
    (h : (2 * D ≤ k ∧ Fintype.card V * D ≤ k * (k + 1)) ∨
      (4 * D ≤ k + 1 ∧ 2 * #F.edgeFinset ≤ k * (k + 1)) ∨
      (2 * D = k + 1 ∧ Fintype.card V ≤ 2 * k ∧ (9 * Fintype.card V < 32 * D ∨ D ≤ 4))) :
    IsRigid (Fintype.card V - 1 - k) Fᶜ := by
  have he := two_mul_card_edges_le F hD
  set n := Fintype.card V with hndef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · -- case (i)
    refine rigid_of_bound F hn hD (he.trans h2) fun ρ t hρ hρk hρn ht => le_cod hρk (ht.trans ?_)
    have h1' : (2 : ℝ) * D ≤ k := by exact_mod_cast h1
    have h2' : (n : ℝ) * D ≤ k * (k + 1) := by exact_mod_cast h2
    have hρ0 : (0 : ℝ) ≤ ρ := by positivity
    have hρk' : (ρ : ℝ) ≤ 2 * k := by exact_mod_cast hρk.le
    -- the inequality at the end `ρ = 2k`
    let x : ℝ := D / n
    have hx : x * n = D := div_mul_cancel₀ _ hn0.ne'
    have hx0 : 0 ≤ x := by positivity
    have h3 : (D : ℝ) ^ 2 ≤ x * (k * (k + 1)) := by nlinarith
    have h4 : 4 * (D : ℝ) - 4 * (x * k) ≤ k + 1 := by
      have : (4 * (D : ℝ) - 4 * (x * k)) * (k + 1) ≤ (k + 1) * (k + 1) := by
        nlinarith [sq_nonneg (2 * (D : ℝ) - (k + 1))]
      exact le_of_mul_le_mul_right this (by linarith)
    have h5 : 8 * (D : ℝ) - 4 * (x * ρ) ≤ 4 * k + 2 - ρ := by
      have h6 : (2 * k : ℝ) * (8 * D - 4 * (x * ρ)) ≤ 2 * k * (4 * k + 2 - ρ) := by
        nlinarith [mul_nonneg hρ0 (sub_nonneg.2 h4),
          mul_nonneg (sub_nonneg.2 hρk') (sub_nonneg.2 h1')]
      exact le_of_mul_le_mul_left h6 (by linarith)
    have h7 : (D : ℝ) * ρ * (1 - ρ / (2 * n)) = ρ * (8 * D - 4 * (x * ρ)) / 8 := by
      simp only [x]; field_simp; ring
    rw [h7]
    gcongr
  · -- case (ii)
    refine rigid_of_bound F hn hD h2 fun ρ t hρ hρk hρn ht => le_cod hρk (ht.trans ?_)
    have h1' : (4 : ℝ) * D ≤ k + 1 := by exact_mod_cast h1
    have hρ0 : (0 : ℝ) ≤ ρ := by positivity
    have hρk' : (ρ : ℝ) ≤ 2 * k := by exact_mod_cast hρk.le
    have h3 : (0 : ℝ) ≤ D * ρ * (ρ / (2 * n)) := by positivity
    nlinarith
  · -- case (iii)
    refine rigid_of_bound F hn hD (he.trans (by nlinarith)) fun ρ t hρ hρk hρn ht => ?_
    have h1' : (2 : ℝ) * D = k + 1 := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 2 * k := by exact_mod_cast h2
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
    have hρk' : (ρ : ℝ) ≤ 2 * k := by exact_mod_cast hρk.le
    let s : ℝ := 4 * D - n
    have hs : 2 ≤ s := by simp only [s]; linarith
    let y : ℝ := ρ / n
    have hy : y * n = ρ := div_mul_cancel₀ _ hn0.ne'
    have hy0 : 0 ≤ y := by positivity
    -- inequality (5.1)
    have h51 : (t : ℝ) - ρ * (4 * k + 2 - ρ) / 8 ≤ ρ / 4 * (1 - s * y / 2) := by
      have : (D : ℝ) * ρ * (1 - ρ / (2 * n)) - ρ * (4 * k + 2 - ρ) / 8 =
          ρ / 4 * (1 - s * y / 2) := by
        have h4 : (k : ℝ) = 2 * D - 1 := by linarith
        simp only [s, y]; rw [h4]; field_simp; ring
      linarith
    rcases Nat.even_or_odd ρ with h4 | h4
    · have h5 := cod_eq_even hρk.le h4
      have h6 : (n : ℝ) < 8 * s := by
        simp only [s]
        rcases h3 with h3 | h3
        · have : (9 : ℝ) * n < 32 * D := by exact_mod_cast h3
          linarith
        · have : (D : ℝ) ≤ 4 := by exact_mod_cast h3
          linarith
      have h7 : (ρ : ℝ) / 4 * (1 - s * y / 2) < 1 := by
        rw [← hy]
        by_contra hcon
        push Not at hcon
        -- the maximum is attained at `ρ = n / s`
        have h8 : 0 < y := by
          by_contra h0
          have : y = 0 := le_antisymm (not_lt.1 h0) hy0
          rw [this] at hcon; norm_num at hcon
        have h9 : 8 * s ≤ n * (2 * (s * y) - (s * y) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hcon (show 0 ≤ 8 * s by linarith)]
        nlinarith [mul_nonneg hn0.le (sq_nonneg (s * y - 1))]
      have h8 : (t : ℝ) < cod k ρ + 1 := by rw [h5]; linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h8)
    · have h5 := cod_eq_odd hρk.le h4
      have h6 : (t : ℝ) ≤ cod k ρ := by
        rw [h5]
        -- `s ≥ 2` and `n ≤ 2k`
        have h7 : ρ ≤ y * (2 * k) := by rw [← hy]; exact mul_le_mul_of_nonneg_left h2' hy0
        have h8 : (ρ : ℝ) / 4 * (1 - s * y / 2) ≤ (4 * k + 1 - 2 * ρ) / 8 := by
          have h9 : (ρ : ℝ) * (1 - s * y / 2) ≤ ρ * (1 - y) := by
            refine mul_le_mul_of_nonneg_left ?_ hρ0.le
            nlinarith
          have h10 : (2 * k : ℝ) * (2 * (ρ * (1 - y))) ≤ 2 * k * (4 * k + 1 - 2 * ρ) := by
            nlinarith [mul_le_mul_of_nonneg_left h7 hρ0.le, sq_nonneg (2 * (k : ℝ) - ρ)]
          have h11 := le_of_mul_le_mul_left h10 (by linarith)
          linarith
        linarith
      exact_mod_cast h6

end Main

/-! ## The rigidity dimension and the Maxwell dimension -/

theorem isRigid_zero (G : SimpleGraph V) : IsRigid 0 G := fun _ _ _ _ _ _ => by simp [dotProduct]

/-- The rigidity dimension: the largest `d ≤ n - 1` such that `G` is generically `d`-rigid. -/
noncomputable def rig (G : SimpleGraph V) : ℕ :=
  sSup {d | d ≤ Fintype.card V - 1 ∧ IsRigid d G}

/-- The Maxwell dimension: the largest `d ≤ n - 1` with `d n - (d + 1).choose 2 ≤ e(G)`. -/
noncomputable def maxwell (G : SimpleGraph V) : ℕ :=
  sSup {d | d ≤ Fintype.card V - 1 ∧
    (d : ℤ) * Fintype.card V - (d + 1).choose 2 ≤ (G.edgeSet.ncard : ℤ)}

/-- `G` is Maxwell-sharp if its rigidity dimension is equal to its Maxwell dimension. -/
def MaxwellSharp (G : SimpleGraph V) : Prop := rig G = maxwell G

theorem rig_mem (G : SimpleGraph V) : rig G ≤ Fintype.card V - 1 ∧ IsRigid (rig G) G :=
  Nat.sSup_mem (s := {d | d ≤ Fintype.card V - 1 ∧ IsRigid d G})
    ⟨0, Nat.zero_le _, isRigid_zero G⟩ ⟨_, fun _ h => h.1⟩

theorem le_rig {G : SimpleGraph V} {d : ℕ} (h1 : d ≤ Fintype.card V - 1) (h2 : IsRigid d G) :
    d ≤ rig G := le_csSup ⟨_, fun _ h => h.1⟩ ⟨h1, h2⟩

theorem maxwell_mem (G : SimpleGraph V) : maxwell G ≤ Fintype.card V - 1 ∧
    ((maxwell G : ℕ) : ℤ) * Fintype.card V - (maxwell G + 1).choose 2 ≤ (G.edgeSet.ncard : ℤ) :=
  Nat.sSup_mem (s := {d : ℕ | d ≤ Fintype.card V - 1 ∧
    (d : ℤ) * Fintype.card V - (d + 1).choose 2 ≤ (G.edgeSet.ncard : ℤ)})
    ⟨0, Nat.zero_le _, by simp⟩ ⟨_, fun _ h => h.1⟩

theorem le_maxwell {G : SimpleGraph V} {d : ℕ} (h1 : d ≤ Fintype.card V - 1)
    (h2 : (d : ℤ) * Fintype.card V - (d + 1).choose 2 ≤ (G.edgeSet.ncard : ℤ)) :
    d ≤ maxwell G := le_csSup ⟨_, fun _ h => h.1⟩ ⟨h1, h2⟩

theorem two_mul_choose (d : ℕ) : 2 * (d + 1).choose 2 = d * (d + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (d + 1),
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd]

/-- A generically `d`-rigid graph has at least `d n - (d + 1).choose 2` edges. -/
theorem maxwell_count {G : SimpleGraph V} {d : ℕ} (h1 : d ≤ Fintype.card V - 1)
    (h : IsRigid d G) :
    (d : ℤ) * Fintype.card V - (d + 1).choose 2 ≤ (G.edgeSet.ncard : ℤ) := by
  classical
  obtain ⟨p, hp⟩ := CodegreeRigidity.exists_isGen d V
  have h2 := (CodegreeRigidity.isRigid_iff_rk G hp).1 h
  have h3 := CodegreeRigidity.R_large (d := d) (n := Fintype.card V) (by omega)
  have h4 : rk p G.edgeSet ≤ G.edgeSet.ncard := by
    have := finrank_span_finset_le_card (R := ℝ) (G.edgeFinset.image (CodegreeRigidity.row p))
    rw [coe_image, SimpleGraph.coe_edgeFinset] at this
    rw [Set.ncard_eq_toFinset_card']
    exact this.trans card_image_le
  have h5 := two_mul_choose d
  rw [h2] at h4
  zify at h3 h4 h5
  linarith

/-- The rigidity dimension is at most the Maxwell dimension. -/
theorem rig_le_maxwell (G : SimpleGraph V) : rig G ≤ maxwell G :=
  le_maxwell (rig_mem G).1 (maxwell_count (rig_mem G).1 (rig_mem G).2)

section Compl

variable (F : SimpleGraph V) [DecidableRel F.Adj]

theorem ncard_compl_add : Fᶜ.edgeSet.ncard + #F.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have h : Fᶜ.edgeSet.ncard = #Fᶜ.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hAF : Disjoint Fᶜ.edgeFinset F.edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset]; exact disjoint_compl_left
  rw [h, ← card_union_of_disjoint hAF, ← SimpleGraph.edgeFinset_sup,
    ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset, compl_sup_eq_top]

/-- The Maxwell count of the complement in dimension `n - 1 - k`. -/
theorem maxwell_compl_iff {d k : ℕ} (h : Fintype.card V = d + 1 + k) :
    (d : ℤ) * Fintype.card V - (d + 1).choose 2 ≤ (Fᶜ.edgeSet.ncard : ℤ) ↔
      2 * #F.edgeFinset ≤ k * (k + 1) := by
  have h1 := ncard_compl_add F
  have h2 := two_mul_choose d
  have h3 := two_mul_choose (d + k)
  rw [show d + k + 1 = Fintype.card V by omega] at h3
  zify at h h1 h2 h3 ⊢
  rw [h] at h3 ⊢
  constructor <;> intro h4 <;> nlinarith

theorem sharp_of_rigid {k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ Fintype.card V)
    (h : (k - 1) * k < 2 * #F.edgeFinset) (hr : IsRigid (Fintype.card V - 1 - k) Fᶜ) :
    MaxwellSharp Fᶜ := by
  refine le_antisymm (rig_le_maxwell _) (le_trans ?_ (le_rig (by omega) hr))
  by_contra hcon
  obtain ⟨h1, h2⟩ := maxwell_mem Fᶜ
  obtain ⟨k', hk'⟩ : ∃ k', Fintype.card V = maxwell Fᶜ + 1 + k' :=
    ⟨Fintype.card V - 1 - maxwell Fᶜ, by omega⟩
  have h3 := (maxwell_compl_iff F hk').1 h2
  have h4 : k' * (k' + 1) ≤ (k - 1) * k := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The least `k` that the Maxwell count allows. -/
theorem exists_least (he : 1 ≤ #F.edgeFinset) : ∃ k, 1 ≤ k ∧ k + 1 ≤ Fintype.card V ∧
    (k - 1) * k < 2 * #F.edgeFinset ∧ 2 * #F.edgeFinset ≤ k * (k + 1) := by
  have h1 := ncard_compl_add F
  have hn : 1 ≤ Fintype.card V := by
    by_contra h0
    rw [show Fintype.card V = 0 by omega, Nat.choose_eq_zero_of_lt (by norm_num)] at h1
    omega
  have h2 := two_mul_choose (Fintype.card V - 1)
  rw [Nat.sub_add_cancel hn] at h2
  have hex : ∃ k, 2 * #F.edgeFinset ≤ k * (k + 1) := ⟨Fintype.card V - 1, by
    rw [Nat.sub_add_cancel hn]; omega⟩
  classical
  have h3 := Nat.find_spec hex
  have h4 : Nat.find hex ≤ Fintype.card V - 1 := Nat.find_min' hex (by
    rw [Nat.sub_add_cancel hn]; omega)
  have h5 : 1 ≤ Nat.find hex := by
    by_contra h0
    rw [show Nat.find hex = 0 by omega] at h3
    omega
  have h6 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  rw [Nat.sub_add_cancel h5, not_le] at h6
  exact ⟨_, h5, by omega, h6, h3⟩

/-! ## Corollary 2 -/

/-- **Corollary 2**, the explicit bound: `rig` of the complement is at least
`n - 1 - max (2 D) ⌈√(n D + 1/4) - 1/2⌉`. -/
theorem rig_compl_ge {D : ℕ} (hD1 : 1 ≤ D) (hD : F.maxDegree ≤ D) :
    (Fintype.card V : ℤ) - 1 -
      max (2 * (D : ℤ)) ⌈√((Fintype.card V : ℝ) * D + 1 / 4) - 1 / 2⌉ ≤ rig Fᶜ := by
  set c := ⌈√((Fintype.card V : ℝ) * D + 1 / 4) - 1 / 2⌉ with hc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, max (2 * (D : ℤ)) c = k :=
    ⟨(max (2 * (D : ℤ)) c).toNat, by rw [Int.toNat_of_nonneg]; positivity⟩
  rw [hk]
  have h1 : 2 * D ≤ k := by zify; rw [← hk]; exact le_max_left _ _
  have h2 : c ≤ k := hk ▸ le_max_right _ _
  have h3 : √((Fintype.card V : ℝ) * D + 1 / 4) - 1 / 2 ≤ k := by
    have := Int.ceil_le.1 (hc ▸ h2); exact_mod_cast this
  have h4 : Fintype.card V * D ≤ k * (k + 1) := by
    have h5 : (Fintype.card V : ℝ) * D + 1 / 4 ≤ (k + 1 / 2) ^ 2 :=
      (Real.sqrt_le_left (by positivity)).1 (by linarith)
    have h6 : (Fintype.card V : ℝ) * D ≤ k * (k + 1) := by nlinarith
    exact_mod_cast h6
  by_cases hn : k + 2 ≤ Fintype.card V
  · have h5 := le_rig (Nat.sub_le _ _)
      (complement_rigid F (by omega) hn hD1 hD (Or.inl ⟨h1, h4⟩))
    omega
  · omega

end Compl

/-- **Corollary 2**, the uniform statement: if `D(n) = o(n)`, then there are numbers `ε(n) → 0` such
that `(1 - ε(n)) n ≤ rig ≤ n` for the complement of every graph on `n` vertices with maximum degree
at most `D(n)`.  This is Conjecture 1.7 of Haslegrave, Michaeli and Nixon. -/
theorem rig_compl_asymptotic {D : ℕ → ℕ}
    (hD : (fun n => (D n : ℝ)) =o[Filter.atTop] fun n : ℕ => (n : ℝ)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
        F.maxDegree ≤ D (Fintype.card V) →
          (1 - ε (Fintype.card V)) * Fintype.card V ≤ rig Fᶜ ∧ rig Fᶜ ≤ Fintype.card V := by
  let x : ℕ → ℝ := fun n => (D n + 1) / n
  have hx : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have h1 := hD.tendsto_div_nhds_zero
    have h2 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3.congr fun n => by simp only [x]; ring
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun n => 2 * x n + √(x n + 1 * (1 / (n : ℝ))) + 2 * (1 / (n : ℝ)), ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n : ℕ => √(x n + 1 * (1 / (n : ℝ)))) Filter.atTop (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp
        (show Filter.Tendsto (fun n : ℕ => x n + 1 * (1 / (n : ℝ))) Filter.atTop (nhds 0) by
          simpa using hx.add (hinv.const_mul 1))
      rwa [Real.sqrt_zero] at this
    simpa using ((hx.const_mul 2).add h1).add (hinv.const_mul 2)
  · intro V _ _ F _ hF
    refine ⟨?_, (rig_mem Fᶜ).1.trans (Nat.sub_le _ _)⟩
    have h1 := rig_compl_ge F (D := D (Fintype.card V) + 1) (by omega) (hF.trans (Nat.le_succ _))
    set n := Fintype.card V
    set r := rig Fᶜ
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; simp
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast h0
    set y : ℝ := (D n : ℝ) + 1 with hy
    have hy0 : 1 ≤ y := by have : (0 : ℝ) ≤ D n := by positivity
                           linarith
    set c := ⌈√((n : ℝ) * ((D n + 1 : ℕ) : ℝ) + 1 / 4) - 1 / 2⌉ with hc
    have h2 : (n : ℝ) - 1 - max (2 * y) c ≤ r := by
      have : (((n : ℤ) - 1 - max (2 * ((D n + 1 : ℕ) : ℤ)) c : ℤ) : ℝ) ≤ ((r : ℤ) : ℝ) :=
        Int.cast_le.2 h1
      push_cast at this
      exact this
    have h3 : (c : ℝ) ≤ √((n : ℝ) * y + 1 / 4) + 1 / 2 := by
      have h4 := Int.ceil_lt_add_one (√((n : ℝ) * ((D n + 1 : ℕ) : ℝ) + 1 / 4) - 1 / 2)
      rw [← hc] at h4
      push_cast at h4
      linarith
    have h4 : √((n : ℝ) * y + 1 / 4) ≤ √(x n + 1 * (1 / (n : ℝ))) * n := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (x n + 1 * (1 / (n : ℝ))) * n ^ 2 = n * y + n := by
        simp only [x]; field_simp; ring
      rw [this]; linarith
    have h5 : x n * n = y := div_mul_cancel₀ _ (by positivity)
    have h6 : 1 / (n : ℝ) * n = 1 := div_mul_cancel₀ _ (by positivity)
    have h7 : max (2 * y) c ≤ 2 * y + √(x n + 1 * (1 / (n : ℝ))) * n + 1 := by
      have : 0 ≤ √(x n + 1 * (1 / (n : ℝ))) * n := by positivity
      exact max_le (by linarith) (by linarith)
    calc (1 - (2 * x n + √(x n + 1 * (1 / (n : ℝ))) + 2 * (1 / (n : ℝ)))) * n
        = n - 2 * (x n * n) - √(x n + 1 * (1 / (n : ℝ))) * n - 2 * (1 / (n : ℝ) * n) := by ring
      _ ≤ r := by rw [h5, h6]; linarith

/-! ## Corollary 3 -/

theorem isRigid_top (d : ℕ) : IsRigid d (⊤ : SimpleGraph V) := fun p _ m h u v => by
  by_cases huv : u = v
  · subst huv; simp
  · exact h u v huv

section MinDegree

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem maxDegree_compl_le [DecidableRel Gᶜ.Adj] :
    Gᶜ.maxDegree ≤ Fintype.card V - 1 - G.minDegree :=
  Gᶜ.maxDegree_le_of_forall_degree_le _ fun i => by
    have h1 : Gᶜ.degree i = Fintype.card V - 1 - G.degree i := by convert G.degree_compl i
    have := G.minDegree_le_degree i
    omega

/-- The condition (1.1) in terms of `k = n - 1 - d` and `D = n - 1 - δ(G)`. -/
theorem condition_iff {d : ℕ} (hd : d < Fintype.card V)
    (h1 : ((Fintype.card V : ℝ) + d) / 2 - 1 ≤ G.minDegree)
    (h2 : 2 * (d : ℝ) - d * (d + 1) / Fintype.card V ≤ G.minDegree) :
    ∃ k D : ℕ, Fintype.card V = d + 1 + k ∧ Fintype.card V = G.minDegree + 1 + D ∧
      2 * D ≤ k + 1 ∧ Fintype.card V * D ≤ k * (k + 1) := by
  have hn0 : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.1 hn0
  have h3 : G.minDegree < Fintype.card V := G.minDegree_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = d + 1 + k := ⟨Fintype.card V - 1 - d, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D, Fintype.card V = G.minDegree + 1 + D :=
    ⟨Fintype.card V - 1 - G.minDegree, by omega⟩
  refine ⟨k, D, hk, hD, ?_, ?_⟩
  · have h4 : ((Fintype.card V + d : ℕ) : ℝ) ≤ (2 * G.minDegree + 2 : ℕ) := by push_cast; linarith
    have := Nat.cast_le.1 h4
    omega
  · have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn0
    have hk' : (Fintype.card V : ℝ) = d + 1 + k := by exact_mod_cast hk
    have hD' : (Fintype.card V : ℝ) = G.minDegree + 1 + D := by exact_mod_cast hD
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn] at h2
    have h5 : (Fintype.card V : ℝ) * D ≤ k * (k + 1) := by
      have e1 : (D : ℝ) = Fintype.card V - 1 - G.minDegree := by linarith
      have e2 : (k : ℝ) = Fintype.card V - 1 - d := by linarith
      rw [e1, e2]; linarith
    exact_mod_cast h5

/-- **Corollary 3.**  Let `n > d ≥ 1` and let `G` be a graph on `n` vertices with
`δ(G) ≥ max {(n + d) / 2 - 1, 2 d - d (d + 1) / n}`.  Then `G` is generically `d`-rigid if `n + d`
is odd, or `d < 7 n / 16`, or `d ≥ (n - 1) / 2`, or `δ(G) ≥ n - 5`, or
`δ(G) ≥ (n + d - 1) / 2`. -/
theorem isRigid_of_minDegree {d : ℕ} (hd1 : 1 ≤ d) (hd : d < Fintype.card V)
    (h1 : max (((Fintype.card V : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - d * (d + 1) / Fintype.card V) ≤
      G.minDegree)
    (h : Odd (Fintype.card V + d) ∨ (d : ℝ) < 7 / 16 * Fintype.card V ∨
      ((Fintype.card V : ℝ) - 1) / 2 ≤ d ∨ (Fintype.card V : ℝ) - 5 ≤ G.minDegree ∨
      ((Fintype.card V : ℝ) + d - 1) / 2 ≤ G.minDegree) : IsRigid d G := by
  classical
  obtain ⟨k, D, hk, hD, h2, h3⟩ := condition_iff G hd ((le_max_left _ _).trans h1)
    ((le_max_right _ _).trans h1)
  have hΔ : Gᶜ.maxDegree ≤ D := (maxDegree_compl_le G).trans (by omega)
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · -- the complete graph
    have h4 : G = ⊤ := by
      rw [← compl_eq_bot, SimpleGraph.eq_bot_iff_forall_not_adj]
      intro u v huv
      have h5 : 0 < Gᶜ.degree u := (Gᶜ.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩
      have := Gᶜ.degree_le_maxDegree u
      omega
    rw [h4]; exact isRigid_top d
  have hk1 : 1 ≤ k := by omega
  have key : IsRigid (Fintype.card V - 1 - k) Gᶜᶜ := by
    refine complement_rigid Gᶜ hk1 (by omega) h0 hΔ ?_
    by_cases h4 : 2 * D ≤ k
    · exact Or.inl ⟨h4, h3⟩
    · have h5 : 2 * D = k + 1 := by omega
      have h6 : Fintype.card V ≤ 2 * k := by
        have : Fintype.card V * D ≤ (2 * k) * D := by rw [mul_right_comm, h5]; nlinarith
        exact Nat.le_of_mul_le_mul_right this h0
      refine Or.inr (Or.inr ⟨h5, h6, ?_⟩)
      rcases h with h | h | h | h | h
      · obtain ⟨r, hr⟩ := h; omega
      · left
        have h7 : ((16 * d : ℕ) : ℝ) < (7 * Fintype.card V : ℕ) := by push_cast; linarith
        have := Nat.cast_lt.1 h7
        omega
      · exfalso
        have h7 : ((Fintype.card V : ℕ) : ℝ) ≤ (2 * d + 1 : ℕ) := by push_cast; linarith
        have := Nat.cast_le.1 h7
        omega
      · right
        have h7 : ((Fintype.card V : ℕ) : ℝ) ≤ (G.minDegree + 5 : ℕ) := by push_cast; linarith
        have := Nat.cast_le.1 h7
        omega
      · exfalso
        have h7 : ((Fintype.card V + d : ℕ) : ℝ) ≤ (2 * G.minDegree + 1 : ℕ) := by
          push_cast; linarith
        have := Nat.cast_le.1 h7
        omega
  rwa [compl_compl, show Fintype.card V - 1 - k = d by omega] at key

/-- The only case (1.2) of the condition (1.1) that Corollary 3 leaves open. -/
theorem remaining_case {d : ℕ} (hd1 : 1 ≤ d) (hd : d < Fintype.card V)
    (h1 : max (((Fintype.card V : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - d * (d + 1) / Fintype.card V) ≤
      G.minDegree) (h : ¬ IsRigid d G) :
    Even (Fintype.card V + d) ∧ 7 / 16 * (Fintype.card V : ℝ) ≤ d ∧
      (d : ℝ) ≤ Fintype.card V / 2 - 1 ∧ (G.minDegree : ℝ) = (Fintype.card V + d) / 2 - 1 ∧
      (G.minDegree : ℝ) ≤ Fintype.card V - 6 := by
  have h2 := mt (isRigid_of_minDegree G hd1 hd h1) h
  simp only [not_or, not_lt, not_le, Nat.not_odd_iff_even] at h2
  obtain ⟨a1, a2, a3, a4, a5⟩ := h2
  obtain ⟨r, hr⟩ := a1
  have h3 := (le_max_left _ _).trans h1
  have b1 : ((2 * d + 1 : ℕ) : ℝ) < Fintype.card V := by push_cast; linarith
  have b2 : ((G.minDegree + 5 : ℕ) : ℝ) < Fintype.card V := by push_cast; linarith
  have b3 : ((2 * G.minDegree + 1 : ℕ) : ℝ) < (Fintype.card V + d : ℕ) := by push_cast; linarith
  have b4 : ((Fintype.card V + d : ℕ) : ℝ) ≤ (2 * G.minDegree + 2 : ℕ) := by push_cast; linarith
  have c1 := Nat.cast_lt.1 b1
  have c2 := Nat.cast_lt.1 b2
  have c3 := Nat.cast_lt.1 b3
  have c4 := Nat.cast_le.1 b4
  have d1 : ((2 * d + 2 : ℕ) : ℝ) ≤ Fintype.card V := Nat.cast_le.2 (by omega)
  have d2 : ((G.minDegree + 6 : ℕ) : ℝ) ≤ Fintype.card V := Nat.cast_le.2 (by omega)
  have d3 : ((2 * G.minDegree + 2 : ℕ) : ℝ) = (Fintype.card V + d : ℕ) :=
    congrArg Nat.cast (by omega)
  push_cast at d1 d2 d3
  exact ⟨⟨r, hr⟩, a2, by linarith, by linarith, by linarith⟩

/-- The smallest case that stays open is `n = 18`, `d = 8`, `δ(G) = 12`. -/
theorem smallest_remaining_case {d : ℕ} (hd1 : 1 ≤ d) (hd : d < Fintype.card V)
    (h1 : max (((Fintype.card V : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - d * (d + 1) / Fintype.card V) ≤
      G.minDegree) (h : ¬ IsRigid d G) :
    18 ≤ Fintype.card V ∧ (Fintype.card V = 18 → d = 8 ∧ G.minDegree = 12) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := remaining_case G hd1 hd h1 h
  have b1 : ((7 * Fintype.card V : ℕ) : ℝ) ≤ (16 * d : ℕ) := by push_cast; linarith
  have b2 : ((2 * d + 2 : ℕ) : ℝ) ≤ Fintype.card V := by push_cast; linarith
  have b3 : ((2 * G.minDegree + 2 : ℕ) : ℝ) = (Fintype.card V + d : ℕ) := by push_cast; linarith
  have b4 : ((G.minDegree + 6 : ℕ) : ℝ) ≤ Fintype.card V := by push_cast; linarith
  have c1 := Nat.cast_le.1 b1
  have c2 := Nat.cast_le.1 b2
  have c3 := Nat.cast_injective b3
  have c4 := Nat.cast_le.1 b4
  omega

end MinDegree

/-- What the dimension bound gives in the smallest open case, where `k = 9` and `D = 5`:
`dim X_ρ ≤ c(ρ)` for all `ρ` except 6, 8, 10 and 12, and `dim X_ρ ≤ c(ρ) + 1` for these four. -/
theorem dimVar_smallest_case (F : SimpleGraph V) [DecidableRel F.Adj]
    (hn : Fintype.card V = 18) (hD : F.maxDegree ≤ 5) {ρ : ℕ} (hX : (Xset F ρ).Nonempty) :
    ∃ t : ℕ, dimVar (Xset F ρ) = t ∧
      t ≤ cod 9 ρ + if ρ ∈ ({6, 8, 10, 12} : Finset ℕ) then 1 else 0 := by
  obtain ⟨t, h1, h2⟩ := dimVar_Xset_le F (fun i => (F.degree_le_maxDegree i).trans hD) hX
  refine ⟨t, h1, ?_⟩
  have h3 : ρ ≤ 18 := by
    obtain ⟨w, hw⟩ := hX
    rw [← hw.2, ← hn]; exact rank_le_card_height _
  rw [hn] at h2
  have h4 : ((36 * t + 5 * ρ ^ 2 : ℕ) : ℝ) ≤ (180 * ρ : ℕ) := by push_cast at h2 ⊢; linarith
  have h5 := Nat.cast_le.1 h4
  have key : ∀ ρ ≤ 18, 180 * ρ < 36 * (cod 9 ρ + (if ρ ∈ ({6, 8, 10, 12} : Finset ℕ) then 1 else 0)
      + 1) + 5 * ρ ^ 2 := by decide
  have h6 := key ρ h3
  omega

/-! ## Corollaries 4 and 5 -/

section Sharp

variable (F : SimpleGraph V) [DecidableRel F.Adj]

/-- **Corollary 4.**  The complement of a `D`-regular graph on `n` vertices, `D ≥ 1`, is
Maxwell-sharp if `n ≥ 4 D - 1`, or if `n = 4 D - 2` and `D ≤ 4`. -/
theorem maxwellSharp_of_regular {D : ℕ} (hD1 : 1 ≤ D) (hD : F.IsRegularOfDegree D)
    (h : 4 * D - 1 ≤ Fintype.card V ∨ (Fintype.card V = 4 * D - 2 ∧ D ≤ 4)) :
    MaxwellSharp Fᶜ := by
  have he : 2 * #F.edgeFinset = Fintype.card V * D := by
    rw [← F.sum_degrees_eq_twice_card_edges, sum_congr rfl fun i _ => hD i, sum_const, card_univ,
      smul_eq_mul]
  have hΔ : F.maxDegree ≤ D := F.maxDegree_le_of_forall_degree_le _ fun i => (hD i).le
  have hn : 0 < Fintype.card V := by omega
  have h1 : 0 < Fintype.card V * D := Nat.mul_pos hn hD1
  obtain ⟨k, hk1, hkn, hk2, hk3⟩ := exists_least F (by omega)
  refine sharp_of_rigid F hk1 hkn hk2 ?_
  by_cases h2 : k + 2 ≤ Fintype.card V
  swap
  · rw [show Fintype.card V - 1 - k = 0 by omega]; exact isRigid_zero _
  rw [he] at hk2 hk3
  refine complement_rigid F hk1 h2 hD1 hΔ ?_
  have h3 : 2 * D - 1 ≤ k := by
    by_contra h4
    have : k * (k + 1) ≤ (2 * D - 2) * (2 * D - 1) := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le' hD1
    have h5 : 4 * E + 2 ≤ Fintype.card V := by omega
    have h6 := Nat.mul_le_mul_right (E + 1) h5
    rw [show 2 * (E + 1) - 2 = 2 * E by omega, show 2 * (E + 1) - 1 = 2 * E + 1 by omega] at this
    nlinarith
  by_cases h4 : 2 * D ≤ k
  · exact Or.inl ⟨h4, hk3⟩
  · have h5 : 2 * D = k + 1 := by omega
    have h6 : Fintype.card V ≤ 2 * k := by
      have : Fintype.card V * D ≤ (2 * k) * D := by rw [mul_right_comm, h5]; nlinarith
      exact Nat.le_of_mul_le_mul_right this hD1
    exact Or.inr (Or.inr ⟨h5, h6, Or.inr (by omega)⟩)

/-- For `D`-regular graphs with `n ≥ 4 D - 1` the bound of Corollary 2 is an equality. -/
theorem rig_compl_regular {D : ℕ} (hD1 : 1 ≤ D) (hD : F.IsRegularOfDegree D)
    (h : 4 * D - 1 ≤ Fintype.card V) : (rig Fᶜ : ℤ) = (Fintype.card V : ℤ) - 1 -
      max (2 * (D : ℤ)) ⌈√((Fintype.card V : ℝ) * D + 1 / 4) - 1 / 2⌉ := by
  refine le_antisymm ?_
    (rig_compl_ge F hD1 (F.maxDegree_le_of_forall_degree_le _ fun i => (hD i).le))
  have he : 2 * #F.edgeFinset = Fintype.card V * D := by
    rw [← F.sum_degrees_eq_twice_card_edges, sum_congr rfl fun i _ => hD i, sum_const, card_univ,
      smul_eq_mul]
  obtain ⟨h1, h2⟩ := rig_mem Fᶜ
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = rig Fᶜ + 1 + k :=
    ⟨Fintype.card V - 1 - rig Fᶜ, by omega⟩
  have h3 := (maxwell_compl_iff F hk).1 (maxwell_count h1 h2)
  rw [he] at h3
  have h4 : 2 * D ≤ k := by
    by_contra h4
    have h5 : k * (k + 1) ≤ (2 * D - 1) * (2 * D) := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le' hD1
    have h6 := Nat.mul_le_mul_right (E + 1) (show 4 * E + 3 ≤ Fintype.card V by omega)
    rw [show 2 * (E + 1) - 1 = 2 * E + 1 by omega] at h5
    nlinarith
  have h5 : ⌈√((Fintype.card V : ℝ) * D + 1 / 4) - 1 / 2⌉ ≤ k := by
    rw [Int.ceil_le, sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h6 : ((Fintype.card V * D : ℕ) : ℝ) ≤ (k * (k + 1) : ℕ) := Nat.cast_le.2 h3
    push_cast at h6 ⊢
    nlinarith
  have h6 := max_le (show 2 * (D : ℤ) ≤ k by omega) h5
  omega

/-- **Corollary 5.**  If `F` has maximum degree at most `D` and more than `(2 D - 1) (4 D - 1)`
edges, then its complement is Maxwell-sharp. -/
theorem maxwellSharp_of_card_edges {D : ℕ} (hD : F.maxDegree ≤ D)
    (h : (2 * (D : ℤ) - 1) * (4 * D - 1) < #F.edgeFinset) : MaxwellSharp Fᶜ := by
  have he := two_mul_card_edges_le F hD
  have hD1 : 1 ≤ D := by
    by_contra h0
    obtain rfl : D = 0 := by omega
    norm_num at h; omega
  obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le' hD1
  have h' : (2 * E + 1) * (4 * E + 3) < #F.edgeFinset := by
    zify; push_cast at h; nlinarith
  obtain ⟨k, hk1, hkn, hk2, hk3⟩ := exists_least F (by omega)
  refine sharp_of_rigid F hk1 hkn hk2 ?_
  by_cases h2 : k + 2 ≤ Fintype.card V
  swap
  · rw [show Fintype.card V - 1 - k = 0 by omega]; exact isRigid_zero _
  refine complement_rigid F hk1 h2 hD1 hD (Or.inr (Or.inl ⟨?_, hk3⟩))
  by_contra h4
  have : k * (k + 1) ≤ (4 * E + 2) * (4 * E + 3) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end Sharp

/-- A graph is generically `d`-rigid in every dimension up to its rigidity dimension. -/
theorem isRigid_iff_le_rig (G : SimpleGraph V) {d : ℕ} (hd : d ≤ Fintype.card V - 1) :
    IsRigid d G ↔ d ≤ rig G :=
  ⟨le_rig hd, fun h => RandomGraphRigidity.isRigid_mono_dim h (rig_mem G).2⟩

/-- The complete graph has rigidity dimension `n - 1`. -/
theorem rig_top : rig (⊤ : SimpleGraph V) = Fintype.card V - 1 :=
  le_antisymm (rig_mem _).1 (le_rig le_rfl (isRigid_top _))

theorem maxwellSharp_top : MaxwellSharp (⊤ : SimpleGraph V) :=
  le_antisymm (rig_le_maxwell _) ((maxwell_mem _).1.trans_eq rig_top.symm)

/-- **Conjecture 1.3** of Haslegrave, Michaeli and Nixon in its original form, except for the
degree `(3 n - 6) / 4` with `n ≥ 18`: a `k`-regular graph on `n` vertices with `k ≥ (3 n - 6) / 4`
is Maxwell-sharp if `k > (3 n - 6) / 4` or `n ≤ 17`. -/
theorem maxwellSharp_of_regular_dense (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsRegularOfDegree k) (h : (3 * (Fintype.card V : ℝ) - 6) / 4 ≤ k)
    (h' : (3 * (Fintype.card V : ℝ) - 6) / 4 < k ∨ Fintype.card V ≤ 17) : MaxwellSharp G := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · rw [Subsingleton.elim G ⊤]; exact maxwellSharp_top
  have hk : k < Fintype.card V := hG v ▸ G.degree_lt_card_verts v
  obtain ⟨D, hD⟩ : ∃ D, Fintype.card V = k + 1 + D := ⟨Fintype.card V - 1 - k, by omega⟩
  have hF : Gᶜ.IsRegularOfDegree D := fun i => by
    have h1 : Gᶜ.degree i = Fintype.card V - 1 - G.degree i := by convert G.degree_compl i
    rw [h1, hG i]; omega
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · have h4 : G = ⊤ := by
      rw [← compl_eq_bot, SimpleGraph.eq_bot_iff_forall_not_adj]
      intro u v huv
      have h5 : 0 < Gᶜ.degree u := (Gᶜ.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩
      rw [hF u] at h5
      omega
    rw [h4]; exact maxwellSharp_top
  rw [← compl_compl G]
  refine maxwellSharp_of_regular Gᶜ h0 hF ?_
  have h1 : ((3 * Fintype.card V : ℕ) : ℝ) ≤ (4 * k + 6 : ℕ) := by push_cast; linarith
  have h2 := Nat.cast_le.1 h1
  rcases h' with h3 | h3
  · have h4 : ((3 * Fintype.card V : ℕ) : ℝ) < (4 * k + 6 : ℕ) := by push_cast; linarith
    have := Nat.cast_lt.1 h4
    left; omega
  · by_cases h4 : 4 * D - 1 ≤ Fintype.card V
    · exact Or.inl h4
    · right; omega

/-- A Maxwell-sharp graph is generically `d`-rigid in every dimension `d` that the edge count
allows. -/
theorem MaxwellSharp.isRigid {G : SimpleGraph V} (hG : MaxwellSharp G) {d : ℕ}
    (hd : d ≤ Fintype.card V - 1)
    (h : (d : ℤ) * Fintype.card V - (d + 1).choose 2 ≤ (G.edgeSet.ncard : ℤ)) : IsRigid d G :=
  (isRigid_iff_le_rig G hd).2 ((le_maxwell hd h).trans_eq hG.symm)

/-- The example after Theorem 1.4 of Haslegrave, Michaeli and Nixon: the complement of `K_{3,3}` is
not Maxwell-sharp.  Here `D = 3` and `n = 6`, so Corollary 4 needs a lower bound for `n`. -/
theorem not_maxwellSharp_compl_bip : ¬ MaxwellSharp (bip 1 3)ᶜ := by
  intro h
  have hc : Fintype.card (Vert 1 3) = 6 := by decide
  have he : #(bip 1 3).edgeFinset = 9 := by
    have h1 := (bip 1 3).sum_degrees_eq_twice_card_edges
    simp only [bip_degree, sum_const, card_univ, hc, smul_eq_mul] at h1
    omega
  have h1 : IsRigid 1 (bip 1 3)ᶜ := h.isRigid (by omega)
    ((maxwell_compl_iff (bip 1 3) (k := 4) (by omega)).2 (by omega))
  obtain ⟨p, hp⟩ := CodegreeRigidity.exists_isGen 1 (Vert 1 3)
  have h2 := h1 p hp (fun x _ => if x.2.isLeft then 1 else 0) (fun x y hxy => by
    have h3 : x.2.isLeft = y.2.isLeft := by
      by_contra h3
      exact ((SimpleGraph.compl_adj _ _ _).1 hxy).2 ⟨Subsingleton.elim _ _, h3⟩
    simp [dotProduct, h3]) (0, .inl 0) (0, .inr 0)
  have h3 : p (0, .inl 0) 0 = p (0, .inr 0) 0 := by simpa [dotProduct, sub_eq_zero] using h2
  have h4 := hp.injective (a₁ := ((0, .inl 0), 0)) (a₂ := ((0, .inr 0), 0)) h3
  simp at h4

/-- The space `ℂ^σ` has dimension `#σ`. -/
theorem dimVar_univ {σ : Type*} [Fintype σ] : dimVar (Set.univ : Set (σ → ℂ)) = Fintype.card σ := by
  have h : MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (σ → ℂ)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun p hp => MvPolynomial.funext fun x => ?_
    have := hp x trivial
    rw [map_zero, ← this, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
    simp
  rw [dimVar, h, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, zero_add]

end BoundedDegreeComplementRigidity
