import Conjectures.Erdos813LocalTriangle.Degree
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Erdős problem 813: local triangles and large cliques

Written results: `results/erdos-813-local-triangle/WEIGHTED.md` and `TWO-THRESHOLDS.md`.

* `average_degree_le`: a nonempty finite graph with no four-clique and no Moser spindle has average
  degree at most `C * α(G) ^ (11/8)`, for an absolute constant `C`.
* `average_degree_le_two_thresholds`: the earlier bound with exponent `18/13`. It is deduced from
  the stronger bound, not from the separate argument in `TWO-THRESHOLDS.md`.
* `clique_lower_bound`: if every seven vertices of an `n`-vertex graph contain a triangle, then the
  graph has a clique of order at least `c * n ^ (8/19)`, for an absolute constant `c > 0`.
* `h_lower_bound`, `h_lower_bound_two_thresholds`: the same for the extremal function `h n`, with
  the exponents `8/19` and `13/31`.

No published theorem is assumed.
-/

open Finset

namespace Erdos813LocalTriangle

universe u

/-! ### Statements -/

/-- The edges of the Moser spindle. The vertex `0` is the shared tip, `12` and `45` are the cores of
the two diamonds, and `3`, `6` are the remaining tips. -/
def spindleEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (1, 2), (3, 1), (3, 2), (0, 4), (0, 5), (4, 5), (6, 4), (6, 5), (3, 6)]

/-- The Moser spindle, called `H_7` in the written proof. -/
def moserSpindle : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ spindleEdges

instance : DecidableRel moserSpindle.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ spindleEdges ∨ (b, a) ∈ spindleEdges)))

/-- The average degree of a finite graph. -/
noncomputable def averageDegree {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V

/-- Every seven vertices contain a triangle. -/
def SevenTriangle {V : Type u} (Γ : SimpleGraph V) : Prop :=
  ∀ S : Finset V, #S = 7 → ∃ T ⊆ S, Γ.IsNClique 3 T

/-- The minimum clique number of an `n`-vertex graph in which every seven vertices contain a
triangle. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k | ∃ Γ : SimpleGraph (Fin n), SevenTriangle Γ ∧ Γ.cliqueNum = k}

/-! ### Graphs without a four-clique or a spindle -/

theorem moserSpindle_card_edges : #moserSpindle.edgeFinset = 11 := by decide +kernel

/-- The Moser spindle has no independent triple. -/
theorem moserSpindle_no_triple : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
    moserSpindle.Adj a b ∨ moserSpindle.Adj a c ∨ moserSpindle.Adj b c := by decide +kernel

variable {V : Type u} [Fintype V]

omit [Fintype V] in
theorem ind_iff (G : SimpleGraph V) (S : Finset V) : Ind G S ↔ G.IsIndepSet (S : Set V) := by
  constructor
  · intro h x hx y hy _
    exact h x hx y hy
  · intro h x hx y hy hxy
    exact h hx hy hxy.ne hxy

theorem ind_card_le (G : SimpleGraph V) (S : Finset V) (hS : Ind G S) : #S ≤ G.indepNum :=
  SimpleGraph.IsIndepSet.card_le_indepNum ((ind_iff G S).1 hS)

/-- The two forbidden subgraphs in the labelled form used in the proof. -/
theorem good_of_free (G : SimpleGraph V) (h4 : G.CliqueFree 4) (hs : moserSpindle.Free G) :
    Good G G.indepNum := by
  classical
  have four : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d →
      False := fun a b c d h1 h2 h3 h5 h6 h7 =>
    h4 (insert a {b, c, d}) ((SimpleGraph.is3Clique_iff.2 ⟨b, c, d, h5, h6, h7, rfl⟩).insert
      fun t ht => by
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption)
  refine ⟨four, ?_, fun S hS => ind_card_le G S hS⟩
  intro v z z' u w u' w' huw hvu hvw hzu hzw huw' hvu' hvw' hzu' hzw' hzz hz hz' n1 n2 n3 n4
  have hvz : ¬ G.Adj v z := fun h => four u w v z huw hvu.symm hzu.symm hvw.symm hzw.symm h
  have hvz' : ¬ G.Adj v z' := fun h => four u' w' v z' huw' hvu'.symm hzu'.symm hvw'.symm hzw'.symm h
  have m1 : z ≠ u' := fun e => hvz (e ▸ hvu')
  have m2 : z ≠ w' := fun e => hvz (e ▸ hvw')
  have m3 : z' ≠ u := fun e => hvz' (e ▸ hvu)
  have m4 : z' ≠ w := fun e => hvz' (e ▸ hvw)
  let f : Fin 7 → V := ![v, u, w, z, u', w', z']
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         simp only [f] at hij
         first
           | exact hz hij | exact hz hij.symm | exact hz' hij | exact hz' hij.symm
           | exact n1 hij | exact n1 hij.symm | exact n2 hij | exact n2 hij.symm
           | exact n3 hij | exact n3 hij.symm | exact n4 hij | exact n4 hij.symm
           | exact m1 hij | exact m1 hij.symm | exact m2 hij | exact m2 hij.symm
           | exact m3 hij | exact m3 hij.symm | exact m4 hij | exact m4 hij.symm
           | exact huw.ne hij | exact huw.ne hij.symm | exact hvu.ne hij | exact hvu.ne hij.symm
           | exact hvw.ne hij | exact hvw.ne hij.symm | exact hzu.ne hij | exact hzu.ne hij.symm
           | exact hzw.ne hij | exact hzw.ne hij.symm | exact huw'.ne hij | exact huw'.ne hij.symm
           | exact hvu'.ne hij | exact hvu'.ne hij.symm | exact hvw'.ne hij
           | exact hvw'.ne hij.symm | exact hzu'.ne hij | exact hzu'.ne hij.symm
           | exact hzw'.ne hij | exact hzw'.ne hij.symm | exact hzz.ne hij | exact hzz.ne hij.symm)
  have hedge : ∀ e ∈ spindleEdges, G.Adj (f e.1) (f e.2) := by
    simp only [spindleEdges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨hvu, hvw, huw, hzu, hzw, hvu', hvw', huw', hzu', hzw', hzz⟩
  refine hs ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rcases hab.2 with h | h
  · exact hedge _ h
  · exact (hedge _ h).symm

/-- The sum of the degrees, over the neighborhoods used in the proof. -/
theorem sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, (G.degree v : ℝ) = ((∑ v, #(nb G v) : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext; simp

theorem one_le_indepNum (G : SimpleGraph V) [Nonempty V] : 1 ≤ G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using ind_card_le G {v} (by simp [Ind])

/-- **Degree bound** of `WEIGHTED.md`. -/
theorem average_degree_le : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 4 → moserSpindle.Free G →
      averageDegree G ≤ C * (G.indepNum : ℝ) ^ (11 / 8 : ℝ) := by
  have hC : 0 < degreeConst := by unfold degreeConst threshold; positivity
  refine ⟨degreeConst + 257, by positivity, ?_⟩
  intro V _ _ G _ h4 hs
  have hg := good_of_free G h4 hs
  set A := G.indepNum with hAdef
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast one_le_indepNum G
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hp0 : 0 ≤ (A : ℝ) ^ (11 / 8 : ℝ) := by positivity
  rw [averageDegree, div_le_iff₀ hN0, sum_degree]
  rcases le_or_gt 256 A with hA | hA
  · set q := (A : ℝ) ^ (1 / 8 : ℝ) with hq
    have e1 : (A : ℝ) = q ^ 8 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have e2 : q ^ 11 = (A : ℝ) ^ (11 / 8 : ℝ) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hq2 : 2 ≤ q := by
      refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
      rw [← e1]; norm_num; exact_mod_cast hA
    have := hg.degree_sum hq2 e1 rfl hN0
    rw [e2] at this
    have : 0 ≤ (A : ℝ) ^ (11 / 8 : ℝ) * Fintype.card V := by positivity
    linarith
  · have h1 : ∑ v, #(nb G v) ≤ Fintype.card V * (A * (A + 1)) := by
      rw [← card_univ, ← smul_eq_mul (#univ), ← sum_const]
      exact sum_le_sum fun v _ => hg.card_nb v
    have h2 : ((∑ v, #(nb G v) : ℕ) : ℝ) ≤ Fintype.card V * ((A : ℝ) * (A + 1)) := by
      exact_mod_cast h1
    have h3 : (A : ℝ) + 1 ≤ 257 := by
      have : (A : ℝ) ≤ 256 := by exact_mod_cast hA.le
      linarith
    have h4 : (A : ℝ) ≤ (A : ℝ) ^ (11 / 8 : ℝ) := Real.self_le_rpow_of_one_le hA1 (by norm_num)
    calc _ ≤ _ := h2
      _ ≤ Fintype.card V * ((A : ℝ) ^ (11 / 8 : ℝ) * 257) := by gcongr
      _ = (0 + 257) * (A : ℝ) ^ (11 / 8 : ℝ) * Fintype.card V := by ring
      _ ≤ _ := by gcongr

/-- The degree bound of `TWO-THRESHOLDS.md`, deduced from the stronger one. -/
theorem average_degree_le_two_thresholds : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 4 → moserSpindle.Free G →
      averageDegree G ≤ C * (G.indepNum : ℝ) ^ (18 / 13 : ℝ) := by
  obtain ⟨C, hC, h⟩ := average_degree_le.{u}
  refine ⟨C, hC, fun V _ _ G _ h4 hs => (h V G h4 hs).trans ?_⟩
  have hA1 : (1 : ℝ) ≤ G.indepNum := by exact_mod_cast one_le_indepNum G
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)) hC.le

/-- The independence number in terms of the average degree, `n ≤ α(G) (1 + d(G))`. -/
theorem card_le_indepNum_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) ≤ G.indepNum * (1 + averageDegree G) := by
  classical
  rcases isEmpty_or_nonempty V with he | he
  · simp [averageDegree]
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := turan G univ G.indepNum fun T _ hT => ind_card_le G T hT
  simp only [inter_univ, card_univ] at h1
  have h2 : (Fintype.card V : ℝ) ^ 2 ≤
      G.indepNum * (Fintype.card V + ((∑ v, #(nb G v) : ℕ) : ℝ)) := by exact_mod_cast h1
  rw [averageDegree, sum_degree]
  refine le_of_mul_le_mul_right ?_ hN0
  calc (Fintype.card V : ℝ) * Fintype.card V = (Fintype.card V : ℝ) ^ 2 := by ring
    _ ≤ _ := h2
    _ = _ := by field_simp

/-! ### The seven-vertex condition -/

omit [Fintype V] in
/-- The seven-vertex condition excludes the spindle from the complement. -/
theorem SevenTriangle.compl_free {Γ : SimpleGraph V} (h : SevenTriangle Γ) :
    moserSpindle.Free Γᶜ := by
  classical
  rintro ⟨f⟩
  obtain ⟨T, hT, hc⟩ := h (univ.map ⟨f, f.injective⟩) (by simp)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.1 hc
  have hm : ∀ t ∈ ({x, y, z} : Finset V), ∃ i, f i = t := fun t ht => by simpa using hT ht
  obtain ⟨a, rfl⟩ := hm x (by simp)
  obtain ⟨b, rfl⟩ := hm y (by simp)
  obtain ⟨c, rfl⟩ := hm z (by simp)
  have hn : ∀ i j, Γ.Adj (f i) (f j) → ¬ moserSpindle.Adj i j := fun i j h1 h2 =>
    ((SimpleGraph.compl_adj _ _ _).1 (f.toHom.map_adj h2)).2 h1
  rcases moserSpindle_no_triple a b c (fun e => hxy.ne (e ▸ rfl)) (fun e => hxz.ne (e ▸ rfl))
    (fun e => hyz.ne (e ▸ rfl)) with e | e | e
  · exact hn _ _ hxy e
  · exact hn _ _ hxz e
  · exact hn _ _ hyz e

/-- If the complement has a four-clique then the order is at most quadratic in the clique number. -/
theorem SevenTriangle.card_le_of_four {Γ : SimpleGraph V} (h : SevenTriangle Γ)
    (h4 : ¬ Γᶜ.CliqueFree 4) : Fintype.card V ≤ 4 + Γ.cliqueNum * (Γ.cliqueNum + 1) := by
  classical
  simp only [SimpleGraph.CliqueFree, not_forall, not_not] at h4
  obtain ⟨K, hK⟩ := h4
  have hfree : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ∀ z ∈ Kᶜ, Γᶜ.Adj x y → Γᶜ.Adj x z → Γᶜ.Adj y z → False := by
    intro x hx y hy z hz hxy hxz hyz
    have hT : Γᶜ.IsNClique 3 {x, y, z} := SimpleGraph.is3Clique_iff.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have hdis : Disjoint K {x, y, z} := by
      rw [disjoint_right]
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_compl.1 hx
      · exact mem_compl.1 hy
      · exact mem_compl.1 hz
    obtain ⟨S, hS, hSc⟩ := h (K ∪ {x, y, z}) (by
      rw [card_union_of_disjoint hdis, hK.card_eq, hT.card_eq])
    have hone : ∀ Q : Finset V, Γᶜ.IsClique (Q : Set V) → #(S ∩ Q) ≤ 1 := by
      intro Q hQ
      refine card_le_one.2 fun a ha b hb => ?_
      by_contra hab
      obtain ⟨a1, a2⟩ := mem_inter.1 ha
      obtain ⟨b1, b2⟩ := mem_inter.1 hb
      exact ((SimpleGraph.compl_adj _ _ _).1 (hQ a2 b2 hab)).2 (hSc.isClique a1 b1 hab)
    have h1 : #S ≤ #(S ∩ K) + #(S ∩ {x, y, z}) := by
      refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
      rw [← inter_union_distrib_left]
      exact mem_inter.2 ⟨ht, hS ht⟩
    have h2 := hone K hK.isClique
    have h3 := hone _ hT.isClique
    have h5 := hSc.card_eq
    omega
  obtain ⟨J, -, hJ, hc⟩ := exists_ind_of_triangleFree Γᶜ Kᶜ hfree
  have hJA : #J ≤ Γ.cliqueNum := by
    rw [← SimpleGraph.indepNum_compl]; exact ind_card_le _ J hJ
  have hcard : Fintype.card V = #Kᶜ + 4 := by
    rw [← hK.card_eq, card_compl]
    have := card_le_univ K
    omega
  have : #J * (#J + 1) ≤ Γ.cliqueNum * (Γ.cliqueNum + 1) := by gcongr
  omega

/-- The order is at most a constant times `ω ^ (19/8)`. -/
theorem card_le_cliqueNum_rpow : ∃ K : ℝ, 1 ≤ K ∧ ∀ (V : Type u) [Fintype V] [Nonempty V]
    (Γ : SimpleGraph V), SevenTriangle Γ →
      (Fintype.card V : ℝ) ≤ K * (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ) := by
  classical
  obtain ⟨C, hC, hdeg⟩ := average_degree_le.{u}
  refine ⟨6 + C, by linarith, fun V _ _ Γ h => ?_⟩
  have hA1 : (1 : ℝ) ≤ Γ.cliqueNum := by
    rw [← SimpleGraph.indepNum_compl]; exact_mod_cast one_le_indepNum Γᶜ
  have hp : 0 ≤ (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ) := by positivity
  by_cases h4 : Γᶜ.CliqueFree 4
  · have h1 := card_le_indepNum_mul Γᶜ
    have h2 := hdeg V Γᶜ h4 h.compl_free
    rw [SimpleGraph.indepNum_compl] at h1 h2
    have e : (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ) =
        Γ.cliqueNum * (Γ.cliqueNum : ℝ) ^ (11 / 8 : ℝ) := by
      rw [← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
    have h3 : (Γ.cliqueNum : ℝ) ≤ (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ) :=
      Real.self_le_rpow_of_one_le hA1 (by norm_num)
    calc (Fintype.card V : ℝ) ≤ _ := h1
      _ ≤ Γ.cliqueNum * (1 + C * (Γ.cliqueNum : ℝ) ^ (11 / 8 : ℝ)) := by gcongr
      _ = Γ.cliqueNum + C * (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ) := by rw [e]; ring
      _ ≤ _ := by linarith
  · have h1 : (Fintype.card V : ℝ) ≤ 4 + Γ.cliqueNum * (Γ.cliqueNum + 1) := by
      exact_mod_cast h.card_le_of_four h4
    have h2 : (Γ.cliqueNum : ℝ) ^ 2 ≤ (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    have h3 : 0 ≤ C * (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ) := by positivity
    nlinarith

/-- **Main theorem.** If every seven vertices of a graph on `n` vertices contain a triangle, then it
has a clique of order at least `c * n ^ (8/19)`. -/
theorem clique_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (Γ : SimpleGraph V),
    (∀ S : Finset V, #S = 7 → ∃ T ⊆ S, Γ.IsNClique 3 T) →
      c * (Fintype.card V : ℝ) ^ (8 / 19 : ℝ) ≤ Γ.cliqueNum := by
  obtain ⟨K, hK, hmain⟩ := card_le_cliqueNum_rpow.{u}
  have hK0 : 0 < K := by linarith
  refine ⟨1 / K, by positivity, fun V _ Γ h => ?_⟩
  rcases isEmpty_or_nonempty V with he | he
  · simp [Real.zero_rpow (show (8 / 19 : ℝ) ≠ 0 by norm_num)]
  rw [one_div, inv_mul_le_iff₀ hK0]
  calc (Fintype.card V : ℝ) ^ (8 / 19 : ℝ)
      ≤ (K * (Γ.cliqueNum : ℝ) ^ (19 / 8 : ℝ)) ^ (8 / 19 : ℝ) := by
        gcongr; exact hmain V Γ h
    _ = K ^ (8 / 19 : ℝ) * Γ.cliqueNum := by
        rw [Real.mul_rpow hK0.le (by positivity), ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ K * Γ.cliqueNum := by
        gcongr
        calc K ^ (8 / 19 : ℝ) ≤ K ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
          _ = K := Real.rpow_one K

/-- The set defining `h n` is nonempty, so `h n` is attained. -/
theorem h_attained (n : ℕ) : ∃ Γ : SimpleGraph (Fin n), SevenTriangle Γ ∧ Γ.cliqueNum = h n := by
  have hne : {k | ∃ Γ : SimpleGraph (Fin n), SevenTriangle Γ ∧ Γ.cliqueNum = k}.Nonempty := by
    refine ⟨_, ⊤, fun S hS => ?_, rfl⟩
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show 3 ≤ #S by omega)
    exact ⟨T, hT, fun x _ y _ hxy => hxy, hc⟩
  exact Nat.sInf_mem hne

/-- The bound `h(n) ≫ n ^ (8/19)`. -/
theorem h_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ^ (8 / 19 : ℝ) ≤ h n := by
  obtain ⟨c, hc, hmain⟩ := clique_lower_bound.{0}
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨Γ, h1, h2⟩ := h_attained n
  simpa [h2] using hmain (Fin n) Γ h1

/-- The bound `h(n) ≫ n ^ (13/31)` of `TWO-THRESHOLDS.md`, deduced from the stronger one. -/
theorem h_lower_bound_two_thresholds :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n : ℝ) ^ (13 / 31 : ℝ) ≤ h n := by
  obtain ⟨c, hc, hmain⟩ := h_lower_bound
  refine ⟨c, hc, fun n => le_trans ?_ (hmain n)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [Real.zero_rpow]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hc.le

/-- The gain of `13/31` over the earlier exponent `23/55`, as stated in `TWO-THRESHOLDS.md`. -/
theorem exponent_gain : (13 / 31 - 23 / 55 : ℚ) = 2 / 1705 := by norm_num

end Erdos813LocalTriangle

namespace Erdos813LocalTriangle

/-- The Moser spindle has an independent pair, so its independence number is exactly two. -/
theorem moserSpindle_indepNum : moserSpindle.indepNum = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := moserSpindle.exists_isNIndepSet_indepNum
    by_contra hlt
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show 3 ≤ #s by rw [hs.card_eq]; omega)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 ht
    have ha := hts (show a ∈ ({a, b, c} : Finset (Fin 7)) by simp)
    have hb := hts (show b ∈ ({a, b, c} : Finset (Fin 7)) by simp)
    have hc := hts (show c ∈ ({a, b, c} : Finset (Fin 7)) by simp)
    rcases moserSpindle_no_triple a b c hab hac hbc with e | e | e
    · exact hs.isIndepSet ha hb hab e
    · exact hs.isIndepSet ha hc hac e
    · exact hs.isIndepSet hb hc hbc e
  · have hi : Ind moserSpindle {0, 3} := by unfold Ind; decide +kernel
    simpa using ind_card_le moserSpindle {0, 3} hi

/-- The bound in asymptotic notation. -/
theorem rpow_isBigO_h :
    (fun n : ℕ => (n : ℝ) ^ (8 / 19 : ℝ)) =O[Filter.atTop] fun n => (h n : ℝ) := by
  obtain ⟨c, hc, hb⟩ := h_lower_bound
  refine Asymptotics.IsBigO.of_bound c⁻¹ (Filter.Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact hb n

end Erdos813LocalTriangle
