import Conjectures.CodegreeRigidity.Dense
import Conjectures.CodegreeRigidity.Global
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sharpness

* Two complete graphs that share `d` vertices show that the dimension in Theorem 1 and the bound
  `d + 1` in Corollary 3 are best possible.
* The complete graph on 14 vertices without a perfect matching has all codegrees at least 10 and is
  not 10-rigid.
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Two complete graphs that share `d` vertices -/

/-- The union of the complete graphs on `A` and `B`. -/
def glue (A B : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (a ∈ A ∧ b ∈ A ∨ a ∈ B ∧ b ∈ B)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem glue_not_isRigid {A B : Finset V} (hAB : A ∪ B = Finset.univ) (hd : (A ∩ B).card = d)
    (hA : d + 2 ≤ A.card) (hB : d + 2 ≤ B.card) : ¬ IsRigid (d + 1) (glue A B) := by
  intro h
  obtain ⟨p, hp⟩ := exists_isGen (d + 1) V
  rw [isRigid_iff_rk _ hp] at h
  have h1 : (glue A B).edgeSet ⊆ clq A ∪ clq B := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact he.2.imp (fun h => mem_clq.2 h) (fun h => mem_clq.2 h)
  have h2 := rk_submod p (clq A) (clq B)
  have h3 : clq A ∩ clq B = clq (A ∩ B) := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp only [Set.mem_inter_iff, mem_clq, Finset.mem_inter]; tauto
  rw [h3, rk_clq hp, rk_clq hp, rk_clq hp, hd] at h2
  have h4 := rk_mono p h1
  have h5 : Fintype.card V + d = A.card + B.card := by
    rw [← Finset.card_univ, ← hAB, ← hd, Finset.card_union_add_card_inter]
  have e1 := R_large (d := d + 1) (n := A.card) (by omega)
  have e2 := R_large (d := d + 1) (n := B.card) (by omega)
  have e3 := R_large (d := d + 1) (n := Fintype.card V) (by omega)
  have e4 := R_small (d := d + 1) (n := d) (by omega)
  have e5 : d * (d - 1) + d = d * d := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.add_sub_cancel]; ring
  nlinarith

theorem reflect_dot {ν : Fin d → ℝ} (hν : ν ⬝ᵥ ν ≠ 0) (x : Fin d → ℝ) :
    (x - (2 * (ν ⬝ᵥ x) / (ν ⬝ᵥ ν)) • ν) ⬝ᵥ (x - (2 * (ν ⬝ᵥ x) / (ν ⬝ᵥ ν)) • ν) = x ⬝ᵥ x := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x ν]
  field_simp
  ring

theorem glue_not_globallyRigid {A B : Finset V} (h1d : 1 ≤ d) (hd : (A ∩ B).card = d) {u w : V}
    (hu' : u ∉ B) (hw : w ∈ B) (hw' : w ∉ A) : ¬ GloballyRigid d (glue A B) := by
  intro h
  obtain ⟨p, hp⟩ := exists_isGen d V
  obtain ⟨o, ho⟩ : (A ∩ B).Nonempty := Finset.card_pos.1 (by omega)
  have huS : u ∉ A ∩ B := fun h => hu' (Finset.mem_inter.1 h).2
  have hwS : w ∉ A ∩ B := fun h => hw' (Finset.mem_inter.1 h).1
  have hou : u ≠ o := fun h => huS (h ▸ ho)
  have how : w ≠ o := fun h => hwS (h ▸ ho)
  -- a normal vector of the hyperplane through the common vertices
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_enum (d := d) (T := insert u (A ∩ B))
    (by rw [Finset.card_insert_of_notMem huS, hd]) (Finset.mem_insert_of_mem ho)
  obtain ⟨i0, hi0⟩ := hx4 u (Finset.mem_insert_self _ _) hou
  have hU := isUnit_diff hp hx1 hx2
  set U := Matrix.of fun i => p (x i) - p o with hUdef
  set ν := U⁻¹ *ᵥ (Pi.single i0 1) with hνdef
  have hUν : U *ᵥ ν = Pi.single i0 1 := by
    rw [hνdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
  have hUi : ∀ i, ν ⬝ᵥ (p (x i) - p o) = (Pi.single i0 1 : Fin d → ℝ) i := by
    intro i; rw [← hUν, dotProduct_comm]; rfl
  have hνu : ν ⬝ᵥ (p u - p o) = 1 := by rw [← hi0, hUi]; simp
  have hνs : ∀ s ∈ A ∩ B, ν ⬝ᵥ (p s - p o) = 0 := by
    intro s hs
    by_cases hso : s = o
    · rw [hso, sub_self, dotProduct_zero]
    · obtain ⟨i, rfl⟩ := hx4 s (Finset.mem_insert_of_mem hs) hso
      rw [hUi, Pi.single_eq_of_ne]
      rintro rfl
      exact huS (hi0 ▸ hs)
  have hν0 : ν ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hνu; exact zero_ne_one hνu
  have hνν : ν ⬝ᵥ ν ≠ 0 := fun h => hν0 (dotProduct_self_eq_zero.1 h)
  have hνw : ν ⬝ᵥ (p w - p o) ≠ 0 := by
    intro h0
    obtain ⟨y, hy1, hy2, hy3, -⟩ := exists_enum (d := d) (T := insert w (A ∩ B))
      (by rw [Finset.card_insert_of_notMem hwS, hd]) (Finset.mem_insert_of_mem ho)
    have hW := isUnit_diff hp hy1 hy2
    apply hν0
    refine Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.1 hW) ?_
    ext i
    change (p (y i) - p o) ⬝ᵥ ν = 0
    rw [dotProduct_comm]
    rcases Finset.mem_insert.1 (hy3 i) with h | h
    · rw [h, h0]
    · exact hνs _ h
  -- reflect the vertices outside `B`
  let ρ : V → Fin d → ℝ := fun z => p z - (2 * (ν ⬝ᵥ (p z - p o)) / (ν ⬝ᵥ ν)) • ν
  let q : Cfg d V := fun z => if z ∈ B then p z else ρ z
  have hqA : ∀ z ∈ A, q z = ρ z := by
    intro z hz
    by_cases hzB : z ∈ B
    · simp only [q, ρ, hzB, ite_true]
      rw [hνs z (Finset.mem_inter.2 ⟨hz, hzB⟩)]
      simp
    · simp [q, hzB]
  have hρ : ∀ a b, (ρ a - ρ b) ⬝ᵥ (ρ a - ρ b) = (p a - p b) ⬝ᵥ (p a - p b) := by
    intro a b
    have : ρ a - ρ b = (p a - p b) - (2 * (ν ⬝ᵥ (p a - p b)) / (ν ⬝ᵥ ν)) • ν := by
      have e1 : ν ⬝ᵥ (p a - p b) = ν ⬝ᵥ (p a - p o) - ν ⬝ᵥ (p b - p o) := by
        rw [← dotProduct_sub]; congr 1; abel
      ext k
      simp only [ρ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1]
      ring
    rw [this, reflect_dot hνν]
  have hq := h p hp q (by
    rintro a b ⟨-, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · rw [sqDist, sqDist, hqA a ha, hqA b hb, hρ]
    · simp [sqDist, q, ha, hb]) u w
  have e1 : q u - q w = (p u - p w) - (2 / (ν ⬝ᵥ ν)) • ν := by
    simp only [q, hu', hw, ite_true, ite_false, ρ, hνu, mul_one]; abel
  have e2 : ν ⬝ᵥ (p u - p w) = 1 - ν ⬝ᵥ (p w - p o) := by
    rw [← hνu, ← dotProduct_sub]; congr 1; abel
  rw [sqDist, sqDist, e1] at hq
  simp only [sub_dotProduct (p u - p w), dotProduct_sub _ (p u - p w), smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (p u - p w) ν, e2] at hq
  field_simp at hq
  apply hνw
  linarith

/-- The two complete graphs on `{0, …, d + 1}` and `{2, …, n - 1}`. -/
def twoCliques (d n : ℕ) : SimpleGraph (Fin n) :=
  glue (Finset.univ.filter fun i => i.1 < d + 2) (Finset.univ.filter fun i => 2 ≤ i.1)

theorem card_low {n m : ℕ} (h : m ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.1 < m).card = m := by
  have : (Finset.univ.filter fun i : Fin n => i.1 < m) = Finset.univ.map (Fin.castLEEmb h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem card_high {n : ℕ} (h : 2 ≤ n) :
    (Finset.univ.filter fun i : Fin n => 2 ≤ i.1).card = n - 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => i.1 < 2)
  simp only [not_lt] at h1
  rw [card_low h, Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem card_mid {d n : ℕ} (h : d + 2 ≤ n) :
    ((Finset.univ.filter fun i : Fin n => i.1 < d + 2) ∩
      (Finset.univ.filter fun i : Fin n => 2 ≤ i.1)).card = d := by
  have h1 := Finset.card_union_add_card_inter (Finset.univ.filter fun i : Fin n => i.1 < d + 2)
    (Finset.univ.filter fun i : Fin n => 2 ≤ i.1)
  have h2 : (Finset.univ.filter fun i : Fin n => i.1 < d + 2) ∪
      (Finset.univ.filter fun i : Fin n => 2 ≤ i.1) = Finset.univ := by
    ext i; simp; omega
  rw [h2, card_low h, card_high (by omega), Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- A graph on a covering pair of cliques that share `d` vertices has all codegrees at least `d`. -/
theorem glue_minCodegree {A B : Finset V} (hAB : A ∪ B = Finset.univ) (hd : (A ∩ B).card = d)
    (hA : d + 2 ≤ A.card) (hB : d + 2 ≤ B.card) : MinCodegree (glue A B) d := by
  intro u v huv
  rw [ncard_commonNeighbors]
  have key : ∀ T : Finset V, d + 2 ≤ T.card → (T = A ∨ T = B) → u ∈ T → v ∈ T →
      d ≤ (nbh (glue A B) u ∩ nbh (glue A B) v).card := by
    intro T hT hTAB hu hv
    have h1 : (T.erase u).erase v ⊆ nbh (glue A B) u ∩ nbh (glue A B) v := by
      intro z hz
      simp only [Finset.mem_erase] at hz
      rw [Finset.mem_inter, mem_nbh, mem_nbh]
      rcases hTAB with rfl | rfl
      · exact ⟨⟨hz.2.1.symm, Or.inl ⟨hu, hz.2.2⟩⟩, ⟨hz.1.symm, Or.inl ⟨hv, hz.2.2⟩⟩⟩
      · exact ⟨⟨hz.2.1.symm, Or.inr ⟨hu, hz.2.2⟩⟩, ⟨hz.1.symm, Or.inr ⟨hv, hz.2.2⟩⟩⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, hv⟩),
      Finset.card_erase_of_mem hu] at h2
    omega
  have hcov : ∀ z, z ∈ A ∨ z ∈ B := fun z => Finset.mem_union.1 (hAB ▸ Finset.mem_univ z)
  by_cases hA2 : u ∈ A ∧ v ∈ A
  · exact key A hA (Or.inl rfl) hA2.1 hA2.2
  by_cases hB2 : u ∈ B ∧ v ∈ B
  · exact key B hB (Or.inr rfl) hB2.1 hB2.2
  rw [← hd]
  refine Finset.card_le_card fun z hz => ?_
  rw [Finset.mem_inter] at hz
  have hzu : u ≠ z := by
    rintro rfl
    rcases hcov v with h | h
    · exact hA2 ⟨hz.1, h⟩
    · exact hB2 ⟨hz.2, h⟩
  have hzv : v ≠ z := by
    rintro rfl
    rcases hcov u with h | h
    · exact hA2 ⟨h, hz.1⟩
    · exact hB2 ⟨h, hz.2⟩
  rw [Finset.mem_inter, mem_nbh, mem_nbh]
  exact ⟨⟨hzu, (hcov u).imp (fun h => ⟨h, hz.1⟩) (fun h => ⟨h, hz.2⟩)⟩,
    ⟨hzv, (hcov v).imp (fun h => ⟨h, hz.1⟩) (fun h => ⟨h, hz.2⟩)⟩⟩

/-- **Sharpness of Theorem 1 and of Corollary 3.**  For all `d ≥ 1` and `n ≥ d + 4` there is a graph
on `n` vertices whose minimum codegree is exactly `d` and which is neither `(d + 1)`-rigid nor
globally `d`-rigid. -/
theorem exists_sharp {d n : ℕ} (hd : 1 ≤ d) (hn : d + 4 ≤ n) :
    ∃ G : SimpleGraph (Fin n), MinCodegree G d ∧
      (∃ u v, u ≠ v ∧ (G.commonNeighbors u v).ncard = d) ∧
      ¬ IsRigid (d + 1) G ∧ ¬ GloballyRigid d G := by
  set A := Finset.univ.filter fun i : Fin n => i.1 < d + 2 with hA
  set B := Finset.univ.filter fun i : Fin n => 2 ≤ i.1 with hB
  have hAB : A ∪ B = Finset.univ := by ext i; simp [hA, hB]; omega
  have h1 : (A ∩ B).card = d := card_mid (by omega)
  have h2 : d + 2 ≤ A.card := (card_low (by omega)).ge
  have h3 : d + 2 ≤ B.card := by rw [card_high (by omega)]; omega
  let u : Fin n := ⟨0, by omega⟩
  let w : Fin n := ⟨n - 1, by omega⟩
  have hu : u ∈ A := by simp [hA, u]
  have hu' : u ∉ B := by simp [hB, u]
  have hw : w ∈ B := by simp [hB, w]; omega
  have hw' : w ∉ A := by simp [hA, w]; omega
  have huw : u ≠ w := fun h => hu' (h ▸ hw)
  refine ⟨twoCliques d n, glue_minCodegree hAB h1 h2 h3, ⟨u, w, huw, ?_⟩,
    glue_not_isRigid hAB h1 h2 h3, glue_not_globallyRigid hd h1 hu' hw hw'⟩
  refine le_antisymm ?_ (glue_minCodegree hAB h1 h2 h3 u w huw)
  rw [ncard_commonNeighbors]
  refine (Finset.card_le_card fun z hz => ?_).trans h1.le
  rw [Finset.mem_inter, mem_nbh, mem_nbh] at hz
  obtain ⟨⟨-, h | h⟩, ⟨-, h' | h'⟩⟩ := hz
  · exact absurd h'.1 hw'
  · exact Finset.mem_inter.2 ⟨h.2, h'.2⟩
  · exact absurd h.1 hu'
  · exact absurd h.1 hu'

/-! ## Counting edges -/

/-- A `d`-rigid graph in which all degrees are at most `Δ` satisfies the edge bound. -/
theorem IsRigid.count {G : SimpleGraph V} (h : IsRigid d G) {Δ : ℕ}
    (hΔ : ∀ v, (nbh G v).card ≤ Δ) : 2 * R d (Fintype.card V) ≤ Fintype.card V * Δ := by
  classical
  obtain ⟨p, hp⟩ := exists_isGen d V
  rw [← (isRigid_iff_rk G hp).1 h]
  have h1 := rk_union_le p ∅ G.edgeFinset
  rw [Set.empty_union, rk_empty, zero_add, SimpleGraph.coe_edgeFinset] at h1
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v, G.degree v ≤ ∑ _v : V, Δ := by
    refine Finset.sum_le_sum fun v _ => le_trans (Finset.card_le_card fun u hu => ?_) (hΔ v)
    simpa using hu
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at h3
  omega

/-- The complete graph on 14 vertices without the perfect matching `{0,1}, {2,3}, …, {12,13}`. -/
def k14 : SimpleGraph (Fin 14) where
  Adj i j := i.1 / 2 ≠ j.1 / 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel k14.Adj := fun i j =>
  inferInstanceAs (Decidable (i.1 / 2 ≠ j.1 / 2))

theorem k14_nbh (u : Fin 14) : nbh k14 u = Finset.univ.filter fun w => k14.Adj u w := by
  ext w; simp

/-- **A condition on `n` is needed in Theorem 1.**  The graph `k14` has minimum codegree 10 and is
not 10-rigid. -/
theorem k14_spec : MinCodegree k14 10 ∧ (∃ u v, u ≠ v ∧ (k14.commonNeighbors u v).ncard = 10) ∧
    ¬ IsRigid 10 k14 := by
  refine ⟨fun u v huv => ?_, ⟨0, 2, by decide, ?_⟩, fun h => ?_⟩
  · rw [ncard_commonNeighbors, k14_nbh, k14_nbh]
    revert u v
    decide +kernel
  · rw [ncard_commonNeighbors, k14_nbh, k14_nbh]
    decide +kernel
  · have h1 := h.count (Δ := 12) (fun v => by
      rw [k14_nbh]; revert v; decide +kernel)
    revert h1
    decide +kernel

end CodegreeRigidity
