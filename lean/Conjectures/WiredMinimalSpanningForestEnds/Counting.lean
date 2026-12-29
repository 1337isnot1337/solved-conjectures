import Conjectures.WiredMinimalSpanningForestEnds.Cylinders
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting connected sets of vertices

If all degrees are at most `d`, where `d ≥ 2`, then at most `(e d) ^ m` connected sets of `m`
vertices contain a given vertex. The proof considers the edges with label at most `1 / d`: the
component of the vertex is equal to a given connected set of `m` vertices with probability at least
`(e d) ^ (-m)`, and these events are disjoint.
-/

open MeasureTheory Set

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V}

/-- A finite component is a connected set. -/
lemma connected_induce_of_cluster_eq {U : Labels G} {q : ℝ} {x : V} {W : Finset V}
    (h : cluster U q x = W) : (G.induce (W : Set V)).Connected := by
  rw [← h]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, mem_cluster_self U q x⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨p⟩ : (openGraph U q).Reachable x y := hy
  suffices ∀ {a b : V} (p : (openGraph U q).Walk a b) (ha : a ∈ cluster U q x)
      (hb : b ∈ cluster U q x), (G.induce (cluster U q x)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from this p _ _
  intro a b p ha hb
  induction p with
  | nil => rfl
  | cons hac p ih =>
    have hc := SimpleGraph.Reachable.trans ha hac.reachable
    exact (SimpleGraph.Adj.reachable (G := G.induce (cluster U q x)) (u := ⟨_, ha⟩) (v := ⟨_, hc⟩)
      hac.1).trans (ih hc hb)

/-- A connected set `W` is connected by a set of `|W| - 1` edges inside `W`. -/
lemma exists_connecting (hG : LocallyFinite G) {x : V} {W : Finset V} (hx : x ∈ W)
    (hW : (G.induce (W : Set V)).Connected) :
    ∃ O ∈ connecting hG x W, O.card + 1 = W.card := by
  classical
  obtain ⟨T, hT, htree⟩ := hW.exists_isTree_le
  have hmem : ∀ e : Sym2 (W : Set V), e ∈ T.edgeSet → e.map Subtype.val ∈ G.edgeSet := fun e he ↦ by
    induction e with
    | _ a b => exact hT he
  let f : T.edgeSet → G.edgeSet := fun e ↦ ⟨e.1.map Subtype.val, hmem e.1 e.2⟩
  have hf : Function.Injective f := fun a b h ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  refine ⟨Finset.univ.image f, mem_connecting.2 ⟨fun e he ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨⟨e, h⟩, -, rfl⟩ := Finset.mem_image.1 he
    refine mem_inside.2 fun v hv ↦ ?_
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 (show v ∈ e.map Subtype.val from hv)
    exact a.2
  · obtain ⟨p⟩ := htree.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    suffices ∀ {a b : (W : Set V)}, T.Walk a b →
        (sub G ((Finset.univ.image f : Finset G.edgeSet) : Set G.edgeSet)).Reachable a b from this p
    intro a b p
    induction p with
    | nil => rfl
    | @cons a c b h p ih =>
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨hT h, ?_⟩) ih
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨s(a, c), h⟩, Finset.mem_univ _, rfl⟩)
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← SimpleGraph.edgeFinset_card,
      htree.card_edgeFinset]
    simp

private lemma weight_bound {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {t : ℕ}
    (ht : (m - 1) + t ≤ d * m) :
    ((Real.exp 1 * d) ^ m)⁻¹ ≤ (1 / d : ℝ) ^ (m - 1) * (1 - 1 / d) ^ (t - (m - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hk : (0 : ℝ) < k + 1 := by positivity
  set s : ℝ := 1 / ((k + 2 : ℕ) : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have h1s : 1 - s = (k + 1) / (k + 2) := by rw [hs]; push_cast; field_simp; ring
  have hs1 : s ≤ 1 - s := by
    rw [h1s, hs]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (by positivity)
  have hs2 : 0 < 1 - s := hs0.trans_le hs1
  have h1 : (Real.exp 1)⁻¹ ≤ (1 - s) ^ (k + 1) := by
    have h : ((1 - s)⁻¹) ^ (k + 1) ≤ Real.exp 1 := by
      have : (1 - s)⁻¹ ≤ Real.exp (1 / (k + 1)) := by
        refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
        rw [h1s]
        field_simp
        ring
      calc ((1 - s)⁻¹) ^ (k + 1) ≤ Real.exp (1 / (k + 1)) ^ (k + 1) :=
            pow_le_pow_left₀ (inv_nonneg.2 (hs0.le.trans hs1)) this _
        _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
    rw [inv_pow] at h
    exact inv_le_of_inv_le₀ (pow_pos hs2 _) h
  have h2 : (1 - s) ^ ((k + 1) * (n + 1) + 1) ≤ (1 - s) ^ (t - (n + 1 - 1)) := by
    refine pow_le_pow_of_le_one (hs0.le.trans hs1) (by linarith) ?_
    have : (k + 2) * (n + 1) = (k + 1) * (n + 1) + 1 + n := by ring
    omega
  calc ((Real.exp 1 * ((k + 2 : ℕ) : ℝ)) ^ (n + 1))⁻¹
      = ((Real.exp 1)⁻¹) ^ (n + 1) * (s ^ n * s) := by
        rw [mul_pow, mul_inv, inv_pow, ← pow_succ, hs, one_div, inv_pow]
    _ ≤ ((1 - s) ^ (k + 1)) ^ (n + 1) * (s ^ n * (1 - s)) := by gcongr
    _ = s ^ n * (1 - s) ^ ((k + 1) * (n + 1) + 1) := by
      rw [pow_succ _ ((k + 1) * (n + 1)), pow_mul]; ring
    _ ≤ _ := by
      rw [Nat.add_sub_cancel] at h2 ⊢
      gcongr

/-- At most `(e d) ^ m` connected sets of `m` vertices contain `x`. -/
theorem card_connected_sets_le {d m : ℕ} (hG : DegreeLE G d) (hd : 2 ≤ d) (x : V)
    (F : Finset (Finset V))
    (hF : ∀ W ∈ F, x ∈ W ∧ W.card = m ∧ (G.induce (W : Set V)).Connected) :
    (F.card : ℝ) ≤ (Real.exp 1 * d) ^ m := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (1 / d : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have h1 : ∀ W ∈ F, ENNReal.ofReal ((Real.exp 1 * d) ^ m)⁻¹ ≤
      law G {U | cluster U (1 / d) x = W} := by
    intro W hW
    obtain ⟨hx, hm, hc⟩ := hF W hW
    obtain ⟨O, hO, hcard⟩ := exists_connecting hG.locallyFinite hx hc
    rw [law_cluster_eq (hG := hG.locallyFinite) hs hx]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (Finset.single_le_sum
      (f := fun O : Finset G.edgeSet ↦ ENNReal.ofReal ((1 / d : ℝ) ^ O.card *
        (1 - 1 / d) ^ ((touching hG.locallyFinite W).card - O.card)))
      (fun _ _ ↦ zero_le) hO)
    have hOm : O.card = m - 1 := by omega
    rw [hOm]
    refine weight_bound hd (by omega) ?_
    have := card_inside_add_card_touching_le (hG := hG.locallyFinite) (W := W) hG
    have := Finset.card_le_card (mem_connecting.1 hO).1
    rw [← hm]
    omega
  have h2 : ∑ W ∈ F, law G {U | cluster U (1 / d) x = W} ≤ 1 := by
    rw [← measure_biUnion_finset _ fun W _ ↦ measurableSet_cluster_eq hG.locallyFinite _ x W]
    · exact prob_le_one
    · intro W _ W' _ hne
      refine Set.disjoint_left.2 fun U h h' ↦ hne ?_
      exact Finset.coe_injective ((mem_ofPred.1 h).symm.trans h')
  have h3 := (Finset.card_nsmul_le_sum F _ _ h1).trans h2
  rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
    nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h3
  exact h3

end WiredMinimalSpanningForestEnds
