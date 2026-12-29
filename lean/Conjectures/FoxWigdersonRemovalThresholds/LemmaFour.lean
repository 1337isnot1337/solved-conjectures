import Conjectures.FoxWigdersonRemovalThresholds.RandomGraph
import Conjectures.FoxWigdersonRemovalThresholds.LemmaFive
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Moving the homomorphism threshold

If the chromatic threshold of `A` is less than `x < y < 1`, then the homomorphism threshold of the
disjoint union of `A`, a complete bipartite graph `K_{s, s³}` and `m ≥ 1` isolated vertices lies in
`[x, y]`, for every large `s` and a suitable `m`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph Filter Topology K123HomThreshold

/-- Counting stars: a graph with large minimum degree and no `K_{s,t}` is small. -/
theorem card_le_of_biclique_free {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : ℕ} (hG : (completeBipartiteGraph (Fin s) (Fin t)).Free G) {z : ℝ} (hz : 0 < z)
    (hd : ∀ v, z * Fintype.card V + s ≤ G.degree v) (hV : 0 < Fintype.card V) :
    (Fintype.card V : ℝ) * z ^ s ≤ t := by
  classical
  have h1 : ∀ v, (z * Fintype.card V) ^ s ≤
      ((univ.filter fun S : Fin s ↪ V => ∀ i, G.Adj v (S i)).card : ℝ) := by
    intro v
    have h2 : (Fintype.card (Fin s ↪ G.neighborFinset v)) ≤
        (univ.filter fun S : Fin s ↪ V => ∀ i, G.Adj v (S i)).card := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun S => S.trans (Function.Embedding.subtype _))
        (fun S _ => mem_filter.2 ⟨mem_univ _, fun i => ?_⟩) fun S _ S' _ h => ?_
      · exact (G.mem_neighborFinset v _).1 (S i).2
      · ext i
        exact DFunLike.congr_fun h i
    refine le_trans ?_ (Nat.cast_le.2 h2)
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree]
    have h3 := hd v
    have hle : s ≤ G.degree v := by
      have : (s : ℝ) ≤ G.degree v := by
        linarith [mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
      exact_mod_cast this
    calc (z * Fintype.card V) ^ s ≤ ((G.degree v - s : ℕ) : ℝ) ^ s := by
          gcongr
          rw [Nat.cast_sub hle]
          linarith
      _ ≤ ((G.degree v + 1 - s : ℕ) : ℝ) ^ s := by gcongr; omega
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial (G.degree v) s
  have h2 : ∀ S : Fin s ↪ V, (univ.filter fun v => ∀ i, G.Adj v (S i)).card ≤ t := by
    intro S
    by_contra! h
    obtain ⟨T⟩ : Nonempty (Fin t ↪ (univ.filter fun v => ∀ i, G.Adj v (S i))) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin, Fintype.card_coe]; exact h.le)
    have hT : ∀ i j, G.Adj (T j : V) (S i) := fun i j => (mem_filter.1 (T j).2).2 i
    refine hG ⟨⟨⟨Sum.elim S fun j => (T j : V), fun {u v} huv => ?_⟩, ?_⟩⟩
    · rcases u with u | u <;> rcases v with v | v <;> simp at huv
      · exact (hT u v).symm
      · exact hT v u
    · rintro (u | u) (v | v) huv
      · exact congrArg _ (S.injective huv)
      · exact absurd huv.symm (hT u v).ne
      · exact absurd huv (hT v u).ne
      · exact congrArg _ (T.injective (Subtype.ext huv))
  have h3 : ∑ v, (univ.filter fun S : Fin s ↪ V => ∀ i, G.Adj v (S i)).card =
      ∑ S : Fin s ↪ V, (univ.filter fun v => ∀ i, G.Adj v (S i)).card := by
    simp only [card_filter]
    exact sum_comm
  have h4 : (∑ S : Fin s ↪ V, (univ.filter fun v => ∀ i, G.Adj v (S i)).card : ℕ) ≤
      Fintype.card V ^ s * t := by
    calc _ ≤ ∑ _S : Fin s ↪ V, t := sum_le_sum fun S _ => h2 S
      _ = Fintype.card (Fin s ↪ V) * t := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ _ := by
        gcongr
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
        exact Nat.descFactorial_le_pow _ _
  have h5 : (Fintype.card V : ℝ) * (z * Fintype.card V) ^ s ≤ (Fintype.card V : ℝ) ^ s * t := by
    calc _ = ∑ _v : V, (z * Fintype.card V) ^ s := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ v, ((univ.filter fun S : Fin s ↪ V => ∀ i, G.Adj v (S i)).card : ℝ) :=
          sum_le_sum fun v _ => h1 v
      _ ≤ _ := by exact_mod_cast h3.le.trans h4
  have hV' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  rw [mul_pow] at h5
  refine le_of_mul_le_mul_left ?_ (pow_pos hV' s)
  linarith

/-- Few colours give a large independent set. -/
theorem exists_independent_embedding {V : Type} [Fintype V] {G : SimpleGraph V} {k b : ℕ}
    (hG : G.Colorable k) (h : k * b < Fintype.card V) :
    ∃ f : Fin (b + 1) → V, Function.Injective f ∧ ∀ i j, ¬ G.Adj (f i) (f j) := by
  classical
  obtain ⟨c⟩ := hG
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (by simpa using h)
  obtain ⟨g⟩ : Nonempty (Fin (b + 1) ↪ (univ.filter fun v => c v = i)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]; exact hi)
  refine ⟨fun j => g j, fun j j' h => g.injective (Subtype.ext h), fun j j' h => ?_⟩
  exact c.valid h (((mem_filter.1 (g j).2).2).trans ((mem_filter.1 (g j').2).2).symm)

/-- Adding isolated vertices only changes the number of vertices that are needed. -/
theorem sum_bot_contained_iff {W V : Type} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} {m : ℕ} : (H ⊕g (⊥ : SimpleGraph (Fin m))) ⊑ G ↔
      Fintype.card W + m ≤ Fintype.card V ∧ H ⊑ G := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨?_, ⟨⟨⟨fun u => f (.inl u), fun {u v} huv => f.toHom.map_adj (by simpa using huv)⟩,
      fun u v huv => Sum.inl_injective (f.injective huv)⟩⟩⟩
    simpa using Fintype.card_le_of_injective f f.injective
  · rintro ⟨h, ⟨f⟩⟩
    obtain ⟨g⟩ : Nonempty (Fin m ↪ ((univ.image f)ᶜ : Finset V)) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, Fintype.card_coe, card_compl,
        card_image_of_injective univ (f := f) f.injective, card_univ]
      omega
    have hg : ∀ u i, f u ≠ g i := fun u i he =>
      (mem_compl.1 (g i).2) (mem_image.2 ⟨u, mem_univ _, he⟩)
    refine ⟨⟨⟨Sum.elim f fun i => (g i : V), fun {u v} huv => ?_⟩, ?_⟩⟩
    · rcases u with u | u <;> rcases v with v | v <;> simp at huv
      exact f.toHom.map_adj huv
    · rintro (u | u) (v | v) huv
      · exact congrArg _ (f.injective huv)
      · exact absurd huv (hg u v)
      · exact absurd huv.symm (hg v u)
      · exact congrArg _ (g.injective (Subtype.ext huv))

/-- The parameters that the construction needs. -/
structure Good (a C₀ : ℕ) (x y : ℝ) (s k n : ℕ) : Prop where
  size : a + s + s ^ 3 + 2 ≤ k
  bound : C₀ + 1 ≤ k
  clique : x * (k - 1) ≤ (k : ℝ) - 2
  small : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).Free G → k ≤ Fintype.card V + a →
      (∀ v, y * (Fintype.card V + a) - a ≤ G.degree v) → False
  graph : ∃ R : SimpleGraph (Fin n), (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).Free R ∧
    (∀ (_ : DecidableRel R.Adj) v, x * n ≤ R.degree v) ∧ ¬ R.Colorable (k - 1)

/-- The homomorphism threshold for good parameters. -/
theorem homThreshold_of_good {W : Type} [Fintype W] (A : SimpleGraph W) {x y : ℝ} (hx : 0 < x)
    (hxy : x < y) {C₀ s k n : ℕ}
    (hC : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], A.Free G →
      y * Fintype.card V ≤ G.minDegree → G.Colorable C₀)
    (h : Good (Fintype.card W) C₀ x y s k n) (hn : 0 < n) :
    ∃ m : ℕ, 1 ≤ m ∧ x ≤ homThreshold ((A ⊕g completeBipartiteGraph (Fin s) (Fin (s ^ 3))) ⊕g
        (⊥ : SimpleGraph (Fin m))) ∧
      homThreshold ((A ⊕g completeBipartiteGraph (Fin s) (Fin (s ^ 3))) ⊕g
        (⊥ : SimpleGraph (Fin m))) ≤ y := by
  classical
  obtain ⟨h1, h2, h3, h4, R, hR1, hR2, hR3⟩ := h
  set K := completeBipartiteGraph (Fin s) (Fin (s ^ 3)) with hK
  have hcon : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ((A ⊕g K) ⊕g (⊥ : SimpleGraph (Fin (k - (Fintype.card W + (s + s ^ 3)))))) ⊑ G ↔
        k ≤ Fintype.card V ∧ (A ⊕g K) ⊑ G := by
    intro V _ G
    rw [sum_bot_contained_iff]
    simp only [Fintype.card_sum, Fintype.card_fin]
    constructor <;> rintro ⟨h5, h6⟩ <;> exact ⟨by omega, h6⟩
  refine ⟨k - (Fintype.card W + (s + s ^ 3)), by omega, ?_, ?_⟩
  · have hne : Nonempty ((W ⊕ (Fin s ⊕ Fin (s ^ 3))) ⊕ Fin (k - (Fintype.card W + (s + s ^ 3)))) :=
      ⟨.inr ⟨0, by omega⟩⟩
    refine le_csInf (homSet_nonempty _) fun α hα => ?_
    by_contra! hlt
    obtain ⟨-, X, _, G₀, hfree, hhom⟩ := homSet_mono hα hlt.le
    have hk1 : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨f⟩ := hhom (Fin (k - 1)) ⊤ (fun hc => by
      have := ((hcon _ _).1 hc).1
      rw [Fintype.card_fin] at this
      omega) (by
        rw [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ k)]
        obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin (k - 1))).exists_minimal_degree_vertex
        rw [hv, complete_graph_degree, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ k - 1),
          Nat.cast_sub (by omega : 1 ≤ k)]
        push_cast
        linarith)
    obtain ⟨g⟩ := hhom (Fin n) R (fun hc => by
      obtain ⟨φ⟩ := ((hcon _ _).1 hc).2
      exact hR1 ⟨⟨⟨fun u => φ (.inr u), fun {u v} huv => φ.toHom.map_adj (by simpa using huv)⟩,
        fun u v huv => Sum.inr_injective (φ.injective huv)⟩⟩) (by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨v, hv⟩ := R.exists_minimal_degree_vertex
      rw [hv, Fintype.card_fin]
      exact hR2 _ v)
    refine hfree ((hcon X G₀).2 ⟨?_, ?_⟩)
    · by_contra! hX
      exact hR3 (((G₀.colorable_of_fintype).mono (by omega)).of_hom g)
    · have hf : Function.Injective f := fun u v huv => by
        by_contra hne
        exact (f.map_adj ((top_adj u v).2 hne)).ne huv
      obtain ⟨e⟩ : Nonempty (W ⊕ (Fin s ⊕ Fin (s ^ 3)) ↪ Fin (k - 1)) :=
        Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      exact ⟨⟨⟨fun u => f (e u), fun {u v} huv =>
        f.map_adj ((top_adj _ _).2 fun h => huv.ne (e.injective h))⟩, hf.comp e.injective⟩⟩
  · refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨(hx.trans hxy).le, Fin (k - 1), inferInstance, ⊤,
      fun hc => ?_, fun V _ G _ hG hd => ?_⟩
    · have := ((hcon _ _).1 hc).1
      rw [Fintype.card_fin] at this
      omega
    suffices hcol : G.Colorable (k - 1) from hcol
    by_cases hV : Fintype.card V < k
    · exact G.colorable_of_fintype.mono (by omega)
    push Not at hV
    have h5 : ¬ (A ⊕g K) ⊑ G := fun h => hG ((hcon V G).2 ⟨hV, h⟩)
    by_cases hA : A ⊑ G
    · exfalso
      obtain ⟨f⟩ := hA
      let S : Set V := (Set.range f)ᶜ
      have hS : Fintype.card S + Fintype.card W = Fintype.card V := by
        have h6 := Fintype.card_compl_set (Set.range f)
        rw [Set.card_range_of_injective (f := f) f.injective] at h6
        have h7 := Fintype.card_le_of_injective f f.injective
        have h8 : Fintype.card S = Fintype.card V - Fintype.card W := by convert h6
        omega
      have hS' : (Fintype.card S : ℝ) + Fintype.card W = Fintype.card V := by exact_mod_cast hS
      refine h4 S (G.induce S) (fun ⟨g⟩ => h5 ?_) (by omega) fun v => ?_
      · exact ⟨sumCopy f ((Embedding.induce S).toCopy.comp g) fun u w he =>
          (g w).2 ⟨u, he⟩⟩
      · rw [hS']
        have h6 : G.degree v ≤ (G.induce S).degree v + Fintype.card W := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          have h7 : G.neighborFinset v ⊆
              ((G.induce S).neighborFinset v).map (Function.Embedding.subtype _) ∪
                univ.image f := by
            intro w hw
            by_cases hwS : w ∈ S
            · refine mem_union_left _ (mem_map.2 ⟨⟨w, hwS⟩, ?_, rfl⟩)
              simpa using hw
            · obtain ⟨u, hu⟩ := Set.notMem_compl_iff.1 hwS
              exact mem_union_right _ (mem_image.2 ⟨u, mem_univ _, hu⟩)
          refine (card_le_card h7).trans ((card_union_le _ _).trans ?_)
          rw [card_map]
          exact Nat.add_le_add_left (card_image_le.trans card_univ.le) _
        have h7 : (G.degree v : ℝ) ≤ (G.induce S).degree v + Fintype.card W := by
          exact_mod_cast h6
        have h8 : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree _
        linarith
    · exact (hC V G hA hd).mono (by omega)

/-- Exponentials beat powers. -/
theorem eventually_pow_le {r : ℝ} (hr : 1 < r) (C : ℝ) (j : ℕ) :
    ∀ᶠ s : ℕ in atTop, C * (s : ℝ) ^ j ≤ r ^ s := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt j hr).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds one_pos)] with s hs
  have h1 : 0 < r ^ s := by positivity
  rwa [mul_div_assoc', div_le_one h1] at hs

theorem eventually_sample {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1) * Real.exp (1 - b * m) ≤ 1 / 4 := by
  have hr : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  filter_upwards [eventually_pow_le hr (8 * Real.exp 1) 1, eventually_ge_atTop 1] with m h1 h2
  have h3 : (1 : ℝ) ≤ m := by exact_mod_cast h2
  rw [← Real.exp_nat_mul] at h1
  rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _), mul_comm b]
  have h4 := Real.exp_pos 1
  nlinarith

theorem card_lt_of_biclique_free {a s k : ℕ} {w z y : ℝ} (hw0 : 0 < w) (hz0 : 0 < z) (hzy : z < y)
    (hy : y < 1) (hs1 : (1 : ℝ) ≤ s) (hk1 : (1 / w) ^ s ≤ k)
    (e6 : (a + 4) * (s : ℝ) ^ 3 ≤ (1 / w) ^ s) (e9 : 4 * (s : ℝ) ^ 3 ≤ (z / w) ^ s)
    (e10 : (2 * a + 1) / (y - z) * (s : ℝ) ^ 1 ≤ (1 / w) ^ s) (hak : (a : ℝ) + s + s ^ 3 + 2 ≤ k)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).Free G) (hV : k ≤ Fintype.card V + a)
    (hd : ∀ v, y * (Fintype.card V + a) - a ≤ G.degree v) : False := by
  have hs31 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
  have hV' : (k : ℝ) ≤ Fintype.card V + a := by exact_mod_cast hV
  have h0 : 0 < Fintype.card V := by
    have : (0 : ℝ) < Fintype.card V := by linarith [pow_pos (by linarith : (0 : ℝ) < s) 3]
    exact_mod_cast this
  have h1 := card_le_of_biclique_free hG hz0 (fun v => le_trans ?_ (hd v)) h0
  · have h2 : (Fintype.card V : ℝ) ≤ s ^ 3 * (1 / z) ^ s := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast h1
    have h3 : 4 * ((s : ℝ) ^ 3 * (1 / z) ^ s) ≤ (1 / w) ^ s := by
      have h4 : (1 / w) ^ s = (z / w) ^ s * (1 / z) ^ s := by
        rw [← mul_pow]; congr 1; field_simp
      rw [h4, ← mul_assoc]
      gcongr
    have h4 : (a : ℝ) + 4 ≤ (1 / w) ^ s := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have h5 : 2 * (a : ℝ) ≤ (1 / w) ^ s := by
      have h6 : (2 * (a : ℝ) + 1) / (y - z) ≤ (1 / w) ^ s := by
        refine le_trans ?_ e10
        rw [pow_one]
        exact le_mul_of_one_le_right (div_nonneg (by positivity) (by linarith)) hs1
      rw [div_le_iff₀ (by linarith)] at h6
      have h7 : (1 / w) ^ s * (y - z) ≤ (1 / w) ^ s * 1 := by gcongr; linarith
      linarith
    nlinarith
  · rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at e10
    have h2 : (1 / w) ^ s * (y - z) ≤ (Fintype.card V + a) * (y - z) := by
      gcongr
      linarith
    have h3 : (a : ℝ) * (y - z) ≤ a * 1 := by gcongr; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) a]

theorem exists_sparse_dense {s k m : ℕ} {x q w : ℝ} {p : ℚ} {u M : ℕ} (hx : 0 < x) (hxp : x < p)
    (hq0 : 0 < q) (hw0 : 0 < w) (hp1 : (p : ℝ) < 1) (huM : u < M)
    (hpu : (u : ℝ) / M = p) {B : ℝ} (hB1 : 1 < B) (hs : 1 ≤ s) (e1 : 6 ≤ (q / p) ^ s)
    (e2 : 4 * B ≤ 2 ^ s) (e3 : 4 * B ≤ (1 / (1 - (p : ℝ))) ^ s)
    (e4 : ((m : ℝ) + 1) * Real.exp (1 - (p - x) ^ 2 / 8 * m) ≤ 1 / 4)
    (e5 : 3 * (s : ℝ) ^ 2 ≤ (w / q) ^ s) (hk0 : 1 ≤ k) (hk2 : (k : ℝ) < (1 / w) ^ s + 1)
    (hm1 : (1 / q) ^ s ≤ m) (hN : (m : ℝ) + 1 ≤ 3 * (1 / q) ^ s) (hNB : (m : ℝ) + 1 ≤ B ^ s) :
    ∃ R : SimpleGraph (Fin (m + 1)), (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).Free R ∧
      (∀ (_ : DecidableRel R.Adj) v, x * (m + 1 : ℕ) ≤ R.degree v) ∧ ¬ R.Colorable (k - 1) := by
  have hp0 : (0 : ℝ) < p := hx.trans hxp
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le u).trans_lt huM
  have hpx := sub_pos.2 hxp
  have key : ∀ (θ : ℝ) (j : ℕ), 0 ≤ θ → θ ≤ 1 / 4 → 1 ≤ j → θ ^ j ≤ 1 / 4 := fun θ j h0 h1 h2 =>
    (pow_le_of_le_one h0 (h1.trans (by norm_num)) (by omega)).trans h1
  have hb1 : ((m : ℝ) + 1) ^ (s + s ^ 3) * ((u : ℝ) / M) ^ (s * s ^ 3) ≤ 1 / 4 := by
    rw [hpu]
    have h1 : ((m : ℝ) + 1) * (p : ℝ) ^ s ≤ 1 / 2 := by
      have h2 : (1 / q) ^ s * (p : ℝ) ^ s * (q / p) ^ s = 1 := by
        rw [← mul_pow, ← mul_pow]
        convert one_pow (M := ℝ) s
        field_simp
      have h3 : 0 < (1 / q) ^ s * (p : ℝ) ^ s := by positivity
      have h4 : 6 * ((1 / q) ^ s * (p : ℝ) ^ s) ≤ 1 :=
        (mul_le_mul_of_nonneg_right e1 h3.le).trans (le_of_eq (by rw [mul_comm]; exact h2))
      calc _ ≤ 3 * (1 / q) ^ s * (p : ℝ) ^ s := by gcongr
        _ ≤ _ := by linarith
    have h5 : (1 / 2 : ℝ) ^ s * B ≤ 1 / 4 := by
      rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
      linarith
    calc ((m : ℝ) + 1) ^ (s + s ^ 3) * (p : ℝ) ^ (s * s ^ 3)
        = (((m : ℝ) + 1) * (p : ℝ) ^ s) ^ (s ^ 3) * ((m : ℝ) + 1) ^ s := by
          rw [pow_add, mul_pow, ← pow_mul]; ring
      _ ≤ (1 / 2) ^ (s ^ 3) * (B ^ s) ^ s := by gcongr
      _ = ((1 / 2) ^ s * B) ^ (s ^ 2) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring
      _ ≤ 1 / 4 := key _ _ (by positivity) h5 (Nat.one_le_pow _ _ hs)
  have hb3 : ((m : ℝ) + 1) ^ (2 * s ^ 2 + 1) * (1 - (u : ℝ) / M) ^ ((2 * s ^ 2 + 1).choose 2) ≤
      1 / 4 := by
    rw [hpu]
    have h1p : 0 < 1 - (p : ℝ) := by linarith
    have h5 : B * (1 - (p : ℝ)) ^ s ≤ 1 / 4 := by
      have h6 : (1 / (1 - (p : ℝ))) ^ s * (1 - (p : ℝ)) ^ s = 1 := by
        rw [← mul_pow, one_div_mul_cancel h1p.ne', one_pow]
      have h7 : 4 * B * (1 - (p : ℝ)) ^ s ≤ 1 :=
        (mul_le_mul_of_nonneg_right e3 (by positivity)).trans h6.le
      linarith
    have h6 : (2 * s ^ 2 + 1).choose 2 = s ^ 2 * (2 * s ^ 2 + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_eq_of_eq_mul_left two_pos (by ring)
    rw [h6, pow_mul, ← mul_pow]
    refine key _ _ (by positivity) ?_ (by omega)
    calc ((m : ℝ) + 1) * (1 - (p : ℝ)) ^ s ^ 2 ≤ B ^ s * (1 - (p : ℝ)) ^ s ^ 2 := by gcongr
      _ = (B * (1 - (p : ℝ)) ^ s) ^ s := by rw [mul_pow, ← pow_mul, sq]
      _ ≤ 1 / 4 := key _ _ (by positivity) h5 hs
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_random_graph (m := m) (s := s) (t := s ^ 3)
    (b := 2 * s ^ 2 + 1) (γ := x) (c := p - x) huM hx.le (by linarith) hpx (by linarith)
    (by rw [add_sub_cancel, ← hpu, div_mul_cancel₀ _ hM0.ne']) hb1 e4 hb3
  refine ⟨R, hR1, fun _ v => by simpa using hR2 _ v, fun hcol => ?_⟩
  obtain ⟨f, hf, hf'⟩ := exists_independent_embedding (b := 2 * s ^ 2) hcol (by
    rw [Fintype.card_fin]
    have h1 : ((k - 1 : ℕ) : ℝ) * (2 * s ^ 2) < m + 1 := by
      rw [Nat.cast_sub hk0]
      have h4 : (1 / q) ^ s = (w / q) ^ s * (1 / w) ^ s := by
        rw [← mul_pow]; congr 1; field_simp
      have h5 : (3 * (s : ℝ) ^ 2) * (1 / w) ^ s ≤ (w / q) ^ s * (1 / w) ^ s := by gcongr
      have h6 : ((k : ℝ) - (1 : ℕ)) * (2 * s ^ 2) ≤ (1 / w) ^ s * (2 * s ^ 2) := by
        gcongr
        push_cast
        linarith
      have h7 : 0 ≤ (s : ℝ) ^ 2 * (1 / w) ^ s := by positivity
      rw [← h4] at h5
      have h8 := h5.trans hm1
      clear h4 h5 hm1 hk2 e5
      generalize (1 / w) ^ s = K at *
      nlinarith
    exact_mod_cast h1)
  obtain ⟨i, j, hij⟩ := hR3 f hf
  exact hf' i j hij

/-- The parameters exist for all large `s`. -/
theorem eventually_good (a C₀ : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ∀ᶠ s : ℕ in atTop, ∃ k n : ℕ, 0 < n ∧ Good a C₀ x y s k n := by
  obtain ⟨p, hxp, hpy⟩ := exists_rat_btwn hxy
  obtain ⟨q, hpq, hqy⟩ := exists_between hpy
  obtain ⟨w, hqw, hwy⟩ := exists_between hqy
  obtain ⟨z, hwz, hzy⟩ := exists_between hwy
  have hp0 : (0 : ℝ) < p := hx.trans hxp
  have hq0 : 0 < q := hp0.trans hpq
  have hw0 : 0 < w := hq0.trans hqw
  have hz0 : 0 < z := hw0.trans hwz
  have hp1 : (p : ℝ) < 1 := by linarith
  -- the density as a fraction
  obtain ⟨u, M, huM, hpu⟩ : ∃ u M : ℕ, u < M ∧ (u : ℝ) / M = p := by
    have hpq0 : 0 < p := by exact_mod_cast hp0
    have h1 : ((p.num.toNat : ℕ) : ℝ) / p.den = p := by
      have h2 : ((p.num.toNat : ℕ) : ℤ) = p.num := Int.toNat_of_nonneg (Rat.num_pos.2 hpq0).le
      have h3 : ((p.num.toNat : ℕ) : ℝ) = (p.num : ℝ) := by exact_mod_cast congrArg (Int.cast) h2
      rw [h3]
      exact_mod_cast Rat.num_div_den p
    refine ⟨p.num.toNat, p.den, ?_, h1⟩
    have h2 : (0 : ℝ) < p.den := by exact_mod_cast p.den_pos
    rw [← h1, div_lt_one h2] at hp1
    exact_mod_cast hp1
  set B : ℝ := 3 / q with hB
  have hB1 : 1 < B := by rw [hB, one_lt_div hq0]; linarith
  have hT : Tendsto (fun s : ℕ => ⌈(1 / q) ^ s⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by
      rw [one_lt_div hq0]; linarith))
  have hr1 : 1 < q / p := by rwa [one_lt_div hp0]
  have hr2 : 1 < w / q := by rwa [one_lt_div hq0]
  have hr3 : 1 < 1 / w := by rw [one_lt_div hw0]; linarith
  have hr4 : 1 < z / w := by rwa [one_lt_div hw0]
  have hr5 : 1 < 1 / (1 - (p : ℝ)) := by rw [one_lt_div (by linarith)]; linarith
  filter_upwards [eventually_ge_atTop 1, eventually_pow_le hr1 6 0,
    eventually_pow_le one_lt_two (4 * B) 0, eventually_pow_le hr5 (4 * B) 0,
    hT.eventually (eventually_sample (b := (p - x) ^ 2 / 8) (by have := sub_pos.2 hxp; positivity)),
    eventually_pow_le hr2 3 2, eventually_pow_le hr3 (a + 4) 3, eventually_pow_le hr3 (C₀ + 1) 0,
    eventually_pow_le hr3 (2 / (1 - x)) 0, eventually_pow_le hr4 4 3,
    eventually_pow_le hr3 ((2 * a + 1) / (y - z)) 1] with s hs e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [pow_zero, mul_one] at e1 e2 e3 e7 e8
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set k := ⌈(1 / w) ^ s⌉₊ with hk
  set m := ⌈(1 / q) ^ s⌉₊ with hm
  have hk1 : (1 / w) ^ s ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < (1 / w) ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : (1 / q) ^ s ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < (1 / q) ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQ : 1 ≤ (1 / q) ^ s := one_le_pow₀ (by rw [le_div_iff₀ hq0]; linarith)
  have hN : (m : ℝ) + 1 ≤ 3 * (1 / q) ^ s := by linarith
  have hNB : (m : ℝ) + 1 ≤ B ^ s := by
    refine hN.trans ?_
    rw [hB, div_eq_mul_one_div 3 q, mul_pow]
    gcongr
    calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
      _ ≤ 3 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hs3 : (s : ℝ) ≤ (s : ℝ) ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hs31 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
  have hak : (a : ℝ) + s + s ^ 3 + 2 ≤ k := by
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    nlinarith
  refine ⟨k, m + 1, by positivity, ⟨by exact_mod_cast hak, by exact_mod_cast e7.trans hk1, ?_, ?_, ?_⟩⟩
  · have h1 : 2 / (1 - x) ≤ k := e8.trans hk1
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  · exact fun V _ G _ hG hV hd =>
      card_lt_of_biclique_free hw0 hz0 hzy hy hs1 hk1 e6 e9 e10 hak hG hV hd
  · have hk0 : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) a]
      exact_mod_cast this
    exact exists_sparse_dense hx hxp hq0 hw0 hp1 huM hpu hB1 hs e1 e2 e3 e4 e5 hk0 hk2 hm1 hN hNB

/-- **Lemma 4.** If `δ_χ(A) < x < y < 1`, then for all large `s` there is `m ≥ 1` such that the
homomorphism threshold of the disjoint union of `A`, `K_{s, s³}` and `m` isolated vertices lies in
`[x, y]`. -/
theorem lemma_4 {W : Type} [Fintype W] (A : SimpleGraph W) {x y : ℝ}
    (hx : chromaticThreshold A < x) (hxy : x < y) (hy : y < 1) :
    ∀ᶠ s : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧
      x ≤ homThreshold ((A ⊕g completeBipartiteGraph (Fin s) (Fin (s ^ 3))) ⊕g
        (⊥ : SimpleGraph (Fin m))) ∧
      homThreshold ((A ⊕g completeBipartiteGraph (Fin s) (Fin (s ^ 3))) ⊕g
        (⊥ : SimpleGraph (Fin m))) ≤ y := by
  obtain ⟨-, C₀, hC⟩ := exists_chromBounded_of_lt (hx.trans hxy)
  have hx0 := (chromaticThreshold_nonneg A).trans_lt hx
  filter_upwards [eventually_good (Fintype.card W) C₀ hx0 hxy hy] with s ⟨k, n, hn, h⟩
  exact homThreshold_of_good A hx0 hxy hC h hn

end FoxWigdersonRemovalThresholds
