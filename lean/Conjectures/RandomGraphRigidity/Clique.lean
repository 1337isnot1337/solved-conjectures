import Conjectures.RandomGraphRigidity.Dual
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Large cliques in almost complete closed graphs (Lemma 4)

`isRigid_of_compl` is Theorem 1 (ii) of the text on complements of bounded-degree graphs, in the
form in which it is used: a graph whose complement has maximum degree at most `D` is `d`-rigid if
`|V| = d + 1 + k`, `4 D ≤ k` and `|V| D ≤ k ^ 2`.  `exists_clique` is Lemma 4.
-/

open Finset Module

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen InfRigid IsRigid row rowFun rk rs clq R)

variable {V : Type*} [Fintype V] [DecidableEq V] {d k : ℕ}

theorem exists_genVec (V : Type*) [Fintype V] (k : ℕ) : ∃ b : V → Fin k → ℝ, GenVec b :=
  CodegreeRigidity.exists_isGen k V

/-- Double counting of the incidences of a set of pairs. -/
theorem sum_incident (E : Finset (Sym2 V)) :
    ∑ v, #(E.filter fun e => v ∈ e) = ∑ e ∈ E, #e.toFinset := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← card_filter]
  congr 1
  ext v; simp

omit [Fintype V] in
theorem card_toFinset_le (e : Sym2 V) : #e.toFinset ≤ 2 := by
  rw [Sym2.card_toFinset]; split_ifs <;> norm_num

/-- **Theorem 1 (ii)** of the text on complements of bounded-degree graphs, in the weaker
form that Lemma 4 uses: the text assumes only `4 D ≤ k + 1` and `2 e(F) ≤ k (k + 1)`. -/
theorem isRigid_of_compl (hn : Fintype.card V = d + 1 + k) (G : SimpleGraph V) {D : ℕ}
    (hD : ∀ (v : V) (S : Finset (Sym2 V)), (∀ e ∈ S, v ∈ e ∧ ¬ e.IsDiag ∧ e ∉ G.edgeSet) → #S ≤ D)
    (hk : 1 ≤ k) (h4 : 4 * D ≤ k) (h2 : Fintype.card V * D ≤ k * k) : IsRigid d G := by
  classical
  obtain ⟨p, hp⟩ := CodegreeRigidity.exists_isGen d V
  obtain ⟨b, hb⟩ := exists_genVec V k
  let A : Finset (Sym2 V) := univ.filter fun e => e ∈ G.edgeSet
  let F : Finset (Sym2 V) := univ.filter fun e => ¬ e.IsDiag ∧ e ∉ G.edgeSet
  have hF : ∀ e ∈ F, ¬ e.IsDiag := fun e he => (mem_filter.1 he).2.1
  have hA : ∀ e ∈ A, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (mem_filter.1 he).2
  have hAF : Disjoint A F := Finset.disjoint_left.2 fun e he he' =>
    (mem_filter.1 he').2.2 (mem_filter.1 he).2
  have hDF : ∀ v, #(F.filter fun e => v ∈ e) ≤ D := fun v => by
    refine hD v _ fun e he => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact ⟨h2, (mem_filter.1 h1).2⟩
  have h2F : 2 * #F ≤ k * k := by
    refine le_trans ?_ h2
    have h3 := sum_incident F
    rw [Finset.sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e (hF e he), sum_const,
      smul_eq_mul] at h3
    rw [mul_comm, ← h3]
    refine (Finset.sum_le_sum fun v _ => hDF v).trans_eq ?_
    rw [sum_const, card_univ, smul_eq_mul]
  have h3 : vr (sy b) (F : Set (Sym2 V)) = #F :=
    (vr_eq_card_iff _ _).2 (sy_indep hb F hF hDF hk h4 h2F)
  have h5 := duality hn hp hb A F hA hF hAF
  have h6 : #A + #F = (Fintype.card V).choose 2 := by
    rw [← card_union_of_disjoint hAF, ← Sym2.card_subtype_not_diag, Fintype.card_subtype]
    congr 1
    ext e
    simp only [mem_union, mem_filter, mem_univ, true_and, A, F]
    exact ⟨fun h => h.elim G.not_isDiag_of_mem_edgeSet And.left,
      fun h => (em _).imp id fun h' => ⟨h, h'⟩⟩
  rw [h3, h6] at h5
  have h7 : (A : Set (Sym2 V)) = G.edgeSet := by ext e; simp [A]
  rw [h7] at h5
  rw [CodegreeRigidity.isRigid_iff_rk G hp]
  refine le_antisymm ?_ ?_
  · have := CodegreeRigidity.rk_le_R p (E := G.edgeSet) (S := univ)
      (by rw [CodegreeRigidity.clq_univ]; exact Set.subset_univ _)
    rwa [card_univ] at this
  · have h8 := CodegreeRigidity.R_large (d := d) (n := Fintype.card V) (by omega)
    have h9 := Nat.triangle_succ (Fintype.card V - 1)
    have h10 : (Fintype.card V).choose 2 * 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    have h11 : (k + 1).choose 2 * 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel,
        Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd)]
    have h12 : Fintype.card V - 1 = d + k := by omega
    rw [h12] at h10
    rw [hn] at h10 h8 h5 ⊢
    nlinarith

/-- If the pairs in the closure of `E` inside `T` form a rigid graph, then `T` is a clique of the
closure. -/
theorem clq_of_isRigid {p : Cfg d V} (hp : IsGen p) (E : Set (Sym2 V)) (T : Finset V)
    (G : SimpleGraph T) (hG : IsRigid d G) (h : ∀ u v : T, G.Adj u v → row p s((u : V), v) ∈ rs p E) :
    clq T ⊆ {e | row p e ∈ rs p E} := by
  have hq : IsGen (fun u : T => p u) :=
    hp.comp (fun x : T × Fin d => ((x.1 : V), x.2)) fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (Subtype.ext h1) h2
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu, hv⟩ := CodegreeRigidity.mem_clq.1 he
    change row p s(u, v) ∈ Submodule.span ℝ (row p '' E)
    rw [CodegreeRigidity.mem_span_iff_dot]
    intro m hm
    rw [CodegreeRigidity.row_mk, CodegreeRigidity.rowFun_dot]
    refine hG _ hq (fun w i => m (w, i)) (fun a b hab => ?_) ⟨u, hu⟩ ⟨v, hv⟩
    have h1 := (CodegreeRigidity.mem_span_iff_dot _ _).1 (h a b hab) m hm
    rwa [CodegreeRigidity.row_mk, CodegreeRigidity.rowFun_dot] at h1

/-- **Lemma 4.** An almost complete closed set of pairs contains a clique on almost all vertices.
The closed graph of the text is the closure `{e | row p e ∈ rs p E}` of `E`. -/
theorem exists_clique {c γ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hγ : 0 < γ) (hγc : γ ≤ c ^ 4 / 64)
    (hn : 4 / c ≤ Fintype.card V) (hd : (d : ℝ) ≤ (1 - c) * Fintype.card V) {p : Cfg d V}
    (hp : IsGen p) (E : Set (Sym2 V)) (M : Finset (Sym2 V)) (hM : ∀ e, row p e ∉ rs p E → e ∈ M)
    (hMc : (#M : ℝ) ≤ γ * (Fintype.card V : ℝ) ^ 2) :
    ∃ T : Finset V, (1 - 2 * √γ) * Fintype.card V ≤ #T ∧ clq T ⊆ {e | row p e ∈ rs p E} := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hcn : 4 ≤ c * n := by rwa [div_le_iff₀' hc] at hn
  set g := √γ with hg
  have hg0 : 0 < g := Real.sqrt_pos.2 hγ
  have hgg : g * g = γ := Real.mul_self_sqrt hγ.le
  have hgc : g ≤ c ^ 2 / 8 := by
    rw [hg, Real.sqrt_le_left (by positivity)]
    calc γ ≤ c ^ 4 / 64 := hγc
      _ = _ := by ring
  have hc2 : c ^ 2 ≤ c := by nlinarith
  let B : Finset V := univ.filter fun v => g * n < #(M.filter fun e => v ∈ e)
  have hB : (#B : ℝ) ≤ 2 * g * n := by
    have h1 : (#B : ℝ) * (g * n) ≤ ∑ v ∈ B, (#(M.filter fun e => v ∈ e) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact Finset.sum_le_sum fun v hv => (mem_filter.1 hv).2.le
    have h2 : ∑ v ∈ B, (#(M.filter fun e => v ∈ e) : ℝ) ≤ 2 * #M := by
      refine (Finset.sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _).trans ?_
      rw [← Nat.cast_sum, sum_incident]
      have : ∑ e ∈ M, #e.toFinset ≤ 2 * #M := by
        refine (Finset.sum_le_sum fun e _ => card_toFinset_le e).trans_eq ?_
        rw [sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast this
    have h3 : (#B : ℝ) * (g * n) ≤ (2 * g * n) * (g * n) := by
      calc _ ≤ 2 * (γ * n ^ 2) := by linarith
        _ = _ := by rw [← hgg]; ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  let T := Bᶜ
  have hT : (#T : ℝ) = n - #B := by
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
  have hTn : (1 - 2 * g) * n ≤ #T := by rw [hT]; linarith
  refine ⟨T, hTn, ?_⟩
  have hgn : g * n ≤ c ^ 2 / 8 * n := by gcongr
  have hc2n : c ^ 2 * n ≤ c * n := by gcongr
  have hdT : d + 1 ≤ #T := by
    have : ((d + 1 : ℕ) : ℝ) ≤ #T := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdT
  have hkc : c / 2 * n ≤ k := by
    have : (#T : ℝ) = d + 1 + k := by rw [hk]; push_cast; ring
    linarith
  let G : SimpleGraph T := SimpleGraph.fromEdgeSet {e | row p (e.map (↑)) ∈ rs p E}
  refine clq_of_isRigid hp E T G ?_ fun u v h => ?_
  swap
  · have := (SimpleGraph.fromEdgeSet_adj _).1 h
    simpa using this.1
  have hTle : (#T : ℝ) ≤ n := by rw [hT]; linarith [Nat.cast_nonneg (α := ℝ) #B]
  have hfl : ((⌊g * n⌋₊ : ℕ) : ℝ) ≤ g * n := Nat.floor_le (by positivity)
  refine isRigid_of_compl (k := k) (D := ⌊g * n⌋₊) (by rw [Fintype.card_coe, hk]) G ?_ ?_ ?_ ?_
  · intro v S hS
    have hv : ¬ g * n < #(M.filter fun e => (v : V) ∈ e) := fun h =>
      mem_compl.1 v.2 (mem_filter.2 ⟨mem_univ _, h⟩)
    refine le_trans ?_ (Nat.le_floor (not_lt.1 hv))
    refine card_le_card_of_injOn (Sym2.map (↑)) ?_
      (Sym2.map.injective Subtype.val_injective).injOn
    intro e he
    obtain ⟨h1, h2, h3⟩ := hS e he
    refine mem_filter.2 ⟨hM _ fun h4 => h3 ?_, Sym2.mem_map.2 ⟨v, h1, rfl⟩⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨h4, h2⟩
  · have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkc
    exact_mod_cast this
  · have : ((4 * ⌊g * n⌋₊ : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  · have : ((Fintype.card T * ⌊g * n⌋₊ : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by
      push_cast
      rw [Fintype.card_coe]
      calc (#T : ℝ) * ⌊g * n⌋₊ ≤ n * (c ^ 2 / 8 * n) := by gcongr; linarith
        _ ≤ (c / 2 * n) * (c / 2 * n) := by nlinarith [mul_pos (pow_pos hc 2) (pow_pos hn0 2)]
        _ ≤ _ := by gcongr
    exact_mod_cast this

end RandomGraphRigidity
