import Conjectures.CodegreeRigidity.Dense
import Conjectures.CodegreeRigidity.Order
import Conjectures.RandomGraphRigidity.Rand

/-!
# Closures in the rigidity matroid and random edges

Lemma 3 (`rank_min_degree`), the absorption of vertices into a clique (`absorb`), monotonicity of
rigidity in the dimension (`isRigid_mono_dim`), and the greedy argument `greedy` that replaces the
random process of Lemma 5: a random set of pairs contains a small set `X` after which few pairs are
left whose addition would close the gap between the ranks of `G` and `G ∪ K`.
-/

open Finset

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen InfRigid IsRigid row rk rs clq star Avoids R avgGain)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem row_diag (p : Cfg d V) {e : Sym2 V} (h : e.IsDiag) : row p e = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    have : u = v := h
    subst this
    rw [CodegreeRigidity.row_mk, CodegreeRigidity.rowFun_self]

theorem rk_univ {p : Cfg d V} (hp : IsGen p) : rk p Set.univ = R d (Fintype.card V) := by
  rw [← CodegreeRigidity.clq_univ, CodegreeRigidity.rk_clq hp, card_univ]

/-- A graph is rigid if and only if its pairs span the rows of all pairs. -/
theorem isRigid_iff_mem {p : Cfg d V} (hp : IsGen p) (F : Finset (Sym2 V)) :
    IsRigid d (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) ↔ ∀ e, row p e ∈ rs p F := by
  have h1 : rs p (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = rs p F := by
    refine le_antisymm (CodegreeRigidity.rs_mono p fun e he => ?_)
      (CodegreeRigidity.rs_le.2 fun e he => ?_)
    · rw [SimpleGraph.edgeSet_fromEdgeSet] at he
      exact he.1
    · by_cases hd : e.IsDiag
      · rw [row_diag p hd]; exact Submodule.zero_mem _
      · refine CodegreeRigidity.row_mem ?_
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨he, hd⟩
  rw [CodegreeRigidity.isRigid_iff_rk _ hp, ← CodegreeRigidity.infRigid_iff_rk _ hp,
    CodegreeRigidity.infRigid_iff_mem, h1]
  exact ⟨fun h e => by induction e using Sym2.ind with | _ u v => exact h u v, fun h u v => h _⟩

/-- A `d`-rigid graph is `d'`-rigid for `d' ≤ d`. -/
theorem isRigid_mono_dim {d' : ℕ} (h : d' ≤ d) {G : SimpleGraph V} (hG : IsRigid d G) :
    IsRigid d' G := by
  obtain ⟨p, hp⟩ := CodegreeRigidity.exists_isGen d V
  let p' : Cfg d' V := fun v i => p v (Fin.castLE h i)
  have hp' : IsGen p' :=
    hp.comp (fun x : V × Fin d' => (x.1, Fin.castLE h x.2)) fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
      exact Prod.ext h1 (Fin.castLE_injective h h2)
  rw [CodegreeRigidity.isRigid_iff_rk G hp', ← CodegreeRigidity.infRigid_iff_rk G hp']
  intro m hm
  let m' : Cfg d V := fun v i => if hi : (i : ℕ) < d' then m v ⟨i, hi⟩ else 0
  have key : ∀ u v, (p u - p v) ⬝ᵥ (m' u - m' v) = (p' u - p' v) ⬝ᵥ (m u - m v) := by
    intro u v
    symm
    refine Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (fun _ _ => by simp)
      (fun i _ hi => ?_) (fun i _ => by simp [m', p'])
    have : ¬ (i : ℕ) < d' := fun h' => hi ⟨⟨i, h'⟩, by simp, by ext; simp⟩
    simp [m', this]
  intro u v
  rw [← key]
  exact hG p hp m' (fun a b hab => by rw [key]; exact hm a b hab) u v

/-! ## Lemma 3 -/

theorem avgGain_min_card (T : Finset V) {s : ℕ} (hs : 1 ≤ s) (hT : s ≤ #T) :
    (d : ℝ) * (1 - d / s) ≤ avgGain (fun A : Finset V => ((min #A d : ℕ) : ℝ)) T := by
  have h1 := CodegreeRigidity.avgGain_layers (fun A : Finset V => ((min #A d : ℕ) : ℝ)) T
  rw [Finset.sum_congr rfl fun i hi => CodegreeRigidity.layer_const
    (Nat.lt_succ_iff.1 (mem_range.1 hi)) ((min i d : ℕ) : ℝ) _
    fun A hA => by rw [(mem_powersetCard.1 hA).2], ← Nat.cast_sum] at h1
  change _ = ((R d (#T + 1) : ℕ) : ℝ) at h1
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hT' : (s : ℝ) ≤ #T := by exact_mod_cast hT
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hT0 : (0 : ℝ) < (#T : ℝ) + 1 := by positivity
  rcases le_or_gt d (#T + 1) with h | h
  · have h2 := CodegreeRigidity.R_large h
    have h3 : 2 * ((R d (#T + 1) : ℕ) : ℝ) + d * (d + 1) = 2 * d * (#T + 1) := by exact_mod_cast h2
    refine le_of_mul_le_mul_left ?_ hT0
    rw [h1]
    have h4 : (d : ℝ) * (d + 1) ≤ 2 * (d * d) := by
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ d := by exact_mod_cast h
        nlinarith
    have h5 : (d : ℝ) * d ≤ (#T + 1) * (d * (d / s)) := by
      have : (1 : ℝ) ≤ (#T + 1) / s := by rw [le_div_iff₀ (by linarith)]; linarith
      calc (d : ℝ) * d = 1 * (d * d) := by ring
        _ ≤ ((#T + 1) / s) * (d * d) := by gcongr
        _ = _ := by ring
    linarith
  · have h2 : (0 : ℝ) ≤ avgGain (fun A : Finset V => ((min #A d : ℕ) : ℝ)) T := by
      refine le_of_mul_le_mul_left ?_ hT0
      rw [h1, mul_zero]; positivity
    refine le_trans ?_ h2
    have h3 : (#T : ℝ) + 1 < d := by exact_mod_cast h
    have : 1 ≤ (d : ℝ) / s := by rw [le_div_iff₀ (by linarith)]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos hd0 (by linarith)

/-- **Lemma 3.** The rank of a graph of minimum degree at least `s` on `T`. -/
theorem rank_min_degree {p : Cfg d V} (hp : IsGen p) (E : Set (Sym2 V)) (T : Finset V) {s : ℕ}
    (hs : 1 ≤ s) (h : ∀ v ∈ T, ∃ N ⊆ T, v ∉ N ∧ s ≤ #N ∧ ∀ u ∈ N, s(v, u) ∈ E) :
    (d : ℝ) * #T * (1 - d / s) ≤ rk p (E ∩ clq T) := by
  classical
  let nb : V → Finset V := fun v => univ.filter fun u => u ≠ v ∧ s(v, u) ∈ E
  have h1 := CodegreeRigidity.sum_avgGain_le nb (fun x => by simp [nb])
    (fun S => (rk p (E ∩ clq S) : ℝ)) (fun _ A => ((min #A d : ℕ) : ℝ)) T (Nat.cast_nonneg _)
    (fun S _ x hx => by
      have hA : Avoids x (E ∩ clq (S.erase x)) :=
        (CodegreeRigidity.avoids_clq (by simp)).mono Set.inter_subset_right
      have h2 := CodegreeRigidity.rk_star_min hp hA (N := S ∩ nb x) (by simp [nb])
      have h3 : (E ∩ clq (S.erase x)) ∪ star x (S ∩ nb x) ⊆ E ∩ clq S := by
        rintro e (he | ⟨u, hu, rfl⟩)
        · exact ⟨he.1, CodegreeRigidity.clq_mono (erase_subset _ _) he.2⟩
        · obtain ⟨hu1, hu2⟩ := mem_inter.1 hu
          exact ⟨(mem_filter.1 hu2).2.2, CodegreeRigidity.mem_clq.2 ⟨hx, hu1⟩⟩
      exact_mod_cast h2.trans (CodegreeRigidity.rk_mono p h3)) T subset_rfl
  refine le_trans ?_ h1
  calc (d : ℝ) * #T * (1 - d / s) = ∑ v ∈ T, (d : ℝ) * (1 - d / s) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun v hv => avgGain_min_card _ hs ?_
  obtain ⟨N, hN, hvN, hsN, hE⟩ := h v hv
  exact hsN.trans (card_le_card fun u hu => mem_inter.2 ⟨hN hu, mem_filter.2 ⟨mem_univ _,
    fun h => hvN (h ▸ hu), hE u hu⟩⟩)

/-! ## Absorption -/

/-- If every clique that contains `T` can be extended, then the closure is complete. -/
theorem absorb {p : Cfg d V} (hp : IsGen p) (E : Set (Sym2 V)) (T : Finset V)
    (hT : clq T ⊆ {e | row p e ∈ rs p E})
    (h : ∀ T', T ⊆ T' → T' ≠ univ → ∃ v ∉ T', ∃ N ⊆ T', d ≤ #N ∧
      ∀ u ∈ N, row p s(v, u) ∈ rs p E) : ∀ e, row p e ∈ rs p E := by
  classical
  obtain ⟨T', hT', hmax⟩ := Finset.exists_max_image
    (univ.filter fun S : Finset V => T ⊆ S ∧ clq S ⊆ {e | row p e ∈ rs p E}) card
    ⟨T, mem_filter.2 ⟨mem_univ _, subset_rfl, hT⟩⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hT'
  by_cases hu : T' = univ
  · intro e
    exact h2 (by rw [hu, CodegreeRigidity.clq_univ]; trivial)
  · obtain ⟨v, hv, N, hN, hd, hs⟩ := h T' h1 hu
    have h3 : clq (insert v T') ⊆ {e | row p e ∈ rs p E} := by
      intro e he
      have h4 : row p e ∈ rs p (clq T' ∪ star v T') := by
        rw [← CodegreeRigidity.rs_clq_insert]; exact CodegreeRigidity.row_mem he
      refine CodegreeRigidity.rs_le (L := rs p E).2 ?_ h4
      rintro f (hf | ⟨u, hu, rfl⟩)
      · exact h2 hf
      · exact CodegreeRigidity.link_clique hp h2 hN hd hv hs hu
    have := hmax _ (mem_filter.2 ⟨mem_univ _, h1.trans (subset_insert _ _), h3⟩)
    rw [card_insert_of_notMem hv] at this
    omega

/-! ## Random edges -/

/-- The pairs that are in the closure of `E ∪ K` but not in the closure of `E`. -/
noncomputable def gap (p : Cfg d V) (E K : Set (Sym2 V)) : Finset (Sym2 V) := by
  classical exact univ.filter fun e => row p e ∈ rs p (E ∪ K) ∧ row p e ∉ rs p E

theorem mem_gap {p : Cfg d V} {E K : Set (Sym2 V)} {e : Sym2 V} :
    e ∈ gap p E K ↔ row p e ∈ rs p (E ∪ K) ∧ row p e ∉ rs p E := by simp [gap]

/-- A maximal set of successive elements of `Q` that decrease the difference of the ranks. -/
theorem greedy (p : Cfg d V) (G K : Set (Sym2 V)) (Q S : Finset (Sym2 V))
    (hS : ∀ e, e ∉ S → row p e ∈ rs p G) :
    ∃ X ⊆ Q, X ⊆ S ∧ #X + rk p G ≤ rk p (G ∪ K) ∧ Disjoint Q (gap p (G ∪ X) K) := by
  classical
  let φ : Finset (Sym2 V) → Prop := fun X =>
    #X + rk p (G ∪ X ∪ K) + rk p G ≤ rk p (G ∪ K) + rk p (G ∪ X)
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image ((Q ∩ S).powerset.filter φ) card
    ⟨∅, mem_filter.2 ⟨by simp, by simp [φ]⟩⟩
  obtain ⟨hXQ, hφ⟩ := mem_filter.1 hX
  rw [mem_powerset] at hXQ
  refine ⟨X, hXQ.trans inter_subset_left, hXQ.trans inter_subset_right, ?_, ?_⟩
  · have := CodegreeRigidity.rk_mono p (Set.subset_union_left (s := G ∪ X) (t := K))
    simp only [φ] at hφ
    omega
  · rw [Finset.disjoint_left]
    intro e heQ he
    obtain ⟨h1, h2⟩ := mem_gap.1 he
    have heS : e ∈ S := by
      by_contra hc
      exact h2 (CodegreeRigidity.rs_mono p Set.subset_union_left (hS e hc))
    have heX : e ∉ X := fun h => h2 (CodegreeRigidity.row_mem (Or.inr h))
    have h3 : G ∪ (insert e X : Finset (Sym2 V)) = G ∪ X ∪ {e} := by
      ext f; simp only [coe_insert, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h4 : rk p (G ∪ (insert e X : Finset (Sym2 V)) ∪ K) ≤ rk p (G ∪ X ∪ K) := by
      refine Submodule.finrank_mono (CodegreeRigidity.rs_le.2 ?_)
      rw [h3]
      rintro f ((hf | hf) | hf)
      · exact CodegreeRigidity.row_mem (Or.inl hf)
      · rw [Set.mem_singleton_iff.1 hf]; exact h1
      · exact CodegreeRigidity.row_mem (Or.inr hf)
    have h5 := CodegreeRigidity.rk_insert_of_notMem h2
    have h6 := hmax (insert e X) (mem_filter.2 ⟨mem_powerset.2
      (insert_subset (mem_inter.2 ⟨heQ, heS⟩) hXQ), by
        simp only [φ] at hφ ⊢
        rw [card_insert_of_notMem heX]
        rw [h3] at h4 ⊢
        omega⟩)
    rw [card_insert_of_notMem heX] at h6
    omega

/-- The general binomial form of Lemma 5, for a binomial random set `Q` of new pairs: with high
probability few pairs of the gap between `G ∪ X` and `K` are left for some `X ⊆ Q`. -/
theorem Pr_gap_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (p : Cfg d V) (G K : Set (Sym2 V))
    (S : Finset (Sym2 V)) (hS : ∀ e, e ∉ S → row p e ∈ rs p G) {b : ℕ}
    (hb : rk p (G ∪ K) ≤ rk p G + b) (L : ℝ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Pr q (fun Q : Finset (Sym2 V) => ∀ X ⊆ Q, L ≤ #(gap p (G ∪ X) K)) ≤
      Real.exp (b * Real.log (1 / x) + x * q * #S - q * L) := by
  refine le_trans (Pr_mono h0 h1 fun Q hQ => ?_)
    (Pr_greedy h0 h1 S (fun X => gap p (G ∪ X) K) (fun X => ?_) b L hx hx1)
  · obtain ⟨X, hXQ, hXS, hc, hd⟩ := greedy p G K Q S hS
    exact ⟨X, hXQ, hXS, by omega, hd, hQ X hXQ⟩
  · rw [Finset.disjoint_left]
    exact fun e he he' => (mem_gap.1 he').2 (CodegreeRigidity.row_mem (Or.inr he))

/-- The pairs outside the closure. -/
noncomputable def missing (p : Cfg d V) (E : Set (Sym2 V)) : Finset (Sym2 V) := by
  classical exact univ.filter fun e => row p e ∉ rs p E

theorem mem_missing {p : Cfg d V} {E : Set (Sym2 V)} {e : Sym2 V} :
    e ∈ missing p E ↔ row p e ∉ rs p E := by simp [missing]

theorem missing_anti (p : Cfg d V) {E F : Set (Sym2 V)} (h : E ⊆ F) : missing p F ⊆ missing p E :=
  fun _ he => mem_missing.2 fun h' => mem_missing.1 he (CodegreeRigidity.rs_mono p h h')

/-- The binomial form of Lemma 5: random edges make the closure almost complete. -/
theorem Pr_missing_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {p : Cfg d V} (hp : IsGen p)
    (G : Set (Sym2 V)) {b : ℕ} (hb : R d (Fintype.card V) ≤ rk p G + b) (L : ℝ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) :
    Pr q (fun Q : Finset (Sym2 V) => L ≤ #(missing p (G ∪ Q))) ≤
      Real.exp (b * Real.log (1 / x) + x * q * Fintype.card (Sym2 V) - q * L) := by
  refine le_trans (Pr_mono h0 h1 fun Q hQ X hX => hQ.trans ?_)
    (Pr_gap_le h0 h1 p G Set.univ univ (fun e he => absurd (mem_univ e) he)
      (by rwa [Set.union_univ, rk_univ hp]) L hx hx1)
  refine Nat.cast_le.2 (card_le_card fun e he => mem_gap.2 ⟨?_, ?_⟩)
  · exact CodegreeRigidity.row_mem (Or.inr trivial)
  · exact fun h => mem_missing.1 he (CodegreeRigidity.rs_mono p
      (Set.union_subset_union_right _ (coe_subset.2 hX)) h)

end RandomGraphRigidity
