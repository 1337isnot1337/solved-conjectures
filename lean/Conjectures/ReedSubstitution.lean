/-
Reed's bound under substitution, after
`results/reed-chromatic-substitution-surplus/PROOF.md`: the colour reduction to clique
blow-ups and the uniform replacement theorem.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace ReedSubstitution

open Finset SimpleGraph

variable {I : Type*} {W : I → Type*}

/-- The substitution of the graphs `H i` for the vertices `i` of `Q`: each module keeps its
own edges, and two modules are completely joined when their indices are adjacent. -/
def subst (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) : SimpleGraph (Σ i, W i) where
  Adj a b := Q.Adj a.1 b.1 ∨ ∃ i x y, a = ⟨i, x⟩ ∧ b = ⟨i, y⟩ ∧ (H i).Adj x y
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm)
    fun ⟨i, x, y, a, b, h⟩ => ⟨i, y, x, b, a, h.symm⟩⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨i, x, y, rfl, e, h⟩
    · exact h.ne rfl
    · obtain rfl : x = y := by simpa using e
      exact h.ne rfl⟩

theorem subst_inner {Q : SimpleGraph I} {H : ∀ i, SimpleGraph (W i)} {i : I} {x y : W i} :
    (subst Q H).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (H i).Adj x y := by
  refine ⟨fun h => ?_, fun h => Or.inr ⟨i, x, y, rfl, rfl, h⟩⟩
  rcases h with h | ⟨j, u, v, a, b, h⟩
  · exact (h.ne rfl).elim
  obtain ⟨rfl, a⟩ := Sigma.mk.inj_iff.1 a
  obtain ⟨-, b⟩ := Sigma.mk.inj_iff.1 b
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq b
  exact h

theorem subst_outer {Q : SimpleGraph I} {H : ∀ i, SimpleGraph (W i)} {a b : Σ i, W i}
    (ne : a.1 ≠ b.1) : (subst Q H).Adj a b ↔ Q.Adj a.1 b.1 := by
  refine ⟨fun h => ?_, Or.inl⟩
  rcases h with h | ⟨i, x, y, rfl, rfl, -⟩
  · exact h
  · exact (ne rfl).elim

/-- `k` is the chromatic number of `G`. -/
def IsChromatic {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Colorable k ∧ ∀ n, G.Colorable n → k ≤ n

/-- **Colour reduction.** Substituting `H i` needs exactly as many colours as substituting
a clique on `χ(H i)` vertices. -/
theorem colorable_subst_iff {Q : SimpleGraph I} {H : ∀ i, SimpleGraph (W i)} {k : I → ℕ}
    (chi : ∀ i, IsChromatic (H i) (k i)) (n : ℕ) :
    (subst Q H).Colorable n ↔ (subst Q fun i => (⊤ : SimpleGraph (Fin (k i)))).Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩
    let S : I → Set (Fin n) := fun i => Set.range fun x : W i => c ⟨i, x⟩
    have big : ∀ i, k i ≤ Fintype.card (S i) := by
      intro i
      refine (chi i).2 _ ?_
      exact (Coloring.mk (G := H i) (fun x => (⟨c ⟨i, x⟩, x, rfl⟩ : S i))
        fun h e => c.valid (subst_inner.2 h) (Subtype.ext_iff.1 e)).colorable
    have emb : ∀ i, Nonempty (Fin (k i) ↪ S i) := fun i =>
      Function.Embedding.nonempty_of_card_le (by simpa using big i)
    have e := fun i => Classical.choice (emb i)
    refine ⟨Coloring.mk (fun a => (e a.1 a.2).1) fun {a b} h same => ?_⟩
    obtain ⟨i, s⟩ := a
    obtain ⟨j, t⟩ := b
    by_cases ij : i = j
    · subst ij
      rw [subst_inner, top_adj] at h
      exact h ((e i).injective (Subtype.ext same))
    · rw [subst_outer ij] at h
      obtain ⟨x, hx⟩ := (e i s).2
      obtain ⟨y, hy⟩ := (e j t).2
      exact c.valid (v := ⟨i, x⟩) (w := ⟨j, y⟩) (Or.inl h)
        (hx.trans (same.trans hy.symm))
  · rintro ⟨d⟩
    have f := fun i => Classical.choice (chi i).1
    refine ⟨Coloring.mk (fun a => d ⟨a.1, f a.1 a.2⟩) fun {a b} h => ?_⟩
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    by_cases ij : i = j
    · subst ij
      rw [subst_inner] at h
      exact d.valid (subst_inner.2 ((top_adj _ _).2 ((f i).valid h)))
    · rw [subst_outer ij] at h
      exact d.valid (Or.inl h)

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A colouring of the vertices in `S`. -/
def Col (S : Finset V) (n : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ S, c x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

variable {G}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem colorable_of_col {n : ℕ} (h : Col G univ n) : G.Colorable n := by
  obtain ⟨c, lt, ok⟩ := h
  exact ⟨Coloring.mk (fun x => ⟨c x, lt x (mem_univ x)⟩)
    fun {x y} h e => ok x (mem_univ x) y (mem_univ y) h (Fin.val_eq_of_eq e)⟩

/-- Greedy colouring: `χ ≤ Δ + 1`. -/
theorem colorable_maxDegree : G.Colorable (G.maxDegree + 1) := by
  refine colorable_of_col ?_
  induction (univ : Finset V) using Finset.induction with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert v S vS ih =>
    obtain ⟨c, lt, ok⟩ := ih
    obtain ⟨a, ha, free⟩ : ∃ a < G.maxDegree + 1, a ∉ (G.neighborFinset v).image c := by
      have : #((G.neighborFinset v).image c) < #(range (G.maxDegree + 1)) := by
        rw [card_range]
        exact Nat.lt_succ_of_le (card_image_le.trans (G.degree_le_maxDegree v))
      obtain ⟨a, ha, free⟩ := exists_mem_notMem_of_card_lt_card this
      exact ⟨a, mem_range.1 ha, free⟩
    have other : ∀ x ∈ S, Function.update c v a x = c x := fun x hx =>
      Function.update_of_ne (fun e => vS (by rw [← e]; exact hx)) _ _
    have near : ∀ x, G.Adj v x → c x ≠ a := fun x h e =>
      free (mem_image.2 ⟨x, (G.mem_neighborFinset _ _).2 h, e⟩)
    refine ⟨Function.update c v a, fun x hx => ?_, fun x hx y hy h => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · simpa using ha
      · rw [other x hx]; exact lt x hx
    rcases mem_insert.1 hx with ex | xS <;> rcases mem_insert.1 hy with ey | yS
    · exact (h.ne (ex.trans ey.symm)).elim
    · rw [ex, Function.update_self, other y yS]
      exact (near y (ex ▸ h)).symm
    · rw [ey, Function.update_self, other x xS]
      exact near x (ey ▸ h).symm
    · rw [other x xS, other y yS]
      exact ok x xS y yS h

/-- Pairing non-adjacent vertices: a set of vertices can be coloured with half as many
colours as its order plus its clique number. -/
theorem col_half (S : Finset V) : ∃ n, Col G S n ∧ 2 * n ≤ #S + G.cliqueNum := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases clique : G.IsClique (S : Set V)
    · refine ⟨#S, ?_, by have := clique.card_le_cliqueNum; omega⟩
      let e := S.equivFin
      refine ⟨fun x => if h : x ∈ S then (e ⟨x, h⟩).val else 0, fun x hx => ?_,
        fun x hx y hy h same => h.ne ?_⟩
      · simp [hx]
      · simp only [hx, hy, dite_true] at same
        exact Subtype.ext_iff.1 (e.injective (Fin.ext same))
    obtain ⟨u, hu, v, hv, uv, na⟩ : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬G.Adj u v := by
      simpa [isClique_iff, Set.Pairwise] using clique
    set T := (S.erase u).erase v with hT
    have vu : v ∈ S.erase u := mem_erase.2 ⟨uv.symm, hv⟩
    have size : #T + 2 = #S := by
      have h1 := card_erase_add_one vu
      have h2 := card_erase_add_one hu
      rw [← hT] at h1
      omega
    obtain ⟨n, ⟨c, lt, ok⟩, le⟩ :=
      ih T ((erase_subset _ _).trans_ssubset (erase_ssubset hu))
    refine ⟨n + 1, ⟨fun x => if x = u ∨ x = v then n else c x, fun x hx => ?_,
      fun x hx y hy h => ?_⟩, by omega⟩
    all_goals
      have rest : ∀ z ∈ S, ¬(z = u ∨ z = v) → z ∈ T := fun z hz c => by
        rw [not_or] at c
        exact mem_erase.2 ⟨c.2, mem_erase.2 ⟨c.1, hz⟩⟩
    · dsimp only
      split_ifs with c'
      · omega
      · exact (lt x (rest x hx c')).trans (by omega)
    · dsimp only
      split_ifs with cx cy cy
      · rcases cx with rfl | rfl <;> rcases cy with rfl | rfl
        · exact (h.ne rfl).elim
        · exact (na h).elim
        · exact (na h.symm).elim
        · exact (h.ne rfl).elim
      · exact (lt y (rest y hy cy)).ne'
      · exact (lt x (rest x hx cx)).ne
      · exact ok x (rest x hx cx) y (rest y hy cy) h

/-- `2 χ ≤ |V| + ω`. -/
theorem two_mul_chromatic_le {k : ℕ} (chi : IsChromatic G k) :
    2 * k ≤ Fintype.card V + G.cliqueNum := by
  obtain ⟨n, h, le⟩ := col_half (G := G) univ
  have := chi.2 n (colorable_of_col h)
  rw [card_univ] at le
  omega

/-- A connected graph which is not complete has `ω ≤ Δ`. -/
theorem cliqueNum_le_maxDegree (conn : G.Connected) (notComplete : G ≠ ⊤) :
    G.cliqueNum ≤ G.maxDegree := by
  obtain ⟨C, clique, size⟩ := G.exists_isNClique_cliqueNum
  by_contra lt
  rw [not_le] at lt
  have closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := by
    intro x hx y h
    have sub : C.erase x ⊆ G.neighborFinset x := fun z hz => by
      rw [mem_erase] at hz
      exact (G.mem_neighborFinset _ _).2 (clique hx hz.2 hz.1.symm)
    have le : #(G.neighborFinset x) ≤ #(C.erase x) := by
      rw [card_neighborFinset_eq_degree, card_erase_of_mem hx, size]
      have := G.degree_le_maxDegree x
      omega
    have mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 h
    rw [← eq_of_subset_of_card_le sub le] at mem
    exact (mem_erase.1 mem).2
  have all : ∀ y, y ∈ C := by
    intro y
    obtain ⟨x, hx⟩ : C.Nonempty := card_pos.1 (by omega)
    have path := (G.reachable_iff_reflTransGen x y).1 (conn.preconnected x y)
    induction path with
    | refl => exact hx
    | tail _ h ih => exact closed _ ih _ h
  refine notComplete (top_unique fun x y h => ?_)
  exact clique (all x) (all y) ((top_adj _ _).1 h)

end Bounds

/-! ### Uniform replacement -/

variable {U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {Q : SimpleGraph I} [DecidableRel Q.Adj] {H : SimpleGraph U} [DecidableRel H.Adj]

instance : DecidableRel (subst Q fun _ : I => H).Adj := fun a b =>
  decidable_of_iff (Q.Adj a.1 b.1 ∨ a.1 = b.1 ∧ H.Adj a.2 b.2) <| by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    by_cases ij : i = j
    · subst ij
      rw [subst_inner]
      simp
    · rw [subst_outer ij]
      simp [ij]

omit [Fintype I] [Fintype U] [DecidableEq U] [DecidableRel Q.Adj] [DecidableRel H.Adj] in
theorem subst_adj_iff (a b : Σ _ : I, U) :
    (subst Q fun _ : I => H).Adj a b ↔ Q.Adj a.1 b.1 ∨ a.1 = b.1 ∧ H.Adj a.2 b.2 := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  by_cases ij : i = j
  · subst ij
    rw [subst_inner]
    simp
  · rw [subst_outer ij]
    simp [ij]

theorem degree_subst (i : I) (x : U) :
    (subst Q fun _ : I => H).degree ⟨i, x⟩ = H.degree x + Q.degree i * Fintype.card U := by
  have split : (subst Q fun _ : I => H).neighborFinset ⟨i, x⟩ =
      (H.neighborFinset x).image (fun y => (⟨i, y⟩ : Σ _ : I, U)) ∪
        (Q.neighborFinset i).sigma fun _ => univ := by
    ext ⟨j, y⟩
    rw [mem_neighborFinset, subst_adj_iff, mem_union, mem_image, mem_sigma, mem_neighborFinset]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inr ⟨h, mem_univ _⟩
      · exact Or.inl ⟨y, (H.mem_neighborFinset _ _).2 h, rfl⟩
    · rintro (⟨z, hz, e⟩ | ⟨h, -⟩)
      · cases e
        exact Or.inr ⟨rfl, (H.mem_neighborFinset _ _).1 hz⟩
      · exact Or.inl h
  rw [← card_neighborFinset_eq_degree, split, card_union_of_disjoint, card_image_of_injective,
    card_sigma, sum_const, smul_eq_mul, card_univ, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree]
  · exact fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨y, -, rfl⟩ := mem_image.1 ha
    rw [mem_sigma, mem_neighborFinset] at hb
    exact hb.1.ne rfl

theorem maxDegree_subst [Nonempty I] [Nonempty U] :
    (subst Q fun _ : I => H).maxDegree = H.maxDegree + Q.maxDegree * Fintype.card U := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun a => ?_) ?_
  · obtain ⟨i, x⟩ := a
    rw [degree_subst]
    exact Nat.add_le_add (H.degree_le_maxDegree x)
      (Nat.mul_le_mul_right _ (Q.degree_le_maxDegree i))
  · obtain ⟨i, hi⟩ := Q.exists_maximal_degree_vertex
    obtain ⟨x, hx⟩ := H.exists_maximal_degree_vertex
    rw [hi, hx, ← degree_subst]
    exact degree_le_maxDegree _ _

omit [DecidableRel Q.Adj] [DecidableRel H.Adj] in
theorem cliqueNum_subst :
    (subst Q fun _ : I => H).cliqueNum = Q.cliqueNum * H.cliqueNum := by
  apply le_antisymm
  · obtain ⟨C, clique, size⟩ := (subst Q fun _ : I => H).exists_isNClique_cliqueNum
    have base : Q.IsClique (C.image Sigma.fst : Set I) := by
      intro i hi j hj ij
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hj
      have := clique ha hb (fun e => ij (congrArg _ e))
      rwa [subst_outer ij] at this
    have fibre : ∀ i ∈ C.image Sigma.fst, #(C.filter fun a => a.1 = i) ≤ H.cliqueNum := by
      intro i _
      have inj : Set.InjOn Sigma.snd (C.filter fun a => a.1 = i : Set (Σ _ : I, U)) := by
        rintro ⟨a, x⟩ ha ⟨b, y⟩ hb (e : x = y)
        rw [mem_coe, mem_filter] at ha hb
        obtain rfl : a = b := ha.2.trans hb.2.symm
        rw [e]
      rw [← card_image_of_injOn inj]
      refine IsClique.card_le_cliqueNum (t := (C.filter fun a => a.1 = i).image Sigma.snd) ?_
      intro x hx y hy xy
      obtain ⟨⟨a, x'⟩, ha, rfl⟩ := mem_image.1 hx
      obtain ⟨⟨b, y'⟩, hb, rfl⟩ := mem_image.1 hy
      rw [mem_filter] at ha hb
      obtain rfl : a = b := ha.2.trans hb.2.symm
      have := clique ha.1 hb.1 (fun e => xy (eq_of_heq (Sigma.mk.inj_iff.1 e).2))
      rwa [subst_inner] at this
    rw [← size, card_eq_sum_card_image Sigma.fst C]
    refine (sum_le_sum fibre).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ base.card_le_cliqueNum
  · obtain ⟨A, hA, sA⟩ := Q.exists_isNClique_cliqueNum
    obtain ⟨B, hB, sB⟩ := H.exists_isNClique_cliqueNum
    have : (subst Q fun _ : I => H).IsClique (A.sigma fun _ => B : Set (Σ _ : I, U)) := by
      rintro ⟨i, x⟩ ha ⟨j, y⟩ hb ne
      rw [mem_coe, mem_sigma] at ha hb
      rw [subst_adj_iff]
      by_cases ij : i = j
      · subst ij
        exact Or.inr ⟨rfl, hB ha.2 hb.2 fun e => ne (congrArg (Sigma.mk i) e)⟩
      · exact Or.inl (hA ha.1 hb.1 ij)
    refine le_trans ?_ this.card_le_cliqueNum
    rw [card_sigma, sum_const, smul_eq_mul, sA, sB]

/-- Reed's bound `χ ≤ ⌈(Δ + 1 + ω) / 2⌉`. -/
def Reed {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Colorable ((G.maxDegree + G.cliqueNum + 2) / 2)

/-- **Uniform replacement.** If `ω(Q) ≤ Δ(Q)` and the clique blow-up of `Q` by `χ(H)`
satisfies Reed's bound, then so does the substitution of `H` itself. -/
theorem reed_subst [Nonempty I] [Nonempty U] {k : ℕ} (chi : IsChromatic H k)
    (dense : Q.cliqueNum ≤ Q.maxDegree)
    (blowup : Reed (subst Q fun _ : I => (⊤ : SimpleGraph (Fin k)))) :
    Reed (subst Q fun _ : I => H) := by
  unfold Reed at blowup ⊢
  refine Colorable.mono ?_ ((colorable_subst_iff (fun _ => chi) _).2 blowup)
  have k0 : 0 < k := by
    obtain ⟨c⟩ := chi.1
    exact Fin.pos (c (Classical.arbitrary U))
  have : Nonempty (Fin k) := ⟨⟨0, k0⟩⟩
  have pairs := two_mul_chromatic_le chi
  have greedy := chi.2 _ (colorable_maxDegree (G := H))
  have clique : (⊤ : SimpleGraph (Fin k)).cliqueNum = k := by simp
  have degree : (⊤ : SimpleGraph (Fin k)).maxDegree = k - 1 := by
    refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v => by simp) ?_
    exact le_trans (by simp) (degree_le_maxDegree _ (⟨0, k0⟩ : Fin k))
  apply Nat.div_le_div_right
  rw [maxDegree_subst, maxDegree_subst, cliqueNum_subst, cliqueNum_subst, clique, degree,
    Fintype.card_fin]
  have w : H.cliqueNum ≤ k := by
    obtain ⟨B, hB, sB⟩ := H.exists_isNClique_cliqueNum
    obtain ⟨c⟩ := chi.1
    have : Set.InjOn c (B : Set U) := fun a ha b hb e => by
      by_contra ne
      exact c.valid (hB ha hb ne) e
    have := card_le_card_of_injOn c (s := B) (t := univ) (fun _ _ => mem_univ _) this
    simpa [sB] using this
  have nk : k ≤ Fintype.card U := by omega
  have key : Q.maxDegree * k + Q.cliqueNum * k ≤
      Q.maxDegree * Fintype.card U + Q.cliqueNum * H.cliqueNum := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le nk
    have h1 : Q.cliqueNum * k ≤ Q.cliqueNum * H.cliqueNum + Q.cliqueNum * a := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : Q.cliqueNum * a ≤ Q.maxDegree * a := Nat.mul_le_mul_right _ dense
    rw [ha, Nat.mul_add]
    omega
  omega

/-- The uniform replacement theorem for connected quotients which are not complete. -/
theorem reed_subst_of_connected [Nonempty U] {k : ℕ} (chi : IsChromatic H k)
    (conn : Q.Connected) (notComplete : Q ≠ ⊤)
    (blowup : Reed (subst Q fun _ : I => (⊤ : SimpleGraph (Fin k)))) :
    Reed (subst Q fun _ : I => H) :=
  have := conn.nonempty
  reed_subst chi (cliqueNum_le_maxDegree conn notComplete) blowup

end ReedSubstitution
