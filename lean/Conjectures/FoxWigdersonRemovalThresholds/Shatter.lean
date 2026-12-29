import Conjectures.FoxWigdersonRemovalThresholds.Tree
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Shattered families of trees in graphs of large chromatic number

Let `G` be a graph of large chromatic number, and let every vertex `x` have a set `N x` of density at
least `d` in a finite set `Ω`. For every tree with parts `false` and `true` and every `l` there are
`l` disjoint copies of the tree in `G` such that every choice of one part in each copy gives vertices
whose sets have an intersection of positive density.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

/-! ## Colourings -/

/-- If a set is covered by `|ι|` sets that induce `n`-colourable graphs, it induces an
`|ι| n`-colourable graph. -/
theorem exists_not_colorable_of_cover {V ι : Type*} [Fintype ι] {X : SimpleGraph V} {S : Set V}
    {n : ℕ} (A : ι → Set V) (hS : ∀ x ∈ S, ∃ i, x ∈ A i)
    (h : ¬ (X.induce S).Colorable (Fintype.card ι * n)) : ∃ i, ¬ (X.induce (A i)).Colorable n := by
  classical
  by_contra! hcon
  refine h ?_
  choose i hi using hS
  let c := fun i => (hcon i).some
  have h1 : (X.induce S).Coloring (ι × Fin n) :=
    Coloring.mk (fun x => (i x.1 x.2, c _ ⟨x.1, hi x.1 x.2⟩)) fun {x y} hxy he => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      simp only at h1 h2
      have key : ∀ (j j' : ι) (hj : x.1 ∈ A j) (hj' : y.1 ∈ A j'), j = j' →
          c j ⟨x.1, hj⟩ = c j' ⟨y.1, hj'⟩ → False := by
        rintro j _ hj hj' rfl h
        exact (c j).valid (show (X.induce (A j)).Adj ⟨x.1, hj⟩ ⟨y.1, hj'⟩ from hxy) h
      exact key _ _ _ _ h1 h2
  simpa using h1.colorable

/-- If the edges of a graph belong to two graphs with `n`-colourable restrictions, then the restriction
of the graph is `n²`-colourable. -/
theorem colorable_of_adj_or {V : Type*} {X X₁ X₂ : SimpleGraph V} {S : Set V} {n : ℕ}
    (h : ∀ x y, X.Adj x y → X₁.Adj x y ∨ X₂.Adj x y) (h₁ : (X₁.induce S).Colorable n)
    (h₂ : (X₂.induce S).Colorable n) : (X.induce S).Colorable (n * n) := by
  have h1 : (X.induce S).Coloring (Fin n × Fin n) :=
    Coloring.mk (fun x => (h₁.some x, h₂.some x)) fun {x y} hxy he => by
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 he
      rcases h x y hxy with h5 | h5
      · exact h₁.some.valid (show (X₁.induce S).Adj x y from h5) h3
      · exact h₂.some.valid (show (X₂.induce S).Adj x y from h5) h4
  simpa using h1.colorable

theorem colorable_induce_mono {V : Type*} {X : SimpleGraph V} {S S' : Set V} {n : ℕ} (h : S ⊆ S')
    (hc : (X.induce S').Colorable n) : (X.induce S).Colorable n :=
  hc.of_hom (X.induceHomOfLE h).toHom

open Classical in
/-- A set that induces a graph that is not `(D+1)`-colourable has a subset that spans more than
`D / 2` edges per vertex. -/
theorem exists_dense_of_not_colorable {V : Type*} [Fintype V] {X : SimpleGraph V} {S : Set V}
    {D : ℕ} (h : ¬ (X.induce S).Colorable (D + 1)) : ∃ Z : Finset V, (Z : Set V) ⊆ S ∧
      D * Z.card < ((Z ×ˢ Z).filter fun p => X.Adj p.1 p.2).card := by
  by_contra! hcon
  have key : ∀ n, ∀ Z : Finset V, Z.card = n → (Z : Set V) ⊆ S →
      ∃ c : V → Fin (D + 1), ∀ x ∈ Z, ∀ y ∈ Z, X.Adj x y → c x ≠ c y := by
    intro n
    induction n with
    | zero =>
      intro Z hZ _
      rw [card_eq_zero.1 hZ]
      exact ⟨fun _ => 0, by simp⟩
    | succ n ih =>
      intro Z hZ hZS
      have h1 := hcon Z hZS
      obtain ⟨v, hv, hd⟩ : ∃ v ∈ Z, (Z.filter fun y => X.Adj v y).card ≤ D := by
        by_contra! hd
        have h2 : ((Z ×ˢ Z).filter fun p => X.Adj p.1 p.2).card =
            ∑ x ∈ Z, (Z.filter fun y => X.Adj x y).card := by
          simp_rw [card_filter]
          rw [sum_product]
        have h3 := card_nsmul_le_sum Z (fun x => (Z.filter fun y => X.Adj x y).card) (D + 1) hd
        rw [← h2, hZ, smul_eq_mul] at h3
        rw [hZ] at h1
        nlinarith
      obtain ⟨c, hc⟩ := ih (Z.erase v) (by rw [card_erase_of_mem hv, hZ]; rfl)
        (fun x hx => hZS (mem_of_mem_erase hx))
      obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin (D + 1))),
          j ∉ (Z.filter fun y => X.Adj v y).image c :=
        exists_mem_notMem_of_card_lt_card (by
          rw [card_univ, Fintype.card_fin]
          exact Nat.lt_succ_of_le (card_image_le.trans hd))
      have hj' : ∀ y ∈ Z, X.Adj v y → c y ≠ j := fun y hy hvy h =>
        hj (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hvy⟩, h⟩)
      refine ⟨Function.update c v j, fun x hx y hy hxy => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        rw [Function.update_self, Function.update_of_ne hxy.ne']
        exact (hj' y hy hxy).symm
      · by_cases hyv : y = v
        · subst hyv
          rw [Function.update_self, Function.update_of_ne hxv]
          exact hj' x hx hxy.symm
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hxy
  obtain ⟨c, hc⟩ := key _ (univ.filter (· ∈ S)) rfl (by intro x; simp)
  exact h ⟨Coloring.mk (fun x => c x.1) fun {x y} hxy => hc x.1 (by simp) y.1 (by simp) hxy⟩

/-- The tree lemma for graphs of large chromatic number. -/
theorem exists_tree {U : Type} [Fintype U] {T : SimpleGraph U} {s : U → Bool} (hT : T.IsTree)
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ (V Ω : Type) [Fintype V] [Fintype Ω] [Nonempty Ω]
      (X : SimpleGraph V) (S : Set V) (K : V → V → Finset Ω),
      (∀ x ∈ S, ∀ y ∈ S, X.Adj x y → c * Fintype.card Ω ≤ (K x y).card) →
      ¬ (X.induce S).Colorable C →
      ∃ φ : U → V, Function.Injective φ ∧ (∀ v, φ v ∈ S) ∧ ∃ R : Finset Ω,
        c' * Fintype.card Ω ≤ R.card ∧
          ∀ u v, T.Adj u v → s u = false → X.Adj (φ u) (φ v) ∧ R ⊆ K (φ u) (φ v) := by
  classical
  obtain ⟨D, c', hc', h⟩ := treeGood_of_isTree _ U T s rfl hT hs c hc
  refine ⟨D + 1, c', hc', fun V Ω _ _ _ X S K hK hX => ?_⟩
  obtain ⟨Z, hZS, hZ⟩ := exists_dense_of_not_colorable hX
  have hcard : ((Z ×ˢ Z).filter fun p => X.Adj p.1 p.2).card =
      (univ.filter fun p : Z × Z => X.Adj p.1 p.2).card := by
    symm
    refine card_bij (fun p _ => (p.1.1, p.2.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
      fun p hp => ?_
    · simpa using hp
    · rw [Prod.ext_iff] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · simp only [mem_filter, mem_product] at hp
      exact ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), by simpa using hp.2, rfl⟩
  obtain ⟨φ, hφ, R, hR, h1⟩ := h Z Ω (univ.filter fun p : Z × Z => X.Adj p.1 p.2)
    (fun x y => K x y) (fun x y hxy h => (by simpa using hxy : X.Adj x.1 y.1).ne (congrArg _ h))
    (fun x y hxy => hK x (hZS x.2) y (hZS y.2) (by simpa using hxy))
    (by rw [← hcard, Fintype.card_coe]; exact hZ)
  exact ⟨fun u => φ u, fun u v h => hφ (Subtype.ext h), fun v => hZS (φ v).2, R, hR,
    fun u v huv hu => ⟨by simpa using (h1 u v huv hu).1, (h1 u v huv hu).2⟩⟩

/-! ## Projections -/

theorem card_filter_apply_mem {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] (i : κ)
    (A : Finset Ω) [DecidablePred fun f : κ → Ω => f i ∈ A] :
    (univ.filter fun f : κ → Ω => f i ∈ A).card * Fintype.card Ω =
      A.card * Fintype.card Ω ^ Fintype.card κ := by
  have h1 : (univ.filter fun f : κ → Ω => f i ∈ A) =
      Fintype.piFinset (Function.update (fun _ => univ) i A) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h j => ?_, fun h => by simpa using h i⟩
    by_cases hj : j = i
    · subst hj; simpa using h
    · simp [Function.update_of_ne hj]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ j, (Function.update (fun _ => (univ : Finset Ω)) i A j).card =
      Function.update (fun _ => Fintype.card Ω) i A.card j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp_rw [h2]
  rw [prod_update_of_mem (mem_univ i), prod_const, mul_assoc, ← pow_succ]
  congr 2
  rw [card_sdiff_of_subset (subset_univ _), card_singleton, card_univ]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)

/-- A projection of a set of density `c` to one coordinate has density at least `c`. -/
theorem density_proj {κ Ω Ω' : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [Nonempty Ω] [Fintype Ω']
    [Nonempty Ω'] {R : Finset ((κ → Ω) × Ω')} {c : ℝ}
    (hR : c * Fintype.card ((κ → Ω) × Ω') ≤ R.card) (i : κ) (A : Finset Ω)
    (hA : ∀ p ∈ R, p.1 i ∈ A) : c * Fintype.card Ω ≤ A.card := by
  classical
  have h1 : R ⊆ (univ.filter fun f : κ → Ω => f i ∈ A) ×ˢ univ := fun p hp => by
    simpa using hA p hp
  have h2 : (R.card : ℝ) * Fintype.card Ω ≤
      A.card * (Fintype.card Ω : ℝ) ^ Fintype.card κ * Fintype.card Ω' := by
    have h3 := Nat.mul_le_mul_right (Fintype.card Ω) (card_le_card h1)
    rw [card_product, card_univ, mul_right_comm, card_filter_apply_mem] at h3
    exact_mod_cast h3
  rw [Fintype.card_prod, Fintype.card_fun] at hR
  push_cast at hR
  have h4 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h5 : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
  have h6 : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ Fintype.card κ * Fintype.card Ω' := by positivity
  refine le_of_mul_le_mul_right ?_ h6
  calc _ = c * (Fintype.card Ω ^ Fintype.card κ * Fintype.card Ω') * Fintype.card Ω := by ring
    _ ≤ R.card * Fintype.card Ω := by gcongr
    _ ≤ _ := h2
    _ = _ := by ring

theorem density_proj_snd {Ω Ω' : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω']
    {R : Finset (Ω × Ω')} {c : ℝ} (hR : c * Fintype.card (Ω × Ω') ≤ R.card) (A : Finset Ω')
    (hA : ∀ p ∈ R, p.2 ∈ A) : c * Fintype.card Ω' ≤ A.card := by
  have h1 : R ⊆ univ ×ˢ A := fun p hp => by simpa using hA p hp
  have h2 : (R.card : ℝ) ≤ Fintype.card Ω * A.card := by
    have := card_le_card h1
    rw [card_product, card_univ] at this
    exact_mod_cast this
  rw [Fintype.card_prod] at hR
  push_cast at hR
  have h4 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ h4
  linarith

/-! ## One step -/

section Step

variable {U : Type} [Fintype U]

open Classical in
/-- The part of `Λ` that belongs to the sets of all vertices of the part `b` of the tree `φ`. -/
noncomputable def side {V Ω : Type} (N : V → Finset Ω) (s : U → Bool) (φ : U → V) (Λ : Finset Ω)
    (b : Bool) : Finset Ω := Λ.filter fun ω => ∀ v, s v = b → ω ∈ N (φ v)

open Classical in
/-- The elements of `Γ` that belong to the sets of all vertices of the tree `φ`. -/
noncomputable def joint {V Ω : Type} (M : V → Finset Ω) (φ : U → V) (Γ : Finset Ω) : Finset Ω :=
  Γ.filter fun ω => ∀ v, ω ∈ M (φ v)

theorem mem_side {V Ω : Type} {N : V → Finset Ω} {s : U → Bool} {φ : U → V} {Λ : Finset Ω}
    {b : Bool} {ω : Ω} : ω ∈ side N s φ Λ b ↔ ω ∈ Λ ∧ ∀ v, s v = b → ω ∈ N (φ v) := by
  simp [side]

theorem mem_joint {V Ω : Type} {M : V → Finset Ω} {φ : U → V} {Γ : Finset Ω} {ω : Ω} :
    ω ∈ joint M φ Γ ↔ ω ∈ Γ ∧ ∀ v, ω ∈ M (φ v) := by
  simp [joint]

/-- One round: there is a tree with large regions, and one of three subgraphs still has large
chromatic number: the edges and vertices with a positive proportion in all regions, the vertices with
a small proportion in one region of `Ω`, or the edges with a small proportion in the region of `Ω'`. -/
theorem shatter_round {T : SimpleGraph U} {s : U → Bool} (hT : T.IsTree) [Nontrivial U]
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) (κ : Type) [Fintype κ] {d : ℝ} (hd : 0 < d) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, ∀ n : ℕ, ∃ C : ℕ, ∀ (V Ω Ω' : Type) [Fintype V]
      [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] [DecidableEq Ω] [DecidableEq Ω']
      (N : V → Finset Ω) (M : V → Finset Ω')
      (X : SimpleGraph V) (S : Set V) (Λ : κ → Finset Ω) (Γ : Finset Ω'),
      (∀ x ∈ S, ∀ k, d / 2 * Fintype.card Ω ≤ (N x ∩ Λ k).card) →
      (∀ x ∈ S, ∀ y ∈ S, X.Adj x y → d / 2 * Fintype.card Ω' ≤ (M x ∩ M y ∩ Γ).card) →
      ¬ (X.induce S).Colorable C →
      ∃ φ : U → V, Function.Injective φ ∧ (∀ v, φ v ∈ S) ∧
        (∀ u v, T.Adj u v → X.Adj (φ u) (φ v)) ∧
        c₀ * Fintype.card Ω' ≤ (joint M φ Γ).card ∧
        (∀ k b, c₀ * Fintype.card Ω ≤ (side N s φ (Λ k) b).card) ∧
        ((∃ S' ⊆ S, (∀ v, φ v ∉ S') ∧ (∃ X' ≤ X, ¬ (X'.induce S').Colorable n ∧
            ∀ x y, X'.Adj x y → c₁ * Fintype.card Ω' ≤ (M x ∩ M y ∩ joint M φ Γ).card) ∧
          ∀ x ∈ S', ∀ k b, c₁ * Fintype.card Ω ≤ (N x ∩ side N s φ (Λ k) b).card) ∨
        (∃ k b, ¬ (X.induce {x | x ∈ S ∧
          ((N x ∩ side N s φ (Λ k) b).card : ℝ) < c₁ * Fintype.card Ω}).Colorable n) ∨
        ∃ X' ≤ X, ¬ (X'.induce S).Colorable n ∧
          ∀ x y, X'.Adj x y → ((M x ∩ M y ∩ joint M φ Γ).card : ℝ) < c₁ * Fintype.card Ω') := by
  classical
  obtain ⟨C₀, c₀, hc₀, h⟩ := exists_tree hT hs
    (c := (d / 2) ^ Fintype.card (κ × Bool) * (d / 2)) (by positivity)
  refine ⟨c₀, hc₀, fun c₁ n => ?_⟩
  let n₁ := max (n * n) (Fintype.card U)
  refine ⟨max C₀ (Fintype.card (Option (Option (κ × Bool))) * n₁), ?_⟩
  intro V Ω Ω' _ _ _ _ _ _ _ N M X S Λ Γ hN hM hX
  -- the sets on the edges
  let K : V → V → Finset ((κ × Bool → Ω) × Ω') := fun x y =>
    (Fintype.piFinset fun i : κ × Bool => N (if i.2 then y else x) ∩ Λ i.1) ×ˢ (M x ∩ M y ∩ Γ)
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  obtain ⟨φ, hφ, hφS, R, hR, h1⟩ := h V ((κ × Bool → Ω) × Ω') X S K (fun x hx y hy hxy => by
    simp only [K]
    have h0 : Fintype.card ((κ × Bool → Ω) × Ω') =
        Fintype.card Ω ^ Fintype.card (κ × Bool) * Fintype.card Ω' := by
      rw [Fintype.card_prod (κ × Bool → Ω), Fintype.card_fun]
    rw [card_product, Fintype.card_piFinset, h0, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_prod]
    have h2 : ((d / 2) * Fintype.card Ω) ^ Fintype.card (κ × Bool) ≤
        ∏ i : κ × Bool, ((N (if i.2 then y else x) ∩ Λ i.1).card : ℝ) := by
      rw [← Finset.card_univ (α := κ × Bool), ← prod_const]
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      split_ifs
      · exact hN y hy _
      · exact hN x hx _
    calc _ = ((d / 2) * Fintype.card Ω) ^ Fintype.card (κ × Bool) * (d / 2 * Fintype.card Ω') := by
          rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul h2 (hM x hx y hy hxy) (by positivity)
          (prod_nonneg fun _ _ => Nat.cast_nonneg _))
    fun h => hX (h.mono (le_max_left _ _))
  -- every vertex of the tree lies on an edge
  have hv : ∀ v, ∃ u, T.Adj v u := fun v => hT.1.preconnected.exists_adj_of_nontrivial v
  have hedge : ∀ u v, T.Adj u v → ∀ p ∈ R, ∀ k,
      p.1 (k, s u) ∈ N (φ u) ∧ p.1 (k, s u) ∈ Λ k ∧ p.2 ∈ M (φ u) := by
    intro u v huv p hp k
    have h2 := hs u v huv
    cases hu : s u with
    | false =>
      have h3 := (h1 u v huv hu).2 hp
      simp only [K, mem_product, Fintype.mem_piFinset, mem_inter] at h3
      have h4 := h3.1 (k, false)
      exact ⟨by simpa using h4.1, h4.2, h3.2.1.1⟩
    | true =>
      have h3 := (h1 v u huv.symm (by rw [hu] at h2; simpa using h2.symm)).2 hp
      simp only [K, mem_product, Fintype.mem_piFinset, mem_inter] at h3
      have h4 := h3.1 (k, true)
      exact ⟨by simpa using h4.1, h4.2, h3.2.1.2⟩
  have hjoint : ∀ p ∈ R, p.2 ∈ joint M φ Γ := by
    intro p hp
    refine mem_joint.2 ⟨?_, fun u => ?_⟩
    · obtain ⟨u⟩ := hT.1.nonempty
      obtain ⟨v, huv⟩ := hv u
      have h2 := hs u v huv
      have h3 : p ∈ K (φ u) (φ v) ∨ p ∈ K (φ v) (φ u) := by
        cases hu : s u with
        | false => exact .inl ((h1 u v huv hu).2 hp)
        | true => exact .inr ((h1 v u huv.symm (by rw [hu] at h2; simpa using h2.symm)).2 hp)
      rcases h3 with h3 | h3 <;> exact (mem_inter.1 (mem_product.1 h3).2).2
    obtain ⟨v, huv⟩ := hv u
    cases hu : s u with
    | false =>
      have h3 := (h1 u v huv hu).2 hp
      simp only [K, mem_product, mem_inter] at h3
      exact h3.2.1.1
    | true =>
      have h3 := (h1 v u huv.symm (by
        have := hs u v huv; rw [hu] at this; simpa using this.symm)).2 hp
      simp only [K, mem_product, mem_inter] at h3
      exact h3.2.1.2
  have hadj : ∀ u v, T.Adj u v → X.Adj (φ u) (φ v) := by
    intro u v huv
    have h2 := hs u v huv
    cases hu : s u with
    | false => exact (h1 u v huv hu).1
    | true => exact (h1 v u huv.symm (by rw [hu] at h2; simpa using h2.symm)).1.symm
  have hside : ∀ k b, ∀ p ∈ R, p.1 (k, b) ∈ side N s φ (Λ k) b := by
    intro k b p hp
    have hb : ∃ u, s u = b := by
      obtain ⟨u⟩ := hT.1.nonempty
      obtain ⟨v, huv⟩ := hv u
      have := hs u v huv
      by_cases h : s u = b
      · exact ⟨u, h⟩
      · exact ⟨v, by rw [Bool.eq_not_of_ne this.symm, Bool.eq_not_of_ne h, Bool.not_not]⟩
    obtain ⟨u, rfl⟩ := hb
    obtain ⟨v, huv⟩ := hv u
    refine mem_side.2 ⟨(hedge u v huv p hp k).2.1, fun u' hu' => ?_⟩
    obtain ⟨v', huv'⟩ := hv u'
    have := (hedge u' v' huv' p hp k).1
    rwa [hu'] at this
  refine ⟨φ, hφ, hφS, hadj, density_proj_snd hR _ hjoint,
    fun k b => density_proj hR (k, b) _ (hside k b), ?_⟩
  -- the cover of `S`
  let A : Option (Option (κ × Bool)) → Set V := fun i => match i with
    | none => Set.range φ
    | some none => {x | x ∈ S ∧ x ∉ Set.range φ ∧
        ∀ k b, c₁ * Fintype.card Ω ≤ (N x ∩ side N s φ (Λ k) b).card}
    | some (some (k, b)) => {x | x ∈ S ∧
        ((N x ∩ side N s φ (Λ k) b).card : ℝ) < c₁ * Fintype.card Ω}
  obtain ⟨i, hi⟩ := exists_not_colorable_of_cover (n := n₁) A (fun x hx => by
    by_cases h2 : x ∈ Set.range φ
    · exact ⟨none, h2⟩
    by_cases h3 : ∀ k b, c₁ * Fintype.card Ω ≤ (N x ∩ side N s φ (Λ k) b).card
    · exact ⟨some none, hx, h2, h3⟩
    · push Not at h3
      obtain ⟨k, b, h3⟩ := h3
      exact ⟨some (some (k, b)), hx, h3⟩) fun h => hX (h.mono (le_max_right _ _))
  rcases i with - | - | ⟨k, b⟩
  · exfalso
    have : Fintype (A none) := Fintype.ofFinite _
    refine hi ((X.induce (A none)).colorable_of_fintype.mono ?_)
    refine le_trans ?_ (le_max_right _ _)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := U)]
    exact Finite.card_range_le φ
  · let X₁ : SimpleGraph V :=
      { Adj := fun x y => X.Adj x y ∧
          c₁ * Fintype.card Ω' ≤ (M x ∩ M y ∩ joint M φ Γ).card
        symm := ⟨fun x y h => ⟨h.1.symm, by rw [inter_comm (M y)]; exact h.2⟩⟩
        loopless := ⟨fun x h => h.1.ne rfl⟩ }
    let X₂ : SimpleGraph V :=
      { Adj := fun x y => X.Adj x y ∧
          ((M x ∩ M y ∩ joint M φ Γ).card : ℝ) < c₁ * Fintype.card Ω'
        symm := ⟨fun x y h => ⟨h.1.symm, by rw [inter_comm (M y)]; exact h.2⟩⟩
        loopless := ⟨fun x h => h.1.ne rfl⟩ }
    by_cases h2 : (X₁.induce (A (some none))).Colorable n
    · refine .inr (.inr ⟨X₂, fun x y h => h.1, fun h3 => hi ?_, fun x y h => h.2⟩)
      refine (colorable_of_adj_or (X₁ := X₁) (X₂ := X₂) (fun x y hxy => ?_) h2
        (colorable_induce_mono (fun x hx => hx.1) h3)).mono (le_max_left _ _)
      exact (le_or_gt _ _).imp (fun h => ⟨hxy, h⟩) fun h => ⟨hxy, h⟩
    · exact .inl ⟨_, fun x hx => hx.1, fun v hv => hv.2.1 ⟨v, rfl⟩,
        ⟨X₁, fun x y h => h.1, h2, fun x y h => h.2⟩, fun x hx => hx.2.2⟩
  · exact .inr (.inl ⟨k, b, fun h => hi (h.mono ((Nat.le_mul_self n).trans (le_max_left _ _)))⟩)

/-- One tree, a subgraph of large chromatic number, and a positive proportion of all new regions for
its edges and vertices. The number `m` bounds the number of rounds. -/
theorem shatter_step_aux {T : SimpleGraph U} {s : U → Bool} (hT : T.IsTree) [Nontrivial U]
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) (κ : Type) [Fintype κ] {d : ℝ} (hd : 0 < d) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → ∀ n m : ℕ, ∃ C : ℕ, ∀ (V Ω Ω' : Type) [Fintype V]
      [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] [DecidableEq Ω] [DecidableEq Ω']
      (N : V → Finset Ω) (M : V → Finset Ω')
      (X : SimpleGraph V) (S : Set V) (Λ : κ → Finset Ω) (Γ : Finset Ω'),
      (∀ x ∈ S, ∀ k, (d / 2 + m * c₁) * Fintype.card Ω ≤ (N x ∩ Λ k).card) →
      (∀ x ∈ S, ∀ y ∈ S, X.Adj x y →
        (d / 2 + m * c₁) * Fintype.card Ω' ≤ (M x ∩ M y ∩ Γ).card) →
      (∑ k, ((Λ k).card : ℝ)) * Fintype.card Ω' + Γ.card * Fintype.card Ω ≤
        m * (c₀ * Fintype.card Ω * Fintype.card Ω') →
      ¬ (X.induce S).Colorable C →
      ∃ φ : U → V, Function.Injective φ ∧ (∀ v, φ v ∈ S) ∧
        (∀ u v, T.Adj u v → X.Adj (φ u) (φ v)) ∧
        c₀ * Fintype.card Ω' ≤ (joint M φ Γ).card ∧
        (∀ k b, c₀ * Fintype.card Ω ≤ (side N s φ (Λ k) b).card) ∧
        ∃ S' ⊆ S, (∀ v, φ v ∉ S') ∧ (∃ X' ≤ X, ¬ (X'.induce S').Colorable n ∧
            ∀ x y, X'.Adj x y → c₁ * Fintype.card Ω' ≤ (M x ∩ M y ∩ joint M φ Γ).card) ∧
          ∀ x ∈ S', ∀ k b, c₁ * Fintype.card Ω ≤ (N x ∩ side N s φ (Λ k) b).card := by
  classical
  obtain ⟨c₀, hc₀, h⟩ := shatter_round hT hs κ hd
  refine ⟨c₀, hc₀, fun c₁ hc₁ n m => ?_⟩
  have hsub : ∀ {V Ω : Type} (N : V → Finset Ω) (φ : U → V) (Λ : Finset Ω) b,
      side N s φ Λ b ⊆ Λ := fun N φ Λ b ω hω => (mem_side.1 hω).1
  have hsub' : ∀ {V Ω : Type} (M : V → Finset Ω) (φ : U → V) (Γ : Finset Ω),
      joint M φ Γ ⊆ Γ := fun M φ Γ ω hω => (mem_joint.1 hω).1
  induction m with
  | zero =>
    obtain ⟨C, h⟩ := h c₁ n
    refine ⟨C, fun V Ω Ω' _ _ _ _ _ _ _ N M X S Λ Γ hN hM hΛ hX => ?_⟩
    have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hn' : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
    obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := h V Ω Ω' N M X S Λ Γ
      (by simpa using hN) (by simpa using hM) hX
    exfalso
    have h7 : (0 : ℝ) ≤ ∑ k, ((Λ k).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h8 : ((joint M φ Γ).card : ℝ) ≤ Γ.card := by exact_mod_cast card_le_card (hsub' M φ Γ)
    have h9 : 0 < c₀ * Fintype.card Ω' := by positivity
    have h10 : (0 : ℝ) < Γ.card * Fintype.card Ω := mul_pos (by linarith) hn
    rw [Nat.cast_zero, zero_mul] at hΛ
    nlinarith [mul_nonneg h7 hn'.le]
  | succ m ih =>
    obtain ⟨C', ih⟩ := ih
    obtain ⟨C, h⟩ := h c₁ (max n C')
    refine ⟨C, fun V Ω Ω' _ _ _ _ _ _ _ N M X S Λ Γ hN hM hΛ hX => ?_⟩
    have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hn' : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
    have hd1 : d / 2 ≤ d / 2 + (m + 1 : ℕ) * c₁ := le_add_of_nonneg_right (by positivity)
    have hd2 : d / 2 + m * c₁ ≤ d / 2 + (m + 1 : ℕ) * c₁ := by push_cast; linarith
    obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := h V Ω Ω' N M X S Λ Γ
      (fun x hx k => le_trans (by gcongr) (hN x hx k))
      (fun x hx y hy hxy => le_trans (by gcongr) (hM x hx y hy hxy)) hX
    rcases h6 with ⟨S', h6, h7, ⟨X', h8, h9, h10⟩, h11⟩ | ⟨k, b, h6⟩ | ⟨X', h6, h7, h8⟩
    · exact ⟨φ, h1, h2, h3, h4, h5, S', h6, h7,
        ⟨X', h8, fun h => h9 (h.mono (le_max_left _ _)), h10⟩, h11⟩
    · -- remove the region from `Λ k`
      set S₁ : Set V := {x | x ∈ S ∧
          ((N x ∩ side N s φ (Λ k) b).card : ℝ) < c₁ * Fintype.card Ω} with hS₁
      let Λ' := Function.update Λ k (Λ k \ side N s φ (Λ k) b)
      have hΛ' : ∀ j, Λ' j ⊆ Λ j := by
        intro j
        by_cases hj : j = k
        · subst hj; simp only [Λ', Function.update_self]; exact sdiff_subset
        · simp only [Λ', Function.update_of_ne hj]; exact Subset.rfl
      have hmono : ∀ (φ' : U → V) j b, side N s φ' (Λ' j) b ⊆ side N s φ' (Λ j) b :=
        fun φ' j b ω hω => mem_side.2 ⟨hΛ' j (mem_side.1 hω).1, (mem_side.1 hω).2⟩
      have a1 : ∀ x ∈ S₁, ∀ j, (d / 2 + m * c₁) * Fintype.card Ω ≤ (N x ∩ Λ' j).card := by
        intro x hx j
        have h7 := hN x hx.1 j
        push_cast at h7
        by_cases hj : j = k
        · subst hj
          have h8 : N x ∩ Λ j ⊆ (N x ∩ Λ' j) ∪ (N x ∩ side N s φ (Λ j) b) := by
            intro ω hω
            simp only [Λ', Function.update_self, mem_union, mem_inter, mem_sdiff] at hω ⊢
            tauto
          have h9 : ((N x ∩ Λ j).card : ℝ) ≤ (N x ∩ Λ' j).card +
              (N x ∩ side N s φ (Λ j) b).card := by
            exact_mod_cast (card_le_card h8).trans (card_union_le _ _)
          have := hx.2
          linarith
        · simp only [Λ', Function.update_of_ne hj]
          refine le_trans ?_ h7
          gcongr
          linarith
      have a2 : (∑ j, ((Λ' j).card : ℝ)) * Fintype.card Ω' + Γ.card * Fintype.card Ω ≤
          m * (c₀ * Fintype.card Ω * Fintype.card Ω') := by
        have h7 : ((Λ' k).card : ℝ) + (side N s φ (Λ k) b).card = (Λ k).card := by
          simp only [Λ', Function.update_self]
          exact_mod_cast card_sdiff_add_card_eq_card (hsub N φ (Λ k) b)
        have h8 : ∑ j, ((Λ' j).card : ℝ) + (side N s φ (Λ k) b).card ≤ ∑ j, ((Λ j).card : ℝ) := by
          rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k)]
          have : ∑ j ∈ univ.erase k, ((Λ' j).card : ℝ) ≤ ∑ j ∈ univ.erase k, ((Λ j).card : ℝ) :=
            sum_le_sum fun j _ => by exact_mod_cast card_le_card (hΛ' j)
          linarith
        have h9 := h5 k b
        push_cast at hΛ
        nlinarith [mul_le_mul_of_nonneg_right (h9.trans (le_sub_iff_add_le'.2 h8)) hn'.le]
      obtain ⟨φ', g1, g2, g3, g4, g4', S', g5, g6, g7, g8⟩ := ih V Ω Ω' N M X S₁ Λ' Γ a1
        (fun x hx y hy hxy => le_trans (by gcongr) (hM x hx.1 y hy.1 hxy)) a2
        fun h => h6 (h.mono (le_max_right _ _))
      exact ⟨φ', g1, fun v => (g2 v).1, g3, g4,
          fun j b => (g4' j b).trans (by exact_mod_cast card_le_card (hmono φ' j b)),
          S', fun x hx => (g5 hx).1, g6, g7, fun x hx j b => (g8 x hx j b).trans
            (by exact_mod_cast card_le_card (inter_subset_inter_left (hmono φ' j b)))⟩
    · -- remove the region from `Γ`
      let Γ' := Γ \ joint M φ Γ
      have hmono : ∀ φ' : U → V, joint M φ' Γ' ⊆ joint M φ' Γ := fun φ' ω hω =>
        mem_joint.2 ⟨sdiff_subset (mem_joint.1 hω).1, (mem_joint.1 hω).2⟩
      have a1 : ∀ x ∈ S, ∀ y ∈ S, X'.Adj x y →
          (d / 2 + m * c₁) * Fintype.card Ω' ≤ (M x ∩ M y ∩ Γ').card := by
        intro x hx y hy hxy
        have h9 := hM x hx y hy (h6 hxy)
        push_cast at h9
        have h10 : M x ∩ M y ∩ Γ ⊆ (M x ∩ M y ∩ Γ') ∪ (M x ∩ M y ∩ joint M φ Γ) := by
          intro ω hω
          simp only [Γ', mem_union, mem_inter, mem_sdiff] at hω ⊢
          tauto
        have h11 : ((M x ∩ M y ∩ Γ).card : ℝ) ≤ (M x ∩ M y ∩ Γ').card +
            (M x ∩ M y ∩ joint M φ Γ).card := by
          exact_mod_cast (card_le_card h10).trans (card_union_le _ _)
        have := h8 x y hxy
        linarith
      have a2 : (∑ j, ((Λ j).card : ℝ)) * Fintype.card Ω' + Γ'.card * Fintype.card Ω ≤
          m * (c₀ * Fintype.card Ω * Fintype.card Ω') := by
        have h9 : (Γ'.card : ℝ) + (joint M φ Γ).card = Γ.card := by
          exact_mod_cast card_sdiff_add_card_eq_card (hsub' M φ Γ)
        push_cast at hΛ
        nlinarith [mul_le_mul_of_nonneg_right (h4.trans (le_sub_iff_add_le'.2 h9.le)) hn.le]
      obtain ⟨φ', g1, g2, g3, g4, g4', S', g5, g6, ⟨X'', g7, g7', g7''⟩, g8⟩ :=
        ih V Ω Ω' N M X' S Λ Γ' (fun x hx k => le_trans (by gcongr) (hN x hx k)) a1 a2
          fun h => h7 (h.mono (le_max_right _ _))
      exact ⟨φ', g1, g2, fun u v huv => h6 (g3 u v huv),
          g4.trans (by exact_mod_cast card_le_card (hmono φ')), g4', S', g5, g6,
          ⟨X'', g7.trans h6, g7', fun x y hxy => (g7'' x y hxy).trans
            (by exact_mod_cast card_le_card (inter_subset_inter_left (hmono φ')))⟩, g8⟩

/-- One tree, a subgraph of large chromatic number, and a positive proportion of all new regions for
its edges and vertices. -/
theorem shatter_step {T : SimpleGraph U} {s : U → Bool} (hT : T.IsTree) [Nontrivial U]
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) (κ : Type) [Fintype κ] {d : ℝ} (hd : 0 < d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, ∃ C : ℕ, ∀ (V Ω Ω' : Type) [Fintype V]
      [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] [DecidableEq Ω] [DecidableEq Ω']
      (N : V → Finset Ω) (M : V → Finset Ω')
      (X : SimpleGraph V) (S : Set V) (Λ : κ → Finset Ω) (Γ : Finset Ω'),
      (∀ x ∈ S, ∀ k, d * Fintype.card Ω ≤ (N x ∩ Λ k).card) →
      (∀ x ∈ S, ∀ y ∈ S, X.Adj x y → d * Fintype.card Ω' ≤ (M x ∩ M y ∩ Γ).card) →
      ¬ (X.induce S).Colorable C →
      ∃ φ : U → V, Function.Injective φ ∧ (∀ v, φ v ∈ S) ∧
        (∀ u v, T.Adj u v → X.Adj (φ u) (φ v)) ∧
        c₁ * Fintype.card Ω' ≤ (joint M φ Γ).card ∧
        (∀ k b, c₁ * Fintype.card Ω ≤ (side N s φ (Λ k) b).card) ∧
        ∃ S' ⊆ S, (∀ v, φ v ∉ S') ∧ (∃ X' ≤ X, ¬ (X'.induce S').Colorable n ∧
            ∀ x y, X'.Adj x y → c₁ * Fintype.card Ω' ≤ (M x ∩ M y ∩ joint M φ Γ).card) ∧
          ∀ x ∈ S', ∀ k b, c₁ * Fintype.card Ω ≤ (N x ∩ side N s φ (Λ k) b).card := by
  obtain ⟨c₀, hc₀, h⟩ := shatter_step_aux hT hs κ hd
  obtain ⟨m, hm⟩ := exists_nat_gt ((Fintype.card κ + 1 : ℝ) / c₀)
  rw [div_lt_iff₀ hc₀] at hm
  have hm0 : (0 : ℝ) < m := by
    by_contra h0
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hm
    linarith [(Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ _)]
  let c₁ := d / (2 * m)
  have hc₁ : 0 < c₁ := by positivity
  have hd' : d / 2 + m * c₁ = d := by simp only [c₁]; field_simp; ring
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, fun n => ?_⟩
  obtain ⟨C, h⟩ := h c₁ hc₁ n m
  refine ⟨C, fun V Ω Ω' _ _ _ _ _ _ _ N M X S Λ Γ hN hM hX => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4, h4', S', h5, h6, ⟨X', h7, h7', h7''⟩, h8⟩ := h V Ω Ω' N M X S Λ Γ
    (by rwa [hd']) (by rwa [hd']) (by
      have h9 : ∑ k, ((Λ k).card : ℝ) ≤ Fintype.card κ * Fintype.card Ω := by
        refine (sum_le_card_nsmul _ _ (Fintype.card Ω : ℝ) fun k _ => by
          exact_mod_cast card_le_univ _).trans ?_
        rw [card_univ, nsmul_eq_mul]
      have h10 : (Γ.card : ℝ) ≤ Fintype.card Ω' := by exact_mod_cast card_le_univ _
      calc _ ≤ (Fintype.card κ * Fintype.card Ω : ℝ) * Fintype.card Ω' +
            Fintype.card Ω' * Fintype.card Ω := by gcongr
        _ = (Fintype.card κ + 1) * (Fintype.card Ω * Fintype.card Ω') := by ring
        _ ≤ m * c₀ * (Fintype.card Ω * Fintype.card Ω') := by gcongr
        _ = _ := by ring) hX
  have hl := min_le_left c₀ c₁
  have hr := min_le_right c₀ c₁
  exact ⟨φ, h1, h2, h3, le_trans (by gcongr) h4, fun k b => le_trans (by gcongr) (h4' k b),
    S', h5, h6, ⟨X', h7, h7', fun x y hxy => le_trans (by gcongr) (h7'' x y hxy)⟩,
    fun x hx k b => le_trans (by gcongr) (h8 x hx k b)⟩

/-- Many trees, with regions `Λ k` and `Γ`. -/
theorem shatter_aux {T : SimpleGraph U} {s : U → Bool} (hT : T.IsTree) [Nontrivial U]
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) (l : ℕ) : ∀ (κ : Type) [Fintype κ] {d : ℝ}, 0 < d →
    ∃ C : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (V Ω Ω' : Type) [Fintype V]
      [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] [DecidableEq Ω] [DecidableEq Ω']
      (N : V → Finset Ω) (M : V → Finset Ω')
      (X : SimpleGraph V) (S : Set V) (Λ : κ → Finset Ω) (Γ : Finset Ω'),
      (∀ x ∈ S, ∀ k, d * Fintype.card Ω ≤ (N x ∩ Λ k).card) →
      (∀ x ∈ S, ∀ y ∈ S, X.Adj x y → d * Fintype.card Ω' ≤ (M x ∩ M y ∩ Γ).card) →
      ¬ (X.induce S).Colorable C →
      ∃ φ : Fin l → U → V, (∀ i j u v, φ i u = φ j v → i = j ∧ u = v) ∧ (∀ i v, φ i v ∈ S) ∧
        (∀ i u v, T.Adj u v → X.Adj (φ i u) (φ i v)) ∧
        (∀ (k : κ) (u : Fin l → Bool), ∃ R ⊆ Λ k, c * Fintype.card Ω ≤ R.card ∧
          ∀ i v, s v = u i → R ⊆ N (φ i v)) ∧
        ∃ R' ⊆ Γ, c * Fintype.card Ω' ≤ R'.card ∧ ∀ i v, R' ⊆ M (φ i v) := by
  classical
  induction l with
  | zero =>
    intro κ _ d hd
    refine ⟨1, d, hd, fun V Ω Ω' _ _ _ _ _ _ _ N M X S Λ Γ hN hM hX => ?_⟩
    have h1 : ∃ x ∈ S, ∃ y ∈ S, X.Adj x y := by
      by_contra! hcon
      exact hX ⟨Coloring.mk (fun _ => 0) fun {x y} hxy => absurd hxy (hcon x.1 x.2 y.1 y.2)⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := h1
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun k _ =>
      ⟨Λ k, Subset.rfl, (hN x hx k).trans ?_, fun i => i.elim0⟩,
      Γ, Subset.rfl, (hM x hx y hy hxy).trans ?_, fun i => i.elim0⟩
    · exact_mod_cast card_le_card inter_subset_right
    · exact_mod_cast card_le_card inter_subset_right
  | succ l ih =>
    intro κ _ d hd
    obtain ⟨c₁, hc₁, h⟩ := shatter_step hT hs κ hd
    obtain ⟨n, c, hc, ih⟩ := ih (κ × Bool) hc₁
    obtain ⟨C, h⟩ := h n
    refine ⟨C, c, hc, fun V Ω Ω' _ _ _ _ _ _ _ N M X S Λ Γ hN hM hX => ?_⟩
    obtain ⟨φ₀, h1, h2, h3, -, -, S', h5, h6, ⟨X', h7, h7', h7''⟩, h8⟩ :=
      h V Ω Ω' N M X S Λ Γ hN hM hX
    obtain ⟨φ, g1, g2, g3, g4, R', g5, g6, g7⟩ := ih V Ω Ω' N M X' S'
      (fun k => side N s φ₀ (Λ k.1) k.2) (joint M φ₀ Γ) (fun x hx k => h8 x hx k.1 k.2)
      (fun x _ y _ hxy => h7'' x y hxy) h7'
    refine ⟨Fin.cons φ₀ φ, ?_, ?_, ?_, fun k u => ?_, R', fun ω hω => (mem_joint.1 (g5 hω)).1,
      g6, ?_⟩
    · intro i j u v
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · exact fun h => ⟨trivial, h1 h⟩
      · exact fun h => absurd (h ▸ g2 j v) (h6 u)
      · exact fun h => absurd (h ▸ g2 i u) (h6 v)
      · exact fun h => ⟨congrArg _ (g1 i j u v h).1, (g1 i j u v h).2⟩
    · intro i v
      refine Fin.cases (h2 v) (fun i => ?_) i
      exact h5 (g2 i v)
    · intro i u v huv
      refine Fin.cases (h3 u v huv) (fun i => ?_) i
      exact h7 (g3 i u v huv)
    · obtain ⟨R, r1, r2, r3⟩ := g4 (k, u 0) (fun i => u i.succ)
      refine ⟨R, fun ω hω => (mem_side.1 (r1 hω)).1, r2, fun i => ?_⟩
      refine Fin.cases (fun v hv ω hω => (mem_side.1 (r1 hω)).2 v hv) (fun i => ?_) i
      exact r3 i
    · intro i v
      refine Fin.cases (fun ω hω => (mem_joint.1 (g5 hω)).2 v) (fun i => ?_) i
      exact g7 i v

/-- The shattering lemma. -/
theorem shatter {T : SimpleGraph U} {s : U → Bool} (hT : T.IsTree) [Nontrivial U]
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) (l : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (V Ω Ω' : Type) [Fintype V]
      [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] [DecidableEq Ω] [DecidableEq Ω']
      (N : V → Finset Ω) (M : V → Finset Ω') (X : SimpleGraph V) (S : Set V),
      (∀ x ∈ S, d * Fintype.card Ω ≤ (N x).card) →
      (∀ x ∈ S, ∀ y ∈ S, X.Adj x y → d * Fintype.card Ω' ≤ (M x ∩ M y).card) →
      ¬ (X.induce S).Colorable C →
      ∃ φ : Fin l → U → V, (∀ i j u v, φ i u = φ j v → i = j ∧ u = v) ∧ (∀ i v, φ i v ∈ S) ∧
        (∀ i u v, T.Adj u v → X.Adj (φ i u) (φ i v)) ∧
        (∀ u : Fin l → Bool, ∃ R : Finset Ω, c * Fintype.card Ω ≤ R.card ∧
          ∀ i v, s v = u i → R ⊆ N (φ i v)) ∧
        ∃ R' : Finset Ω', c * Fintype.card Ω' ≤ R'.card ∧ ∀ i v, R' ⊆ M (φ i v) := by
  obtain ⟨C, c, hc, h⟩ := shatter_aux hT hs l Unit hd
  refine ⟨C, c, hc, fun V Ω Ω' _ _ _ _ _ _ _ N M X S hN hM hX => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4, R', -, h5⟩ := h V Ω Ω' N M X S (fun _ => univ) univ
    (by simpa using hN) (by simpa using hM) hX
  exact ⟨φ, h1, h2, h3, fun u => let ⟨R, _, h⟩ := h4 () u; ⟨R, h⟩, R', h5⟩

end Step

end FoxWigdersonRemovalThresholds
