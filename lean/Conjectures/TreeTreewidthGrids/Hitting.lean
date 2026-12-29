import Conjectures.TreeTreewidthGrids.Glue
import Conjectures.TreeTreewidthGrids.Induced

/-!
# Tree-treewidth and hitting sets

* `treeTreewidth`: the tree-treewidth of a finite graph.
* `exists_hitting_set_of_carrier`: a form of Theorem 2 for complexes that are mapped to the graph by
  means of carriers.
* `exists_hitting_set`: Theorem 2 with a homological hypothesis: the unions need only be connected with
  vanishing first cohomology modulo two.
-/

namespace TreeTreewidthGrids

open SimpleGraph
open NearestNeighbourProducts (TreeDecomposition HasWidthAtMost treewidth treewidth_le_iff)
open scoped Classical

variable {V : Type*}

/-- `G` has a tree-decomposition with a finite tree in which every bag induces a subgraph of treewidth
at most `k`. There is no condition on the sizes of the bags. -/
def HasTreeTreewidthAtMost (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (D : TreeDecomposition G ι),
    ∀ t, treewidth (G.induce {v | v ∈ D.bag t}) ≤ k

/-- The tree-treewidth of a finite graph: the least `k` such that `G` has a tree-decomposition in which
every bag induces a subgraph of treewidth at most `k`. -/
noncomputable def treeTreewidth (G : SimpleGraph V) : ℕ := sInf {k | HasTreeTreewidthAtMost G k}

/-- For finite graphs the minimum in the definition of the tree-treewidth is attained. -/
lemma treeTreewidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    treeTreewidth G ≤ k ↔ HasTreeTreewidthAtMost G k := by
  have hne : {k | HasTreeTreewidthAtMost G k}.Nonempty := by
    obtain ⟨ι, hι, D, -⟩ := NearestNeighbourProducts.hasWidthAtMost_of_card G (Nat.le_succ _)
    have := Fintype.ofFinite ι
    exact ⟨Finset.univ.sup fun t => treewidth (G.induce {v | v ∈ D.bag t}), ι, hι, D, fun t =>
      Finset.le_sup (f := fun t => treewidth (G.induce {v | v ∈ D.bag t})) (Finset.mem_univ t)⟩
  refine ⟨fun h => ?_, fun h => Nat.sInf_le h⟩
  obtain ⟨ι, hι, D, hD⟩ : HasTreeTreewidthAtMost G (treeTreewidth G) := Nat.sInf_mem hne
  exact ⟨ι, hι, D, fun t => (hD t).trans h⟩

/-! ## Subtrees -/

namespace Rooted

variable {ι : Type*} {R : Rooted ι}

lemma IsSubtree.exists_top {A : Set ι} (hA : R.IsSubtree A) :
    ∃ τ ∈ A, (∀ x ∈ A, x ≠ τ → R.Ed A x) ∧ ∀ x ∈ A, x ≠ τ → R.rk τ < R.rk x := by
  obtain ⟨τ, h, hτ⟩ := hA
  refine ⟨τ, h, hτ, ?_⟩
  have key : ∀ n x, R.rk x = n → x ∈ A → x ≠ τ → R.rk τ < R.rk x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hn hx hne
      have h' := hτ x hx hne
      have h1 := R.hpar x h'.2.1
      by_cases h2 : R.par x = τ
      · rwa [h2] at h1
      · exact (ih _ (hn ▸ h1) _ rfl h'.2.2 h2).trans h1
  exact fun x => key _ x rfl

/-- Two subtrees with a common node meet in a subtree. -/
lemma IsSubtree.inter {A B : Set ι} (hA : R.IsSubtree A) (hB : R.IsSubtree B)
    (h : (A ∩ B).Nonempty) : R.IsSubtree (A ∩ B) := by
  obtain ⟨α, -, h1, h2⟩ := hA.exists_top
  obtain ⟨β, -, h3, h4⟩ := hB.exists_top
  obtain ⟨τ, hτ, hmin⟩ : ∃ τ ∈ A ∩ B, ∀ x ∈ A ∩ B, R.rk τ ≤ R.rk x := by
    have hne : (R.rk '' (A ∩ B)).Nonempty := h.image _
    obtain ⟨τ, ht, h⟩ := Nat.sInf_mem hne
    exact ⟨τ, ht, fun x hx => h ▸ Nat.sInf_le ⟨x, hx, rfl⟩⟩
  refine ⟨τ, hτ, fun x hx hne => ?_⟩
  have h5 := hmin x hx
  have hxα : x ≠ α := by rintro rfl; have := h2 τ hτ.1 hne.symm; omega
  have hxβ : x ≠ β := by rintro rfl; have := h4 τ hτ.2 hne.symm; omega
  have h6 := h1 x hx.1 hxα
  exact ⟨hx, h6.2.1, h6.2.2, (h3 x hx.2 hxβ).2.2⟩

end Rooted

/-! ## Hitting sets -/

/-- **Theorem 2, homological form with carriers.** Let `Z i` be complexes on a set `U`, such that the
union of any three of them is connected with vanishing first cohomology modulo two. Let every vertex of
`U` be mapped to a vertex of `G`, and let every edge and every triangle have a carrier in `G`, such that
the carriers are good and increasing. If `C i` contains the carriers of all cells of `Z i`, then at most
`2 k + 2` vertices meet all the sets `C i`, where `k` bounds the tree-treewidth of `G`. -/
theorem exists_hitting_set_of_carrier [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : HasTreeTreewidthAtMost G k) {U : Type*} [Finite U] {I : Type*} (Z : I → Sub (flag U))
    (hZ : ∀ i j l, (((Z i).union (Z j)).union (Z l)).Good) (α : U → V) (P : U × U → Set V)
    (P' : U × U × U → Set V) (C : I → Set V)
    (hP : ∀ i, ∀ e ∈ (Z i).S₁, (ind G (P e)).Conn ∧ α e.1 ∈ P e ∧ α e.2 ∈ P e ∧ P e ⊆ C i)
    (hP' : ∀ i, ∀ g ∈ (Z i).S₂, (ind G (P' g)).Good ∧ (∀ j, P ((flag U).e g j) ⊆ P' g) ∧ P' g ⊆ C i)
    (hC : ∀ i, ∀ u ∈ (Z i).S₀, α u ∈ C i) :
    ∃ W : Finset V, W.card ≤ 2 * k + 2 ∧ ∀ i, ∃ v ∈ W, v ∈ C i := by

  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  obtain ⟨ι, hι, T, hT⟩ := hG
  choose N hN T' hT' using fun t => treewidth_le_iff.1 (hT t)
  obtain ⟨R, hR⟩ := exists_rooted T.isTree
  choose Q hQ using fun t => exists_rooted (T' t).isTree
  let D : Glue := ⟨ι, R, N, Q⟩
  have : Finite D.ι := hι
  have : ∀ t, Finite (D.N t) := hN
  have := Fintype.ofFinite D.V₀
  have := Fintype.ofFinite D.V₁
  have := Fintype.ofFinite D.V₂
  -- the nodes whose bags contain a vertex
  let A : V → ∀ t, Set (D.N t) := fun v t => {a | ∃ h : v ∈ T.bag t, ⟨v, h⟩ ∈ (T' t).bag a}
  have hA : ∀ v t, (A v t).Nonempty → (D.Q t).IsSubtree (A v t) := by
    rintro v t ⟨a, h, -⟩
    have : A v t = {a | (⟨v, h⟩ : {v | v ∈ T.bag t}) ∈ (T' t).bag a} := by
      ext a; exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩
    rw [this]
    exact hQ t _ ((T' t).connected _)
  have hact : ∀ v, Glue.act (D := D) (A v) = {t | v ∈ T.bag t} := by
    intro v
    ext t
    refine ⟨fun ⟨a, h, _⟩ => h, fun h => ?_⟩
    obtain ⟨⟨a, ha⟩⟩ := ((T' t).connected ⟨v, h⟩).nonempty
    exact ⟨a, h, ha⟩
  have hactS : ∀ v, D.R.IsSubtree (Glue.act (D := D) (A v)) := fun v => by
    rw [hact]; exact hR _ (T.connected v)
  -- cliques are contained in bags
  have hclique : ∀ u v w, Near G u v → Near G u w → Near G v w →
      ∃ t a, a ∈ A u t ∧ a ∈ A v t ∧ a ∈ A w t := by
    intro u v w h1 h2 h3
    have hK : ∀ x ∈ ({u, v, w} : Set V), ∀ y ∈ ({u, v, w} : Set V), x ≠ y → G.Adj x y := by
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
      exacts [absurd rfl hne, h1.resolve_left hne, h2.resolve_left hne, h1.symm.resolve_left hne,
        absurd rfl hne, h3.resolve_left hne, h2.symm.resolve_left hne, h3.symm.resolve_left hne,
        absurd rfl hne]
    obtain ⟨t, ht⟩ := T.exists_bag_clique (Set.toFinite _) hK
    obtain ⟨a, ha⟩ := (T' t).exists_bag_clique (K := {x | x.1 ∈ ({u, v, w} : Set V)}) (Set.toFinite _)
      (fun x hx y hy hne => hK x hx y hy fun h => hne (Subtype.ext h))
    have hu := ht u (by simp)
    have hv := ht v (by simp)
    have hw := ht w (by simp)
    exact ⟨t, a, ⟨hu, ha ⟨u, hu⟩ (by simp)⟩, ⟨hv, ha ⟨v, hv⟩ (by simp)⟩, hw, ha ⟨w, hw⟩ (by simp)⟩
  let S : V → Sub D.cells := fun v => Glue.sub (A v)
  have hS : ∀ v, (S v).Good := fun v => Glue.good_sub (hA v) (hactS v)
  have hS2 : ∀ u v, Near G u v → ((S u).inter (S v)).Conn := by
    intro u v h
    refine Glue.conn_inter (hA u) (hA v) (fun t hu hv => (hA u t hu).inter (hA v t hv) ?_)
      ((hactS u).inter (hactS v) ?_)
    · obtain ⟨a, hu, -⟩ := hu
      obtain ⟨b, hv, -⟩ := hv
      obtain ⟨a, ha⟩ := (T' t).exists_bag_clique
        (K := {x | x.1 ∈ ({u, v} : Set V)}) (Set.toFinite _) (by
          rintro ⟨x, hx⟩ (rfl | rfl) ⟨y, hy⟩ (rfl | rfl) hne
          exacts [absurd rfl hne, h.resolve_left fun h => hne (Subtype.ext h),
            h.symm.resolve_left fun h => hne (Subtype.ext h), absurd rfl hne])
      exact ⟨a, ⟨hu, ha _ (by simp)⟩, hv, ha _ (by simp)⟩
    · obtain ⟨t, a, h1, h2, -⟩ := hclique u v v h h (Or.inl rfl)
      exact ⟨t, ⟨a, h1⟩, a, h2⟩
  have hS3 : ∀ u v w, Near G u v → Near G u w → Near G v w →
      (((S u).union (S v)).union (S w)).Good := by
    intro u v w h1 h2 h3
    refine ((hS u).union (hS v) (hS2 u v h1)).union (hS w) ?_
    have : ((S u).union (S v)).inter (S w) = ((S u).inter (S w)).union ((S v).inter (S w)) := by
      ext x <;> exact or_and_right
    rw [this]
    obtain ⟨t, a, hu, hv, hw⟩ := hclique u v w h1 h2 h3
    exact (hS2 u w h2).union (hS2 v w h3) ⟨.tn t a, ⟨hu, hw⟩, hv, hw⟩
  -- the bound for the number of vertices at a point
  have hcard : ∀ t a, (Finset.univ.filter fun v => a ∈ A v t).card ≤ k + 1 := by
    intro t a
    refine le_trans ?_ (hT' t a)
    refine Finset.card_le_card_of_surjOn Subtype.val fun v hv => ?_
    obtain ⟨h, h'⟩ := (Finset.mem_filter.1 hv).2
    exact ⟨⟨v, h⟩, h', rfl⟩
  have hW : ∀ y, (Finset.univ.filter fun v => y ∈ (S v).S₀).card ≤ 2 * k + 2 := by
    rintro (⟨t, a⟩ | ⟨e, a, b⟩ | e)
    · have h1 : k + 1 ≤ 2 * k + 2 := by omega
      refine (Finset.card_le_card fun v hv => ?_).trans ((hcard t a).trans h1)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
    · have h1 := hcard (D.up e) a
      have h2 := hcard e.1 b
      refine (Finset.card_le_card (t := (Finset.univ.filter fun v => a ∈ A v _) ∪
        Finset.univ.filter fun v => b ∈ A v _) fun v hv => ?_).trans
        ((Finset.card_union_le _ _).trans (by omega))
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact (Finset.mem_filter.1 hv).2.2.imp (⟨Finset.mem_univ _, ·⟩) (⟨Finset.mem_univ _, ·⟩)
    · have : (Finset.univ.filter fun v => Glue.V₀.inf e ∈ (S v).S₀) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun v _ h => h
      rw [this]
      exact Nat.zero_le _
  by_contra hcon
  push Not at hcon
  choose z hz using fun y => hcon _ (hW y)
  -- the chain map
  choose f₀ hf₀ using fun v => (hS v).1.1
  have hF1 : ∀ e : V × V, ∃ c : D.V₁ → F,
      (Near G e.1 e.2 → ∀ x, x ∉ (S e.1).S₁ → x ∉ (S e.2).S₁ → c x = 0) ∧
      ∀ b, ∑ x, c x * D.cells.δ b x = b (f₀ e.1) + b (f₀ e.2) := by
    rintro ⟨u, v⟩
    by_cases h : Near G u v
    · obtain ⟨c, hc, hc'⟩ := ((hS u).union (hS v) (hS2 u v h)).1.exists_path
        (Or.inl (hf₀ u)) (Or.inr (hf₀ v))
      exact ⟨c, fun _ x h h' => hc x fun hx => hx.elim h h', hc'⟩
    · obtain ⟨c, -, hc'⟩ := (Glue.good_univ (D := D)).1.exists_path (x := f₀ u) (y := f₀ v) trivial trivial
      exact ⟨c, fun h' => absurd h' h, hc'⟩
  choose f₁ hf₁ hf₁' using hF1
  have hF2 : ∀ g : V × V × V, ∃ c : D.V₂ → F,
      (Near G g.1 g.2.1 → Near G g.1 g.2.2 → Near G g.2.1 g.2.2 →
        ∀ x, x ∉ (S g.1).S₂ → x ∉ (S g.2.1).S₂ → x ∉ (S g.2.2).S₂ → c x = 0) ∧
      ∀ b, ∑ x, c x * D.cells.δ' b x =
        ∑ x, (f₁ (g.2.1, g.2.2) x + f₁ (g.1, g.2.2) x + f₁ (g.1, g.2.1) x) * b x := by
    rintro ⟨u, v, w⟩
    have hcyc : ∀ b, ∑ x, (f₁ (v, w) x + f₁ (u, w) x + f₁ (u, v) x) * D.cells.δ b x = 0 := by
      intro b
      simp only [add_mul, Finset.sum_add_distrib, hf₁']
      grind
    by_cases h : Near G u v ∧ Near G u w ∧ Near G v w
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨c, hc, hc'⟩ := (hS3 u v w h1 h2 h3).exists_disc (fun x hx => by
        have hu : x ∉ (S u).S₁ := fun h => hx (Or.inl (Or.inl h))
        have hv : x ∉ (S v).S₁ := fun h => hx (Or.inl (Or.inr h))
        have hw : x ∉ (S w).S₁ := fun h => hx (Or.inr h)
        change f₁ (v, w) x + f₁ (u, w) x + f₁ (u, v) x = 0
        rw [hf₁ (v, w) h3 x hv hw, hf₁ (u, w) h2 x hu hw, hf₁ (u, v) h1 x hu hv]
        rfl) hcyc
      refine ⟨c, fun _ _ _ x hu hv hw => hc x ?_, hc'⟩
      rintro ((h | h) | h)
      exacts [hu h, hv h, hw h]
    · obtain ⟨c, -, hc'⟩ := (Glue.good_univ (D := D)).exists_disc
        (z := fun x => f₁ (v, w) x + f₁ (u, w) x + f₁ (u, v) x) (fun x hx => absurd trivial hx) hcyc
      exact ⟨c, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h, hc'⟩
  choose f₂ hf₂ hf₂' using hF2
  -- the chain map from the complex on `U`
  have hG1 : ∀ e : U × U, ∃ c : V × V → F,
      ((ind G (P e)).Conn ∧ α e.1 ∈ P e ∧ α e.2 ∈ P e → ∀ x, x ∉ (ind G (P e)).S₁ → c x = 0) ∧
      ∀ b, ∑ x, c x * (flag V).δ b x = b (α e.1) + b (α e.2) := by
    intro e
    by_cases h : (ind G (P e)).Conn ∧ α e.1 ∈ P e ∧ α e.2 ∈ P e
    · obtain ⟨c, hc, hc'⟩ := h.1.exists_path h.2.1 h.2.2
      exact ⟨c, fun _ => hc, hc'⟩
    · refine ⟨Pi.single (α e.1, α e.2) 1, fun h' => absurd h' h, fun b => ?_⟩
      simp [Pi.single_apply, Cells.δ, flag]
  choose g₁ hg₁ hg₁'' using hG1
  have hg₁' : ∀ e b, ∑ x, g₁ e x * (∑ y, f₁ x y * D.cells.δ b y) =
      b (f₀ (α e.1)) + b (f₀ (α e.2)) := by
    intro e b
    simp only [hf₁']
    exact hg₁'' e fun v => b (f₀ v)
  let φ₁ : U × U → D.V₁ → F := fun e y => ∑ x, g₁ e x * f₁ x y
  have hφ₁ : ∀ e (b : D.V₁ → F), ∑ y, φ₁ e y * b y = ∑ x, g₁ e x * ∑ y, f₁ x y * b y := by
    intro e b
    simp only [φ₁, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hG2 : ∀ g : U × U × U, ∃ c : D.V₂ → F,
      ((ind G (P' g)).Good ∧ (∀ j, P ((flag U).e g j) ⊆ P' g) ∧ (∀ j, (ind G (P ((flag U).e g j))).Conn ∧
          α ((flag U).e g j).1 ∈ P ((flag U).e g j) ∧ α ((flag U).e g j).2 ∈ P ((flag U).e g j)) →
        ∀ y, (∀ v ∈ P' g, y ∉ (S v).S₂) → c y = 0) ∧
      ∀ b, ∑ y, c y * D.cells.δ' b y =
        ∑ y, (φ₁ ((flag U).e g 0) y + φ₁ ((flag U).e g 1) y + φ₁ ((flag U).e g 2) y) * b y := by
    intro g
    by_cases h : (ind G (P' g)).Good ∧ (∀ j, P ((flag U).e g j) ⊆ P' g) ∧
        ∀ j, (ind G (P ((flag U).e g j))).Conn ∧ α ((flag U).e g j).1 ∈ P ((flag U).e g j) ∧
          α ((flag U).e g j).2 ∈ P ((flag U).e g j)
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨w, hw, hw'⟩ := h1.exists_disc
        (z := fun x => g₁ ((flag U).e g 0) x + g₁ ((flag U).e g 1) x + g₁ ((flag U).e g 2) x)
        (fun x hx => by
          have h4 : ∀ j, g₁ ((flag U).e g j) x = 0 := fun j => hg₁ _ (h3 j) x fun h =>
            hx ⟨⟨h2 j h.1.1, h2 j h.1.2⟩, h.2⟩
          change g₁ _ x + g₁ _ x + g₁ _ x = 0
          rw [h4, h4, h4]
          rfl)
        (fun b => by
          simp only [add_mul, Finset.sum_add_distrib, hg₁'']
          exact (flag U).δ'_δ (fun u => b (α u)) g)
      refine ⟨fun y => ∑ x, w x * f₂ x y, fun _ y hy => ?_, fun b => ?_⟩
      · refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ (ind G (P' g)).S₂
        · obtain ⟨⟨hx1, hx2, hx3⟩, h4, h5, h6⟩ := hx
          rw [hf₂ x h4 h5 h6 y (hy _ hx1) (hy _ hx2) (hy _ hx3), mul_zero]
        · rw [hw x hx, zero_mul]
      · have h4 := hw' fun x => ∑ y, f₁ x y * b y
        simp only [add_mul, Finset.sum_add_distrib, hφ₁] at h4 ⊢
        rw [← h4]
        simp only [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, hf₂']
        simp only [add_mul, Finset.sum_add_distrib]
        rfl
    · obtain ⟨c, -, hc'⟩ := (Glue.good_univ (D := D)).exists_disc
        (z := fun y => φ₁ ((flag U).e g 0) y + φ₁ ((flag U).e g 1) y + φ₁ ((flag U).e g 2) y)
        (fun x hx => absurd trivial hx) (fun b => by
          simp only [add_mul, Finset.sum_add_distrib, hφ₁, hg₁']
          exact (flag U).δ'_δ (fun u => b (f₀ (α u))) g)
      exact ⟨c, fun h' => absurd h' h, hc'⟩
  choose φ₂ hφ₂ hφ₂' using hG2
  have hz' : ∀ y v, y ∈ (S v).S₀ → v ∉ C (z y) := fun y v h =>
    hz y v (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  refine overlap (X := flag U) (Y := D.cells) Glue.good_univ Glue.injective (fun y => Z (z y))
    (fun i j l => hZ _ _ _) (fun u => f₀ (α u)) φ₁ φ₂ (fun e b => by rw [hφ₁]; exact hg₁' e b)
    (fun x c => hφ₂' x c) ?_ ?_ ?_
  · rintro y u hu rfl
    exact hz' _ (α u) (hf₀ _) (hC _ u hu)
  · intro y y₀ hy e he
    obtain ⟨h1, h2, h3, h4⟩ := hP _ e he
    have key : ∀ v ∈ P e, y ∉ (S v).S₁ := fun v hv h => hz' y₀ v (by
      rcases hy with rfl | rfl
      exacts [(S v).hs y h, (S v).ht y h]) (h4 hv)
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ (ind G (P e)).S₁
    · rw [hf₁ x hx.2 y (key _ hx.1.1) (key _ hx.1.2), mul_zero]
    · rw [hg₁ e ⟨h1, h2, h3⟩ x hx, zero_mul]
  · intro y i g hg
    obtain ⟨h1, h2, h3⟩ := hP' _ g hg
    refine hφ₂ g ⟨h1, h2, fun j => ?_⟩ y fun v hv h => hz' _ v ((S v).hp h i) (h3 hv)
    obtain ⟨h4, h5, h6, -⟩ := hP _ _ ((Z _).he g hg j)
    exact ⟨h4, h5, h6⟩

/-- **Theorem 2, homological form.** Let `Z i` be complexes whose edges are edges of `G`. If the union of
any three of them is connected with vanishing first cohomology modulo two, then at most `2 k + 2` vertices
meet all of them, where `k` bounds the tree-treewidth of `G`. -/
theorem exists_hitting_set [Finite V] {G : SimpleGraph V} {k : ℕ} (hG : HasTreeTreewidthAtMost G k)
    {I : Type*} (Z : I → Sub (flag V)) (hadj : ∀ i, ∀ e ∈ (Z i).S₁, Near G e.1 e.2)
    (hZ : ∀ i j l, (((Z i).union (Z j)).union (Z l)).Good) :
    ∃ W : Finset V, W.card ≤ 2 * k + 2 ∧ ∀ i, ∃ v ∈ W, v ∈ (Z i).S₀ := by
  refine exists_hitting_set_of_carrier hG Z hZ id (fun e => {e.2, e.1}) (fun g => {g.2.2, g.2.1, g.1})
    (fun i => (Z i).S₀) (fun i e he => ?_) (fun i g hg => ?_) fun _ _ h => h
  · refine ⟨(good_pair (hadj i e he)).1, Or.inr rfl, Or.inl rfl, ?_⟩
    rintro v (rfl | rfl)
    exacts [(Z i).ht e he, (Z i).hs e he]
  · have he := (Z i).he g hg
    have hp := (Z i).hp hg
    refine ⟨good_triple (hadj _ _ (he 2)) (hadj _ _ (he 1)) (hadj _ _ (he 0)), fun j => ?_, ?_⟩
    · fin_cases j <;> rintro v (rfl | rfl) <;> simp [flag]
    · rintro v (rfl | rfl | rfl)
      exacts [hp 2, hp 1, hp 0]

end TreeTreewidthGrids
