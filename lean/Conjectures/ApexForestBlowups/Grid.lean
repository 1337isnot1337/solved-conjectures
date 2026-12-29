import Conjectures.ApexForestBlowups.Cross
import Conjectures.PathwidthFourBlowups
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# From rows and columns to a grid minor

`PreGrid.isMinor_grid`: a graph with a large `PreGrid` has the `g × g` grid as a minor.

In every row the vertices are distributed to the columns, which gives a connected graph on the set of the
columns (`exists_columns`). The same graph occurs in many rows. It has a path with `g` vertices or a vertex
of large degree (`exists_path_or_degree`). In the second case there is even a large clique minor.
-/

namespace ApexForestBlowups

open Finset Relation SimpleGraph
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

/-- The `g × g` grid. -/
def grid (g : ℕ) : SimpleGraph (Fin g × Fin g) := pathGraph g □ pathGraph g

variable {V : Type u} {G : SimpleGraph V}

lemma conn_of_root {S : Set V} {x : V} (hx : x ∈ S) (h : ∀ y ∈ S, Reach G S x y) : Conn G S :=
  conn_iff.2 ⟨⟨x, hx⟩, fun y hy z hz => ((h y hy).symm hx).trans (h z hz)⟩

/-- The vertices of a connected set `R` are distributed to disjoint connected sets that meet `R`. -/
lemma exists_columns [Finite V] {q : ℕ} {R : Set V} (hR : Conn G R) (hq : 1 ≤ q) {z : Fin q → Set V}
    (hz : ∀ j, Conn G (z j)) (hd : ∀ j j', j ≠ j' → Disjoint (z j) (z j'))
    (hm : ∀ j, ∃ v ∈ z j, v ∈ R) :
    ∃ W : Fin q → Set V, (∀ j, z j ⊆ W j) ∧ (∀ j, W j ⊆ R ∪ z j) ∧ (∀ j, Conn G (W j)) ∧
      (∀ j j', j ≠ j' → Disjoint (W j) (W j')) ∧ ∀ v ∈ R, ∃ j, v ∈ W j := by
  obtain ⟨W, ⟨h1, h2, h3, h4⟩, hmax⟩ := (Set.toFinite {W : Fin q → Set V | (∀ j, z j ⊆ W j) ∧
    (∀ j, W j ⊆ R ∪ z j) ∧ (∀ j, Conn G (W j)) ∧
      ∀ j j', j ≠ j' → Disjoint (W j) (W j')}).exists_maximal
    ⟨z, fun _ => subset_rfl, fun _ => Set.subset_union_right, hz, hd⟩
  refine ⟨W, h1, h2, h3, h4, fun v hv => ?_⟩
  by_contra hvW
  obtain ⟨w, hw, hwR⟩ := hm ⟨0, hq⟩
  obtain ⟨a, haR, ⟨j, haj⟩, b, hbR, hb, hab⟩ := hR.exists_adj (A := {v | ∃ j, v ∈ W j})
    ⟨w, hwR, _, h1 _ hw⟩ ⟨v, hv, hvW⟩
  have hb' : ∀ j, b ∉ W j := fun j h => hb ⟨j, h⟩
  have h5 := hmax (y := Function.update W j (W j ∪ {b})) ⟨fun i => ?_, fun i => ?_, fun i => ?_,
    fun i i' hi => ?_⟩ (fun i => ?_) j
  · rw [Function.update_self] at h5
    exact hb' j (h5 (.inr rfl))
  · rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]; exact (h1 i).trans Set.subset_union_left
    · rw [Function.update_of_ne hij]; exact h1 i
  · rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]
      exact Set.union_subset (h2 i) (Set.singleton_subset_iff.2 (.inl hbR))
    · rw [Function.update_of_ne hij]; exact h2 i
  · rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]
      exact (h3 i).union (conn_singleton b) ⟨a, haj, b, rfl, .inr hab⟩
    · rw [Function.update_of_ne hij]; exact h3 i
  · rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Function.update_of_ne hi.symm]
      exact Set.disjoint_union_left.2 ⟨h4 _ _ hi, Set.disjoint_singleton_left.2 (hb' _)⟩
    · rcases eq_or_ne i' j with rfl | hij'
      · rw [Function.update_self, Function.update_of_ne hij]
        exact Set.disjoint_union_right.2 ⟨h4 _ _ hi, Set.disjoint_singleton_right.2 (hb' _)⟩
      · rw [Function.update_of_ne hij, Function.update_of_ne hij']
        exact h4 _ _ hi
  · rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]; exact Set.subset_union_left
    · rw [Function.update_of_ne hij]

/-- The adjacencies between the sets `W j`. -/
def touch (G : SimpleGraph V) {q : ℕ} (W : Fin q → Set V) : SimpleGraph (Fin q) where
  Adj j j' := j ≠ j' ∧ ∃ a ∈ W j, ∃ b ∈ W j', G.Adj a b
  symm := ⟨fun _ _ ⟨h, a, ha, b, hb, hab⟩ => ⟨h.symm, b, hb, a, ha, hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma touch_connected {q : ℕ} {R : Set V} (hR : Conn G R) (hq : 1 ≤ q) {W : Fin q → Set V}
    (hm : ∀ j, ∃ v ∈ W j, v ∈ R) (hW : ∀ v ∈ R, ∃ j, v ∈ W j)
    (hd : ∀ j j', j ≠ j' → Disjoint (W j) (W j')) : (touch G W).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨0, hq⟩, fun j => ?_⟩
  by_contra hj
  obtain ⟨v, hv, hvR⟩ := hm ⟨0, hq⟩
  obtain ⟨w, hw, hwR⟩ := hm j
  obtain ⟨a, -, ⟨i, hi, hai⟩, b, hbR, hb, hab⟩ := hR.exists_adj
    (A := {v | ∃ i, (touch G W).Reachable ⟨0, hq⟩ i ∧ v ∈ W i}) ⟨v, hvR, _, .refl _, hv⟩
    ⟨w, hwR, fun ⟨i, hi, hwi⟩ => by
      rcases eq_or_ne i j with rfl | hij
      exacts [hj hi, Set.disjoint_left.1 (hd i j hij) hwi hw]⟩
  obtain ⟨i', hbi'⟩ := hW b hbR
  refine hb ⟨i', ?_, hbi'⟩
  rcases eq_or_ne i i' with rfl | hii
  · exact hi
  · exact hi.trans (Adj.reachable ⟨hii, a, hai, b, hbi', hab⟩)

/-- A connected graph with many vertices has a path with `g` vertices or a vertex of degree `d`. -/
lemma exists_path_or_degree {q : ℕ} {Γ : SimpleGraph (Fin q)} (hΓ : Γ.Connected) {g d : ℕ}
    (hq : (d + 1) ^ g < q) : (∃ f : Fin g → Fin q, Function.Injective f ∧
      ∀ i j : Fin g, (i : ℕ) + 1 = j → Γ.Adj (f i) (f j)) ∨
    ∃ (v : Fin q) (f : Fin d → Fin q), Function.Injective f ∧ ∀ i, Γ.Adj v (f i) := by
  refine or_iff_not_imp_right.2 fun hd => ?_
  have hdeg : ∀ v, (univ.filter fun u => Γ.Adj u v).card ≤ d := by
    intro v
    by_contra! h
    obtain ⟨F, hF, hFd⟩ := exists_subset_card_eq h.le
    exact hd ⟨v, F.orderEmbOfFin hFd, (F.orderEmbOfFin hFd).injective, fun i =>
      (mem_filter.1 (hF (F.orderEmbOfFin_mem hFd i))).2.symm⟩
  let v₀ : Fin q := ⟨0, by omega⟩
  have hball : ∀ n, (univ.filter fun v => ∃ p : Γ.Walk v v₀, p.length ≤ n).card ≤ (d + 1) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, card_le_one]
      have : ∀ v ∈ univ.filter fun v => ∃ p : Γ.Walk v v₀, p.length ≤ 0, v = v₀ := fun v hv => by
        obtain ⟨p, hp⟩ := (mem_filter.1 hv).2
        exact Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)
      exact fun a ha b hb => (this a ha).trans (this b hb).symm
    | succ n ih =>
      have h1 : (univ.filter fun v => ∃ p : Γ.Walk v v₀, p.length ≤ n + 1) ⊆
          (univ.filter fun v => ∃ p : Γ.Walk v v₀, p.length ≤ n).biUnion fun v =>
            insert v (univ.filter fun u => Γ.Adj u v) := by
        intro v hv
        obtain ⟨p, hp⟩ := (mem_filter.1 hv).2
        cases p with
        | nil => exact mem_biUnion.2 ⟨v₀, mem_filter.2 ⟨mem_univ _, .nil, Nat.zero_le _⟩,
            mem_insert_self _ _⟩
        | cons h p =>
          rw [Walk.length_cons] at hp
          exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, p, by omega⟩,
            mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h⟩)⟩
      refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (d + 1) fun v _ =>
        (card_insert_le _ _).trans (Nat.succ_le_succ (hdeg v))).trans ?_)
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ ih
  obtain ⟨v, hv⟩ : ∃ v, ¬ ∃ p : Γ.Walk v v₀, p.length ≤ g := by
    by_contra! hc
    have := hball g
    rw [filter_true_of_mem fun v _ => hc v, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨p, hp, -⟩ := hΓ.exists_path_of_dist v v₀
  push Not at hv
  have hpg := hv p
  refine ⟨fun i => p.getVert i, fun i j hij => Fin.ext (hp.getVert_injOn ?_ ?_ hij), fun i j hij => ?_⟩
  · exact i.2.le.trans hpg.le
  · exact j.2.le.trans hpg.le
  · dsimp only
    rw [← hij]
    exact p.adj_getVert_succ (i.2.trans hpg)

/-- Many rows with the same graph `Γ` give the product of a path and `Γ`. -/
lemma PreGrid.isMinor_prod {r q m : ℕ} {R : Fin r → Set V} {z : Fin r → Fin q → Set V}
    (h : PreGrid G r q R z) {W : Fin r → Fin q → Set V} (hzW : ∀ s j, z s j ⊆ W s j)
    (hWR : ∀ s j, W s j ⊆ R s ∪ z s j) (hWc : ∀ s j, Conn G (W s j))
    (hWd : ∀ s j j', j ≠ j' → Disjoint (W s j) (W s j')) {Γ : SimpleGraph (Fin q)}
    (e : Fin m ↪o Fin r) (he : ∀ i, touch G (W (e i)) = Γ) : IsMinor (pathGraph m □ Γ) G := by
  -- the vertices in different rows are different
  have hrow : ∀ s s' j j' v, v ∈ R s ∪ z s j → v ∈ R s' ∪ z s' j' → s = s' := by
    intro s s' j j' v hv hv'
    by_contra hs
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact Set.disjoint_left.1 (h.row_disj s s' hs) hv hv'
    · exact Set.disjoint_left.1 (h.avoid s' j' s (Ne.symm hs)) hv' hv
    · exact Set.disjoint_left.1 (h.avoid s j s' hs) hv hv'
    · exact Set.disjoint_left.1 (h.seg_disj s j s' j' fun h => hs (congrArg Prod.fst h)) hv hv'
  let B : Fin m × Fin q → Set V := fun x => {v | v ∈ W (e x.1) x.2 ∨
    ∃ s, e x.1 < s ∧ (∀ i, x.1 < i → s < e i) ∧ v ∈ z s x.2}
  have hBrow : ∀ x, ∀ v ∈ B x, ∃ s, e x.1 ≤ s ∧ (∀ i, x.1 < i → s < e i) ∧ v ∈ R s ∪ z s x.2 ∧
      v ∈ W s x.2 := by
    rintro x v (hv | ⟨s, h1, h2, hv⟩)
    · exact ⟨_, le_rfl, fun i hi => e.strictMono hi, hWR _ _ hv, hv⟩
    · exact ⟨s, h1.le, h2, .inr hv, hzW _ _ hv⟩
  have hzB : ∀ x s, e x.1 ≤ s → (∀ i, x.1 < i → s < e i) → z s x.2 ⊆ B x := by
    intro x s h1 h2 v hv
    rcases h1.eq_or_lt with rfl | h1
    exacts [.inl (hzW _ _ hv), .inr ⟨s, h1, h2, hv⟩]
  refine ⟨B, fun x => ?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · obtain ⟨w, hw⟩ := (hWc (e x.1) x.2).nonempty
    have hWB : ∀ v ∈ W (e x.1) x.2, Reach G (B x) w v := fun v hv =>
      ((conn_iff.1 (hWc (e x.1) x.2)).2 w hw v hv).mono le_rfl fun _ => .inl
    have key : ∀ n (hn : n < r), (e x.1 : ℕ) ≤ n → (∀ i, x.1 < i → n < (e i : ℕ)) →
        ∀ v ∈ z ⟨n, hn⟩ x.2, Reach G (B x) w v := by
      intro n hn hen
      induction n, hen using Nat.le_induction with
      | base => exact fun _ v hv => hWB v (hzW _ _ hv)
      | succ n hen ih =>
        intro h2 v hv
        obtain ⟨a, ha, b, hb, hab⟩ := h.next ⟨n, by omega⟩ ⟨n + 1, hn⟩ x.2 rfl
        have hsub := hzB x ⟨n + 1, hn⟩ (Fin.le_def.2 (by dsimp only; omega)) fun i hi =>
          Fin.lt_def.2 (h2 i hi)
        exact ((ih (by omega) (fun i hi => by have := h2 i hi; omega) a ha).tail
          ⟨hab, hsub hb⟩).trans (((conn_iff.1 (h.seg _ _)).2 b hb v hv).mono le_rfl hsub)
    refine conn_of_root (.inl hw) fun v hv => ?_
    rcases hv with hv | ⟨s, h1, h2, hv⟩
    exacts [hWB v hv, key s s.2 h1.le h2 v hv]
  · refine Set.disjoint_left.2 fun v hx hy => hxy ?_
    obtain ⟨s, h1, h2, h3, h4⟩ := hBrow x v hx
    obtain ⟨s', h1', h2', h3', h4'⟩ := hBrow y v hy
    obtain rfl := hrow _ _ _ _ _ h3 h3'
    refine Prod.ext ?_ ?_
    · rcases lt_trichotomy x.1 y.1 with hlt | hlt | hlt
      exacts [absurd (h2 _ hlt) (not_lt.2 h1'), hlt, absurd (h2' _ hlt) (not_lt.2 h1)]
    · by_contra hne
      exact Set.disjoint_left.1 (hWd s _ _ hne) h4 h4'
  · have key : ∀ (i i' : Fin m) j, (i : ℕ) + 1 = i' → ∃ a ∈ B (i, j), ∃ b ∈ B (i', j), G.Adj a b := by
      intro i i' j hi
      have h1 : (e i : ℕ) < e i' := e.strictMono (Fin.lt_def.2 (by omega))
      obtain ⟨a, ha, b, hb, hab⟩ := h.next ⟨e i' - 1, by omega⟩ (e i') j (by dsimp only; omega)
      refine ⟨a, hzB (i, j) _ (Fin.le_def.2 (by dsimp only; omega)) (fun i'' hi'' => ?_) ha, b,
        .inl (hzW _ _ hb), hab⟩
      have h2 : (e i' : ℕ) ≤ e i'' := e.monotone (Fin.le_def.2 (by
        have := Fin.lt_def.1 hi''; dsimp only at this; omega))
      exact Fin.lt_def.2 (by dsimp only; omega)
    obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    rcases boxProd_adj.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : j = j' := h2
      rcases pathGraph_adj.1 h1 with h1 | h1
      · exact key i i' j h1
      · obtain ⟨a, ha, b, hb, hab⟩ := key i' i j h1
        exact ⟨b, hb, a, ha, hab.symm⟩
    · obtain rfl : i = i' := h2
      have h1 : Γ.Adj j j' := h1
      rw [← he i] at h1
      obtain ⟨-, a, ha, b, hb, hab⟩ := h1
      exact ⟨a, .inl ha, b, .inl hb, hab⟩

/-- The product of a path and a large star has a large clique as a minor. -/
lemma isMinor_star {m q : ℕ} {Γ : SimpleGraph (Fin q)} {v : Fin q} {f : Fin m → Fin q}
    (hf : Function.Injective f) (hv : ∀ i, Γ.Adj v (f i)) :
    IsMinor (⊤ : SimpleGraph (Fin m)) (pathGraph m □ Γ) := by
  refine ⟨fun a => {x | x = (a, v) ∨ x.2 = f a}, fun a => ?_, fun a b hab => ?_, fun a b _ => ?_⟩
  · have h1 : ∀ n (hn : n < m), Reach (pathGraph m □ Γ) {x | x = (a, v) ∨ x.2 = f a}
        (⟨0, by omega⟩, f a) (⟨n, hn⟩, f a) := by
      intro n
      induction n with
      | zero => exact fun _ => .refl
      | succ n ih =>
        exact fun hn => (ih (by omega)).tail
          ⟨boxProd_adj.2 (.inl ⟨pathGraph_adj.2 (.inl rfl), rfl⟩), .inr rfl⟩
    refine conn_of_root (x := (⟨0, by have := a.2; omega⟩, f a)) (.inr rfl) ?_
    rintro ⟨i, j⟩ (h | h)
    · rw [h]
      exact (h1 a a.2).tail ⟨boxProd_adj.2 (.inr ⟨(hv a).symm, rfl⟩), .inl rfl⟩
    · obtain rfl : j = f a := h
      exact h1 i i.2
  · refine Set.disjoint_left.2 ?_
    rintro x (rfl | h1) (h2 | h2)
    · exact hab (congrArg Prod.fst h2)
    · exact (hv b).ne h2
    · rw [h2] at h1; exact (hv a).ne h1
    · exact hab (hf (h1.symm.trans h2))
  · exact ⟨(a, v), .inl rfl, (a, f b), .inr rfl, boxProd_adj.2 (.inr ⟨hv b, rfl⟩)⟩

/-- A graph with a large clique minor has a grid minor. -/
lemma isMinor_grid_of_top {g : ℕ} (h : IsMinor (⊤ : SimpleGraph (Fin (g * g))) G) :
    IsMinor (grid g) G :=
  isMinor_trans (isMinor_of_injective finProdFinEquiv finProdFinEquiv.injective
    fun _ _ h => finProdFinEquiv.injective.ne h.ne) h

/-- **A large `PreGrid` gives a grid minor.** -/
theorem PreGrid.isMinor_grid (g : ℕ) : ∃ r q : ℕ, 1 ≤ q ∧ ∀ {V : Type u} [Finite V]
    {G : SimpleGraph V} {R : Fin r → Set V} {z : Fin r → Fin q → Set V}, PreGrid G r q R z →
      IsMinor (grid g) G := by
  obtain ⟨q, hq⟩ : ∃ q, q = (g * g + 1) ^ g + 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  refine ⟨Fintype.card (SimpleGraph (Fin q)) * (g * g) + 1, q, hq1, fun {V _ G R z} h => ?_⟩
  choose W hzW hWR hWc hWd hW using fun s => exists_columns (h.row s) hq1 (h.seg s)
    (fun j j' hj => h.seg_disj s j s j' fun h => hj (congrArg Prod.snd h)) (h.meet s)
  obtain ⟨Γ, -, hΓ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ)
    (t := (univ : Finset (SimpleGraph (Fin q)))) (f := fun s => touch G (W s)) (n := g * g)
    (fun _ _ => mem_univ _) (by simp)
  obtain ⟨F, hF, hFg⟩ := exists_subset_card_eq hΓ.le
  have hFe : ∀ i, touch G (W (F.orderEmbOfFin hFg i)) = Γ := fun i =>
    (mem_filter.1 (hF (F.orderEmbOfFin_mem hFg i))).2
  have hm := h.isMinor_prod hzW hWR hWc hWd (F.orderEmbOfFin hFg) hFe
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  have hgg : g ≤ g * g := Nat.le_mul_of_pos_left g hg
  have hc : Γ.Connected := by
    rw [← hFe ⟨0, by omega⟩]
    exact touch_connected (h.row _) hq1 (fun j => by
      obtain ⟨v, hv, hvR⟩ := h.meet (F.orderEmbOfFin hFg ⟨0, by omega⟩) j
      exact ⟨v, hzW _ _ hv, hvR⟩) (hW _) (hWd _)
  rcases exists_path_or_degree hc (show (g * g + 1) ^ g < q by omega) with
    ⟨f, hf, hfa⟩ | ⟨v, f, hf, hv⟩
  · refine isMinor_trans (isMinor_of_injective (fun x => (Fin.castLE hgg x.1, f x.2)) ?_ ?_) hm
    · intro x y hxy
      exact Prod.ext (Fin.castLE_injective hgg (congrArg Prod.fst hxy)) (hf (congrArg Prod.snd hxy))
    · intro x y hxy
      rcases boxProd_adj.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1 := pathGraph_adj.1 h1
        exact boxProd_adj.2 (.inl ⟨pathGraph_adj.2 h1, congrArg f h2⟩)
      · refine boxProd_adj.2 (.inr ⟨?_, congrArg (Fin.castLE hgg) h2⟩)
        rcases pathGraph_adj.1 h1 with h1 | h1
        exacts [hfa _ _ h1, (hfa _ _ h1).symm]
  · exact isMinor_grid_of_top (isMinor_trans (isMinor_star hf hv) hm)

end ApexForestBlowups
