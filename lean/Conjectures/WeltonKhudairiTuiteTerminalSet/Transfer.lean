import Conjectures.WeltonKhudairiTuiteTerminalSet.Graph

/-!
# Choosing a copy after seeing the set

For every set in general position in the graph there is a choice of supports and cells such that all
but at most one of the copies made for this choice have only internal witnesses.
-/

namespace WeltonKhudairiTuiteTerminalSet

open SimpleGraph Finset

section Cluster

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- A set in general position contains no induced path on three vertices. -/
lemma GeneralPosition.cluster (hG : G.Connected) (hS : GeneralPosition G.dist S) :
    Cluster G S := by
  intro x hx y hy z hz hne h1 h2
  by_contra h
  have h3 := hG.one_lt_dist_of_ne_of_not_adj hne h
  have h4 := (dist_le_two_iff hG).mpr (.inr (.inr ⟨y, h1, h2⟩))
  refine hS x hx y hy z hz h1.ne h2.ne hne ?_
  rw [dist_eq_one_iff_adj.mpr h1, dist_eq_one_iff_adj.mpr h2]
  omega

/-- Two adjacent members of a set in general position have equal distances from every further
member. -/
lemma GeneralPosition.dist_eq (hG : G.Connected) (hS : GeneralPosition G.dist S) {u y z : V}
    (hu : u ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hyz : G.Adj y z) (h1 : u ≠ y) (h2 : u ≠ z) :
    G.dist u y = G.dist u z := by
  have h3 := hG.dist_triangle (u := u) (v := y) (w := z)
  have h4 := hG.dist_triangle (u := u) (v := z) (w := y)
  have h5 := hS u hu y hy z hz h1 hyz.ne h2
  have h6 := hS u hu z hz y hy h2 hyz.ne' h1
  rw [dist_eq_one_iff_adj.mpr hyz] at h3 h5
  rw [dist_eq_one_iff_adj.mpr hyz.symm] at h4 h6
  omega

end Cluster

namespace Data

variable {M : Type} (D : Data M) {t r : ℕ}

lemma cases (v : D.Vx t r) : (∃ u, v = D.w u) ∨ (∃ b, v = D.b b) ∨ ∃ x, v = D.p x := by
  rcases v with u | b | x
  exacts [.inl ⟨u, rfl⟩, .inr (.inl ⟨b, rfl⟩), .inr (.inr ⟨x, rfl⟩)]

/-- The numerical conditions. Every induced union of cliques of `R` has at most `q` vertices, and
the numbers of private slots and of blocks are large. -/
structure Large [Fintype M] (q : ℕ) : Prop where
  cluster : ∀ S : Finset (Fin D.n × Fin D.n), Cluster D.R S → #S ≤ q
  l_large : 10 * q + 2 * Fintype.card M ≤ D.l
  n_large : 2 * Fintype.card M ^ 2 + Fintype.card M * D.l + 10 * q + Fintype.card M ≤ D.n

variable {D} {q : ℕ}

/-- The set in general position touches few indices through its index pairs. -/
lemma touched [Fintype M] (hD : D.Large q) {S : Set (D.Vx t r)}
    (hS : GeneralPosition (D.graph t r).dist S) :
    ∃ F : Finset (Fin D.n), #F ≤ 10 * q ∧ ∀ w, D.w w ∈ S → ∀ i, D.Touch w i → i ∈ F := by
  classical
  let T : ZMod 5 → Finset (Fin D.n × Fin D.n) := fun a => univ.filter fun e => D.w (a, e) ∈ S
  have hT : ∀ a, #(T a) ≤ q := fun a => by
    refine hD.cluster _ fun x hx y hy z hz hne h1 h2 => ?_
    simp only [T, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy hz
    have h := hS.cluster D.connected _ hx _ hy _ hz (fun h => hne ?_) (.inr ⟨rfl, h1⟩)
      (.inr ⟨rfl, h2⟩)
    · rcases h with h | h
      · exact absurd h (five_irrefl a)
      · exact h.2
    · exact (Prod.mk.inj (Sum.inl.inj h)).2
  refine ⟨univ.biUnion fun a => (T a).image Prod.fst ∪ (T a).image Prod.snd, ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _a : ZMod 5, 2 * q := sum_le_sum fun a _ => by
          have h1 := card_union_le ((T a).image Prod.fst) ((T a).image Prod.snd)
          have h2 := card_image_le (s := T a) (f := Prod.fst)
          have h3 := card_image_le (s := T a) (f := Prod.snd)
          have := hT a
          omega
      _ = 10 * q := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]; omega
  · intro w hw i hi
    have hwT : w.2 ∈ T w.1 := mem_filter.mpr ⟨mem_univ _, hw⟩
    refine mem_biUnion.mpr ⟨w.1, mem_univ _, ?_⟩
    rcases hi with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ hwT)
    · exact mem_union_right _ (mem_image_of_mem _ hwT)

/-- Members of `S` that are points adjacent to another member of `S` belong to one copy. -/
lemma same_copy {S : Set (D.Vx t r)} (hS : GeneralPosition (D.graph t r).dist S)
    {x y : (D.Choice × Fin t) × M} {b c : D.Blk t r} (hx : D.p x ∈ S) (hy : D.p y ∈ S)
    (hb : D.b b ∈ S) (hc : D.b c ∈ S) (hxb : D.PAdj x b) (hyc : D.PAdj y c) : x.1 = y.1 := by
  by_cases hxy : x = y
  · rw [hxy]
  have hne : D.p x ≠ (D.p y : D.Vx t r) := fun h => hxy (Sum.inr.inj (Sum.inr.inj h))
  have hbc : b ≠ c := by
    rintro rfl
    exact hS.cluster D.connected _ hx _ hb _ hy hne hxb hyc
  have hbc' : D.b b ≠ (D.b c : D.Vx t r) := fun h => hbc (Sum.inl.inj (Sum.inr.inj h))
  have h1 := hS.dist_eq D.connected hx hc hy (show (D.graph t r).Adj _ _ from hyc)
    (fun h => by cases h) hne
  have h2 := hS.dist_eq D.connected hc hx hb (show (D.graph t r).Adj _ _ from hxb)
    (fun h => by cases h) hbc'.symm
  have h3 : (D.graph t r).dist (D.b c) (D.b b) ≤ 2 := D.aux_dist (.inr c) (.inr b)
  rw [← h2, dist_comm, h1] at h3
  exact (D.dist_p_two hxy h3).1

/-- In every block there are cells in the two parts different from some part which the set
misses. -/
lemma empty_cells {S : Set (D.Vx t r)} (hS : GeneralPosition (D.graph t r).dist S)
    (i : Fin D.n) : ∃ c : Fin 3 × (Fin 3 → Bool), ∀ q ≠ c.1, ∀ b : D.Blk t r, D.ix b = i →
      D.cell b = (q, c.2 q) → D.b b ∉ S := by
  by_cases h : ∃ p : Fin 3, ∀ s : Bool, ∃ b : D.Blk t r, D.ix b = i ∧ D.cell b = (p, s) ∧ D.b b ∈ S
  · -- both cells of one part are occupied, so the other parts are empty
    obtain ⟨p, hp⟩ := h
    obtain ⟨b, hb1, hb2, hb3⟩ := hp true
    obtain ⟨c, hc1, hc2, hc3⟩ := hp false
    refine ⟨(p, fun _ => true), fun q hq e he1 he2 he3 => ?_⟩
    have a1 : (D.graph t r).Adj (D.b b) (D.b e) :=
      ⟨by rintro rfl; rw [hb2] at he2; exact hq (Prod.mk.inj he2).1.symm, hb1.trans he1.symm,
        .inr (by rw [hb2, he2]; exact hq.symm)⟩
    have a2 : (D.graph t r).Adj (D.b e) (D.b c) :=
      ⟨by rintro rfl; rw [hc2] at he2; exact hq (Prod.mk.inj he2).1.symm, he1.trans hc1.symm,
        .inr (by rw [hc2, he2]; exact hq)⟩
    have a3 := hS.cluster D.connected _ hb3 _ he3 _ hc3
      (fun h => by
        rw [Sum.inl.inj (Sum.inr.inj h), hc2] at hb2; simp at hb2) a1 a2
    rcases a3.2.2 with h | h
    · rw [hb2, hc2] at h; simp at h
    · rw [hb2, hc2] at h; exact h rfl
  · push Not at h
    choose f hf using h
    exact ⟨(0, f), fun q _ b h1 h2 => hf q b h1 h2⟩

/-- Supports avoiding the forbidden indices which meet all supports of a given copy. -/
lemma exists_supports [Fintype M] (hD : D.Large q) (φ₀ : D.Slot ↪ Fin D.n) (F : Finset (Fin D.n))
    (hF : #F ≤ 10 * q + Fintype.card M) :
    ∃ φ : D.Slot ↪ Fin D.n, (∀ s, φ s ∉ F) ∧
      ∀ a c, ∃ j, φ (.inl (a, c)) = φ₀ (.inr (.inl (c, j))) := by
  classical
  have hg : ∀ c : M, Nonempty (M ↪ {j : Fin D.l // φ₀ (.inr (.inl (c, j))) ∉ F}) := fun c => by
    refine Function.Embedding.nonempty_of_card_le ?_
    have h1 : #(univ.filter fun j : Fin D.l => φ₀ (.inr (.inl (c, j))) ∈ F) ≤ #F :=
      card_le_card_of_injOn (fun j => φ₀ (.inr (.inl (c, j))))
        (fun j hj => (mem_filter.mp hj).2) (fun j _ j' _ h => by simpa using φ₀.injective h)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin D.l)))
      (fun j => φ₀ (.inr (.inl (c, j))) ∈ F)
    rw [card_univ, Fintype.card_fin] at h2
    rw [Fintype.card_subtype]
    have := hD.l_large
    omega
  let g := fun c => (hg c).some
  let f1 : M × M → Fin D.n := fun p => φ₀ (.inr (.inl (p.2, (g p.2 p.1).1)))
  have hf1 : Function.Injective f1 := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    have h1 := φ₀.injective h
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1
    rw [(g c).injective (Subtype.ext h1)]
  let U : Finset (Fin D.n) := F ∪ univ.image f1
  have hrest : Nonempty (((M × Fin D.l) ⊕ (M × M)) ↪ {i // i ∉ U}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have h1 : #U ≤ #F + Fintype.card M ^ 2 := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
      rw [card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card {i // i ∉ U} = D.n - #U := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [h2, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← sq]
    have := hD.n_large
    omega
  obtain ⟨e⟩ := hrest
  refine ⟨⟨Sum.elim f1 fun s => (e s).1, ?_⟩, ?_, fun a c => ⟨(g c a).1, rfl⟩⟩
  · refine hf1.sumElim (fun x y h => e.injective (Subtype.ext h)) fun p s h => ?_
    exact (e s).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ _)))
  · rintro (p | s)
    · exact (g p.2 p.1).2
    · exact fun h => (e s).2 (mem_union_left _ h)

/-- **Transfer.** Let `S` be in general position in the graph. For some choice of supports and cells
all but at most one of the `t` copies made for it have the following property. If a point of the
copy is outside `S`, then every pair of members of `S` witnessing it consists of points of that
copy. -/
theorem transfer [Fintype M] (hD : D.Large q) (ht : 0 < t) {S : Set (D.Vx t r)}
    (hS : GeneralPosition (D.graph t r).dist S) :
    ∃ (θ : D.Choice) (τ₀ : Fin t), ∀ τ ≠ τ₀, ∀ a, D.p ((θ, τ), a) ∉ S → ∀ y ∈ S, ∀ z ∈ S, y ≠ z →
      (D.graph t r).dist (D.p ((θ, τ), a)) z =
        (D.graph t r).dist (D.p ((θ, τ), a)) y + (D.graph t r).dist y z →
      ∃ c e, y = D.p ((θ, τ), c) ∧ z = D.p ((θ, τ), e) := by
  classical
  have hG := D.connected (t := t) (r := r)
  -- the copy containing the points of `S` that are adjacent to members of `S`
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : D.Choice × Fin t, ∀ x b, D.p x ∈ S → D.b b ∈ S → D.PAdj x b →
      x.1 = κ₀ := by
    by_cases h : ∃ x b, D.p x ∈ S ∧ D.b b ∈ S ∧ D.PAdj x b
    · obtain ⟨x, b, h1, h2, h3⟩ := h
      exact ⟨x.1, fun y c h4 h5 h6 => same_copy hS h4 h1 h5 h2 h6 h3⟩
    · push Not at h
      have : Nonempty (D.Slot ↪ Fin D.n) := by
        refine Function.Embedding.nonempty_of_card_le ?_
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← sq]
        have := hD.n_large
        omega
      exact ⟨((this.some, fun _ => (0, fun _ => true)), ⟨0, ht⟩),
        fun x b h1 h2 h3 => absurd h3 (h x b h1 h2)⟩
  -- the forbidden indices
  obtain ⟨F₁, hF₁, hF₁'⟩ := touched hD hS
  let F₂ : Finset (Fin D.n) := univ.biUnion fun a : M => univ.filter fun i =>
    D.p (κ₀, a) ∈ S ∧ ∃ b, D.b b ∈ S ∧ D.PAdj (κ₀, a) b ∧ D.ix b = i
  have hF₂ : #F₂ ≤ Fintype.card M := by
    refine (card_biUnion_le_card_mul _ _ 1 fun a _ => card_le_one.mpr ?_).trans (by simp)
    intro i hi j hj
    obtain ⟨-, h1, b, h2, h3, rfl⟩ := mem_filter.mp hi
    obtain ⟨-, -, c, h4, h5, rfl⟩ := mem_filter.mp hj
    by_cases hbc : b = c
    · rw [hbc]
    exact (hS.cluster hG _ h2 _ h1 _ h4 (fun h => hbc (Sum.inl.inj (Sum.inr.inj h))) h3 h5).2.1
  have hF₂' : ∀ x b, D.p x ∈ S → D.b b ∈ S → D.PAdj x b → D.ix b ∈ F₂ := by
    rintro ⟨κ, a⟩ b h1 h2 h3
    obtain rfl : κ = κ₀ := hκ₀ _ b h1 h2 h3
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, h1, b, h2, h3, rfl⟩⟩
  -- the choice
  obtain ⟨φ, hφF, hφ⟩ := exists_supports hD κ₀.1.1 (F₁ ∪ F₂)
    ((card_union_le _ _).trans (Nat.add_le_add hF₁ hF₂))
  choose cell hcell using empty_cells hS
  refine ⟨(φ, fun s => cell (φ s)), κ₀.2, fun τ hτ a => ?_⟩
  set κ : D.Choice × Fin t := ((φ, fun s => cell (φ s)), τ) with hκ
  have hκne : κ ≠ κ₀ := fun h => hτ (congrArg Prod.snd h)
  intro hxS y hy z hz hyz he
  -- the distances from the point to `S`
  have hsupp : ∀ i, D.Supp (κ, a) i → i ∉ F₁ ∧ i ∉ F₂ := by
    rintro _ ⟨s, -, rfl⟩
    exact not_or.mp fun h => hφF s (mem_union.mpr h)
  have hW : ∀ w, D.w w ∈ S → (D.graph t r).dist (D.p (κ, a)) (D.w w) = 3 := fun w hw => by
    have h1 := D.dist_w_le (r := r) (κ, a) w
    have h2 : ¬ (D.graph t r).dist (D.p (κ, a)) (D.w w) ≤ 2 := fun h => by
      obtain ⟨i, h3, h4⟩ := D.dist_w_two _ _ h
      exact (hsupp i h3).1 (hF₁' w hw i h4)
    omega
  have hB : ∀ b, D.b b ∈ S → (D.graph t r).dist (D.p (κ, a)) (D.b b) =
      if D.Supp (κ, a) (D.ix b) then 2 else 3 := fun b hb => by
    have h1 := D.dist_b_le (κ, a) b
    have h2 := D.dist_b_two (κ, a) b
    have h3 : 2 ≤ (D.graph t r).dist (D.p (κ, a)) (D.b b) := by
      refine hG.one_lt_dist_of_ne_of_not_adj (fun h => by cases h) ?_
      rintro ⟨s, q', -, h4, rfl⟩
      exact hcell (φ s) q' h4 _ rfl rfl hb
    split_ifs with h
    · have := h2.mpr h; omega
    · have : ¬ (D.graph t r).dist (D.p (κ, a)) (D.b b) ≤ 2 := fun h' => h (h2.mp h')
      omega
  have hY : ∀ x b, D.p x ∈ S → D.b b ∈ S → D.PAdj x b →
      (D.graph t r).dist (D.p (κ, a)) (D.p x) = 3 := by
    rintro ⟨κ', c⟩ b h1 h2 h3
    obtain rfl : κ' = κ₀ := hκ₀ _ b h1 h2 h3
    obtain ⟨j, hj⟩ := hφ a c
    have h4 : (D.graph t r).dist (D.p (κ, a)) (D.p (κ', c)) ≤ 3 :=
      (D.dist_p_three _ _).mpr ⟨_, ⟨.inl (a, c), rfl, rfl⟩, .inr (.inl (c, j)), rfl, hj.symm⟩
    have h5 : ¬ (D.graph t r).dist (D.p (κ, a)) (D.p (κ', c)) ≤ 2 := fun h =>
      hκne (D.dist_p_two (fun h => hκne (congrArg Prod.fst h)) h).1
    omega
  -- adjacent members of `S` have equal distances from the point
  have hadj : ∀ u ∈ S, ∀ v ∈ S, (D.graph t r).Adj u v →
      (D.graph t r).dist (D.p (κ, a)) u = (D.graph t r).dist (D.p (κ, a)) v := by
    have hwb : ∀ w b, D.w w ∈ S → D.b b ∈ S → D.Touch w (D.ix b) →
        (D.graph t r).dist (D.p (κ, a)) (D.b b) = 3 := fun w b h1 h2 h3 => by
      rw [hB b h2, ite_eq_right]
      exact fun h => (hsupp _ h).1 (hF₁' w h1 _ h3)
    have hxb : ∀ x b, D.p x ∈ S → D.b b ∈ S → D.PAdj x b →
        (D.graph t r).dist (D.p (κ, a)) (D.b b) = 3 := fun x b h1 h2 h3 => by
      rw [hB b h2, ite_eq_right]
      exact fun h => (hsupp _ h).2 (hF₂' x b h1 h2 h3)
    rintro (u | u | u) hu (v | v | v) hv h
    · rw [hW u hu, hW v hv]
    · rw [hW u hu, hwb u v hu hv h]
    · exact h.elim
    · rw [hW v hv, hwb v u hv hu h]
    · rw [hB u hu, hB v hv, h.2.1]
    · rw [hxb v u hv hu h, hY v u hv hu h]
    · exact h.elim
    · rw [hxb u v hu hv h, hY u v hu hv h]
    · exact h.elim
  have h1 : 2 ≤ (D.graph t r).dist y z := by
    refine hG.one_lt_dist_of_ne_of_not_adj hyz fun h => ?_
    rw [← hadj y hy z hz h, dist_eq_one_iff_adj.mpr h] at he
    omega
  have h2 : 2 ≤ (D.graph t r).dist (D.p (κ, a)) y := by
    obtain ⟨w, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ := D.cases y
    · rw [hW w hy]; omega
    · rw [hB b hy]; split_ifs <;> omega
    · exact hG.one_lt_dist_of_ne_of_not_adj (fun h => hxS (h ▸ hy)) fun h => h
  have h3 := D.dist_le_four (D.p (κ, a)) z
  -- the far member is a point
  obtain ⟨w, rfl⟩ | ⟨b, rfl⟩ | ⟨z, rfl⟩ := D.cases z
  · rw [hW w hz] at he; omega
  · have := D.dist_b_le (κ, a) b; omega
  -- the middle member is a point
  obtain ⟨w, rfl⟩ | ⟨b, rfl⟩ | ⟨y, rfl⟩ := D.cases y
  · rw [hW w hy] at he; omega
  · exfalso
    have h4 : D.Supp (κ, a) (D.ix b) := (D.dist_b_two _ _).mp (by omega)
    have h5 : D.Supp z (D.ix b) := (D.dist_b_two _ _).mp (by rw [dist_comm]; omega)
    have := (D.dist_p_three (r := r) (κ, a) z).mpr ⟨_, h4, h5⟩
    omega
  have h4 := (D.dist_p_two (r := r) (x := (κ, a)) (y := y) (fun h => hxS (h ▸ hy)) (by omega)).1
  have h5 := (D.dist_p_two (r := r) (x := y) (y := z) (fun h => hyz (h ▸ rfl)) (by omega)).1
  exact ⟨y.2, z.2, congrArg D.p (Prod.ext h4.symm rfl), congrArg D.p (Prod.ext (h4.trans h5).symm rfl)⟩

/-- If the metric has no terminal set, every set in general position in the graph leaves at least
`t - 1` vertices outside it unwitnessed. -/
theorem unwitnessed_of_no_terminal [Fintype M] (hD : D.Large q) (ht : 0 < t)
    (hM : ∀ S : Set M, ¬ IsTerminal D.d S) {S : Set (D.Vx t r)}
    (hS : GeneralPosition (D.graph t r).dist S) :
    ∃ f : Fin (t - 1) → D.Vx t r, Function.Injective f ∧
      ∀ i, f i ∉ S ∧ ¬ Witnesses (D.graph t r).dist S (f i) := by
  classical
  obtain ⟨θ, τ₀, h⟩ := transfer hD ht hS
  -- every good copy contains an unwitnessed point outside `S`
  have key : ∀ τ : {τ : Fin t // τ ≠ τ₀}, ∃ a : M, D.p ((θ, τ.1), a) ∉ S ∧
      ¬ Witnesses (D.graph t r).dist S (D.p ((θ, τ.1), a)) := by
    rintro ⟨τ, hτ⟩
    by_contra! hno
    let κ : D.Choice × Fin t := (θ, τ)
    have hinj : ∀ {a c : M}, D.p (κ, a) = (D.p (κ, c) : D.Vx t r) → a = c := fun h =>
      congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))
    refine hM {a | D.p (κ, a) ∈ S} ⟨?_, fun a ha => ?_⟩
    · intro a ha c hc e he h1 h2 h3
      rw [← D.dist_copy (r := r) κ, ← D.dist_copy (r := r) κ a c, ← D.dist_copy (r := r) κ c e]
      exact hS _ ha _ hc _ he (fun h => h1 (hinj h)) (fun h => h2 (hinj h)) fun h => h3 (hinj h)
    · obtain ⟨y, hy, z, hz, hyz, he⟩ := hno a ha
      obtain ⟨c, e, rfl, rfl⟩ := h τ hτ a ha y hy z hz hyz he
      refine ⟨c, hy, e, hz, fun h => hyz (h ▸ rfl), ?_⟩
      rwa [D.dist_copy (r := r) κ, D.dist_copy (r := r) κ a c, D.dist_copy (r := r) κ c e] at he
  choose a ha1 ha2 using key
  have hcard : Fintype.card (Fin (t - 1)) = Fintype.card {τ : Fin t // τ ≠ τ₀} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_eq]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun i => D.p ((θ, (e i).1), a (e i)), fun i j hij => ?_, fun i => ⟨ha1 _, ha2 _⟩⟩
  have h1 := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj hij))
  exact e.injective (Subtype.ext (congrArg Prod.snd h1))

end Data

end WeltonKhudairiTuiteTerminalSet
