import Conjectures.Erdos84CycleSets.Scales
import Conjectures.Erdos84CycleSets.Spread

/-!
# The thinning lemma

The main statement of `THINNING.md`.
-/

set_option linter.style.header false

open Finset SimpleGraph Filter

namespace Erdos84CycleSets

section

variable {V : Type*} {G : SimpleGraph V} {c : ℕ → V} {h : ℕ}

/-- The complement of a rim edge is a path. -/
lemma Rim.around (hr : Rim G c h) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < h) :
    PathIn G (seg c 1 h) (c (i + 1)) (c i) (h - 1) := by
  have p1 := hr.path (a := i + 1) (b := h) (by omega) (by omega) le_rfl
  have p2 := hr.path (a := 1) (b := i) le_rfl h1 h2.le
  have hinj : ∀ a b, 1 ≤ a → a ≤ h → 1 ≤ b → b ≤ h → c a = c b → a = b := fun a b a1 a2 b1 b2 =>
    hr.inj ⟨a1, a2⟩ ⟨b1, b2⟩
  have q := (p1.append (PathIn.of_adj hr.wrap) ?_).append p2 ?_
  · refine (q.cast (by omega)).mono ?_
    rintro x ((hx | rfl | rfl) | hx)
    · exact seg_subset (by omega) le_rfl hx
    · exact ⟨h, ⟨by omega, le_rfl⟩, rfl⟩
    · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
    · exact seg_subset le_rfl h2.le hx
  · rintro x ⟨⟨j, hj, rfl⟩, hx | hx⟩
    · exact hx
    · have hj := Set.mem_Icc.1 hj
      have := hinj _ _ (by omega) hj.2 le_rfl (by omega) hx
      omega
  · rintro x ⟨⟨j, hj, hji⟩ | rfl | rfl, ⟨j', hj', hji'⟩⟩
    · have hj := Set.mem_Icc.1 hj
      have hj' := Set.mem_Icc.1 hj'
      have := hinj _ _ (by omega) hj.2 hj'.1 (by omega) (hji.trans hji'.symm)
      omega
    · have hj' := Set.mem_Icc.1 hj'
      have := hinj _ _ hj'.1 (by omega) (by omega) le_rfl hji'
      omega
    · rfl

/-- Removing an edge from a cycle leaves a path through the same vertices. -/
lemma exists_path_of_mem_edges {w u v : V} {p : G.Walk w w} (hp : p.IsCycle)
    (he : s(u, v) ∈ p.edges) : PathIn G (seg p.getVert 1 p.length) u v (p.length - 1) := by
  have hr := exists_rim hp
  have h3 := hr.three_le
  obtain ⟨i, hi, he⟩ := p.mk_mem_edges_iff_exists.1 he
  have hmain : PathIn G (seg p.getVert 1 p.length) (p.getVert (i + 1)) (p.getVert i)
      (p.length - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have := hr.path (a := 1) (b := p.length) le_rfl (by omega) le_rfl
      rw [p.getVert_length] at this
      simpa using this
    · exact hr.around hi0 hi
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hmain.symm
  · rw [← h1, ← h2]; exact hmain

end

open Classical in
/-- If many edges have few endpoints, then one of them lies only on cycles whose length is rich or
not isolated on the right. -/
lemma exists_bad_edge {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {F : Finset (Sym2 V)} {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (hLk : L ≤ k ^ 2)
    (hlarge : 10 ^ 10 * L ^ 5 ≤ 2 ^ k)
    (hU : #U ≤ 2 ^ L) (hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet) (hFU : ∀ e ∈ F, ∀ x ∈ e, x ∈ U)
    (hF : #U * 2 ^ (8 * k) < #F) :
    ∃ e ∈ F, ∀ (v : V) (p : G.Walk v v), p.IsCycle → e ∈ p.edges →
      (∀ i, 1 ≤ i → i ≤ 2 * k → p.length + i ∉ cycleLengths G) →
        Rich (cycleLengths G) (2 ^ k) p.length := by
  set H := fromEdgeSet (F : Set (Sym2 V)) with hH
  have hHG : H ≤ G := fun u v huv => hFG ((fromEdgeSet_adj _).1 huv).1
  set R := 2 ^ k with hR
  have hR2 : 2 ≤ R := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk
  have hB : 2 ^ (4 * k) = R ^ 4 := by rw [hR, ← pow_mul]; congr 1; ring
  have hD : 2 ^ (8 * k) = R ^ 8 := by rw [hR, ← pow_mul]; congr 1; ring
  have hL5 : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) L
  rw [hD] at hF
  -- the region
  have hpairs : 2 * R ^ 8 * #U < pairs H U := by
    have h1 : 2 * #F ≤ pairs H U := by
      have h2 : pairs H U = ∑ e ∈ F, #(((U ×ˢ U).filter fun p => H.Adj p.1 p.2).filter
          fun p => s(p.1, p.2) = e) := by
        have h3 : ∀ p ∈ (U ×ˢ U).filter fun p => H.Adj p.1 p.2, s(p.1, p.2) ∈ F := fun p hp =>
          ((fromEdgeSet_adj _).1 (mem_filter.1 hp).2).1
        unfold pairs
        convert card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2)) fun p hp => h3 p hp
      rw [h2, mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun e he => ?_
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := (hFG he : G.Adj x y).ne
        have hadj : H.Adj x y := (fromEdgeSet_adj _).2 ⟨he, hxy⟩
        have hx := hFU _ he x (by simp)
        have hy := hFU _ he y (by simp)
        have h3 : ({(x, y), (y, x)} : Finset (V × V)) ⊆ ((U ×ˢ U).filter fun p => H.Adj p.1 p.2).filter
            fun p => s(p.1, p.2) = s(x, y) := by
          intro p hp
          rcases mem_insert.1 hp with rfl | hp
          · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hadj⟩, rfl⟩
          · rw [mem_singleton] at hp
            subst hp
            exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hy, hx⟩, hadj.symm⟩, Sym2.eq_swap⟩
        calc 2 = #({(x, y), (y, x)} : Finset (V × V)) := by
              rw [card_pair]; simp [hxy]
          _ ≤ _ := card_le_card h3
    calc 2 * R ^ 8 * #U = 2 * (#U * R ^ 8) := by ring
      _ < 2 * #F := by omega
      _ ≤ _ := h1
  obtain ⟨X, hXU, hXne, hX1, hX2, hX3⟩ := exists_region H hL hU hpairs
  have hXc : #X ≤ 2 ^ L := (card_le_card hXU).trans hU
  -- the edge
  have hXK : #X < (2 * R) ^ k := by
    refine hXc.trans_lt ?_
    have : 2 * R = 2 ^ (k + 1) := by rw [hR, pow_succ]; ring
    rw [this, ← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have hden : 16 * R ^ 4 * (2 * R + 1) * #X < pairs H X := by
    refine lt_of_lt_of_le ?_ hX1
    refine Nat.mul_lt_mul_of_pos_right ?_ hXne.card_pos
    have h1 : 48 < R := by omega
    have h2 : 1 ≤ R ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ (by omega)
    calc 16 * R ^ 4 * (2 * R + 1) ≤ 16 * R ^ 4 * (3 * R) := by gcongr; omega
      _ = 48 * R ^ 5 := by ring
      _ < R * R ^ 5 := by gcongr
      _ = R ^ 6 := by ring
      _ ≤ R ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨u, hu, v, hv, huv, hrob⟩ := exists_robust_edge H (B := R ^ 4)
    (Nat.one_le_pow _ _ (by omega)) hXK hden
  refine ⟨s(u, v), ((fromEdgeSet_adj _).1 huv).1, fun w p hp he hiso => ?_⟩
  have hr := exists_rim hp
  have hpath := exists_path_of_mem_edges hp he
  refine rich_of_region hr (X := X) (B := R ^ 4) (d := 40 * L ^ 2) (L := L) hR2 hXc ?_ ?_ ?_
  · intro Z hZ x hx hxZ y hy hyZ
    obtain ⟨q, h1, h2⟩ := near_of_expansion hL hXc hX2 hX3 hZ (Nat.one_le_pow _ _ (by omega)) (by
      calc 34 * L * R ^ 4 ≤ R * R ^ 4 := by gcongr; omega
        _ = R ^ 5 := by ring
        _ ≤ R ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)) hx hxZ hy hyZ
    exact ⟨q.mapLe hHG, by simpa using h1, by simpa using h2⟩
  · by_contra! hlt
    set T := (Icc 1 p.length).filter fun i => p.getVert i ∈ X with hT
    set Z := (T.image p.getVert \ {u, v}) with hZ
    have hZc : #Z < R ^ 4 := (card_le_card sdiff_subset).trans_lt (card_image_le.trans_lt hlt)
    obtain ⟨ℓ, h1, h2, h3⟩ := hrob Z (by simp [hZ]) (by simp [hZ]) hZc
    have hlink : Link G {x | x ∈ X ∧ x ∉ seg p.getVert 1 p.length} v u ℓ := by
      refine ⟨huv.ne.symm, (h3.symm.mono_graph hHG).mono ?_⟩
      rintro x ⟨hx, hxZ⟩
      by_cases hxu : x = u
      · exact .inr (.inl hxu)
      by_cases hxv : x = v
      · exact .inl hxv
      refine .inr (.inr ⟨hx, ?_⟩)
      rintro ⟨i, hi, rfl⟩
      exact hxZ (mem_sdiff.2 ⟨mem_image_of_mem _ (mem_filter.2 ⟨mem_Icc.2 hi, hx⟩), by simp [hxu, hxv]⟩)
    have h4 := hpath.close_link hlink (Set.disjoint_left.2 fun x hx => hx.2) (by
      have := hr.three_le; omega)
    have := hr.three_le
    refine hiso (ℓ - 1) (by omega) (by omega) ?_
    rwa [show p.length + (ℓ - 1) = p.length - 1 + ℓ by omega]
  · have hL1 : 1 ≤ L ^ 5 := Nat.one_le_pow _ _ hL
    have hL25 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by norm_num)
    have hL22 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
    have e1 : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    have e2 : (4 * (40 * L ^ 2) + 1) ^ 2 ≤ 25921 * L ^ 4 := by
      calc (4 * (40 * L ^ 2) + 1) ^ 2 ≤ (161 * L ^ 2) ^ 2 := by gcongr; omega
        _ = _ := by ring
    have e3 : 2 + 8 * R * L ≤ 9 * (R * L) := by nlinarith
    have hR3 : 1 ≤ R ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hRR : R ≤ R ^ 3 := Nat.le_self_pow (by norm_num) R
    calc 8 * (40 * L ^ 2) + 4 * (R + 1) ^ 2 * (4 * (40 * L ^ 2) + 1) ^ 2 * (2 + 8 * R * L) + 3 +
          R * (2 * (40 * L ^ 2) + 1)
        ≤ 320 * L ^ 5 * R ^ 3 + 4 * (4 * R ^ 2) * (25921 * L ^ 4) * (9 * (R * L)) +
          3 * (L ^ 5 * R ^ 3) + R ^ 3 * (81 * L ^ 5) := by
          refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
          · calc 8 * (40 * L ^ 2) = 320 * L ^ 2 * 1 := by ring
              _ ≤ 320 * L ^ 5 * R ^ 3 := by gcongr
          · gcongr
          · calc 3 = 3 * (1 * 1) := by norm_num
              _ ≤ 3 * (L ^ 5 * R ^ 3) := by gcongr
          · gcongr
            omega
      _ = 3733028 * L ^ 5 * R ^ 3 := by ring
      _ ≤ 10 ^ 10 * L ^ 5 * R ^ 3 := by gcongr; norm_num
      _ ≤ R * R ^ 3 := by gcongr
      _ = R ^ 4 := by ring

/-- **Thinning lemma** (`THINNING.md`). Let `L = ⌈log₂ n⌉` and `k = ⌈√L⌉`. For all sufficiently
large `n`, let `G` be a graph on `n` vertices and let `F` be a set of edges of `G` all of whose
endpoints lie in a set `U`. There is `F₀ ⊆ F` with at most `|U| 2 ^ (8 k)` edges such that every
cycle length `m` of `G` which is isolated on the right (none of `m + 1, …, m + 2 k` is a cycle
length of `G`) and not rich in the set of cycle lengths of `G`, with parameter `2 ^ k`, is still a
cycle length of `G - (F \ F₀)`. -/
theorem thinning_lemma : ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))), (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet →
      (∀ e ∈ F, ∀ x ∈ e, x ∈ U) →
        ∃ F₀ ⊆ F, #F₀ ≤ #U * 2 ^ (8 * rootLog n) ∧ ∀ m ∈ cycleLengths G,
          (∀ i, 1 ≤ i → i ≤ 2 * rootLog n → m + i ∉ cycleLengths G) →
            ¬ Rich (cycleLengths G) (2 ^ rootLog n) m →
              m ∈ cycleLengths (G.deleteEdges (F \ F₀ : Set (Sym2 (Fin n)))) := by
  classical
  filter_upwards [tendsto_clog.eventually_ge_atTop 1, tendsto_rootLog.eventually_ge_atTop 1,
    eventually_clog_pow_le (10 ^ 10) 5] with n hL hk hlog G U F hFG hFU
  let Bad : Sym2 (Fin n) → Prop := fun e => ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → e ∈ p.edges →
      (∀ i, 1 ≤ i → i ≤ 2 * rootLog n → p.length + i ∉ cycleLengths G) →
        Rich (cycleLengths G) (2 ^ rootLog n) p.length
  refine ⟨F.filter fun e => ¬ Bad e, filter_subset _ _, ?_, ?_⟩
  · by_contra! hlt
    obtain ⟨e, he, hbad⟩ := exists_bad_edge hL hk (clog_le_sq n) (by exact_mod_cast hlog)
      (show #U ≤ 2 ^ Nat.clog 2 n from (card_le_univ U).trans (by
        rw [Fintype.card_fin]; exact le_two_pow_clog n))
      (F := F.filter fun e => ¬ Bad e)
      (fun e he => hFG (mem_filter.1 (mem_coe.1 he)).1) (fun e he => hFU e (mem_filter.1 he).1) hlt
    exact (mem_filter.1 he).2 hbad
  · rintro m ⟨v, p, hp, rfl⟩ hiso hrich
    have h1 : ∀ e ∈ p.edges, e ∈ (G.deleteEdges
        ((F : Set (Sym2 (Fin n))) \ (F.filter fun e => ¬ Bad e : Finset _))).edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges]
      refine ⟨p.edges_subset_edgeSet he, fun h2 => h2.2 (mem_coe.2 (mem_filter.2 ⟨h2.1, fun h3 => ?_⟩))⟩
      exact hrich (h3 v p hp he hiso)
    exact ⟨v, p.transfer _ h1, hp.transfer h1, p.length_transfer h1⟩

end Erdos84CycleSets
