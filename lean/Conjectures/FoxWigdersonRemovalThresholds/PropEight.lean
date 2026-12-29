import Conjectures.FoxWigdersonRemovalThresholds.CopiesThrough
import Conjectures.FoxWigdersonRemovalThresholds.LemmaSeven
import Conjectures.FoxWigdersonRemovalThresholds.Supersaturation

/-!
# An upper bound for the linear removal threshold

Proposition 8 of the second text: let `r = p + 3` and `α > 0`. If `H` has chromatic number `r`, a
critical edge and no isolated vertices, and is not homomorphic to the join of `K_{r-3}` and any
triangle-free graph of bounded order, then `δ_lin(H) ≤ (2r - 5)/(2r - 3) + α`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph GoddardLyle PolynomialRemovalThresholdsDense

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

variable {W : Type} [Fintype W] {H : SimpleGraph W} {V : Type} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- Counting copies by a value. -/
theorem card_mul_le_copies {ι : Type*} (S : Finset ι) (P : ι → Copy H G → Prop)
    (hP : ∀ i j f, P i f → P j f → i = j) {t : ℝ} (ht : ∀ i ∈ S, t ≤ Nat.card {f // P i f}) :
    ‖S‖ * t ≤ G.labelledCopyCount H := by
  have : Finite (Copy H G) := DFunLike.finite _
  have : Fintype (Copy H G) := Fintype.ofFinite _
  have h1 := card_nsmul_le_sum S _ _ ht
  rw [nsmul_eq_mul] at h1
  refine h1.trans ?_
  rw [← Nat.cast_sum, labelledCopyCount_eq, Nat.card_eq_fintype_card, Nat.cast_le]
  have h2 : ∀ i, Nat.card {f // P i f} = (univ.filter fun f => P i f).card := fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [h2]
  rw [← card_biUnion fun i _ j _ hij => disjoint_left.2 fun f hf hf' =>
    hij (hP i j f (mem_filter.1 hf).2 (mem_filter.1 hf').2)]
  exact card_le_univ _

omit [Fintype W] [Fintype V] in
/-- Edge-disjoint copies with marked edges in `E` are at most `|E|` in number. -/
theorem card_le_of_marked {𝒞 : Finset (Copy H G)}
    (h𝒞 : (𝒞 : Set (Copy H G)).PairwiseDisjoint copyEdges) {E : Finset (V × V)}
    (h : ∀ f ∈ 𝒞, ∃ u v, H.Adj u v ∧ (f u, f v) ∈ E) : 𝒞.card ≤ E.card := by
  rcases 𝒞.eq_empty_or_nonempty with h0 | ⟨f₀, hf₀⟩
  · simp [h0]
  have : Nonempty W := ⟨(h f₀ hf₀).choose⟩
  choose! u v huv hE using h
  refine card_le_card_of_injOn (fun f => (f (u f), f (v f))) (fun f hf => hE f hf)
    fun f hf g hg he => ?_
  by_contra hne
  have he : (f (u f), f (v f)) = (g (u g), g (v g)) := he
  rw [Prod.mk.injEq] at he
  have h1 : s(f (u f), f (v f)) ∈ copyEdges f := ⟨s(u f, v f), huv f hf, rfl⟩
  refine Set.disjoint_left.1 (h𝒞 hf hg hne) h1 ⟨s(u g, v g), huv g hg, ?_⟩
  rw [Sym2.map_mk, he.1, he.2]

open Classical in
/-- The edge `ab` lies in at least `κ n^(r-2)` cliques with `r = p + 3` vertices, counted as ordered
tuples. -/
def Heavy (G : SimpleGraph V) (p : ℕ) (κ : ℝ) (a b : V) : Prop :=
  G.Adj a b ∧ κ * (Fintype.card V : ℝ) ^ (p + 1) ≤
    ‖univ.filter fun z : Fin (p + 1) → V => Extends G {a, b} z‖

theorem Heavy.symm {p : ℕ} {κ : ℝ} {a b : V} (h : Heavy G p κ a b) : Heavy G p κ b a :=
  ⟨h.1.symm, by
    classical
    have := h.2
    rwa [pair_comm] at this⟩

open Classical in
/-- The vertices in at least `η n^(r-1)` cliques with `r = p + 3` vertices, counted as ordered
tuples. -/
noncomputable def richSet (G : SimpleGraph V) (p : ℕ) (η : ℝ) : Finset V :=
  univ.filter fun v => η * (Fintype.card V : ℝ) ^ (p + 2) ≤
    ‖univ.filter fun z : Fin (p + 2) → V => Extends G {v} z‖

open Classical in
/-- A vertex that is not rich is on few heavy edges. -/
theorem card_heavy_le {p : ℕ} {κ η : ℝ} {v : V} (hv : v ∉ richSet G p η) :
    ‖univ.filter fun b => Heavy G p κ v b‖ * κ ≤ η * Fintype.card V := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨v⟩
  have h1 := sum_card_cons_le (univ.filter fun b => Heavy G p κ v b)
    (fun b (z : Fin (p + 1) → V) => Extends G {v, b} z) (fun z => Extends G {v} z) (by
      intro b hb z hz
      have := extends_cons (S := {v}) (T := ∅) (x := b) (z := z) (by simpa using hz) (by
        simpa using (mem_filter.1 hb).2.1)
      simpa using this)
  have h2 := card_nsmul_le_sum (univ.filter fun b => Heavy G p κ v b) (fun b =>
    ‖univ.filter fun z : Fin (p + 1) → V => Extends G {v, b} z‖) _ fun b hb =>
      (mem_filter.1 hb).2.2
  rw [nsmul_eq_mul] at h2
  have h1' : ∑ b ∈ univ.filter (fun b => Heavy G p κ v b),
      ‖univ.filter fun z : Fin (p + 1) → V => Extends G {v, b} z‖ ≤
        ‖univ.filter fun z : Fin (p + 2) → V => Extends G {v} z‖ := by exact_mod_cast h1
  have h3 := h2.trans h1'
  rw [richSet, mem_filter, not_and, not_le] at hv
  have h4 := h3.trans (hv (mem_univ _)).le
  refine le_of_mul_le_mul_right ?_ (pow_pos hn (p + 1))
  calc _ = ‖univ.filter fun b => Heavy G p κ v b‖ * (κ * (Fintype.card V : ℝ) ^ (p + 1)) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- The light edges outside the rich vertices. -/
def lightOutside (G : SimpleGraph V) (p : ℕ) (κ η : ℝ) : SimpleGraph {v // v ∉ richSet G p η} where
  Adj a b := G.Adj a b ∧ ¬ Heavy G p κ a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

open Classical in
theorem minDegree_lightOutside {p : ℕ} {κ η γ β : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ)
    (hη : η ≤ β * κ) (hY : ‖richSet G p η‖ ≤ β * Fintype.card V)
    (hd : (γ + 2 * β) * Fintype.card V ≤ G.minDegree) :
    γ * Fintype.card {v // v ∉ richSet G p η} ≤ (lightOutside G p κ η).minDegree := by
  rcases isEmpty_or_nonempty {v // v ∉ richSet G p η} with h | h
  · rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  obtain ⟨v, hv⟩ := (lightOutside G p κ η).exists_minimal_degree_vertex
  rw [hv]
  have h1 : G.neighborFinset v ⊆ ((lightOutside G p κ η).neighborFinset v).map
      (Function.Embedding.subtype _) ∪ (richSet G p η ∪ univ.filter fun b => Heavy G p κ v b) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [mem_union, mem_union]
    by_cases h1 : w ∈ richSet G p η
    · exact .inr (.inl h1)
    by_cases h2 : Heavy G p κ v w
    · exact .inr (.inr (mem_filter.2 ⟨mem_univ _, h2⟩))
    · refine .inl (mem_map.2 ⟨⟨w, h1⟩, ?_, rfl⟩)
      rw [mem_neighborFinset]
      exact ⟨hw, h2⟩
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h2
  have h3 : (G.degree v : ℝ) ≤ (lightOutside G p κ η).degree v + (‖richSet G p η‖ +
      ‖univ.filter fun b => Heavy G p κ v b‖) := by exact_mod_cast h2
  have h4 := card_heavy_le (κ := κ) v.2
  have h5 : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree _
  have h6 : ‖univ.filter fun b => Heavy G p κ v b‖ ≤ β * Fintype.card V := by
    refine le_of_mul_le_mul_right (h4.trans ?_) hκ
    have := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    linarith
  have h7 : γ * Fintype.card {v // v ∉ richSet G p η} ≤ γ * Fintype.card V :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Fintype.card_subtype_le _)) hγ
  linarith

omit [Fintype W] in
/-- **Proposition 8**, with `r = p + 3`. -/
theorem prop_8 (p : ℕ) {α : ℝ} (hα : 0 < α) : ∃ M : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    H.chromaticNumber = (p + 3 : ℕ) → (∀ u, ∃ v, H.Adj u v) → (∃ x y, IsCriticalEdge H x y) →
      (∀ (T : Type) [Fintype T] (Q : SimpleGraph T), Fintype.card T ≤ M → Q.CliqueFree 3 →
        IsEmpty (H →g joinClique p Q)) →
      linRemovalThreshold H ≤ (2 * p + 1) / (2 * p + 3) + α := by
  classical
  obtain ⟨M, hM⟩ := lemma_7 p (half_pos hα)
  refine ⟨M, fun W _ H hχ hiso ⟨x, y, hxy⟩ hno => ?_⟩
  set lam : ℝ := (2 * p + 1) / (2 * p + 3) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  rcases lt_or_ge 1 (lam + α) with h1 | h1
  · exact (linRemovalThreshold_le_one H).trans h1.le
  obtain ⟨c₀, hc₀, hheavy⟩ := exists_heavy_edge p
  set κ := c₀ * α with hκdef
  have hκ : 0 < κ := by positivity
  set η := α / 4 * κ with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨c₁, hc₁, n₁, hv⟩ := copies_through_vertex hχ hxy hη
  obtain ⟨c₂, hc₂, n₂, he⟩ := copies_through_edge hχ hxy hκ
  have hE : (0 : ℝ) < H.edgeSet.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨s(x, y), hxy.1⟩
  obtain ⟨h, hh⟩ : ∃ h, Fintype.card W = h + 2 := by
    have := Fintype.one_lt_card_iff.2 ⟨x, y, hxy.1.ne⟩
    exact ⟨Fintype.card W - 2, by omega⟩
  set c := min (α / 4 * c₁) (min c₁ c₂ / (2 * H.edgeSet.ncard)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨c', hc', hrate⟩ := hasRate_of_large (H := H) (γ := lam + α) (g := fun ε => ε) hc0
    (max (max n₁ n₂) 1) (fun ε h0 _ => h0.le) (fun ε _ h1 => h1.le) (by
    intro ε h0 h1 V _ G inst hn hd hr
    obtain rfl : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
    have hn1 : n₁ ≤ Fintype.card V := by omega
    have hn2 : n₂ ≤ Fintype.card V := by omega
    have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    set n : ℝ := (Fintype.card V : ℝ) with hndef
    set Y := richSet G p η with hY
    have a1 : ‖Y‖ * (c₁ * n ^ (h + 1)) ≤ G.labelledCopyCount H :=
      card_mul_le_copies Y (fun v f => f x = v) (fun i j f h1 h2 => h1.symm.trans h2) fun v hvY => by
        have := hv V G v hn1 (mem_filter.1 hvY).2
        rwa [hh] at this
    rw [hh]
    rcases le_or_gt (α / 4 * n) ‖Y‖ with hYn | hYn
    · refine le_trans ?_ a1
      calc c * ε * n ^ (h + 2) ≤ α / 4 * c₁ * 1 * n ^ (h + 2) := by
            gcongr
            exact min_le_left _ _
        _ = α / 4 * n * (c₁ * n ^ (h + 1)) := by ring
        _ ≤ _ := by gcongr
    have hmiss : ∀ x, ∑ z, (miss G x z : ℝ) ≤ (2 / (2 * p + 3) - α) * n := fun x => by
      have h2 : (∑ z, (miss G x z : ℝ)) + G.degree x = n := by
        rw [hndef]
        exact_mod_cast sum_miss_add_degree (G := G) x
      have h3 : (G.minDegree : ℝ) ≤ G.degree x := by exact_mod_cast G.minDegree_le_degree x
      have h4 : (2 : ℝ) / (2 * p + 3) = 1 - lam := by rw [hlam]; field_simp; ring
      rw [h4]
      linarith
    set Z : Finset (V × V) := univ.filter fun q => Heavy G p κ q.1 q.2 with hZ
    have a2 : ‖Z‖ * (c₂ * n ^ h) ≤ G.labelledCopyCount H :=
      card_mul_le_copies Z (fun q f => f x = q.1 ∧ f y = q.2)
        (fun i j f h1 h2 => Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)) fun q hq => by
          obtain ⟨h2, h3⟩ := (mem_filter.1 hq).2
          have := he V G q.1 q.2 α hn2 hα.le hmiss h2 h3
          rwa [hh] at this
    obtain ⟨𝒞, h𝒞, hm⟩ := exists_disjointCopies ⟨x, y, hxy.1⟩ hr
    have hcov : ∀ f ∈ 𝒞, (∃ u, f u ∈ Y) ∨ ∃ u v, H.Adj u v ∧ Heavy G p κ (f u) (f v) := by
      intro f _
      by_contra! hcon
      obtain ⟨hf1, hf2⟩ := hcon
      let L := lightOutside G p κ η
      have hL : L.CliqueFree (p + 3) := by
        intro K hK
        have hK' : G.IsNClique (p + 3) (K.map (Function.Embedding.subtype _)) := by
          refine ⟨?_, by rw [card_map, hK.card_eq]⟩
          intro a ha b hb hab
          obtain ⟨a, ha', rfl⟩ := mem_map.1 (mem_coe.1 ha)
          obtain ⟨b, hb', rfl⟩ := mem_map.1 (mem_coe.1 hb)
          exact (hK.isClique ha' hb' fun h => hab (by rw [h])).1
        obtain ⟨a, ha, b, hb, hab, h2⟩ := hheavy V G α hα.le (by rw [← hlam]; exact hd) _ hK'
        obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
        obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
        exact (hK.isClique ha' hb' fun h => hab.ne (by rw [h])).2 ⟨hab, h2⟩
      obtain ⟨T, _, Q, h2, h3, ⟨φ⟩⟩ := hM _ L hL (minDegree_lightOutside (β := α / 4) hκ
        (by positivity) le_rfl hYn.le (by
          refine le_trans (le_of_eq ?_) hd
          ring))
      exact (hno T Q h2 h3).false (φ.comp ⟨fun u => ⟨f u, hf1 u⟩, fun {u v} huv =>
        ⟨f.toHom.map_adj huv, hf2 u v huv⟩⟩)
    have a3 : ‖𝒞.filter fun f => ∃ u, f u ∈ Y‖ ≤ ‖Y‖ * n := by
      have := card_le_of_marked (h𝒞.subset (coe_subset.2 (filter_subset (fun f => ∃ u, f u ∈ Y) _)))
        (E := Y ×ˢ univ) (fun f hf => by
          obtain ⟨-, u, hu⟩ := mem_filter.1 hf
          obtain ⟨v, huv⟩ := hiso u
          exact ⟨u, v, huv, mem_product.2 ⟨hu, mem_univ _⟩⟩)
      rw [card_product, card_univ] at this
      rw [hndef]
      exact_mod_cast this
    have a4 : ‖𝒞.filter fun f => ¬ ∃ u, f u ∈ Y‖ ≤ ‖Z‖ := by
      refine Nat.cast_le.2 (card_le_of_marked (h𝒞.subset (coe_subset.2 (filter_subset _ _)))
        fun f hf => ?_)
      obtain ⟨h2, h3⟩ := mem_filter.1 hf
      obtain ⟨u, v, huv, h4⟩ := (hcov f h2).resolve_left h3
      exact ⟨u, v, huv, mem_filter.2 ⟨mem_univ _, h4⟩⟩
    have a5 : ‖𝒞‖ = ‖𝒞.filter fun f => ∃ u, f u ∈ Y‖ + ‖𝒞.filter fun f => ¬ ∃ u, f u ∈ Y‖ := by
      rw [← Nat.cast_add, card_filter_add_card_filter_not]
    have a6 : ‖𝒞‖ * (min c₁ c₂ * n ^ h) ≤ 2 * G.labelledCopyCount H := by
      calc ‖𝒞‖ * (min c₁ c₂ * n ^ h) ≤ (‖Y‖ * n + ‖Z‖) * (min c₁ c₂ * n ^ h) := by
            rw [a5]
            gcongr
        _ = ‖Y‖ * (min c₁ c₂ * n ^ (h + 1)) + ‖Z‖ * (min c₁ c₂ * n ^ h) := by ring
        _ ≤ ‖Y‖ * (c₁ * n ^ (h + 1)) + ‖Z‖ * (c₂ * n ^ h) := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
        _ ≤ _ := by linarith
    calc c * ε * n ^ (h + 2) ≤ min c₁ c₂ / (2 * H.edgeSet.ncard) * ε * n ^ (h + 2) := by
          gcongr
          exact min_le_right _ _
      _ = ε * n ^ 2 / H.edgeSet.ncard * (min c₁ c₂ * n ^ h) / 2 := by
        rw [pow_add]
        field_simp
      _ ≤ ‖𝒞‖ * (min c₁ c₂ * n ^ h) / 2 := by gcongr
      _ ≤ _ := by linarith)
  exact linRemovalThreshold_le (by positivity) h1 hc' hrate

end FoxWigdersonRemovalThresholds
