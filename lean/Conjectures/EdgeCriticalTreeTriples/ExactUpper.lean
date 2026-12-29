import Conjectures.EdgeCriticalTreeTriples.Coarse
import Conjectures.EdgeCriticalTreeTriples.NinePoints

/-!
# The structure of the largest systems for the double broom
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The extremal system: all triples containing `W`, all triples with one point in `W` and two in
`Y`, each edge of `rim` with each point of `Y`, and the triples of `core`. -/
def exactSystem (W Y : Finset V) (g : Fin 9 → V) : Finset (Finset V) :=
  {h ∈ powersetCard 3 (univ : Finset V) | W ⊆ h ∨ (∃ w ∈ W, ∃ y ∈ Y, ∃ y' ∈ Y, h = {y, y', w}) ∨
    (∃ i j, rim i j = true ∧ ∃ y ∈ Y, h = {g i, g j, y}) ∨
      ∃ i j k, core i j k = true ∧ h = {g i, g j, g k}}

/-- The triples allowed outside `B` by a graph `G` on `B`, together with those of `H` in `B`. -/
def allowed (H : Finset (Finset V)) (W Y B : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V) :=
  {h ∈ powersetCard 3 (univ : Finset V) | W ⊆ h ∨ (∃ w ∈ W, ∃ y ∈ Y, ∃ y' ∈ Y, h = {y, y', w}) ∨
    (∃ x x', G.Adj x x' ∧ ∃ y ∈ Y, h = {x, x', y}) ∨ (h ∈ H ∧ h ⊆ B)}

variable {H : Finset (Finset V)} {W Y B : Finset V} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The size of the allowed system. -/
lemma two_mul_card_allowed (hW : #W = 2) (hG : ∀ x x', G.Adj x x' → x ∈ B ∧ x' ∈ B)
    (hBY : ∀ x ∈ B, x ∉ Y) :
    2 * #(allowed H W Y B G) ≤ 2 * #Wᶜ + 2 * (#Y * (#Y - 1)) + #Y * ∑ x ∈ B, nbIn G x B +
      2 * #{h ∈ H | h ⊆ B} := by
  let S₂ : Finset (Finset V) :=
    {h ∈ powersetCard 3 (univ : Finset V) | ∃ w ∈ W, ∃ y ∈ Y, ∃ y' ∈ Y, h = {y, y', w}}
  let S₃ : Finset (Finset V) :=
    {h ∈ powersetCard 3 (univ : Finset V) | ∃ x x', G.Adj x x' ∧ ∃ y ∈ Y, h = {x, x', y}}
  have hsub : allowed H W Y B G ⊆ (Wᶜ.image fun v => insert v W) ∪ S₂ ∪ S₃ ∪ {h ∈ H | h ⊆ B} := by
    intro h hh
    obtain ⟨h3, hh⟩ := mem_filter.1 hh
    simp only [mem_union]
    rcases hh with hh | hh | hh | hh
    · refine .inl (.inl (.inl ?_))
      obtain ⟨v, hv⟩ := card_eq_one.1 (show #(h \ W) = 1 by
        rw [card_sdiff_of_subset hh, (mem_powersetCard.1 h3).2, hW])
      refine mem_image.2 ⟨v, ?_, ?_⟩
      · have : v ∈ h \ W := by rw [hv]; simp
        simpa using (mem_sdiff.1 this).2
      · rw [← sdiff_union_of_subset hh, hv]; rfl
    · exact .inl (.inl (.inr (mem_filter.2 ⟨h3, hh⟩)))
    · exact .inl (.inr (mem_filter.2 ⟨h3, hh⟩))
    · exact .inr (mem_filter.2 hh)
  have hS₂ : IsTripleSystem S₂ := fun h hh => (mem_powersetCard.1 (mem_filter.1 hh).1).2
  have hS₃ : IsTripleSystem S₃ := fun h hh => (mem_powersetCard.1 (mem_filter.1 hh).1).2
  have c1 : #(Wᶜ.image fun v => insert v W) ≤ #Wᶜ := card_image_le
  have c2 : 2 * #S₂ ≤ 2 * (#Y * (#Y - 1)) := by
    refine (two_mul_card_pairs_le hS₂ Y W fun h hh => ⟨hh, ?_⟩).trans ?_
    · obtain ⟨-, w, hw, y, hy, y', hy', rfl⟩ := mem_filter.1 hh
      exact ⟨y, hy, y', hy', w, hw, rfl⟩
    · rw [← hW, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun w _ => sum_pairs_le hS₂ w
  have c3 : 2 * #S₃ ≤ #Y * ∑ x ∈ B, nbIn G x B := by
    refine (two_mul_card_pairs_le hS₃ B Y fun h hh => ⟨hh, ?_⟩).trans ?_
    · obtain ⟨-, x, x', hx, y, hy, rfl⟩ := mem_filter.1 hh
      exact ⟨x, (hG x x' hx).1, x', (hG x x' hx).2, y, hy, rfl⟩
    · rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y hy => sum_le_sum fun x hx => card_le_card fun z hz => ?_
      obtain ⟨hz, hh⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨hz, ?_⟩
      obtain ⟨n1, n2, n3⟩ := triple_ne hS₃ hh
      obtain ⟨-, a, b, hab, y', hy', he⟩ := mem_filter.1 hh
      have hya : ∀ v ∈ B, v ≠ y' := fun v hv h' => hBY v hv (h' ▸ hy')
      have m1 : x ∈ ({a, b, y'} : Finset V) := by rw [← he]; simp
      have m2 : z ∈ ({a, b, y'} : Finset V) := by rw [← he]; simp
      simp only [mem_insert, mem_singleton, hya x hx, hya z hz, or_false] at m1 m2
      rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
      exacts [absurd rfl n1, hab, hab.symm, absurd rfl n1]
  have h1 := card_le_card hsub
  have h2 := card_union_le ((Wᶜ.image fun v => insert v W) ∪ S₂ ∪ S₃) {h ∈ H | h ⊆ B}
  have h3 := card_union_le ((Wᶜ.image fun v => insert v W) ∪ S₂) S₃
  have h4 := card_union_le (Wᶜ.image fun v => insert v W) S₂
  omega

variable {M K : ℕ}

/-- With the largest number of rich pairs every triple is allowed. -/
lemma subset_allowed (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32)
    (hW : #W = 2) (hK : 40 ≤ K) (hM : 40 ≤ M) (hB : B = (W ∪ Y)ᶜ)
    (h4 : ∀ x ∈ B, 4 ≤ nbIn (rich H K Y B) x B)
    (h5 : ∀ x ∈ B, ∀ z ∈ B, x ≠ z → nbIn (rich H K Y B) x B = 5 ∨ nbIn (rich H K Y B) z B = 5) :
    H ⊆ allowed H W Y B (rich H K Y B) := by
  have hBm : ∀ x, x ∈ B ↔ x ∉ W ∧ x ∉ Y := by intro x; simp [hB]
  have hZ : ∀ z ∈ B, z ∉ W ∧ z ∉ Y := fun z hz => (hBm z).1 hz
  intro h hh
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hfree.1 h hh⟩, ?_⟩
  by_cases hWh : W ⊆ h
  · exact .inl hWh
  by_cases hw : ∃ w ∈ W, w ∈ h
  · -- one vertex in `W`
    obtain ⟨w, hw, hwh⟩ := hw
    obtain ⟨x, c, rfl⟩ := exists_eq_triple₁ hfree.1 hh hwh
    obtain ⟨n1, n2, n3⟩ := triple_ne hfree.1 hh
    obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < #W) w
    have hWe : W = {w, w'} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hw, hw'])
      (by rw [hW, card_pair hne.symm])).symm
    have hw'h : w' ≠ x ∧ w' ≠ c := by
      constructor <;> rintro rfl <;> exact hWh (by rw [hWe]; simp [insert_subset_iff])
    have hxW : x ∉ W := by simp [hWe, n1.symm, hw'h.1.symm]
    have hcW : c ∉ W := by simp [hWe, n2.symm, hw'h.2.symm]
    have key : ∀ x c, {w, x, c} ∈ H → x ∉ W → c ∉ W → x ∈ Y := by
      intro x c hh hxW hcW
      by_contra hxY
      have hxB := (hBm x).2 ⟨hxW, hxY⟩
      have h1 : 1 < #{p ∈ B | (rich H K Y B).Adj x p} := lt_of_lt_of_le (by norm_num) (h4 x hxB)
      obtain ⟨p, hp, hpc⟩ := exists_mem_ne h1 c
      have hp := (mem_filter.1 hp).2
      have h2 : #({c} : Finset V) < #{y ∈ Y | {x, p, y} ∈ H} := by
        rw [card_singleton]; exact lt_of_lt_of_le (by omega) hp.2.2
      obtain ⟨y, hy, hyc⟩ := exists_mem_notMem_of_card_lt_card h2
      obtain ⟨hyY, hyH⟩ := mem_filter.1 hy
      exact no_path hfree hY hw hw' hne.symm hh (x' := p) (y := y)
        (by rwa [Finset.pair_comm]) hyY hxW hcW (hZ p hp.2.1.2).1 hpc.symm
        (fun h' => hyc (by simp [h']))
    refine .inr (.inl ⟨w, hw, x, key x c hh hxW hcW, c, key c x (by rwa [Finset.pair_comm]) hcW hxW,
      ?_⟩)
    rw [Finset.insert_comm, Finset.pair_comm]
  push Not at hw
  by_cases hy : ∃ y ∈ Y, y ∈ h
  · -- a vertex in `Y`
    obtain ⟨y, hyY, hyh⟩ := hy
    obtain ⟨x, z, rfl⟩ := exists_eq_triple₁ hfree.1 hh hyh
    obtain ⟨n1, n2, n3⟩ := triple_ne hfree.1 hh
    have hxW : x ∉ W := fun h' => hw x h' (by simp)
    have hzW : z ∉ W := fun h' => hw z h' (by simp)
    have e : ({y, x, z} : Finset V) = {x, z, y} := by rw [Finset.insert_comm, Finset.pair_comm]
    rw [e] at hh ⊢
    have hxB : ∀ x z, {x, z, y} ∈ H → x ∉ W → z ∉ W → x ∈ B := by
      intro x z hh hxW hzW
      refine (hBm x).2 ⟨hxW, fun hxY => ?_⟩
      have h2 := card_eq_zero.1 (off_heavy hfree hY hW hM hh hyY hxW hzW)
      rw [filter_true_of_mem fun w hw => hY.heavy x hxY w hw] at h2
      simp [h2] at hW
    have b1 := hxB x z hh hxW hzW
    have b2 := hxB z x (by rwa [Finset.insert_comm]) hzW hxW
    have key : ∀ x z, {x, z, y} ∈ H → x ∈ B → z ∈ B → x ≠ y → z ≠ y → x ≠ z →
        nbIn (rich H K Y B) x B = 5 → (rich H K Y B).Adj x z := by
      intro x z hh hx hz hxy hzy hxz h5
      by_contra hadj
      refine star_contra hfree hY hW hK hZ (x := x)
        (A := {p ∈ B | (rich H K Y B).Adj x p}) (fun p hp => (mem_filter.1 hp).2)
        (by change 1 ≤ nbIn _ _ _; omega) [(z, y)] (by simpa using hzy)
        (by change nbIn _ _ _ + _ = _; rw [h5]; rfl) ?_ (by simpa using hh)
      intro v hv
      simp only [flat_cons, flat_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨(hZ v hz).1, hxz.symm, fun h' => hadj (mem_filter.1 h').2⟩
      · exact ⟨hY.notMem v hyY, hxy.symm, fun h' => (hZ v (mem_filter.1 h').1).2 hyY⟩
    refine .inr (.inr (.inl ⟨x, z, ?_, y, hyY, rfl⟩))
    rcases h5 x b1 z b2 n3 with h5 | h5
    · exact key x z hh b1 b2 n1.symm n2.symm n3 h5
    · exact (key z x (by rwa [Finset.insert_comm]) b2 b1 n2.symm n1.symm n3.symm h5).symm
  · push Not at hy
    exact .inr (.inr (.inr ⟨hh, fun v hv => (hBm v).2 ⟨fun h' => hw v h' hv, fun h' => hy v h' hv⟩⟩))

/-- The complement of the graph of rich pairs, on `B`. -/
abbrev poor (H : Finset (Finset V)) (K : ℕ) (Y B : Finset V) : SimpleGraph B where
  Adj x x' := x ≠ x' ∧ ¬ (rich H K Y B).Adj x x'
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
lemma card_poor (x : B) :
    #((poor H K Y B).neighborFinset x) + nbIn (rich H K Y B) x B + 1 = #B := by
  rw [← nbIn_comap (G := rich H K Y B) B x]
  have h1 : #{y : B | x ≠ y} + 1 = #B := by
    have : ({y : B | x ≠ y} : Finset B) = univ.erase x := by ext y; simp [eq_comm]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
    have := card_pos.2 ⟨_, x.2⟩; omega
  rw [← h1, ← card_filter_add_card_filter_not (s := ({y : B | x ≠ y} : Finset B))
    fun y => ¬ (rich H K Y B).Adj x y, filter_filter, filter_filter]
  congr 2
  · congr 1; ext y; simp
  · unfold nbIn; congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.comap_adj, not_not]
    exact ⟨fun h => ⟨fun h' => h.ne (congrArg _ h'), h⟩, fun h => h.2⟩

/-- The triples of `H` in `B`, as triples of the subtype. -/
def inner (H : Finset (Finset V)) (B : Finset V) : Finset (Finset B) :=
  {t | t.map (Function.Embedding.subtype _) ∈ H}

omit [Fintype V] in
lemma mem_inner {x y z : B} : {x, y, z} ∈ inner H B ↔ ({↑x, ↑y, ↑z} : Finset V) ∈ H := by
  simp [inner]

omit [Fintype V] in
lemma card_inner : #(inner H B) = #{h ∈ H | h ⊆ B} := by
  rw [← card_map ⟨Finset.map (Function.Embedding.subtype (· ∈ B)), Finset.map_injective _⟩]
  congr 1; ext h
  simp only [inner, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨ht, fun v hv => ?_⟩
    obtain ⟨w, -, rfl⟩ := mem_map.1 hv; exact w.2
  · rintro ⟨hh, hB⟩
    refine ⟨h.subtype _, ?_, ?_⟩ <;> rw [subtype_map_of_mem hB]; exact hh

omit [Fintype V] in
lemma inner_triple (hH : IsTripleSystem H) : IsTripleSystem (inner H B) := by
  intro t ht
  have := hH _ (mem_filter.1 ht).2
  rwa [card_map] at this

/-- Further link pairs inside `B` that avoid the rich neighbours. -/
lemma inner_rule (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32)
    (hW : #W = 2) (hK : 40 ≤ K) (hB : B = (W ∪ Y)ᶜ) (x : B) (E : List (B × B))
    (hE : (flat E).Nodup) (hx : nbIn (rich H K Y B) x B + E.length = 6)
    (hx1 : 1 ≤ nbIn (rich H K Y B) x B)
    (hEH : ∀ e ∈ E, {x, e.1, e.2} ∈ inner H B ∧ (poor H K Y B).Adj x e.1 ∧ (poor H K Y B).Adj x e.2) :
    False := by
  have hZ : ∀ z ∈ B, z ∉ W ∧ z ∉ Y := fun z hz => by simpa [hB] using hz
  have hfl : ∀ E : List (B × B), flat (E.map fun e => ((e.1 : V), (e.2 : V))) =
      (flat E).map (↑) := by
    intro E
    induction E with
    | nil => rfl
    | cons e E ih => simp [ih]
  refine star_contra hfree hY hW hK hZ (x := x) (A := {p ∈ B | (rich H K Y B).Adj x p})
    (fun p hp => (mem_filter.1 hp).2) hx1 (E.map fun e => ((e.1 : V), (e.2 : V))) ?_ ?_ ?_ ?_
  · rw [hfl]; exact hE.map Subtype.val_injective
  · rw [List.length_map]; exact hx
  · rw [hfl]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have hu' : (poor H K Y B).Adj x u := by
      obtain ⟨e, he, hu⟩ := List.mem_flatMap.1 hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      exacts [(hEH e he).2.1, (hEH e he).2.2]
    exact ⟨(hZ u u.2).1, fun h' => hu'.1 (Subtype.ext h'.symm), fun h' => hu'.2 (mem_filter.1 h').2⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact mem_inner.1 (hEH e' he').1

end

/-- **The upper bound with uniqueness.** For large `n` every system with at least `n² - 41` triples
and no copy of the expanded double broom is an `exactSystem`, of size exactly `n² - 41`. -/
theorem exists_exactSystem :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree doubleBroom H → Fintype.card V ^ 2 ≤ #H + 41 →
      Fintype.card V ^ 2 = #H + 41 ∧ ∃ (W Y : Finset V) (g : Fin 9 → V), #W = 2 ∧ Disjoint W Y ∧
        Function.Injective g ∧ (∀ v, v ∉ Set.range g ↔ v ∈ W ∪ Y) ∧ H = exactSystem W Y g := by
  let M := 14 + 14 * 14
  have hM : Big (Fin 14) M := by simp [Big, M]
  have hM40 : 40 ≤ M := by simp [M]
  obtain ⟨n₀, h0⟩ := coarse.{u} (K := 40) le_rfl hM
  refine ⟨n₀, fun V _ _ hn H hfree hlow => ?_⟩
  obtain ⟨W, Y, hW, hY, h89, hsum⟩ := h0 V hn H hfree hlow
  set B := (W ∪ Y)ᶜ with hB
  have hBm : ∀ x, x ∈ B ↔ x ∉ W ∧ x ∉ Y := by intro x; simp [hB]
  have hZ : ∀ z ∈ B, z ∉ W ∧ z ∉ Y := fun z hz => (hBm z).1 hz
  have hdis : Disjoint W Y := disjoint_right.2 hY.notMem
  have hcard : #Y + 2 + #B = Fintype.card V := by
    have h1 := card_compl_add_card (W ∪ Y)
    rw [card_union_of_disjoint hdis, hW] at h1
    rw [hB]; omega
  have hdeg : ∀ x ∈ B, nbIn (rich H 40 Y B) x B ≤ 5 := fun x _ =>
    rich_degree hfree hY hW le_rfl hZ x
  -- the total deficiency of the degrees is `#B - 8 ≤ 1`
  have hdef : ∑ x ∈ B, (5 - nbIn (rich H 40 Y B) x B) + 8 = #B := by
    have h1 : ∑ x ∈ B, (5 - nbIn (rich H 40 Y B) x B) + ∑ x ∈ B, nbIn (rich H 40 Y B) x B =
        #B * 5 := by
      rw [← sum_add_distrib, sum_const_nat fun x hx => Nat.sub_add_cancel (hdeg x hx)]
    omega
  have h4 : ∀ x ∈ B, 4 ≤ nbIn (rich H 40 Y B) x B := by
    intro x hx
    have := single_le_sum (f := fun x => 5 - nbIn (rich H 40 Y B) x B) (fun _ _ => Nat.zero_le _) hx
    omega
  have h5 : ∀ x ∈ B, ∀ z ∈ B, x ≠ z → nbIn (rich H 40 Y B) x B = 5 ∨
      nbIn (rich H 40 Y B) z B = 5 := by
    intro x hx z hz hxz
    have h1 := sum_le_sum_of_subset (f := fun x => 5 - nbIn (rich H 40 Y B) x B)
      (show {x, z} ⊆ B by simp [insert_subset_iff, hx, hz])
    rw [sum_pair hxz] at h1
    have := hdeg x hx; have := hdeg z hz; omega
  have hsub := subset_allowed hfree hY hW le_rfl hM40 hB h4 h5
  have hall := two_mul_card_allowed (H := H) (W := W) (Y := Y) (B := B) (G := rich H 40 Y B) hW
    (fun x x' h => h.2.1) fun x hx => (hZ x hx).2
  rw [hsum, card_compl, hW, ← card_inner] at hall
  have hle := card_le_card hsub
  have hYpos : 1 ≤ #Y := le_trans (by norm_num) hY.card
  have hcB : Fintype.card B = #B := Fintype.card_coe B
  have hT := inner_triple (B := B) hfree.1
  have hpoor := fun x : B => card_poor (H := H) (K := 40) (Y := Y) x
  have hone : ∀ x u v : B, nbIn (rich H 40 Y B) x B = 5 → {x, u, v} ∈ inner H B → u ≠ v →
      (poor H 40 Y B).Adj x u → ¬ (poor H 40 Y B).Adj x v := by
    intro x u v h5 ht huv h1 h2
    exact inner_rule hfree hY hW le_rfl hB x [(u, v)] (by simpa using huv) (by simp [h5])
      (by omega) (by simpa using ⟨ht, h1, h2⟩)
  obtain ⟨m, hm⟩ : ∃ m, #Y = m + 1 := ⟨#Y - 1, by omega⟩
  rcases h89 with h8 | h9
  · -- eight vertices are not enough
    exfalso
    have h55 : ∀ x : B, nbIn (rich H 40 Y B) x B = 5 := fun x => by
      have := single_le_sum (f := fun x => 5 - nbIn (rich H 40 Y B) x B)
        (fun _ _ => Nat.zero_le _) x.2
      have := hdeg x x.2
      dsimp only at *; omega
    have h50 := internal_eight (Q := poor H 40 Y B) (by rw [hcB, h8])
      (fun x => by have := hpoor x; rw [h55 x] at this; omega) hT fun x u v => hone x u v (h55 x)
    rw [h8, hm] at hall hcard
    rw [← hcard] at hall hlow
    simp only [Nat.add_sub_cancel] at hall
    have : (m + 1 + 2 + 8 - 2) = m + 9 := by omega
    rw [this] at hall
    nlinarith
  · -- the vertex of degree four
    obtain ⟨h, hh⟩ : ∃ h : B, nbIn (rich H 40 Y B) h B = 4 := by
      by_contra! hcon
      have : ∑ x ∈ B, (5 - nbIn (rich H 40 Y B) x B) = 0 := sum_eq_zero fun x hx => by
        have := hcon ⟨x, hx⟩; have := h4 x hx; have := hdeg x hx
        dsimp only at *; omega
      omega
    have h55 : ∀ x : B, x ≠ h → nbIn (rich H 40 Y B) x B = 5 := fun x hx =>
      (h5 x x.2 h h.2 fun h' => hx (Subtype.ext h')).resolve_right (by omega)
    have hR : NineRules (poor H 40 Y B) h (inner H B) := by
      refine ⟨hT, fun x u v hx => hone x u v (h55 x hx), fun u v u' v' ht ht' a b c d hnd => ?_⟩
      refine inner_rule hfree hY hW le_rfl hB h [(u, v), (u', v')] (by simpa using hnd)
        (by simp [hh]) (by omega) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨ht, a, b⟩, ht', c, d⟩
    have q1 : #((poor H 40 Y B).neighborFinset h) = 4 := by have := hpoor h; omega
    have q2 : ∀ x, x ≠ h → #((poor H 40 Y B).neighborFinset x) = 3 := fun x hx => by
      have := hpoor x; have := h55 x hx; omega
    have hc9 : Fintype.card B = 9 := by rw [hcB, h9]
    have h71 := (internal_nine hc9 q1 q2 hR).1
    rw [h9, hm] at hall hcard
    rw [← hcard] at hall hlow
    simp only [Nat.add_sub_cancel] at hall
    have e1 : (m + 1 + 2 + 9 - 2) = m + 10 := by omega
    rw [e1] at hall
    have h71' : #(inner H B) = 71 := by nlinarith
    have hHe : #H + 41 = (m + 1 + 2 + 9) ^ 2 := by nlinarith
    have hHa : H = allowed H W Y B (rich H 40 Y B) :=
      eq_of_subset_of_card_le hsub (by nlinarith)
    refine ⟨by rw [← hcard, hHe], ?_⟩
    obtain ⟨g, hg, hrim, hcore⟩ := unique_nine hc9 q1 q2 hR h71'
    have hsurj : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, by rw [hc9, Fintype.card_fin]⟩).2
    refine ⟨W, Y, fun i => g i, hW, hdis, fun i j hij => hg (Subtype.ext hij), fun v => ?_, ?_⟩
    · rw [← not_iff_not, not_not]
      constructor
      · rintro ⟨i, rfl⟩ h'; exact mem_compl.1 (g i).2 h'
      · intro h'
        obtain ⟨i, hi⟩ := hsurj ⟨v, mem_compl.2 h'⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    · have hrim' : ∀ i j, rim i j = true ↔ (rich H 40 Y B).Adj (g i) (g j) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          have : ∀ i, rim i i = false := by decide
          simp [this]
        · rw [← hrim i j hij]
          have : g i ≠ g j := hg.ne hij
          simp [this]
      rw [hHa]
      unfold exactSystem allowed
      refine filter_congr fun t ht => ?_
      refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
      · constructor
        · rintro ⟨x, x', hx, y, hy, rfl⟩
          obtain ⟨i, hi⟩ := hsurj ⟨x, hx.2.1.1⟩
          obtain ⟨j, hj⟩ := hsurj ⟨x', hx.2.1.2⟩
          exact ⟨i, j, (hrim' i j).2 (by rw [hi, hj]; exact hx), y, hy, by simp only [hi, hj]⟩
        · rintro ⟨i, j, hij, y, hy, rfl⟩
          exact ⟨g i, g j, (hrim' i j).1 hij, y, hy, rfl⟩
      · have hcne : ∀ i j k, core i j k = true → i ≠ j ∧ i ≠ k ∧ j ≠ k := by
          intro i j k h
          simp only [core, Bool.and_eq_true, bne_iff_ne] at h
          exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
        constructor
        · rintro ⟨htH, htB⟩
          obtain ⟨x, y, z, n1, n2, n3, rfl⟩ := card_eq_three.1 (hfree.1 t htH)
          simp only [insert_subset_iff, singleton_subset_iff] at htB
          obtain ⟨i, hi⟩ := hsurj ⟨x, htB.1⟩
          obtain ⟨j, hj⟩ := hsurj ⟨y, htB.2.1⟩
          obtain ⟨k, hk⟩ := hsurj ⟨z, htB.2.2⟩
          have m1 : i ≠ j := by rintro rfl; rw [hi] at hj; exact n1 (congrArg Subtype.val hj)
          have m2 : i ≠ k := by rintro rfl; rw [hi] at hk; exact n2 (congrArg Subtype.val hk)
          have m3 : j ≠ k := by rintro rfl; rw [hj] at hk; exact n3 (congrArg Subtype.val hk)
          exact ⟨i, j, k, (hcore i j k m1 m2 m3).1 (mem_inner.2 (by rw [hi, hj, hk]; exact htH)),
            by simp only [hi, hj, hk]⟩
        · rintro ⟨i, j, k, hc, rfl⟩
          obtain ⟨m1, m2, m3⟩ := hcne i j k hc
          exact ⟨mem_inner.1 ((hcore i j k m1 m2 m3).2 hc),
            by simp [insert_subset_iff, (g i).2, (g j).2, (g k).2]⟩

end EdgeCriticalTreeTriples
