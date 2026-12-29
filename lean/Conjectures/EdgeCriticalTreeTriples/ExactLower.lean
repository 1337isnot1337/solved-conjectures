import Conjectures.EdgeCriticalTreeTriples.ExactUpper

/-!
# The extremal construction for the double broom
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- The points of the nine that every link pair at `i` off `W` must meet. -/
def cut (i j : Fin 9) : Bool := rim i j || (i == 0 && j == 1)

lemma cut_card : ∀ i, ∑ j, (if cut i j then 1 else 0) ≤ 5 := by decide +kernel

lemma core_cut : ∀ i j k, core i j k = true → cut i j = true ∨ cut i k = true := by
  decide +kernel

lemma core_swap : ∀ i j k, core i j k = true → core j i k = true ∧ core k i j = true := by
  decide +kernel

lemma rim_swap : ∀ i j, rim i j = true → rim j i = true := by decide +kernel

lemma rim_ne : ∀ i j, rim i j = true → i ≠ j := by decide +kernel

lemma core_ne : ∀ i j k, core i j k = true → i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide +kernel

lemma card_rim : #{p : Fin 9 × Fin 9 | p.1 < p.2 ∧ rim p.1 p.2 = true} = 22 := by decide +kernel

lemma card_core : #{p : Fin 9 × Fin 9 × Fin 9 | core p.1 p.2.1 p.2.2 = true} = 426 := by
  decide +kernel

/-- The data of the construction: `W`, `Y` and the nine remaining points. -/
structure Layout {V : Type*} [DecidableEq V] (W Y : Finset V) (g : Fin 9 → V) : Prop where
  card : #W = 2
  disjoint : Disjoint W Y
  inj : Function.Injective g
  range : ∀ v, v ∉ Set.range g ↔ v ∈ W ∪ Y

variable {V : Type*} [Fintype V] [DecidableEq V] {W Y : Finset V} {g : Fin 9 → V}

omit [Fintype V] in
lemma Layout.g_notMem (L : Layout W Y g) (i : Fin 9) : g i ∉ W ∧ g i ∉ Y := by
  have h := (L.range (g i)).not
  rw [not_not] at h
  simpa using h.1 ⟨i, rfl⟩

lemma exactSystem_triple : IsTripleSystem (exactSystem W Y g) :=
  fun _ hh => (mem_powersetCard.1 (mem_filter.1 hh).1).2

/-- The link of a point of `Y`. -/
lemma Layout.link_Y (L : Layout W Y g) {x a b w : V} (hx : x ∈ Y)
    (hw : w ∈ W) (hwn : w ≠ a ∧ w ≠ b) (h : {x, a, b} ∈ exactSystem W Y g) :
    (a ∈ W ∨ b ∈ W) ∨ (a ∈ Set.range g ∧ b ∈ Set.range g) := by
  obtain ⟨n1, n2, n3⟩ := triple_ne exactSystem_triple h
  have hxW : x ∉ W := disjoint_right.1 L.disjoint hx
  rcases (mem_filter.1 h).2 with h | ⟨w', hw', y, -, y', -, he⟩ | ⟨i, j, hij, y, hy, he⟩ |
    ⟨i, j, k, -, he⟩
  · have := h hw
    simp only [mem_insert, mem_singleton, hwn.1, hwn.2, or_false] at this
    exact absurd (this ▸ hw) hxW
  · have : w' ∈ ({x, a, b} : Finset V) := by rw [he]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [absurd hw' hxW, .inl (.inl hw'), .inl (.inr hw')]
  · right
    have aux : ∀ i, g i ∈ ({x, a, b} : Finset V) → g i = a ∨ g i = b := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      exact hi.resolve_left fun h' => (L.g_notMem i).2 (h' ▸ hx)
    have a1 := aux i (by rw [he]; simp)
    have a2 := aux j (by rw [he]; simp)
    have hne := L.inj.ne (rim_ne i j hij)
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · exact absurd (a1.trans a2.symm) hne
    · exact ⟨⟨i, a1⟩, ⟨j, a2⟩⟩
    · exact ⟨⟨j, a2⟩, ⟨i, a1⟩⟩
    · exact absurd (a1.trans a2.symm) hne
  · have : x ∈ ({g i, g j, g k} : Finset V) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> exact absurd hx (L.g_notMem _).2

/-- The link of one of the nine points. -/
lemma Layout.link_g (L : Layout W Y g) {a b w : V} {i : Fin 9}
    (hw : w ∈ W) (hwn : w ≠ a ∧ w ≠ b) (h : {g i, a, b} ∈ exactSystem W Y g) :
    ∃ j, cut i j = true ∧ (g j = a ∨ g j = b) := by
  obtain ⟨hiW, hiY⟩ := L.g_notMem i
  have aux : ∀ j, j ≠ i → g j ∈ ({g i, a, b} : Finset V) → g j = a ∨ g j = b := by
    intro j hj hm
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_left fun h' => hj (L.inj h')
  rcases (mem_filter.1 h).2 with h | ⟨w', hw', y, hy, y', hy', he⟩ | ⟨i', j, hij, y, hy, he⟩ |
    ⟨i', j, k, hc, he⟩
  · have := h hw
    simp only [mem_insert, mem_singleton, hwn.1, hwn.2, or_false] at this
    exact absurd (this ▸ hw) hiW
  · have : g i ∈ ({y, y', w'} : Finset V) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h' <;> rw [h'] at hiW hiY
    exacts [absurd hy hiY, absurd hy' hiY, absurd hw' hiW]
  · have : g i ∈ ({g i', g j, y} : Finset V) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · obtain rfl := L.inj h'
      exact ⟨j, by simp [cut, hij], aux j (rim_ne _ _ hij).symm (by rw [he]; simp)⟩
    · obtain rfl := L.inj h'
      exact ⟨i', by simp [cut, rim_swap _ _ hij], aux i' (rim_ne _ _ hij) (by rw [he]; simp)⟩
    · rw [h'] at hiY; exact absurd hy hiY
  · have key : ∀ j k, core i j k = true → g j ∈ ({g i, a, b} : Finset V) →
        g k ∈ ({g i, a, b} : Finset V) → ∃ j, cut i j = true ∧ (g j = a ∨ g j = b) := by
      intro j k hc hj hk
      obtain ⟨m1, m2, -⟩ := core_ne _ _ _ hc
      rcases core_cut _ _ _ hc with h' | h'
      exacts [⟨j, h', aux j m1.symm hj⟩, ⟨k, h', aux k m2.symm hk⟩]
    have : g i ∈ ({g i', g j, g k} : Finset V) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at this
    have s := core_swap _ _ _ hc
    rcases this with h' | h' | h' <;> obtain rfl := L.inj h'
    · exact key j k hc (by rw [he]; simp) (by rw [he]; simp)
    · exact key i' k s.1 (by rw [he]; simp) (by rw [he]; simp)
    · exact key i' j s.2 (by rw [he]; simp) (by rw [he]; simp)

/-- A centre off `W` needs both points of `W` in its six link pairs. -/
lemma Layout.centre (L : Layout W Y g) {x : V} {p q : Fin 6 → V}
    (hi : Function.Injective (Sum.elim p q)) (hx : x ∉ W)
    (hH : ∀ i, {x, p i, q i} ∈ exactSystem W Y g) {w : V} (hw : w ∈ W) :
    ∃ i, w = p i ∨ w = q i := by
  by_contra! hno
  by_cases hxY : x ∈ Y
  · have hs := sum_weight_le hi fun v => (if v ∈ W.erase w then 2 else 0) +
      if v ∈ univ.image g then 1 else 0
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hs
    have h1 : ∀ i : Fin 6, 2 ≤ (if p i ∈ W.erase w then 2 else 0) +
        (if p i ∈ univ.image g then 1 else 0) +
        ((if q i ∈ W.erase w then 2 else 0) + if q i ∈ univ.image g then 1 else 0) := by
      intro i
      have hr : ∀ v, v ∈ univ.image g ↔ v ∈ Set.range g := by simp
      rcases L.link_Y hxY hw (hno i) (hH i) with (h | h) | h
      · have : p i ∈ W.erase w := mem_erase.2 ⟨(hno i).1.symm, h⟩
        rw [ite_eq_left this]; omega
      · have : q i ∈ W.erase w := mem_erase.2 ⟨(hno i).2.symm, h⟩
        rw [ite_eq_left this]; omega
      · rw [ite_eq_left ((hr _).2 h.1), ite_eq_left ((hr _).2 h.2)]; omega
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 6))) => h1 i
    have h5 : ∑ v, ((if v ∈ W.erase w then 2 else 0) + if v ∈ univ.image g then 1 else 0) = 11 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, univ_inter,
        univ_inter, sum_const, sum_const, card_erase_of_mem hw, L.card,
        card_image_of_injective _ L.inj]; rfl
    rw [h5] at hs
    have := h6.trans (Finset.sum_add_distrib.le.trans hs)
    norm_num at this
  · obtain ⟨i₀, rfl⟩ : x ∈ Set.range g := by
      by_contra h
      have := (L.range x).1 h
      simp [hx, hxY] at this
    have hs := sum_weight_le hi fun v => if v ∈ ({j | cut i₀ j = true} : Finset _).image g then 1
      else 0
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hs
    have h1 : ∀ i : Fin 6, 1 ≤
        (if p i ∈ ({j | cut i₀ j = true} : Finset _).image g then 1 else 0) +
        if q i ∈ ({j | cut i₀ j = true} : Finset _).image g then 1 else 0 := by
      intro i
      obtain ⟨j, hj, h | h⟩ := L.link_g hw (hno i) (hH i)
      · have : p i ∈ ({j | cut i₀ j = true} : Finset _).image g :=
          mem_image.2 ⟨j, by simpa using hj, h⟩
        rw [ite_eq_left this]; omega
      · have : q i ∈ ({j | cut i₀ j = true} : Finset _).image g :=
          mem_image.2 ⟨j, by simpa using hj, h⟩
        rw [ite_eq_left this]; omega
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 6))) => h1 i
    have h5 : ∑ v, (if v ∈ ({j | cut i₀ j = true} : Finset _).image g then 1 else 0) ≤ 5 := by
      rw [Finset.sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one,
        card_image_of_injective _ L.inj, card_filter]
      exact cut_card i₀
    have := h6.trans (Finset.sum_add_distrib.le.trans (hs.trans h5))
    norm_num at this

/-- **The construction is admissible.** -/
theorem Layout.free (L : Layout W Y g) : ExpansionFree doubleBroom (exactSystem W Y g) := by
  refine ⟨exactSystem_triple, fun hc => ?_⟩
  obtain ⟨x, x', m, p, q, p', q', hinj, h1, h2, h3⟩ := exists_config_of_containsExpansion hc
  have ne : ∀ i j, i ≠ j → Sum.elim (Sum.elim p q) (Sum.elim (Sum.elim p' q') ![x, x', m]) i ≠
    Sum.elim (Sum.elim p q) (Sum.elim (Sum.elim p' q') ![x, x', m]) j := fun i j => hinj.ne
  have k1 : x ∉ W → ∀ w ∈ W, ∃ i, w = p i ∨ w = q i := fun hx w hw =>
    L.centre (hinj.comp Sum.inl_injective) hx h1 hw
  have k2 : x' ∉ W → ∀ w ∈ W, ∃ i, w = p' i ∨ w = q' i := fun hx w hw =>
    L.centre ((hinj.comp Sum.inr_injective).comp Sum.inl_injective) hx h2 hw
  have hxx : x ≠ x' := ne (.inr (.inr 0)) (.inr (.inr 1)) (by simp)
  obtain ⟨w, hw⟩ := card_pos.1 (by rw [L.card]; norm_num : 0 < #W)
  have hx : x ∈ W := by
    by_contra hx
    by_cases hx' : x' ∈ W
    · obtain ⟨i, h | h⟩ := k1 hx x' hx'
      · exact ne (.inr (.inr 1)) (.inl (.inl i)) (by simp) h
      · exact ne (.inr (.inr 1)) (.inl (.inr i)) (by simp) h
    · obtain ⟨i, h⟩ := k1 hx w hw
      obtain ⟨j, h'⟩ := k2 hx' w hw
      rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h'
      · exact ne (.inl (.inl i)) (.inr (.inl (.inl j))) (by simp) h'
      · exact ne (.inl (.inl i)) (.inr (.inl (.inr j))) (by simp) h'
      · exact ne (.inl (.inr i)) (.inr (.inl (.inl j))) (by simp) h'
      · exact ne (.inl (.inr i)) (.inr (.inl (.inr j))) (by simp) h'
  have hx' : x' ∈ W := by
    by_contra hx'
    obtain ⟨i, h | h⟩ := k2 hx' x hx
    · exact ne (.inr (.inr 0)) (.inr (.inl (.inl i))) (by simp) h
    · exact ne (.inr (.inr 0)) (.inr (.inl (.inr i))) (by simp) h
  have hWe : W = {x, x'} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hx'])
    (by rw [L.card, card_pair hxx])).symm
  -- the inner vertices lie in `Y`
  have key : ∀ x x' a b, x ∈ W → x' ∈ W → x ≠ x' → x' ≠ a → x' ≠ b →
      {x, a, b} ∈ exactSystem W Y g → a ∈ Y := by
    intro x x' a b hx hx' hxx ha hb h
    obtain ⟨n1, n2, n3⟩ := triple_ne exactSystem_triple h
    rcases (mem_filter.1 h).2 with h | ⟨w', hw', y, hy, y', hy', he⟩ | ⟨i, j, -, y, hy, he⟩ |
      ⟨i, j, k, -, he⟩
    · have := h hx'
      simp [hxx.symm, ha, hb] at this
    · have m1 : x ∈ ({y, y', w'} : Finset V) := by rw [← he]; simp
      have m2 : a ∈ ({y, y', w'} : Finset V) := by rw [← he]; simp
      simp only [mem_insert, mem_singleton] at m1 m2
      have hxY : x ∉ Y := disjoint_left.1 L.disjoint hx
      have m1 : x = w' := (m1.resolve_left fun h' => hxY (h' ▸ hy)).resolve_left
        fun h' => hxY (h' ▸ hy')
      rcases m2 with rfl | rfl | rfl
      exacts [hy, hy', absurd m1 n1]
    · have m1 : x ∈ ({g i, g j, y} : Finset V) := by rw [← he]; simp
      simp only [mem_insert, mem_singleton] at m1
      rcases m1 with rfl | rfl | rfl
      exacts [absurd hx (L.g_notMem _).1, absurd hx (L.g_notMem _).1,
        absurd hy (disjoint_left.1 L.disjoint hx)]
    · have m1 : x ∈ ({g i, g j, g k} : Finset V) := by rw [← he]; simp
      simp only [mem_insert, mem_singleton] at m1
      rcases m1 with rfl | rfl | rfl <;> exact absurd hx (L.g_notMem _).1
  have y1 : p 0 ∈ Y := key x x' (p 0) (q 0) hx hx' hxx
    (ne (.inr (.inr 1)) (.inl (.inl 0)) (by simp)) (ne (.inr (.inr 1)) (.inl (.inr 0)) (by simp))
    (h1 0)
  have y2 : p' 0 ∈ Y := key x' x (p' 0) (q' 0) hx' hx hxx.symm
    (ne (.inr (.inr 0)) (.inr (.inl (.inl 0))) (by simp))
    (ne (.inr (.inr 0)) (.inr (.inl (.inr 0))) (by simp)) (h2 0)
  have hm : m ∉ W := by
    rw [hWe]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne (.inr (.inr 2)) (.inr (.inr 0)) (by simp),
      ne (.inr (.inr 2)) (.inr (.inr 1)) (by simp)⟩
  have hYW : ∀ {v}, v ∈ Y → v ∉ W := fun h => disjoint_right.1 L.disjoint h
  have hpp : p 0 ≠ p' 0 := ne (.inl (.inl 0)) (.inr (.inl (.inl 0))) (by simp)
  have hnoW : ∀ w ∈ W, w ∉ ({p 0, p' 0, m} : Finset V) := by
    intro w hw h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [hYW y1 hw, hYW y2 hw, hm hw]
  rcases (mem_filter.1 h3).2 with h | ⟨w', hw', y, hy, y', hy', he⟩ | ⟨i, j, -, y, hy, he⟩ |
    ⟨i, j, k, -, he⟩
  · exact hnoW x hx (h hx)
  · exact hnoW w' hw' (by rw [he]; simp)
  · have aux : ∀ v ∈ Y, v ∈ ({p 0, p' 0, m} : Finset V) → v = y := by
      intro v hv h
      rw [he] at h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      exacts [absurd hv (L.g_notMem _).2, absurd hv (L.g_notMem _).2, rfl]
    exact hpp ((aux _ y1 (by simp)).trans (aux _ y2 (by simp)).symm)
  · have m1 : p 0 ∈ ({g i, g j, g k} : Finset V) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at m1
    rcases m1 with h' | h' | h' <;> rw [h'] at y1 <;> exact (L.g_notMem _).2 y1

omit [Fintype V] in
lemma ext_pair {a b y a' b' y' : V} (h : ({a, b, y} : Finset V) = {a', b', y'})
    (h1 : y ≠ a') (h2 : y ≠ b') (h3 : a ≠ y') (h4 : b ≠ y') :
    y = y' ∧ (a = a' ∨ a = b') ∧ (b = a' ∨ b = b') := by
  have m1 : y ∈ ({a', b', y'} : Finset V) := by rw [← h]; simp
  have m2 : a ∈ ({a', b', y'} : Finset V) := by rw [← h]; simp
  have m3 : b ∈ ({a', b', y'} : Finset V) := by rw [← h]; simp
  simp only [mem_insert, mem_singleton] at m1 m2 m3
  tauto

/-- The number of triples in the construction. -/
theorem Layout.card_ge (L : Layout W Y g) :
    #Wᶜ + #Y * (#Y - 1) + 22 * #Y + 71 ≤ #(exactSystem W Y g) := by
  have hgW : ∀ i, g i ∉ W := fun i => (L.g_notMem i).1
  have hgY : ∀ i, g i ∉ Y := fun i => (L.g_notMem i).2
  have hYW : ∀ v ∈ Y, v ∉ W := fun v h => disjoint_right.1 L.disjoint h
  let C₁ := {h ∈ exactSystem W Y g | W ⊆ h}
  let C₂ := {h ∈ exactSystem W Y g | ∃ w ∈ W, ∃ y ∈ Y, ∃ y' ∈ Y, h = {y, y', w}}
  let C₃ := {h ∈ exactSystem W Y g | ∃ i j, rim i j = true ∧ ∃ y ∈ Y, h = {g i, g j, y}}
  let C₄ := {h ∈ exactSystem W Y g | ∃ i j k, core i j k = true ∧ h = {g i, g j, g k}}
  have c1 : #Wᶜ ≤ #C₁ := by
    refine card_le_card_of_injOn (fun v => insert v W) (fun v hv => ?_) fun v hv v' hv' he => ?_
    · have hv : v ∉ W := by simpa using hv
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, .inl ?_⟩, ?_⟩
      · rw [card_insert_of_notMem hv, L.card]
      all_goals exact subset_insert _ _
    · have hv : v ∉ W := by simpa using hv
      have : v ∈ insert v' W := by
        have h' : insert v W = insert v' W := he
        rw [← h']; simp
      exact (mem_insert.1 this).resolve_right hv
  have c2 : #Y * (#Y - 1) ≤ #C₂ := by
    have h1 : #(W ×ˢ powersetCard 2 Y) = #Y * (#Y - 1) := by
      rw [card_product, card_powersetCard, L.card, Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    rw [← h1]
    refine card_le_card_of_injOn (fun p => insert p.1 p.2) ?_ ?_
    · rintro ⟨w, e⟩ hp
      obtain ⟨hw, he⟩ := mem_product.1 hp
      obtain ⟨heY, he2⟩ := mem_powersetCard.1 he
      obtain ⟨y, y', hyy, rfl⟩ := card_eq_two.1 he2
      simp only [insert_subset_iff, singleton_subset_iff] at heY
      have hwe : w ∉ ({y, y'} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hYW y heY.1 (h ▸ hw), fun h => hYW y' heY.2 (h ▸ hw)⟩
      have hform : ∃ w' ∈ W, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, insert w ({y, y'} : Finset V) = {y₁, y₂, w'} :=
        ⟨w, hw, y, heY.1, y', heY.2, by rw [Finset.insert_comm, Finset.pair_comm]⟩
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by
        rw [card_insert_of_notMem hwe, card_pair hyy]⟩, .inr (.inl hform)⟩, hform⟩
    · rintro ⟨w, e⟩ hp ⟨w', e'⟩ hp' heq
      obtain ⟨hw, he⟩ := mem_product.1 hp
      obtain ⟨hw', he'⟩ := mem_product.1 hp'
      have n1 : ∀ v ∈ e, v ∉ W := fun v hv => hYW v ((mem_powersetCard.1 he).1 hv)
      have n2 : ∀ v ∈ e', v ∉ W := fun v hv => hYW v ((mem_powersetCard.1 he').1 hv)
      have heq : insert w e = insert w' e' := heq
      simp only [Finset.ext_iff, mem_insert] at heq
      have hww : w = w' := ((heq w).1 (.inl rfl)).resolve_right fun h => n2 _ h hw
      subst hww
      refine Prod.ext rfl ?_
      ext v
      have := heq v
      by_cases hv : v = w
      · subst hv; exact ⟨fun h => absurd hw (n1 _ h), fun h => absurd hw (n2 _ h)⟩
      · tauto
  have c3 : 22 * #Y ≤ #C₃ := by
    rw [← card_rim, ← card_product]
    refine card_le_card_of_injOn (fun p => {g p.1.1, g p.1.2, p.2}) ?_ ?_
    · rintro ⟨⟨i, j⟩, y⟩ hp
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hp
      have hform : ∃ i' j', rim i' j' = true ∧ ∃ y' ∈ Y,
          ({g i, g j, y} : Finset V) = {g i', g j', y'} := ⟨i, j, hp.1.2, y, hp.2, rfl⟩
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩,
        .inr (.inr (.inl hform))⟩, hform⟩
      rw [card_eq_three]
      exact ⟨_, _, _, L.inj.ne hp.1.1.ne, fun h => hgY i (h ▸ hp.2), fun h => hgY j (h ▸ hp.2), rfl⟩
    · rintro ⟨⟨i, j⟩, y⟩ hp ⟨⟨i', j'⟩, y'⟩ hp' heq
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hp hp'
      obtain ⟨rfl, a1, a2⟩ := ext_pair heq (fun h => hgY i' (h ▸ hp.2)) (fun h => hgY j' (h ▸ hp.2))
        (fun h => hgY i (h ▸ hp'.2)) (fun h => hgY j (h ▸ hp'.2))
      simp only [L.inj.eq_iff] at a1 a2
      have := hp.1.1; have := hp'.1.1
      simp only [Prod.mk.injEq, and_true]
      omega
  have c4 : 71 ≤ #C₄ := by
    have h1 := card_ordered C₄ fun h hh => exactSystem_triple h (mem_filter.1 hh).1
    have h2 : #{p : Fin 9 × Fin 9 × Fin 9 | core p.1 p.2.1 p.2.2 = true} ≤
        #{p : V × V × V | {p.1, p.2.1, p.2.2} ∈ C₄} := by
      refine card_le_card_of_injOn (fun p => (g p.1, g p.2.1, g p.2.2)) ?_ ?_
      · rintro ⟨i, j, k⟩ hp
        have hp : core i j k = true := by simpa using hp
        obtain ⟨m1, m2, m3⟩ := core_ne _ _ _ hp
        have hform : ∃ i' j' k', core i' j' k' = true ∧
          ({g i, g j, g k} : Finset V) = {g i', g j', g k'} := ⟨i, j, k, hp, rfl⟩
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_eq_three.2
          ⟨_, _, _, L.inj.ne m1, L.inj.ne m2, L.inj.ne m3, rfl⟩⟩, .inr (.inr (.inr hform))⟩, hform⟩
      · rintro ⟨i, j, k⟩ - ⟨i', j', k'⟩ - heq
        simpa [L.inj.eq_iff] using heq
    rw [card_core] at h2; omega
  -- the four kinds are disjoint
  have hd2 : ∀ h ∈ C₂, ¬ W ⊆ h := by
    intro h hh hWh
    obtain ⟨-, w, hw, y, hy, y', hy', rfl⟩ := mem_filter.1 hh
    obtain ⟨w', hw', hne⟩ := exists_mem_ne (by rw [L.card]; norm_num : 1 < #W) w
    have := hWh hw'
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [hYW _ hy hw', hYW _ hy' hw', hne rfl]
  have hd3 : ∀ h ∈ C₃, ∀ w ∈ W, w ∉ h := by
    intro h hh w hw hwh
    obtain ⟨-, i, j, -, y, hy, rfl⟩ := mem_filter.1 hh
    simp only [mem_insert, mem_singleton] at hwh
    rcases hwh with rfl | rfl | rfl
    exacts [hgW _ hw, hgW _ hw, hYW _ hy hw]
  have hd4 : ∀ h ∈ C₄, ∀ w ∈ W ∪ Y, w ∉ h := by
    intro h hh w hw hwh
    obtain ⟨-, i, j, k, -, rfl⟩ := mem_filter.1 hh
    simp only [mem_insert, mem_singleton] at hwh
    rcases hwh with rfl | rfl | rfl <;>
      exact (mem_union.1 hw).elim (hgW _) (hgY _)
  obtain ⟨w₀, hw₀⟩ := card_pos.1 (by rw [L.card]; norm_num : 0 < #W)
  have d1 : Disjoint C₁ C₂ := disjoint_left.2 fun h h1 h2 => hd2 h h2 (mem_filter.1 h1).2
  have d2 : Disjoint (C₁ ∪ C₂) C₃ := disjoint_left.2 fun h h1 h2 => by
    rcases mem_union.1 h1 with h1 | h1
    · exact hd3 h h2 w₀ hw₀ ((mem_filter.1 h1).2 hw₀)
    · obtain ⟨-, w, hw, y, hy, y', hy', rfl⟩ := mem_filter.1 h1
      exact hd3 _ h2 w hw (by simp)
  have d3 : Disjoint (C₁ ∪ C₂ ∪ C₃) C₄ := disjoint_left.2 fun h h1 h2 => by
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h1 with h1 | h1
      · exact hd4 h h2 w₀ (mem_union_left _ hw₀) ((mem_filter.1 h1).2 hw₀)
      · obtain ⟨-, w, hw, y, hy, y', hy', rfl⟩ := mem_filter.1 h1
        exact hd4 _ h2 w (mem_union_left _ hw) (by simp)
    · obtain ⟨-, i, j, -, y, hy, rfl⟩ := mem_filter.1 h1
      exact hd4 _ h2 y (mem_union_right _ hy) (by simp)
  have hsub : C₁ ∪ C₂ ∪ C₃ ∪ C₄ ⊆ exactSystem W Y g := by
    simp only [union_subset_iff]
    exact ⟨⟨⟨filter_subset _ _, filter_subset _ _⟩, filter_subset _ _⟩, filter_subset _ _⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  omega

end EdgeCriticalTreeTriples
