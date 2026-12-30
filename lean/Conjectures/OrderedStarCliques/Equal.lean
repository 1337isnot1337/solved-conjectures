import Conjectures.OrderedStarCliques.More

/-!
# As many high-degree vertices as stars: `s = q`
-/

namespace OrderedStarCliques

open Finset FullStarMatching

variable {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {A X Ty I : Finset V}
  {q K h : ℕ} {η : ℝ} {p : V → Fin h}

/-- The numerical consequences of the choice of `η` and `K`. -/
theorem equal_arith (hS : Struct H A q q K η X Ty I h p) (hη : 0 < η)
    (hη1 : η * (8 * (q + 1) ^ 3) ≤ 1) (hK : 16 * (q + 1) ^ 2 ≤ K) :
    0 < (X.card : ℝ) ∧ 0 < η * X.card ∧ 8 * ((q + 1) ^ 3 * (η * X.card)) ≤ (X.card : ℝ) ∧
      16 * ((q : ℝ) + 1) ^ 2 ≤ X.card ∧ (q : ℝ) * (⌊η * X.card⌋₊ : ℝ) ≤ q * (η * X.card) ∧
      8 * ((q + 1) * (η * X.card)) + 8 * ((q : ℝ) + 1) ≤ X.card / h := by
  set k : ℝ := (X.card : ℝ) with hk
  have hkK : 16 * ((q : ℝ) + 1) ^ 2 ≤ k := by rw [hk]; exact_mod_cast hK.trans hS.big
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hkK
  have hE0 : 0 < η * k := by positivity
  have h1 : 8 * ((q + 1) ^ 3 * (η * k)) ≤ k := by
    have := mul_le_mul_of_nonneg_right hη1 hk0.le
    calc _ = η * (8 * (q + 1) ^ 3) * k := by ring
      _ ≤ _ := by linarith
  refine ⟨hk0, hE0, h1, hkK, mul_le_mul_of_nonneg_left (Nat.floor_le hE0.le) (Nat.cast_nonneg _), ?_⟩
  have hh : (0 : ℝ) < h := by exact_mod_cast hS.one_le
  have hhq : (h : ℝ) ≤ q := by exact_mod_cast hS.le_q
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  rw [le_div_iff₀ hh]
  have h2 : 0 ≤ 8 * ((q + 1) * (η * k)) + 8 * ((q : ℝ) + 1) := by positivity
  have h3 : 2 * (((q : ℝ) + 1) ^ 2 * (η * k)) ≤ (q + 1) ^ 3 * (η * k) + (q + 1) ^ 2 * (η * k) := by
    have e1 : 0 ≤ (q : ℝ) * ((q + 1) ^ 2 * (η * k)) := by positivity
    have e2 : ((q : ℝ) + 1) ^ 3 * (η * k) = q * ((q + 1) ^ 2 * (η * k)) + (q + 1) ^ 2 * (η * k) := by
      ring
    linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hS.one_le.trans hS.le_q
  have h4 : 2 * (((q : ℝ) + 1) ^ 2 * (η * k)) ≤ (q + 1) ^ 3 * (η * k) := by
    have e1 : 0 ≤ ((q : ℝ) - 1) * ((q + 1) ^ 2 * (η * k)) := mul_nonneg (by linarith) (by positivity)
    have e2 : ((q : ℝ) + 1) ^ 3 * (η * k) = (q - 1) * ((q + 1) ^ 2 * (η * k)) +
      2 * ((q + 1) ^ 2 * (η * k)) := by ring
    linarith
  calc _ ≤ (8 * ((q + 1) * (η * k)) + 8 * ((q : ℝ) + 1)) * (q + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h2
    _ = 8 * ((q + 1) ^ 2 * (η * k)) + 8 * ((q : ℝ) + 1) ^ 2 := by ring
    _ ≤ k := by linarith

/-- Few pairs at any vertex miss a complete color. -/
theorem complete_colors (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H)
    (hA : A.card = q) (hIc : I.card = h) (hS : Struct H A q q K η X Ty I h p) (hη : 0 < η)
    (hη1 : η * (8 * (q + 1) ^ 3) ≤ 1) (hK : 16 * (q + 1) ^ 2 ≤ K) {x : V} (hx : x ∈ X) :
    ({y ∈ (X : Set V) | ¬ (x ≠ y ∧ A \ I ⊆ tl H x y)}.ncard : ℝ) ≤
      (q + 1) ^ 2 * (η * X.card) + q + 1 := by
  classical
  obtain ⟨hk0, hE0, -, -, hfl, hkh⟩ := equal_arith hS hη hη1 hK
  set k : ℝ := (X.card : ℝ) with hk
  set E : ℝ := η * k with hE
  have hh : (0 : ℝ) < h := by exact_mod_cast hS.one_le
  have hhq : (h : ℝ) ≤ q := by exact_mod_cast hS.le_q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hS.one_le.trans hS.le_q
  have hAX : Disjoint A X := disjoint_of_subset_right hS.sub disjoint_compl_right
  let ms : V → ℕ := fun c => (X.filter fun y => c ∉ tl H x y).card
  have hI : ∀ c ∈ I, k / h - 1 - (q + 1) * E ≤ ms c := by
    intro c hc
    obtain ⟨j, hj⟩ : ∃ j : Fin h, (Ty.filter fun y => p y = j ∧ ({c, x, y} : Finset V) ∈ H).card ≤
        q * ⌊E⌋₊ := by
      by_contra! hall
      refine no_color_everywhere (e := ⌊E⌋₊) hH hF hAX hS.I_sub hIc.ge hS.one_le hS.le_q
        (by rw [card_sdiff_of_subset hS.I_sub, hA, hIc]) hx hc
        (fun j => Ty.filter fun y => p y = j ∧ ({c, x, y} : Finset V) ∈ H)
        (fun j v hv => ?_) (fun j v hv => wrong_le hS (mem_filter.1 hv).1) hall
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact ⟨hS.Ty_sub h1, h2⟩
    have h1 : (Ty.filter fun y => p y = j) ⊆
        (Ty.filter fun y => p y = j ∧ ({c, x, y} : Finset V) ∈ H) ∪ X.filter fun y => c ∉ tl H x y := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      by_cases h3 : c ∈ tl H x y
      · exact mem_union_left _ (mem_filter.2 ⟨hy1, hy2, mem_tl.1 h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hS.Ty_sub hy1, h3⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : ((Ty.filter fun y => p y = j).card : ℝ) ≤ q * ⌊E⌋₊ + ms c := by
      exact_mod_cast h2.trans (Nat.add_le_add_right hj _)
    have h4 := part_card hS j
    linarith
  have hsum : ∑ y ∈ X, ((q : ℝ) - cn H A x y) = ∑ c ∈ A, (ms c : ℝ) := by
    have h1 : ∀ y, ((q : ℝ) - cn H A x y) = ∑ c ∈ A, if c ∉ tl H x y then (1 : ℝ) else 0 := by
      intro y
      have h2 := card_filter_add_card_filter_not (s := A) (fun c => c ∈ tl H x y)
      rw [filter_mem_eq_inter, hA] at h2
      rw [sum_boole, sub_eq_iff_eq_add']
      exact_mod_cast h2.symm
    simp_rw [h1]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by rw [sum_boole]
  have hdeg := hS.deg x hx
  rw [hsum, ← sum_sdiff hS.I_sub] at hdeg
  have h1 : (h : ℝ) * (k / h - 1 - (q + 1) * E) ≤ ∑ c ∈ I, (ms c : ℝ) := by
    rw [← hIc, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun c hc => ?_
    rw [hIc]; exact hI c hc
  have h2 : (h : ℝ) * (k / h - 1 - (q + 1) * E) = k - h * (1 + (q + 1) * E) := by field_simp; ring
  have h3 : (h : ℝ) * (1 + (q + 1) * E) ≤ q * (1 + (q + 1) * E) :=
    mul_le_mul_of_nonneg_right hhq (by positivity)
  have h4 : ∑ c ∈ A \ I, (ms c : ℝ) ≤ E + q * (1 + (q + 1) * E) := by
    have h5 : (q : ℝ) * (∑ c ∈ A \ I, (ms c : ℝ) + ∑ c ∈ I, (ms c : ℝ)) ≤ q * (k + E) := by
      refine hdeg.trans ?_
      have : E ≤ q * E := le_mul_of_one_le_left hE0.le hq1
      change (q : ℝ) * k + E ≤ _
      linarith
    have h6 := le_of_mul_le_mul_left h5 (by linarith)
    rw [h2] at h1; linarith
  have h5 : {y ∈ (X : Set V) | ¬ (x ≠ y ∧ A \ I ⊆ tl H x y)} ⊆
      ((insert x ((A \ I).biUnion fun c => X.filter fun y => c ∉ tl H x y) : Finset V) : Set V) := by
    rintro y ⟨hy, hn⟩
    by_cases h6 : x = y
    · simp [h6]
    · have : ∃ c ∈ A \ I, c ∉ tl H x y := by
        by_contra! hall; exact hn ⟨h6, hall⟩
      obtain ⟨c, hc, hcn⟩ := this
      exact mem_coe.2 (mem_insert_of_mem (mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hy, hcn⟩⟩))
  have h6 := Set.ncard_le_ncard h5 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h6
  have h7 : {y ∈ (X : Set V) | ¬ (x ≠ y ∧ A \ I ⊆ tl H x y)}.ncard ≤ ∑ c ∈ A \ I, ms c + 1 :=
    h6.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1))
  have h8 : ({y ∈ (X : Set V) | ¬ (x ≠ y ∧ A \ I ⊆ tl H x y)}.ncard : ℝ) ≤ ∑ c ∈ A \ I, (ms c : ℝ) + 1 := by
    exact_mod_cast h7
  have h9 : ((q : ℝ) + 1) ^ 2 * E = E + q * ((q + 1) * E) + q * E := by ring
  have h10 : 0 ≤ (q : ℝ) * E := by positivity
  rw [h9]; linarith

/-- The partite layers have no ordered pattern on `h + 1` vertices. -/
theorem partite_free (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H)
    (hA : A.card = q) (hIc : I.card = h) (hS : Struct H A q q K η X Ty I h p) (hη : 0 < η)
    (hη1 : η * (8 * (q + 1) ^ 3) ≤ 1) (hK : 16 * (q + 1) ^ 2 ≤ K) :
    ¬ HasOrderedPattern h (lk H I X) := by
  obtain ⟨hk0, hE0, ha, hb, -, -⟩ := equal_arith hS hη hη1 hK
  refine no_pattern_partite (e := ⌊((q : ℝ) + 1) ^ 2 * (η * X.card) + q + 1⌋₊) hF
    (disjoint_of_subset_right hS.sub disjoint_compl_right) hS.I_sub hS.le_q
    (by rw [card_sdiff_of_subset hS.I_sub, hA, hIc])
    (fun v hv => Nat.le_floor (complete_colors hH hF hA hIc hS hη hη1 hK hv)) ?_
  have h1 : (⌊((q : ℝ) + 1) ^ 2 * (η * X.card) + q + 1⌋₊ : ℝ) ≤
      ((q : ℝ) + 1) ^ 2 * (η * X.card) + q + 1 := Nat.floor_le (by positivity)
  have h2 : ((q : ℝ) + 1) * (⌊((q : ℝ) + 1) ^ 2 * (η * X.card) + q + 1⌋₊ : ℝ) < X.card := by
    calc _ ≤ ((q : ℝ) + 1) * (((q : ℝ) + 1) ^ 2 * (η * X.card) + q + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (q + 1) ^ 3 * (η * X.card) + (q + 1) ^ 2 := by ring
      _ < _ := by linarith
  exact_mod_cast h2

theorem cn_add (hI : I ⊆ A) (x y : V) : cn H A x y = cn H I x y + cn H (A \ I) x y := by
  rw [cn, cn, cn, ← card_union_of_disjoint, ← union_inter_distrib_right, union_sdiff_of_subset hI]
  exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
    disjoint_sdiff)

/-- The bound for the links. -/
theorem links_equal (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H)
    (hA : A.card = q) (hIc : I.card = h) (hS : Struct H A q q K η X Ty I h p) (hη : 0 < η)
    (hη1 : η * (8 * (q + 1) ^ 3) ≤ 1) (hK : 16 * (q + 1) ^ 2 ≤ K) :
    2 * (totalEdges (lk H A X) : ℝ) ≤ (q - 1) * (X.card : ℝ) ^ 2 - (q - h) * X.card := by
  have h1 := (ordered_star_bound hS.one_le (by simp [hIc])
    (partite_free hH hF hA hIc hS hη hη1 hK)).1
  simp only [Fintype.card_coe, hIc] at h1
  have h2 := (two_mul_turan_real hS.one_le X.card).1
  have h3 : 2 * (totalEdges (lk H I X) : ℝ) ≤ (h - 1) * (X.card : ℝ) ^ 2 := by
    have : (totalEdges (lk H I X) : ℝ) ≤ h * SimpleGraph.turanNumber X.card h := by exact_mod_cast h1
    linarith
  have h4 : 2 * totalEdges (lk H A X) = 2 * totalEdges (lk H I X) +
      ∑ x ∈ X, ∑ y ∈ X, cn H (A \ I) x y := by
    rw [two_LL hH, two_LL hH, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => cn_add hS.I_sub x y
  have h5 : ∀ x ∈ X, (∑ y ∈ X, (cn H (A \ I) x y : ℝ)) ≤ (q - h) * (X.card - 1) := by
    intro x hx
    rw [← add_sum_erase _ _ hx, cn_self hH, Nat.cast_zero, zero_add]
    have h6 : ∀ y ∈ X.erase x, (cn H (A \ I) x y : ℝ) ≤ q - h := by
      intro y _
      have := cn_le (H := H) (A := A \ I) x y
      rw [card_sdiff_of_subset hS.I_sub, hA, hIc] at this
      rw [← Nat.cast_sub hS.le_q]; exact_mod_cast this
    refine (sum_le_card_nsmul _ _ _ h6).trans_eq ?_
    rw [card_erase_of_mem hx, nsmul_eq_mul, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)]
    push_cast; ring
  have h7 := sum_le_card_nsmul _ _ _ h5
  rw [nsmul_eq_mul] at h7
  have h8 : 2 * (totalEdges (lk H A X) : ℝ) = 2 * totalEdges (lk H I X) +
      ∑ x ∈ X, ∑ y ∈ X, (cn H (A \ I) x y : ℝ) := by exact_mod_cast h4
  rw [h8]
  nlinarith

/-- With at least two partite layers there are few triples meeting `A` twice. -/
theorem two_equal (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H)
    (hA : A.card = q) (hIc : I.card = h) (hh2 : 2 ≤ h) (hS : Struct H A q q K η X Ty I h p)
    (hη : 0 < η) (hη1 : η * (8 * (q + 1) ^ 3) ≤ 1) (hK : 16 * (q + 1) ^ 2 ≤ K) :
    (two H A X : ℝ) ≤ ((q.choose 2 : ℝ) - h.choose 2) * X.card + h.choose 2 * (η * X.card) := by
  classical
  obtain ⟨hk0, hE0, -, -, hfl, hkh⟩ := equal_arith hS hη hη1 hK
  set k : ℝ := (X.card : ℝ) with hk
  set E : ℝ := η * k with hE
  have hAX : Disjoint A X := disjoint_of_subset_right hS.sub disjoint_compl_right
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have key : ∀ Q ∈ I.powersetCard 2, (X.filter fun x => insert x Q ∈ H) ⊆ X \ Ty := by
    intro Q hQ x hx₀
    obtain ⟨hx, hxQ⟩ := mem_filter.1 hx₀
    refine mem_sdiff.2 ⟨hx, fun hxT => ?_⟩
    obtain ⟨hQI, hQc⟩ := mem_powersetCard.1 hQ
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hQc
    have ha : a ∈ I := hQI (by simp)
    have hb : b ∈ I := hQI (by simp)
    let T : Fin h → Finset V := fun j => if j = p x then (Ty.filter fun y => p y = p x).erase x else
      Ty.filter fun y => p y = j ∧ ({b, x, y} : Finset V) ∈ H
    have hT : ∀ j, ∀ v ∈ T j, v ∈ Ty ∧ p v = j := by
      intro j v hv
      simp only [T] at hv
      split_ifs at hv with h
      · rw [h]; exact mem_filter.1 (mem_of_mem_erase hv)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hv; exact ⟨h1, h2.1⟩
    refine no_two_partite (I := I) (p := p) (e := ⌊E⌋₊) hH hF hAX hS.I_sub hIc.ge hh2 hS.le_q
      (by rw [card_sdiff_of_subset hS.I_sub, hA, hIc])
      hx ha hb (a := a) (b := b) ?_ (p x) T (fun j v hv => ⟨hS.Ty_sub (hT j v hv).1, (hT j v hv).2⟩)
      (by simp [T]) (fun j hj v hv => ?_) (fun j v hv => wrong_le hS (hT j v hv).1) (fun j => ?_)
    · have : ({a, b, x} : Finset V) = insert x {a, b} := by ext z; simp; tauto
      rw [this]; exact hxQ
    · simp only [T, hj, ite_false] at hv
      exact (mem_filter.1 hv).2.2
    · have h1 := part_card hS j
      have h2 : (q * ⌊E⌋₊ : ℝ) < (T j).card := by
        by_cases hj : j = p x
        · have h3 : T j = (Ty.filter fun y => p y = j).erase x := by simp only [T, hj, ite_true]
          have h4 : (Ty.filter fun y => p y = j).card ≤ (T j).card + 1 := by
            rw [h3]
            have := pred_card_le_card_erase (s := Ty.filter fun y => p y = j) (a := x); omega
          have h5 : ((Ty.filter fun y => p y = j).card : ℝ) ≤ (T j).card + 1 := by exact_mod_cast h4
          linarith
        · have h3 : (Ty.filter fun y => p y = j) ⊆
              T j ∪ X.filter fun y => ¬ Md H A I p x y := by
            intro y hy
            obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
            by_cases h4 : Md H A I p x y
            · refine mem_union_left _ ?_
              simp only [T, hj, ite_false]
              exact mem_filter.2 ⟨hy1, hy2, mem_tl.1 ((h4.2 b (hS.I_sub hb)).2
                fun _ => by rw [hy2]; exact Ne.symm hj)⟩
            · exact mem_union_right _ (mem_filter.2 ⟨hS.Ty_sub hy1, h4⟩)
          have h4 : ((Ty.filter fun y => p y = j).card : ℝ) ≤ (T j).card +
              (X.filter fun y => ¬ Md H A I p x y).card := by
            exact_mod_cast (card_le_card h3).trans (card_union_le _ _)
          have h5 := hS.Ty_le x hxT
          have h6 : {y ∈ (X : Set V) | ¬ Md H A I p x y} =
            ((X.filter fun y => ¬ Md H A I p x y : Finset V) : Set V) := by ext; simp
          rw [h6, Set.ncard_coe_finset] at h5
          linarith
      exact_mod_cast h2
  have hsub : I.powersetCard 2 ⊆ A.powersetCard 2 := powersetCard_mono hS.I_sub
  have h1 : (two H A X : ℝ) = ∑ Q ∈ A.powersetCard 2 \ I.powersetCard 2,
      ((X.filter fun x => insert x Q ∈ H).card : ℝ) +
      ∑ Q ∈ I.powersetCard 2, ((X.filter fun x => insert x Q ∈ H).card : ℝ) := by
    rw [sum_sdiff hsub, two]; push_cast; rfl
  have h2 : ∑ Q ∈ A.powersetCard 2 \ I.powersetCard 2, ((X.filter fun x => insert x Q ∈ H).card : ℝ) ≤
      ((q.choose 2 : ℝ) - h.choose 2) * k := by
    refine (sum_le_card_nsmul _ _ k fun Q _ => by
      rw [hk]; exact_mod_cast card_filter_le X _).trans_eq ?_
    rw [nsmul_eq_mul, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_powersetCard,
      card_powersetCard, hA, hIc]
  have h3 : ∑ Q ∈ I.powersetCard 2, ((X.filter fun x => insert x Q ∈ H).card : ℝ) ≤
      h.choose 2 * E := by
    refine (sum_le_card_nsmul _ _ E fun Q hQ => ?_).trans_eq ?_
    · exact le_trans (by exact_mod_cast card_le_card (key Q hQ)) hS.Ty_card
    · rw [nsmul_eq_mul, card_powersetCard, hIc]
  linarith

end OrderedStarCliques
