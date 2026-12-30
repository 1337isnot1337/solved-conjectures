import Conjectures.OrderedStarCliques.Structure

/-!
# More high-degree vertices than stars: `s > q`
-/

namespace OrderedStarCliques

open Finset FullStarMatching

variable {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {A X Ty : Finset V}
  {s q K : ℕ} {η : ℝ}

theorem dfc_lk (hH : IsTripleSystem H) (hA : A.card = s) (x y : X) :
    dfc (pal (lk H A X)) x y = s - cn H A x.1 y.1 := by
  classical
  have h1 : (pal (lk H A X) x y).card = cn H A x.1 y.1 := by
    rw [cn, ← card_map (Function.Embedding.subtype _)]
    congr 1; ext c
    simp only [mem_map, mem_pal, Function.Embedding.coe_subtype, mem_inter]
    constructor
    · rintro ⟨c, h, rfl⟩; exact ⟨c.2, mem_tl.2 h.2⟩
    · rintro ⟨hc, h⟩
      refine ⟨⟨c, hc⟩, ⟨?_, mem_tl.1 h⟩, rfl⟩
      rintro rfl
      have h2 : c ∈ A ∩ tl H x.1 x.1 := mem_inter.2 ⟨hc, h⟩
      rw [card_eq_zero.1 (cn_self hH x.1)] at h2
      simp at h2
  rw [dfc, card_compl, h1, Fintype.card_coe, hA]

/-- The deficits from a vertex to a full transversal. -/
theorem transversal_deficit (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H) (hq : 1 ≤ q)
    (hqs : q ≤ s) (hA : A.card = s) (hAX : Disjoint A X) {x : V} (hx : x ∈ X) (v : Fin q → V)
    (hvX : ∀ j, v j ∈ X) (hvx : ∀ j, v j ≠ x) (hinj : Function.Injective v)
    (hfull : ∀ i j, i ≠ j → A ⊆ tl H (v i) (v j)) :
    s ≤ ∑ j, (s - cn H A x (v j)) ∧ (∑ j, (s - cn H A x (v j)) = s →
      ∃ D, s - cn H A x (v D) = s ∧ ∀ j, j ≠ D → s - cn H A x (v j) = 0) := by
  classical
  have hfree : PatFree q (pal (lk H A X)) := by
    by_contra h; exact lk_free hF hAX (hasOrderedPattern_iff.2 h)
  let v' : Fin q → X := fun j => ⟨v j, hvX j⟩
  have hv' : Function.Injective v' := fun i j h => hinj (congrArg Subtype.val h)
  have hs : ∑ u ∈ univ.image v', dfc (pal (lk H A X)) ⟨x, hx⟩ u = ∑ j, (s - cn H A x (v j)) := by
    rw [sum_image hv'.injOn]
    exact sum_congr rfl fun j _ => dfc_lk hH hA _ _
  obtain ⟨h1, h2⟩ := full_clique_deficit hq (by simpa [hA] using hqs) hfree (pal_comm _)
    (Q := univ.image v') (by rw [card_image_of_injective _ hv']; simp)
    (by
      intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      have hij : i ≠ j := fun h => hab (h ▸ rfl)
      refine eq_univ_iff_forall.2 fun c => mem_pal.2 ⟨hab, mem_tl.1 (hfull i j hij c.2)⟩)
    (x := ⟨x, hx⟩) (by
      intro h; obtain ⟨j, -, hj⟩ := mem_image.1 h
      exact hvx j (congrArg Subtype.val hj))
  rw [hs] at h1 h2
  simp only [Fintype.card_coe, hA] at h1 h2
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨u, hu, hu1, hu2⟩ := h2 h
  obtain ⟨D, -, rfl⟩ := mem_image.1 hu
  refine ⟨D, ?_, fun j hj => ?_⟩
  · have := dfc_lk hH hA ⟨x, hx⟩ (v' D)
    rw [← this, dfc, hu1]; simp [hA]
  · have := dfc_lk hH hA ⟨x, hx⟩ (v' j)
    rw [← this, dfc, hu2 (v' j) (mem_image_of_mem _ (mem_univ _)) (fun h => hj (hv' h))]; simp

/-- Typical vertices in a part. -/
theorem part_card {I : Finset V} {h : ℕ} {p : V → Fin h} (hS : Struct H A s q K η X Ty I h p)
    (j : Fin h) :
    (X.card : ℝ) / h - 1 - η * X.card ≤ (Ty.filter fun y => p y = j).card := by
  have hh : (0 : ℝ) < h := by exact_mod_cast hS.one_le
  have h1 : (X.card : ℝ) / h ≤ (X.filter fun y => p y = j).card + 1 := by
    rw [div_le_iff₀ hh]; have := hS.size j; linarith
  have h2 : (X.filter fun y => p y = j) ⊆ (Ty.filter fun y => p y = j) ∪ (X \ Ty) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    by_cases h3 : y ∈ Ty
    · exact mem_union_left _ (mem_filter.2 ⟨h3, h2⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨h1, h3⟩)
  have h3 : ((X.filter fun y => p y = j).card : ℝ) ≤ (Ty.filter fun y => p y = j).card + (X \ Ty).card := by
    exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
  have := hS.Ty_card
  linarith

theorem wrong_le {I : Finset V} {h : ℕ} {p : V → Fin h} (hS : Struct H A s q K η X Ty I h p)
    {v : V} (hv : v ∈ Ty) : {y ∈ (X : Set V) | ¬ Md H A I p v y}.ncard ≤ ⌊η * X.card⌋₊ :=
  Nat.le_floor (hS.Ty_le v hv)

variable {p : V → Fin q}

/-- Every remaining vertex is joined in all colors to nearly all vertices outside one part. -/
theorem exists_own_part (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H) (hq : 1 ≤ q)
    (hqs : q ≤ s) (hA : A.card = s) (hS : Struct H A s q K η X Ty A q p) (hη : 0 < η)
    (hη1 : η * ((2 * q + 1) * (16 * q * (s + 1))) ≤ 1) (hK : 32 * q * (s + 1) ≤ K)
    {x : V} (hx : x ∈ X) :
    ∃ D : Fin q, ((X.filter fun y => p y ≠ D ∧ ¬ A ⊆ tl H x y).card : ℝ) ≤ X.card / (4 * q) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set k : ℝ := (X.card : ℝ) with hk
  have hkK : 32 * q * ((s : ℝ) + 1) ≤ k := by rw [hk]; exact_mod_cast hK.trans hS.big
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hkK
  set E : ℝ := η * k with hE
  have hE0 : 0 < E := by positivity
  have hE1 : (2 * q + 1) * E * (16 * q * (s + 1)) ≤ k := by
    have := mul_le_mul_of_nonneg_right hη1 hk0.le
    calc _ = η * ((2 * q + 1) * (16 * q * (s + 1))) * k := by rw [hE]; ring
      _ ≤ _ := by linarith
  -- the total error
  set τ : ℝ := (2 * q + 1) * E + 2 with hτ
  have hτ1 : τ * (8 * q * (s + 1)) ≤ k := by
    have : τ * (8 * q * (s + 1)) = (2 * q + 1) * E * (16 * q * (s + 1)) / 2 +
      32 * q * (s + 1) / 2 := by rw [hτ]; ring
    rw [this]; linarith
  have hτ0 : 0 < τ := by positivity
  let d : V → ℕ := fun y => s - cn H A x y
  have hds : ∀ y, d y ≤ s := fun y => Nat.sub_le _ _
  let P : Fin q → Finset V := fun j => (Ty.filter fun y => p y = j).erase x
  have hPc : ∀ j, k / q - 2 - E ≤ (P j).card := by
    intro j
    have h1 := part_card hS j
    have h2 : (Ty.filter fun y => p y = j).card ≤ (P j).card + 1 := by
      have h3 := pred_card_le_card_erase (s := Ty.filter fun y => p y = j) (a := x)
      change _ - 1 ≤ (P j).card at h3; omega
    have h3 : ((Ty.filter fun y => p y = j).card : ℝ) ≤ (P j).card + 1 := by exact_mod_cast h2
    linarith
  have hkq : 8 * τ * (s + 1) ≤ k / q := by rw [le_div_iff₀ hq0]; linarith
  have hqE : 0 ≤ q * E := by positivity
  have hτs : τ ≤ τ * (s + 1) := by nlinarith
  have hex : ∀ j, ∃ α : ℕ, 2 * q * E ≤ ((P j).filter fun y => d y ≤ α).card := by
    intro j
    refine ⟨s, ?_⟩
    rw [filter_true_of_mem fun y _ => hds y]
    refine le_trans ?_ (hPc j)
    have : 2 * q * E = τ - 2 - E := by rw [hτ]; ring
    rw [this]; linarith
  let α : Fin q → ℕ := fun j => Nat.find (hex j)
  have hα : ∀ j, 2 * q * E ≤ ((P j).filter fun y => d y ≤ α j).card := fun j => Nat.find_spec (hex j)
  have hαmin : ∀ j, ((P j).filter fun y => d y < α j).card ≤ 2 * q * E := by
    intro j
    rcases Nat.eq_zero_or_pos (α j) with h | h
    · rw [h]; simp; positivity
    · have h1 := Nat.find_min (hex j) (m := α j - 1) (Nat.sub_lt h one_pos)
      have h2 : ((P j).filter fun y => d y < α j) = (P j).filter fun y => d y ≤ α j - 1 :=
        filter_congr fun y _ => by omega
      rw [h2]; exact (not_le.1 h1).le
  -- a transversal of typical vertices
  obtain ⟨v, Q₁, hv, -, -, -, hM⟩ := exists_model_clique (H := H) (A := A) (I := A) (X := X) (p := p)
    (e := ⌊E⌋₊) (m := 0) (fun j => (P j).filter fun y => d y ≤ α j) ⟨0, hq⟩
    (fun j y hy => by
      have h1 := mem_filter.1 (mem_of_mem_erase (mem_filter.1 hy).1)
      exact ⟨hS.Ty_sub h1.1, h1.2⟩)
    (fun j y hy => wrong_le hS (mem_filter.1 (mem_of_mem_erase (mem_filter.1 hy).1)).1)
    (fun j => by
      have h1 : (⌊E⌋₊ : ℝ) ≤ E := Nat.floor_le hE0.le
      have h2 : ((q + 0) * ⌊E⌋₊ : ℝ) < ((P j).filter fun y => d y ≤ α j).card := by
        refine lt_of_lt_of_le ?_ (hα j)
        have : q * (⌊E⌋₊ : ℝ) ≤ q * E := mul_le_mul_of_nonneg_left h1 hq0.le
        have : 0 < q * E := by positivity
        linarith
      exact_mod_cast h2)
  have hvP : ∀ j, v j ∈ P j ∧ d (v j) ≤ α j := fun j => mem_filter.1 (hv j)
  have hvT : ∀ j, v j ∈ Ty ∧ p (v j) = j := fun j => mem_filter.1 (mem_of_mem_erase (hvP j).1)
  have hvinj : Function.Injective v := fun i j h => by rw [← (hvT i).2, ← (hvT j).2, h]
  obtain ⟨h1, h2⟩ := transversal_deficit hH hF hq hqs hA
    (disjoint_of_subset_right hS.sub disjoint_compl_right) hx v (fun j => hS.Ty_sub (hvT j).1)
    (fun j => ne_of_mem_erase (hvP j).1) hvinj (fun i j hij c hc => by
      have := hM (v i) (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) (v j)
        (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) (hvinj.ne hij)
      exact (this.2 c hc).2 fun _ => by rw [(hvT i).2, (hvT j).2]; exact hij)
  change s ≤ ∑ j, d (v j) at h1
  change ∑ j, d (v j) = s → ∃ D, d (v D) = s ∧ ∀ j, j ≠ D → d (v j) = 0 at h2
  -- the deficit sum in each part
  have hpart : ∀ j, (α j : ℝ) * (k / q - τ) ≤ ∑ y ∈ X.filter fun y => p y = j, (d y : ℝ) := by
    intro j
    have e1 : k / q - τ ≤ ((P j).filter fun y => ¬ d y < α j).card := by
      have e2 := card_filter_add_card_filter_not (s := P j) (fun y => d y < α j)
      have e3 : (((P j).filter fun y => d y < α j).card : ℝ) +
        ((P j).filter fun y => ¬ d y < α j).card = (P j).card := by exact_mod_cast e2
      have e4 := hαmin j
      have e5 := hPc j
      have : τ = 2 * q * E + E + 2 := by rw [hτ]; ring
      linarith
    calc (α j : ℝ) * (k / q - τ) ≤ α j * ((P j).filter fun y => ¬ d y < α j).card :=
          mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)
      _ = ∑ _y ∈ (P j).filter fun y => ¬ d y < α j, (α j : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ (P j).filter fun y => ¬ d y < α j, (d y : ℝ) :=
          sum_le_sum fun y hy => by exact_mod_cast not_lt.1 (mem_filter.1 hy).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun y hy => by
          have := mem_filter.1 (mem_of_mem_erase (mem_filter.1 hy).1)
          exact mem_filter.2 ⟨hS.Ty_sub this.1, this.2⟩) fun _ _ _ => Nat.cast_nonneg _
  have hdeg : ∑ y ∈ X, (d y : ℝ) ≤ s * (k / q) + E / q := by
    have e1 := hS.deg x hx
    have e2 : ∀ y, (d y : ℝ) = s - cn H A x y := fun y =>
      Nat.cast_sub (hA ▸ cn_le x y)
    simp_rw [e2]
    have e3 : (s : ℝ) * (k / q) + E / q = (s * k + η * k) / q := by rw [hE]; ring
    rw [e3, le_div_iff₀ hq0]; linarith
  have hfib : ∑ j, ∑ y ∈ X.filter fun y => p y = j, (d y : ℝ) = ∑ y ∈ X, (d y : ℝ) :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  have hEq : E / q ≤ τ := by
    rw [div_le_iff₀ hq0]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hsum : ∑ j, α j ≤ s := by
    by_contra! hlt
    have e1 : ((s : ℝ) + 1) ≤ ∑ j, (α j : ℝ) := by exact_mod_cast hlt
    have e2 : (∑ j, (α j : ℝ)) * (k / q - τ) ≤ s * (k / q) + E / q := by
      rw [sum_mul]; exact ((sum_le_sum fun j _ => hpart j).trans_eq hfib).trans hdeg
    have e3 : 0 ≤ k / q - τ := by linarith
    have e4 := mul_le_mul_of_nonneg_right e1 e3
    have e5 : ((s : ℝ) + 1) * (k / q - τ) = s * (k / q) + k / q - τ * (s + 1) := by ring
    linarith
  have hge : ∑ j, d (v j) ≤ ∑ j, α j := sum_le_sum fun j _ => (hvP j).2
  obtain ⟨D, hD, -⟩ := h2 (by omega)
  refine ⟨D, ?_⟩
  have hαD : (s : ℝ) ≤ α D := by exact_mod_cast hD ▸ (hvP D).2
  have h3 : (((X.filter fun y => p y ≠ D ∧ ¬ A ⊆ tl H x y).card : ℕ) : ℝ) ≤
      ∑ y ∈ X.filter fun y => ¬ p y = D, (d y : ℝ) := by
    have e1 : (X.filter fun y => p y ≠ D ∧ ¬ A ⊆ tl H x y) =
        (X.filter fun y => ¬ p y = D).filter fun y => ¬ A ⊆ tl H x y := by rw [filter_filter]
    rw [e1, card_filter]
    push_cast
    refine sum_le_sum fun y _ => ?_
    split_ifs with h4
    · exact Nat.cast_nonneg _
    · have : 0 < d y := by
        have e2 : cn H A x y < s := by
          rw [← hA]
          refine card_lt_card ⟨inter_subset_left, fun h => h4 fun c hc => (mem_inter.1 (h hc)).2⟩
        simp only [d]; omega
      exact_mod_cast this
  refine h3.trans ?_
  have h4 := sum_filter_add_sum_filter_not X (fun y => p y = D) fun y => (d y : ℝ)
  have h5 := hpart D
  have h6 : (s : ℝ) * (k / q - τ) ≤ α D * (k / q - τ) :=
    mul_le_mul_of_nonneg_right hαD (by linarith)
  have h7 : k / (4 * q) = k / q / 4 := by field_simp
  have h8 : (s : ℝ) * (k / q - τ) = s * (k / q) - τ * (s + 1) + τ := by ring
  rw [h7]; linarith

/-- No triple has two vertices in `A` and one among the remaining vertices. -/
theorem two_eq_zero (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H) (hq : 2 ≤ q)
    (hqs : q ≤ s) (hA : A.card = s) (hS : Struct H A s q K η X Ty A q p) (hη : 0 < η)
    (hη1 : η * ((2 * q + 1) * (16 * q * (s + 1))) ≤ 1) (hK : 32 * q * (s + 1) ≤ K) :
    two H A X = 0 := by
  classical
  refine sum_eq_zero fun Q hQ => card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx hxQ => ?_)
  obtain ⟨hQA, hQc⟩ := mem_powersetCard.1 hQ
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hQc
  have ha : a ∈ A := hQA (by simp)
  have hb : b ∈ A := hQA (by simp)
  obtain ⟨D, hD⟩ := exists_own_part hH hF (by omega) hqs hA hS hη hη1 hK hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set k : ℝ := (X.card : ℝ) with hk
  have hkK : 32 * q * ((s : ℝ) + 1) ≤ k := by rw [hk]; exact_mod_cast hK.trans hS.big
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hkK
  set E : ℝ := η * k with hE
  have hE0 : 0 < E := by positivity
  have hE1 : (2 * q + 1) * E * (16 * q * (s + 1)) ≤ k := by
    have := mul_le_mul_of_nonneg_right hη1 hk0.le
    calc _ = η * ((2 * q + 1) * (16 * q * (s + 1))) * k := by rw [hE]; ring
      _ ≤ _ := by linarith
  have h16 : 16 * ((2 * q + 1) * E) ≤ k / q := by
    rw [le_div_iff₀ hq0]
    have : 0 ≤ (2 * q + 1) * E * (16 * q * s) := by positivity
    nlinarith
  have h32 : (32 : ℝ) ≤ k / q := by
    rw [le_div_iff₀ hq0]
    have : 0 ≤ (q : ℝ) * s := by positivity
    nlinarith
  have hqE : 0 ≤ q * E := by positivity
  have hfl : (⌊E⌋₊ : ℝ) ≤ E := Nat.floor_le hE0.le
  have hqfl : q * (⌊E⌋₊ : ℝ) ≤ q * E := mul_le_mul_of_nonneg_left hfl hq0.le
  let T : Fin q → Finset V := fun j => if j = D then (Ty.filter fun y => p y = D).erase x else
    Ty.filter fun y => p y = j ∧ ({b, x, y} : Finset V) ∈ H
  have hT : ∀ j, ∀ v ∈ T j, v ∈ Ty ∧ p v = j := by
    intro j v hv
    simp only [T] at hv
    split_ifs at hv with h
    · rw [h]; exact mem_filter.1 (mem_of_mem_erase hv)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hv; exact ⟨h1, h2.1⟩
  refine no_two_partite (I := A) (p := p) (e := ⌊E⌋₊) hH hF
    (disjoint_of_subset_right hS.sub disjoint_compl_right) subset_rfl (by omega) hq le_rfl (by simp)
    hx ha hb (a := a) (b := b) ?_ D T (fun j v hv => ⟨hS.Ty_sub (hT j v hv).1, (hT j v hv).2⟩)
    (by simp [T]) (fun j hj v hv => ?_) (fun j v hv => wrong_le hS (hT j v hv).1) (fun j => ?_)
  · have : ({a, b, x} : Finset V) = insert x {a, b} := by ext z; simp; tauto
    rw [this]; exact hxQ
  · simp only [T, hj, ite_false] at hv
    exact (mem_filter.1 hv).2.2
  · have h1 := part_card hS j
    have h2 : (q * ⌊E⌋₊ : ℝ) < (T j).card := by
      by_cases hj : j = D
      · have h3 : T j = (Ty.filter fun y => p y = j).erase x := by simp only [T, hj, ite_true]
        have h4 : (Ty.filter fun y => p y = j).card ≤ (T j).card + 1 := by
          rw [h3]
          have := pred_card_le_card_erase (s := Ty.filter fun y => p y = j) (a := x); omega
        have h5 : ((Ty.filter fun y => p y = j).card : ℝ) ≤ (T j).card + 1 := by exact_mod_cast h4
        linarith
      · have h3 : (Ty.filter fun y => p y = j) ⊆
            T j ∪ X.filter fun y => p y ≠ D ∧ ¬ A ⊆ tl H x y := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          by_cases h4 : A ⊆ tl H x y
          · refine mem_union_left _ ?_
            simp only [T, hj, ite_false]
            exact mem_filter.2 ⟨hy1, hy2, mem_tl.1 (h4 hb)⟩
          · exact mem_union_right _ (mem_filter.2 ⟨hS.Ty_sub hy1, hy2 ▸ hj, h4⟩)
        have h4 : ((Ty.filter fun y => p y = j).card : ℝ) ≤ (T j).card +
            (X.filter fun y => p y ≠ D ∧ ¬ A ⊆ tl H x y).card := by
          exact_mod_cast (card_le_card h3).trans (card_union_le _ _)
        have h7 : k / (4 * q) = k / q / 4 := by field_simp
        rw [h7] at hD
        linarith
    exact_mod_cast h2

/-- The triples inside `A` do not contain `F_{P,q}`. -/
theorem ins_free (hF : ¬ ContainsFP (q + 1) H) (hq : 2 ≤ q) (hqs : q ≤ s)
    (hS : Struct H A s q K η X Ty A q p) (hη : 0 < η)
    (hη1 : η * ((2 * q + 1) * (16 * q * (s + 1))) ≤ 1) (hK : 32 * q * (s + 1) ≤ K) :
    ¬ ContainsFP q (ins H A) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  intro hc
  obtain ⟨S₀, Γ₀, hR, hd, hSc, hmem⟩ := realize_of_containsFP hc
  have hsub : ∀ v ∈ S₀ ∪ Γ₀, v ∈ A := fun v hv => by
    obtain ⟨e, he, hve⟩ := hmem v hv (by omega)
    exact (mem_filter.1 he).2 hve
  have hR' : Realize (tl H) S₀ Γ₀ := hR.mono fun x _ y _ _ c hc =>
    mem_tl.2 (mem_filter.1 (mem_tl.1 hc)).1
  have hq0 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set k : ℝ := (X.card : ℝ) with hk
  have hkK : 32 * (r + 1 : ℕ) * ((s : ℝ) + 1) ≤ k := by rw [hk]; exact_mod_cast hK.trans hS.big
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hkK
  have hE0 : 0 < η * k := by positivity
  have hE1 : (2 * (r + 1 : ℕ) + 1) * (η * k) * (16 * (r + 1 : ℕ) * (s + 1)) ≤ k := by
    have := mul_le_mul_of_nonneg_right hη1 hk0.le
    calc _ = η * ((2 * (r + 1 : ℕ) + 1) * (16 * (r + 1 : ℕ) * (s + 1))) * k := by ring
      _ ≤ _ := by linarith
  set Q : ℝ := ((r + 1 : ℕ) : ℝ)
  have h16 : 16 * ((2 * Q + 1) * (η * k)) ≤ k / Q := by
    rw [le_div_iff₀ hq0]
    have : 0 ≤ (2 * Q + 1) * (η * k) * (16 * Q * s) := by positivity
    nlinarith
  have h32 : (32 : ℝ) ≤ k / Q := by
    rw [le_div_iff₀ hq0]
    have : 0 ≤ Q * s := by positivity
    nlinarith
  have hqE : 0 ≤ Q * (η * k) := by positivity
  have hfl : (⌊η * k⌋₊ : ℝ) ≤ η * k := Nat.floor_le hE0.le
  have hqfl : Q * (⌊η * k⌋₊ : ℝ) ≤ Q * (η * k) := mul_le_mul_of_nonneg_left hfl hq0.le
  obtain ⟨v, Q₁, hv, -, -, -, hM⟩ := exists_model_clique (H := H) (A := A) (I := A) (X := X) (p := p)
    (e := ⌊η * k⌋₊) (m := 0) (fun j => Ty.filter fun y => p y = j) ⟨0, by omega⟩
    (fun j y hy => ⟨hS.Ty_sub (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩)
    (fun j y hy => wrong_le hS (mem_filter.1 hy).1)
    (fun j => by
      have h1 := part_card hS j
      have h2 : (Q * ⌊η * k⌋₊ : ℝ) < (Ty.filter fun y => p y = j).card := by linarith
      rw [add_zero, ← Nat.cast_lt (α := ℝ), Nat.cast_mul]; exact h2)
  let i₀ : Fin (r + 1) := ⟨0, by omega⟩
  let i₁ : Fin (r + 1) := ⟨1, by omega⟩
  have hv0 := mem_filter.1 (hv i₀)
  have hv1 := mem_filter.1 (hv i₁)
  have hpne : p (v i₀) ≠ p (v i₁) := by
    rw [hv0.2, hv1.2]; intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  have hne : v i₀ ≠ v i₁ := fun h => hpne (h ▸ rfl)
  have hfull := (hM (v i₀) (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) (v i₁)
    (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) hne).2
  have hnA : ∀ i, v i ∉ A := fun i =>
    mem_compl.1 (hS.sub (hS.Ty_sub (mem_filter.1 (hv i)).1))
  have hR2 := Realize.cons (x := v i₀) (c := v i₁) (fun h => hnA _ (hsub _ (mem_union_left _ h)))
    (fun h => hnA _ (hsub _ (mem_union_right _ h))) (fun a ha => by
      have haA := hsub a (mem_union_left _ ha)
      have := mem_tl.1 ((hfull a haA).2 fun _ => hpne)
      refine mem_tl.2 ?_
      rwa [show ({v i₁, v i₀, a} : Finset V) = {a, v i₀, v i₁} by ext z; simp; tauto]) hR'
  refine hF (containsFP_of_realize hR2 ?_ ?_)
  · rw [disjoint_left]
    intro z hz hz'
    rcases mem_insert.1 hz with h1 | h1 <;> rcases mem_insert.1 hz' with h2 | h2
    · exact hne (h1.symm.trans h2)
    · exact hnA _ (h1 ▸ hsub z (mem_union_right _ h2))
    · exact hnA _ (h2 ▸ hsub z (mem_union_left _ h1))
    · exact disjoint_left.1 hd h1 h2
  · rw [card_insert_of_notMem (fun h => hnA _ (hsub _ (mem_union_left _ h))), hSc]

end OrderedStarCliques
