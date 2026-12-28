import Conjectures.ErdosPurdyIsoscelesTriangles.Build

/-!
# The local extremal counts, for unordered pairs and triples

The circle lemma, the center correction, the axial lemma, and the loss on the odd-dimensional
support when collinear midpoint triples are counted.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

/-- Ordered pairs with a symmetric relation are twice the unordered ones. -/
lemma pairs_two {α : Type*} (R : α → α → Prop) (hR : ∀ x y, R x y → R y x) (X : Finset α) :
    #{t ∈ X ×ˢ X | t.1 ≠ t.2 ∧ R t.1 t.2} =
      2 * #{T ∈ X.powersetCard 2 | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ R x y} := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  rw [card_eq_sum_card_fiberwise (f := fun t : α × α => ({t.1, t.2} : Finset α))
    (t := {T ∈ X.powersetCard 2 | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ R x y})]
  · refine sum_congr rfl fun T hT => ?_
    obtain ⟨h1, x, hx, y, hy, hxy, h⟩ := mem_filter.1 hT
    obtain ⟨hTX, hT2⟩ := mem_powersetCard.1 h1
    have hTe : T = {x, y} := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.2 hy))
      (by rw [hT2, card_pair hxy])).symm
    have : ({t ∈ {t ∈ X ×ˢ X | t.1 ≠ t.2 ∧ R t.1 t.2} | ({t.1, t.2} : Finset α) = T} :
        Finset (α × α)) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      rw [mem_filter, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, huv, _⟩, he⟩
        dsimp only at huv he
        have hu : u ∈ T := by rw [← he]; simp
        have hv : v ∈ T := by rw [← he]; simp
        rw [hTe, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hTX hx, hTX hy⟩, hxy, h⟩, hTe.symm⟩
        · exact ⟨⟨⟨hTX hy, hTX hx⟩, hxy.symm, hR _ _ h⟩, by rw [hTe, pair_comm]⟩
    rw [this, card_pair]
    intro h2; exact hxy (Prod.mk.inj h2).1
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨h4, h5⟩ := mem_product.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset h4
      (singleton_subset_iff.2 h5), card_pair h2⟩, t.1, by simp, t.2, by simp, h2, h3⟩)

/-! ### Triples of heights -/

/-- The number of unordered pairs of heights related by the opposite or predecessor condition. -/
noncomputable def heightPairs (A : Finset ℝ) : ℕ :=
  #{T ∈ A.powersetCard 2 | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ (x = -y ∨ x = fh y ∨ y = fh x)}

/-- The number of nontrivial three-term arithmetic progressions, as unordered triples. -/
noncomputable def progressions (A : Finset ℝ) : ℕ :=
  #{T ∈ A.powersetCard 3 | ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ y + z = 2 * x}

lemma heightPairs_eq (A : Finset ℝ) : axPairs A = 2 * heightPairs A := by
  have key := pairs_two (fun x y => x = -y ∨ x = fh y ∨ y = fh x) (fun x y h => ?_) A
  · rw [heightPairs, axPairs]
    refine Eq.trans ?_ (key.trans ?_)
    · unfold AxRel; congr
    · congr
  rcases h with h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

lemma real_dist_eq {x y z : ℝ} (h : y ≠ z) : dist x y = dist x z ↔ y + z = 2 * x := by
  rw [Real.dist_eq, Real.dist_eq, abs_eq_abs]
  constructor
  · rintro (h1 | h1)
    · exact absurd (by linarith) h
    · linarith
  · intro h1; exact Or.inr (by linarith)

lemma progressions_eq (A : Finset ℝ) : progressions A = cnt True A := by
  rw [cnt_true, equalSidesCount, progressions]
  congr 1
  refine filter_congr fun T _ => ?_
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, h1, h2, h3, h⟩
    exact ⟨x, hx, y, hy, z, hz, h1, h2, h3, (real_dist_eq h3).2 h⟩
  · rintro ⟨x, hx, y, hy, z, hz, h1, h2, h3, h⟩
    exact ⟨x, hx, y, hy, z, hz, h1, h2, h3, (real_dist_eq h3).1 h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The number of unordered pairs of `L` completing `x` to a noncollinear isosceles triple. -/
noncomputable def axialPairs (x : E) (L : Finset E) : ℕ :=
  #{T ∈ L.powersetCard 2 | HasEqualSides (insert x T) ∧
    ¬ Collinear ℝ ((insert x T : Finset E) : Set E)}

/-- The number of unordered pairs of points of `X` that are antipodal with respect to `o`. -/
noncomputable def antipodalPairs (o : E) (X : Finset E) : ℕ :=
  #{T ∈ X.powersetCard 2 | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x + y = (2 : ℝ) • o}

lemma nc_single_axial {x : E} {L : Finset E} (hx : x ∉ L) :
    (nc False {x} L L : ℤ) = #L * (#L - 1) - 2 * axialPairs x L := by
  have h1 : #{t ∈ L ×ˢ L | t.1 ≠ t.2 ∧ Tri False x t.1 t.2} = 2 * axialPairs x L := by
    rw [pairs_two (fun y z => Tri False x y z) (fun y z h => h.rot.swap.rot.rot) L, axialPairs]
    congr 2
    refine filter_congr fun T hT => ?_
    obtain ⟨hTL, hT2⟩ := mem_powersetCard.1 hT
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hT2
    have hu : x ≠ u := by rintro rfl; exact hx (hTL (by simp))
    have hv : x ≠ v := by rintro rfl; exact hx (hTL (by simp))
    constructor
    · rintro ⟨y, hy, z, hz, hyz, h⟩
      have h2 : ({x, y, z} : Finset E) = {x, u, v} := by
        simp only [mem_insert, mem_singleton] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact absurd rfl hyz
        · rfl
        · rw [pair_comm]
        · exact absurd rfl hyz
      have h3 := h.2.2.2
      rw [h2] at h3
      exact ⟨h3.1, h3.2.resolve_left id⟩
    · rintro ⟨h3, h4⟩
      exact ⟨u, by simp, v, by simp, huv, hu, hv, huv, h3, Or.inr h4⟩
  have h2 : nc False {x} L L + #{t ∈ L ×ˢ L | t.1 ≠ t.2 ∧ Tri False x t.1 t.2} = #L.offDiag := by
    rw [nc, sum_singleton, ← sum_product', ← card_filter,
      ← card_union_of_disjoint]
    · congr 1
      ext ⟨y, z⟩
      rw [mem_union, mem_filter, mem_filter, mem_offDiag, mem_product]
      constructor
      · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        · exact ⟨h3.1, h3.2, h4.2.2.1⟩
        · exact ⟨h3.1, h3.2, h4.1⟩
      · rintro ⟨h3, h4, h5⟩
        by_cases h : Tri False x y z
        · exact Or.inr ⟨⟨h3, h4⟩, h5, h⟩
        · exact Or.inl ⟨⟨h3, h4⟩, fun e => hx (by rw [e]; exact h3),
            fun e => hx (by rw [e]; exact h4), h5, h⟩
    · rw [disjoint_left]
      intro t h3 h4
      exact (mem_filter.1 h3).2.2.2.2 (mem_filter.1 h4).2.2
  rw [h1, offDiag_card] at h2
  have h3 : #L ≤ #L * #L := Nat.le_mul_self _
  zify [h3] at h2
  linarith

variable [FiniteDimensional ℝ E]

/-- **Axial lemma, upper bound.** Here `x` is a point of the circle of radius `ρ` about `o` in
the plane `o + P`, and `L` lies on the perpendicular line `o + W`. -/
theorem axialPairs_le {P W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) (hPW : P ⟂ W) {o x : E}
    {ρ : ℝ} (hρ : 0 < ρ) (hx : x - o ∈ P ∧ ‖x - o‖ = ρ) {L : Finset E}
    (hL : ∀ y ∈ L, y - o ∈ W) :
    (axialPairs x L : ℤ) ≤ J #L - if o ∈ L then 1 else 0 := by
  have hxL : x ∉ L := fun h => OnCirc.ne_center hρ hx (sub_eq_zero.1 (inner_self_eq_zero.1
    (inner_zero hPW hx.1 (hL x h))))
  have h1 := line_loss hW hρ False (C := {x}) (fun y hy => ⟨P, hPW, by
    rw [mem_singleton.1 hy]; exact hx⟩) hL
  rw [nc_single_axial hxL, card_singleton] at h1
  split_ifs at h1 ⊢ <;> push_cast at h1 <;> linarith

/-- **Axial lemma, attainment.** For `m ≥ 4` one set of `m` points of the line avoiding the center
attains `J m` simultaneously for every point of every perpendicular circle of radius `ρ`. -/
theorem axialPairs_attained {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) (o : E) {ρ : ℝ}
    (hρ : 0 < ρ) {m : ℕ} (hm : 4 ≤ m) : ∃ L : Finset E, #L = m ∧ (∀ y ∈ L, y - o ∈ W) ∧ o ∉ L ∧
      ∀ (P : Submodule ℝ E) (x : E), P ⟂ W → x - o ∈ P ∧ ‖x - o‖ = ρ →
        (axialPairs x L : ℤ) = J m := by
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_line_set hW o hρ hm
  refine ⟨L, h1, h2, h3, fun P x hPW hx => ?_⟩
  have hxL : x ∉ L := fun h => OnCirc.ne_center hρ hx (sub_eq_zero.1 (inner_self_eq_zero.1
    (inner_zero hPW hx.1 (h2 x h))))
  have h5 := h4 False {x} fun y hy => ⟨P, hPW, by rw [mem_singleton.1 hy]; exact hx⟩
  rw [nc_single_axial hxL, card_singleton, h1] at h5
  push_cast at h5; linarith

/-- **Circle lemma.** The largest number of isosceles triangles among `c` points of a circle. -/
theorem circle_max {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (o : E) {ρ : ℝ} (hρ : 0 < ρ)
    (c : ℕ) : IsGreatest {k : ℤ | ∃ X : Finset E, #X = c ∧
      (∀ x ∈ X, x - o ∈ P ∧ ‖x - o‖ = ρ) ∧ (triangleCount X : ℤ) = k} (T c) := by
  have key : ∀ X : Finset E, #X = c → (∀ x ∈ X, OnCirc o P ρ x) →
      (triangleCount X : ℤ) ≤ T c := by
    intro X hX hXo
    have h1 := cnt_add_nc False X
    have h2 := (circle_loss hP False hρ hXo).1
    rw [cnt_false, hX] at h1
    rw [hX, B] at h2
    linarith
  constructor
  · obtain ⟨X, h1, h2, h3, _⟩ := exists_circle_set hP False o hρ c
    refine ⟨X, h1, h2, le_antisymm (key X h1 h2) ?_⟩
    have h4 := cnt_add_nc False X
    rw [cnt_false, h1] at h4
    rw [B] at h3
    linarith
  · rintro k ⟨X, h1, h2, rfl⟩; exact key X h1 h2

lemma nc_antipodal {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {o : E} {ρ : ℝ} (hρ : 0 < ρ)
    {X : Finset E} (hX : ∀ x ∈ X, OnCirc o P ρ x) :
    nc False {o} X X = 2 * antipodalPairs o X := by
  obtain ⟨φ, h1, h2⟩ := exists_plane_iso hP
  rw [antipodalPairs, ← pairs_two (fun x y => x + y = (2 : ℝ) • o)
    (fun x y h => by rw [add_comm]; exact h) X, nc, sum_singleton, ← sum_product', ← card_filter]
  congr 1
  refine filter_congr fun t ht => ?_
  obtain ⟨hx, hy⟩ := mem_product.1 ht
  obtain ⟨z, hz⟩ := exists_cpt h2 hρ (hX _ hx)
  obtain ⟨w, hw⟩ := exists_cpt h2 hρ (hX _ hy)
  rw [← hz, ← hw, nt_center h1 False o hρ]
  have e : cpt φ o ρ z + cpt φ o ρ (-z) = (2 : ℝ) • o := by
    rw [cpt, cpt, Circle.coe_neg, map_neg, smul_neg, two_smul]; abel
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨(cpt_injective φ o hρ).ne (neg_ne z).symm, e⟩
  · rintro ⟨_, h⟩
    exact ⟨id, cpt_injective φ o hρ (add_left_cancel (h.trans e.symm))⟩

/-- **Center correction.** For `c ≥ 8`, subtracting the number of antipodal pairs lowers the
maximum by one exactly when `c ≡ 2 mod 6`. -/
theorem circle_center_max {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (o : E) {ρ : ℝ}
    (hρ : 0 < ρ) {c : ℕ} (hc : 8 ≤ c) : IsGreatest {k : ℤ | ∃ X : Finset E, #X = c ∧
      (∀ x ∈ X, x - o ∈ P ∧ ‖x - o‖ = ρ) ∧ (triangleCount X : ℤ) - antipodalPairs o X = k}
        (T c - if c % 6 = 2 then 1 else 0) := by
  have key : ∀ X : Finset E, #X = c → (∀ x ∈ X, OnCirc o P ρ x) →
      (triangleCount X : ℤ) - antipodalPairs o X ≤ T c - if c % 6 = 2 then 1 else 0 := by
    intro X hX hXo
    have h1 := cnt_add_nc False X
    have h2 := (circle_loss hP False hρ hXo).2 (by rw [hX]; exact hc)
    rw [cnt_false, hX] at h1
    rw [hX, nc_antipodal hP hρ hXo] at h2
    simp only [BB, B₀, B, ite_false] at h2
    push_cast at h2
    linarith
  constructor
  · obtain ⟨X, h1, h2, _, h3⟩ := exists_circle_set hP False o hρ c
    refine ⟨X, h1, h2, le_antisymm (key X h1 h2) ?_⟩
    have h4 := cnt_add_nc False X
    rw [cnt_false, h1] at h4
    rw [nc_antipodal hP hρ h2] at h3
    simp only [BB, B₀, B, ite_false] at h3
    push_cast at h3
    linarith
  · rintro k ⟨X, h1, h2, rfl⟩; exact key X h1 h2

lemma nc_line_heights {e : E} (he : ‖e‖ = 1) (o : E) {ρ : ℝ} (hρ : 0 < ρ) (A : Finset ℝ) :
    (nc True (A.image (lpt e o ρ)) (A.image (lpt e o ρ)) (A.image (lpt e o ρ)) : ℤ) =
      6 * ((#A).choose 3 : ℤ) - 6 * progressions A := by
  have hinj := lpt_injective he o hρ
  have h1 := cnt_add_nc True A
  have h2 : nc True (A.image (lpt e o ρ)) (A.image (lpt e o ρ)) (A.image (lpt e o ρ)) =
      nc True A A A := by
    unfold nc
    simp only [sum_image fun a _ b _ h => hinj h]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    have hdist : ∀ a b c d : ℝ, dist (lpt e o ρ a) (lpt e o ρ b) = dist (lpt e o ρ c) (lpt e o ρ d) ↔
        dist a b = dist c d := by
      intro a b c d
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lpt he, dist_lpt he,
        mul_right_inj' (pow_ne_zero 2 hρ.ne'), Real.dist_eq, Real.dist_eq, sq_eq_sq_iff_abs_eq_abs]
    have hT : Tri True (lpt e o ρ x) (lpt e o ρ y) (lpt e o ρ z) ↔ Tri True x y z := by
      constructor
      · rintro ⟨a, b, c, d, _⟩
        have a' : x ≠ y := fun h => a (by rw [h])
        have b' : x ≠ z := fun h => b (by rw [h])
        have c' : y ≠ z := fun h => c (by rw [h])
        refine ⟨a', b', c', (hasEqualSides_iff a' b' c').2 ?_, Or.inl trivial⟩
        simpa only [hdist] using (hasEqualSides_iff a b c).1 d
      · rintro ⟨a, b, c, d, _⟩
        refine ⟨hinj.ne a, hinj.ne b, hinj.ne c,
          (hasEqualSides_iff (hinj.ne a) (hinj.ne b) (hinj.ne c)).2 ?_, Or.inl trivial⟩
        simpa only [hdist] using (hasEqualSides_iff a b c).1 d
    have hN : Nt True (lpt e o ρ x) (lpt e o ρ y) (lpt e o ρ z) ↔ Nt True x y z := by
      unfold Nt; rw [hT, hinj.ne_iff, hinj.ne_iff, hinj.ne_iff]
    simp only [hN]
  rw [h2, progressions_eq]; linarith

/-- The maximum of the count with midpoint triples included, over all sets with prescribed heights
`A` on the line and prescribed circle sizes `c`.  The center is allowed. -/
theorem alternative_support_max {p : ℕ} (hE : Module.finrank ℝ E = 2 * p + 1)
    {P : Fin p → Submodule ℝ E} (hP2 : ∀ l, Module.finrank ℝ (P l) = 2)
    (hPP : ∀ l k, l ≠ k → P l ⟂ P k) {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1)
    (hPW : ∀ l, P l ⟂ W) {e : E} (he : ‖e‖ = 1) (heW : e ∈ W) (o : E) {ρ : ℝ} (hρ : 0 < ρ)
    (A : Finset ℝ) (c : Fin p → ℕ) :
    IsGreatest {k : ℤ | ∃ C : Fin p → Finset E, (∀ l, #(C l) = c l) ∧
      (∀ l, ∀ x ∈ C l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∧
      (equalSidesCount (univ.biUnion C ∪ A.image fun h => o + (ρ * h) • e) : ℤ) = k}
      (((∑ l, c l + #A).choose 3 : ℤ) - (∑ l, B (c l) + ((#A).choose 3 : ℤ) - progressions A +
        (∑ l, (c l : ℤ)) * (((#A).choose 2 : ℤ) - heightPairs A))) := by
  have hA := arr_odd hE ⟨hP2, hPP⟩ hW hPW hρ
  set L := A.image fun h => o + (ρ * h) • e with hLdef
  have hL' : L = A.image (lpt e o ρ) := rfl
  have hLc : #L = #A := card_image_of_injective _ (lpt_injective he o hρ)
  have hL : ∀ x ∈ L, x - o ∈ W := by
    intro x hx
    obtain ⟨h, _, rfl⟩ := mem_image.1 (hL' ▸ hx)
    rw [lpt_sub]; exact W.smul_mem _ heW
  -- exact count for every choice of circular sets
  have key : ∀ C : Fin p → Finset E, (∀ l, #(C l) = c l) →
      (∀ l, ∀ x ∈ C l, OnCirc o (P l) ρ x) →
      6 * (equalSidesCount (univ.biUnion C ∪ L) : ℤ) + ∑ l, (nc True (C l) (C l) (C l) : ℤ) =
        6 * ((∑ l, c l + #A).choose 3 : ℤ) - (6 * ((#A).choose 3 : ℤ) - 6 * progressions A) -
          6 * ((∑ l, (c l : ℤ)) * (((#A).choose 2 : ℤ) - heightPairs A)) := by
    intro C hC1 hC2
    have hd := circles_disjoint hA hC2
    have hdL := circles_line_disjoint hA hC2 hL
    have hcard : #(univ.biUnion C) = ∑ l, c l := by
      rw [card_circles hd]; exact sum_congr rfl fun l _ => hC1 l
    have h1 := cnt_add_nc True (univ.biUnion C ∪ L)
    have h2 : nc True L (univ.biUnion C) (univ.biUnion C) = 0 := by
      refine nc_zero fun y hy x hx x' hx' h1 h2 h3 => ?_
      obtain ⟨l, _, hx⟩ := mem_biUnion.1 hx
      obtain ⟨k, _, hx'⟩ := mem_biUnion.1 hx'
      by_cases hyo : y = o
      · refine ⟨h1, h2, h3, (hasEqualSides_iff h1 h2 h3).2 (Or.inl ?_), Or.inl trivial⟩
        rw [hyo, dist_comm, dist_comm o x', dist_eq_norm, dist_eq_norm, (hC2 l x hx).2,
          (hC2 k x' hx').2]
      · exact hA.tri_line True (hC2 l x hx) (hC2 k x' hx') (hL y hy) hyo h3
    rw [nc_union_self True hdL, hA.nc_circles True hC2 hd, h2,
      card_union_of_disjoint hdL, hcard, hLc, cnt_true] at h1
    push_cast at h1
    rw [hL', nc_line_heights he o hρ, nc_axial he heW hρ True (fun x hx => by
      obtain ⟨l, _, hx⟩ := mem_biUnion.1 hx
      exact ⟨P l, hPW l, hC2 l x hx⟩), hcard, heightPairs_eq] at h1
    have h5 := two_choose #A
    have h6 : 3 * ((∑ l, (c l : ℤ)) * (#A * (#A - 1) - 2 * heightPairs A)) =
        6 * ((∑ l, (c l : ℤ)) * (((#A).choose 2 : ℤ) - heightPairs A)) := by rw [← h5]; ring
    push_cast at h1 h6 ⊢
    rw [hL']
    linarith
  constructor
  · choose C hC1 hC2 hC3 _ using fun l => exists_circle_set (hP2 l) True o hρ (c l)
    refine ⟨C, hC1, hC2, ?_⟩
    have h1 := key C hC1 hC2
    have h2 : ∑ l, (nc True (C l) (C l) (C l) : ℤ) = 6 * ∑ l, B (c l) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => le_antisymm (hC3 l) ?_
      have := (circle_loss (hP2 l) True hρ (hC2 l)).1
      rwa [hC1] at this
    linarith
  · rintro k ⟨C, hC1, hC2, rfl⟩
    have h1 := key C hC1 hC2
    have h2 : 6 * ∑ l, B (c l) ≤ ∑ l, (nc True (C l) (C l) (C l) : ℤ) := by
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      have := (circle_loss (hP2 l) True hρ (hC2 l)).1
      rwa [hC1] at this
    linarith

end ErdosPurdyIsoscelesTriangles
