import Conjectures.FaithfulUniversalGraphs.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matrices without a complete minor

A matrix `M` with entries `0` and `1` is a map `Fin q × Fin q → Bool`. `biGraph M` is the graph `B(M)`, and
`Good t a M` says that `M` has the three properties of Section 2 of the written proof. `lemma_three` says that at
least half of all matrices are good. Probabilities are replaced by counting.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

open PathwidthFourBlowups KrillMinorClass

variable {t κ q a : ℕ}

/-- The graph `B(M)`: two cliques with `q` vertices, joined by the ones of `M`. -/
def biGraph (M : Fin q × Fin q → Bool) : SimpleGraph (Fin q ⊕ Fin q) where
  Adj
    | .inl x, .inl x' => x ≠ x'
    | .inr y, .inr y' => y ≠ y'
    | .inl x, .inr y => M (x, y) = true
    | .inr y, .inl x => M (x, y) = true
  symm := ⟨by rintro (x | y) (x' | y') h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h rfl⟩

/-- The three properties of Section 2 of the written proof. -/
structure Good (t a : ℕ) (M : Fin q × Fin q → Bool) : Prop where
  noMinor : NoMinor t (biGraph M)
  dense : ∀ X Y : Finset (Fin q), a ≤ X.card → a ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, M (x, y) = true
  row : ∀ x, 2 * q ≤ 5 * (univ.filter fun y => M (x, y) = true).card
  col : ∀ y, 2 * q ≤ 5 * (univ.filter fun x => M (x, y) = true).card

/-! ## Counting maps to `Bool` -/

section Count

variable {ι σ : Type*} [Fintype ι]

/-- The number of maps that vanish on `T`. -/
lemma card_vanish (T : Finset ι) :
    ((univ.filter fun f : ι → Bool => ∀ i ∈ T, f i = false).card : ℝ) =
      2 ^ Fintype.card ι * (2 ^ T.card)⁻¹ := by
  have h1 : (univ.filter fun f : ι → Bool => ∀ i ∈ T, f i = false) =
      Fintype.piFinset fun i => if i ∈ T then {false} else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  have h2 : (univ.filter fun f : ι → Bool => ∀ i ∈ T, f i = false).card * 2 ^ T.card =
      2 ^ Fintype.card ι := by
    have h3 : (2 : ℕ) ^ T.card = ∏ i, if i ∈ T then 2 else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [h1, Fintype.card_piFinset, h3, ← prod_mul_distrib, ← card_univ, ← prod_const]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  rw [eq_mul_inv_iff_mul_eq₀ (by positivity)]
  exact_mod_cast h2

/-- The number of maps that take the value `1` on each of several disjoint sets. -/
lemma card_hit_le (T : σ → Finset ι) (J : Finset σ)
    (hT : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (T i) (T j)) :
    ((univ.filter fun f : ι → Bool => ∀ j ∈ J, ∃ i ∈ T j, f i = true).card : ℝ) ≤
      2 ^ Fintype.card ι * ∏ j ∈ J, (1 - (2 ^ (T j).card)⁻¹) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    have ih := ih fun i hi i' hi' => hT i (mem_insert_of_mem hi) i' (mem_insert_of_mem hi')
    let F := univ.filter fun f : ι → Bool => ∀ j ∈ J, ∃ i ∈ T j, f i = true
    have h1 : (univ.filter fun f : ι → Bool => ∀ j' ∈ insert j J, ∃ i ∈ T j', f i = true) =
        F \ F.filter fun f => ∀ i ∈ T j, f i = false := by
      ext f
      simp only [F, mem_filter, mem_univ, true_and, mem_sdiff, forall_mem_insert, not_and, not_forall,
        Bool.not_eq_false, exists_prop]
      tauto
    -- set `f` to `0` on `T j` and remember its values there
    have h2 : F.card ≤ (F.filter fun f => ∀ i ∈ T j, f i = false).card * 2 ^ (T j).card := by
      have : ((F.filter fun f => ∀ i ∈ T j, f i = false) ×ˢ (T j).powerset).card =
          (F.filter fun f => ∀ i ∈ T j, f i = false).card * 2 ^ (T j).card := by
        rw [card_product, card_powerset]
      rw [← this]
      refine card_le_card_of_injOn (fun f => (fun i => if i ∈ T j then false else f i,
        (T j).filter fun i => f i = true)) (fun f hf => ?_) fun f _ g _ hfg => ?_
      · refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun j' hj' => ?_⟩, ?_⟩,
          mem_powerset.2 (filter_subset _ _)⟩)
        · obtain ⟨i, hi, hfi⟩ := (mem_filter.1 hf).2 j' hj'
          refine ⟨i, hi, ?_⟩
          have : i ∉ T j := fun h => disjoint_left.1 (hT j (mem_insert_self _ _) j'
            (mem_insert_of_mem hj') fun e => hj (e ▸ hj')) h hi
          simp [this, hfi]
        · intro i hi
          simp [hi]
      · obtain ⟨h3, h4⟩ := Prod.mk.inj hfg
        funext i
        by_cases hi : i ∈ T j
        · have h5 := congrArg (i ∈ ·) h4
          simp only [mem_filter, hi, true_and, eq_iff_iff] at h5
          exact Bool.eq_iff_iff.2 h5
        · have h5 := congrFun h3 i
          simpa [hi] using h5
    have h3 : (F.card : ℝ) * (2 ^ (T j).card)⁻¹ ≤ (F.filter fun f => ∀ i ∈ T j, f i = false).card := by
      rw [mul_inv_le_iff₀ (by positivity)]
      exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ 1 - (2 ^ (T j).card)⁻¹ :=
      sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    rw [h1, card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub (card_le_card (filter_subset _ _)),
      prod_insert hj]
    calc _ ≤ (F.card : ℝ) * (1 - (2 ^ (T j).card)⁻¹) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih h4
      _ = _ := by ring

/-- The number of maps with at most `2 |T| / 5` ones on `T`. -/
lemma card_sparse_le (T : Finset ι) :
    ((univ.filter fun f : ι → Bool => 5 * (T.filter fun i => f i = true).card < 2 * T.card).card : ℝ) ≤
      2 ^ Fintype.card ι * (2 ^ ((2 * T.card : ℝ) / 5) * (3 / 4) ^ T.card) := by
  let w : ι → Bool → ℝ := fun i b => if i ∈ T ∧ b = true then 1 / 2 else 1
  have hsum : ∑ f : ι → Bool, ∏ i, w i (f i) = 2 ^ Fintype.card ι * (3 / 4) ^ T.card := by
    have h1 := Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool)) w
    rw [Fintype.piFinset_univ] at h1
    rw [← h1]
    have h2 : ∀ i, ∑ b, w i b = 2 * if i ∈ T then 3 / 4 else 1 := fun i => by
      by_cases hi : i ∈ T
      · simp [w, hi]; norm_num
      · simp [w, hi]
    simp only [h2]
    rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const]
  have hprod : ∀ f : ι → Bool, ∏ i, w i (f i) = (1 / 2) ^ (T.filter fun i => f i = true).card := fun f => by
    simp only [w]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 2
    ext i; simp
  have h1 : ∀ f ∈ univ.filter fun f : ι → Bool => 5 * (T.filter fun i => f i = true).card < 2 * T.card,
      (2 ^ ((2 * T.card : ℝ) / 5))⁻¹ ≤ ∏ i, w i (f i) := by
    intro f hf
    have h2 := (mem_filter.1 hf).2
    rw [hprod, one_div, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ (by norm_num)]
    have : (5 * (T.filter fun i => f i = true).card : ℝ) < 2 * T.card := by exact_mod_cast h2
    linarith
  have h2 := (card_nsmul_le_sum _ _ _ h1).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ => by rw [hprod]; positivity)
  rw [hsum, nsmul_eq_mul, mul_inv_le_iff₀ (by positivity)] at h2
  linarith

/-- The three bounds for an arbitrary set of maps. -/
lemma card_le_of_vanish {𝓕 : Finset (ι → Bool)} {T : Finset ι} (h : ∀ f ∈ 𝓕, ∀ i ∈ T, f i = false) :
    (𝓕.card : ℝ) ≤ 2 ^ Fintype.card ι * (2 ^ T.card)⁻¹ := by
  rw [← card_vanish T]
  exact_mod_cast card_le_card fun f hf => mem_filter.2 ⟨mem_univ _, h f hf⟩

lemma card_le_of_hit {𝓕 : Finset (ι → Bool)} {T : σ → Finset ι} {J : Finset σ}
    (hT : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (T i) (T j)) (h : ∀ f ∈ 𝓕, ∀ j ∈ J, ∃ i ∈ T j, f i = true) :
    (𝓕.card : ℝ) ≤ 2 ^ Fintype.card ι * ∏ j ∈ J, (1 - (2 ^ (T j).card)⁻¹) := by
  refine le_trans ?_ (card_hit_le T J hT)
  exact_mod_cast card_le_card fun f hf => mem_filter.2 ⟨mem_univ _, h f hf⟩

lemma card_le_of_sparse {𝓕 : Finset (ι → Bool)} {T : Finset ι}
    (h : ∀ f ∈ 𝓕, 5 * (T.filter fun i => f i = true).card < 2 * T.card) :
    (𝓕.card : ℝ) ≤ 2 ^ Fintype.card ι * (2 ^ ((2 * T.card : ℝ) / 5) * (3 / 4) ^ T.card) := by
  refine le_trans ?_ (card_sparse_le T)
  exact_mod_cast card_le_card fun f hf => mem_filter.2 ⟨mem_univ _, h f hf⟩

/-- The union bound. -/
lemma card_le_union {Λ : Type*} {𝓕 : Finset (ι → Bool)} (I : Finset Λ) (p : Λ → (ι → Bool) → Prop)
    (h : ∀ f ∈ 𝓕, ∃ i ∈ I, p i f) {b : ℝ} (hb : ∀ i ∈ I, ((𝓕.filter (p i)).card : ℝ) ≤ b) :
    (𝓕.card : ℝ) ≤ I.card * b := by
  have h1 : 𝓕 ⊆ I.biUnion fun i => 𝓕.filter (p i) := fun f hf => by
    obtain ⟨i, hi, h1⟩ := h f hf
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hf, h1⟩⟩
  refine (Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hb

end Count

/-! ## The three properties of a random matrix -/

/-- The inequalities that make the three failure probabilities small. -/
structure RandParams (κ q a : ℕ) : Prop where
  minor : 16 * (2 ^ q * (κ + 1 : ℝ) ^ q) * Real.exp (-(κ ^ 2 * 2 ^ (-(q / κ : ℝ)))) ≤ 1
  dense : 8 * (q : ℝ) ^ (2 * a) ≤ 2 ^ a ^ 2
  sparse : 16 * q * (2 ^ ((2 * q : ℝ) / 5) * (3 / 4 : ℝ) ^ q) ≤ 1

lemma card_mat : Fintype.card (Fin q × Fin q) = q * q := by simp

/-- Few matrices have a zero submatrix with `a` rows and `a` columns. -/
lemma card_not_dense_le (h : RandParams κ q a) {𝓕 : Finset (Fin q × Fin q → Bool)}
    (h𝓕 : ∀ M ∈ 𝓕, ¬ ∀ X Y : Finset (Fin q), a ≤ X.card → a ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, M (x, y) = true) : 8 * (𝓕.card : ℝ) ≤ 2 ^ (q * q) := by
  let 𝓟 := (univ : Finset (Fin q)).powersetCard a
  have h1 := card_le_union (𝓟 ×ˢ 𝓟) (fun p M => ∀ i ∈ p.1 ×ˢ p.2, M i = false) (𝓕 := 𝓕)
    (b := 2 ^ (q * q) * (2 ^ a ^ 2)⁻¹) (fun M hM => by
      have hM := h𝓕 M hM
      push Not at hM
      obtain ⟨X, Y, hX, hY, h1⟩ := hM
      obtain ⟨X', hX', hX'c⟩ := exists_subset_card_eq hX
      obtain ⟨Y', hY', hY'c⟩ := exists_subset_card_eq hY
      refine ⟨(X', Y'), mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hX'c⟩,
        mem_powersetCard.2 ⟨subset_univ _, hY'c⟩⟩, fun i hi => ?_⟩
      obtain ⟨h2, h3⟩ := mem_product.1 hi
      exact Bool.eq_false_iff.2 (h1 i.1 (hX' h2) i.2 (hY' h3)))
    (fun p hp => by
      obtain ⟨h2, h3⟩ := mem_product.1 hp
      have := card_le_of_vanish (𝓕 := 𝓕.filter fun M => ∀ i ∈ p.1 ×ˢ p.2, M i = false)
        fun M hM => (mem_filter.1 hM).2
      rw [card_mat, card_product, (mem_powersetCard.1 h2).2, (mem_powersetCard.1 h3).2, ← sq a] at this
      convert this)
  have hcard : ((𝓟 ×ˢ 𝓟).card : ℝ) ≤ (q : ℝ) ^ (2 * a) := by
    have : 𝓟.card ≤ q ^ a := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_le_pow q a
    rw [card_product, two_mul, pow_add]
    exact_mod_cast Nat.mul_le_mul this this
  calc _ ≤ 8 * ((q : ℝ) ^ (2 * a) * (2 ^ (q * q) * (2 ^ a ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
          (by norm_num)
    _ = (8 * (q : ℝ) ^ (2 * a)) * (2 ^ (q * q) * (2 ^ a ^ 2)⁻¹) := by ring
    _ ≤ 2 ^ a ^ 2 * (2 ^ (q * q) * (2 ^ a ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right h.dense (by positivity)
    _ = _ := by field_simp

/-- Few matrices have a row or a column with few ones. -/
lemma card_sparse_row_le (h : RandParams κ q a) {𝓕 : Finset (Fin q × Fin q → Bool)}
    (h𝓕 : ∀ M ∈ 𝓕, ¬ ((∀ x, 2 * q ≤ 5 * (univ.filter fun y => M (x, y) = true).card) ∧
      ∀ y, 2 * q ≤ 5 * (univ.filter fun x => M (x, y) = true).card)) :
    8 * (𝓕.card : ℝ) ≤ 2 ^ (q * q) := by
  -- the rows and the columns
  let T : Fin q ⊕ Fin q → Finset (Fin q × Fin q) := Sum.elim (fun x => univ.image fun y => (x, y))
    fun y => univ.image fun x => (x, y)
  have hT : ∀ s, (T s).card = q := by
    rintro (x | y)
    · exact (card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).trans (by simp)
    · exact (card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1).trans (by simp)
  have hrow : ∀ (M : Fin q × Fin q → Bool) x, ((T (.inl x)).filter fun i => M i = true).card =
      (univ.filter fun y => M (x, y) = true).card := fun M x => by
    simp only [T, Sum.elim_inl, filter_image]
    exact card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hcol : ∀ (M : Fin q × Fin q → Bool) y, ((T (.inr y)).filter fun i => M i = true).card =
      (univ.filter fun x => M (x, y) = true).card := fun M x => by
    simp only [T, Sum.elim_inr, filter_image]
    exact card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have h2 := card_le_union univ (fun s M => 5 * ((T s).filter fun i => M i = true).card < 2 * (T s).card)
    (𝓕 := 𝓕) (b := 2 ^ (q * q) * (2 ^ ((2 * q : ℝ) / 5) * (3 / 4) ^ q)) (fun M hM => by
      have hM := h𝓕 M hM
      rw [not_and_or] at hM
      push Not at hM
      rcases hM with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨.inl x, mem_univ _, by rwa [hT, hrow]⟩
      · exact ⟨.inr y, mem_univ _, by rwa [hT, hcol]⟩)
    (fun s _ => by
      have := card_le_of_sparse (T := T s) (𝓕 := 𝓕.filter fun M =>
        5 * ((T s).filter fun i => M i = true).card < 2 * (T s).card) fun M hM => (mem_filter.1 hM).2
      simpa only [card_mat, hT] using this)
  rw [card_univ, Fintype.card_sum, Fintype.card_fin] at h2
  push_cast at h2
  have h3 : (0 : ℝ) < 2 ^ (q * q) := by positivity
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 2 ^ (q * q) * (16 * q * (2 ^ ((2 * q : ℝ) / 5) * (3 / 4 : ℝ) ^ q)) := by ring
    _ ≤ 2 ^ (q * q) * 1 := mul_le_mul_of_nonneg_left h.sparse h3.le
    _ = _ := mul_one _

/-! ## Property 1 -/

/-- The witness for a complete minor: every row of `A` has a one in each of the `κ` classes of `c`. -/
def Hits (M : Fin q × Fin q → Bool) (A : Finset (Fin q)) (c : Fin q → Option (Fin κ)) : Prop :=
  ∀ x ∈ A, ∀ j : Fin κ, ∃ y, c y = some j ∧ M (x, y) = true

/-- If a model of `K_t` in `B(M)` has at least as many branch sets among the rows as among the columns, then
`κ` rows hit `κ` disjoint sets of columns. -/
lemma exists_hits (hκ : 0 < κ) (ht : q + κ = t) {M : Fin q × Fin q → Bool} {S : Fin t → Set (Fin q ⊕ Fin q)}
    (hS : IsModel (⊤ : SimpleGraph (Fin t)) (biGraph M) S)
    (hle : (univ.filter fun i => ∀ x, .inl x ∉ S i).card ≤ (univ.filter fun i => ∀ y, .inr y ∉ S i).card) :
    ∃ (A : Finset (Fin q)) (c : Fin q → Option (Fin κ)), A.card = κ ∧ Hits M A c := by
  let IR := univ.filter fun i => ∀ x, .inl x ∉ S i
  let IP := univ.filter fun i => ∀ y, .inr y ∉ S i
  let X : Fin t → Finset (Fin q) := fun i => univ.filter fun x => .inl x ∈ S i
  have hX : ∀ i x, x ∈ X i ↔ .inl x ∈ S i := fun i x => by simp [X]
  have hXne : ∀ i, i ∉ IR → 1 ≤ (X i).card := fun i hi => by
    have : ∃ x, .inl x ∈ S i := by
      by_contra! h; exact hi (mem_filter.2 ⟨mem_univ _, h⟩)
    obtain ⟨x, hx⟩ := this
    exact card_pos.2 ⟨x, (hX i x).2 hx⟩
  have hIRP : ∀ i ∈ IP, i ∉ IR := fun i h1 h2 => by
    obtain ⟨x | y, h3⟩ := Conn.nonempty (hS.connected i)
    · exact (mem_filter.1 h2).2 x h3
    · exact (mem_filter.1 h1).2 y h3
  have hXsum : ∑ i, (X i).card ≤ q := by
    rw [← card_biUnion fun i _ j _ hij => disjoint_left.2 fun x h1 h2 =>
      Set.disjoint_left.1 (hS.disjoint i j hij) ((hX i x).1 h1) ((hX j x).1 h2)]
    simpa using card_le_univ (univ.biUnion X)
  let Sg := IP.filter fun i => (X i).card = 1
  have hlow : t + IP.card ≤ ∑ i, (X i).card + IR.card + Sg.card := by
    have h1 : ∀ i, 1 + (if i ∈ IP then 1 else 0) ≤
        (X i).card + (if i ∈ IR then 1 else 0) + if i ∈ Sg then 1 else 0 := fun i => by
      by_cases h2 : i ∈ IP
      · have h3 := hXne i (hIRP i h2)
        by_cases h4 : (X i).card = 1
        · have : i ∈ Sg := mem_filter.2 ⟨h2, h4⟩
          simp only [h2, this, ite_true]; omega
        · simp only [h2, ite_true]; omega
      · by_cases h3 : i ∈ IR
        · simp only [h2, h3, ite_true, ite_false]; omega
        · have := hXne i h3
          simp only [h2, ite_false]; omega
    have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin t))) => h1 i
    simp only [sum_add_distrib, sum_boole, filter_univ_mem, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Nat.cast_id] at h2
    exact h2
  change IR.card ≤ IP.card at hle
  have hSg : κ ≤ Sg.card := by omega
  have hIR : κ ≤ IR.card := by
    have : Sg.card ≤ IP.card := card_filter_le _ _
    omega
  -- the columns
  obtain ⟨e⟩ : Nonempty (Fin κ ↪ IR) := Function.Embedding.nonempty_of_card_le (by simpa using hIR)
  let c : Fin q → Option (Fin κ) := fun y => if h : ∃ j, .inr y ∈ S (e j) then some h.choose else none
  have hc : ∀ y j, .inr y ∈ S (e j) → c y = some j := fun y j hj => by
    have h : ∃ j, .inr y ∈ S (e j) := ⟨j, hj⟩
    simp only [c, h, dite_true, Option.some.injEq]
    by_contra hne
    have h2 : ((e h.choose : IR) : Fin t) ≠ e j := fun h3 => hne (e.injective (Subtype.ext h3))
    exact Set.disjoint_left.1 (hS.disjoint _ _ h2) h.choose_spec hj
  -- the rows
  have hrow : ∀ i ∈ Sg, ∃ x, .inl x ∈ S i := fun i hi => by
    obtain ⟨x, hx⟩ := card_pos.1 ((mem_filter.1 hi).2.symm ▸ one_pos : 0 < (X i).card)
    exact ⟨x, (hX i x).1 hx⟩
  have : Nonempty (Fin q) := by
    obtain ⟨i, hi⟩ := card_pos.1 (hκ.trans_le hSg)
    exact (hrow i hi).nonempty
  choose! r hr using hrow
  have hrinj : Set.InjOn r Sg := fun i hi j hj hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hS.disjoint i j hne) (hr i hi) (hij ▸ hr j hj)
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (hSg.trans_eq (card_image_of_injOn hrinj).symm)
  refine ⟨A, c, hAc, fun x hx j => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (hA hx)
  obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
  have hne : i ≠ e j := fun h => hIRP i hi1 (h ▸ (e j).2)
  obtain ⟨u, hu, v, hv, huv⟩ := hS.edge i (e j) hne
  rcases u with u | u
  swap
  · exact absurd hu ((mem_filter.1 hi1).2 u)
  rcases v with v | v
  · exact absurd hv ((mem_filter.1 (e j).2).2 v)
  have h1 : u = r i := card_le_one.1 hi2.le u ((hX i u).2 hu) (r i) ((hX i _).2 (hr i hi))
  exact ⟨v, hc v j hv, h1 ▸ huv⟩

/-- For fixed rows and columns few matrices have this witness. -/
lemma card_hits_le (hκ : 0 < κ) {A : Finset (Fin q)} (hA : A.card = κ) (c : Fin q → Option (Fin κ))
    {𝓕 : Finset (Fin q × Fin q → Bool)} (h : ∀ M ∈ 𝓕, Hits M A c) :
    (𝓕.card : ℝ) ≤ 2 ^ (q * q) * Real.exp (-(κ ^ 2 * 2 ^ (-(q / κ : ℝ)))) := by
  let Y : Fin κ → Finset (Fin q) := fun j => univ.filter fun y => c y = some j
  have hYd : ∀ j j', j ≠ j' → Disjoint (Y j) (Y j') := fun j j' hj => disjoint_left.2 fun y h1 h2 =>
    hj (Option.some.inj ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))
  have hYsum : ∑ j, (Y j).card ≤ q := by
    rw [← card_biUnion fun i _ j _ hij => hYd i j hij]
    simpa using card_le_univ (univ.biUnion Y)
  have h1 := card_le_of_hit (𝓕 := 𝓕) (T := fun p : Fin q × Fin κ => {p.1} ×ˢ Y p.2) (J := A ×ˢ univ)
    (fun p _ p' _ hpp => disjoint_left.2 fun i h1 h2 => by
      obtain ⟨h1, h1'⟩ := mem_product.1 h1
      obtain ⟨h2, h2'⟩ := mem_product.1 h2
      refine hpp (Prod.ext ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2)) ?_)
      by_contra hne
      exact disjoint_left.1 (hYd _ _ hne) h1' h2')
    (fun M hM p hp => by
      obtain ⟨y, hy, hy'⟩ := h M hM p.1 (mem_product.1 hp).1 p.2
      exact ⟨(p.1, y), mem_product.2 ⟨mem_singleton_self _, mem_filter.2 ⟨mem_univ _, hy⟩⟩, hy'⟩)
  rw [card_mat] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [card_product, card_singleton, one_mul]
  have hle : ∀ p ∈ A ×ˢ (univ : Finset (Fin κ)), 1 - ((2 : ℝ) ^ (Y p.2).card)⁻¹ ≤
      Real.exp (-((2 : ℝ) ^ (Y p.2).card)⁻¹) := fun p _ => by
    have := Real.add_one_le_exp (-((2 : ℝ) ^ (Y p.2).card)⁻¹)
    linarith
  refine (prod_le_prod₀ (fun p _ => sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
    hle).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff, sum_product]
  simp only [sum_const, hA, nsmul_eq_mul]
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  -- convexity, by the tangent of the exponential function
  have hκ' : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  set z := (2 : ℝ) ^ (-(q / κ : ℝ)) with hz
  have hz0 : 0 < z := by positivity
  have htan : ∀ j, z * (1 + ((q / κ : ℝ) - (Y j).card) * Real.log 2) ≤ ((2 : ℝ) ^ (Y j).card)⁻¹ := by
    intro j
    have h2 : ((2 : ℝ) ^ (Y j).card)⁻¹ = z * Real.exp (((q / κ : ℝ) - (Y j).card) * Real.log 2) := by
      rw [hz, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
      congr 1; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hz0.le
    have := Real.add_one_le_exp (((q / κ : ℝ) - (Y j).card) * Real.log 2)
    linarith
  refine le_trans ?_ (sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin κ))) => htan j)
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_div_cancel₀ _ hκ'.ne', mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hz0.le
  have h2 : (∑ j, ((Y j).card : ℝ)) ≤ q := by exact_mod_cast hYsum
  have h3 : 0 ≤ ((q : ℝ) - ∑ j, ((Y j).card : ℝ)) * Real.log 2 :=
    mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  linarith

/-- The number of matrices with such a witness. -/
lemma card_exists_hits_le (hκ : 0 < κ) (h : RandParams κ q a) {𝓕 : Finset (Fin q × Fin q → Bool)}
    (h𝓕 : ∀ M ∈ 𝓕, ∃ (A : Finset (Fin q)) (c : Fin q → Option (Fin κ)), A.card = κ ∧ Hits M A c) :
    16 * (𝓕.card : ℝ) ≤ 2 ^ (q * q) := by
  let I : Finset (Finset (Fin q) × (Fin q → Option (Fin κ))) := univ.filter fun p => p.1.card = κ
  have h1 := card_le_union I (fun p M => Hits M p.1 p.2) (𝓕 := 𝓕) (fun M hM => by
      obtain ⟨A, c, h1, h2⟩ := h𝓕 M hM
      exact ⟨(A, c), mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩)
    (fun p hp => card_hits_le hκ (mem_filter.1 hp).2 p.2 fun M hM => (mem_filter.1 hM).2)
  have hI : (I.card : ℝ) ≤ 2 ^ q * (κ + 1 : ℝ) ^ q := by
    have : I.card ≤ 2 ^ q * (κ + 1) ^ q := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have h3 : (0 : ℝ) < 2 ^ (q * q) := by positivity
  calc _ ≤ 16 * ((2 ^ q * (κ + 1 : ℝ) ^ q) *
          (2 ^ (q * q) * Real.exp (-(κ ^ 2 * 2 ^ (-(q / κ : ℝ)))))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hI (by positivity))) (by norm_num)
    _ = 2 ^ (q * q) * (16 * (2 ^ q * (κ + 1 : ℝ) ^ q) * Real.exp (-(κ ^ 2 * 2 ^ (-(q / κ : ℝ))))) := by
        ring
    _ ≤ 2 ^ (q * q) * 1 := mul_le_mul_of_nonneg_left h.minor h3.le
    _ = _ := mul_one _

/-- The matrix with rows and columns exchanged. -/
def flip (M : Fin q × Fin q → Bool) : Fin q × Fin q → Bool := fun p => M (p.2, p.1)

lemma flip_injective : Function.Injective (flip (q := q)) := fun M M' h => by
  funext p
  exact congrFun h (p.2, p.1)

/-- Few matrices `M` are such that `B(M)` has a `K_t` minor. -/
lemma card_minor_le (hκ : 0 < κ) (ht : q + κ = t) (h : RandParams κ q a)
    {𝓕 : Finset (Fin q × Fin q → Bool)} (h𝓕 : ∀ M ∈ 𝓕, ¬ NoMinor t (biGraph M)) :
    8 * (𝓕.card : ℝ) ≤ 2 ^ (q * q) := by
  let W : (Fin q × Fin q → Bool) → Prop := fun M =>
    ∃ (A : Finset (Fin q)) (c : Fin q → Option (Fin κ)), A.card = κ ∧ Hits M A c
  have h1 : ∀ M ∈ 𝓕, W M ∨ W (flip M) := by
    intro M hM
    obtain ⟨S, hS⟩ := not_not.1 (h𝓕 M hM)
    rcases le_total (univ.filter fun i => ∀ x, .inl x ∉ S i).card
      (univ.filter fun i => ∀ y, .inr y ∉ S i).card with hle | hle
    · exact .inl (exists_hits hκ ht hS hle)
    · let f : biGraph M →g biGraph (flip M) :=
        ⟨Sum.swap, by rintro (x | y) (x' | y') h <;> exact h⟩
      have hf : Function.Injective f := Sum.swap_leftInverse.injective
      have h2 : ∀ i z, z.swap ∈ f '' S i ↔ z ∈ S i := fun i z =>
        hf.mem_set_image (s := S i) (a := z)
      refine .inr (exists_hits hκ ht (hS.image f hf) ?_)
      have e1 : (univ.filter fun i => ∀ x, .inl x ∉ f '' S i) = univ.filter fun i => ∀ y, .inr y ∉ S i :=
        filter_congr fun i _ => forall_congr' fun x => not_congr (h2 i (.inr x))
      have e2 : (univ.filter fun i => ∀ y, .inr y ∉ f '' S i) = univ.filter fun i => ∀ x, .inl x ∉ S i :=
        filter_congr fun i _ => forall_congr' fun x => not_congr (h2 i (.inl x))
      exact e1 ▸ e2 ▸ hle
  have h2 : 𝓕.card ≤ (𝓕.filter W).card + (𝓕.filter fun M => W (flip M)).card := by
    refine (card_le_card fun M hM => ?_).trans (card_union_le _ _)
    exact mem_union.2 ((h1 M hM).imp (fun h => mem_filter.2 ⟨hM, h⟩) fun h => mem_filter.2 ⟨hM, h⟩)
  have h3 := card_exists_hits_le hκ h (𝓕 := 𝓕.filter W) fun M hM => (mem_filter.1 hM).2
  have h4 := card_exists_hits_le hκ h (𝓕 := (𝓕.filter fun M => W (flip M)).image flip) fun M hM => by
    obtain ⟨M', hM', rfl⟩ := mem_image.1 hM
    exact (mem_filter.1 hM').2
  rw [card_image_of_injective _ flip_injective] at h4
  have h5 : (𝓕.card : ℝ) ≤ (𝓕.filter W).card + (𝓕.filter fun M => W (flip M)).card := by exact_mod_cast h2
  linarith

/-- **Lemma 3.** At least half of the matrices with `q` rows and `q` columns have the properties 1, 2 and 3. -/
theorem lemma_three (hκ : 0 < κ) (ht : q + κ = t) (h : RandParams κ q a) :
    (2 : ℝ) ^ (q * q) ≤ 2 * (univ.filter fun M : Fin q × Fin q → Bool => Good t a M).card := by
  let P1 : (Fin q × Fin q → Bool) → Prop := fun M => ¬ NoMinor t (biGraph M)
  let P2 : (Fin q × Fin q → Bool) → Prop := fun M => ¬ ∀ X Y : Finset (Fin q), a ≤ X.card → a ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, M (x, y) = true
  let P3 : (Fin q × Fin q → Bool) → Prop := fun M =>
    ¬ ((∀ x, 2 * q ≤ 5 * (univ.filter fun y => M (x, y) = true).card) ∧
      ∀ y, 2 * q ≤ 5 * (univ.filter fun x => M (x, y) = true).card)
  have h1 := card_minor_le hκ ht h (𝓕 := univ.filter P1) fun M hM => (mem_filter.1 hM).2
  have h2 := card_not_dense_le h (𝓕 := univ.filter P2) fun M hM => (mem_filter.1 hM).2
  have h3 := card_sparse_row_le h (𝓕 := univ.filter P3) fun M hM => (mem_filter.1 hM).2
  have h4 : (univ : Finset (Fin q × Fin q → Bool)).card ≤
      (univ.filter fun M : Fin q × Fin q → Bool => Good t a M).card +
        ((univ.filter P1).card + ((univ.filter P2).card + (univ.filter P3).card)) := by
    refine (card_le_card fun M _ => ?_).trans ((card_union_le (univ.filter fun M => Good t a M)
      (univ.filter P1 ∪ (univ.filter P2 ∪ univ.filter P3))).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c0, c1, c2, c3⟩ := hc
    have c3 := not_not.1 c3
    exact c0 ⟨not_not.1 c1, not_not.1 c2, c3.1, c3.2⟩
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, card_mat] at h4
  have h5 : (2 : ℝ) ^ (q * q) ≤ (univ.filter fun M : Fin q × Fin q → Bool => Good t a M).card +
      ((univ.filter P1).card + ((univ.filter P2).card + (univ.filter P3).card)) := by exact_mod_cast h4
  have h6 : (0 : ℝ) < 2 ^ (q * q) := by positivity
  linarith

end FaithfulUniversalGraphs
