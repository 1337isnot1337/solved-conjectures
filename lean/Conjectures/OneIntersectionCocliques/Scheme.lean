import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Conjectures.OneIntersectionCocliques.Chain
import Conjectures.OneIntersectionCocliques.Numbers

/-!
# The one-intersection operator on functions of `k`-sets

`U j` is the span of the functions `K ↦ [J ⊆ K]` with `|J| = j`. The operator that sums a function
over the `k`-sets meeting `K` in exactly one point acts on `U j` as the scalar `eig q j`, modulo
`U (j-1)`.
-/

namespace OneIntersectionCocliques

open Finset
open scoped InnerProductSpace

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The `k`-element subsets of `α`. -/
abbrev KSet (k : ℕ) := {K : Finset α // K.card = k}

/-- Real functions on the `k`-subsets of `α`. -/
abbrev Fun (k : ℕ) := EuclideanSpace ℝ (KSet α k)

variable {α}

/-- The function `K ↦ [J ⊆ K]`. -/
noncomputable def incl (k : ℕ) (J : Finset α) : Fun α k :=
  WithLp.toLp 2 fun K => if J ⊆ K.1 then 1 else 0

omit [Fintype α] in
@[simp] theorem incl_apply (k : ℕ) (J : Finset α) (K : KSet α k) :
    incl k J K = if J ⊆ K.1 then 1 else 0 := rfl

variable (α) in
/-- The span of the functions `K ↦ [J ⊆ K]` with `|J| = j`. -/
noncomputable def U (k j : ℕ) : Submodule ℝ (Fun α k) :=
  Submodule.span ℝ (incl k '' {J : Finset α | J.card = j})

omit [Fintype α] in
theorem incl_mem (k : ℕ) (J : Finset α) : incl k J ∈ U α k J.card :=
  Submodule.subset_span ⟨J, rfl, rfl⟩

variable (α) in
/-- The adjacency operator: sum over the `k`-sets that meet `K` in exactly one point. -/
noncomputable def adjOp (k : ℕ) : Fun α k →ₗ[ℝ] Fun α k where
  toFun f := WithLp.toLp 2 fun K => ∑ L : KSet α k, if (K.1 ∩ L.1).card = 1 then f L else 0
  map_add' f g := by
    ext K
    simp only [PiLp.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun L _ => by split_ifs <;> simp
  map_smul' c f := by
    ext K
    simp only [PiLp.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun L _ => by split_ifs <;> simp

theorem adjOp_apply (k : ℕ) (f : Fun α k) (K : KSet α k) :
    adjOp α k f K = ∑ L : KSet α k, if (K.1 ∩ L.1).card = 1 then f L else 0 := rfl

omit [DecidableEq α] in
theorem inner_eq (k : ℕ) (f g : Fun α k) : ⟪f, g⟫_ℝ = ∑ K, f K * g K := by
  simp [PiLp.inner_apply, mul_comm]

theorem adjOp_symmetric (k : ℕ) : (adjOp α k).IsSymmetric := by
  intro f g
  rw [inner_eq, inner_eq]
  simp only [adjOp_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => ?_
  rw [inter_comm]
  split_ifs <;> simp

/-! ### Going up one step -/

theorem incl_step (k : ℕ) (J : Finset α) :
    ∑ e ∈ Jᶜ, incl k (insert e J) = ((k : ℝ) - J.card) • incl k J := by
  ext K
  simp only [WithLp.ofLp_sum, Finset.sum_apply, incl_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : J ⊆ K.1
  · have h1 : ∀ e ∈ Jᶜ, (if insert e J ⊆ K.1 then (1 : ℝ) else 0) = if e ∈ K.1 then 1 else 0 := by
      intro e _
      simp [insert_subset_iff, h]
    rw [sum_congr rfl h1, sum_boole]
    have h2 : Jᶜ.filter (· ∈ K.1) = K.1 \ J := by ext e; simp [and_comm]
    rw [h2, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), K.2]
    simp [h]
  · have h1 : ∀ e ∈ Jᶜ, (if insert e J ⊆ K.1 then (1 : ℝ) else 0) = 0 := by
      intro e _
      simp [insert_subset_iff, h]
    rw [sum_congr rfl h1]
    simp [h]

theorem U_step (k j : ℕ) (hj : j < k) : U α k j ≤ U α k (j + 1) := by
  rw [U, Submodule.span_le]
  rintro _ ⟨J, rfl, rfl⟩
  have h := incl_step k J
  have hne : ((k : ℝ) - J.card) ≠ 0 := by
    have : ((J.card : ℕ) : ℝ) < k := by exact_mod_cast hj
    linarith
  have h2 : incl k J = ((k : ℝ) - J.card)⁻¹ • ∑ e ∈ Jᶜ, incl k (insert e J) := by
    rw [h, smul_smul, inv_mul_cancel₀ hne, one_smul]
  change incl k J ∈ _
  rw [h2]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e he => ?_)
  have := incl_mem k (insert e J)
  rwa [card_insert_of_notMem (by simpa using he)] at this

theorem U_mono (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : U α k i ≤ U α k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (U_step k j (by omega))

theorem U_top (k : ℕ) : U α k k = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have : f = ∑ K : KSet α k, f K • incl k K.1 := by
    ext L
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, incl_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [sum_eq_single L]
    · simp
    · intro K _ hne
      rw [ite_eq_right]
      intro h
      exact hne (Subtype.ext (eq_of_subset_of_card_le h (by rw [K.2, L.2])))
    · simp
  rw [this]
  refine Submodule.sum_mem _ fun K _ => Submodule.smul_mem _ _ ?_
  have := incl_mem k K.1
  rwa [K.2] at this

/-! ### Counting -/

/-- The `k`-sets that contain `J` and meet `K` in exactly one point. -/
def meetOne (k : ℕ) (J K : Finset α) : Finset (Finset α) :=
  (univ.powersetCard k).filter fun L => J ⊆ L ∧ (K ∩ L).card = 1

theorem card_meetOne_one {k : ℕ} {J K : Finset α} (h : (J ∩ K).card = 1) (hJ : J.card ≤ k) :
    (meetOne k J K).card = (Fintype.card α + 1 - K.card - J.card).choose (k - J.card) := by
  have hc : ((K ∪ J)ᶜ).card = Fintype.card α + 1 - K.card - J.card := by
    have := card_union_add_card_inter K J
    rw [inter_comm] at this
    rw [card_compl]
    omega
  rw [← hc, ← card_powersetCard]
  symm
  apply card_bij (fun R _ => J ∪ R)
  · intro R hR
    rw [mem_powersetCard] at hR
    have hd : Disjoint (K ∪ J) R := by
      rw [disjoint_left]; intro x hx hr; exact (mem_compl.1 (hR.1 hr)) hx
    rw [disjoint_union_left] at hd
    simp only [meetOne, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨by rw [card_union_of_disjoint hd.2, hR.2]; omega, subset_union_left, ?_⟩
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.1 hd.1, union_empty, inter_comm, h]
  · intro R hR R' hR' he
    rw [mem_powersetCard] at hR hR'
    ext x
    have := congrArg (x ∈ ·) he
    simp only [mem_union, eq_iff_iff] at this
    have a1 : x ∈ R → x ∉ J := fun hx => by have := hR.1 hx; simp at this; tauto
    have a2 : x ∈ R' → x ∉ J := fun hx => by have := hR'.1 hx; simp at this; tauto
    tauto
  · intro L hL
    simp only [meetOne, mem_filter, mem_powersetCard, subset_univ, true_and] at hL
    refine ⟨L \ J, ?_, union_sdiff_of_subset hL.2.1⟩
    rw [mem_powersetCard, card_sdiff_of_subset hL.2.1, hL.1]
    refine ⟨fun x hx => ?_, rfl⟩
    rw [mem_sdiff] at hx
    have hJK : J ∩ K = K ∩ L := by
      apply eq_of_subset_of_card_le
      · intro y hy
        rw [mem_inter] at hy ⊢
        exact ⟨hy.2, hL.2.1 hy.1⟩
      · rw [h, hL.2.2]
    simp only [mem_compl, mem_union, not_or]
    refine ⟨fun hK => hx.2 ?_, hx.2⟩
    exact (mem_inter.1 (hJK ▸ mem_inter.2 ⟨hK, hx.1⟩)).1

theorem card_meetOne_zero {k : ℕ} {J K : Finset α} (h : J ∩ K = ∅) (hJ : J.card < k) :
    (meetOne k J K).card =
      K.card * (Fintype.card α - K.card - J.card).choose (k - 1 - J.card) := by
  have hc : ((K ∪ J)ᶜ).card = Fintype.card α - K.card - J.card := by
    have := card_union_add_card_inter K J
    rw [inter_comm, h, card_empty] at this
    rw [card_compl]
    omega
  rw [← hc, ← card_powersetCard, ← card_product]
  symm
  have hJK : ∀ x ∈ J, x ∉ K := fun x hx hk => by
    have : x ∈ J ∩ K := mem_inter.2 ⟨hx, hk⟩
    simp [h] at this
  have out : ∀ R ∈ powersetCard (k - 1 - J.card) (K ∪ J)ᶜ, ∀ x ∈ R, x ∉ K ∧ x ∉ J := by
    intro R hR x hx
    simpa using (mem_powersetCard.1 hR).1 hx
  have meet : ∀ e ∈ K, ∀ R ∈ powersetCard (k - 1 - J.card) (K ∪ J)ᶜ,
      K ∩ insert e (J ∪ R) = {e} := by
    intro e he R hR
    ext x
    simp only [mem_inter, mem_insert, mem_union, mem_singleton]
    constructor
    · rintro ⟨hK, h1 | h1 | h1⟩
      · exact h1
      · exact absurd hK (hJK x h1)
      · exact absurd hK (out R hR x h1).1
    · rintro rfl; exact ⟨he, Or.inl rfl⟩
  apply card_bij (fun p _ => insert p.1 (J ∪ p.2))
  · rintro ⟨e, R⟩ hp
    obtain ⟨he, hR⟩ := mem_product.1 hp
    simp only at he hR
    simp only [meetOne, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, fun x hx => by simp [hx], by rw [meet e he R hR, card_singleton]⟩
    rw [card_insert_of_notMem, card_union_of_disjoint, (mem_powersetCard.1 hR).2]
    · omega
    · rw [disjoint_left]; exact fun x hx hr => (out R hR x hr).2 hx
    · rw [mem_union, not_or]
      exact ⟨fun hx => hJK e hx he, fun hx => (out R hR e hx).1 he⟩
  · rintro ⟨e, R⟩ hp ⟨e', R'⟩ hp' heq
    obtain ⟨he, hR⟩ := mem_product.1 hp
    obtain ⟨he', hR'⟩ := mem_product.1 hp'
    simp only at he hR he' hR' heq
    have h1 := meet e he R hR
    rw [heq, meet e' he' R' hR', singleton_inj] at h1
    subst h1
    have : R = R' := by
      ext x
      have := congrArg (x ∈ ·) heq
      simp only [mem_insert, mem_union, eq_iff_iff] at this
      have a1 := out R hR x
      have a2 := out R' hR' x
      have a3 : x = e' → x ∈ K := fun h => h ▸ he'
      tauto
    rw [this]
  · intro L hL
    simp only [meetOne, mem_filter, mem_powersetCard, subset_univ, true_and] at hL
    obtain ⟨e, he⟩ := card_eq_one.1 hL.2.2
    have heKL : e ∈ K ∩ L := he ▸ mem_singleton_self e
    rw [mem_inter] at heKL
    have heJ : e ∉ J := fun hx => hJK e hx heKL.1
    have hsub : insert e J ⊆ L := insert_subset heKL.2 hL.2.1
    refine ⟨(e, L \ insert e J), ?_, ?_⟩
    · rw [mem_product, mem_powersetCard, card_sdiff_of_subset hsub, hL.1,
        card_insert_of_notMem heJ]
      refine ⟨heKL.1, fun x hx => ?_, by omega⟩
      simp only [mem_sdiff, mem_insert, not_or] at hx
      simp only [mem_compl, mem_union, not_or]
      refine ⟨fun hK => hx.2.1 ?_, hx.2.2⟩
      exact mem_singleton.1 (he ▸ mem_inter.2 ⟨hK, hx.1⟩)
    · rw [← insert_union, union_sdiff_of_subset hsub]

theorem card_meetOne_many {k : ℕ} {J K : Finset α} (h : 2 ≤ (J ∩ K).card) :
    (meetOne k J K).card = 0 := by
  rw [card_eq_zero, meetOne, filter_eq_empty_iff]
  rintro L _ ⟨h1, h2⟩
  have : J ∩ K ⊆ K ∩ L := fun x hx => by
    rw [mem_inter] at hx ⊢
    exact ⟨hx.2, h1 hx.1⟩
  have := card_le_card this
  omega

theorem card_meetOne_full {k : ℕ} {J K : Finset α} (h : J ∩ K = ∅) (hJ : J.card = k) :
    (meetOne k J K).card = 0 := by
  rw [card_eq_zero, meetOne, filter_eq_empty_iff]
  rintro L hL ⟨h1, h2⟩
  have : J = L := eq_of_subset_of_card_le h1 (by rw [(mem_powersetCard.1 hL).2, hJ])
  rw [← this, inter_comm, h] at h2
  simp at h2

theorem adjOp_incl (k : ℕ) (J : Finset α) (K : KSet α k) :
    adjOp α k (incl k J) K = (meetOne k J K.1).card := by
  rw [adjOp_apply, meetOne, card_filter, Nat.cast_sum]
  have : ∀ g : Finset α → ℝ, ∑ L : KSet α k, g L.1 = ∑ L ∈ univ.powersetCard k, g L := by
    intro g
    exact (sum_subtype _ (fun L => by simp) g).symm
  rw [← this]
  refine sum_congr rfl fun L _ => ?_
  by_cases h1 : J ⊆ L.1 <;> by_cases h2 : (K.1 ∩ L.1).card = 1 <;> simp [h1, h2]

/-! ### Alternating sums -/

omit [Fintype α] in
theorem alt_sum (S : Finset α) :
    ∑ P ∈ S.powerset, (-1 : ℝ) ^ P.card = if S = ∅ then 1 else 0 := by
  have := congrArg (Int.cast (R := ℝ)) (sum_powerset_neg_one_pow_card (x := S))
  push_cast at this
  exact this

omit [Fintype α] in
theorem alt_sum_card (S : Finset α) :
    ∑ P ∈ S.powerset, (-1 : ℝ) ^ P.card * P.card = if S.card = 1 then -1 else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  obtain ⟨S', hS', rfl⟩ : ∃ S', e ∉ S' ∧ insert e S' = S :=
    ⟨S.erase e, notMem_erase e S, insert_erase he⟩
  rw [sum_powerset_insert hS', ← sum_add_distrib]
  have : ∀ P ∈ S'.powerset, (-1 : ℝ) ^ P.card * P.card
      + (-1) ^ (insert e P).card * ((insert e P).card : ℝ) = -(-1) ^ P.card := by
    intro P hP
    rw [card_insert_of_notMem fun h => hS' (mem_powerset.1 hP h)]
    push_cast
    ring
  rw [sum_congr rfl this, sum_neg_distrib, alt_sum, card_insert_of_notMem hS']
  by_cases h : S' = ∅ <;> simp [h]

/-- The adjacency operator on `[J ⊆ ·]`, as a combination of the functions `[P ⊆ ·]`, `P ⊆ J`. -/
theorem adjOp_incl_eq (q : ℕ) (hn : Fintype.card α = q ^ 2 + q + 1) (J : Finset α)
    (hJ : J.card ≤ q + 1) :
    adjOp α (q + 1) (incl (q + 1) J) = ∑ P ∈ J.powerset,
      ((-1 : ℝ) ^ P.card * ((countZero q J.card : ℝ) - P.card * countOne q J.card)) •
        incl (q + 1) P := by
  ext K
  rw [adjOp_incl]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, incl_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [← sum_filter]
  have : J.powerset.filter (· ⊆ K.1) = (J ∩ K.1).powerset := by
    ext P; simp [subset_inter_iff]
  rw [this]
  have e : ∀ P : Finset α,
      (-1 : ℝ) ^ P.card * ((countZero q J.card : ℝ) - P.card * countOne q J.card)
      = countZero q J.card * (-1) ^ P.card - countOne q J.card * ((-1) ^ P.card * P.card) := by
    intro P; ring
  rw [sum_congr rfl fun P _ => e P, sum_sub_distrib, ← mul_sum, ← mul_sum, alt_sum, alt_sum_card]
  rcases Nat.lt_trichotomy (J ∩ K.1).card 1 with h | h | h
  · have h0 : J ∩ K.1 = ∅ := card_eq_zero.1 (by omega)
    rw [h0]
    simp only [card_empty, zero_ne_one, ite_false, ite_true, mul_one, mul_zero, sub_zero]
    norm_cast
    unfold countZero
    split_ifs with hq
    · rw [card_meetOne_zero h0 (by omega), K.2, hn]
      congr 2; omega
    · exact card_meetOne_full h0 (by omega)
  · have h0 : J ∩ K.1 ≠ ∅ := by rintro h0; simp [h0] at h
    rw [card_meetOne_one h hJ, K.2, hn]
    simp only [h, h0, ite_false, ite_true, mul_zero, zero_sub, mul_neg, mul_one, neg_neg]
    unfold countOne
    congr 2; omega
  · have h0 : J ∩ K.1 ≠ ∅ := by rintro h0; simp [h0] at h
    rw [card_meetOne_many (by omega)]
    simp [h0, show (J ∩ K.1).card ≠ 1 by omega]

theorem adjOp_step (q : ℕ) (hn : Fintype.card α = q ^ 2 + q + 1) (j : ℕ) (hj : j < q + 1)
    (v : Fun α (q + 1)) (hv : v ∈ U α (q + 1) (j + 1)) :
    adjOp α (q + 1) v - eig q (j + 1) • v ∈ U α (q + 1) j := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    have hJ : J.card = j + 1 := hJ
    rw [adjOp_incl_eq q hn J (by omega), ← sum_erase_add _ _ (mem_powerset_self J),
      show eig q (j + 1) =
        (-1 : ℝ) ^ J.card * ((countZero q J.card : ℝ) - J.card * countOne q J.card) by
        rw [hJ]; rfl, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ ?_
    rw [mem_erase, mem_powerset] at hP
    have : P.card < J.card := card_lt_card (hP.2.ssubset_of_ne hP.1)
    exact U_mono _ _ _ (by omega) (by omega) (incl_mem _ P)
  | zero => simp
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    rw [map_add, smul_add]
    convert this using 1
    abel
  | smul c x _ hx =>
    have := Submodule.smul_mem _ c hx
    rw [map_smul, smul_comm]
    rwa [smul_sub] at this

omit [Fintype α] in
theorem U_zero (k : ℕ) : U α k 0 = Submodule.span ℝ {incl k (∅ : Finset α)} := by
  have : {J : Finset α | J.card = 0} = {∅} := by ext J; simp
  rw [U, this, Set.image_singleton]

theorem adjOp_zero (q : ℕ) (hn : Fintype.card α = q ^ 2 + q + 1)
    (v : Fun α (q + 1)) (hv : v ∈ U α (q + 1) 0) :
    adjOp α (q + 1) v = eig q 0 • v := by
  rw [U_zero] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [map_smul, adjOp_incl_eq q hn ∅ (by simp), smul_comm]
  congr 1
  rw [powerset_empty, sum_singleton]
  rfl

/-! ### The ratio bound -/

/-- The indicator function of a family. -/
noncomputable def ind {k : ℕ} (I : Finset (KSet α k)) : Fun α k :=
  WithLp.toLp 2 fun K => if K ∈ I then 1 else 0

omit [Fintype α] in
@[simp] theorem ind_apply {k : ℕ} (I : Finset (KSet α k)) (K : KSet α k) :
    ind I K = if K ∈ I then 1 else 0 := rfl

/-- The ratio bound for families without intersections of size one, and its equality case: the
indicator function of a family attaining the bound lies in `U 2`. -/
theorem ratio_bound (q : ℕ) (hq : 2 ≤ q) (hn : Fintype.card α = q ^ 2 + q + 1)
    (I : Finset (KSet α (q + 1))) (hI : ∀ K ∈ I, ∀ L ∈ I, (K.1 ∩ L.1).card ≠ 1) :
    I.card ≤ (q ^ 2 + q - 1).choose (q - 1) ∧
      (I.card = (q ^ 2 + q - 1).choose (q - 1) → ind I ∈ U α (q + 1) 2) := by
  set e : Fun α (q + 1) := incl (q + 1) ∅ with he
  set μ : ℝ := ((q ^ 2 - 1).choose (q - 1) : ℝ) with hμ
  have hqq : 2 * q ≤ q ^ 2 := by nlinarith
  have hμ0 : 0 < μ := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hN : Fintype.card (KSet α (q + 1)) = (q ^ 2 + q + 1).choose (q + 1) := by
    rw [Fintype.card_finset_len, hn]
  have hNs := star_mul q (by omega)
  set s := (q ^ 2 + q - 1).choose (q - 1) with hs
  have hs0 : 0 < s := Nat.choose_pos (by omega)
  have hee : ⟪e, e⟫_ℝ = ((q : ℝ) ^ 2 + q + 1) * s := by
    rw [inner_eq]
    simp only [he, incl_apply, empty_subset, ite_true, mul_one, sum_const, card_univ, hN,
      nsmul_eq_mul]
    exact_mod_cast hNs.symm
  have hee0 : 0 < ⟪e, e⟫_ℝ := by
    rw [hee]
    have : (0 : ℝ) < s := by exact_mod_cast hs0
    positivity
  have hef : ⟪e, ind I⟫_ℝ = I.card := by
    rw [inner_eq]
    simp [he]
  have hff : ⟪ind I, ind I⟫_ℝ = I.card := by
    rw [inner_eq]
    simp
  have hTf : ⟪adjOp α (q + 1) (ind I), ind I⟫_ℝ = 0 := by
    rw [inner_eq]
    refine sum_eq_zero fun K _ => ?_
    by_cases hK : K ∈ I
    · rw [adjOp_apply, sum_eq_zero, zero_mul]
      intro L _
      by_cases hL : L ∈ I
      · simp [hI K hK L hL]
      · simp [hL]
    · simp [hK]
  have key := chain_ratio (adjOp α (q + 1)) (adjOp_symmetric _) (U α (q + 1)) (eig q) μ (q + 1) e
    (by rintro h; rw [h] at hee0; simp at hee0) (U_zero _) (fun j hj => U_step _ j hj)
    (adjOp_zero q hn) (fun j hj v hv => adjOp_step q hn j hj v hv)
    (by
      intro j h1 h2
      rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | h3
      · exact (eig_one q (by omega)).ge
      · exact (eig_two q hq).ge
      · exact (least_lt_eig q j hq h3 h2).le)
    (fun j h3 h2 => least_lt_eig q j hq h3 h2) (by omega) (q + 1) le_rfl (ind I)
    (by rw [U_top]; exact Submodule.mem_top)
  rw [hef, hff, hTf, hee, eig_zero q (by omega), zero_add] at key
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hcoef : ((q : ℝ) ^ 2 + q) * μ + μ = μ * ((q : ℝ) ^ 2 + q + 1) := by ring
  have hval : (((q : ℝ) ^ 2 + q) * μ + μ) * (I.card : ℝ) ^ 2 / (((q : ℝ) ^ 2 + q + 1) * s)
      = μ * ((I.card : ℝ) ^ 2 / s) := by
    rw [hcoef]
    have : (q : ℝ) ^ 2 + q + 1 ≠ 0 := by positivity
    field_simp
  rw [← hμ, hval] at key
  constructor
  · have h1 := le_of_mul_le_mul_left key.1 hμ0
    rw [div_le_iff₀ hs'] at h1
    by_contra hlt
    have h2 : (s : ℝ) < I.card := by exact_mod_cast not_le.1 hlt
    nlinarith
  · intro h
    apply key.2
    rw [h]
    field_simp

end OneIntersectionCocliques
