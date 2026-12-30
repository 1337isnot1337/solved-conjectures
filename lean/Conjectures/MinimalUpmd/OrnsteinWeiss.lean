import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.CompletePartialOrder

/-!
# Følner sequences and the Ornstein–Weiss lemma

`exists_folner_limit`: a nonnegative, monotone, subadditive and right invariant function `φ` on the
finite subsets of an amenable group has a limit `φ(Fₙ)/|Fₙ|` along every Følner sequence, and the limit
does not depend on the sequence. The mean dimension of a cover is defined by such a limit.

The proof uses quasi-tilings. For a finite set `B` and a tile `T` we remove right translates `Tc` that
have at least the proportion `1 - ε` of their points in what is left of `B`, as long as there are any.
Doing this for `N` tiles, each almost invariant under the earlier ones and used in reverse order, leaves
a small part of `B` only.
-/

namespace MinimalUpmd

open Set Filter Topology
open scoped Pointwise symmDiff

variable {Γ : Type*} [Group Γ]

/-- A sequence of nonempty finite sets is **Følner** if for every nonempty finite `K` and `δ > 0`
it satisfies `|KFₙ ∆ Fₙ| ≤ δ|Fₙ|` for all large `n`. -/
def IsFolner (F : ℕ → Finset Γ) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ K : Finset Γ, K.Nonempty → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in atTop, ((((K : Set Γ) * (F n : Set Γ)) ∆ (F n : Set Γ)).ncard : ℝ) ≤ δ * (F n).card

variable (Γ) in
/-- A group is **amenable** if it has a Følner sequence (for countable groups). -/
def IsAmenable : Prop := ∃ F : ℕ → Finset Γ, IsFolner F

section Tiling

open scoped Classical

/-- The points of `B` that some element of `X` moves out of `B`. -/
noncomputable def bd (X B : Finset Γ) : Finset Γ := B.filter fun c => ∃ x ∈ X, x * c ∉ B

/-- The right translate `Tc`. -/
noncomputable def tr (T : Finset Γ) (c : Γ) : Finset Γ := T.image (· * c)

/-- The part of `X⁻¹T` outside `T`. -/
def outer (X T : Finset Γ) : Set Γ := ((X : Set Γ)⁻¹ * (T : Set Γ)) \ T

lemma finite_outer (X T : Finset Γ) : (outer X T).Finite :=
  (X.finite_toSet.inv.mul T.finite_toSet).sdiff

/-- Removing one tile increases the boundary by at most the outer boundary of the tile. -/
lemma card_bd_sdiff (X B T : Finset Γ) (c : Γ) :
    (bd X (B \ tr T c)).card ≤ (bd X B).card + (outer X T).ncard := by
  have hsub : bd X (B \ tr T c) ⊆ bd X B ∪ (finite_outer X T).toFinset.image (· * c) := by
    intro b hb
    obtain ⟨hb, x, hx, hxb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hbB, hbT⟩ := Finset.mem_sdiff.1 hb
    by_cases h : x * b ∈ B
    · have h1 : x * b ∈ tr T c := by
        by_contra h1; exact hxb (Finset.mem_sdiff.2 ⟨h, h1⟩)
      obtain ⟨t, ht, he⟩ := Finset.mem_image.1 h1
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨x⁻¹ * t, ?_, ?_⟩)
      · refine (finite_outer X T).mem_toFinset.2 ⟨mul_mem_mul (inv_mem_inv.2 hx) ht, fun h2 => ?_⟩
        refine hbT (Finset.mem_image.2 ⟨x⁻¹ * t, h2, ?_⟩)
        rw [mul_assoc, he, inv_mul_cancel_left]
      · rw [mul_assoc, he, inv_mul_cancel_left]
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hbB, x, hx, h⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [ncard_eq_toFinset_card _ (finite_outer X T)]
  exact Nat.add_le_add_left Finset.card_image_le _

variable {φ : Finset Γ → ℝ} {lam ε δ : ℝ}

/-- Removing translates of one tile `T` from `B` as long as possible. The number `σ` is the total size
of the removed translates. -/
lemma exists_remove (hmono : ∀ A B, A ⊆ B → φ A ≤ φ B) (hsub : ∀ A B, φ (A ∪ B) ≤ φ A + φ B)
    (hinv : ∀ A c, φ (tr A c) = φ A) (hε : ε < 1) {T : Finset Γ} (hT : T.Nonempty)
    (hTφ : φ T ≤ lam * T.card) (B : Finset Γ) : ∃ B' ⊆ B, ∃ σ : ℝ, 0 ≤ σ ∧ φ B ≤ φ B' + lam * σ ∧
      (1 - ε) * σ ≤ B.card - B'.card ∧
      (∀ X : Finset Γ, ((outer X T).ncard : ℝ) ≤ δ * T.card →
        ((bd X B').card : ℝ) ≤ (bd X B).card + δ * σ) ∧
      ∀ c, ((tr T c ∩ B').card : ℝ) < (1 - ε) * T.card := by
  have hT0 : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  induction hk : B.card using Nat.strong_induction_on generalizing B with
  | _ k ih =>
    subst hk
    by_cases h : ∀ c, ((tr T c ∩ B).card : ℝ) < (1 - ε) * T.card
    · exact ⟨B, subset_rfl, 0, le_rfl, by simp, by simp, by simp, h⟩
    push Not at h
    obtain ⟨c, hc⟩ := h
    have hpos : 0 < (tr T c ∩ B).card := by
      have : (0 : ℝ) < (1 - ε) * T.card := mul_pos (by linarith) hT0
      exact_mod_cast this.trans_le hc
    have hcard : (B \ tr T c).card + (tr T c ∩ B).card = B.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B (tr T c)
    obtain ⟨B', hB', σ, hσ, h1, h2, h3, h4⟩ := ih _ (by omega) (B \ tr T c) rfl
    have hcard' : ((B \ tr T c).card : ℝ) + (tr T c ∩ B).card = B.card := by exact_mod_cast hcard
    refine ⟨B', hB'.trans Finset.sdiff_subset, σ + T.card, by positivity, ?_, ?_, fun X hX => ?_, h4⟩
    · have h5 : φ B ≤ φ (B \ tr T c) + φ T := by
        rw [← hinv T c]
        exact (hmono _ _ fun b hb => by
          by_cases hbT : b ∈ tr T c <;> simp [hb, hbT]).trans (hsub _ _)
      linarith
    · linarith
    · have h5 : ((bd X (B \ tr T c)).card : ℝ) ≤ (bd X B).card + (outer X T).ncard := by
        exact_mod_cast card_bd_sdiff X B T c
      have := h3 X hX
      linarith

/-- If no translate of `T` has the proportion `1 - ε` of its points in `B'`, then a large part of `B`
has been removed. -/
lemma card_removed {T B B' : Finset Γ} (hT : T.Nonempty) (hB : B' ⊆ B)
    (h : ∀ c, ((tr T c ∩ B').card : ℝ) < (1 - ε) * T.card) :
    ε * (B.card - (bd T B).card) ≤ B.card - B'.card := by
  have hT0 : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  let P := B \ bd T B
  have hP : (P.card : ℝ) = B.card - (bd T B).card := by
    have : P.card + (bd T B).card = B.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  have hR : ((B \ B').card : ℝ) = B.card - B'.card := by
    have : (B \ B').card + B'.card = B.card := Finset.card_sdiff_add_card_eq_card hB
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  have h1 : ∀ c ∈ P, ε * T.card ≤ ((T.filter fun t => t * c ∈ B \ B').card : ℝ) := by
    intro c hc
    obtain ⟨hcB, hcb⟩ := Finset.mem_sdiff.1 hc
    have h2 : ∀ t ∈ T, t * c ∈ B := fun t ht => by
      by_contra h2; exact hcb (Finset.mem_filter.2 ⟨hcB, t, ht, h2⟩)
    have h3 : (tr T c ∩ B').card = (T.filter fun t => t * c ∈ B').card := by
      rw [← Finset.card_image_of_injective (T.filter fun t => t * c ∈ B') (mul_left_injective c)]
      congr 1
      ext x
      simp only [tr, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ⟨ht, hx⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hx⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hx⟩
    have h4 : (T.filter fun t => t * c ∈ B').card + (T.filter fun t => t * c ∈ B \ B').card = T.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := T) fun t => t * c ∈ B']
      congr 2
      refine Finset.filter_congr fun t ht => ?_
      simp [h2 t ht]
    have h5 := h c
    rw [h3] at h5
    have h6 : ((T.filter fun t => t * c ∈ B').card : ℝ) +
        (T.filter fun t => t * c ∈ B \ B').card = T.card := by exact_mod_cast h4
    linarith
  have h2 : ∑ c ∈ P, (T.filter fun t => t * c ∈ B \ B').card ≤ T.card * (B \ B').card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.card_filter]
    exact Finset.card_le_card_of_injOn (t * ·) (fun c hc => (Finset.mem_filter.1 hc).2)
      (mul_right_injective t).injOn
  have h3 : (P.card : ℝ) * (ε * T.card) ≤ T.card * (B \ B').card := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum h1).trans (by exact_mod_cast h2)
  rw [← hP, ← hR]
  exact le_of_mul_le_mul_left (by linarith) hT0

/-- Quasi-tiling with the tiles `T (N-1), …, T (N-k)`. -/
lemma exists_quasitiling (hmono : ∀ A B, A ⊆ B → φ A ≤ φ B) (hsub : ∀ A B, φ (A ∪ B) ≤ φ A + φ B)
    (hinv : ∀ A c, φ (tr A c) = φ A) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ) {T : ℕ → Finset Γ}
    (hT : ∀ i, (T i).Nonempty) (hTφ : ∀ i, φ (T i) ≤ lam * (T i).card)
    (hTT : ∀ i j, i < j → ((outer (T i) (T j)).ncard : ℝ) ≤ δ * (T j).card) {N : ℕ} {A : Finset Γ}
    (hA : ∀ i < N, ((bd (T i) A).card : ℝ) ≤ δ * A.card) (k : ℕ) (hk : k ≤ N) :
    ∃ B ⊆ A, ∃ τ : ℝ, 0 ≤ τ ∧ φ A ≤ φ B + lam * τ ∧ (1 - ε) * τ ≤ A.card - B.card ∧
      (∀ i < N - k, ((bd (T i) B).card : ℝ) ≤ δ * A.card + δ * τ) ∧
      (B.card : ℝ) ≤ ((1 - ε) ^ k + 3 * δ) * A.card := by
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  induction k with
  | zero =>
    refine ⟨A, subset_rfl, 0, le_rfl, by simp, by simp, fun i hi => by simpa using hA i hi, ?_⟩
    rw [pow_zero]
    nlinarith
  | succ k ih =>
    obtain ⟨B, hBA, τ, hτ, h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨B', hB', σ, hσ, k1, k2, k3, k4⟩ := exists_remove (ε := ε) (δ := δ) hmono hsub hinv (by linarith)
      (hT (N - (k + 1))) (hTφ _) B
    refine ⟨B', hB'.trans hBA, τ + σ, by positivity, by linarith, by linarith, fun i hi => ?_, ?_⟩
    · have := k3 (T i) (hTT i _ hi)
      have := h3 i (by omega)
      linarith
    · have h5 := card_removed (hT _) hB' k4
      have h6 := h3 (N - (k + 1)) (by omega)
      have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      have h7 : τ ≤ 2 * A.card := by nlinarith
      have h8 : δ * τ ≤ δ * (2 * A.card) := mul_le_mul_of_nonneg_left h7 hδ.le
      have h9 : ε * (bd (T (N - (k + 1))) B).card ≤ ε * (3 * δ * A.card) :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have h10 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - ε by linarith)
      rw [pow_succ]
      linarith

end Tiling

/-! ### The limit -/

section Limit

open scoped Classical

variable {φ : Finset Γ → ℝ}

lemma card_bd_le (T A : Finset Γ) :
    (bd T A).card ≤ T.card * (((T : Set Γ) * (A : Set Γ)) ∆ (A : Set Γ)).ncard := by
  have hf : (((T : Set Γ) * (A : Set Γ)) ∆ (A : Set Γ)).Finite :=
    ((T.finite_toSet.mul A.finite_toSet).sdiff).union (A.finite_toSet.sdiff)
  have hsub : bd T A ⊆ T.biUnion fun t => hf.toFinset.image (t⁻¹ * ·) := by
    intro c hc
    obtain ⟨hcA, t, ht, htc⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨t * c, hf.mem_toFinset.2 ?_, by simp⟩⟩
    exact .inl ⟨mul_mem_mul ht hcA, htc⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [ncard_eq_toFinset_card _ hf]
  exact (Finset.sum_le_sum fun t _ => Finset.card_image_le).trans_eq (by simp)

/-- A right invariant subadditive function is bounded by a multiple of the cardinality. -/
lemma le_card_mul (h0 : φ ∅ ≤ 0) (hsub : ∀ A B, φ (A ∪ B) ≤ φ A + φ B)
    (hinv : ∀ A c, φ (tr A c) = φ A) (A : Finset Γ) : φ A ≤ φ {1} * A.card := by
  induction A using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    have h1 : φ {a} = φ {1} := by rw [← hinv {1} a]; simp [tr]
    have h2 := hsub {a} s
    rw [Finset.card_insert_of_notMem ha, Finset.insert_eq]
    push_cast
    linarith

/-- If `φ(Fₙ) < λ|Fₙ|` infinitely often for one Følner sequence, then `φ(F'ₙ) ≤ (λ + η)|F'ₙ|` for all
large `n` and every Følner sequence. -/
lemma eventually_le_of_frequently (hpos : ∀ A, 0 ≤ φ A) (h0 : φ ∅ ≤ 0)
    (hmono : ∀ A B, A ⊆ B → φ A ≤ φ B) (hsub : ∀ A B, φ (A ∪ B) ≤ φ A + φ B)
    (hinv : ∀ A c, φ (tr A c) = φ A) {F F' : ℕ → Finset Γ} (hF : IsFolner F) (hF' : IsFolner F')
    {lam η : ℝ} (hη : 0 < η) (hlam : ∃ᶠ n in atTop, φ (F n) < lam * (F n).card) :
    ∀ᶠ n in atTop, φ (F' n) ≤ (lam + η) * (F' n).card := by
  have hlam0 : 0 ≤ lam := by
    obtain ⟨n, hn⟩ := hlam.exists
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Nat.cast_nonneg (α := ℝ) (F n).card)
    linarith [hpos (F n)]
  set C := φ {1} with hC
  have hC0 : 0 ≤ C := hpos _
  -- the constants
  obtain ⟨ε, hε0, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 2 * lam * ε ≤ η / 3 := by
    refine ⟨min (1 / 2) (η / (6 * (lam + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (η / (6 * (lam + 1))) ≤ η / (6 * (lam + 1)) := min_le_right _ _
    have h2 : 2 * lam * (η / (6 * (lam + 1))) ≤ η / 3 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  set δ : ℝ := η / (9 * (C + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδη : C * (3 * δ) ≤ η / 3 := by
    rw [hδdef, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * (1 - ε) ^ N ≤ η / 3 := by
    have h1 : Tendsto (fun N : ℕ => C * (1 - ε) ^ N) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_mul C
    rw [mul_zero] at h1
    exact (h1.eventually (Iic_mem_nhds (by positivity : 0 < η / 3))).exists
  -- the tiles
  obtain ⟨T, hT, hTT⟩ := exists_seq_of_forall_finset_exists
    (fun T : Finset Γ => T.Nonempty ∧ φ T ≤ lam * T.card)
    (fun X T => ((outer X T).ncard : ℝ) ≤ δ * T.card) (fun s _ => by
      let K : Finset Γ := insert 1 (s.biUnion fun X => X.image (·⁻¹))
      obtain ⟨n, hn, hn'⟩ := (hlam.and_eventually (hF.2 K ⟨1, Finset.mem_insert_self _ _⟩ δ hδ)).exists
      refine ⟨F n, ⟨hF.1 n, hn.le⟩, fun X hX => le_trans ?_ hn'⟩
      refine Nat.cast_le.2 (ncard_le_ncard ?_ (((K.finite_toSet.mul (F n).finite_toSet).sdiff).union
        (F n).finite_toSet.sdiff))
      refine fun g hg => .inl ⟨mul_subset_mul_right (fun x hx => ?_) hg.1, hg.2⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨X, hX, Finset.mem_image.2
        ⟨x⁻¹, hx, inv_inv x⟩⟩))
  have hA : ∀ᶠ n in atTop, ∀ i < N, ((bd (T i) (F' n)).card : ℝ) ≤ δ * (F' n).card := by
    refine (eventually_all_finite (finite_Iio N)).2 fun i _ => ?_
    have hc : (0 : ℝ) < (T i).card := by exact_mod_cast (hT i).1.card_pos
    filter_upwards [hF'.2 (T i) (hT i).1 (δ / (T i).card) (by positivity)] with n hn
    have h1 : ((bd (T i) (F' n)).card : ℝ) ≤ (T i).card *
        ((((T i : Finset Γ) : Set Γ) * (F' n : Set Γ)) ∆ (F' n : Set Γ)).ncard := by
      exact_mod_cast card_bd_le (T i) (F' n)
    refine h1.trans ((mul_le_mul_of_nonneg_left hn hc.le).trans_eq ?_)
    field_simp
  filter_upwards [hA] with n hn
  obtain ⟨B, -, τ, hτ, h1, h2, -, h4⟩ := exists_quasitiling hmono hsub hinv hε0 hε hδ
    (fun i => (hT i).1) (fun i => (hT i).2) hTT hn N le_rfl
  have h5 := le_card_mul h0 hsub hinv B
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ (F' n).card := Nat.cast_nonneg _
  have h6 : C * B.card ≤ (η / 3 + η / 3) * (F' n).card := by
    refine (mul_le_mul_of_nonneg_left h4 hC0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hA0
  have h7 : τ ≤ (1 + 2 * ε) * (F' n).card := by
    have h9 : (1 + 2 * ε) * ((1 - ε) * τ) ≤ (1 + 2 * ε) * (F' n).card :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10 : 0 ≤ ε * (1 - 2 * ε) * τ :=
      mul_nonneg (mul_nonneg hε0.le (by linarith)) hτ
    linarith
  have h8 : lam * τ ≤ (lam + η / 3) * (F' n).card := by
    refine (mul_le_mul_of_nonneg_left h7 hlam0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hA0
  linarith

/-- **The Ornstein–Weiss lemma** for monotone functions: `φ(Fₙ)/|Fₙ|` converges along every Følner
sequence, to a limit that does not depend on the sequence. -/
theorem exists_folner_limit (hΓ : IsAmenable Γ) (hpos : ∀ A, 0 ≤ φ A) (h0 : φ ∅ ≤ 0)
    (hmono : ∀ A B, A ⊆ B → φ A ≤ φ B) (hsub : ∀ A B, φ (A ∪ B) ≤ φ A + φ B)
    (hinv : ∀ A c, φ (tr A c) = φ A) :
    ∃ L : ℝ, ∀ F : ℕ → Finset Γ, IsFolner F →
      Tendsto (fun n => φ (F n) / (F n).card) atTop (𝓝 L) := by
  obtain ⟨F₀, hF₀⟩ := hΓ
  let A : Set ℝ := {lam | ∃ᶠ n in atTop, φ (F₀ n) < lam * (F₀ n).card}
  have hcard : ∀ {F : ℕ → Finset Γ}, IsFolner F → ∀ n, (0 : ℝ) < (F n).card := fun hF n => by
    exact_mod_cast (hF.1 n).card_pos
  have hne : A.Nonempty := by
    refine ⟨φ {1} + 1, Eventually.frequently (.of_forall fun n => ?_)⟩
    have := le_card_mul h0 hsub hinv (F₀ n)
    nlinarith [hcard hF₀ n]
  have hbdd : BddBelow A := by
    refine ⟨0, fun lam hlam => ?_⟩
    obtain ⟨n, hn⟩ := hlam.exists
    by_contra h
    nlinarith [hpos (F₀ n), hcard hF₀ n]
  refine ⟨sInf A, fun F hF => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · by_contra hcon
    have h1 : ∃ᶠ n in atTop, φ (F n) < ((a + sInf A) / 2) * (F n).card := by
      refine (not_eventually.1 hcon).mono fun n hn => ?_
      have := (div_le_iff₀ (hcard hF n)).1 (not_lt.1 hn)
      nlinarith [hcard hF n]
    have h2 := eventually_le_of_frequently hpos h0 hmono hsub hinv hF hF₀
      (η := (sInf A - a) / 8) (by linarith) h1
    have h3 : (a + sInf A) / 2 + (sInf A - a) / 4 ∈ A := by
      refine Eventually.frequently (h2.mono fun n hn => ?_)
      nlinarith [hcard hF₀ n]
    have := csInf_le hbdd h3
    linarith
  · obtain ⟨lam, hlam, hlt⟩ := exists_lt_of_csInf_lt hne ha
    filter_upwards [eventually_le_of_frequently hpos h0 hmono hsub hinv hF₀ hF
      (η := (a - lam) / 2) (by linarith) hlam] with n hn
    rw [div_lt_iff₀ (hcard hF n)]
    nlinarith [hcard hF n]

end Limit

end MinimalUpmd
