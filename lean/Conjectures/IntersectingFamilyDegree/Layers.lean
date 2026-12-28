import Conjectures.IntersectingFamilyDegree.Shadow
import Conjectures.IntersectingFamilyDegree.Spectral
import Conjectures.IntersectingFamilyDegree.Hyper

/-!
# The layers above an intersecting family

Counts of the `j`-sets that contain a member of the family, and the estimate for the sum over the
largest degrees in Section 3.1 of the written proof.
-/

open Finset
open scoped InnerProductSpace

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α]

/-- The `j`-subsets of `W` that contain a member of `F`. -/
def up (W : Finset α) (F : Finset (Finset α)) (j : ℕ) : Finset (Finset α) :=
  (powersetCard j W).filter (fun K => ∃ L ∈ F, L ⊆ K)

lemma mem_up {W : Finset α} {F : Finset (Finset α)} {j : ℕ} {K : Finset α} :
    K ∈ up W F j ↔ (K ⊆ W ∧ #K = j) ∧ ∃ L ∈ F, L ⊆ K := by
  rw [up, mem_filter, mem_powersetCard]

/-- The pairs of a `j`-set `K` and a point of `X` outside `K` whose addition to `K` produces a member
of the next layer. -/
def pairs (W X : Finset α) (F : Finset (Finset α)) (j : ℕ) : Finset (Σ _ : Finset α, α) :=
  ((powersetCard j W).sigma (fun K => X \ K)).filter (fun p => insert p.2 p.1 ∈ up W F (j + 1))

/-- Removing a point from the sets of the next layer. -/
lemma sum_pairs {W X : Finset α} (F : Finset (Finset α)) (j : ℕ) (g : Finset α → ℝ) :
    ∑ p ∈ pairs W X F j, g (insert p.2 p.1) = ∑ L ∈ up W F (j + 1), #(X ∩ L) * g L := by
  have h1 : ∀ L ∈ up W F (j + 1), (#(X ∩ L) : ℝ) * g L = ∑ _x ∈ X ∩ L, g L := by
    intro L _; rw [sum_const, nsmul_eq_mul]
  rw [sum_congr rfl h1, sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨K, x⟩ hp
    simp only [pairs, mem_filter, mem_sigma, mem_sdiff] at hp
    simp only [mem_sigma, mem_inter]
    exact ⟨hp.2, hp.1.2.1, mem_insert_self _ _⟩
  · rintro ⟨L, x⟩ hp
    simp only [mem_sigma, mem_inter] at hp
    obtain ⟨hL, hxX, hxL⟩ := hp
    simp only [pairs, mem_filter, mem_sigma, mem_sdiff, mem_powersetCard]
    have hL' := (mem_up.1 hL).1
    refine ⟨⟨⟨(erase_subset _ _).trans hL'.1, ?_⟩, hxX, notMem_erase _ _⟩, ?_⟩
    · rw [card_erase_of_mem hxL, hL'.2]; rfl
    · rwa [insert_erase hxL]
  · rintro ⟨K, x⟩ hp
    simp only [pairs, mem_filter, mem_sigma, mem_sdiff] at hp
    simp only [erase_insert hp.1.2.2]
  · rintro ⟨L, x⟩ hp
    simp only [mem_sigma, mem_inter] at hp
    simp only [insert_erase hp.2.2]
  · rintro ⟨K, x⟩ _
    rfl

/-- The part of `pairs` whose first set is not yet in the layer. -/
def jumps (W X : Finset α) (F : Finset (Finset α)) (j : ℕ) : Finset (Σ _ : Finset α, α) :=
  (pairs W X F j).filter (fun p => p.1 ∉ up W F j)

lemma insert_mem_up {W : Finset α} {F : Finset (Finset α)} {j : ℕ} {K : Finset α} {x : α}
    (hK : K ∈ up W F j) (hx : x ∈ W) (hxK : x ∉ K) : insert x K ∈ up W F (j + 1) := by
  obtain ⟨⟨h1, h2⟩, L, hL, hLK⟩ := mem_up.1 hK
  exact mem_up.2 ⟨⟨insert_subset hx h1, by rw [card_insert_of_notMem hxK, h2]⟩, L, hL,
    hLK.trans (subset_insert _ _)⟩

/-- Splitting the pairs by whether the first set is already in the layer. -/
lemma sum_pairs_split {W X : Finset α} (hX : X ⊆ W) (F : Finset (Finset α)) (j : ℕ)
    (g : (Σ _ : Finset α, α) → ℝ) :
    ∑ p ∈ pairs W X F j, g p
      = ∑ K ∈ up W F j, ∑ x ∈ X \ K, g ⟨K, x⟩ + ∑ p ∈ jumps W X F j, g p := by
  rw [← sum_filter_add_sum_filter_not (pairs W X F j) (fun p => p.1 ∈ up W F j), jumps, sum_sigma']
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext ⟨K, x⟩
  simp only [pairs, mem_filter, mem_sigma, mem_sdiff]
  constructor
  · rintro ⟨⟨⟨_, h2⟩, _⟩, h4⟩
    exact ⟨h4, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨(mem_filter.1 h1).1, h2⟩, insert_mem_up h1 (hX h2.1) h2.2⟩, h1⟩

/-- The number of jumps. -/
lemma card_jumps {W X : Finset α} (hX : X ⊆ W) (F : Finset (Finset α)) (j : ℕ) :
    (#(jumps W X F j) : ℝ)
      = ∑ L ∈ up W F (j + 1), (#(X ∩ L) : ℝ) - ∑ K ∈ up W F j, (#(X \ K) : ℝ) := by
  have h1 := sum_pairs (W := W) (X := X) F j (fun _ => 1)
  have h2 := sum_pairs_split hX F j (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1 h2
  linarith

lemma card_jumps_self {W : Finset α} (F : Finset (Finset α)) (j : ℕ) (hj : j ≤ #W) :
    (#(jumps W W F j) : ℝ) = (j + 1) * #(up W F (j + 1)) - (#W - j) * #(up W F j) := by
  rw [card_jumps subset_rfl, sum_congr rfl (g := fun _ => ((j : ℝ) + 1)),
    sum_congr (s₁ := up W F j) rfl (g := fun _ => ((#W : ℝ) - j))]
  · simp only [sum_const, nsmul_eq_mul]; ring
  · intro K hK
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_up.1 hK
    rw [card_sdiff_of_subset h1, h2, Nat.cast_sub hj]
  · intro L hL
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_up.1 hL
    rw [inter_eq_right.2 h1, h2]; push_cast; rfl

/-- The density of a layer. -/
noncomputable def dens (W : Finset α) (F : Finset (Finset α)) (j : ℕ) : ℝ :=
  #(up W F j) / (#W).choose j

lemma choose_step {n j : ℕ} (hj : j < n) :
    ((n.choose (j + 1) : ℕ) : ℝ) * (j + 1) = n.choose j * (n - j) := by
  have := Nat.choose_succ_right_eq n j
  rw [← Nat.cast_sub hj.le]; exact_mod_cast this

lemma card_jumps_dens {W : Finset α} (F : Finset (Finset α)) {j : ℕ} (hj : j < #W) :
    (#(jumps W W F j) : ℝ)
      = ((#W).choose j * (#W - j)) * (dens W F (j + 1) - dens W F j) := by
  rw [card_jumps_self F j hj.le, dens, dens]
  have h1 : ((#W).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj.le).ne'
  have h2 : ((#W).choose (j + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have h3 := choose_step hj
  rw [mul_sub]
  congr 1
  · rw [← h3]; field_simp
  · field_simp

lemma dens_le_succ {W : Finset α} (F : Finset (Finset α)) {j : ℕ} (hj : j < #W) :
    dens W F j ≤ dens W F (j + 1) := by
  have h := card_jumps_dens F hj
  have h1 : (0 : ℝ) < (#W).choose j := by exact_mod_cast Nat.choose_pos hj.le
  have h2 : (0 : ℝ) < #W - j := sub_pos.2 (by exact_mod_cast hj)
  have h3 : (0 : ℝ) ≤ #(jumps W W F j) := Nat.cast_nonneg _
  rw [h] at h3
  have := nonneg_of_mul_nonneg_right h3 (mul_pos h1 h2)
  linarith

lemma dens_mono {W : Finset α} (F : Finset (Finset α)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ #W) :
    dens W F i ≤ dens W F j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (dens_le_succ F (by omega))

lemma up_self {W : Finset α} {F : Finset (Finset α)} {k : ℕ} (hF : ∀ K ∈ F, #K = k) :
    up W F k = F.filter (fun K => K ⊆ W) := by
  ext K
  rw [mem_up, mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, L, hL, hLK⟩
    have : L = K := eq_of_subset_of_card_le hLK (by rw [h2, hF L hL])
    exact ⟨this ▸ hL, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2, hF K h1⟩, K, h1, subset_rfl⟩

/-- Complementary layers of an intersecting family. -/
lemma dens_compl {W : Finset α} {F : Finset (Finset α)} (hF : (F : Set (Finset α)).Intersecting)
    {i j : ℕ} (hij : i + j = #W) : dens W F i + dens W F j ≤ 1 := by
  have hc : (#W).choose j = (#W).choose i := by
    rw [← Nat.choose_symm (by omega : i ≤ #W)]; congr 1; omega
  have h1 : (0 : ℝ) < (#W).choose i := by exact_mod_cast Nat.choose_pos (by omega)
  rw [dens, dens, hc, ← add_div, div_le_one h1]
  have h2 : #(up W F i) + #(up W F j) ≤ (#W).choose i := by
    have e : #((up W F j).image (fun K => W \ K)) = #(up W F j) := by
      refine card_image_of_injOn fun K hK K' hK' he => ?_
      have a1 := (mem_up.1 (mem_coe.1 hK)).1.1
      have a2 := (mem_up.1 (mem_coe.1 hK')).1.1
      have := congrArg (W \ ·) he
      simpa [sdiff_sdiff_right_self, inter_eq_right.2 a1, inter_eq_right.2 a2] using this
    rw [← e, ← card_union_of_disjoint, ← card_powersetCard]
    · refine card_le_card (union_subset (filter_subset _ _) ?_)
      intro L hL
      obtain ⟨K, hK, rfl⟩ := mem_image.1 hL
      obtain ⟨⟨h1, h2⟩, -⟩ := mem_up.1 hK
      rw [mem_powersetCard, card_sdiff_of_subset h1]
      exact ⟨sdiff_subset, by omega⟩
    · rw [disjoint_left]
      intro L hL hL'
      obtain ⟨K, hK, rfl⟩ := mem_image.1 hL'
      obtain ⟨-, A, hA, hAL⟩ := mem_up.1 hL
      obtain ⟨-, B, hB, hBK⟩ := mem_up.1 hK
      exact hF (mem_coe.2 hA) (mem_coe.2 hB)
        (disjoint_of_subset_left hAL (disjoint_of_subset_right hBK sdiff_disjoint))
  exact_mod_cast h2

/-! ### The covariance with the size of the intersection with `T` -/

section Cov

variable [Fintype α]

/-- The centred size of the intersection with `T`. -/
noncomputable def dev (T K : Finset α) : ℝ := #(T ∩ K) - #T * #K / Fintype.card α

/-- The covariance of the indicator of a layer with the size of the intersection with `T`. -/
noncomputable def cov (F : Finset (Finset α)) (T : Finset α) (j : ℕ) : ℝ :=
  (∑ K ∈ up univ F j, dev T K) / (Fintype.card α).choose j

/-- The coefficients of the centred intersection size. -/
noncomputable def devCoeff (T S : Finset α) : ℝ :=
  if #S = 1 then (#(S ∩ T) : ℝ) - #T / Fintype.card α else 0

lemma sum_devCoeff (T : Finset α) (g : Finset α → Prop) [DecidablePred g] :
    ∑ S, (if g S then devCoeff T S else 0)
      = ∑ i, if g {i} then ((if i ∈ T then (1 : ℝ) else 0) - #T / Fintype.card α) else 0 := by
  have h1 : ∑ S, (if g S then devCoeff T S else 0)
      = ∑ S ∈ powersetCard 1 univ, if g S then (#(S ∩ T) : ℝ) - #T / Fintype.card α else 0 := by
    rw [← sum_subset (subset_univ (powersetCard 1 (univ : Finset α)))]
    · refine sum_congr rfl fun S hS => ?_
      rw [devCoeff, ite_eq_left ((mem_powersetCard.1 hS).2)]
    · intro S _ hS
      have : #S ≠ 1 := fun h => hS (mem_powersetCard.2 ⟨subset_univ _, h⟩)
      rw [devCoeff, ite_eq_right this]; simp
  rw [h1, powersetCard_one, sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  by_cases hi : i ∈ T
  · rw [inter_eq_left.2 (singleton_subset_iff.2 hi)]; simp [hi]
  · rw [singleton_inter_of_notMem hi]; simp [hi]

lemma poly_devCoeff (T K : Finset α) : poly univ (devCoeff T) K = dev T K := by
  rw [poly_univ, sum_devCoeff T (fun S => S ⊆ K)]
  simp only [singleton_subset_iff]
  rw [← sum_filter, sum_sub_distrib, dev]
  have e : univ.filter (fun i => i ∈ K) = K := by ext; simp
  rw [e, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    filter_mem_eq_inter, inter_comm]
  ring

lemma harmonic_devCoeff [Nonempty α] (T : Finset α) : Harmonic 1 (devCoeff T) where
  supp S hS := by rw [devCoeff, ite_eq_right hS]
  sum_eq_zero e he := by
    have : e = ∅ := card_eq_zero.1 (by omega)
    subst this
    rw [sum_devCoeff T (fun S => ∅ ⊆ S)]
    simp only [empty_subset, ite_true]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul]
    have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    ring

lemma abs_dev_coeff_le (T : Finset α) (i : α) :
    ((if i ∈ T then (1 : ℝ) else 0) - #T / Fintype.card α) ^ 2 ≤ 1 := by
  have h1 : (0 : ℝ) ≤ #T / Fintype.card α := by positivity
  have h2 : (#T : ℝ) / Fintype.card α ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast card_le_univ T
  split_ifs <;> nlinarith

/-- The second moment of the centred intersection size. -/
lemma sum_dev_sq [Nonempty α] (T : Finset α) {k : ℕ} (hk : 2 ≤ k) (hkn : k < Fintype.card α) :
    ∑ K ∈ powersetCard k univ, dev T K ^ 2 ≤ Fintype.card α * (Fintype.card α).choose k := by
  obtain ⟨c, hc⟩ : ∃ c : α → ℝ, c = fun i => (if i ∈ T then (1 : ℝ) else 0) - #T / Fintype.card α :=
    ⟨_, rfl⟩
  have hc0 : ∑ i, c i = 0 := by
    have := (harmonic_devCoeff T).sum_eq_zero ∅ (by simp)
    rw [sum_devCoeff T (fun S => ∅ ⊆ S)] at this
    simpa [hc] using this
  have hval : ∀ K : {K : Finset α // #K = k}, (∑ i, c i • mono k ({i} : Finset α)) K = dev T K.1 := by
    intro K
    rw [← poly_devCoeff, poly_univ, sum_devCoeff T (fun S => S ⊆ K.1), WithLp.ofLp_sum,
      Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, mono_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, hc]
  have h1 : ∑ K ∈ powersetCard k univ, dev T K ^ 2
      = ⟪∑ i, c i • mono k ({i} : Finset α), ∑ i, c i • mono k ({i} : Finset α)⟫_ℝ := by
    rw [inner_eq, ← sum_slice (k := k) (fun K => dev T K ^ 2)]
    exact sum_congr rfl fun K _ => by rw [hval, sq]
  rw [h1, sum_inner]
  simp_rw [inner_smul_left, inner_sum_mono hk c hc0]
  have hd := star_diff_pos hk hkn
  have hN : (((Fintype.card α - 1).choose (k - 1) : ℝ) - (Fintype.card α - 2).choose (k - 2))
      ≤ (Fintype.card α).choose k := by
    have e1 : (Fintype.card α - 1).choose (k - 1) ≤ (Fintype.card α).choose k := by
      have := Nat.choose_succ_succ' (Fintype.card α - 1) (k - 1)
      rw [show Fintype.card α - 1 + 1 = Fintype.card α by omega,
        show k - 1 + 1 = k by omega] at this
      omega
    have e2 : ((Fintype.card α - 1).choose (k - 1) : ℝ) ≤ (Fintype.card α).choose k := by
      exact_mod_cast e1
    have e3 : (0 : ℝ) ≤ (Fintype.card α - 2).choose (k - 2) := Nat.cast_nonneg _
    linarith
  calc _ ≤ ∑ _i : α, ((Fintype.card α).choose k : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have h2 : c i ^ 2 ≤ 1 := by rw [hc]; exact abs_dev_coeff_le T i
        simp only [RCLike.conj_to_real]
        calc c i * (c i * _) = c i ^ 2 * _ := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h2 hd.le
          _ ≤ _ := by rw [one_mul]; exact hN
    _ = _ := by simp

lemma dev_compl [Nonempty α] (T K : Finset α) : dev T (univ \ K) = - dev T K := by
  have h1 := card_sdiff_add_card_inter T K
  have h2 : T ∩ (univ \ K) = T \ K := by ext; simp
  have h3 : #(univ \ K) + #K = Fintype.card α := by
    rw [← card_univ]; exact card_sdiff_add_card_eq_card (subset_univ K)
  have h4 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1' : (#(T \ K) : ℝ) + #(T ∩ K) = #T := by exact_mod_cast h1
  have h3' : (#(univ \ K) : ℝ) + #K = Fintype.card α := by exact_mod_cast h3
  rw [dev, dev, h2]
  field_simp
  linear_combination (Fintype.card α : ℝ) * h1' - (#T : ℝ) * h3'

/-- The fourth moment of the centred intersection size on a nearly middle layer below the middle. -/
lemma sum_dev_four_aux [Nonempty α] (T : Finset α) {k m : ℕ} (hn : Fintype.card α = 2 * k + m)
    (hm : m ≤ 2 * k) (hk : 100 ≤ k) :
    ∑ K ∈ powersetCard k univ, dev T K ^ 4
      ≤ hyperConst 1 m * (Fintype.card α) ^ 2 * (Fintype.card α).choose k := by
  have h := (harmonic_devCoeff T).fourth_moment hn hm (by norm_num; omega)
  simp only [poly_devCoeff] at h
  have h2 := sum_dev_sq T (by omega : 2 ≤ k) (by omega)
  have h0 : 0 ≤ ∑ K ∈ powersetCard k univ, dev T K ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hN : (0 : ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  refine le_of_mul_le_mul_left ?_ hN
  refine h.trans ?_
  calc _ ≤ hyperConst 1 m * (Fintype.card α * (Fintype.card α).choose k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h2 2) (hyperConst_pos _ _).le
    _ = _ := by ring

lemma hyperConst_mono (d : ℕ) {m m' : ℕ} (h : m ≤ m') : hyperConst d m ≤ hyperConst d m' := by
  rw [hyperConst, hyperConst]
  have : (2 : ℝ) ^ m ≤ 2 ^ m' := pow_le_pow_right₀ (by norm_num) h
  gcongr

/-- The fourth moment of the centred intersection size on all layers close to the middle. -/
lemma sum_dev_four [Nonempty α] (T : Finset α) {k m j : ℕ} (hn : Fintype.card α = 2 * k + m)
    (hm : m ≤ 2 * k) (hk : 100 ≤ k) (hj : k ≤ j) (hjm : j ≤ k + m) :
    ∑ K ∈ powersetCard j univ, dev T K ^ 4
      ≤ hyperConst 1 m * (Fintype.card α) ^ 2 * (Fintype.card α).choose j := by
  have main : ∀ i, k ≤ i → 2 * i ≤ Fintype.card α → ∑ K ∈ powersetCard i univ, dev T K ^ 4
      ≤ hyperConst 1 m * (Fintype.card α) ^ 2 * (Fintype.card α).choose i := by
    intro i hi hi2
    refine (sum_dev_four_aux T (k := i) (m := Fintype.card α - 2 * i) (by omega) (by omega)
      (by omega)).trans ?_
    have := hyperConst_mono 1 (by omega : Fintype.card α - 2 * i ≤ m)
    gcongr
  by_cases h2 : 2 * j ≤ Fintype.card α
  · exact main j hj h2
  · have h3 := main (Fintype.card α - j) (by omega) (by omega)
    rw [Nat.choose_symm (by omega)] at h3
    refine le_trans (le_of_eq ?_) h3
    refine sum_bij' (fun K _ => univ \ K) (fun K _ => univ \ K) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      rw [mem_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
        (mem_powersetCard.1 hK).2]
      exact ⟨subset_univ _, rfl⟩
    · intro K hK
      rw [mem_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
        (mem_powersetCard.1 hK).2]
      exact ⟨subset_univ _, by omega⟩
    · intro K _; simp
    · intro K _; simp
    · intro K _; rw [dev_compl]; ring

/-- The sum of the centred intersection size over a layer. -/
noncomputable def devSum (F : Finset (Finset α)) (T : Finset α) (j : ℕ) : ℝ :=
  ∑ K ∈ up univ F j, dev T K

lemma cov_eq (F : Finset (Finset α)) (T : Finset α) (j : ℕ) :
    cov F T j = devSum F T j / (Fintype.card α).choose j := rfl

/-- One step of the chain of layers: jumps by a point of `T` are jumps. -/
lemma cov_step (F : Finset (Finset α)) (T : Finset α) {j : ℕ} (hj : j < Fintype.card α) :
    cov F T (j + 1) / (j + 1) + cov F T j / (Fintype.card α - j)
      ≤ (1 - #T / Fintype.card α) * (dens univ F (j + 1) - dens univ F j) := by
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card α := ⟨_, rfl⟩
  have hu : #(univ : Finset α) = n := by rw [card_univ, hn]
  rw [← hn] at hj ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnj : (0 : ℝ) < n - j := sub_pos.2 (by exact_mod_cast hj)
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 := card_jumps (subset_univ T) F j
  have h2 := card_jumps_dens (W := univ) F (by rwa [hu] : j < #(univ : Finset α))
  rw [hu] at h2
  have h3 : (#(jumps univ T F j) : ℝ) ≤ #(jumps univ univ F j) := by
    have : jumps univ T F j ⊆ jumps univ univ F j := by
      intro p hp
      simp only [jumps, pairs, mem_filter, mem_sigma, mem_sdiff] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, mem_univ _, hp.1.1.2.2⟩, hp.1.2⟩, hp.2⟩
    exact_mod_cast card_le_card this
  have e1 : ∑ L ∈ up univ F (j + 1), (#(T ∩ L) : ℝ)
      = devSum F T (j + 1) + #(up univ F (j + 1)) * (#T * (j + 1) / n) := by
    rw [devSum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun L hL => ?_
    rw [dev, (mem_up.1 hL).1.2, ← hn]; push_cast; ring
  have e2 : ∑ K ∈ up univ F j, (#(T \ K) : ℝ)
      = #(up univ F j) * (#T - #T * j / n) - devSum F T j := by
    rw [devSum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine sum_congr rfl fun K hK => ?_
    have : (#(T \ K) : ℝ) + #(T ∩ K) = #T := by exact_mod_cast card_sdiff_add_card_inter T K
    rw [dev, (mem_up.1 hK).1.2, ← hn]; linarith
  rw [h2, h1, e1, e2] at h3
  have hc := choose_step hj
  have p1 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have p2 : (0 : ℝ) < n.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  have d1 : (#(up univ F (j + 1)) : ℝ) = dens univ F (j + 1) * n.choose (j + 1) := by
    rw [dens, hu, div_mul_cancel₀ _ p2.ne']
  have d2 : (#(up univ F j) : ℝ) = dens univ F j * n.choose j := by
    rw [dens, hu, div_mul_cancel₀ _ p1.ne']
  have c1 : devSum F T (j + 1) = cov F T (j + 1) * n.choose (j + 1) := by
    rw [cov_eq, ← hn, div_mul_cancel₀ _ p2.ne']
  have c2 : devSum F T j = cov F T j * n.choose j := by
    rw [cov_eq, ← hn, div_mul_cancel₀ _ p1.ne']
  rw [d1, d2, c1, c2] at h3
  have hN : (0 : ℝ) < n.choose j * (n - j) := mul_pos p1 hnj
  refine le_of_mul_le_mul_left ?_ hN
  have k1 : (n.choose j * (n - j) : ℝ) * (cov F T (j + 1) / (j + 1))
      = cov F T (j + 1) * n.choose (j + 1) := by
    rw [← hc]; field_simp
  have k2 : (n.choose j * (n - j) : ℝ) * (cov F T j / (n - j)) = cov F T j * n.choose j := by
    field_simp
  have k3 : dens univ F (j + 1) * n.choose (j + 1) * (#T * (j + 1) / n)
      = (n.choose j * (n - j) : ℝ) * (#T / n * dens univ F (j + 1)) := by
    rw [← hc]; ring
  have k4 : dens univ F j * n.choose j * (#T - #T * j / n)
      = (n.choose j * (n - j) : ℝ) * (#T / n * dens univ F j) := by
    field_simp
  rw [mul_add, k1, k2]
  rw [k3, k4] at h3
  linarith

/-- The recursion for the covariances along the layers. -/
lemma devSum_succ [Nonempty α] (F : Finset (Finset α)) (T : Finset α) {j : ℕ}
    (hj : j ≤ Fintype.card α) :
    (j + 1) * devSum F T (j + 1) = (Fintype.card α - j - 1) * devSum F T j
      + ∑ p ∈ jumps univ univ F j, dev T (insert p.2 p.1) := by
  have hn0 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := sum_pairs (W := univ) (X := univ) F j (dev T)
  rw [sum_pairs_split subset_rfl] at h1
  have e1 : ∑ L ∈ up univ F (j + 1), (#(univ ∩ L) : ℝ) * dev T L
      = (j + 1) * devSum F T (j + 1) := by
    rw [devSum, mul_sum]
    refine sum_congr rfl fun L hL => ?_
    rw [univ_inter, (mem_up.1 hL).1.2]; push_cast; ring
  have e2 : ∑ K ∈ up univ F j, ∑ x ∈ univ \ K, dev T (insert x K)
      = (Fintype.card α - j - 1) * devSum F T j := by
    rw [devSum, mul_sum]
    refine sum_congr rfl fun K hK => ?_
    have hKj := (mem_up.1 hK).1.2
    have hx : ∀ x ∈ univ \ K, dev T (insert x K)
        = dev T K + ((if x ∈ T then (1 : ℝ) else 0) - #T / Fintype.card α) := by
      intro x hx
      have hxK : x ∉ K := (mem_sdiff.1 hx).2
      rw [dev, dev, card_insert_of_notMem hxK]
      by_cases hxT : x ∈ T
      · rw [inter_insert_of_mem hxT, card_insert_of_notMem (fun h => hxK (mem_inter.1 h).2)]
        simp only [hxT, ite_true]; push_cast; ring
      · rw [inter_insert_of_notMem hxT]
        simp only [hxT, ite_false]; push_cast; ring
    rw [sum_congr rfl hx, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, hKj, Nat.cast_sub hj,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have e3 : (univ \ K).filter (fun x => x ∈ T) = T \ K := by ext; simp [and_comm]
    have e4 : (#(T \ K) : ℝ) + #(T ∩ K) = #T := by exact_mod_cast card_sdiff_add_card_inter T K
    rw [e3, dev, hKj]
    field_simp
    linear_combination (Fintype.card α : ℝ) * e4
  rw [e1] at h1
  rw [← h1, ← e2]

/-- The fourth power of a sum. -/
lemma sum_pow_four_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 4 ≤ (#s : ℝ) ^ 3 * ∑ i ∈ s, g i ^ 4 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := g)
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => g i ^ 2)
  simp only [← pow_mul] at h2
  have h0 : 0 ≤ (∑ i ∈ s, g i) ^ 2 := sq_nonneg _
  calc (∑ i ∈ s, g i) ^ 4 = ((∑ i ∈ s, g i) ^ 2) ^ 2 := by ring
    _ ≤ (#s * ∑ i ∈ s, g i ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (#s : ℝ) ^ 2 * (∑ i ∈ s, g i ^ 2) ^ 2 := by ring
    _ ≤ (#s : ℝ) ^ 2 * (#s * ∑ i ∈ s, g i ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Bounds for the two error terms in the recursion. -/
lemma cov_errors [Nonempty α] (F : Finset (Finset α)) (T : Finset α) {j : ℕ} {H : ℝ}
    (hj : j < Fintype.card α)
    (h1 : ∑ K ∈ powersetCard j univ, dev T K ^ 4 ≤ H * (Fintype.card α).choose j)
    (h2 : ∑ K ∈ powersetCard (j + 1) univ, dev T K ^ 4 ≤ H * (Fintype.card α).choose (j + 1)) :
    ∃ e : ℝ, cov F T (j + 1) = cov F T j - cov F T j / (Fintype.card α - j) + e ∧
      cov F T j ^ 4 ≤ H ∧ e ^ 4 ≤ (dens univ F (j + 1) - dens univ F j) ^ 3 * H := by
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card α := ⟨_, rfl⟩
  have hu : #(univ : Finset α) = n := by rw [card_univ, hn]
  have hrec := devSum_succ F T hj.le
  rw [← hn] at hj h1 h2 hrec ⊢
  have hnj : (0 : ℝ) < n - j := sub_pos.2 (by exact_mod_cast hj)
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hc := choose_step hj
  have p1 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have p2 : (0 : ℝ) < n.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = n.choose j * (n - j) := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNd]; exact mul_pos p1 hnj
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ p ∈ jumps univ univ F j, dev T (insert p.2 p.1) := ⟨_, rfl⟩
  rw [← hE] at hrec
  refine ⟨E / N, ?_, ?_, ?_⟩
  · have e1 : cov F T (j + 1) = (j + 1) * devSum F T (j + 1) / N := by
      rw [cov_eq, ← hn, hNd, ← hc]; field_simp
    have e2 : cov F T j = (n - j) * devSum F T j / N := by
      rw [cov_eq, ← hn, hNd]; field_simp
    have e3 : cov F T j / (n - j) = devSum F T j / N := by
      rw [cov_eq, ← hn, hNd, div_div]
    rw [e3, e2, e1, hrec]; ring
  · rw [cov_eq, ← hn, div_pow, div_le_iff₀ (by positivity)]
    have c1 : (#(up univ F j) : ℝ) ≤ n.choose j := by
      have : #(up univ F j) ≤ #(powersetCard j (univ : Finset α)) := card_filter_le _ _
      rw [card_powersetCard, hu] at this
      exact_mod_cast this
    have c2 : ∑ K ∈ up univ F j, dev T K ^ 4 ≤ H * n.choose j :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans h1
    calc devSum F T j ^ 4 ≤ (#(up univ F j) : ℝ) ^ 3 * ∑ K ∈ up univ F j, dev T K ^ 4 :=
          sum_pow_four_le _ _
      _ ≤ (n.choose j : ℝ) ^ 3 * (H * n.choose j) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) c1 3) c2
            (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  · have hJ := card_jumps_dens (W := univ) F (by rwa [hu] : j < #(univ : Finset α))
    rw [hu, ← hNd] at hJ
    have c3 : ∑ p ∈ jumps univ univ F j, dev T (insert p.2 p.1) ^ 4 ≤ H * N := by
      calc _ ≤ ∑ p ∈ pairs univ univ F j, dev T (insert p.2 p.1) ^ 4 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = ∑ L ∈ up univ F (j + 1), (j + 1) * dev T L ^ 4 := by
            rw [sum_pairs F j (fun L => dev T L ^ 4)]
            refine sum_congr rfl fun L hL => ?_
            rw [univ_inter, (mem_up.1 hL).1.2]; push_cast; ring
        _ ≤ ∑ L ∈ powersetCard (j + 1) univ, (j + 1) * dev T L ^ 4 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ (j + 1) * (H * n.choose (j + 1)) := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h2 hj1.le
        _ = _ := by rw [hNd, ← hc]; ring
    have h0 : (0 : ℝ) ≤ #(jumps univ univ F j) := Nat.cast_nonneg _
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc E ^ 4 ≤ (#(jumps univ univ F j) : ℝ) ^ 3 * ∑ p ∈ jumps univ univ F j,
          dev T (insert p.2 p.1) ^ 4 := by rw [hE]; exact sum_pow_four_le _ _
      _ ≤ (#(jumps univ univ F j) : ℝ) ^ 3 * (H * N) :=
          mul_le_mul_of_nonneg_left c3 (by positivity)
      _ = _ := by rw [hJ]; ring

/-- **The sum of the largest degrees.** If the density of the family is within `O(1/n)` of one half
and `n - 2k` is bounded, the covariance with the size of the intersection with `T` is at most the
value obtained from the layers up to `k + m`, up to an arbitrarily small error. -/
theorem cov_bound (M : ℕ) (D η : ℝ) (hη : 0 < η) : ∃ k₀ : ℕ, ∀ {α : Type} [DecidableEq α]
    [Fintype α] {F : Finset (Finset α)} (T : Finset α) {k m : ℕ}, k₀ ≤ k → m ≤ M →
    Fintype.card α = 2 * k + m → (F : Set (Finset α)).Intersecting →
    (1 - 2 * dens univ F k) * Fintype.card α ≤ D →
    2 * m * (cov F T k - η)
      ≤ (k + m) * (1 - #T / Fintype.card α) * (1 - 2 * dens univ F k) := by
  obtain ⟨H, hH⟩ : ∃ H, H = hyperConst 1 M := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; exact hyperConst_pos _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = η / (2 * (M + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨A, hA⟩ := exists_nat_ge ((|D| ^ 3 * H) / θ ^ 4 + 16 * H / θ ^ 4)
  refine ⟨A + M + 100, ?_⟩
  intro α _ _ F T k m hk hm hn hF hD
  have hne : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hu : #(univ : Finset α) = Fintype.card α := card_univ
  have hnR : (Fintype.card α : ℝ) = 2 * k + m := by exact_mod_cast hn
  have hkA : (A : ℝ) ≤ k := by exact_mod_cast (by omega : A ≤ k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast (by omega : m ≤ k)
  have hθ4 : 0 < θ ^ 4 := by positivity
  have b1 : |D| ^ 3 * H ≤ k * θ ^ 4 := by
    have : (|D| ^ 3 * H) / θ ^ 4 ≤ k := by
      have : 0 ≤ 16 * H / θ ^ 4 := by positivity
      linarith
    rwa [div_le_iff₀ hθ4] at this
  have b2 : 16 * H ≤ k * θ ^ 4 := by
    have : 16 * H / θ ^ 4 ≤ k := by
      have : 0 ≤ (|D| ^ 3 * H) / θ ^ 4 := by positivity
      linarith
    rwa [div_le_iff₀ hθ4] at this
  obtain ⟨p, hp⟩ : ∃ p, p = dens univ F k := ⟨_, rfl⟩
  have htop : dens univ F (k + m) ≤ 1 - p := by
    have := dens_compl (W := univ) hF (i := k) (j := k + m) (by rw [hu]; omega)
    linarith
  have hmono : ∀ {i j : ℕ}, i ≤ j → j ≤ k + m → dens univ F i ≤ dens univ F j := fun hij hj =>
    dens_mono F hij (by rw [hu]; omega)
  have hp1 : 0 ≤ 1 - 2 * p := by
    have := hmono (Nat.le_add_right k m) le_rfl
    linarith
  rw [← hp] at hD ⊢
  have hT : (#T : ℝ) / Fintype.card α ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast card_le_univ T) (Nat.cast_nonneg _)
  have hrhs : 0 ≤ (k + m) * (1 - #T / Fintype.card α) * (1 - 2 * p) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hp1
  -- the covariances do not drop
  have hstep : ∀ j, k ≤ j → j < k + m → cov F T j - 2 * θ ≤ cov F T (j + 1) := by
    intro j hj1 hj2
    have hj2R : (j : ℝ) + 1 ≤ k + m := by exact_mod_cast hj2
    have hj1R : (k : ℝ) ≤ j := by exact_mod_cast hj1
    have f4 : ∀ i, k ≤ i → i ≤ k + m → ∑ K ∈ powersetCard i univ, dev T K ^ 4
        ≤ (H * (Fintype.card α) ^ 2) * (Fintype.card α).choose i := by
      intro i h1 h2
      refine (sum_dev_four T hn (by omega) (by omega) h1 h2).trans ?_
      have := hyperConst_mono 1 hm
      rw [hH]
      gcongr
    obtain ⟨e, e1, e2, e3⟩ := cov_errors F T (by omega : j < Fintype.card α)
      (f4 j hj1 hj2.le) (f4 (j + 1) (by omega) hj2)
    have hroot : ∀ x : ℝ, x ^ 4 ≤ θ ^ 4 → |x| ≤ θ := by
      intro x hx
      refine (pow_le_pow_iff_left₀ (abs_nonneg x) hθ0.le (by norm_num : 4 ≠ 0)).1 ?_
      rwa [Even.pow_abs (by decide)]
    have hk0 : (0 : ℝ) < k := by linarith
    have hn0 : (0 : ℝ) < Fintype.card α := by rw [hnR]; linarith
    have g1 : |e| ≤ θ := by
      refine hroot e (e3.trans ?_)
      obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = dens univ F (j + 1) - dens univ F j := ⟨_, rfl⟩
      rw [← hΔ]
      have d0 : 0 ≤ Δ := by
        rw [hΔ, sub_nonneg]; exact hmono (Nat.le_succ j) hj2
      have d1 : Δ * Fintype.card α ≤ |D| := by
        have h1 := hmono hj1 hj2.le
        have h2 := hmono (i := j + 1) hj2 le_rfl
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hn0.le) (hD.trans (le_abs_self D))
        linarith
      have d2 : (Δ * Fintype.card α) ^ 3 ≤ |D| ^ 3 := pow_le_pow_left₀ (by positivity) d1 3
      refine le_of_mul_le_mul_left ?_ hn0
      calc (Fintype.card α : ℝ) * (Δ ^ 3 * (H * Fintype.card α ^ 2))
          = (Δ * Fintype.card α) ^ 3 * H := by ring
        _ ≤ |D| ^ 3 * H := mul_le_mul_of_nonneg_right d2 hH0.le
        _ ≤ k * θ ^ 4 := b1
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hnR]; linarith) hθ4.le
    have g2 : |cov F T j / (Fintype.card α - j)| ≤ θ := by
      have hd : (k : ℝ) ≤ Fintype.card α - j := by rw [hnR]; linarith
      refine hroot _ ?_
      rw [div_pow, div_le_iff₀ (pow_pos (hk0.trans_le hd) 4)]
      have h4 : (Fintype.card α : ℝ) ^ 2 ≤ 16 * k ^ 2 := by
        rw [hnR]; nlinarith
      calc cov F T j ^ 4 ≤ H * Fintype.card α ^ 2 := e2
        _ ≤ H * (16 * k ^ 2) := mul_le_mul_of_nonneg_left h4 hH0.le
        _ = (16 * H) * k ^ 2 := by ring
        _ ≤ (k * θ ^ 4) * k ^ 2 := mul_le_mul_of_nonneg_right b2 (by positivity)
        _ = θ ^ 4 * (k ^ 3 * 1) := by ring
        _ ≤ θ ^ 4 * (k ^ 3 * k) := by gcongr
        _ = θ ^ 4 * k ^ 4 := by ring
        _ ≤ _ := by gcongr
    have := neg_abs_le e
    have := le_abs_self (cov F T j / (Fintype.card α - j))
    linarith
  have hall : ∀ i ≤ m, cov F T k - η ≤ cov F T (k + i) := by
    have : ∀ i ≤ m, cov F T k - i * (2 * θ) ≤ cov F T (k + i) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := ih (by omega)
        have h2 := hstep (k + i) (by omega) (by omega)
        rw [← add_assoc]; push_cast; linarith
    intro i hi
    refine le_trans ?_ (this i hi)
    have h1 : (i : ℝ) ≤ M + 1 := by
      have : (i : ℝ) ≤ M := by exact_mod_cast hi.trans hm
      linarith
    have h2 : (M + 1 : ℝ) * (2 * θ) = η := by rw [hθ]; field_simp
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * θ)
    linarith
  rcases le_or_gt (cov F T k - η) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans hrhs
  have hkm : (0 : ℝ) < k + m := by positivity
  have hsum : ∀ i ≤ m, 2 * i * ((cov F T k - η) / (k + m))
      ≤ (1 - #T / Fintype.card α) * (dens univ F (k + i) - p) := by
    intro i hi
    induction i with
    | zero => simp [hp]
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := cov_step F T (by omega : k + i < Fintype.card α)
      have hiR : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have h3 : (cov F T k - η) / (k + m) ≤ cov F T (k + i + 1) / ((k + i : ℕ) + 1) := by
        have := hall (i + 1) hi
        refine div_le_div₀ (hpos.le.trans this) this (by positivity) ?_
        push_cast; linarith
      have h4 : (cov F T k - η) / (k + m) ≤ cov F T (k + i) / (Fintype.card α - (k + i : ℕ)) := by
        have := hall i (by omega)
        refine div_le_div₀ (hpos.le.trans this) this ?_ ?_
        · rw [hnR]; push_cast; linarith
        · rw [hnR]; push_cast; linarith
      rw [← add_assoc]; push_cast at h2 h3 h4 ⊢; linarith
  have h1 := hsum m le_rfl
  have h2 : (1 - #T / Fintype.card α) * (dens univ F (k + m) - p)
      ≤ (1 - #T / Fintype.card α) * (1 - 2 * p) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hkm.le
  calc _ = (k + m) * (2 * m * ((cov F T k - η) / (k + m))) := by field_simp
    _ ≤ _ := h3
    _ = _ := by ring

end Cov

end IntersectingFamilyDegree
