import Conjectures.AugmentedChowSimplexMinimum.Star

/-!
# Adding a facet to a semisuspended complex

Lemma 4.2 of Billera and Ehrenborg: the change of the `cd`-index of the semisuspension when a facet `F` is added
to a union of facets, in terms of the `cd`-indices of `F`, of the semisuspension of the part `Λ` of the boundary of
`F` that is already covered, and of the boundary of `Λ`. The lemma is stated for posets, with the
topological information in the form of hypotheses on Euler characteristics.
-/

namespace AugmentedChowSimplexMinimum

open Finset

set_option linter.unusedSectionVars false

open scoped Classical in
lemma sum_filter_split {α M : Type*} [AddCommMonoid M] (S : Finset α) (A B : α → Prop) (f : α → M)
    (h : ∀ z ∈ S, ¬ A z → B z) :
    ∑ z ∈ S with B z, f z = ∑ z ∈ S with A z ∧ B z, f z + ∑ z ∈ S with ¬ A z, f z := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  by_cases h1 : A z
  · simp [h1]
  · simp [h1, h z hz h1]

section interval

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] {r : α → ℕ} (hr : IsEulerian r)
  (h0 : r ⊥ = 0) {t : α} (ht : ⊥ < t) {A O : α → Prop} (hAO : ∀ x < t, A x ∨ O x) (hA : A ⊥) (hO : O ⊥)
  (hmono : ∀ x y, x ≤ y → O y → O x)

lemma kap_pair (k : ℕ) : (-1 : ℝ) ^ (k + 1) • ((2 : ℝ) • (ee k * lc + ee (k + 1)) + (kap k * lc + kap (k + 1))) =
    kap k * lc - kap (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [ee_even, ee_odd, kap_even, kap_odd, pow_succ, pow_mul]
    simp only [even_two, Even.neg_pow, one_pow, one_mul, add_zero, neg_mul]
    module
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, ee_even, ee_odd, kap_even, kap_odd, pow_mul]
    simp only [even_two, Even.neg_pow, one_pow, zero_mul, zero_add]
    module

include hr h0 ht hAO hA hO hmono in
open scoped Classical in
lemma link_sum (hE : ∀ w, w < t → O w → ∑ z ∈ Ico w t with ¬ A z, (-1 : ℝ) ^ r z = -(-1) ^ r t) :
    (2 : ℝ) • (ee (r t - 1) * lc + ee (r t)) + (2 : ℝ) • ∑ x ∈ Ioo ⊥ t with ¬ A x, cdx r ⊥ x * kap (r t + 1 - r x) +
      ∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * (kap (r t - r x) * lc + kap (r t + 1 - r x)) = 0 := by
  set E := ee (r t - 1) * lc + ee (r t) with hEdef
  let g : α → CD := fun x => cdx r ⊥ x * (kap (r t - r x) * lc + kap (r t + 1 - r x))
  have hrt := hr.mono ht
  have hsgn : ∀ n : ℕ, (-1 : ℝ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
  have hin : ∀ z ∈ Ioo ⊥ t, ∑ w ∈ Ioc ⊥ z, g w =
      cdx r ⊥ z * ((2 : ℝ) • (ee (r t - r z) * lc + ee (r t - r z + 1)) + (kap (r t - r z) * lc + kap (r t - r z + 1))) -
        (2 : ℝ) • E := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Ioo.1 hz
    have h3 := hr.mono h1
    have h4 := hr.mono h2
    have e1 := cdx_shift hr h1 (r t - r z)
    have e2 := cdx_shift hr h1 (r t - r z + 1)
    rw [h0, show r z - 0 - 1 + (r t - r z) = r t - 1 by omega] at e1
    rw [h0, show r z - 0 - 1 + (r t - r z + 1) = r t by omega] at e2
    have e3 : ∀ w ∈ Ioo ⊥ z, g w = cdx r ⊥ w * kap (r z - r w + (r t - r z)) * lc +
        cdx r ⊥ w * kap (r z - r w + (r t - r z + 1)) := fun w hw => by
      have := hr.mono (mem_Ioo.1 hw).2
      simp only [g]
      rw [show r t - r w = r z - r w + (r t - r z) by omega, show r t + 1 - r w = r z - r w + (r t - r z + 1) by omega,
        mul_add, mul_assoc]
    rw [sum_Ioc_eq h1, sum_congr rfl e3, sum_add_distrib, ← sum_mul, e1, e2]
    simp only [g]
    rw [show r t + 1 - r z = r t - r z + 1 by omega, hEdef]
    simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  have h1 : ∑ w ∈ Ioo ⊥ t with O w, g w = -(-1 : ℝ) ^ r t • ∑ z ∈ Ioo ⊥ t with ¬ A z,
      (-1 : ℝ) ^ r z • ∑ w ∈ Ioc ⊥ z, g w := by
    have h2 : ∀ w ∈ (Ioo ⊥ t).filter O, g w = -(-1 : ℝ) ^ r t • ∑ z ∈ Ico w t with ¬ A z, (-1 : ℝ) ^ r z • g w := by
      intro w hw
      obtain ⟨h3, h4⟩ := mem_filter.1 hw
      rw [← sum_smul, hE w (mem_Ioo.1 h3).2 h4, smul_smul, neg_mul_neg, hsgn, one_smul]
    rw [sum_congr rfl h2, ← smul_sum]
    congr 1
    simp only [smul_sum]
    refine sum_comm' fun w z => ?_
    simp only [mem_filter, mem_Ioo, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h3, h4⟩, h5⟩, ⟨h6, h7⟩, h8⟩
      exact ⟨⟨h3, h6⟩, ⟨h3.trans_le h6, h7⟩, h8⟩
    · rintro ⟨⟨h3, h6⟩, ⟨h4, h7⟩, h8⟩
      exact ⟨⟨⟨h3, h6.trans_lt h7⟩, hmono _ _ h6 ((hAO z h7).resolve_left h8)⟩, ⟨h6, h7⟩, h8⟩
  have h2 : ∀ z ∈ (Ioo ⊥ t).filter fun z => ¬ A z, -(-1 : ℝ) ^ r t • (-1 : ℝ) ^ r z • ∑ w ∈ Ioc ⊥ z, g w =
      (g z - (2 : ℝ) • (cdx r ⊥ z * kap (r t + 1 - r z))) + ((2 : ℝ) * (-1) ^ r t * (-1) ^ r z) • E := by
    intro z hz
    have h3 := (mem_filter.1 hz).1
    have h4 := hr.mono (mem_Ioo.1 h3).2
    rw [hin z h3]
    have h5 : -(-1 : ℝ) ^ r t * (-1) ^ r z = (-1) ^ (r t - r z + 1) := by
      have : (-1 : ℝ) ^ r t = (-1) ^ (r t - r z) * (-1) ^ r z := by rw [← pow_add]; congr 1; omega
      rw [this, pow_succ]
      linear_combination -(-1 : ℝ) ^ (r t - r z) * hsgn (r z)
    have h6 := kap_pair (r t - r z)
    rw [← h5] at h6
    simp only [g]
    rw [show r t + 1 - r z = r t - r z + 1 by omega, smul_sub, smul_sub, smul_smul, smul_smul, ← mul_smul_comm, h6]
    simp only [mul_add, mul_sub]
    module
  rw [smul_sum, sum_congr rfl h2, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← sum_smul, ← mul_sum] at h1
  have h3 : ∑ z ∈ Ioo ⊥ t with ¬ A z, (-1 : ℝ) ^ r z = -(-1) ^ r t := by
    rw [← hE ⊥ ht hO, ← Ioo_insert_left ht, filter_insert, ite_eq_right (not_not.2 hA)]
  rw [h3, show (2 : ℝ) * (-1) ^ r t * -(-1) ^ r t = -2 by linear_combination -2 * hsgn (r t),
    sum_filter_split _ A O g fun z hz h => (hAO z (mem_Ioo.1 hz).2).resolve_left h] at h1
  have h4 : ∀ X Y Z E : CD, X + Y = Y - (2 : ℝ) • Z + (-2 : ℝ) • E → (2 : ℝ) • E + (2 : ℝ) • Z + X = 0 := by
    intro X Y Z E h
    have : X = -((2 : ℝ) • Z) + (-2 : ℝ) • E := by
      have h5 := congrArg (fun T => T - Y) h
      simp only [add_sub_cancel_right] at h5
      rw [h5]; module
    rw [this]; module
  exact h4 _ _ _ _ h1

include hr h0 ht hAO hA hO hmono in
open scoped Classical in
/-- The algebraic part of Lemma 4.2 of Billera and Ehrenborg. Here `A` and `O` describe the two parts of the boundary of
`t`, `B` is the `cd`-index of their common boundary and `Λ` the `cd`-index of the semisuspension of the first part. -/
lemma step_interval (h2 : 2 ≤ r t) (hE : ∀ w, w < t → O w → ∑ z ∈ Ico w t with ¬ A z, (-1 : ℝ) ^ r z = -(-1) ^ r t)
    {B Λ : CD} (hB : B = ee (r t - 2) + (1 / 2 : ℝ) • ∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * kap (r t - 1 - r x))
    (hΛ : Λ = ee (r t - 1) + (1 / 2 : ℝ) • (∑ x ∈ Ioo ⊥ t with A x, cdx r ⊥ x * kap (r t - r x) + B * lc)) :
    (1 / 2 : ℝ) • (cdx r ⊥ t * lc + ∑ x ∈ Ioo ⊥ t with ¬ A x, cdx r ⊥ x * kap (r t + 1 - r x) +
      (1 / 2 : ℝ) • ((∑ x ∈ Ioo ⊥ t with O x, cdx r ⊥ x * kap (r t - r x) -
        ∑ x ∈ Ioo ⊥ t with A x, cdx r ⊥ x * kap (r t - r x)) * lc)) =
      (cdx r ⊥ t - Λ) * lc + B * ld := by
  have h1 := link_sum hr h0 ht hAO hA hO hmono hE
  have h3 : cdx r ⊥ t = ee (r t - 1) + (1 / 2 : ℝ) • (∑ x ∈ Ioo ⊥ t with A x, cdx r ⊥ x * kap (r t - r x) +
      ∑ x ∈ Ioo ⊥ t with ¬ A x, cdx r ⊥ x * kap (r t - r x)) := by
    rw [sum_filter_add_sum_filter_not, cdx_eq, h0]; rfl
  have h4 := sum_filter_split (Ioo ⊥ t) A O (fun x => cdx r ⊥ x * kap (r t - r x))
    fun z hz h => (hAO z (mem_Ioo.1 hz).2).resolve_left h
  have h5 : B * qq = ee (r t) + (1 / 2 : ℝ) • ∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * kap (r t + 1 - r x) := by
    have h6 : ee (r t - 2) * qq = ee (r t) := by
      have h7 : r t = (r t - 2) + 2 := by omega
      conv_rhs => rw [h7]
      rcases Nat.even_or_odd' (r t - 2) with ⟨j, hj | hj⟩
      · rw [hj, show 2 * j + 2 = 2 * (j + 1) by ring, ee_even, ee_even, pow_succ]
      · rw [hj, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, ee_odd, ee_odd, zero_mul]
    rw [hB, add_mul, h6, smul_mul_assoc, sum_mul]
    congr 2
    refine sum_congr rfl fun x hx => ?_
    have := hr.mono (mem_Ioo.1 (mem_filter.1 hx).1).2
    rw [mul_assoc, ← kap_add_two]; congr 2; omega
  have h6 : B * ld = (1 / 2 : ℝ) • (B * lc * lc - B * qq) := by
    rw [qq, mul_sub, mul_assoc, mul_smul_comm]; module
  have h7 : ∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * (kap (r t - r x) * lc + kap (r t + 1 - r x)) =
      (∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * kap (r t - r x)) * lc +
        ∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * kap (r t + 1 - r x) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [mul_add, mul_assoc]
  rw [h6, h5, hΛ, h3, h4]
  rw [h7] at h1
  generalize (∑ x ∈ Ioo ⊥ t with A x, cdx r ⊥ x * kap (r t - r x)) = SA at *
  generalize (∑ x ∈ Ioo ⊥ t with ¬ A x, cdx r ⊥ x * kap (r t - r x)) = SN at *
  generalize (∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * kap (r t - r x)) = SB at *
  generalize (∑ x ∈ Ioo ⊥ t with A x ∧ O x, cdx r ⊥ x * kap (r t + 1 - r x)) = SB' at *
  generalize (∑ x ∈ Ioo ⊥ t with ¬ A x, cdx r ⊥ x * kap (r t + 1 - r x)) = SN' at *
  have h8 : SB' = -((2 : ℝ) • (ee (r t - 1) * lc + ee (r t)) + (2 : ℝ) • SN' + SB * lc) :=
    eq_neg_of_add_eq_zero_right (by rw [← h1]; abel)
  rw [h8]
  simp only [add_mul, sub_mul, smul_mul_assoc]
  module

end interval

section poset

variable {α : Type*} [PartialOrder α] [Fintype α] [LocallyFiniteOrder α] [OrderBot α] [OrderTop α] {r : α → ℕ}
  (hr : IsEulerian r)
include hr

/-- An interval of rank two has four elements. -/
lemma card_Ioo_two {y z : α} (hyz : y < z) (h : r y + 2 = r z) : #(Ioo y z) = 2 := by
  have h1 := alt_Ioo' hr hyz
  have h2 : ∀ w ∈ Ioo y z, (-1 : ℝ) ^ r w = -(-1) ^ r y := fun w hw => by
    have h3 := hr.mono (mem_Ioo.1 hw).1
    have h4 := hr.mono (mem_Ioo.1 hw).2
    rw [show r w = r y + 1 by omega, pow_succ]; ring
  rw [sum_congr rfl h2, sum_const, ← h, pow_add, nsmul_eq_mul] at h1
  have h3 : ((-1 : ℝ) ^ r y) ≠ 0 := by positivity
  have h4 : ((#(Ioo y z) : ℝ) - 2) * (-1) ^ r y = 0 := by linear_combination -h1
  have h5 := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right h3)
  exact_mod_cast h5

lemma covBy_of_rank {y z : α} (hyz : y < z) (h : r z ≤ r y + 1) : y ⋖ z :=
  ⟨hyz, fun w h1 h2 => by have := hr.mono h1; have := hr.mono h2; omega⟩

/-- A ridge that is contained in a member of `S` and in a facet that is not in `S` is a boundary ridge. -/
lemma inBd_of_ridge {S : Set α} (hS : ∀ G ∈ S, G ⋖ ⊤) {x y G G' : α} (hxy : x ≤ y) (h : r y + 2 = r ⊤) (h1 : G ∈ S)
    (h2 : y ≤ G) (h3 : G' ⋖ ⊤) (h4 : G' ∉ S) (h5 : y ≤ G') : InBd S x := by
  classical
  have hco : ∀ H, H ⋖ ⊤ → y ≤ H → H ∈ Ioo y ⊤ := fun H hH hy => mem_Ioo.2 ⟨lt_of_le_of_ne hy (by
    rintro rfl; have := hr.cov _ _ hH; omega), hH.lt⟩
  have hc := card_Ioo_two hr ((mem_Ioo.1 (hco G (hS G h1) h2)).1.trans (hS G h1).lt) h
  have hne : G ≠ G' := fun e => h4 (e ▸ h1)
  have h6 : ({G, G'} : Finset α) = Ioo y ⊤ := by
    refine eq_of_subset_of_card_le (fun H hH => ?_) (by rw [hc, card_pair hne])
    rcases mem_insert.1 hH with rfl | hH
    · exact hco _ (hS _ h1) h2
    · rw [mem_singleton.1 hH]; exact hco _ h3 h5
  have hcov : ∀ H, H ⋖ ⊤ → y ≤ H → y ⋖ H := fun H hH hy =>
    covBy_of_rank hr (mem_Ioo.1 (hco H hH hy)).1 (by have := hr.cov _ _ hH; omega)
  refine ⟨y, hxy, G, ⟨h1, hcov G (hS G h1) h2⟩, fun H hH => ?_⟩
  have h7 : H ∈ ({G, G'} : Finset α) := h6 ▸ hco H (hS H hH.1) hH.2.le
  rcases mem_insert.1 h7 with h8 | h8
  · exact h8
  · exact absurd hH.1 (mem_singleton.1 h8 ▸ h4)

/-- A boundary face is contained in a member of `S` and in a facet that is not in `S`. -/
lemma exists_of_inBd {S : Set α} (hS : ∀ G ∈ S, G ⋖ ⊤) {x : α} (h : InBd S x) :
    (∃ G ∈ S, x ≤ G) ∧ ∃ G, G ⋖ ⊤ ∧ G ∉ S ∧ x ≤ G := by
  classical
  obtain ⟨R, h1, G, ⟨h2, h3⟩, h4⟩ := h
  refine ⟨⟨G, h2, h1.trans h3.le⟩, ?_⟩
  have h5 := hr.cov _ _ h3
  have h6 := hr.cov _ _ (hS G h2)
  have hc := card_Ioo_two hr (h3.lt.trans (hS G h2).lt) (by omega)
  obtain ⟨H, h7, h8⟩ := exists_mem_ne (by rw [hc]; norm_num) G
  obtain ⟨h9, h10⟩ := mem_Ioo.1 h7
  have h11 := hr.mono h9
  refine ⟨H, covBy_of_rank hr h10 (by omega), fun h12 => h8 (h4 H ⟨h12, covBy_of_rank hr h9 ?_⟩), h1.trans h9.le⟩
  have := hr.cov _ _ (hS H h12); omega

omit hr in
open scoped Classical in
/-- **Lemma 4.2 of Billera and Ehrenborg**, for posets. -/
theorem semi_step (hr : IsEulerian r) (h0 : r ⊥ = 0) {S S' : Set α} {F : α} (hSS : ∀ G, G ∈ S' ↔ G = F ∨ G ∈ S) (hF : F ⋖ ⊤) (hFb : ⊥ < F) (h2 : 2 ≤ r F) {A O : α → Prop}
    (hAS : ∀ x < F, A x ↔ ∃ G ∈ S, x ≤ G) (hFS : ¬ ∃ G ∈ S, F ≤ G)
    (hAO : ∀ x < F, A x ∨ O x) (hA : A ⊥) (hO : O ⊥) (hmono : ∀ x y, x ≤ y → O y → O x)
    (bd1 : ∀ x < F, InBd S x ↔ A x) (bd2 : ∀ x < F, InBd S' x ↔ O x)
    (bd3 : ∀ x, ¬ x ≤ F → (InBd S x ↔ InBd S' x)) (bd4 : ¬ InBd S F) (bd5 : ¬ InBd S' F)
    (hE : ∀ w, w < F → O w → ∑ z ∈ Ico w F with ¬ A z, (-1 : ℝ) ^ r z = -(-1) ^ r F)
    {B Λ : CD} (hB : B = ee (r F - 2) + (1 / 2 : ℝ) • ∑ x ∈ Ioo ⊥ F with A x ∧ O x, cdx r ⊥ x * kap (r F - 1 - r x))
    (hΛ : Λ = ee (r F - 1) + (1 / 2 : ℝ) • (∑ x ∈ Ioo ⊥ F with A x, cdx r ⊥ x * kap (r F - r x) + B * lc))
    (hS : ∃ G ∈ S, ⊥ ≤ G) (hS' : ∃ G ∈ S', ⊥ ≤ G) :
    cdx (Semi.rank r (r ⊤)) (Semi.face ⊥ hS') (Semi.top : Semi S') -
      cdx (Semi.rank r (r ⊤)) (Semi.face ⊥ hS) (Semi.top : Semi S) = (cdx r ⊥ F - Λ) * lc + B * ld := by
  have h3 := hr.cov _ _ hF
  rw [← step_interval hr h0 hFb hAO hA hO hmono h2 hE hB hΛ, cdx_semi r _ h0 (by omega) hS' ((bd2 ⊥ hFb).2 hO),
    cdx_semi r _ h0 (by omega) hS ((bd1 ⊥ hFb).2 hA), h3, Nat.add_sub_cancel]
  have e1 : ∑ x with x ≠ ⊥ ∧ ∃ G ∈ S', x ≤ G, cdx r ⊥ x * kap (r F + 1 - r x) =
      ∑ x with x ≠ ⊥ ∧ ∃ G ∈ S, x ≤ G, cdx r ⊥ x * kap (r F + 1 - r x) +
        (cdx r ⊥ F * lc + ∑ x ∈ Ioo ⊥ F with ¬ A x, cdx r ⊥ x * kap (r F + 1 - r x)) := by
    have e2 : cdx r ⊥ F * lc = ∑ x with x = F, cdx r ⊥ x * kap (r F + 1 - r x) := by
      rw [filter_eq' univ F, ite_eq_left (mem_univ F), sum_singleton, show r F + 1 - r F = 2 * 0 + 1 by omega, kap_odd,
        pow_zero, mul_one]
    have e3 : (Ioo ⊥ F).filter (fun x => ¬ A x) = univ.filter fun x => (⊥ < x ∧ x < F) ∧ ¬ A x := by
      ext x; simp
    rw [e2, e3, sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hxF : x = F
    · subst hxF
      have c1 : x ≠ ⊥ ∧ ∃ G ∈ S', x ≤ G := ⟨hFb.ne', x, (hSS x).2 (Or.inl rfl), le_rfl⟩
      rw [ite_eq_left c1, ite_eq_right (fun h => hFS h.2), ite_eq_left rfl, ite_eq_right (fun h => lt_irrefl _ h.1.2)]
      abel
    · rw [ite_eq_right hxF, zero_add]
      by_cases hx : x = ⊥
      · subst hx; simp
      by_cases hxlt : x < F
      · have c1 : x ≠ ⊥ ∧ ∃ G ∈ S', x ≤ G := ⟨hx, F, (hSS F).2 (Or.inl rfl), hxlt.le⟩
        rw [ite_eq_left c1]
        by_cases hAx : A x
        · rw [ite_eq_left ⟨hx, (hAS x hxlt).1 hAx⟩, ite_eq_right (fun h => h.2 hAx), add_zero]
        · rw [ite_eq_right (fun h => hAx ((hAS x hxlt).2 h.2)), ite_eq_left ⟨⟨bot_lt_iff_ne_bot.2 hx, hxlt⟩, hAx⟩, zero_add]
      · rw [ite_eq_right (fun h : (⊥ < x ∧ x < F) ∧ ¬ A x => hxlt h.1.2), add_zero]
        congr 1
        refine propext (and_congr_right fun _ => ⟨?_, fun ⟨G, h4, h5⟩ => ⟨G, (hSS G).2 (Or.inr h4), h5⟩⟩)
        rintro ⟨G, h4, h5⟩
        rcases (hSS G).1 h4 with rfl | h4
        · exact absurd (lt_of_le_of_ne h5 hxF) hxlt
        · exact ⟨G, h4, h5⟩
  have e4 : ∀ (T : Set α) (C : α → Prop), (∀ x < F, InBd T x ↔ C x) → ¬ InBd T F →
      ∑ x with x ≠ ⊥ ∧ InBd T x, cdx r ⊥ x * kap (r F - r x) =
      ∑ x with ¬ x ≤ F ∧ InBd T x, cdx r ⊥ x * kap (r F - r x) + ∑ x ∈ Ioo ⊥ F with C x, cdx r ⊥ x * kap (r F - r x) := by
    intro T C hC hTF
    have e3 : (Ioo ⊥ F).filter C = univ.filter fun x => (⊥ < x ∧ x < F) ∧ C x := by ext x; simp
    rw [e3, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = ⊥
    · subst hx; simp
    by_cases hxF : x ≤ F
    · rw [ite_eq_right (fun h : ¬ x ≤ F ∧ InBd T x => h.1 hxF), zero_add]
      congr 1
      refine propext ?_
      rcases hxF.eq_or_lt with rfl | hxF
      · exact iff_of_false (fun h => hTF h.2) fun h => lt_irrefl _ h.1.2
      · rw [hC x hxF]; exact ⟨fun h => ⟨⟨bot_lt_iff_ne_bot.2 hx, hxF⟩, h.2⟩, fun h => ⟨hx, h.2⟩⟩
    · rw [ite_eq_right (fun h : (⊥ < x ∧ x < F) ∧ C x => hxF h.1.2.le), add_zero]
      congr 1
      exact propext ⟨fun h => ⟨hxF, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  have e5 : ∑ x with ¬ x ≤ F ∧ InBd S x, cdx r ⊥ x * kap (r F - r x) =
      ∑ x with ¬ x ≤ F ∧ InBd S' x, cdx r ⊥ x * kap (r F - r x) :=
    sum_congr (filter_congr fun x _ => and_congr_right fun h => bd3 x h) fun _ _ => rfl
  rw [e1, e4 _ O bd2 bd5, e4 _ A bd1 bd4, e5]
  simp only [add_mul, sub_mul, smul_mul_assoc]
  module

end poset

end AugmentedChowSimplexMinimum
