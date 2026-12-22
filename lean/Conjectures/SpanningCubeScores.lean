import Conjectures.SpanningCubePlacement
import Conjectures.SpanningCubeHeights

/-! # Comparison with independent labels

The labels around well separated words are compared with independent uniform
labels. The resulting bounds are averaged over the sampled columns and are
concentrated.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 8.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ} {I : Type} [Fintype I] (R : W n → W n → Prop)

/-- Independent uniform labels around one word. -/
def star (n : ℕ) : (Option (Fin n) → W n) → ℝ := law fun _ => unif univ

lemma star_weight : Weight (star n) := law_weight fun _ => unif_weight univ_nonempty

/-- An upper bound for the chance of an event around one word. -/
def rate (G : ℝ) (A : (Option (Fin n) → W n) → Prop) (J : Finset I) (V : I → W n) : ℝ :=
  min 1 (G * Pr (star n) fun g => A g ∧ ∀ u ∈ J, V u ∈ supp R g)

variable {R}

omit [Fintype I] in
lemma rate_nonneg {G : ℝ} (hG : 0 ≤ G) (A : (Option (Fin n) → W n) → Prop) (J : Finset I)
    (V : I → W n) : 0 ≤ rate R G A J V :=
  le_min zero_le_one (mul_nonneg hG (Pr_nonneg star_weight _))

omit [Fintype I] in
lemma rate_depends (G : ℝ) (A : (Option (Fin n) → W n) → Prop) (J : Finset I) :
    DependsOn (rate R G A J) (J : Set I) := by
  intro V V' h
  have (g : Option (Fin n) → W n) : (∀ u ∈ J, V u ∈ supp R g) ↔ ∀ u ∈ J, V' u ∈ supp R g :=
    forall₂_congr fun u hu => by rw [h u (mem_coe.mpr hu)]
  simp only [rate, this]

section samples
variable {q : I → W n → ℝ} (hq : ∀ a, Weight (q a)) {c : ℝ} {J : Finset I}
  (hc : ∀ a ∈ J, ∀ v, q a v ≤ c / 2 ^ n)
include hq hc

omit hq [Fintype I] in
private lemma hit_one {a : I} (ha : a ∈ J) (T : Finset (W n)) :
    Pr (q a) (fun v => v ∈ T) ≤ c * (#T / 2 ^ n) := by
  calc
    _ ≤ ∑ v, c / 2 ^ n * ind (v ∈ T) := sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (hc a ha v) (ind_nonneg _)
    _ = _ := by rw [← mul_sum, sum_ind]; simp; ring

private lemma hit_mean {A : (Option (Fin n) → W n) → Prop} {T : Finset (W n)} {δ : ℝ}
    (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) (hA : ∀ g, A g → (#(supp R g \ T) : ℝ) ≤ δ * 2 ^ n) {J' : Finset I}
    (hJ : J' ⊆ J) :
    E (law q) (fun V => Pr (star n) fun g => A g ∧ ∀ u ∈ J', V u ∈ supp R g \ T) ≤
      (c * δ) ^ #J' := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  simp only [Pr]
  rw [E_comm]
  refine (E_mono star_weight fun g => ?_).trans_eq (E_const star_weight _)
  by_cases h : A g
  swap
  · simp only [h, false_and, ind_neg not_false]
    rw [E_const (law_weight hq)]; positivity
  simp only [h, true_and, ind_forall]
  rw [E_coords hq J' fun _ v => ind (v ∈ supp R g \ T), ← prod_const]
  refine prod_mono (fun u _ => E_nonneg (hq u) fun _ => ind_nonneg _) fun u hu => ?_
  refine (hit_one hc (hJ hu) _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
  rw [div_le_iff₀ m0]; exact hA g h

/-- Few common columns are unlikely to contain all samples. -/
lemma rate_small {G δ : ℝ} (hG : 0 ≤ G) (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) :
    E (law q) (rate R G (fun g => (#(supp R g) : ℝ) < δ * 2 ^ n) J) ≤ G * (c * δ) ^ #J := by
  have := hit_mean (R := R) hq hc (A := fun g => (#(supp R g) : ℝ) < δ * 2 ^ n) (T := ∅) hc0 hδ
    (fun g h => by rw [sdiff_empty]; exact h.le) subset_rfl
  simp only [sdiff_empty] at this
  refine (E_mono (law_weight hq) fun V => min_le_right _ _).trans ?_
  rw [E_mul]
  exact mul_le_mul_of_nonneg_left this hG

/-- The mean bound for one covering test, from disjoint blocks of samples. -/
lemma rate_test {G δ α : ℝ} (hG : 0 ≤ G) (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) {T : Finset (W n)}
    (hα : (#T : ℝ) ≤ α * 2 ^ n) {k s : ℕ} (B : Fin k → Finset I) (hB : ∀ j, B j ⊆ J ∧ #(B j) = s)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    E (law q) (rate R G (fun g => (#(supp R g \ T) : ℝ) < δ * 2 ^ n) J) ≤
      (s * (c * α)) ^ k + G * (k * (c * δ) ^ s) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have hw := law_weight hq
  let A (g : Option (Fin n) → W n) : Prop := (#(supp R g \ T) : ℝ) < δ * 2 ^ n
  let h (j : Fin k) (V : I → W n) : ℝ := Pr (star n) fun g => A g ∧ ∀ u ∈ B j, V u ∈ supp R g \ T
  have h0 (j V) : 0 ≤ h j V := Pr_nonneg star_weight _
  have split (V : I → W n) : rate R G A J V ≤
      ∏ j, ind (∃ u ∈ B j, V u ∈ T) + G * ∑ j, h j V := by
    by_cases hh : ∀ j, ∃ u ∈ B j, V u ∈ T
    · have : ∏ j, ind (∃ u ∈ B j, V u ∈ T) = 1 := prod_eq_one fun j _ => ind_pos (hh j)
      rw [this]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right
        (mul_nonneg hG (sum_nonneg fun j _ => h0 j V)))
    · push Not at hh
      obtain ⟨j, hj⟩ := hh
      refine (min_le_right _ _).trans (le_trans ?_ (le_add_of_nonneg_left
        (prod_nonneg fun j _ => ind_nonneg _)))
      refine mul_le_mul_of_nonneg_left (le_trans (Pr_mono star_weight fun g _ hg =>
        ⟨hg.1, fun u hu => mem_sdiff.mpr ⟨hg.2 u ((hB j).1 hu), hj u hu⟩⟩)
        (single_le_sum (f := fun j => h j V) (fun j _ => h0 j V) (mem_univ j))) hG
  refine (E_mono hw split).trans ?_
  rw [E_add, E_mul, E_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hG)
  · rw [E_prod hq univ (fun j V => ind (∃ u ∈ B j, V u ∈ T)) (fun j => (B j : Set I))]
    · refine (prod_mono (fun j _ => E_nonneg hw fun _ => ind_nonneg _) fun j _ => ?_).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin])
      refine (Pr_exists hw (B j) fun u V => V u ∈ T).trans ?_
      refine (sum_le_card_nsmul _ _ (c * α) fun u hu => ?_).trans_eq (by rw [(hB j).2, nsmul_eq_mul])
      rw [Pr, E_coord hq u fun v => ind (v ∈ T)]
      refine (hit_one hc ((hB j).1 hu) T).trans (mul_le_mul_of_nonneg_left ?_ hc0)
      rwa [div_le_iff₀ m0]
    · intro j _ V V' hV
      have : (∃ u ∈ B j, V u ∈ T) ↔ ∃ u ∈ B j, V' u ∈ T :=
        exists_congr fun u => and_congr_right fun hu => by rw [hV u (mem_coe.mpr hu)]
      simp only [this]
    · exact fun i _ j _ hij => disjoint_coe.mpr (hd i j hij)
  · refine (sum_le_card_nsmul _ _ ((c * δ) ^ s) fun j _ => ?_).trans_eq (by simp)
    rw [← (hB j).2]
    exact hit_mean hq hc hc0 hδ (fun g hg => le_of_lt hg) (hB j).1

end samples

omit [Fintype I] in
/-- Disjoint blocks of equal size. -/
lemma exists_blocks (k s : ℕ) : ∀ J : Finset I, k * s ≤ #J →
    ∃ B : Fin k → Finset I, (∀ j, B j ⊆ J ∧ #(B j) = s) ∧ ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  induction k with
  | zero => exact fun J _ => ⟨fun _ => ∅, fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    intro J hJ
    rw [Nat.succ_mul] at hJ
    obtain ⟨B0, h0, c0⟩ := exists_subset_card_eq (by omega : s ≤ #J)
    obtain ⟨B, hB, hd⟩ := ih (J \ B0) (by rw [card_sdiff_of_subset h0]; omega)
    have hdis (j) : Disjoint B0 (B j) := (disjoint_sdiff.mono_right (hB j).1)
    refine ⟨Fin.cons B0 B, fun j => ?_, fun i j => ?_⟩
    · refine Fin.cases ⟨h0, c0⟩ (fun j => ?_) j
      exact ⟨(hB j).1.trans sdiff_subset, (hB j).2⟩
    · refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ => hdis j) j) (fun i => ?_) i
      refine Fin.cases (fun _ => (hdis i).symm) (fun j h => hd i j fun e => h (by rw [e])) j

/-- Averages of functions of the windows are concentrated. -/
theorem Design.tail {D L : ℕ} (X : Design n D L I) {q : I → W n → ℝ} (hq : ∀ a, Weight (q a))
    (i K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hd : (1 + (D : ℝ) ^ (7 + i) * ((25 / 26) ^ n * 2 ^ n)) * K ≤ Δ * 2 ^ n)
    (f : W n → (I → W n) → ℝ) (p : W n → ℝ) (h0 : ∀ y V, 0 ≤ f y V) (h1 : ∀ y V, f y V ≤ 1)
    (hf : ∀ y, DependsOn (f y) (X.J i y : Set I)) (hp : ∀ y, E (law q) (f y) ≤ p y) :
    Pr (law q) (fun V => ∑ y, p y + 2 * Δ * 2 ^ n ≤ ∑ y, f y V) ≤ exp (-(Δ * K)) := by
  have cW : (Fintype.card (W n) : ℝ) = 2 ^ n := by simp
  have hw := law_weight hq
  have := separated_tail (conf := fun y z => y = z ∨ ¬Disjoint (X.J i y) (X.J i z)) (X := f) hw p K Δ
    h0 h1 (fun y => (E_nonneg hw (h0 y)).trans (hp y)) (fun y => Or.inl rfl)
    (fun y z h => h.imp Eq.symm fun h h' => h h'.symm) hΔ (fun y => ?_) fun Y _ hY => ?_
  · simpa only [cW] using this
  · rw [cW]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg K)) hd
    have sub : ({z | y = z ∨ ¬Disjoint (X.J i y) (X.J i z)} : Finset (W n)) ⊆
        {y} ∪ (X.J i y).biUnion fun a => {z | a ∈ X.J i z} := by
      intro z hz
      rcases (mem_filter.mp hz).2 with rfl | h
      · exact mem_union_left _ (mem_singleton_self _)
      · obtain ⟨a, h1, h2⟩ := not_disjoint_iff.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨a, h1, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
    have c1 : (#{z | y = z ∨ ¬Disjoint (X.J i y) (X.J i z)} : ℝ) ≤
        1 + ∑ a ∈ X.J i y, (#{z | a ∈ X.J i z} : ℝ) := by
      exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
        (add_le_add (card_singleton y).le card_biUnion_le))
    refine le_trans (Nat.cast_le.mpr (card_le_card fun z hz => by
      simpa only [mem_filter, mem_univ, true_and] using hz)) (c1.trans ?_)
    refine add_le_add le_rfl ((sum_le_card_nsmul _ _ _ fun a _ => X.use_card i a).trans ?_)
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast X.J_card i y
  · rw [E_prod hq Y f (fun y => (X.J i y : Set I)) (fun y _ => hf y) fun y hy z hz hyz => ?_]
    · exact prod_mono (fun y _ => E_nonneg hw (h0 y)) fun y _ => hp y
    · have := hY y hy z hz hyz
      push Not at this
      exact disjoint_coe.mpr this.2

section compare
variable {w : Equiv.Perm (W n) → ℝ} (hw : Weight w) {r : W n → ℝ} {e : ℝ} (hr : ∀ x, 0 ≤ r x)
  (hj : ∀ (T : Finset (W n)) (φ : W n → W n), (#T : ℝ) ≤ e * 2 ^ n →
    Pr w (fun σ => ∀ x ∈ T, σ x = φ x) ≤ ∏ x ∈ T, r x)
  {G : W n → ℝ} (hG : ∀ y, ∏ o, (2 ^ n * r (ngb y o)) ≤ G y)
include hw hr hj hG

private lemma compare (Y : Finset (W n)) (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z)
    (hc : (#Y : ℝ) * (n + 1) ≤ e * 2 ^ n) (B : W n → (Option (Fin n) → W n) → Prop) :
    Pr w (fun σ => ∀ y ∈ Y, B y fun o => σ (ngb y o)) ≤ ∏ y ∈ Y, G y * Pr (star n) (B y) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let ε (k : Y × Option (Fin n)) : W n := ngb k.1 k.2
  have hε : Function.Injective ε := by
    rintro ⟨y, o⟩ ⟨z, o'⟩ h
    simp only [ε] at h
    have : y = z := by
      by_contra hn
      have a := hY y y.2 z z.2 fun h => hn (Subtype.ext h)
      have b := hammingDist_triangle (y : W n) (ngb y o) z
      have c := dist_ngb (y : W n) o
      have d := dist_ngb (z : W n) o'
      rw [← h, hammingDist_comm] at d
      omega
    subst this
    rw [ngb_injective _ h]
  have hu : Weight (law fun _ : Y × Option (Fin n) => unif (univ : Finset (W n))) :=
    law_weight fun _ => unif_weight univ_nonempty
  let P (φ : Y × Option (Fin n) → W n) : Prop := ∀ y : Y, B y fun o => φ (y, o)
  have one (φ : Y × Option (Fin n) → W n) :
      Pr w (fun σ => ∀ k, σ (ε k) = φ k) ≤ ∏ k, r (ε k) := by
    have c : (#(univ.image ε) : ℝ) ≤ e * 2 ^ n := by
      rw [card_image_of_injective _ hε, card_univ, Fintype.card_prod, Fintype.card_coe]
      simpa using hc
    have := hj (univ.image ε) (Function.extend ε φ id) c
    rw [prod_image fun a _ b _ h => hε h] at this
    refine le_trans (Pr_mono hw fun σ _ h x hx => ?_) this
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    rw [hε.extend_apply]; exact h k
  have expand (σ : Equiv.Perm (W n)) : ind (∀ y ∈ Y, B y fun o => σ (ngb y o)) =
      ∑ φ : Y × Option (Fin n) → W n, ind (∀ k, σ (ε k) = φ k) * ind (P φ) := by
    rw [sum_eq_single (fun k => σ (ε k))]
    · rw [ind_pos (fun _ => rfl), one_mul]
      exact congrArg ind (propext ⟨fun h y => h y y.2, fun h y hy => h ⟨y, hy⟩⟩)
    · intro φ _ hφ
      rw [ind_neg fun h => hφ (funext fun k => (h k).symm), zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have law_eq (φ : Y × Option (Fin n) → W n) :
      ∏ k, r (ε k) = (∏ k, 2 ^ n * r (ε k)) * law (fun _ => unif univ) φ := by
    rw [law, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    simp only [unif, mem_univ, ite_true]
    simp; field_simp
  calc
    _ = ∑ φ : Y × Option (Fin n) → W n, Pr w (fun σ => ∀ k, σ (ε k) = φ k) * ind (P φ) := by
      rw [Pr]; simp only [expand]
      rw [E_sum]
      refine sum_congr rfl fun φ _ => ?_
      rw [Pr, mul_comm, ← E_mul]; simp only [mul_comm]
    _ ≤ ∑ φ : Y × Option (Fin n) → W n, (∏ k, r (ε k)) * ind (P φ) :=
      sum_le_sum fun φ _ => mul_le_mul_of_nonneg_right (one φ) (ind_nonneg _)
    _ = (∏ k, 2 ^ n * r (ε k)) * Pr (law fun _ => unif univ) P := by
      rw [Pr, E, mul_sum]
      exact sum_congr rfl fun φ _ => by rw [law_eq φ]; ring
    _ ≤ (∏ y : Y, G y) * ∏ y : Y, Pr (star n) (B y) := by
      refine mul_le_mul ?_ (le_of_eq ?_) (Pr_nonneg hu _)
        (prod_nonneg fun y _ => le_trans (prod_nonneg fun o _ => mul_nonneg m0.le (hr _)) (hG y))
      · rw [Fintype.prod_prod_type]
        exact prod_mono (fun y _ => prod_nonneg fun o _ => mul_nonneg m0.le (hr _)) fun y _ => hG y
      · have e1 (φ : Y × Option (Fin n) → W n) :
            ind (P φ) = ∏ y : Y, ind (B y fun o => φ (y, o)) := by
          rw [← ind_forall]; simp [P]
        rw [Pr]; simp only [e1]
        rw [E_prod (fun _ => unif_weight univ_nonempty) univ
          (fun (y : Y) (φ : Y × Option (Fin n) → W n) => ind (B y fun o => φ (y, o)))
          (fun y => {k | k.1 = y})]
        · refine prod_congr rfl fun y _ => ?_
          exact E_emb (fun _ => unif_weight univ_nonempty) (fun o => (y, o))
            (fun a b h => (Prod.mk.inj h).2) fun g => ind (B y g)
        · intro y _ φ φ' h
          have : (fun o => φ (y, o)) = fun o => φ' (y, o) := funext fun o => h (y, o) rfl
          simp only [this]
        · intro y _ z _ hyz
          rw [Set.disjoint_left]
          rintro k (rfl : k.1 = y) (h : k.1 = z)
          exact hyz h
    _ = _ := by
      rw [← prod_mul_distrib]
      exact prod_coe_sort Y fun y => G y * Pr (star n) (B y)

omit [Fintype I] in
/-- Events around well separated words are no more likely than independent rates. -/
theorem compare_rate (Y : Finset (W n)) (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z)
    (hc : (#Y : ℝ) * (n + 1) ≤ e * 2 ^ n) (A : W n → (Option (Fin n) → W n) → Prop)
    (J : W n → Finset I) (V : I → W n) (hV : ∀ σ, 0 < w σ → ∀ y, ∀ u ∈ J y, V u ∈ row R σ y) :
    Pr w (fun σ => ∀ y ∈ Y, A y fun o => σ (ngb y o)) ≤
      ∏ y ∈ Y, rate R (G y) (A y) (J y) V := by
  let B (y : W n) (g : Option (Fin n) → W n) : Prop := A y g ∧ ∀ u ∈ J y, V u ∈ supp R g
  let Y' := {y ∈ Y | G y * Pr (star n) (B y) < 1}
  have hs : Y' ⊆ Y := filter_subset _ _
  have a := compare hw hr hj hG Y' (fun y hy z hz => hY y (hs hy) z (hs hz))
    (le_trans (by gcongr) hc) B
  refine (Pr_mono hw fun σ hσ h y hy => ⟨h y (hs hy), hV σ hσ y⟩).trans (a.trans_eq ?_)
  rw [prod_filter]
  refine prod_congr rfl fun y _ => ?_
  split_ifs with h
  · exact (min_eq_right h.le).symm
  · exact (min_eq_left (not_lt.mp h)).symm

end compare
end SpanningCube
