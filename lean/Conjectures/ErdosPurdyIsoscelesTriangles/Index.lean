import Conjectures.ErdosPurdyIsoscelesTriangles.Radii

/-!
# Near equality at the level of parts

If the volume of the triples of parts admitting an identity is close to its maximum, then almost
all parts lie on `p` circles with a common center and, in odd dimension, on the perpendicular line.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma ApexId.pot_data {X Y Z : Finset E} (h : ApexId X Y Z) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hZ : Z.Nonempty) : Sph Y ∧ Sph Z ∧ padj X Y ∧ padj X Z :=
  ⟨h.sph hX hZ, h.symm.sph hX hY, h.ortho hZ, h.symm.ortho hY⟩

lemma pid_pot {X Y Z : Finset E} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hZ : Z.Nonempty) (h : TripleId X Y Z) : Pot Sph padj (X, Y, Z) := by
  rcases h with h | h | h
  · obtain ⟨h1, h2, h3, h4⟩ := h.pot_data hX hY hZ
    by_cases hs : Sph X
    · exact Or.inl ⟨hs, h1, h2, Or.inl h3⟩
    · exact Or.inr (Or.inl ⟨hs, h1, h2, h3, h4⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := h.pot_data hY hX hZ
    by_cases hs : Sph Y
    · exact Or.inl ⟨h1, hs, h2, Or.inl h3.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hs, h1, h2, h3, h4⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h.pot_data hZ hX hY
    by_cases hs : Sph Z
    · exact Or.inl ⟨h1, h2, hs, Or.inr h3.symm⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hs, h1, h2, h3, h4⟩))

/-- An identity triple of parts of `Q`. -/
def PIdIn (Q : Finset (Finset E)) (t : Finset E × Finset E × Finset E) : Prop :=
  t ∈ Q ×ˢ Q ×ˢ Q ∧ PId t

/-- Chebyshev's inequality for weights. -/
lemma cheb {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {A : Finset ι} {f : ι → ℝ} {m κ : ℝ}
    (hκ : 0 < κ) (h : ∑ i ∈ A, w i * (f i - m) ^ 2 ≤ κ ^ 3) :
    ∑ i ∈ A with ¬ f i ≤ m + κ, w i ≤ κ := by
  have h1 : (∑ i ∈ A with ¬ f i ≤ m + κ, w i) * κ ^ 2 ≤ κ ^ 3 := by
    refine le_trans ?_ h
    rw [sum_mul]
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ A) fun i _ _ =>
        mul_nonneg (hw i) (sq_nonneg _))
    have h2 := (mem_filter.1 hi).2
    push Not at h2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ.le (by linarith) 2) (hw i)
  have h3 : κ ^ 3 = κ * κ ^ 2 := by ring
  rw [h3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

lemma cls_eq (Q : Finset (Finset E)) (P : Submodule ℝ E) :
    {i ∈ {i ∈ Q | Sph i} | dir i = P} = cls Q P := by
  rw [cls, filter_filter]

variable [FiniteDimensional ℝ E] {w : Finset E → ℝ}

/-- The numerical requirements on the error parameter. -/
lemma small_param {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ) (hκp : κ ≤ 1 / (32 * (p : ℝ) ^ 3)) :
    κ ≤ 1 / 32 ∧ (p : ℝ) * κ ≤ 1 / (32 * p) ∧ (p : ℝ) * κ ≤ 1 / 32 ∧
      (p + 2) * (κ ^ 3 / (1 / (4 * (p : ℝ) ^ 2 + 2) * (1 / (4 * (p : ℝ) ^ 2 + 2)))) ≤ κ ∧
      4 * κ ≤ 1 / (4 * (p : ℝ) ^ 2 + 2) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hp3 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by nlinarith [sq_nonneg (p : ℝ)]
  rw [le_div_iff₀ (by positivity)] at hκp
  have h1 : κ * (32 * (p : ℝ) ^ 2) ≤ 1 := by nlinarith
  have h2 : κ * (32 * (p : ℝ)) ≤ 1 := by nlinarith
  refine ⟨by nlinarith, ?_, by nlinarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · have e : (p + 2) * (κ ^ 3 / (1 / (4 * (p : ℝ) ^ 2 + 2) * (1 / (4 * (p : ℝ) ^ 2 + 2)))) =
        κ * ((p + 2) * (κ * (4 * (p : ℝ) ^ 2 + 2)) ^ 2) := by field_simp
    rw [e]
    have h3 : κ * (4 * (p : ℝ) ^ 2 + 2) ≤ 6 * (κ * (p : ℝ) ^ 2) := by nlinarith
    have h4 : (κ * (4 * (p : ℝ) ^ 2 + 2)) ^ 2 ≤ (6 * (κ * (p : ℝ) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (p + 2) * (κ * (4 * (p : ℝ) ^ 2 + 2)) ^ 2 ≤ 1 := by
      have h6 : ((p : ℝ) + 2) ≤ 3 * p := by linarith
      calc _ ≤ 3 * p * (6 * (κ * (p : ℝ) ^ 2)) ^ 2 :=
            mul_le_mul h6 h4 (by positivity) (by positivity)
        _ = 108 * ((κ * (p : ℝ) ^ 3) * (κ * (p : ℝ) ^ 2)) := by ring
        _ ≤ 108 * ((1 / 32) * (1 / 32)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith

lemma index_common {Q : Finset (Finset E)} (h3 : ∀ X ∈ Q, 3 ≤ #X) :
    (∀ X ∈ Q, X.Nonempty) ∧ (∀ i ∈ {i ∈ Q | Sph i}, 2 ≤ Module.finrank ℝ (dir i)) ∧
      (∀ i ∈ Q, dir i ≠ ⊥) ∧ (∀ i ∈ Q, ¬ padj i i) := by
  have h1 : ∀ i ∈ Q, dir i ≠ ⊥ := fun i hi h => by
    have := one_le_finrank_dir (X := i) (by have := h3 i hi; omega)
    rw [h, finrank_bot] at this; omega
  refine ⟨fun X hX => card_pos.1 (by have := h3 X hX; omega), fun i hi =>
    two_le_finrank_dir (h3 i (mem_filter.1 hi).1) (mem_filter.1 hi).2, h1, fun i hi h => ?_⟩
  exact h1 i hi (Submodule.isOrtho_self.1 h)

theorem even_index (hw : ∀ X, 0 ≤ w X) {p : ℕ} (hp : 2 ≤ p) (hE : Module.finrank ℝ E = 2 * p)
    {Q : Finset (Finset E)} (h3 : ∀ X ∈ Q, 3 ≤ #X) (h1 : ∑ X ∈ Q, w X = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκp : κ ≤ 1 / (32 * (p : ℝ) ^ 3)) (hgap : κ ^ 8 / 2 < gapE p)
    (hvol : 1 - 1 / (p : ℝ) ^ 2 - κ ^ 8 / 2 ≤ vol w {t ∈ Q ×ˢ Q ×ˢ Q | PId t}) :
    ∃ (P : Fin p → Submodule ℝ E) (o : E) (ρ : Fin p → ℝ) (Cg : Fin p → Finset (Finset E)),
      IsFrame P ∧ (∀ l, 0 < ρ l) ∧
      (∀ l, Cg l ⊆ Q ∧ 1 / (p : ℝ) - (4 * p + 2) * κ ≤ ∑ X ∈ Cg l, w X ∧
        ∀ X ∈ Cg l, ∀ x ∈ X, x - o ∈ P l ∧ ‖x - o‖ = ρ l) ∧
      ∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k := by
  obtain ⟨hne, h2, hbot, hirr⟩ := index_common h3
  obtain ⟨s1, s2, s3, s4, s5⟩ := small_param (by omega) hκ hκp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hId : ∀ t : Finset E × Finset E × Finset E, PIdIn Q t → Pot Sph padj t := by
    rintro ⟨X, Y, Z⟩ ⟨ht, hid⟩
    obtain ⟨hX, hYZ⟩ := mem_product.1 ht
    obtain ⟨hY, hZ⟩ := mem_product.1 hYZ
    exact pid_pot (hne _ hX) (hne _ hY) (hne _ hZ) hid
  have hvol' : 1 - 1 / (p : ℝ) ^ 2 - κ ^ 8 / 2 ≤
      vol w {t ∈ Q ×ˢ Q ×ˢ Q | PIdIn Q t} := by
    refine hvol.trans (vol_mono hw fun t ht => ?_)
    obtain ⟨a, b⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨a, a, b⟩
  obtain ⟨c1, c2, c3⟩ := even_core hw (adj := padj) (fun i j h => h.symm) hp h1
    (fun i hi _ => hirr i hi)
    (fun K hK hcl => card_clique_le (D := (⊤ : Submodule ℝ E)) (by rw [finrank_top, hE]; omega)
      (fun i hi => h2 i (hK hi)) (fun _ _ => le_top) hcl)
    (fun j hj hjs K hK hcl => card_clique_le (D := (dir j)ᗮ) (by
        have e := Submodule.finrank_add_finrank_orthogonal (dir j)
        have := one_le_finrank_dir (X := j) (by have := h3 j hj; omega)
        omega)
      (fun i hi => h2 i (filter_subset _ _ (hK hi)))
      (fun i hi => (Submodule.isOrtho_iff_le.1 (Submodule.IsOrtho.symm (mem_filter.1 (hK hi)).2))) hcl)
    hId hgap hvol'
  have hst := sum_filter_add_sum_filter_not Q Sph w
  rw [h1] at hst
  have ht0 : 0 ≤ ∑ i ∈ Q with ¬ Sph i, w i := sum_nonneg fun i _ => hw i
  set t := ∑ i ∈ Q with ¬ Sph i, w i
  set A := {i ∈ Q | Sph i} with hA
  set a := ∑ i ∈ A, w i with ha
  have hκ1 : κ ≤ 1 := by linarith
  have ht : t ≤ κ ^ 4 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc t ^ 2 ≤ 2 * (κ ^ 8 / 2) := c1
      _ = (κ ^ 4) ^ 2 := by ring
  have hk4 : κ ^ 4 ≤ κ ^ 3 / 32 := by
    have : 0 < κ ^ 3 := by positivity
    calc κ ^ 4 = κ ^ 3 * κ := by ring
      _ ≤ κ ^ 3 * (1 / 32) := mul_le_mul_of_nonneg_left s1 this.le
      _ = _ := by ring
  have hk3 : κ ^ 3 ≤ κ := by
    calc κ ^ 3 = κ ^ 2 * κ := by ring
      _ ≤ 1 * κ := mul_le_mul_of_nonneg_right (pow_le_one₀ hκ.le hκ1) hκ.le
      _ = κ := one_mul _
  have hk8 : κ ^ 8 ≤ κ ^ 4 := pow_le_pow_of_le_one hκ.le hκ1 (by norm_num)
  have hh : κ ^ 8 / 2 + 3 * t ≤ κ ^ 3 := by
    have : 0 < κ ^ 3 := by positivity
    linarith
  have hak : 1 - κ ≤ a := by linarith
  have hchb := cheb hw hκ (c2.trans hh)
  have hap : 1 / (p : ℝ) - κ ≤ a / p := by
    rw [le_div_iff₀ (by linarith), sub_mul, one_div, inv_mul_cancel₀ (by linarith)]
    nlinarith
  have hpinv : 1 / (32 * (p : ℝ)) = (1 / p) / 32 := by field_simp
  rw [hpinv] at s2
  have hpk : κ ≤ (1 / (p : ℝ)) / 64 := by nlinarith
  obtain ⟨P, hP, -, hcl⟩ := exists_planes hw (by omega : 0 < p) (U := dir)
    (D := (⊤ : Submodule ℝ E)) (by rw [finrank_top, hE]) (A := A)
    (G := {i ∈ A | nonw w padj A i ≤ a / p + κ}) (filter_subset _ _) h2 hκ.le
    (fun _ _ => le_top) (fun i hi => (mem_filter.1 hi).2)
    (by
      refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) hchb
      ext i; simp only [mem_sdiff, mem_filter]; tauto)
    (by linarith)
  simp_rw [hA, cls_eq] at hcl
  have hpp : (0 : ℝ) < p := by linarith
  have hc0 : 1 / (4 * (p : ℝ) ^ 2 + 2) ≤ (1 / p) / 4 := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hcl' : ∀ l, 1 / (4 * (p : ℝ) ^ 2 + 2) ≤ ∑ i ∈ cls Q (P l), w i := fun l => by
    refine le_trans ?_ (hcl l)
    change _ ≤ a / p - 4 * p * κ
    linarith
  obtain ⟨o, ρ, Cg, r1, r2, r3⟩ := even_recover hw (Q := Q) (h := κ ^ 3)
    (fun F hF => (c3 F fun t ht => ⟨(hF t ht).1, (hF t ht).2.1, fun h => (hF t ht).2.2 h.2⟩).trans hh)
    hne hp hE hP (c := 1 / (4 * (p : ℝ) ^ 2 + 2)) (by positivity) (by positivity) hcl' rfl
    (by linarith) (pow_lt_pow_left₀ (by linarith) hκ.le (by norm_num))
  refine ⟨P, o, ρ, Cg, hP, r1, fun l => ⟨(r2 l).1.trans (filter_subset _ _), ?_, (r2 l).2.2⟩, r3⟩
  have e1 := sum_sdiff (f := w) (r2 l).1
  have e2 := (r2 l).2.1
  have e3 := hcl l
  change a / p - 4 * p * κ ≤ _ at e3
  linarith

lemma alpha_bounds {p : ℕ} (hp : 0 < p) : 2 / 3 ≤ alpha p ∧ alpha p ≤ 1 ∧
    1 - alpha p = 2 * (1 / (4 * (p : ℝ) ^ 2 + 2)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold alpha
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · rw [div_le_one (by positivity)]; linarith
  · field_simp; ring

set_option maxHeartbeats 800000 in
-- one long chain of explicit numerical estimates
theorem odd_index (hw : ∀ X, 0 ≤ w X) {p : ℕ} (hp : 0 < p)
    (hE : Module.finrank ℝ E = 2 * p + 1)
    {Q : Finset (Finset E)} (h3 : ∀ X ∈ Q, 3 ≤ #X) (h1 : ∑ X ∈ Q, w X = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκp : κ ≤ 1 / (32 * (p : ℝ) ^ 3))
    (hvol : alpha p ^ 2 - κ ^ 3 ≤ vol w {t ∈ Q ×ˢ Q ×ˢ Q | PId t}) :
    ∃ (P : Fin p → Submodule ℝ E) (W : Submodule ℝ E) (o : E) (ρ : ℝ)
      (Cg : Fin p → Finset (Finset E)) (Lg : Finset (Finset E)),
      IsFrame P ∧ Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧
      (∀ l, Cg l ⊆ Q ∧ alpha p / p - (8 * p + 2) * κ ≤ ∑ X ∈ Cg l, w X ∧
        ∀ X ∈ Cg l, ∀ x ∈ X, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∧
      Lg ⊆ Q ∧ 1 - alpha p - 3 * κ ≤ ∑ X ∈ Lg, w X ∧ ∀ X ∈ Lg, ∀ x ∈ X, x - o ∈ W := by
  obtain ⟨hne, h2, hbot, hirr⟩ := index_common h3
  obtain ⟨s1, s2, s3, s4, s5⟩ := small_param hp hκ hκp
  obtain ⟨al1, al2, al3⟩ := alpha_bounds hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hId : ∀ t : Finset E × Finset E × Finset E, PIdIn Q t → Pot Sph padj t := by
    rintro ⟨X, Y, Z⟩ ⟨ht, hid⟩
    obtain ⟨hX, hYZ⟩ := mem_product.1 ht
    obtain ⟨hY, hZ⟩ := mem_product.1 hYZ
    exact pid_pot (hne _ hX) (hne _ hY) (hne _ hZ) hid
  have hvol' : alpha p ^ 2 - κ ^ 3 ≤
      vol w {t ∈ Q ×ˢ Q ×ˢ Q | PIdIn Q t} := by
    refine hvol.trans (vol_mono hw fun t ht => ?_)
    obtain ⟨a, b⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨a, a, b⟩
  obtain ⟨c1, c2, c4, c3⟩ := odd_core hw (adj := padj) (fun i j h => h.symm) hp h1
    (fun i hi _ => hirr i hi)
    (fun K hK hcl => card_clique_le (D := (⊤ : Submodule ℝ E)) (by rw [finrank_top, hE])
      (fun i hi => h2 i (hK hi)) (fun _ _ => le_top) hcl)
    hId hvol'
  have hst := sum_filter_add_sum_filter_not Q Sph w
  rw [h1] at hst
  set N := {i ∈ Q | ¬ Sph i} with hN
  set t := ∑ i ∈ N, w i with ht
  set A := {i ∈ Q | Sph i} with hA
  set a := ∑ i ∈ A, w i with ha
  have hκ1 : κ ≤ 1 := by linarith
  have hk32 : κ ^ 3 ≤ κ ^ 2 / 32 := by
    have : 0 < κ ^ 2 := by positivity
    calc κ ^ 3 = κ ^ 2 * κ := by ring
      _ ≤ κ ^ 2 * (1 / 32) := mul_le_mul_of_nonneg_left s1 this.le
      _ = _ := by ring
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hak : |a - alpha p| ≤ κ := abs_le_of_sq_le_sq (by linarith) hκ.le
  obtain ⟨hak1, hak2⟩ := abs_le.1 hak
  have hahalf : 1 / 2 ≤ a := by linarith
  have htk : 1 - alpha p - κ ≤ t := by linarith
  have htp : 2 * κ ≤ t := by linarith
  -- defects of the nonspherical parts
  have hdef : ∑ j ∈ N, w j * (a ^ 2 - nbw w padj A j ^ 2) ≤ κ ^ 3 / 3 := by
    have : ∑ j ∈ N, w j * (a ^ 2 - nbw w padj A j ^ 2) =
        a ^ 2 * t - ∑ j ∈ N, w j * nbw w padj A j ^ 2 := by
      rw [ht, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [this]; linarith
  have hnb : ∀ j, nbw w padj A j + nonw w padj A j = a := fun j => nbw_add_nonw A j
  have hnb0 : ∀ j, 0 ≤ nbw w padj A j := fun j => nbw_nonneg hw A j
  have hnn0 : ∀ j, 0 ≤ nonw w padj A j := fun j => nonw_nonneg hw A j
  have hdef0 : ∀ j, a * nonw w padj A j ≤ a ^ 2 - nbw w padj A j ^ 2 := fun j => by
    have h4 := hnb j
    have h5 := mul_nonneg (hnn0 j) (hnb0 j)
    have h6 : a ^ 2 - nbw w padj A j ^ 2 = nonw w padj A j * (a + nbw w padj A j) := by
      rw [← h4]; ring
    rw [h6]; linarith
  obtain ⟨j0, hj0, hj0q⟩ : ∃ j ∈ N, nonw w padj A j ≤ κ := by
    by_contra hno
    push Not at hno
    have h4 : ∑ j ∈ N, w j * (a * κ) ≤ ∑ j ∈ N, w j * (a ^ 2 - nbw w padj A j ^ 2) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (le_trans
        (mul_le_mul_of_nonneg_left (hno j hj).le (by linarith)) (hdef0 j)) (hw j)
    rw [← sum_mul, ← ht] at h4
    have h5 : 2 * κ * (1 / 2 * κ) ≤ t * (a * κ) :=
      mul_le_mul htp (mul_le_mul_of_nonneg_right hahalf hκ.le) (by positivity) (by linarith)
    linarith
  set W := dir j0 with hW
  have hj0Q : j0 ∈ Q := (mem_filter.1 hj0).1
  have hW1 : 1 ≤ Module.finrank ℝ W := one_le_finrank_dir (by have := h3 j0 hj0Q; omega)
  have hWe := Submodule.finrank_add_finrank_orthogonal W
  have hchb := cheb hw hκ (c2.trans le_rfl)
  have hap : 1 / 2 * (1 / (p : ℝ)) ≤ a / p := by
    rw [div_eq_mul_one_div a]; exact mul_le_mul_of_nonneg_right hahalf (by positivity)
  have hpinv : 1 / (32 * (p : ℝ)) = (1 / p) / 32 := by field_simp
  rw [hpinv] at s2
  have hpk : κ ≤ (1 / (p : ℝ)) / 32 := by nlinarith
  obtain ⟨P, hP, hPW, hcl⟩ := exists_planes hw hp (U := dir)
    (D := Wᗮ) (by omega) (A := A)
    (G := {i ∈ A | nonw w padj A i ≤ a / p + κ ∧ padj j0 i}) (filter_subset _ _) h2
    (κ := 2 * κ) (by linarith)
    (fun i hi => Submodule.isOrtho_iff_le.1 (Submodule.IsOrtho.symm (mem_filter.1 hi).2.2))
    (fun i hi => (mem_filter.1 hi).2.1.trans (by linarith))
    (by
      have h4 : A \ {i ∈ A | nonw w padj A i ≤ a / p + κ ∧ padj j0 i} ⊆
          {i ∈ A | ¬ nonw w padj A i ≤ a / p + κ} ∪ {i ∈ A | ¬ padj j0 i} := by
        intro i hi
        obtain ⟨h5, h6⟩ := mem_sdiff.1 hi
        by_cases h7 : nonw w padj A i ≤ a / p + κ
        · exact mem_union_right _ (mem_filter.2 ⟨h5, fun h8 => h6 (mem_filter.2 ⟨h5, h7, h8⟩)⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨h5, h7⟩)
      have h5 := sum_le_sum_of_subset_of_nonneg (f := w) h4 fun _ _ _ => hw _
      have h6 := sum_union_inter (s₁ := {i ∈ A | ¬ nonw w padj A i ≤ a / p + κ})
        (s₂ := {i ∈ A | ¬ padj j0 i}) (f := w)
      have h7 : 0 ≤ ∑ i ∈ {i ∈ A | ¬ nonw w padj A i ≤ a / p + κ} ∩ {i ∈ A | ¬ padj j0 i}, w i :=
        sum_nonneg fun _ _ => hw _
      have h8 : ∑ i ∈ A with ¬ padj j0 i, w i ≤ κ := hj0q
      linarith)
    (by change _ < a / p; linarith)
  simp_rw [hA, cls_eq] at hcl
  have hcl : ∀ l, a / p - 8 * p * κ ≤ ∑ i ∈ cls Q (P l), w i := fun l => by
    refine le_trans (le_of_eq ?_) (hcl l)
    change _ = a / p - 4 * p * (2 * κ)
    ring
  have hPW' : ∀ l, P l ⟂ W := fun l => Submodule.isOrtho_iff_le.2 (hPW l)
  have hWfin : Module.finrank ℝ W = 1 := by
    have e1 := sum_finrank_le P univ Wᗮ (fun i _ j _ => hP.ortho i j) (fun i _ => hPW i)
    have e2 : ∑ i, Module.finrank ℝ (P i) = 2 * p := by simp [hP.two, mul_comm]
    omega
  have hpp : (0 : ℝ) < p := by linarith
  have hc0 : 1 / (4 * (p : ℝ) ^ 2 + 2) ≤ (1 / p) / 4 := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hcl' : ∀ l, 1 / (4 * (p : ℝ) ^ 2 + 2) ≤ ∑ i ∈ cls Q (P l), w i := fun l => by
    refine le_trans ?_ (hcl l)
    linarith
  -- the line class
  have hL : t - κ ≤ ∑ i ∈ lcls Q W, w i := by
    have hLN : lcls Q W ⊆ N := fun i hi => by
      have := mem_filter.1 hi
      exact mem_filter.2 ⟨this.1, this.2.1⟩
    have h4 := sum_sdiff (f := w) hLN
    have h5 : ∀ j ∈ N \ lcls Q W, κ ^ 2 ≤ a ^ 2 - nbw w padj A j ^ 2 := by
      intro j hj
      obtain ⟨hjN, hjL⟩ := mem_sdiff.1 hj
      obtain ⟨hjQ, hjs⟩ := mem_filter.1 hjN
      have h6 : ∃ l, ¬ dir j ⟂ P l := by
        by_contra hall
        push Not at hall
        have h7 := hP.le_line hE hWfin hPW' hall
        refine hjL (mem_filter.2 ⟨hjQ, hjs, Submodule.eq_of_le_of_finrank_le h7 ?_⟩)
        rw [hWfin]
        exact one_le_finrank_dir (by have := h3 j hjQ; omega)
      obtain ⟨l, hl⟩ := h6
      have h7 : 1 / (4 * (p : ℝ) ^ 2 + 2) ≤ nonw w padj A j := by
        refine (hcl' l).trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => hw _)
        obtain ⟨h8, h9, h10⟩ := mem_filter.1 hi
        refine mem_filter.2 ⟨mem_filter.2 ⟨h8, h9⟩, ?_⟩
        unfold padj; rw [h10]; exact hl
      refine le_trans ?_ (hdef0 j)
      calc κ ^ 2 = κ * κ := sq κ
        _ ≤ 1 * κ := mul_le_mul_of_nonneg_right hκ1 hκ.le
        _ ≤ 1 / 2 * (4 * κ) := by linarith
        _ ≤ _ := mul_le_mul hahalf (s5.trans h7) (by positivity) (by linarith)
    have h6 : (∑ j ∈ N \ lcls Q W, w j) * κ ^ 2 ≤ κ ^ 3 / 3 := by
      refine le_trans ?_ hdef
      rw [sum_mul]
      refine le_trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h5 j hj) (hw j))
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun j _ _ => mul_nonneg (hw j)
          (le_trans (mul_nonneg (by linarith) (hnn0 j)) (hdef0 j)))
    have h7 : ∑ j ∈ N \ lcls Q W, w j ≤ κ := by
      refine le_of_mul_le_mul_right (h6.trans ?_) hκ2
      have : κ * κ ^ 2 = κ ^ 3 := by ring
      have : 0 < κ ^ 3 := by positivity
      linarith
    linarith
  have hc : 1 / (4 * (p : ℝ) ^ 2 + 2) ≤ ∑ i ∈ lcls Q W, w i := by linarith
  obtain ⟨o, ρ, Cg, Lg, r1, r2, r3, r4, r5⟩ := odd_recover hw (Q := Q) (h := κ ^ 3)
    (fun F hF => c3 F fun t ht => ⟨(hF t ht).1, (hF t ht).2.1, fun h => (hF t ht).2.2 h.2⟩)
    hne hp hE hP hWfin hPW' (c := 1 / (4 * (p : ℝ) ^ 2 + 2)) (by positivity) (by positivity)
    hcl' hc rfl (by linarith)
  refine ⟨P, W, o, ρ, Cg, Lg, hP, hWfin, hPW', r1, fun l =>
    ⟨(r2 l).1.trans (filter_subset _ _), ?_, (r2 l).2.2⟩, r3.trans (filter_subset _ _), ?_, r5⟩
  · have e1 := sum_sdiff (f := w) (r2 l).1
    have e2 := (r2 l).2.1
    have e3 := hcl l
    have e4 : alpha p / p - κ ≤ a / p := by
      rw [sub_le_iff_le_add, div_add' _ _ _ hpp.ne']
      exact div_le_div_of_nonneg_right (by nlinarith) hpp.le
    linarith
  · have e1 := sum_sdiff (f := w) r3
    linarith

end ErdosPurdyIsoscelesTriangles
