import Conjectures.ErdosPurdyTriangleShapes.Good

/-!
# Orthogonal planes and their common center
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_eq_of_dist (z o y y' : E) : 2 * ⟪z - o, y - y'⟫ =
    (‖z - y'‖ ^ 2 - ‖o - y'‖ ^ 2) - (‖z - y‖ ^ 2 - ‖o - y‖ ^ 2) := by
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right]; ring

lemma Se.mem_ortho {z o : E} {Y : Finset E} (h : Se z Y) (h' : Se o Y) : z - o ∈ (dir Y)ᗮ := by
  have h3 : dir Y ≤ (ℝ ∙ (z - o))ᗮ := by
    rw [dir, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, hy, y', hy', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪z - o, y - y'⟫ = 0
    have e1 := dist_eq_iff_sq.1 (h y hy y' hy')
    have e2 := dist_eq_iff_sq.1 (h' y hy y' hy')
    have := inner_eq_of_dist z o y y'
    linarith
  rw [Submodule.mem_orthogonal]
  intro u hu
  exact (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (h3 hu)

lemma Se.of_ortho {z o : E} {Y : Finset E} (h' : Se o Y) (h : z - o ∈ (dir Y)ᗮ) : Se z Y := by
  intro y hy y' hy'
  have e2 := dist_eq_iff_sq.1 (h' y hy y' hy')
  have := inner_eq_of_dist z o y y'
  rw [real_inner_comm, (Submodule.mem_orthogonal _ _).1 h _ (sub_mem_dir hy hy')] at this
  rw [dist_eq_iff_sq]; linarith

lemma Se.sph {x : E} {Y : Finset E} (h : Se x Y) : Sph Y := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · exact ⟨0, 0, by simp⟩
  · exact ⟨x, dist x y0, fun y hy => by rw [dist_comm]; exact h y hy y0 hy0⟩

lemma ortho_of_se {X Y : Finset E} (h : ∀ x ∈ X, Se x Y) : dir X ⟂ dir Y :=
  dir_isOrtho_of fun x hx x' hx' y hy y' hy' =>
    inner_diff_eq_zero (h x hx y hy y' hy') (h x' hx' y hy y' hy')

lemma CD.se {x : E} {Y : Finset E} (h : CD {x} Y) : Se x Y := fun y hy y' hy' =>
  h x (mem_singleton_self x) x (mem_singleton_self x) y hy y' hy'

variable [FiniteDimensional ℝ E] {τ : Target} {S : Finset E} {Q : Finset (Finset E)} {D κ : ℝ}

/-- The average number of triangles per point, in units of `n²`. -/
noncomputable def dens (r : ℕ) : ℝ := ((r : ℝ) - 1) * ((r : ℝ) - 2) / (r : ℝ) ^ 2

namespace Good

lemma nonempty (h : Good τ S Q D κ) {X : Finset E} (hX : X ∈ Q) : X.Nonempty :=
  card_pos.1 (by have := h.three X hX; omega)

lemma ne_bot (h : Good τ S Q D κ) {X : Finset E} (hX : X ∈ Q) : dir X ≠ ⊥ := fun h0 => by
  have := one_le_finrank_dir (X := X) (by have := h.three X hX; omega)
  rw [h0, finrank_bot] at this; omega

lemma tot_le (h : Good τ S Q D κ) : ∑ X ∈ Q, wt S X ≤ 1 := by
  unfold wt
  rw [← sum_div]
  exact div_le_one_of_le₀ (sum_parts_le h.sub h.disj) (Nat.cast_nonneg _)

/-- A point of the part `X` seeing parts perpendicular to `X` of almost maximal weight. -/
lemma exists_point {r : ℕ} (hr : 3 ≤ r)
    (hE : Module.finrank ℝ E = 2 * r) (h : Good τ S Q (dens r) κ) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 18) {X : Finset E} (hX : X ∈ Q) :
    ∃ x ∈ X, 1 - 1 / (r : ℝ) - 6 * κ ≤ ∑ Y ∈ Q with Se x Y ∧ dir X ⟂ dir Y, wt S Y := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hw := wt_nonneg S
  -- choose the point
  obtain ⟨x, hx, hbad⟩ : ∃ x ∈ X, ∑ Y ∈ Q with Se x Y ∧ ¬ dir X ⟂ dir Y, wt S Y ≤ κ := by
    refine exists_le_of_sum_le (h.nonempty hX) ?_
    rw [sum_const, nsmul_eq_mul]
    have h1 : ∀ x ∈ X, ∑ Y ∈ Q with Se x Y ∧ ¬ dir X ⟂ dir Y, wt S Y =
        ∑ Y ∈ Q, if Se x Y ∧ ¬ dir X ⟂ dir Y then wt S Y else 0 := fun x _ => sum_filter _ _
    rw [sum_congr rfl h1, sum_comm]
    calc _ ≤ ∑ Y ∈ Q, κ * #X * wt S Y := by
          refine sum_le_sum fun Y hY => ?_
          by_cases ho : dir X ⟂ dir Y
          · simp only [ho, not_true_eq_false, and_false, ite_false, sum_const_zero]
            have := hw Y; positivity
          · simp only [ho, not_false_eq_true, and_true]
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              ((h.see X hX Y hY).resolve_left fun h2 => ho (ortho_of_se h2)) (hw Y)
      _ ≤ _ := by
          rw [← mul_sum]
          have := mul_le_mul_of_nonneg_left h.tot_le (by positivity : 0 ≤ κ * (#X : ℝ))
          linarith
  refine ⟨x, hx, ?_⟩
  set N := {Y ∈ Q | Se x Y ∧ dir X ⟂ dir Y} with hN
  set B := {Y ∈ Q | Se x Y ∧ ¬ dir X ⟂ dir Y} with hB
  set u := ∑ Y ∈ N, wt S Y with hu
  have hNQ : N ⊆ Q := filter_subset _ _
  have hu0 : 0 ≤ u := sum_nonneg fun Y _ => hw Y
  have hu1 : u ≤ 1 := (sum_le_sum_of_subset_of_nonneg hNQ fun Y _ _ => hw Y).trans h.tot_le
  -- Motzkin–Straus among the perpendicular parts
  have hms := motzkin_straus (w := wt S) hw (adj := fun Y Z : Finset E => dir Y ⟂ dir Z)
    (fun _ _ h => h.symm) (r - 1) N (fun Y hY ho =>
      h.ne_bot (hNQ hY) (Submodule.isOrtho_self.1 ho)) (fun K hK hcl => by
        refine card_clique_le (D := (dir X)ᗮ) ?_ (fun Y hY => ?_) (fun Y hY => ?_) hcl
        · have e := Submodule.finrank_add_finrank_orthogonal (dir X)
          have := one_le_finrank_dir (X := X) (by have := h.three X hX; omega)
          omega
        · obtain ⟨h1, h2, _⟩ := mem_filter.1 (hK hY)
          exact two_le_finrank_dir (h.three Y h1) h2.sph
        · exact Submodule.isOrtho_iff_le.1 (Submodule.IsOrtho.symm (mem_filter.1 (hK hY)).2.2))
  have hsplit : ∑ p ∈ N ×ˢ N with dir p.1 ⟂ dir p.2, wt S p.1 * wt S p.2 +
      ∑ Y ∈ N, wt S Y * nonw (wt S) (fun Y Z : Finset E => dir Y ⟂ dir Z) N Y = u ^ 2 := by
    have e1 : ∑ p ∈ N ×ˢ N with dir p.1 ⟂ dir p.2, wt S p.1 * wt S p.2 =
        ∑ Y ∈ N, wt S Y * nbw (wt S) (fun Y Z : Finset E => dir Y ⟂ dir Z) N Y := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun Y _ => ?_
      unfold nbw
      rw [mul_sum]
      exact (sum_filter _ _).symm
    rw [e1, ← sum_add_distrib, sq, hu, sum_mul]
    exact sum_congr rfl fun Y _ => by rw [← mul_add, nbw_add_nonw]
  have hvis := h.vis x (h.sub X hX hx)
  have hle : ∑ p ∈ Q ×ˢ Q with τ.TId {x} p.1 p.2, wt S p.1 * wt S p.2 ≤
      ∑ p ∈ N ×ˢ N with dir p.1 ⟂ dir p.2, wt S p.1 * wt S p.2 + (κ + κ) := by
    have hsub : {p ∈ Q ×ˢ Q | τ.TId {x} p.1 p.2} ⊆
        {p ∈ N ×ˢ N | dir p.1 ⟂ dir p.2} ∪ (B ×ˢ Q ∪ Q ×ˢ B) := by
      rintro ⟨Y, Z⟩ hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨hY, hZ⟩ := mem_product.1 hp1
      obtain ⟨c1, c2, c3⟩ := hp2.cd (singleton_nonempty x) (h.nonempty hY) (h.nonempty hZ)
      simp only [hN, hB, mem_union, mem_filter, mem_product, hY, hZ, c1.se, c2.se, c3.ortho,
        true_and, and_true]
      tauto
    have hnn : ∀ p : Finset E × Finset E, 0 ≤ wt S p.1 * wt S p.2 := fun p =>
      mul_nonneg (hw _) (hw _)
    have hun : ∀ F G : Finset (Finset E × Finset E), ∑ p ∈ F ∪ G, wt S p.1 * wt S p.2 ≤
        ∑ p ∈ F, wt S p.1 * wt S p.2 + ∑ p ∈ G, wt S p.1 * wt S p.2 := fun F G => by
      have := sum_union_inter (s₁ := F) (s₂ := G) (f := fun p => wt S p.1 * wt S p.2)
      have : 0 ≤ ∑ p ∈ F ∩ G, wt S p.1 * wt S p.2 := sum_nonneg fun p _ => hnn p
      linarith
    refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hnn p).trans
      ((hun _ _).trans (add_le_add_right ((hun _ _).trans (add_le_add ?_ ?_)) _))
    · rw [sum_product, ← sum_mul_sum]
      exact (mul_le_of_le_one_right (sum_nonneg fun Y _ => hw Y) h.tot_le).trans hbad
    · rw [sum_product, ← sum_mul_sum]
      exact (mul_le_of_le_one_left (sum_nonneg fun Y _ => hw Y) h.tot_le).trans hbad
  set M := ∑ Y ∈ N, wt S Y * nonw (wt S) (fun Y Z : Finset E => dir Y ⟂ dir Z) N Y
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hr1] at hms
  have hD : dens r * (r : ℝ) ^ 2 = ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
    unfold dens; field_simp
  set A : ℝ := 1 - 1 / (r : ℝ) with hA
  have hAr : A * r = r - 1 := by rw [hA]; field_simp
  have hA2 : 2 / 3 ≤ A := by
    have : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr'
    rw [hA]; linarith
  have key : A ^ 2 - 6 * κ ≤ u ^ 2 := by
    have h1 : dens r - 3 * κ ≤ u ^ 2 - M := by linarith
    have h2 : (dens r - 3 * κ) * (r - 1) ≤ u ^ 2 * (r - 2) := by nlinarith
    have h3 : dens r * (r - 1) = A ^ 2 * (r - 2) := by
      have h4 : dens r * (r - 1) * (r : ℝ) ^ 2 = A ^ 2 * (r - 2) * (r : ℝ) ^ 2 := by
        calc _ = (dens r * (r : ℝ) ^ 2) * (r - 1) := by ring
          _ = (A * r) ^ 2 * (r - 2) := by rw [hD, hAr]; ring
          _ = _ := by ring
      exact mul_right_cancel₀ (by positivity) h4
    have h5 : (A ^ 2 - 6 * κ) * (r - 2) ≤ u ^ 2 * (r - 2) := by nlinarith
    exact le_of_mul_le_mul_right h5 (by linarith)
  by_contra hlt
  push Not at hlt
  have h6 : 0 ≤ A - 6 * κ := by linarith
  nlinarith

/-- The parts with direction `P` whose points are equidistant from `o`. -/
noncomputable def gcls (Q : Finset (Finset E)) (P : Submodule ℝ E) (o : E) : Finset (Finset E) :=
  {Y ∈ Q | dir Y = P ∧ Se o Y}

lemma exists_planes' {r : ℕ} (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r)
    (h : Good τ S Q (dens r) κ) (hκ0 : 0 < κ) (hκ : (r : ℝ) ^ 3 * κ ≤ 1 / 1000) :
    ∃ P : Fin r → Submodule ℝ E, IsFrame P ∧ ∀ l, ∃ x ∈ S, ∀ m, m ≠ l →
      1 / (r : ℝ) - 62 * r * κ ≤ ∑ Y ∈ gcls Q (P m) x, wt S Y := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hw := wt_nonneg S
  have b1 : (r : ℝ) * κ ≤ 1 / 1000 := by
    have : (r : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith [sq_nonneg (r : ℝ)]
    nlinarith
  have b0 : κ ≤ 1 / 3000 := by nlinarith
  have hri : 0 < 1 / (r : ℝ) := by positivity
  have hri' : 1 / (r : ℝ) * r = 1 := by field_simp
  have b2 : (r : ℝ) * ((r : ℝ) * κ) ≤ 1 / 1000 * (1 / r) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have hpt := fun X hX => exists_point hr hE h hκ0.le (by linarith) (X := X) hX
  set A := {Y ∈ Q | Sph Y} with hA
  set a := ∑ Y ∈ A, wt S Y with ha
  have ha1 : a ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Y _ _ => hw Y).trans h.tot_le
  have hNA : ∀ x X, ({Y ∈ Q | Se x Y ∧ dir X ⟂ dir Y}) ⊆ {Y ∈ A | dir X ⟂ dir Y} := by
    intro x X Y hY
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hY
    exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h2.sph⟩, h3⟩
  have hQne : Q.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := h.tot
    rw [sum_empty] at this; linarith
  have hr3 : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr'
  have hnb : ∀ X ∈ Q, 1 - 1 / (r : ℝ) - 6 * κ ≤
      nbw (wt S) (fun Y Z : Finset E => dir Y ⟂ dir Z) A X := fun X hX => by
    obtain ⟨x, _, hx⟩ := hpt X hX
    exact hx.trans (sum_le_sum_of_subset_of_nonneg (hNA x X) fun Y _ _ => hw Y)
  have ha2 : 1 / 2 ≤ a := by
    obtain ⟨X, hX⟩ := hQne
    have h1 := hnb X hX
    have h2 := nbw_add_nonw (w := wt S) (adj := fun Y Z : Finset E => dir Y ⟂ dir Z) A X
    have h3 := nonw_nonneg (w := wt S) hw (adj := fun Y Z : Finset E => dir Y ⟂ dir Z) A X
    linarith
  have har : a / r = a * (1 / r) := div_eq_mul_one_div _ _
  obtain ⟨P, hP, -, hcl⟩ := exists_planes (w := wt S) hw (by omega : 0 < r) (U := dir)
    (D := (⊤ : Submodule ℝ E)) (by rw [finrank_top, hE]) (A := A) (G := A) Subset.rfl
    (fun Y hY => two_le_finrank_dir (h.three Y (mem_filter.1 hY).1) (mem_filter.1 hY).2)
    (κ := 6 * κ) (by positivity) (fun _ _ => le_top) (fun Y hY => by
      have h1 := hnb Y (mem_filter.1 hY).1
      have h2 := nbw_add_nonw (w := wt S) (adj := fun Y Z : Finset E => dir Y ⟂ dir Z) A Y
      change nonw (wt S) (fun Y Z : Finset E => dir Y ⟂ dir Z) A Y ≤ a / r + 6 * κ
      rw [har]
      nlinarith) (by rw [sdiff_self, bot_eq_empty, sum_empty]; positivity) (by
      change _ < a / r
      rw [har]; nlinarith)
  have hcl' : ∀ l, a * (1 / r) - 24 * (r * κ) ≤ ∑ Y ∈ A with dir Y = P l, wt S Y := fun l => by
    have h1 := hcl l
    change a / r - 4 * r * (6 * κ) ≤ _ at h1
    rw [har] at h1; linarith
  -- disjoint weights
  have hdis : ∀ X ∈ Q, ∀ l, dir X = P l → ∀ x,
      ∑ Y ∈ Q with Se x Y ∧ dir X ⟂ dir Y, wt S Y + ∑ Y ∈ A with dir Y = P l, wt S Y ≤ a := by
    intro X hX l hl x
    rw [← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg (union_subset ((hNA x X).trans (filter_subset _ _))
        (filter_subset _ _)) fun Y _ _ => hw Y
    · rw [Finset.disjoint_left]
      intro Y hY hY'
      have h1 := (mem_filter.1 hY).2.2
      rw [hl, ← (mem_filter.1 hY').2, Submodule.isOrtho_self] at h1
      exact h.ne_bot (mem_filter.1 hY).1 h1
  have hclne : ∀ l, ∃ X ∈ A, dir X = P l := fun l => by
    have h1 := hcl' l
    by_contra hno
    push Not at hno
    rw [filter_eq_empty_iff.2 fun X hX => hno X hX, sum_empty] at h1
    nlinarith
  have ha3 : 1 - 39 * (r * κ) ≤ a := by
    obtain ⟨X, hXA, hXl⟩ := hclne ⟨0, by omega⟩
    have hX := (mem_filter.1 hXA).1
    obtain ⟨x, _, hx⟩ := hpt X hX
    have h1 := hdis X hX _ hXl x
    have h2 := hcl' ⟨0, by omega⟩
    have h3 : 1 - 1 / (r : ℝ) - 6 * κ + (a * (1 / r) - 24 * (r * κ)) ≤ a := by linarith
    have h4 : (1 - a) * (1 - 1 / r) ≤ 26 * (r * κ) := by nlinarith
    nlinarith
  refine ⟨P, hP, fun l => ?_⟩
  obtain ⟨X, hXA, hXl⟩ := hclne l
  have hX := (mem_filter.1 hXA).1
  obtain ⟨x, hxX, hx⟩ := hpt X hX
  refine ⟨x, h.sub X hX hxX, fun m hm => ?_⟩
  have h1 := hcl' l
  have h2 := hcl' m
  -- the class of `m` outside the seen parts
  have h3 : ∑ Y ∈ Q with Se x Y ∧ dir X ⟂ dir Y, wt S Y + ∑ Y ∈ A with dir Y = P l, wt S Y +
      ∑ Y ∈ A with dir Y = P m ∧ ¬ Se x Y, wt S Y ≤ a := by
    rw [← sum_union, ← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg (union_subset (union_subset
        ((hNA x X).trans (filter_subset _ _)) (filter_subset _ _)) (filter_subset _ _))
        fun Y _ _ => hw Y
    · rw [Finset.disjoint_left]
      intro Y hY hY'
      obtain ⟨h5, h6, h7⟩ := mem_filter.1 hY'
      rcases mem_union.1 hY with h8 | h8
      · exact h7 (mem_filter.1 h8).2.1
      · have h9 := hP.ortho m l hm
        rw [← h6, ← (mem_filter.1 h8).2, Submodule.isOrtho_self] at h9
        exact h.ne_bot (mem_filter.1 h5).1 h9
    · rw [Finset.disjoint_left]
      intro Y hY hY'
      have h1 := (mem_filter.1 hY).2.2
      rw [hXl, ← (mem_filter.1 hY').2, Submodule.isOrtho_self] at h1
      exact h.ne_bot (mem_filter.1 hY).1 h1
  have h4 : ∑ Y ∈ A with dir Y = P m, wt S Y ≤ ∑ Y ∈ gcls Q (P m) x, wt S Y +
      ∑ Y ∈ A with dir Y = P m ∧ ¬ Se x Y, wt S Y := by
    rw [← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun Y _ _ => hw Y
      obtain ⟨h5, h6⟩ := mem_filter.1 hY
      by_cases h7 : Se x Y
      · exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 h5).1, h6, h7⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h5, h6, h7⟩)
    · rw [Finset.disjoint_left]
      intro Y hY hY'
      exact (mem_filter.1 hY').2.2 (mem_filter.1 hY).2.2
  nlinarith

/-- The planes and the common center. -/
theorem exists_center {r : ℕ} (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r)
    (h : Good τ S Q (dens r) κ) (hκ0 : 0 < κ) (hκ : (r : ℝ) ^ 3 * κ ≤ 1 / 1000) :
    ∃ (P : Fin r → Submodule ℝ E) (o : E), IsFrame P ∧
      ∀ l, 1 / (r : ℝ) - 62 * r * κ ≤ ∑ Y ∈ gcls Q (P l) o, wt S Y := by
  obtain ⟨P, hP, hx⟩ := exists_planes' hr hE h hκ0 hκ
  choose x _ hx using hx
  set i0 : Fin r := ⟨0, by omega⟩
  set i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  set o := x i0 + (P i0).starProjection (x i1 - x i0) with ho
  have key : ∀ l m, m ≠ l → o - x l ∈ (P m)ᗮ →
      1 / (r : ℝ) - 62 * r * κ ≤ ∑ Y ∈ gcls Q (P m) o, wt S Y := by
    intro l m hm ho
    refine (hx l m hm).trans (sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_)
      fun Y _ _ => wt_nonneg S Y)
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hY
    exact mem_filter.2 ⟨h1, h2, h3.of_ortho (by rw [h2]; exact ho)⟩
  refine ⟨P, o, hP, fun l => ?_⟩
  by_cases hl : l = i0
  · subst hl
    refine key i1 i0 h01 ?_
    have : o - x i1 = -((x i1 - x i0) - (P i0).starProjection (x i1 - x i0)) := by rw [ho]; abel
    rw [this]
    exact neg_mem (Submodule.sub_starProjection_mem_orthogonal _)
  · refine key i0 l hl ?_
    have : o - x i0 = (P i0).starProjection (x i1 - x i0) := by rw [ho]; abel
    rw [this]
    exact Submodule.isOrtho_iff_le.1 (hP.ortho i0 l (Ne.symm hl))
      (Submodule.starProjection_apply_mem _ _)

end Good

end ErdosPurdyTriangleShapes
