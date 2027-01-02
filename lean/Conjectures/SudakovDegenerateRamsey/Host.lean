import Conjectures.SudakovDegenerateRamsey.Plan

/-!
# The host dichotomy, clean families and the mean of the bad event
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype W]

lemma half_le {a b : ℕ} (h : b ≤ a) : (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ b :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma two_pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  pow_le_pow_right₀ (by norm_num) h

lemma half_mul_two (a : ℕ) : (1 / 2 : ℝ) ^ a * 2 ^ a = 1 := by
  rw [← mul_pow]; norm_num

/-- If `n` is at most `2^(-a) M`, this is how we use it. -/
lemma le_half_mul {x M : ℝ} {a : ℕ} (h : x * 2 ^ a ≤ M) : x ≤ (1 / 2) ^ a * M := by
  have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (1 / 2) ^ a by positivity)
  calc x = (1 / 2) ^ a * (x * 2 ^ a) := by rw [mul_left_comm, half_mul_two, mul_one]
    _ ≤ _ := this

/-- A clean family in colour `c`: `q` disjoint sets such that each vertex is joined in colour `c`
to all but a `δ`-fraction of every other set. -/
structure CleanFamily (G : SimpleGraph V) (c : Bool) (U : Finset V) (δ : ℝ) {q : ℕ}
    (A : Fin q → Finset V) : Prop where
  sub : ∀ i, A i ⊆ U
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  miss : ∀ i j, i ≠ j → ∀ x ∈ A i, (#(A j) : ℝ) - #(nb (hue G c) x (A j)) ≤ δ * #(A j)

/-- The loss exponent of the sparse-cut lemma. -/
def cutLoss (T h : ℕ) : ℕ := 2 * h * (10 * T + 1)

/-- A large set contains a large set that is dense in both colours, or a clean family. -/
theorem dichotomy (G : SimpleGraph V) {T h q : ℕ} (hh : 1 ≤ h) (hq : q ≤ 2 ^ h) (U : Finset V)
    (hU : 2 ^ cutLoss T h ≤ #U) :
    (∃ S ⊆ U, (#U : ℝ) ≤ 2 ^ cutLoss T h * #S ∧
      ∀ c, Dense (hue G c) ((1 / 2) ^ (10 * T)) ((1 / 2) ^ (15 * h)) S) ∨
    ∃ c, ∃ A : Fin q → Finset V, CleanFamily G c U ((1 / 2) ^ (h + 8)) A ∧
      ∀ i, (#U : ℝ) ≤ 2 ^ (cutLoss T h + 1) * #(A i) := by
  set ε : ℝ := (1 / 2) ^ (10 * T)
  set p : ℝ := (1 / 2) ^ (15 * h)
  set m₀ : ℝ := (1 / 2) ^ cutLoss T h * #U
  have hU' : (2 : ℝ) ^ cutLoss T h ≤ #U := by exact_mod_cast hU
  have hm : 1 ≤ m₀ := le_half_mul (by rw [one_mul]; exact hU')
  have h2ε : 2 / ε = 2 ^ (10 * T + 1) := by
    rw [div_eq_iff (by positivity), pow_succ, mul_right_comm, mul_comm (2 ^ (10 * T) : ℝ),
      half_mul_two, one_mul]
  have hsize : (2 / ε) ^ (h + h) * m₀ ≤ #U := by
    rw [h2ε, ← pow_mul, show (10 * T + 1) * (h + h) = cutLoss T h by unfold cutLoss; ring]
    simp only [m₀]
    rw [← mul_assoc, mul_comm (2 ^ _ : ℝ), half_mul_two, one_mul]
  have hback : ∀ x : ℝ, m₀ ≤ x → (#U : ℝ) ≤ 2 ^ cutLoss T h * x := by
    intro x hx
    calc (#U : ℝ) = 2 ^ cutLoss T h * m₀ := by
          simp only [m₀]; rw [← mul_assoc, mul_comm (2 ^ _ : ℝ), half_mul_two, one_mul]
      _ ≤ _ := by gcongr
  rcases sparse_cut G (ε := ε) (p := p) (m₀ := m₀) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hm h (h + h) (fun _ => h) (fun _ => le_rfl) rfl U
    hsize with ⟨S, h1, h2, h3⟩ | ⟨c, hc⟩
  · exact .inl ⟨S, h1, hback _ h2, h3⟩
  · right
    obtain ⟨A, h1, h2, h3⟩ := clean_family (q := q) (η := (1 / 2) ^ (h + 9)) (by linarith)
      (by positivity) hc hq (by
        have hq' : (q : ℝ) ≤ 2 ^ h := by exact_mod_cast hq
        have h4 : (1 / 2 : ℝ) ^ (15 * h) ≤ (1 / 2) ^ (h + h + (h + 9) + 3) := half_le (by omega)
        calc (q : ℝ) * (4 * 2 ^ h * p) ≤ 2 ^ h * (4 * 2 ^ h * (1 / 2) ^ (h + h + (h + 9) + 3)) := by
              simp only [p]; gcongr
          _ = ((1 / 2) ^ h * 2 ^ h) * ((1 / 2) ^ h * 2 ^ h) * ((1 / 2) ^ (h + 9) / 2) := by
              rw [pow_add, pow_add, pow_add]; ring
          _ = _ := by rw [half_mul_two]; ring)
    refine ⟨!c, A, ⟨fun i => (h1 i).1, h2, fun i j hij x hx => ?_⟩, fun i => ?_⟩
    · refine (h3 i j hij x hx).trans (le_of_eq ?_)
      rw [show h + 9 = h + 8 + 1 by rfl, pow_succ]; ring
    · have := hback _ (le_refl m₀)
      rw [pow_succ]
      have h4 := (h1 i).2
      calc (#U : ℝ) ≤ 2 ^ cutLoss T h * m₀ := this
        _ ≤ 2 ^ cutLoss T h * (2 * #(A i)) := by gcongr; linarith
        _ = _ := by ring

/-- Few vertices of a set of a clean family miss one of `D` given vertices in other sets. -/
lemma CleanFamily.com_ge {G : SimpleGraph V} {c : Bool} {U : Finset V} {δ : ℝ} {q : ℕ}
    {A : Fin q → Finset V} (hA : CleanFamily G c U δ A) (i : Fin q) (X : Finset V)
    (hX : ∀ x ∈ X, ∃ j, j ≠ i ∧ x ∈ A j) :
    (#(A i) : ℝ) - #(com (hue G c) X (A i)) ≤ #X * (δ * #(A i)) := by
  have h1 : A i ⊆ com (hue G c) X (A i) ∪ X.biUnion fun x => A i \ nb (hue G c) x (A i) := by
    intro y hy
    by_cases h : ∀ x ∈ X, (hue G c).Adj x y
    · exact mem_union_left _ (mem_com.mpr ⟨hy, h⟩)
    · push Not at h
      obtain ⟨x, hx, hxy⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨hy, fun h' =>
        hxy (mem_nb.mp h').2⟩⟩)
  have h2 : (#(A i) : ℝ) ≤ #(com (hue G c) X (A i)) +
      ∑ x ∈ X, (#(A i \ nb (hue G c) x (A i)) : ℝ) := by
    exact_mod_cast (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have h3 : ∑ x ∈ X, (#(A i \ nb (hue G c) x (A i)) : ℝ) ≤ #X * (δ * #(A i)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨j, hj, hxj⟩ := hX x hx
    have h4 := hA.miss j i hj x hxj
    have h5 : (#(A i \ nb (hue G c) x (A i)) : ℝ) + #(nb (hue G c) x (A i)) = #(A i) := by
      exact_mod_cast card_sdiff_add_card_eq_card (nb_subset _ _ _)
    linarith
  linarith

/-- The mean of a function of the image of a set `F` of coordinates, in terms of tuples. -/
lemma pavg_image {S : Finset V} (hS : S.Nonempty) (F : Finset W) (g : (W → V) → ℝ)
    (g' : (Fin #F → V) → ℝ) (e : Fin #F ≃ F) (h : ∀ y : W → V, g y = g' fun i => y (e i)) :
    pavg (fun _ : W => S) g = pavg (fun _ : Fin #F => S) g' := by
  have := pavg_comp (S := fun _ : W => S) (fun _ => hS)
    (e.toEmbedding.trans (Function.Embedding.subtype _)) g'
  rw [← this]
  exact pavg_congr fun y _ => h y

/-- The mean of the indicator of a small common neighbourhood. -/
lemma mean_bad {K : SimpleGraph V} {B U S : Finset V} {D : ℕ} {t η : ℝ}
    (hF : Few K B U D t η #S) (hS : S.Nonempty) (F : Finset W) (hD : #F ≤ D) :
    pavg (fun _ : W => S) (fun φ => if (∀ w ∈ F, φ w ∈ U) ∧
      (#(com K (F.image φ) B) : ℝ) < t * #B then 1 else 0) ≤ η := by
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr hS
  set e : Fin #F ≃ F := F.equivFin.symm
  rw [pavg_image hS F _ (fun y => if (∀ i, y i ∈ U) ∧
    (#(com K (univ.image y) B) : ℝ) < t * #B then 1 else 0) e]
  · rw [pavg, prod_const, card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (hF _ hD)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    gcongr
    intro y hy
    simp only [mem_filter, Fintype.mem_piFinset] at hy ⊢
    exact ⟨hy.2.1, hy.2.2⟩
  · intro y
    have h1 : univ.image (fun i => y (e i)) = F.image y := by
      ext x; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨e i, (e i).2, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨e.symm ⟨w, hw⟩, by simp⟩
    have h2 : (∀ w ∈ F, y w ∈ U) ↔ ∀ i, y (e i) ∈ U := by
      constructor
      · intro h i; exact h _ (e i).2
      · intro h w hw; simpa using h (e.symm ⟨w, hw⟩)
    rw [h1]; simp only [h2]

end

end SudakovDegenerateRamsey
