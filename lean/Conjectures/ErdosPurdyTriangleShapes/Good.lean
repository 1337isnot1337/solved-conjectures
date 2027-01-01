import Conjectures.ErdosPurdyTriangleShapes.Parts

/-!
# The regular parts of a maximizing set

`Good τ S Q D κ` records what the later arguments use about the parts `Q` of a maximizing set `S`:
every point sees pairs of parts of total weight at least `D - κ`.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The point `x` is equidistant from the points of `Y`. -/
def Se (x : E) (Y : Finset E) : Prop := ∀ y ∈ Y, ∀ y' ∈ Y, dist x y = dist x y'

/-- The proportion of `S` in a part. -/
noncomputable def wt (S X : Finset E) : ℝ := (#X : ℝ) / #S

lemma wt_nonneg (S X : Finset E) : 0 ≤ wt S X := by unfold wt; positivity

/-- The parts of a maximizing set. -/
structure Good (τ : Target) (S : Finset E) (Q : Finset (Finset E)) (D κ : ℝ) : Prop where
  sub : ∀ X ∈ Q, X ⊆ S
  disj : (Q : Set (Finset E)).PairwiseDisjoint id
  three : ∀ X ∈ Q, 3 ≤ #X
  see : ∀ X ∈ Q, ∀ Y ∈ Q, (∀ x ∈ X, Se x Y) ∨ (#{x ∈ X | Se x Y} : ℝ) ≤ κ * #X
  tot : 1 - κ ≤ ∑ X ∈ Q, wt S X
  vis : ∀ z ∈ S, D - κ ≤ ∑ p ∈ Q ×ˢ Q with τ.TId {z} p.1 p.2, wt S p.1 * wt S p.2

variable [FiniteDimensional ℝ E] {τ : Target}

lemma sum_mul_card {Q : Finset (Finset E)} :
    ∑ p ∈ Q ×ˢ Q, ((#p.1 : ℝ) * #p.2) = (∑ X ∈ Q, (#X : ℝ)) ^ 2 := by
  rw [sum_product, sq, sum_mul_sum]

lemma sum_ite_le {Q : Finset (Finset E)} {n ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hn : ∑ X ∈ Q, (#X : ℝ) ≤ n)
    (P : Finset E → Finset E → Prop) (f : Finset E → Finset E → ℝ)
    (h1 : ∀ Y ∈ Q, ∀ Z ∈ Q, P Y Z → f Y Z ≤ c * ((#Y : ℝ) * #Z))
    (h2 : ∀ Y ∈ Q, ∀ Z ∈ Q, ¬ P Y Z → f Y Z ≤ c * (ε * ((#Y : ℝ) * #Z))) :
    ∑ p ∈ Q ×ˢ Q, f p.1 p.2 ≤
      c * (∑ p ∈ Q ×ˢ Q with P p.1 p.2, ((#p.1 : ℝ) * #p.2) + ε * n ^ 2) := by
  have h3 : ∑ p ∈ Q ×ˢ Q, f p.1 p.2 ≤ ∑ p ∈ Q ×ˢ Q,
      ((if P p.1 p.2 then c * ((#p.1 : ℝ) * #p.2) else 0) + c * (ε * ((#p.1 : ℝ) * #p.2))) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hY, hZ⟩ := mem_product.1 hp
    have h0 : 0 ≤ c * (ε * ((#p.1 : ℝ) * #p.2)) := by positivity
    split_ifs with h
    · have := h1 _ hY _ hZ h; linarith
    · have := h2 _ hY _ hZ h; linarith
  refine h3.trans ?_
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum, ← mul_sum, sum_mul_card, ← mul_add]
  have h4 : (0 : ℝ) ≤ ∑ X ∈ Q, (#X : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h5 : (∑ X ∈ Q, (#X : ℝ)) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ h4 hn 2
  gcongr

theorem good_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D κ : ℝ} (hκ : 0 < κ) (hκD : κ ≤ D) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.Ext S →
      (D - κ / 4) * (#S : ℝ) ^ 3 ≤ ordCnt (τ.Q (E := E)) S → ∃ Q, Good τ S Q D κ := by
  set K : ℝ := ((Module.finrank ℝ (ℝ × E × ℝ) : ℕ) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set ε := κ / (100 * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : (K + 1) * ε = κ / 100 := by rw [hε]; field_simp
  obtain ⟨γ, hγ, hpart⟩ := exists_partition (ev (E := E)) hε0
  refine ⟨⌈20 / κ⌉₊ + ⌈3 / γ⌉₊ + 1, fun τ S hN hext hlow => ?_⟩
  obtain ⟨Q, hQ, hd, htot⟩ := hpart S
  set n : ℝ := (#S : ℝ) with hn
  have hN' : (⌈20 / κ⌉₊ : ℝ) + ⌈3 / γ⌉₊ + 1 ≤ n := by rw [hn]; exact_mod_cast hN
  have hn1 : 20 / κ ≤ n := by
    have := Nat.le_ceil (20 / κ); have : (0 : ℝ) ≤ ⌈3 / γ⌉₊ := Nat.cast_nonneg _; linarith
  have hn2 : 3 / γ ≤ n := by
    have := Nat.le_ceil (3 / γ); have : (0 : ℝ) ≤ ⌈20 / κ⌉₊ := Nat.cast_nonneg _; linarith
  rw [div_le_iff₀ hκ] at hn1
  rw [div_le_iff₀ hγ] at hn2
  have hn0 : 0 < n := by by_contra h; push Not at h; nlinarith
  have hsub : ∀ X ∈ Q, X ⊆ S := fun X hX => (hQ X hX).1
  have hreg : ∀ X ∈ Q, Reg ev ε X := fun X hX => (hQ X hX).2.2.1
  have hthree : ∀ X ∈ Q, 3 ≤ #X := fun X hX => by
    have := (hQ X hX).2.2.2
    have h3 : (3 : ℝ) ≤ #X := by linarith
    exact_mod_cast h3
  set κd := K * ε with hκd
  have hκd0 : 0 ≤ κd := by positivity
  have hsmall : κd + ε = κ / 100 := by rw [hκd]; linarith
  have hsumle := sum_parts_le hsub hd
  -- the total count
  have hord : (ordCnt (τ.Q (E := E)) S : ℝ) ≤
      ∑ X ∈ Q, #X * ∑ p ∈ Q ×ˢ Q with τ.TId X p.1 p.2, ((#p.1 : ℝ) * #p.2) +
        (18 * ε + 3 * κd) * n ^ 3 := by
    have hU : Q.biUnion id ⊆ S := biUnion_subset.2 hsub
    rw [ordCnt_eq_sum_deg, ← sum_sdiff hU, add_comm, sum_biUnion hd]
    push_cast
    have h1 : ∀ X ∈ Q, ∑ x ∈ X, (deg τ.Q x S : ℝ) ≤
        #X * ∑ p ∈ Q ×ˢ Q with τ.TId X p.1 p.2, ((#p.1 : ℝ) * #p.2) +
          #X * ((18 * ε + 2 * κd) * n ^ 2) := by
      intro X hX
      have h2 : ∑ x ∈ X, (deg τ.Q x S : ℝ) ≤ ∑ x ∈ X,
          (∑ p ∈ Q ×ˢ Q, (#{t ∈ p.1 ×ˢ p.2 | τ.Q x t.1 t.2} : ℝ) + 2 * κd * n ^ 2) :=
        sum_le_sum fun x _ => card_pairs_le hsub hd htot (τ.Q x)
      refine h2.trans ?_
      rw [sum_add_distrib, sum_const, sum_comm, nsmul_eq_mul]
      have h3 := sum_ite_le (Q := Q) (n := n) (ε := 18 * ε) (c := #X) (by positivity)
        (by positivity) hsumle (τ.TId X)
        (fun Y Z => ∑ x ∈ X, (#{t ∈ Y ×ˢ Z | τ.Q x t.1 t.2} : ℝ)) ?_ ?_
      · refine (add_le_add_left h3 _).trans (le_of_eq (by ring))
      · intro Y _ Z _ _
        calc _ ≤ ∑ _x ∈ X, ((#Y : ℝ) * #Z) := sum_le_sum fun x _ => by
              have := card_filter_le (Y ×ˢ Z) fun t => τ.Q x t.1 t.2
              rw [card_product] at this; exact_mod_cast this
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      · intro Y hY Z hZ hno
        have h4 := τ.card_Q₃ hε0.le (hreg X hX) (hreg Y hY) (hreg Z hZ) hno
        have h5 : #{t ∈ X ×ˢ (Y ×ˢ Z) | τ.Q t.1 t.2.1 t.2.2} =
            ∑ x ∈ X, #{t ∈ Y ×ˢ Z | τ.Q x t.1 t.2} :=
          card_filter_prod_eq_sum X (Y ×ˢ Z) fun x t => τ.Q x t.1 t.2
        rw [h5] at h4
        push_cast at h4
        refine h4.trans (le_of_eq (by ring))
    have h2 : ∑ x ∈ S \ Q.biUnion id, (deg τ.Q x S : ℝ) ≤ κd * n * n ^ 2 := by
      calc _ ≤ ∑ _x ∈ S \ Q.biUnion id, n ^ 2 := sum_le_sum fun x _ => by
            have := card_filter_le (S ×ˢ S) fun t => τ.Q x t.1 t.2
            rw [card_product] at this
            have h3 : (deg τ.Q x S : ℝ) ≤ #S * #S := by exact_mod_cast this
            rw [sq]; exact h3
        _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (card_rest hsub hd htot) (by positivity)
    have h3 := sum_le_sum h1
    rw [sum_add_distrib, ← sum_mul] at h3
    have h4 : (∑ X ∈ Q, (#X : ℝ)) * ((18 * ε + 2 * κd) * n ^ 2) ≤
        n * ((18 * ε + 2 * κd) * n ^ 2) := mul_le_mul_of_nonneg_right hsumle (by positivity)
    simp only [id]
    linarith
  -- a part of large degree
  obtain ⟨X0, hX0, hτ⟩ : ∃ X ∈ Q, (D - κ / 2) * n ^ 2 ≤
      ∑ p ∈ Q ×ˢ Q with τ.TId X p.1 p.2, ((#p.1 : ℝ) * #p.2) := by
    by_contra hno
    push Not at hno
    have h1 : ∑ X ∈ Q, #X * ∑ p ∈ Q ×ˢ Q with τ.TId X p.1 p.2, ((#p.1 : ℝ) * #p.2) ≤
        ∑ X ∈ Q, #X * ((D - κ / 2) * n ^ 2) :=
      sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (hno X hX).le (Nat.cast_nonneg _)
    rw [← sum_mul] at h1
    have h2 : (∑ X ∈ Q, (#X : ℝ)) * ((D - κ / 2) * n ^ 2) ≤ n * ((D - κ / 2) * n ^ 2) :=
      mul_le_mul_of_nonneg_right hsumle (mul_nonneg (by linarith) (by positivity))
    have h3 : (18 * ε + 3 * κd) * n ^ 3 < κ / 4 * n ^ 3 :=
      mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    nlinarith
  refine ⟨Q, hsub, hd, hthree, fun X hX Y _ => ?_, ?_, fun z hz => ?_⟩
  · rcases dich (hreg X hX) (aff_const Y) with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · unfold wt
    rw [← sum_div, le_div_iff₀ hn0]
    have : κd * n ≤ κ * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
    change n ≤ _ + κd * n at htot
    linarith
  · have h1 := hext.deg_ge (fun X hX => ⟨hsub X hX, hthree X hX⟩) hd hX0 hz
    have h2 : (deg τ.Q z S : ℝ) ≤ _ := card_pairs_le hsub hd htot (τ.Q z)
    have h3 := sum_ite_le (Q := Q) (n := n) (ε := 12 * ε) (c := 1) (by positivity)
      (by positivity) hsumle (τ.TId {z}) (fun Y Z => (#{t ∈ Y ×ˢ Z | τ.Q z t.1 t.2} : ℝ))
      (fun Y _ Z _ _ => by
        have := card_filter_le (Y ×ˢ Z) fun t => τ.Q z t.1 t.2
        rw [card_product] at this; rw [one_mul]; exact_mod_cast this)
      (fun Y hY Z hZ hno => by
        rw [one_mul]; exact τ.card_Q₂ hε0.le z (hreg Y hY) (hreg Z hZ) hno)
    have h4 : ∑ p ∈ Q ×ˢ Q with τ.TId {z} p.1 p.2, wt S p.1 * wt S p.2 =
        (∑ p ∈ Q ×ˢ Q with τ.TId {z} p.1 p.2, ((#p.1 : ℝ) * #p.2)) / n ^ 2 := by
      rw [sum_div]
      exact sum_congr rfl fun p _ => by unfold wt; rw [div_mul_div_comm, ← sq]
    rw [h4, le_div_iff₀ (by positivity)]
    change _ ≤ _ + 2 * n at h1
    change _ ≤ _ + 2 * κd * n ^ 2 at h2
    have h5 : 2 * n ≤ κ / 10 * n ^ 2 := by nlinarith
    have h6 : (12 * ε + 2 * κd) * n ^ 2 ≤ κ / 5 * n ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_nonneg hκ.le (sq_nonneg n)]

end ErdosPurdyTriangleShapes
