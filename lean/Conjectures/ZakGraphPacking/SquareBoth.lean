import Conjectures.ZakGraphPacking.SquareTools
import Mathlib.Analysis.Real.Sqrt

/-!
# Two almost universal vertices

`square_both`: when both graphs have an almost universal vertex, the edge bounds of the square
theorem leave only the stars with equal cliques.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β}

/-- A leaf `x` at `y`, a nonneighbour `z` of `v` and an independent set of nonneighbours of `y` of
the size of the neighbourhood of `z` give a packing. -/
lemma pack_centers (hc : Fintype.card α = Fintype.card β) {v z : α} {x y : β} (hxy : H.Adj x y)
    (hx : ∀ w, H.Adj x w → w = y) (hz : z ∈ nonN G v) {I : Finset β} (hI : I ⊆ nonN H y)
    (cI : I.card = G.degree z) (hi : ∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b)
    (hn : G.edgeFinset.card + H.edgeFinset.card + G.degree z + 3 <
      Fintype.card α + G.degree v + H.degree y) : Packs G H := by
  obtain ⟨m, m1, m2, m3⟩ := exists_map_of_indep (G := G) (z := z) hI cI hi
  obtain ⟨P, hP, cP, p1, p2, p3, -⟩ := pack_map hxy hx hz m m1 m2 m3
  have e1 := edges_del_single (G := G) v
  have e2 := edges_del_single (G := H) y
  obtain ⟨f, hf, hf'⟩ := first_extension (hP.del {v} {y}) hc (by omega)
  have fv : f v = x := hf _ p1
  have fz : f z = y := hf _ p2
  have fu : ∀ u, G.Adj z u → f u = m u := fun u hu => hf _ (p3 u hu)
  have k1 : ∀ b, G.Adj v b → ¬ H.Adj (f v) (f b) := fun b hab hadj => by
    rw [fv] at hadj
    exact (mem_nonN.mp hz).2 (f.injective ((hx _ hadj).trans fz.symm) ▸ hab)
  have k2 : ∀ b, G.Adj z b → ¬ H.Adj (f z) (f b) := fun b hab hadj => by
    rw [fz, fu b hab] at hadj
    exact (mem_nonN.mp (m1 b hab)).2 hadj
  refine ⟨f, fun a b hab hadj => ?_⟩
  by_cases ha : a = v
  · subst ha; exact k1 b hab hadj
  by_cases hb : b = v
  · subst hb; exact k1 a hab.symm hadj.symm
  by_cases ha' : a = z
  · subst ha'; exact k2 b hab hadj
  by_cases hb' : b = z
  · subst hb'; exact k2 a hab.symm hadj.symm
  refine hf' a b ⟨hab, by simpa using ha, by simpa using hb⟩ ⟨hadj, ?_, ?_⟩
  · rw [mem_singleton]; exact fun e => ha' (f.injective (e.trans fz.symm))
  · rw [mem_singleton]; exact fun e => hb' (f.injective (e.trans fz.symm))

/-- The vertex `y` has a neighbour of degree one. -/
def HasLeaf {β : Type*} (H : SimpleGraph β) (y : β) : Prop :=
  ∃ x, H.Adj x y ∧ ∀ w, H.Adj x w → w = y

lemma sum_nonN_of_no_leaf {v : α} (h : ¬ HasLeaf G v) :
    ∑ x ∈ nonN G v, G.degree x + 3 * G.degree v ≤ 2 * G.edgeFinset.card := by
  have h1 := sum_split G v fun x => G.degree x
  rw [G.sum_degrees_eq_twice_card_edges] at h1
  have h2 : (G.neighborFinset v).card • 2 ≤ ∑ x ∈ G.neighborFinset v, G.degree x :=
    card_nsmul_le_sum _ _ _ fun x hx => by
      rw [mem_neighborFinset] at hx
      by_contra hc
      refine h ⟨x, hx.symm, fun w hw => ?_⟩
      have h3 : (G.neighborFinset x).card ≤ 1 := by rw [card_neighborFinset_eq_degree]; omega
      exact card_le_one.mp h3 w (by simpa using hw) v (by simpa using hx.symm)
  rw [card_neighborFinset_eq_degree, smul_eq_mul] at h2
  omega

/-- The independence inequality at a center with a leaf. -/
lemma indep_of_leaf (hc : Fintype.card α = Fintype.card β) (hno : ¬ Packs G H) {v : α} {y : β}
    (hl : HasLeaf H y) (hS : 0 < (nonN G v).card) (hT : 0 < (nonN H y).card)
    (hn : G.edgeFinset.card + H.edgeFinset.card + (nonN H y).card + 3 <
      Fintype.card α + G.degree v + H.degree y) :
    ∃ g : ℕ, 2 ≤ g ∧ (∀ z ∈ nonN G v, g ≤ G.degree z) ∧ (nonN G v).card * g ≤
      ∑ z ∈ nonN G v, G.degree z ∧
      ∀ I ⊆ nonN H y, (∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) → I.card ≤ g - 1 := by
  obtain ⟨z, hz, hmin⟩ := exists_min_image (nonN G v) (fun x => G.degree x) (card_pos.mp hS)
  obtain ⟨x, hxy, hx⟩ := hl
  have key : ∀ I ⊆ nonN H y, (∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) → I.card < G.degree z := by
    intro I hI hi
    by_contra hcon
    obtain ⟨J, j1, j2⟩ := exists_subset_card_eq (not_lt.mp hcon)
    have := card_le_card (j1.trans hI)
    exact hno (pack_centers hc hxy hx hz (j1.trans hI) j2
      (fun a ha b hb => hi a (j1 ha) b (j1 hb)) (by omega))
  obtain ⟨t, ht⟩ := card_pos.mp hT
  have h1 := key {t} (by simpa using ht) (by simp)
  rw [card_singleton] at h1
  exact ⟨_, h1, hmin, card_nsmul_le_sum _ _ _ hmin,
    fun I hI hi => Nat.le_sub_one_of_lt (key I hI hi)⟩

set_option maxHeartbeats 800000 in
/-- The polynomial inequality behind the case of two leaves. -/
lemma both_algebra {a b g h X Y u S T : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) (hu : 2 ≤ u)
    (hu2 : u * u = a + 1) (hg : 2 ≤ g) (hh : 2 ≤ h) (h1 : a * g ≤ X) (h2 : b * h ≤ Y)
    (hS : S ≤ X) (hT : T ≤ Y) (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) (h3 : b * b ≤ (g - 1) * (T + b))
    (h4 : a * a ≤ (h - 1) * (S + a)) (h5 : X + Y ≤ 2 * (a * u + b - a)) :
    b = a ∧ g = u ∧ h = u ∧ S = X ∧ T = Y ∧ (g - 1) * (T + b) = b * b ∧
      (h - 1) * (S + a) = a * a := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have k1 : a * (b * b) ≤ (X - a) * (T + b) := by
    calc a * (b * b) ≤ a * ((g - 1) * (T + b)) := by gcongr
      _ = (a * g - a) * (T + b) := by ring
      _ ≤ (X - a) * (T + b) := by gcongr
  have k2 : b * (a * a) ≤ (Y - b) * (S + a) := by
    calc b * (a * a) ≤ b * ((h - 1) * (S + a)) := by gcongr
      _ = (b * h - b) * (S + a) := by ring
      _ ≤ (Y - b) * (S + a) := by gcongr
  have Xa : 0 < X - a := by nlinarith
  have Yb : 0 < Y - b := by nlinarith
  have k1' : (X - a) * (T + b) ≤ (X - a) * (Y + b) := by gcongr
  have k2' : (Y - b) * (S + a) ≤ (Y - b) * (X + a) := by gcongr
  have k3 : a * b * (a + b + 2) ≤ 2 * (X * Y) := by linarith
  have k4 : 4 * (X * Y) ≤ (X + Y) * (X + Y) := by nlinarith [sq_nonneg (X - Y)]
  have k5 : (X + Y) * (X + Y) ≤ (2 * (a * u + b - a)) * (2 * (a * u + b - a)) := by
    exact mul_self_le_mul_self (by linarith) h5
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by ring⟩
  have d0 : 0 ≤ d := by linarith
  have k6 : d * (2 * (a * a)) + d * (4 * (a * u) * (u - 2)) + d * d * (2 * a - 4) ≤ 0 := by
    have e : 2 * (a * b * (a + b + 2)) - (2 * (a * u + b - a)) * (2 * (a * u + b - a)) =
        d * (2 * (a * a)) + d * (4 * (a * u) * (u - 2)) + d * d * (2 * a - 4) +
          (4 * (a * a) + 4 * (a * d)) * (a + 1 - u * u) := by
      rw [hd]; ring
    rw [hu2, sub_self, mul_zero, add_zero] at e
    linarith
  have hd0 : d = 0 := by
    have e1 : 0 ≤ d * (4 * (a * u) * (u - 2)) :=
      mul_nonneg d0 (mul_nonneg (by positivity) (by linarith))
    have e2 : 0 ≤ d * d * (2 * a - 4) := mul_nonneg (mul_nonneg d0 d0) (by linarith)
    have e3 : d * (2 * (a * a)) ≤ 0 := by linarith
    have e4 : 0 < 2 * (a * a) := by positivity
    nlinarith
  rw [hd0, add_zero] at hd
  subst hd
  have e0 : 2 * (b * u + b - b) = 2 * (b * u) := by ring
  rw [e0] at h5 k5
  have e1 : b * b * (b + b + 2) = 2 * ((b * u) * (b * u)) := by
    calc b * b * (b + b + 2) = 2 * (b * b) * (b + 1) := by ring
      _ = 2 * (b * b) * (u * u) := by rw [hu2]
      _ = _ := by ring
  rw [e1] at k3
  have e2 : (X - Y) * (X - Y) = 0 := by
    have e : (X - Y) * (X - Y) = (X + Y) * (X + Y) - 4 * (X * Y) := by ring
    have e' : 2 * (b * u) * (2 * (b * u)) = 4 * (b * u * (b * u)) := by ring
    linarith only [mul_self_nonneg (X - Y), e, e', k3, k5]
  have e3 : X = Y := by linarith [mul_self_eq_zero.mp e2]
  subst e3
  have e4 : X = b * u := by
    refine le_antisymm (by linarith) ?_
    by_contra hcon
    have := mul_self_lt_mul_self (by linarith : 0 ≤ X) (not_le.mp hcon)
    linarith only [this, k3]
  have e5 : (X - b) * (X + b) = b * (b * b) := by
    rw [e4]
    calc (b * u - b) * (b * u + b) = b * b * (u * u - 1) := by ring
      _ = b * (b * b) := by rw [hu2]; ring
  have e6 : T = X := by
    refine le_antisymm hT (le_of_mul_le_mul_left (a := X - b) ?_ Xa)
    linarith only [k1, e5]
  have e7 : S = X := by
    refine le_antisymm hS (le_of_mul_le_mul_left (a := X - b) ?_ Xa)
    linarith only [k2, e5]
  have u1 : 0 < b * (u + 1) := by positivity
  have e8 : ∀ g, b * g ≤ X → b * b ≤ (g - 1) * (X + b) → g = u := by
    intro g q1 q2
    rw [e4] at q1 q2
    refine le_antisymm (le_of_mul_le_mul_left q1 b0) ?_
    have : (u - 1) * (b * (u + 1)) ≤ (g - 1) * (b * (u + 1)) := by
      calc (u - 1) * (b * (u + 1)) = b * (u * u - 1) := by ring
        _ = b * b := by rw [hu2]; ring
        _ ≤ (g - 1) * (b * u + b) := q2
        _ = _ := by ring
    linarith [le_of_mul_le_mul_right this u1]
  rw [e6] at h3
  rw [e7] at h4
  have g1 := e8 g h1 h3
  have g2 := e8 h h2 h4
  have e9 : (u - 1) * (X + b) = b * b := by
    rw [e4]
    calc (u - 1) * (b * u + b) = b * (u * u - 1) := by ring
      _ = b * b := by rw [hu2]; ring
  exact ⟨rfl, g1, g2, e7, e6, by rw [e6, g1, e9], by rw [e7, g2, e9]⟩

/-- The case of a single leaf: the edge count would be too large. -/
lemma single_algebra {a c g X Y u : ℝ} (ha : 0 < a) (hc : a ≤ c) (hu : 1 ≤ u)
    (hu2 : u * u = a + 1) (hg : 1 ≤ g) (hY : 0 ≤ Y) (h : c * c ≤ (g - 1) * (Y + c))
    (hX : a * g ≤ X) : 2 * (a * (u - 1)) + a ≤ X + Y + c := by
  by_contra hcon
  push Not at hcon
  have c0 : 0 ≤ c := by linarith
  have h1 : a * (c * c) ≤ a * ((g - 1) * (Y + c)) := by gcongr
  have h2 : a * (a * a) ≤ a * (c * c) := by gcongr
  have h3 : 4 * (a * (g - 1) * (Y + c)) ≤ (a * (g - 1) + (Y + c)) * (a * (g - 1) + (Y + c)) := by
    nlinarith [sq_nonneg (a * (g - 1) - (Y + c))]
  have h4 : 0 ≤ a * (g - 1) := mul_nonneg ha.le (by linarith)
  have h5 : a * (g - 1) + (Y + c) < 2 * (a * (u - 1)) := by linarith
  have h6 : (a * (g - 1) + (Y + c)) * (a * (g - 1) + (Y + c)) <
      2 * (a * (u - 1)) * (2 * (a * (u - 1))) := by
    apply mul_self_lt_mul_self (by linarith) h5
  have h7 : (u - 1) * (u - 1) ≤ a := by nlinarith
  have h8 : 2 * (a * (u - 1)) * (2 * (a * (u - 1))) ≤ 4 * (a * (a * a)) := by
    calc 2 * (a * (u - 1)) * (2 * (a * (u - 1))) = 4 * (a * a) * ((u - 1) * (u - 1)) := by ring
      _ ≤ 4 * (a * a) * a := by gcongr
      _ = _ := by ring
  linarith

/-- The structure forced by equality at one center. -/
lemma starCl_of_eq {v : α} {m : ℕ} (hm : 2 ≤ m) (hS : (nonN G v).card + 1 = m ^ 2)
    (hi : ∀ I ⊆ nonN G v, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ m - 1)
    (h1 : ∑ x ∈ nonN G v, dIn G (nonN G v) x + 2 * G.degree v = 2 * G.edgeFinset.card)
    (h2 : (m - 1) * (∑ x ∈ nonN G v, dIn G (nonN G v) x + (nonN G v).card) =
      (nonN G v).card * (nonN G v).card) : StarCl G v (m + 1) := by
  have h3 := (turan (m - 1) (nonN G v) hi).2
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h3
  obtain ⟨q, q1, q2⟩ := h3 h2.symm
  refine ⟨leaves_of_sum ?_, ?_⟩
  · have : ∑ x ∈ nonN G v, dIn G (nonN G v) x ≤ ∑ x ∈ nonN G v, G.degree x :=
      sum_le_sum fun x _ => dIn_le_degree _ x
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have h4 : q = r + 1 + 1 := by
      refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) ?_
      rw [Nat.add_sub_cancel] at q1
      have : (r + 1) ^ 2 = r * (r + 1 + 1) + 1 := by ring
      omega
    rw [← h4]; exact q2

/-- **Two almost universal vertices.** -/
theorem square_both {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β)
      (n : ℕ) (v : α) (w : β) (s t : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      G.degree v + s = n → H.degree w + t = n → 4 ≤ s → s ≤ t → (t : ℝ) ≤ ε / 10 * n →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - ε) * n →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ 2 * (n - s) + (s - 1) * √s → ¬ Packs G H →
      t = s ∧ ∃ m : ℕ, 2 ≤ m ∧ s = m ^ 2 ∧ StarCl G v (m + 1) ∧ StarCl H w (m + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (10 / ε)
  refine ⟨N + 1, ?_⟩
  intro α β _ _ G H n v w s t hn cα cβ hv hw hs hst htn he hsq hno
  have u1 : (10 : ℝ) ≤ ε * n := by
    have : 10 / ε ≤ (n : ℝ) := hN.trans (by exact_mod_cast (by omega : N ≤ n))
    rw [div_le_iff₀ hε] at this; linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hvr : (G.degree v : ℝ) + s = n := by exact_mod_cast hv
  have hwr : (H.degree w : ℝ) + t = n := by exact_mod_cast hw
  have s4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have str : (s : ℝ) ≤ t := by exact_mod_cast hst
  have t10 : (t : ℝ) ≤ n / 10 := by nlinarith
  have r0 : 0 ≤ √(s : ℝ) := Real.sqrt_nonneg _
  have r1 : √(s : ℝ) * √s = s := Real.mul_self_sqrt (by linarith)
  have r2 : 2 ≤ √(s : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hs)
  have cS := card_nonN G v
  have cT := card_nonN H w
  have cSr : ((nonN G v).card : ℝ) = s - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) (by omega : (nonN G v).card + 1 = s)
    push_cast at this; linarith
  have cTr : ((nonN H w).card : ℝ) = t - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) (by omega : (nonN H w).card + 1 = t)
    push_cast at this; linarith
  set X : ℝ := 2 * (G.edgeFinset.card - G.degree v) with hX
  set Y : ℝ := 2 * (H.edgeFinset.card - H.degree w) with hY
  have b1 : X + Y ≤ 2 * ((1 - ε) * n + s + t) := by linarith
  have b2 : X + Y ≤ 2 * ((s - 1) * √s + (t - 1) - (s - 1)) := by linarith
  have sS : (∑ x ∈ nonN G v, (G.degree x : ℝ)) ≤ X := by
    have : (∑ x ∈ nonN G v, (G.degree x : ℝ)) + 2 * G.degree v ≤ 2 * G.edgeFinset.card := by
      exact_mod_cast sum_nonN G v
    linarith
  have sT : (∑ x ∈ nonN H w, (H.degree x : ℝ)) ≤ Y := by
    have : (∑ x ∈ nonN H w, (H.degree x : ℝ)) + 2 * H.degree w ≤ 2 * H.edgeFinset.card := by
      exact_mod_cast sum_nonN H w
    linarith
  have X0 : 0 ≤ X := le_trans (sum_nonneg fun _ _ => Nat.cast_nonneg _) sS
  have Y0 : 0 ≤ Y := le_trans (sum_nonneg fun _ _ => Nat.cast_nonneg _) sT
  have nlG : ¬ HasLeaf G v → (∑ x ∈ nonN G v, (G.degree x : ℝ)) + (n - s) ≤ X := fun h => by
    have : (∑ x ∈ nonN G v, (G.degree x : ℝ)) + 3 * G.degree v ≤ 2 * G.edgeFinset.card := by
      exact_mod_cast sum_nonN_of_no_leaf h
    linarith
  have nlH : ¬ HasLeaf H w → (∑ x ∈ nonN H w, (H.degree x : ℝ)) + (n - t) ≤ Y := fun h => by
    have : (∑ x ∈ nonN H w, (H.degree x : ℝ)) + 3 * H.degree w ≤ 2 * H.edgeFinset.card := by
      exact_mod_cast sum_nonN_of_no_leaf h
    linarith
  have hsmall : G.edgeFinset.card + H.edgeFinset.card + t + 3 < n + G.degree v + H.degree w := by
    have : (G.edgeFinset.card + H.edgeFinset.card + t + 3 : ℝ) < n + G.degree v + H.degree w := by
      linarith
    exact_mod_cast this
  -- the two independence inequalities
  have leafH : HasLeaf H w → ∃ g : ℕ, 2 ≤ g ∧ (s - 1 : ℝ) * g ≤ ∑ x ∈ nonN G v, (G.degree x : ℝ) ∧
      (t - 1 : ℝ) * (t - 1) ≤ (g - 1) * ((∑ x ∈ nonN H w, dIn H (nonN H w) x : ℕ) + (t - 1)) ∧
      ∀ I ⊆ nonN H w, (∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) → I.card ≤ g - 1 := fun hl => by
    obtain ⟨g, g1, -, g2, g3⟩ := indep_of_leaf (by omega) hno (v := v) hl (by omega) (by omega)
      (by omega)
    refine ⟨g, g1, ?_, ?_, g3⟩
    · rw [← cSr]; exact_mod_cast g2
    · have q := (turan (g - 1) _ g3).1
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at q
      have q' := (Nat.cast_le (α := ℝ)).mpr q
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega), cTr, Nat.cast_one] at q'
      exact q'
  have leafG : HasLeaf G v → ∃ g : ℕ, 2 ≤ g ∧ (t - 1 : ℝ) * g ≤ ∑ x ∈ nonN H w, (H.degree x : ℝ) ∧
      (s - 1 : ℝ) * (s - 1) ≤ (g - 1) * ((∑ x ∈ nonN G v, dIn G (nonN G v) x : ℕ) + (s - 1)) ∧
      ∀ I ⊆ nonN G v, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ g - 1 := fun hl => by
    obtain ⟨g, g1, -, g2, g3⟩ := indep_of_leaf (by omega) (fun h => hno h.symm) (v := w) hl
      (by omega) (by omega) (by omega)
    refine ⟨g, g1, ?_, ?_, g3⟩
    · rw [← cTr]; exact_mod_cast g2
    · have q := (turan (g - 1) _ g3).1
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at q
      have q' := (Nat.cast_le (α := ℝ)).mpr q
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega), cSr, Nat.cast_one] at q'
      exact q'
  have dS : ((∑ x ∈ nonN G v, dIn G (nonN G v) x : ℕ) : ℝ) ≤ X := by
    refine le_trans ?_ sS
    exact_mod_cast sum_le_sum fun x _ => dIn_le_degree (nonN G v) x
  have dT : ((∑ x ∈ nonN H w, dIn H (nonN H w) x : ℕ) : ℝ) ≤ Y := by
    refine le_trans ?_ sT
    exact_mod_cast sum_le_sum fun x _ => dIn_le_degree (nonN H w) x
  have sq : √(s : ℝ) * √s = (s - 1 : ℝ) + 1 := by rw [r1]; ring
  have sub1 : (s - 1 : ℝ) * (√s - 1) = (s - 1) * √s - (s - 1) := by ring
  by_cases lG : HasLeaf G v <;> by_cases lH : HasLeaf H w
  · obtain ⟨g, g1, g2, g3, g4⟩ := leafH lH
    obtain ⟨h, h1, h2, h3, h4⟩ := leafG lG
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := both_algebra (a := s - 1) (b := t - 1) (g := g) (h := h)
      (X := X) (Y := Y) (u := √s) (by linarith) (by linarith) r2 sq (by exact_mod_cast g1)
      (by exact_mod_cast h1) (g2.trans sS) (h2.trans sT) dS dT (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) g3 h3 b2
    have hts : t = s := by exact_mod_cast (by linarith : (t : ℝ) = s)
    have hgh : h = g := by exact_mod_cast c3.trans c2.symm
    have hsg : s = g ^ 2 := by
      have : (s : ℝ) = g ^ 2 := by rw [c2, pow_two, r1]
      exact_mod_cast this
    subst hgh
    refine ⟨hts, h, h1, hsg, starCl_of_eq h1 (by omega) h4 ?_ ?_, starCl_of_eq h1 (by omega) g4 ?_ ?_⟩
    · have : ((∑ x ∈ nonN G v, dIn G (nonN G v) x : ℕ) : ℝ) + 2 * G.degree v =
        2 * G.edgeFinset.card := by rw [c4]; ring
      exact_mod_cast this
    · have : ((h - 1 : ℕ) : ℝ) * ((∑ x ∈ nonN G v, dIn G (nonN G v) x : ℕ) + (nonN G v).card) =
        (nonN G v).card * (nonN G v).card := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, cSr]; exact c7
      exact_mod_cast this
    · have : ((∑ x ∈ nonN H w, dIn H (nonN H w) x : ℕ) : ℝ) + 2 * H.degree w =
        2 * H.edgeFinset.card := by rw [c5]; ring
      exact_mod_cast this
    · have : ((h - 1 : ℕ) : ℝ) * ((∑ x ∈ nonN H w, dIn H (nonN H w) x : ℕ) + (nonN H w).card) =
        (nonN H w).card * (nonN H w).card := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, cTr]; exact c6
      exact_mod_cast this
  · exfalso
    obtain ⟨h, h1, h2, h3, -⟩ := leafG lG
    have q := nlH lH
    have h1' : (2 : ℝ) ≤ h := by exact_mod_cast h1
    have k1 : (s - 1 : ℝ) * h ≤ (t - 1) * h := by gcongr
    have k2 : (s - 1 : ℝ) * (s - 1) ≤ (h - 1) * (X + (s - 1)) :=
      h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have := single_algebra (a := s - 1) (c := s - 1) (g := h) (X := Y - (n - t)) (Y := X)
      (u := √s) (by linarith) le_rfl (by linarith) sq (by linarith) X0 k2 (by linarith)
    linarith
  · exfalso
    obtain ⟨g, g1, g2, g3, -⟩ := leafH lH
    have q := nlG lG
    have g1' : (2 : ℝ) ≤ g := by exact_mod_cast g1
    have k2 : (t - 1 : ℝ) * (t - 1) ≤ (g - 1) * (Y + (t - 1)) :=
      g3.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have := single_algebra (a := s - 1) (c := t - 1) (g := g) (X := X - (n - s)) (Y := Y)
      (u := √s) (by linarith) (by linarith) (by linarith) sq (by linarith) Y0 k2 (by linarith)
    linarith
  · exfalso
    have q1 := nlG lG
    have q2 := nlH lH
    have q3 : 0 ≤ ∑ x ∈ nonN G v, (G.degree x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have q4 : 0 ≤ ∑ x ∈ nonN H w, (H.degree x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith

end

end ZakGraphPacking
