import Conjectures.YanPengDisjointUnions.Comparable
import Conjectures.YanPengDisjointUnions.Large
import Conjectures.YanPengDisjointUnions.SmallSplit
import Conjectures.YanPengDisjointUnions.Lagrange

/-!
# The splitting theorem
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

/-- The splitting theorem for scaled weightings. -/
theorem split_core {r : ℕ} (hr : 3 ≤ r) : ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : ℝ) (w : V → ℝ) (E : Finset (Finset V)) (a b : ℕ), r ≤ a → a ≤ b → N₀ ≤ a + b - 1 →
      Cfg r ((a + b - 1 : ℕ) : ℝ) P w E →
      ((∀ i, w i = 0 ∨ w i = 1) ∧ QQ r ((a + b - 1 : ℕ) : ℝ) w E univ = 0) ∨
        ∃ A B : Finset V, Disjoint A B ∧ Dense r E A ((a - 1 : ℕ) : ℝ) ∧
          Dense r E B ((b - 1 : ℕ) : ℝ) := by
  obtain ⟨c₀, N1, hc₀, -, hest⟩ := estimates' hr
  obtain ⟨K, hK, hlarge⟩ := split_large hr hc₀
  obtain ⟨p₀, hp₀, hsmall⟩ := split_small hr hK.le hc₀
  obtain ⟨N2, hcomp⟩ := split_comparable hr hp₀ (by positivity : 0 ≤ K / p₀) hc₀
  refine ⟨⌈N1⌉₊ + ⌈N2⌉₊ + r, by omega, ?_⟩
  intro V _ _ P w E a b ha hab hN h
  set N : ℝ := ((a + b - 1 : ℕ) : ℝ) with hNdef
  have hNR : ((⌈N1⌉₊ + ⌈N2⌉₊ + r : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hN
  push_cast at hNR
  have g1 := Nat.le_ceil N1
  have g2 := Nat.le_ceil N2
  have g3 : (0 : ℝ) ≤ ⌈N1⌉₊ := Nat.cast_nonneg _
  have g4 : (0 : ℝ) ≤ ⌈N2⌉₊ := Nat.cast_nonneg _
  have g5 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rcases hest N P w E h (by linarith) with h1 | hE
  · exact Or.inl h1
  right
  have hN0 : 0 < N := by linarith
  have hNe : N = a + b - 1 := by
    rw [hNdef, Nat.cast_sub (by omega)]; push_cast; ring
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  set p : ℝ := a / N with hp
  have hpN : p * N = a := by rw [hp]; field_simp
  have hp0 : 0 < p := by positivity
  have hp3 : p ≤ 2 / 3 := by
    rw [hp, div_le_iff₀ hN0]; linarith
  have e1 : ((a - 1 : ℕ) : ℝ) = p * N - 1 := by rw [hpN, Nat.cast_sub (by omega)]; simp
  have e2 : ((b - 1 : ℕ) : ℝ) = (1 - p) * N := by
    rw [sub_mul, hpN, hNe, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2]
  rcases le_total K (p * MM univ w) with h1 | h1
  · exact hlarge N P w E p h hE hp0 hp3 h1
  rcases le_total p p₀ with h2 | h2
  · exact hsmall N P w E a p h hE ha hpN.symm h2 h1
  · refine hcomp N P w E p (by linarith) h hE ?_ h2 hp3
    rw [le_div_iff₀ hp₀]
    have := mul_le_mul_of_nonneg_left h2 hE.M0.le
    linarith

theorem Dp_eq_prod (r : ℕ) (δ : ℝ) : Dp r δ = ∏ i ∈ range r, (1 - (i : ℝ) * δ) := by
  induction r with
  | zero => simp [Dp]
  | succ r ih => rw [Dp_succ, prod_range_succ, ih]

theorem dval_eq_Dp {r q : ℕ} (h : r ≤ q + 1) (hq : 0 < q) : dval r q = Dp r (1 / q) := by
  rw [Dp_eq_prod]
  rcases Nat.lt_or_ge q r with h1 | h1
  · have hr : r = q + 1 := by omega
    rw [dval_eq_zero h1]
    symm
    refine prod_eq_zero (i := q) (by rw [mem_range]; omega) ?_
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp; ring
  · rw [dval_eq_prod h1 hq]
    exact prod_congr rfl fun i _ => by ring

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edges not present. -/
def missing (r : ℕ) (G : Finset (Finset V)) : Finset (Finset V) :=
  (powersetCard r univ).filter (fun e => e ∉ G)

theorem II_sub_missing {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) (A : Finset V)
    (y : V → ℝ) : II r A y - r.factorial * ∑ e ∈ (missing r G).filter (fun e => e ⊆ A), ∏ i ∈ e, y i =
      lagPoly r (G.filter (fun e => e ⊆ A)) y := by
  have h : esym r A y = ∑ e ∈ G.filter (fun e => e ⊆ A), ∏ i ∈ e, y i +
      ∑ e ∈ (missing r G).filter (fun e => e ⊆ A), ∏ i ∈ e, y i := by
    unfold esym
    rw [← sum_filter_add_sum_filter_not (powersetCard r A) (fun e => e ∈ G)]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext e; simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hG e h.1⟩, h.1⟩⟩
    · refine sum_congr ?_ fun _ _ => rfl
      ext e; simp only [missing, mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
  unfold II lagPoly; rw [h]; ring

theorem link_missing {r : ℕ} (hr : 1 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G) (i : V)
    (y : V → ℝ) : II (r - 1) (univ.erase i) y -
      (r - 1).factorial * ∑ e ∈ (missing r G).filter (fun e => i ∈ e), ∏ k ∈ e.erase i, y k =
        link r G i y := by
  have h : esym (r - 1) (univ.erase i) y =
      ∑ e ∈ (powersetCard r univ).filter (fun e => i ∈ e), ∏ k ∈ e.erase i, y k := by
    unfold esym
    refine sum_nbij' (fun S => insert i S) (fun e => e.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powersetCard] at hS
      have hi : i ∉ S := fun h => (mem_erase.1 (hS.1 h)).1 rfl
      rw [mem_filter, mem_powersetCard]
      exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hi, hS.2]; omega⟩, mem_insert_self _ _⟩
    · intro e he
      rw [mem_filter, mem_powersetCard] at he
      rw [mem_powersetCard]
      exact ⟨erase_subset_erase i (subset_univ e), by rw [card_erase_of_mem he.2, he.1.2]⟩
    · intro S hS
      rw [mem_powersetCard] at hS
      exact erase_insert fun h => (mem_erase.1 (hS.1 h)).1 rfl
    · intro e he
      exact insert_erase (mem_filter.1 he).2
    · intro S hS
      rw [mem_powersetCard] at hS
      rw [erase_insert fun h => (mem_erase.1 (hS.1 h)).1 rfl]
  have h2 : ∑ e ∈ (powersetCard r univ).filter (fun e => i ∈ e), ∏ k ∈ e.erase i, y k =
      ∑ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, y k +
        ∑ e ∈ (missing r G).filter (fun e => i ∈ e), ∏ k ∈ e.erase i, y k := by
    rw [← sum_filter_add_sum_filter_not _ (fun e => e ∈ G)]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext e; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hG e h.1, h.2⟩, h.1⟩⟩
    · refine sum_congr ?_ fun _ _ => rfl
      ext e; simp only [missing, mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
  unfold II link; rw [h, h2]; ring

theorem lagPoly_scale {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) (c : ℝ) (y : V → ℝ) :
    lagPoly r G (fun i => c * y i) = c ^ r * lagPoly r G y := by
  unfold lagPoly
  have : ∀ e ∈ G, ∏ i ∈ e, c * y i = c ^ r * ∏ i ∈ e, y i := fun e he => by
    rw [prod_mul_distrib, prod_const, hG e he]
  rw [sum_congr rfl this, ← mul_sum]; ring

/-- An optimal weighting gives a configuration. -/
theorem cfg_of_max {r N : ℕ} (hr : 3 ≤ r) (hN : r ≤ N) {G : Finset (Finset V)}
    (hG : IsUniform r G) {x : V → ℝ} (hx : x ∈ simplex V)
    (hmax : IsMaxOn (lagPoly r G) (simplex V) x) (hP : dval r N ≤ lagPoly r G x) :
    Cfg r (N : ℝ) (lagPoly r G x) (fun i => N * x i) (missing r G) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC := CC_ge hr
  have hlinkeq : ∀ i, 0 < x i → link r G i x = lagPoly r G x := by
    intro i hi
    refine le_antisymm ?_ (lagPoly_le_link_of_max (by omega) hG hx hmax hi)
    rw [← sum_mul_link (by omega) hG x]
    calc link r G i x = ∑ k, x k * link r G i x := by rw [← sum_mul, hx.2, one_mul]
      _ ≤ _ := sum_le_sum fun k _ => by
        rcases (hx.1 k).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (link_le_of_max (by omega) hG hx hmax h0 i) h0.le
  have hdP : Dp r (1 / N) ≤ lagPoly r G x := by
    rwa [dval_eq_Dp (by omega) (by omega)] at hP
  have hw0 : ∀ i, 0 ≤ N * x i := fun i => mul_nonneg hN0.le (hx.1 i)
  have hlinks : ∀ i, link r G i (fun i => N * x i) = N ^ (r - 1) * link r G i x := by
    intro i
    unfold link
    have : ∀ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, N * x k =
        N ^ (r - 1) * ∏ k ∈ e.erase i, x k := fun e he => by
      rw [mem_filter] at he
      rw [prod_mul_distrib, prod_const, card_erase_of_mem he.2, hG e he.1]
    rw [sum_congr rfl this, ← mul_sum]; ring
  refine ⟨hw0, ?_, ?_, ?_, ?_, ?_, hdP⟩
  · intro i
    rcases (hx.1 i).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; linarith
    have hx1 : x i ≤ 1 := by rw [← hx.2]; exact single_le_sum (fun j _ => hx.1 j) (mem_univ i)
    have h1 := link_missing (by omega) hG i x
    have h2 : 0 ≤ ((r - 1).factorial : ℝ) *
        ∑ e ∈ (missing r G).filter (fun e => i ∈ e), ∏ k ∈ e.erase i, x k :=
      mul_nonneg (by positivity) (sum_nonneg fun e _ => prod_nonneg fun k _ => hx.1 k)
    have h3 := II_le_pow (r - 1) (univ.erase i) (fun j _ => hx.1 j)
    have h4 : ∑ j ∈ univ.erase i, x j = 1 - x i := by
      rw [← hx.2, ← add_sum_erase univ x (mem_univ i)]; ring
    rw [h4] at h3
    have h5 : (1 - x i) ^ (r - 1) ≤ 1 - x i :=
      pow_le_of_le_one (by linarith) (by linarith) (by omega)
    have h6 := hlinkeq i h0
    have h7 := (Dp_bounds r (δ := 1 / N) (by positivity)
      (by rw [mul_one_div, div_le_one hN0]; exact_mod_cast hN)).2.2
    have h8 : x i ≤ CC r * (1 / N) := by unfold CC; linarith
    calc N * x i ≤ N * (CC r * (1 / N)) := by gcongr
      _ = CC r := by field_simp
  · unfold ss; rw [← mul_sum, hx.2, mul_one]
  · intro e he
    exact (mem_powersetCard.1 (mem_filter.1 he).1).2
  · have h1 := II_sub_missing hG univ (fun i => N * x i)
    rw [filter_true_of_mem (fun e _ => subset_univ _),
      filter_true_of_mem (fun e _ => subset_univ _), lagPoly_scale hG] at h1
    exact h1
  · intro i hi
    have hi' : 0 < x i := pos_of_mul_pos_right hi hN0.le
    rw [link_missing (by omega) hG, hlinks, hlinkeq i hi']

/-- A dense set has an induced subgraph with large Lagrangian. -/
theorem lagrangian_of_dense {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G)
    {A : Finset V} {u : ℝ} (h : Dense r (missing r G) A u) :
    Dp r (1 / u) < lagrangian r (G.filter (fun e => e ⊆ A)) := by
  obtain ⟨y, hy, hs, hlt⟩ := h
  rw [II_sub_missing hG] at hlt
  refine lt_of_lt_of_le hlt ?_
  have hG' : IsUniform r (G.filter (fun e => e ⊆ A)) := fun e he => hG e (mem_filter.1 he).1
  set z : V → ℝ := fun i => (1 / ss A y) * (if i ∈ A then y i else 0) with hz
  have hzs : z ∈ simplex V := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hz]; split_ifs
      · exact mul_nonneg (by positivity) (hy i)
      · simp
    · simp only [hz]; rw [← mul_sum, sum_ite_mem, univ_inter]
      change 1 / ss A y * ss A y = 1
      field_simp
  have h1 := lagPoly_le_lagrangian r (G.filter (fun e => e ⊆ A)) hzs
  refine le_trans (le_of_eq ?_) h1
  rw [hz, lagPoly_scale hG']
  have : lagPoly r (G.filter (fun e => e ⊆ A)) (fun i => if i ∈ A then y i else 0) =
      lagPoly r (G.filter (fun e => e ⊆ A)) y := by
    unfold lagPoly
    congr 1
    refine sum_congr rfl fun e he => prod_congr rfl fun i hi => ?_
    simp [(mem_filter.1 he).2 hi]
  rw [this, one_div, inv_pow]; field_simp

/-- **Splitting theorem.** Let `x` be an optimal weighting of an `r`-graph `G` whose Lagrangian is
at least that of the complete graph on `a + b - 1` vertices.  Either `x` is uniform on a clique
with `a + b - 1` vertices, or the support of `x` contains disjoint sets `A`, `B` on which the
Lagrangians exceed those of the complete graphs on `a - 1` and `b - 1` vertices. -/
theorem splitting {r : ℕ} (hr : 3 ≤ r) : ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ {V : Type} [Fintype V]
    [DecidableEq V] (G : Finset (Finset V)) (x : V → ℝ) (a b : ℕ), IsUniform r G →
      x ∈ simplex V → IsMaxOn (lagPoly r G) (simplex V) x → r ≤ a → r ≤ b → N₀ ≤ a + b - 1 →
      dval r (a + b - 1) ≤ lagPoly r G x →
      (∃ S : Finset V, S.card = a + b - 1 ∧ powersetCard r S ⊆ G ∧
        ∀ i, x i = if i ∈ S then 1 / ((a + b - 1 : ℕ) : ℝ) else 0) ∨
      ∃ A B : Finset V, Disjoint A B ∧ (∀ i ∈ A, 0 < x i) ∧ (∀ i ∈ B, 0 < x i) ∧
        dval r (a - 1) < lagrangian r (G.filter (fun e => e ⊆ A)) ∧
        dval r (b - 1) < lagrangian r (G.filter (fun e => e ⊆ B)) := by
  obtain ⟨N₀, hN₀, hcore⟩ := split_core hr
  refine ⟨N₀, hN₀, ?_⟩
  intro V _ _ G x a b hG hx hmax ha hb hN hP
  -- restrict to the support
  set S := univ.filter (fun i => 0 < x i) with hS
  set G' := G.filter (fun e => e ⊆ S) with hG'
  have hGu : IsUniform r G' := fun e he => hG e (mem_filter.1 he).1
  have hle : ∀ y ∈ simplex V, lagPoly r G' y ≤ lagPoly r G y := fun y hy => by
    unfold lagPoly
    refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
      (by positivity)
    exact fun e _ _ => prod_nonneg fun i _ => hy.1 i
  have heq : lagPoly r G' x = lagPoly r G x := by
    unfold lagPoly
    congr 1
    refine sum_subset (filter_subset _ _) fun e he he' => ?_
    have : ¬ e ⊆ S := fun h => he' (mem_filter.2 ⟨he, h⟩)
    obtain ⟨i, hi, hiS⟩ := not_subset.1 this
    refine prod_eq_zero hi (le_antisymm ?_ (hx.1 i))
    rw [hS, mem_filter] at hiS
    push Not at hiS
    exact hiS (mem_univ i)
  have hmax' : IsMaxOn (lagPoly r G') (simplex V) x := fun y hy => by
    change lagPoly r G' y ≤ lagPoly r G' x
    rw [heq]; exact (hle y hy).trans (hmax hy)
  have hcfg := cfg_of_max hr (hN₀.trans hN) hGu hx hmax' (by rw [heq]; exact hP)
  have hNpos : 0 < a + b - 1 := by omega
  have hN0 : (0 : ℝ) < ((a + b - 1 : ℕ) : ℝ) := by exact_mod_cast hNpos
  -- conclusion from dense sets
  have finish : ∀ A : Finset V, ∀ t : ℕ, r ≤ t → Dense r (missing r G') A ((t - 1 : ℕ) : ℝ) →
      dval r (t - 1) < lagrangian r (G.filter (fun e => e ⊆ A ∩ S)) := by
    intro A t ht hd
    have h1 := lagrangian_of_dense hGu hd
    rw [← dval_eq_Dp (by omega) (by omega)] at h1
    have : G'.filter (fun e => e ⊆ A) = G.filter (fun e => e ⊆ A ∩ S) := by
      ext e; simp only [hG', mem_filter, subset_inter_iff]; tauto
    rwa [this] at h1
  have hpos : ∀ A : Finset V, ∀ i ∈ A ∩ S, 0 < x i := fun A i hi =>
    (mem_filter.1 (mem_inter.1 hi).2).2
  have hdis : ∀ A B : Finset V, Disjoint A B → Disjoint (A ∩ S) (B ∩ S) := fun A B h =>
    h.mono inter_subset_left inter_subset_left
  have uniform : ((∀ i, ((a + b - 1 : ℕ) : ℝ) * x i = 0 ∨ ((a + b - 1 : ℕ) : ℝ) * x i = 1) ∧
      QQ r ((a + b - 1 : ℕ) : ℝ) (fun i => ((a + b - 1 : ℕ) : ℝ) * x i) (missing r G') univ = 0) →
      ∃ S : Finset V, S.card = a + b - 1 ∧ powersetCard r S ⊆ G ∧
        ∀ i, x i = if i ∈ S then 1 / ((a + b - 1 : ℕ) : ℝ) else 0 := by
    rintro ⟨h1, h2⟩
    have hxi : ∀ i, x i = if i ∈ S then 1 / ((a + b - 1 : ℕ) : ℝ) else 0 := by
      intro i
      split_ifs with hi
      · have hi' := (mem_filter.1 hi).2
        rcases h1 i with h | h
        · rcases mul_eq_zero.1 h with h | h <;> linarith
        · rw [eq_div_iff hN0.ne']; linarith
      · rw [hS, mem_filter] at hi
        push Not at hi
        exact le_antisymm (hi (mem_univ i)) (hx.1 i)
    refine ⟨S, ?_, ?_, hxi⟩
    · have h3 := hx.2
      rw [sum_congr rfl fun i _ => hxi i, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        mul_one_div, div_eq_one_iff_eq hN0.ne'] at h3
      exact_mod_cast h3
    · intro e he
      rw [mem_powersetCard] at he
      by_contra hc
      have he' : e ∈ missing r G' := by
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, he.2⟩, fun h => ?_⟩
        exact hc (mem_filter.1 h).1
      unfold QQ at h2
      rw [pol_ind, filter_true_of_mem (fun e _ => subset_univ _)] at h2
      have h3 := (sum_eq_zero_iff_of_nonneg (fun e _ => ell_nonneg hr hN0 hcfg.w0 e)).1 h2 e he'
      have h4 : 0 < ell r ((a + b - 1 : ℕ) : ℝ) (fun i => ((a + b - 1 : ℕ) : ℝ) * x i) e := by
        have hC := CC_ge hr
        have : 0 < ∏ i ∈ e, (((a + b - 1 : ℕ) : ℝ) * x i) :=
          prod_pos fun i hi => mul_pos hN0 (mem_filter.1 (he.1 hi)).2
        unfold ell; positivity
      linarith
  rcases le_total a b with hab | hab
  · rcases hcore _ _ _ a b ha hab hN hcfg with h | ⟨A, B, h1, h2, h3⟩
    · exact Or.inl (uniform h)
    · exact Or.inr ⟨A ∩ S, B ∩ S, hdis A B h1, hpos A, hpos B, finish A a ha h2, finish B b hb h3⟩
  · have hcomm : a + b - 1 = b + a - 1 := congrArg (· - 1) (Nat.add_comm a b)
    rcases hcore _ _ _ b a hb hab (hcomm ▸ hN) (hcomm ▸ hcfg) with h | ⟨B, A, h1, h2, h3⟩
    · refine Or.inl (uniform ?_)
      rw [← hcomm] at h; exact h
    · exact Or.inr ⟨A ∩ S, B ∩ S, hdis A B h1.symm, hpos A, hpos B, finish A a ha h3,
        finish B b hb h2⟩

end YanPengDisjointUnions
