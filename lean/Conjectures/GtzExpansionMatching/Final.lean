/-
Lemma 7 (the cleaned blow-up structure) and the final embedding step of the upper bound.
-/
import Conjectures.GtzExpansionMatching.Cleaning

namespace GtzExpansionMatching

open Finset
open Filter (atTop eventually_ge_atTop Tendsto)
open scoped Topology

variable {r k s : ℕ}
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma cast_card_sdiff_of_subset {W : Type*} [DecidableEq W] {A B : Finset W} (h : A ⊆ B) :
    ((B \ A).card : ℝ) = B.card - A.card := by
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

/-- The upper estimate for the degree in `E₂*`, divided by `C(N-1, d)`, when `e_d(x) ≤ e`. -/
noncomputable def degF (q d : ℕ) (e τ : ℝ) : ℝ :=
  (e * (1 / q + τ) ^ d + 2 * τ) * (1 + τ) * d.factorial + τ

lemma degF_zero (q d : ℕ) (e : ℝ) : degF q d e 0 = e * d.factorial / (q : ℝ) ^ d := by
  simp only [degF, add_zero, mul_zero, one_div, inv_pow, mul_one]
  ring

lemma degF_mono {q d : ℕ} {e e' τ : ℝ} (h : e ≤ e') (hτ : 0 ≤ τ) :
    degF q d e τ ≤ degF q d e' τ := by
  unfold degF
  gcongr

lemma continuous_degF (q d : ℕ) (e : ℝ) : Continuous (degF q d e) := by
  unfold degF
  fun_prop

/-- `β = C(q-1, d) d! / q^d` with `q = k - 2`, `d = r - 2`. -/
lemma bet_eq (hr : 3 ≤ r) (hk : r < k) :
    bet r k = (k - 2 - 1).choose (r - 2) * (r - 2).factorial / ((k - 2 : ℕ) : ℝ) ^ (r - 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = k - 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = r - 2 := ⟨_, rfl⟩
  have h1 : r - 1 = d + 1 := by omega
  have h2 := Nat.add_one_mul_choose_eq (q - 1) d
  rw [show q - 1 + 1 = q by omega] at h2
  have h3 : (q : ℝ) * (q - 1).choose d = q.choose (d + 1) * (d + 1) := by exact_mod_cast h2
  have hq0 : (q : ℝ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  rw [bet, ← hq, ← hd, h1, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  linear_combination -h3

lemma choose_mul_factorial_le_pow {q d : ℕ} (hd : 1 ≤ d) (hdq : d ≤ q - 1) :
    ((q - 1).choose (d - 1) : ℝ) * d.factorial ≤ (q : ℝ) ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := Nat.choose_le_pow_div (α := ℝ) e (q - 1)
  rw [le_div_iff₀ (by exact_mod_cast e.factorial_pos)] at h
  have h1 : ((q - 1 : ℕ) : ℝ) ^ e ≤ (q : ℝ) ^ e :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le q 1) _
  have h2 : ((e + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (show e + 1 ≤ q by omega)
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  have h3 := mul_le_mul (h.trans h1) h2 (by positivity) (by positivity)
  linarith only [h3]

/-- The properties of the cleaned blow-up structure on `C = V(C*) \ (B ∪ Z)` with partition
`g`. -/
structure Blowup {W : Type} [Fintype W] [DecidableEq W] (r : ℕ) (L : Fin s → Finset (Finset W))
    (M K q ν : ℕ) (β θ : ℝ) (C : Finset W) (g : W → Fin q) : Prop where
  large : ∀ j, (Fintype.card W : ℝ) / (2 * q) ≤ (C.filter fun x => g x = j).card
  clean : ∀ v ∈ C, ∀ j, j ≠ g v → ∀ Q : Finset W,
    (∀ x ∈ Q, x ∈ C ∧ g x = j ∧ ¬(Γ r L M K).Adj v x) →
    (Q.card : ℝ) ≤ 2 * θ * (C.filter fun x => g x = j).card
  low : ∀ v ∈ C, ((univ.filter fun a => (dv L a v : ℝ)
      < β / 2 * (Fintype.card W - 1).choose (r - 2)).card : ℝ) ≤ s / (10 * ν)

set_option maxHeartbeats 600000 in
-- a long counting argument
omit [DecidableRel G.Adj] in
open scoped Classical in
/-- **Lemma 7** (cleaned blow-up structure). -/
theorem lemma7 (hr : 3 ≤ r) (hk : r < k) {K M ν q : ℕ} (hq : q = k - 2) (hν : 1 ≤ ν)
    {τ c3 θ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8)
    (hτθ : τ ≤ θ / (40 * (q : ℝ) ^ 2)) (hc31 : c3 ≤ 1 / 2)
    (hc3θ : c3 * (q - 1).choose (r - 2 - 1) ≤ θ / 3)
    (hκ : degF q (r - 2) (q.choose (r - 2)) τ
        - q.choose (r - 2) * (r - 2).factorial / (q : ℝ) ^ (r - 2)
      ≤ θ * (r - 2).factorial / (6 * (q : ℝ) ^ (r - 2)))
    (hF : degF q (r - 2) ((q - 1).choose (r - 2) + c3 * (q - 1).choose (r - 2 - 1)) τ
      ≤ bet r k + bet r k / (100 * ν))
    (hsK : 6 * (q : ℝ) ^ (r - 2) * K ≤ θ * (r - 2).factorial * s)
    (hsK' : 40 * (ν : ℝ) * K ≤ bet r k * s) :
    ∀ᶠ N : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W = N → ∀ L : Fin s → Finset (Finset W), Clean G r k L → 1 ≤ s →
      ∀ f : W → Fin q,
        (∀ i, |((part f i).card : ℝ) - N / q| ≤ τ * N) →
        (pr univ univ (fun x y => ¬((Γ r L M K).Adj x y ↔ f x ≠ f y)) : ℝ)
          ≤ 2 * τ * (N : ℝ) ^ 2 →
        ((Bset r L M K τ ∪ Zset r L M K τ c3 f).card : ℝ) ≤ τ * N →
        ∃ g : W → Fin q,
          Blowup r L M K q ν (bet r k) θ (univ \ (Bset r L M K τ ∪ Zset r L M K τ c3 f)) g := by
  have hβ := bet_pos hr hk
  have hβq := bet_eq hr hk
  set β := bet r k with hβd
  rw [← hq] at hβq
  obtain ⟨d, hd⟩ : ∃ d, d = r - 2 := ⟨_, rfl⟩
  rw [← hd] at hc3θ hκ hF hsK hβq
  have hd1 : 1 ≤ d := by omega
  have hdq : d ≤ q - 1 := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hτq : τ * (40 * (q : ℝ) ^ 2) ≤ θ := by
    rwa [le_div_iff₀ (by positivity)] at hτθ
  have hτ2q : τ ≤ 1 / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (q : ℝ) ≤ (q : ℝ) ^ 2 := le_self_pow₀ hq1R two_ne_zero
    have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
    have h3 := mul_nonneg hτ.le (sq_nonneg (q : ℝ))
    linarith only [hτq, hθ1, h2, h3]
  filter_upwards [eventually_ge_atTop 1,
    eventually_le_choose_pred d (show 0 < τ / 2 by positivity),
    eventually_mul_le_pow (12 * d.factorial * ((d : ℕ) * M + 1) / β) (r - 3)]
    with N hN1 hcho hsmall
  intro W _ _ hW L hL hs1 f hbal hsd hBZ
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  set C' : ℝ := ((N - 1).choose d : ℝ) with hC'
  have hC'l : (N : ℝ) ^ d ≤ (1 + τ) * d.factorial * C' := by
    rw [div_le_iff₀ hfac] at hcho
    have h1 : (1 : ℝ) ≤ (1 - τ / 2) * (1 + τ) := by nlinarith only [hτ, hτ1]
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (N : ℝ) ^ d by positivity)
    have h3 := mul_le_mul_of_nonneg_left hcho (show (0 : ℝ) ≤ 1 + τ by positivity)
    linarith only [h2, h3]
  have hC'0 : 0 < C' := by
    have : (0 : ℝ) < (N : ℝ) ^ d := by positivity
    exact pos_of_mul_pos_right (this.trans_le hC'l) (by positivity)
  set H := Γ r L M K with hH
  set B := Bset r L M K τ with hB
  set Z := Zset r L M K τ c3 f with hZ
  set C := univ \ (B ∪ Z) with hC
  have hpart : ∀ j : Fin q, (N : ℝ) / (2 * q) ≤ (part f j).card := card_part_ge hq1 hτ2q hbal
  have hpart0 : ∀ j : Fin q, (0 : ℝ) < (part f j).card := fun j =>
    lt_of_lt_of_le (by positivity) (hpart j)
  set x : W → Fin q → ℝ := fun v j => ((nb H f v j).card : ℝ) / (part f j).card with hx
  have hx0 : ∀ v j, 0 ≤ x v j := fun v j => by rw [hx]; positivity
  have hx1 : ∀ v j, x v j ≤ 1 := fun v j => by
    simp only [hx]
    rw [div_le_one (hpart0 j)]
    exact_mod_cast card_le_card (nb_subset H f v j)
  have hxeq : ∀ v j, ((nb H f v j).card : ℝ) = x v j * (part f j).card := fun v j => by
    simp only [hx]
    rw [div_mul_cancel₀ _ (hpart0 j).ne']
  -- the new partition
  let Small : W → Fin q → Prop := fun v j => x v j < c3
  let g : W → Fin q := fun v => if h : ∃ j, Small v j then h.choose else f v
  have hsmallv : ∀ v ∈ C, Small v (g v) := by
    intro v hv
    have hv' := (mem_sdiff.1 hv).2
    rw [mem_union, not_or] at hv'
    have h : ∃ j, Small v j := by
      by_contra h
      push Not at h
      refine hv'.2 (mem_filter.2 ⟨mem_univ _, hv'.1, fun j => ?_⟩)
      rw [← hH, hxeq]
      exact mul_le_mul_of_nonneg_right (not_lt.1 (h j)) (Nat.cast_nonneg _)
    simp only [g, dite_eq_left h]
    exact h.choose_spec
  -- bounds on the degree in `E₂*`
  have hlow : ∀ v, (β - K / s) * C' ≤ (((E2 r L K).filter fun e => v ∈ e).card : ℝ) := by
    intro v
    have h1 := hL.degree v
    rw [hW, ← hd, ← hC'] at h1
    have h2 := (Nat.cast_le (α := ℝ)).2 (wd_le (r := r) (L := L) K v)
    rw [hW, ← hd] at h2
    push_cast at h2
    rw [← hC'] at h2
    refine le_of_mul_le_mul_left ?_ hsR
    have e : (s : ℝ) * ((β - K / s) * C') = s * β * C' - K * C' := by
      field_simp
    linarith only [h1, h2, e]
  have hup : ∀ v ∈ C, (((E2 r L K).filter fun e => v ∈ e).card : ℝ)
      ≤ degF q d (esym d (x v)) τ * C' := by
    intro v hv
    have hv' := (mem_sdiff.1 hv).2
    rw [mem_union, not_or] at hv'
    have h1 := card_E2_containing_le (L := L) (M := M) (K := K) (τ := τ) hr hq1 hτ.le hW hN1 v f
      hbal hsd hv'.1 (x v) (hx0 v) (hxeq v)
    rw [← hd, ← hC'] at h1
    have he : 0 ≤ esym d (x v) := sum_nonneg fun J _ => prod_nonneg fun j _ => hx0 v j
    have h2 := mul_le_mul_of_nonneg_left hC'l
      (show 0 ≤ esym d (x v) * (1 / q + τ) ^ d + 2 * τ by positivity)
    unfold degF
    linarith only [h1, h2]
  have hclean : ∀ v ∈ C, ∀ j, j ≠ g v → 1 - x v j ≤ θ := by
    intro v hv j hj
    have h1 := (hlow v).trans (hup v hv)
    have h2 := le_of_mul_le_mul_right h1 hC'0
    have h3 := degF_mono (q := q) (d := d) (esym_le_choose (d := d) (hx0 v) (hx1 v)) hτ.le
    have h4 : degF q d (esym d (x v)) τ ≤ esym d (x v) * d.factorial / (q : ℝ) ^ d
        + θ * d.factorial / (6 * (q : ℝ) ^ d) := by
      refine le_trans ?_ (add_le_add le_rfl hκ)
      have h5 := esym_le_choose (d := d) (hx0 v) (hx1 v)
      have h6 : (1 / (q : ℝ)) ^ d ≤ (1 / q + τ) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hτ]) _
      have h7 := mul_le_mul_of_nonneg_left h6
        (show 0 ≤ (q.choose d - esym d (x v)) * (1 + τ) * d.factorial by
          have : 0 ≤ (q.choose d : ℝ) - esym d (x v) := by linarith only [h5]
          positivity)
      have h8 : (q.choose d - esym d (x v)) * (1 / (q : ℝ)) ^ d * d.factorial
          ≤ (q.choose d - esym d (x v)) * (1 + τ) * d.factorial * (1 / (q : ℝ)) ^ d := by
        have : 0 ≤ (q.choose d - esym d (x v)) * (1 / (q : ℝ)) ^ d * d.factorial := by
          have : 0 ≤ (q.choose d : ℝ) - esym d (x v) := by linarith only [h5]
          positivity
        nlinarith only [this, hτ]
      have e : ∀ y : ℝ, y * d.factorial / (q : ℝ) ^ d = y * (1 / (q : ℝ)) ^ d * d.factorial := by
        intro y; rw [one_div, inv_pow]; ring
      rw [e, e]
      unfold degF
      linarith only [h7, h8]
    have h9 : (q - 1).choose d - θ / 3 ≤ esym d (x v) := by
      have h10 := h2.trans h4
      rw [hβq] at h10
      have e : ∀ y : ℝ, y * d.factorial / (q : ℝ) ^ d = y * (d.factorial / (q : ℝ) ^ d) :=
        fun y => mul_div_assoc _ _ _
      have e' : θ * d.factorial / (6 * (q : ℝ) ^ d) = θ / 6 * (d.factorial / (q : ℝ) ^ d) := by
        field_simp
      have h11 : (K : ℝ) / s ≤ θ / 6 * (d.factorial / (q : ℝ) ^ d) := by
        rw [← e', div_le_div_iff₀ hsR (by positivity)]
        linarith only [hsK]
      rw [e, e, e'] at h10
      have hpos : 0 < (d.factorial : ℝ) / (q : ℝ) ^ d := by positivity
      refine le_of_mul_le_mul_right ?_ hpos
      linarith only [h10, h11]
    have h12 := esym_le_of_small (d := d) (hx0 v) (hx1 v) hd1 hdq (Ne.symm hj)
    have h13 : x v (g v) * ((q - 1).choose (d - 1)) ≤ c3 * ((q - 1).choose (d - 1)) :=
      mul_le_mul_of_nonneg_right (hsmallv v hv).le (Nat.cast_nonneg _)
    linarith only [h9, h12, h13, hc3θ, hθ]
  -- moved vertices
  set Mv := C.filter fun v => g v ≠ f v with hMv
  have hMvc : (Mv.card : ℝ) ≤ 8 * q * τ * N := by
    set bp := (univ ×ˢ univ : Finset (W × W)).filter
      fun p => ¬(H.Adj p.1 p.2 ↔ f p.1 ≠ f p.2) with hbp
    have hbpc : (bp.card : ℝ) ≤ 2 * τ * (N : ℝ) ^ 2 := by
      refine le_trans (le_of_eq ?_) hsd
      rw [hbp, card_filter, sum_product, pr]
    have h1 : ∀ v ∈ Mv, (N : ℝ) / (4 * q) ≤ (bp.filter fun p => p.1 = v).card := by
      intro v hv
      obtain ⟨hvC, hne⟩ := mem_filter.1 hv
      set Q := part f (g v) \ nb H f v (g v) with hQ
      have h2 : (N : ℝ) / (4 * q) ≤ Q.card := by
        have h3 := (cast_card_sdiff_of_subset (nb_subset H f v (g v))).symm
        rw [← hQ, hxeq] at h3
        have h4 : x v (g v) ≤ 1 / 2 := (hsmallv v hvC).le.trans hc31
        have h5 := mul_le_mul_of_nonneg_right h4 (hpart0 (g v)).le
        have h6 := hpart (g v)
        have e : (N : ℝ) / (4 * q) = N / (2 * q) / 2 := by ring
        linarith only [h3, h5, h6, e]
      refine h2.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun y => (v, y)) (fun y hy => ?_)
        fun a _ b _ h => (Prod.ext_iff.1 h).2))
      rw [mem_coe, hQ, mem_sdiff] at hy
      have hfy : f y = g v := (mem_filter.1 hy.1).2
      have hn : ¬H.Adj v y := fun h => hy.2 (mem_filter.2 ⟨mem_univ _, hfy, h⟩)
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩,
        fun h => hn (h.2 ?_)⟩, rfl⟩)
      show f v ≠ f y
      rw [hfy]; exact hne.symm
    have h2 := card_nsmul_le_sum Mv (fun v => ((bp.filter fun p => p.1 = v).card : ℝ)) _ h1
    rw [nsmul_eq_mul] at h2
    have h3 : ∑ v ∈ Mv, (bp.filter fun p => p.1 = v).card ≤ bp.card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    have h4 : (Mv.card : ℝ) * (N / (4 * q)) ≤ bp.card :=
      h2.trans (by rw [← Nat.cast_sum]; exact Nat.cast_le.2 h3)
    have h5 := h4.trans hbpc
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < N / (4 * q) by positivity)
    have e : 8 * q * τ * N * (N / (4 * q)) = 2 * τ * (N : ℝ) ^ 2 := by
      field_simp; ring
    linarith only [h5, e]
  set P : Fin q → Finset W := fun j => C.filter fun y => g y = j with hP
  have hshift : ((8 * q + 1) * τ * N : ℝ) ≤ N / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (8 * (q : ℝ) + 1) * (2 * q) ≤ 40 * (q : ℝ) ^ 2 := by nlinarith only [hq1R]
    have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
    have h3 := mul_le_mul_of_nonneg_right (show τ * ((8 * q + 1) * (2 * q)) ≤ 1 by
      linarith only [h2, hτq, hθ1]) hNR.le
    linarith only [h3]
  have hPf : ∀ j, ((part f j).card : ℝ) ≤ (P j).card + (8 * q + 1) * τ * N := by
    intro j
    have h1 : part f j ⊆ P j ∪ Mv ∪ (B ∪ Z) := by
      intro y hy
      have hfy := (mem_filter.1 hy).2
      by_cases h : y ∈ B ∪ Z
      · exact mem_union_right _ h
      have hyC : y ∈ C := mem_sdiff.2 ⟨mem_univ _, h⟩
      refine mem_union_left _ ?_
      by_cases h' : g y = j
      · exact mem_union_left _ (mem_filter.2 ⟨hyC, h'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hyC, by rw [hfy]; exact h'⟩)
    have h2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h1).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    push_cast only [Nat.cast_add] at h2
    linarith only [h2, hMvc, hBZ]
  have hlarge : ∀ j, (N : ℝ) / (2 * q) ≤ (P j).card := by
    intro j
    have h1 := (abs_le.1 (hbal j)).1
    have h2 := hPf j
    have e : (N : ℝ) / q = N / (2 * q) + N / (2 * q) := by ring
    have h3 : τ * N ≤ (8 * q + 1) * τ * N - 8 * q * τ * N := le_of_eq (by ring)
    have h4 : ((8 * q + 2) * τ * N : ℝ) ≤ N / (2 * q) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : (8 * (q : ℝ) + 2) * (2 * q) ≤ 40 * (q : ℝ) ^ 2 := by nlinarith only [hq1R]
      have h6 := mul_le_mul_of_nonneg_left h5 hτ.le
      have h7 := mul_le_mul_of_nonneg_right (show τ * ((8 * q + 2) * (2 * q)) ≤ 1 by
        linarith only [h6, hτq, hθ1]) hNR.le
      linarith only [h7]
    have e2 : ((8 * q + 2) * τ * N : ℝ) = (8 * q + 1) * τ * N + τ * N := by ring
    linarith only [h1, h2, h4, e, e2]
  refine ⟨g, ⟨fun j => by rw [hW]; exact hlarge j, fun v hv j hj Q hQ => ?_, fun v hv => ?_⟩⟩
  · have h1 : Q ⊆ (part f j \ nb H f v j) ∪ Mv := by
      intro y hy
      obtain ⟨hyC, hgy, hn⟩ := hQ y hy
      by_cases hfy : f y = j
      · refine mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hfy⟩, fun h => ?_⟩)
        exact hn (mem_filter.1 h).2.2
      · exact mem_union_right _ (mem_filter.2 ⟨hyC, by rw [hgy]; exact Ne.symm hfy⟩)
    have h2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h1).trans (card_union_le _ _))
    push_cast only [Nat.cast_add] at h2
    rw [cast_card_sdiff_of_subset (nb_subset H f v j), hxeq] at h2
    have h3 := mul_le_mul_of_nonneg_right (hclean v hv j hj) (hpart0 j).le
    have h4 := mul_le_mul_of_nonneg_left (hPf j) hθ.le
    have h5 : θ * ((8 * q + 1) * τ * N) + 8 * q * τ * N ≤ θ * (N / (2 * q)) := by
      have h6 : θ * ((8 * q + 1) * τ) + 8 * q * τ ≤ (16 * q + 1) * τ := by
        have h7 := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith only [hθ1])
          (show 0 ≤ (8 * (q : ℝ) + 1) * τ by positivity)
        linarith only [h7]
      have h8 : (16 * (q : ℝ) + 1) * τ ≤ θ / (2 * q) := by
        rw [le_div_iff₀ (by positivity)]
        have h9 : (16 * (q : ℝ) + 1) * (2 * q) ≤ 40 * (q : ℝ) ^ 2 := by nlinarith only [hq1R]
        have h10 := mul_le_mul_of_nonneg_left h9 hτ.le
        linarith only [h10, hτq]
      have h11 := mul_le_mul_of_nonneg_right (h6.trans h8) hNR.le
      have e : θ / (2 * q) * N = θ * (N / (2 * q)) := by ring
      linarith only [h11, e]
    have h12 := mul_le_mul_of_nonneg_left (hlarge j) hθ.le
    show (Q.card : ℝ) ≤ 2 * θ * (P j).card
    linarith only [h2, h3, h4, h5, h12, hMvc]
  · rw [hW, ← hd, ← hC']
    set Lw := univ.filter fun a => (dv L a v : ℝ) < β / 2 * C' with hLw
    set F := E2 r L K with hF'
    have h1 : ∀ a, dv L a v
        ≤ (F.filter fun e => v ∈ e ∧ e ∈ L a).card + ((L a \ F).filter fun e => v ∈ e).card := by
      intro a
      refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
      rw [mem_filter] at he
      rw [mem_union, mem_filter, mem_filter, mem_sdiff]
      tauto
    have h2 : ∑ a, ((L a \ F).filter fun e => v ∈ e).card ≤ K * (N - 1).choose d := by
      set T := ((univ : Finset W).powersetCard (r - 1)).filter fun e => v ∈ e with hT
      have hTc : T.card ≤ (N - 1).choose d := by
        have := card_containing_le (univ : Finset W) (r - 1) v (mem_univ _)
        rwa [card_univ, hW, show r - 1 - 1 = d by omega] at this
      have e1 : ∀ a, (L a \ F).filter (fun e => v ∈ e) = (T \ F).filter fun e => e ∈ L a := by
        intro a
        ext e
        simp only [hT, mem_filter, mem_sdiff, mem_powersetCard, subset_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨⟨hL.uniform a e h1, h3⟩, h2⟩, h1⟩
        · rintro ⟨⟨⟨-, h3⟩, h2⟩, h1⟩
          exact ⟨⟨h1, h2⟩, h3⟩
      have e2 : ∑ a, ((L a \ F).filter fun e => v ∈ e).card = ∑ e ∈ T \ F, dg L e := by
        simp only [e1, card_filter, dg]
        exact sum_comm
      rw [e2]
      refine (sum_le_card_nsmul _ _ K fun e he => ?_).trans ?_
      · obtain ⟨heT, heF⟩ := mem_sdiff.1 he
        rw [hF', E2, mem_filter, not_and] at heF
        have := heF (mem_filter.1 heT).1
        omega
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans hTc)
    have h3 : (s : ℝ) * β * C' ≤ ∑ a, (dv L a v : ℝ) := by
      have h4 := hL.degree v
      rw [hW, ← hd, ← hC', wd_eq hL.uniform] at h4
      push_cast at h4
      exact h4
    set D := (F.filter fun e => v ∈ e).card with hD
    have h5 : (D : ℝ) ≤ (β + β / (100 * ν)) * C' := by
      have h6 := hup v hv
      have h7 : esym d (x v) ≤ (q - 1).choose d + c3 * (q - 1).choose (d - 1) := by
        obtain ⟨j, hj⟩ : ∃ j : Fin q, j ≠ g v := by
          have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 (by omega)
          exact exists_ne _
        have h8 := esym_le_of_small (d := d) (hx0 v) (hx1 v) hd1 hdq (Ne.symm hj)
        have h9 : x v (g v) * ((q - 1).choose (d - 1)) ≤ c3 * ((q - 1).choose (d - 1)) :=
          mul_le_mul_of_nonneg_right (hsmallv v hv).le (Nat.cast_nonneg _)
        linarith only [h8, h9, hx1 v j]
      exact h6.trans (mul_le_mul_of_nonneg_right ((degF_mono h7 hτ.le).trans hF) hC'0.le)
    have h10 : ∀ a, (dv L a v : ℝ) ≤ (if a ∈ Lw then β / 2 * C' else (D : ℝ)
        + (((L a \ F).filter fun e => v ∈ e).card : ℝ)) := by
      intro a
      split_ifs with ha
      · exact (mem_filter.1 ha).2.le
      · have h11 : (F.filter fun e => v ∈ e ∧ e ∈ L a).card ≤ D :=
          card_le_card fun e he => by
            rw [mem_filter] at he ⊢
            exact ⟨he.1, he.2.1⟩
        exact_mod_cast (h1 a).trans (Nat.add_le_add_right h11 _)
    have h12 : ∑ a, (dv L a v : ℝ)
        ≤ Lw.card * (β / 2 * C') + (s - Lw.card) * ((β + β / (100 * ν)) * C') + K * C' := by
      have h13 : ∀ a, (dv L a v : ℝ) ≤ (if a ∈ Lw then β / 2 * C' else (β + β / (100 * ν)) * C')
          + (((L a \ F).filter fun e => v ∈ e).card : ℝ) := by
        intro a
        refine (h10 a).trans ?_
        split_ifs
        · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        · exact add_le_add h5 le_rfl
      refine (sum_le_sum fun a _ => h13 a).trans ?_
      rw [sum_add_distrib, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        filter_univ_mem, filter_not, filter_univ_mem, ← compl_eq_univ_sdiff, card_compl,
        Fintype.card_fin, Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin s))]
      refine add_le_add le_rfl ?_
      have := (Nat.cast_le (α := ℝ)).2 h2
      push_cast only [Nat.cast_sum, Nat.cast_mul] at this
      exact this
    have h14 := le_of_mul_le_mul_right (show (s * β) * C'
        ≤ (Lw.card * (β / 2) + (s - Lw.card) * (β + β / (100 * ν)) + K) * C' by
      linarith only [h3, h12]) hC'0
    have hLwc : (0 : ℝ) ≤ Lw.card := Nat.cast_nonneg _
    have h15 : (Lw.card : ℝ) * (β / 2) ≤ s * (β / (100 * ν)) + K := by
      have h16 := mul_nonneg hLwc (show (0 : ℝ) ≤ β / (100 * ν) by positivity)
      linarith only [h14, h16]
    have h17 : (K : ℝ) ≤ s * β / (40 * ν) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hsK']
    refine le_of_mul_le_mul_right ?_ (show 0 < β / 2 by positivity)
    have h18 : (0 : ℝ) ≤ s * β / ν := by positivity
    have e1 : (s : ℝ) / (10 * ν) * (β / 2) = s * β / ν / 20 := by ring
    have e2 : (s : ℝ) * (β / (100 * ν)) = s * β / ν / 100 := by ring
    have e3 : (s : ℝ) * β / (40 * ν) = s * β / ν / 40 := by ring
    linarith only [h15, h17, h18, e1, e2, e3]

/-- Complete bipartite pieces of the pairs, and large further parts, chosen greedily: every
vertex of the new parts is adjacent to `Q` and to the other new parts. -/
lemma greedy_parts {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) {q ν : ℕ}
    (hν : 1 ≤ ν) (P : Fin q → Finset W) (i : Fin q) (Q0 : Finset W) (hQ0 : Q0.card ≤ 2 * ν)
    (g : W → Fin q) (hP : ∀ j, ∀ x ∈ P j, g x = j) (hQg : ∀ y ∈ Q0, g y = i)
    (hbig : ∀ j, 2 * ν ≤ (P j).card)
    (hnon : ∀ y j, g y ≠ j → (∃ l, y ∈ P l) → ∀ Q : Finset W,
      (∀ x ∈ Q, x ∈ P j ∧ ¬H.Adj y x) → (Q.card : ℝ) ≤ (P j).card / (4 * (q + 1) * ν))
    (hQP : ∀ y ∈ Q0, ∃ l, y ∈ P l) (S : Finset (Fin q)) (hS : i ∉ S) :
    ∃ Wf : Fin q → Finset W,
      (∀ j ∈ S, Wf j ⊆ P j ∧ (Wf j).card = ν ∧ ∀ x ∈ Wf j, ∀ y ∈ Q0, H.Adj y x) ∧
      ∀ j ∈ S, ∀ l ∈ S, j ≠ l → ∀ x ∈ Wf j, ∀ y ∈ Wf l, H.Adj x y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert j0 S hj0 ih =>
    rw [mem_insert, not_or] at hS
    obtain ⟨Wf, h1, h2⟩ := ih hS.2
    set Q := Q0 ∪ S.biUnion Wf with hQ
    have hQc : Q.card ≤ (q + 1) * ν := by
      have h3 : (S.biUnion Wf).card ≤ S.card * ν :=
        card_biUnion_le_card_mul _ _ _ fun j hj => (h1 j hj).2.1.le
      have h4 : S.card + 1 ≤ q := by
        have := card_le_univ (insert j0 S)
        rwa [card_insert_of_notMem hj0, Fintype.card_fin] at this
      have h5 := Nat.mul_le_mul_right ν h4
      have h6 := (card_union_le Q0 (S.biUnion Wf)).trans (Nat.add_le_add hQ0 h3)
      rw [← hQ] at h6
      linarith only [h5, h6]
    have hQm : ∀ y ∈ Q, g y ≠ j0 ∧ ∃ l, y ∈ P l := by
      intro y hy
      rcases mem_union.1 hy with hy | hy
      · exact ⟨by rw [hQg y hy]; exact hS.1, hQP y hy⟩
      · obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 hy
        have h3 := (h1 j hj).1 hyj
        refine ⟨?_, j, h3⟩
        rw [hP j y h3]
        exact fun h => hj0 (h ▸ hj)
    set cand := (P j0).filter fun x => ∀ y ∈ Q, H.Adj y x with hcand
    have hc : ν ≤ cand.card := by
      set bad := Q.biUnion fun y => (P j0).filter fun x => ¬H.Adj y x with hbad
      have h3 : P j0 ⊆ cand ∪ bad := by
        intro x hx
        by_cases h : ∀ y ∈ Q, H.Adj y x
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · push Not at h
          obtain ⟨y, hy, hn⟩ := h
          exact mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hx, hn⟩⟩)
      have h4 : (bad.card : ℝ) ≤ (P j0).card / 4 := by
        have h5 := (Nat.cast_le (α := ℝ)).2 (card_biUnion_le (s := Q)
          (t := fun y => (P j0).filter fun x => ¬H.Adj y x))
        rw [← hbad, Nat.cast_sum] at h5
        have h6 := sum_le_card_nsmul Q
          (fun y => (((P j0).filter fun x => ¬H.Adj y x).card : ℝ))
          ((P j0).card / (4 * (q + 1) * ν)) fun y hy =>
            hnon y j0 (hQm y hy).1 (hQm y hy).2 _ fun x hx => mem_filter.1 hx
        rw [nsmul_eq_mul] at h6
        have h7 : (Q.card : ℝ) ≤ (q + 1) * ν := by exact_mod_cast hQc
        have h8 := mul_le_mul_of_nonneg_right h7
          (show (0 : ℝ) ≤ (P j0).card / (4 * (q + 1) * ν) by positivity)
        have hνR : (ν : ℝ) ≠ 0 := by
          have : ν ≠ 0 := by omega
          exact_mod_cast this
        have e : ((q : ℝ) + 1) * ν * ((P j0).card / (4 * (q + 1) * ν)) = (P j0).card / 4 := by
          field_simp
        linarith only [h5, h6, h8, e]
      have h5 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h3).trans (card_union_le _ _))
      push_cast only [Nat.cast_add] at h5
      have h6 : (2 * ν : ℝ) ≤ (P j0).card := by exact_mod_cast hbig j0
      have h7 : (ν : ℝ) ≤ cand.card := by
        have : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
        linarith only [h4, h5, h6, this]
      exact_mod_cast h7
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hc
    have hne : ∀ j ∈ S, j ≠ j0 := fun j hj h => hj0 (h ▸ hj)
    have hTadj : ∀ x ∈ T, ∀ y ∈ Q, H.Adj y x := fun x hx => (mem_filter.1 (hT hx)).2
    refine ⟨Function.update Wf j0 T, fun j hj => ?_, fun j hj l hl hjl x hx y hy => ?_⟩
    · rcases mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact ⟨hT.trans (filter_subset _ _), hTc,
          fun x hx y hy => hTadj x hx y (mem_union_left _ hy)⟩
      · rw [Function.update_of_ne (hne j hj)]
        exact h1 j hj
    · rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hl with rfl | hl'
      · exact absurd rfl hjl
      · rw [Function.update_self] at hx
        rw [Function.update_of_ne (hne l hl')] at hy
        exact (hTadj x hx y (mem_union_right _ (mem_biUnion.2 ⟨l, hl', hy⟩))).symm
      · rw [Function.update_self] at hy
        rw [Function.update_of_ne (hne j hj')] at hx
        exact hTadj y hy x (mem_union_right _ (mem_biUnion.2 ⟨j, hj', hx⟩))
      · rw [Function.update_of_ne (hne j hj')] at hx
        rw [Function.update_of_ne (hne l hl')] at hy
        exact h2 j hj' l hl' hjl x hx y hy

end GtzExpansionMatching
