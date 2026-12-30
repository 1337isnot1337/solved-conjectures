import Conjectures.LatinSquareSymbolCoverage.Simultaneous
import Mathlib.Order.Minimal

/-!
# Simultaneous lower bounds and the largest minimal cover

`RECTANGLES.md` (simultaneous form) and `COVER-SIZE.md`. The upper bound on `3 n - Γ(n)` is
unconditional; the lower bound assumes `BarberKuhnLoOsthusTaylor`.
-/

namespace LatinSquareSymbolCoverage

open Finset Filter
open scoped Topology

variable {n : ℕ} {L : Square n}

/-! ## All small rectangles at once -/

lemma card_sets_le (n A : ℕ) :
    (univ.filter fun X : Finset (Fin n) => X.card ≤ A).card ≤ (n + 1) ^ A := by
  have h1 : (univ.filter fun X : Finset (Fin n) => X.card ≤ A)
      ⊆ (range (A + 1)).biUnion fun a => powersetCard a univ := by
    intro X hX
    refine mem_biUnion.2 ⟨X.card, mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hX).2), ?_⟩
    exact mem_powersetCard.2 ⟨subset_univ _, rfl⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [add_pow]
  refine sum_le_sum fun a ha => ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, one_pow, mul_one, Nat.cast_id]
  exact (Nat.choose_le_pow n a).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 ha))))

/-- **Simultaneous lower bounds** (`RECTANGLES.md`), assuming the decomposition theorem. For every
`K > 0` and every large `n` one Latin square works for all rectangles in all three orientations
with `a, b ≤ K √(n log n)` and `ab ≤ n (½ log n - 3 log log n)`: each misses at least
`c' √n (log n)²` labels, where `c' > 0` does not depend on `K`. -/
theorem simultaneous (hB : BarberKuhnLoOsthusTaylor) : ∃ c' : ℝ, 0 < c' ∧ ∀ K : ℝ, 0 < K →
    ∀ᶠ n : ℕ in atTop, ∃ L : Square n, IsLatin L ∧ ∀ (k : Fin 3) (X Y : Finset (Fin n)),
      (X.card : ℝ) ≤ K * Real.sqrt (n * Real.log n) →
      (Y.card : ℝ) ≤ K * Real.sqrt (n * Real.log n) →
      (X.card : ℝ) * Y.card ≤ n * (Real.log n / 2 - 3 * Real.log (Real.log n)) →
      c' * Real.sqrt n * Real.log n ^ 2 ≤ (missedIn L k X Y).card := by
  set β : ℝ := Real.exp (-13) / 2 with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨β / 4, by positivity, fun K hK => ?_⟩
  have hsqrtlog : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_log_nat
  filter_upwards [random_square_lemma hB, eventually_markCount,
    eventually_one_add_log_pow_le 3 (c := 1 / (4 * K ^ 2)) (by positivity),
    hsqrtlog.eventually_ge_atTop (16 * (4 * K + 3) / β), eventually_gt_atTop 2]
    with n hw hm hK3 hbig hn2
  obtain ⟨w, hw0, hw1, hwL, hwrect⟩ := hw
  obtain ⟨hl, hml, hml2, h300, -⟩ := hm
  set m := markCount n with hmdef
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  set l := Real.log n with hlg
  have hl0 : 0 < l := by linarith
  set ll := Real.log l with hllg
  have hll0 : 0 ≤ ll := Real.log_nonneg (by linarith)
  set s := Real.sqrt n with hs
  set r := Real.sqrt l with hr
  have hs0 : 0 < s := Real.sqrt_pos.2 hn0
  have hr0 : 0 < r := Real.sqrt_pos.2 hl0
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hr2 : r ^ 2 = l := Real.sq_sqrt hl0.le
  have hsr : Real.sqrt (n * l) = s * r := Real.sqrt_mul hn0.le _
  set A : ℕ := ⌊K * Real.sqrt (n * l)⌋₊ with hA
  have hAR : (A : ℝ) ≤ K * (s * r) := by
    rw [← hsr]; exact Nat.floor_le (by positivity)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hAm : A ≤ m := by
    have h1 : 4 * K ^ 2 * l ^ 3 ≤ n := by
      have h2 : l ^ 3 ≤ (1 + l) ^ 3 := pow_le_pow_left₀ hl0.le (by linarith) 3
      have h3 := h2.trans hK3
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h3
      linarith
    have h4 : 2 * K * (r * l) ≤ s := by
      have h5 : (2 * K * (r * l)) ^ 2 ≤ s ^ 2 := by
        have e : (2 * K * (r * l)) ^ 2 = 4 * K ^ 2 * (r ^ 2 * l ^ 2) := by ring
        rw [e, hr2, hs2]
        have e2 : l * l ^ 2 = l ^ 3 := by ring
        rw [e2]; exact h1
      exact abs_le_of_sq_le_sq' h5 hs0.le |>.2
    have h6 : (A : ℝ) * (2 * l) ≤ n := by
      have h7 := mul_le_mul_of_nonneg_right hAR (show 0 ≤ 2 * l by linarith)
      have h8 := mul_le_mul_of_nonneg_left h4 hs0.le
      have e : K * (s * r) * (2 * l) = s * (2 * K * (r * l)) := by ring
      rw [← sq, hs2] at h8
      linarith
    have h9 : (A : ℝ) * (2 * l) ≤ m * (2 * l) := h6.trans (by linarith)
    exact_mod_cast le_of_mul_le_mul_right h9 (by linarith : (0 : ℝ) < 2 * l)
  -- the rectangles
  let small : Finset (Finset (Fin n)) := univ.filter fun X => X.card ≤ A
  let T : ℝ := n * (l / 2 - 3 * ll)
  let R : Finset (Fin 3 × Finset (Fin n) × Finset (Fin n)) :=
    (univ ×ˢ small ×ˢ small).filter fun z => (z.2.1.card : ℝ) * z.2.2.card ≤ T
  set bound : ℝ := β / 4 * s * l ^ 2 with hbound
  set δ : ℝ := 2 * Real.exp (-(β * s * l ^ 2 / 16)) with hδ
  have hone : ∀ z ∈ R, ∑ L ∈ univ.filter (fun L => ((missedIn L z.1 z.2.1 z.2.2).card : ℝ)
      < bound), w L ≤ δ := by
    rintro ⟨k, X, Y⟩ hz
    obtain ⟨hz, hab⟩ := mem_filter.1 hz
    obtain ⟨-, hz⟩ := mem_product.1 hz
    obtain ⟨hX, hY⟩ := mem_product.1 hz
    have hXm : X.card ≤ m := (mem_filter.1 hX).2.trans hAm
    have hYm : Y.card ≤ m := (mem_filter.1 hY).2.trans hAm
    change (X.card : ℝ) * Y.card ≤ n * (l / 2 - 3 * ll) at hab
    set ab : ℝ := (X.card : ℝ) * Y.card with habd
    have hab0 : 0 ≤ ab := by positivity
    have habnl : ab ≤ n * l :=
      hab.trans (mul_le_mul_of_nonneg_left (by linarith) hn0.le)
    set B : ℝ := m * Real.exp (-((ab + n) / (n - 11 * m))) with hBdef
    have h300R : (300 : ℝ) * m ≤ n := by exact_mod_cast h300
    have hden : (0 : ℝ) < n - 11 * m := by linarith
    have hexp : (ab + n) / (n - 11 * m) ≤ ab / n + 13 := by
      rw [div_le_iff₀ hden]
      have h1 : ((ab / n + 13) * (n - 11 * m)) * n = (ab + 13 * n) * (n - 11 * m) := by
        field_simp
      refine le_of_mul_le_mul_right (le_of_le_of_eq ?_ h1.symm) hn0
      have h2 : (m : ℝ) * ab ≤ n * n := by
        have h3 := mul_le_mul_of_nonneg_left habnl hm0
        have h4 := mul_le_mul_of_nonneg_left hml hn0.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left h300R hn0.le
      have h6 := mul_nonneg hn0.le hn0.le
      linarith
    have hlow : l ^ 3 / s ≤ Real.exp (-(ab / n)) := by
      have h1 : ab / n ≤ l / 2 - 3 * ll := by
        rw [div_le_iff₀ hn0, mul_comm]; exact hab
      have h2 : Real.exp (-(l / 2 - 3 * ll)) = l ^ 3 / s := by
        have e : -(l / 2 - 3 * ll) = (3 : ℕ) * ll - l / 2 := by push_cast; ring
        have e1 : Real.exp ll = l := Real.exp_log hl0
        have e2 : Real.exp (l / 2) = s := by rw [Real.exp_half, hlg, Real.exp_log hn0]
        rw [e, Real.exp_sub, Real.exp_nat_mul, e1, e2]
      rw [← h2]
      exact Real.exp_le_exp.2 (neg_le_neg h1)
    have hBlow : β * s * l ^ 2 ≤ B := by
      have h1 : Real.exp (-13) * (l ^ 3 / s) ≤ Real.exp (-((ab + n) / (n - 11 * m))) := by
        refine (mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h2 : n / (2 * l) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h3 := mul_le_mul h2 h1 (by positivity) hm0
      refine le_trans (le_of_eq ?_) h3
      rw [hβ, ← hs2]
      field_simp
    have h := hwrect k X Y hXm hYm habnl B rfl
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun L hL => ?_) fun L _ _ => hw0 L)
      (h.trans ?_)
    · refine mem_filter.2 ⟨mem_univ _, lt_of_lt_of_le (mem_filter.1 hL).2 ?_⟩
      rw [hbound]; linarith
    · rw [hδ, neg_div]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (by linarith))) (by norm_num)
  have hRcard : (R.card : ℝ) ≤ 3 * ((n : ℝ) + 1) ^ (2 * A) := by
    have h1 : R.card ≤ 3 * ((n + 1) ^ A * (n + 1) ^ A) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_sets_le n A) (card_sets_le n A))
    rw [← pow_add, ← two_mul] at h1
    exact_mod_cast h1
  have htotal : (R.card : ℝ) * δ < 1 := by
    have h1 : ((n : ℝ) + 1) ^ (2 * A) ≤ Real.exp (4 * K * (s * r) * l) := by
      have h2 : (n : ℝ) + 1 ≤ Real.exp (2 * l) := by
        have e : Real.exp (2 * l) = n ^ 2 := by
          rw [show (2 : ℝ) * l = (2 : ℕ) * l by norm_num, Real.exp_nat_mul, hlg,
            Real.exp_log hn0]
        have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ n by linarith) hn0.le
        rw [e, sq]; linarith
      refine (pow_le_pow_left₀ (by linarith) h2 _).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_right hAR (show 0 ≤ 4 * l by linarith)
      push_cast
      linarith
    have h4 : 4 * K * (s * r) * l + 2 < β * s * l ^ 2 / 16 := by
      have h5 : 4 * K + 3 ≤ β * r / 16 := by
        rw [div_le_iff₀ hβ0] at hbig
        linarith
      have h6 : 1 ≤ s := by
        rw [hs, Real.one_le_sqrt]; linarith
      have h7 : 1 ≤ r := by
        rw [hr, Real.one_le_sqrt]; linarith
      have h8 : 1 ≤ s * r * l :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h6 h7) (by linarith)
      have h9 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ s * r * l by positivity)
      have e : β * r / 16 * (s * r * l) = β * s * (r ^ 2 * l) / 16 := by ring
      rw [e, hr2, ← sq] at h9
      linarith
    have h10 : (6 : ℝ) < Real.exp 2 := by
      have h11 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h12 := pow_lt_pow_left₀ h11 (by norm_num) two_ne_zero
      rw [← Real.exp_nat_mul] at h12
      have e : ((2 : ℕ) : ℝ) * 1 = 2 := by norm_num
      rw [e] at h12
      exact lt_trans (by norm_num) h12
    have h13 : (R.card : ℝ) * δ ≤ 6 * Real.exp (4 * K * (s * r) * l - β * s * l ^ 2 / 16) := by
      have h14 := mul_le_mul_of_nonneg_right
        (hRcard.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
        (show 0 ≤ δ by rw [hδ]; positivity)
      refine h14.trans_eq ?_
      rw [hδ, sub_eq_add_neg, Real.exp_add]
      ring
    refine h13.trans_lt ?_
    have h15 : Real.exp (4 * K * (s * r) * l - β * s * l ^ 2 / 16) < Real.exp (-2) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_neg] at h15
    have h16 := mul_lt_mul_of_pos_left h15 (show (0 : ℝ) < 6 by norm_num)
    refine h16.trans ?_
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h10
  -- the union bound
  let Bad : Finset (Square n) := univ.filter fun L =>
    ∃ z ∈ R, ((missedIn L z.1 z.2.1 z.2.2).card : ℝ) < bound
  have hBad : ∑ L ∈ Bad, w L < 1 := by
    have h1 : ∑ L ∈ Bad, w L ≤ ∑ z ∈ R, ∑ L ∈ univ.filter
        (fun L => ((missedIn L z.1 z.2.1 z.2.2).card : ℝ) < bound), w L := by
      simp only [Bad, sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun L _ => ?_
      have hnn : ∀ z ∈ R, 0 ≤ if ((missedIn L z.1 z.2.1 z.2.2).card : ℝ) < bound
          then w L else 0 := fun z _ => by
        split
        exacts [hw0 L, le_rfl]
      split
      · next h =>
        obtain ⟨z, hz, hzb⟩ := h
        refine le_trans ?_ (single_le_sum hnn hz)
        rw [ite_eq_left hzb]
      · exact sum_nonneg hnn
    refine h1.trans_lt (lt_of_le_of_lt (sum_le_sum hone) ?_)
    rwa [sum_const, nsmul_eq_mul]
  obtain ⟨L, hLB, hLw⟩ : ∃ L, L ∉ Bad ∧ w L ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ L ∈ Bad, w L = ∑ L, w L :=
      sum_subset (subset_univ _) fun L _ hL => hcon L hL
    linarith
  refine ⟨L, hwL L hLw, fun k X Y hX hY hab => ?_⟩
  refine not_lt.1 fun hlt => hLB (mem_filter.2 ⟨mem_univ _, (k, X, Y), mem_filter.2
    ⟨mem_product.2 ⟨mem_univ _, mem_product.2
      ⟨mem_filter.2 ⟨mem_univ _, Nat.le_floor hX⟩,
        mem_filter.2 ⟨mem_univ _, Nat.le_floor hY⟩⟩⟩, hab⟩, ?_⟩)
  exact hlt

/-! ## Covers -/

/-- `E` meets every row, column and symbol. -/
def IsCover (L : Square n) (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ k v, ∃ p ∈ E, coord L k p = v

/-- A cover in which every entry has a private label. -/
def IsMinimalCover (L : Square n) (E : Finset (Fin n × Fin n)) : Prop :=
  IsCover L E ∧ ∀ p ∈ E, ∃ k, ∀ q ∈ E, coord L k q = coord L k p → q = p

/-- The private-label condition is minimality under inclusion. -/
lemma isMinimalCover_iff_minimal (E : Finset (Fin n × Fin n)) :
    IsMinimalCover L E ↔ Minimal (IsCover L) E := by
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨hc, fun E' hE' hsub p hpE => ?_⟩
    obtain ⟨k, hk⟩ := hp p hpE
    obtain ⟨q, hq, e⟩ := hE' k (coord L k p)
    exact hk q (hsub hq) e ▸ hq
  · rintro ⟨hc, hmin⟩
    refine ⟨hc, fun p hp => ?_⟩
    by_contra hcon
    push Not at hcon
    have : IsCover L (E.erase p) := by
      intro k v
      obtain ⟨q, hq, e⟩ := hc k v
      by_cases hqp : q = p
      · obtain ⟨q', hq', e', hne⟩ := hcon k
        exact ⟨q', mem_erase.2 ⟨hne, hq'⟩, by rw [e', ← hqp, e]⟩
      · exact ⟨q, mem_erase.2 ⟨hqp, hq⟩, e⟩
    exact (mem_erase.1 (hmin this (erase_subset _ _) hp)).1 rfl

/-- `Γ(L)`: the largest size of a minimal cover. -/
noncomputable def gammaL (L : Square n) : ℕ := by
  classical
  exact (univ.filter fun E => IsMinimalCover L E).sup card

/-- `Γ(n)`: the least value of `Γ(L)` over the Latin squares of order `n`. -/
noncomputable def gamma (n : ℕ) : ℕ := sInf {g | ∃ L : Square n, IsLatin L ∧ gammaL L = g}

lemma card_le_gammaL {E : Finset (Fin n × Fin n)} (h : IsMinimalCover L E) : E.card ≤ gammaL L := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma gamma_le (hL : IsLatin L) : gamma n ≤ gammaL L := Nat.sInf_le ⟨L, hL, rfl⟩

lemma exists_gamma (n : ℕ) : ∃ L : Square n, IsLatin L ∧ gammaL L = gamma n :=
  Nat.sInf_mem (s := {g | ∃ L : Square n, IsLatin L ∧ gammaL L = g})
    (by obtain ⟨L, hL⟩ := exists_isLatin n; exact ⟨_, L, hL, rfl⟩)

/-! ## The three conjugate squares -/

lemma exists_entry (hL : IsLatin L) {i j : Fin 3} (hij : i ≠ j) (x y : Fin n) :
    ∃ p, coord L i p = x ∧ coord L j p = y := by
  have hinj : Function.Injective fun p => (coord L i p, coord L j p) := fun p q h =>
    coord_determines hL hij (Prod.mk.inj h).1 (Prod.mk.inj h).2
  obtain ⟨p, hp⟩ := Finite.surjective_of_injective hinj (x, y)
  exact ⟨p, Prod.mk.inj hp⟩

/-- The square whose symbols are the labels of class `k`, indexed by the other two classes. -/
lemma exists_conj (hL : IsLatin L) (k : Fin 3) :
    ∃ M : Square n, IsLatin M ∧ ∀ X Y, missed M X Y = (missedIn L k X Y).card := by
  have h12 : k + 1 ≠ k + 2 := (fin3_ne k).2.2.symm
  have h10 : k + 1 ≠ k := (fin3_ne k).1
  have h20 : k + 2 ≠ k := (fin3_ne k).2.1
  choose f hf1 hf2 using fun x y => exists_entry hL h12 x y
  refine ⟨fun x y => coord L k (f x y), ⟨fun x y y' e => ?_, fun y x x' e => ?_⟩, fun X Y => ?_⟩
  · have h : f x y = f x y' := coord_determines hL h10 (by rw [hf1, hf1]) e
    rw [← hf2 x y, ← hf2 x y', h]
  · have h : f x y = f x' y := coord_determines hL h20 (by rw [hf2, hf2]) e
    rw [← hf1 x y, ← hf1 x' y, h]
  · unfold missed missedIn
    refine congrArg (fun S => (univ \ S).card) (Finset.ext fun z => ?_)
    rw [mem_symbols, mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨f x y, mem_filter.2 ⟨mem_univ _, (hf1 x y).symm ▸ hx, (hf2 x y).symm ▸ hy⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, hx, hy⟩ := mem_filter.1 hp
      refine ⟨_, hx, _, hy, ?_⟩
      exact congrArg (coord L k) (coord_determines hL h12 (hf1 _ _) (hf2 _ _))

/-! ## Large minimal covers in every square -/

lemma missedIn_antitone {k : Fin 3} {X X' Y Y' : Finset (Fin n)} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    missedIn L k X' Y' ⊆ missedIn L k X Y := by
  refine sdiff_subset_sdiff subset_rfl (image_subset_image fun p hp => ?_)
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨mem_univ _, hX h1, hY h2⟩

/-- Three label sets, each pair covering the third class, give a minimal cover with at least
`3n - a - b - c` entries. -/
lemma le_gammaL_of_core (A : Fin 3 → Finset (Fin n))
    (hA : ∀ k, missedIn L k (A (k + 1)) (A (k + 2)) = ∅) :
    3 * n ≤ gammaL L + ∑ k, (A k).card := by
  classical
  have hex : ∀ (k : Fin 3) (v : Fin n), ∃ p, coord L k p = v ∧
      coord L (k + 1) p ∈ A (k + 1) ∧ coord L (k + 2) p ∈ A (k + 2) := by
    intro k v
    have : v ∉ missedIn L k (A (k + 1)) (A (k + 2)) := by rw [hA k]; exact notMem_empty _
    rw [missedIn, Finset.mem_sdiff, not_and, not_not] at this
    obtain ⟨p, hp, e⟩ := mem_image.1 (this (mem_univ _))
    exact ⟨p, e, (mem_filter.1 hp).2⟩
  choose f hf0 hf1 hf2 using hex
  set O : Finset (Fin 3 × Fin n) := univ.filter fun z => z.2 ∉ A z.1 with hO
  set I : Finset (Fin n × Fin n) := univ.filter fun p => ∀ k, coord L k p ∈ A k with hI
  set E0 := I ∪ O.image (fun z => f z.1 z.2) with hE0
  have hcases : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := fun a b => fin3_cases b a
  -- an entry `f k v` has all its other labels inside
  have hother : ∀ (k k' : Fin 3) (v : Fin n), k ≠ k' → coord L k (f k' v) ∈ A k := by
    intro k k' v h
    rcases hcases k k' with rfl | rfl | rfl
    · exact absurd rfl h
    · exact hf1 _ _
    · exact hf2 _ _
  have hcov0 : IsCover L E0 := by
    intro k v
    by_cases hv : v ∈ A k
    swap
    · exact ⟨f k v, mem_union_right _ (mem_image.2 ⟨(k, v), mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩),
        hf0 _ _⟩
    refine ⟨f k v, mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun k' => ?_⟩), hf0 _ _⟩
    by_cases h : k' = k
    · rw [h, hf0]; exact hv
    · exact hother k' k v h
  -- a smallest subcover is minimal
  obtain ⟨E, hE, hEmin⟩ := exists_min_image (E0.powerset.filter (IsCover L)) card
    ⟨E0, mem_filter.2 ⟨mem_powerset_self _, hcov0⟩⟩
  obtain ⟨hEsub, hEcov⟩ := mem_filter.1 hE
  rw [mem_powerset] at hEsub
  have hmin : IsMinimalCover L E := by
    rw [isMinimalCover_iff_minimal]
    refine ⟨hEcov, fun E' hE' hsub => ?_⟩
    have := hEmin E' (mem_filter.2 ⟨mem_powerset.2 (Subset.trans hsub hEsub), hE'⟩)
    exact (eq_of_subset_of_card_le hsub this).ge
  have honly : ∀ z ∈ O, f z.1 z.2 ∈ E := by
    rintro ⟨k, v⟩ hz
    have hv : v ∉ A k := (mem_filter.1 hz).2
    obtain ⟨p, hp, e⟩ := hEcov k v
    have : p = f k v := by
      rcases mem_union.1 (hEsub hp) with h | h
      · exact absurd (e ▸ (mem_filter.1 h).2 k) hv
      obtain ⟨⟨k', v'⟩, hz', rfl⟩ := mem_image.1 h
      by_cases hk : k = k'
      · subst hk
        rw [hf0] at e
        rw [e]
      · exact absurd (e ▸ hother k k' v' hk) hv
    exact this ▸ hp
  have hinj : Set.InjOn (fun z : Fin 3 × Fin n => f z.1 z.2) O := by
    rintro ⟨k, v⟩ hz ⟨k', v'⟩ hz' e
    have hv : v ∉ A k := (mem_filter.1 hz).2
    change f k v = f k' v' at e
    by_cases hk : k = k'
    · subst hk
      have := hf0 k v
      rw [e, hf0] at this
      rw [this]
    · have h1 := hother k k' v' hk
      rw [← e, hf0] at h1
      exact absurd h1 hv
  have h1 : O.card ≤ E.card := card_le_card_of_injOn _ (fun z hz => honly z hz) hinj
  have h2 : O.card + ∑ k, (A k).card = 3 * n := by
    have h3 : O.card = ∑ k : Fin 3, (univ \ A k).card := by
      rw [hO, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter, ← card_eq_sum_ones]
      refine congrArg card ?_
      ext v
      simp
    rw [h3, ← sum_add_distrib]
    have h4 : ∀ k : Fin 3, (univ \ A k).card + (A k).card = n := fun k => by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
    simp [h4]
  have h5 := card_le_gammaL hmin
  omega

/-- Three label sets each pair of which covers the opposite class, found by the first moment. -/
lemma exists_core (hL : IsLatin L) {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    ∃ A : Fin 3 → Finset (Fin n), (∀ k, missedIn L k (A (k + 1)) (A (k + 2)) = ∅) ∧
      ((∑ k, (A k).card : ℕ) : ℝ) ≤ 3 * t + 3 * (n * Real.exp (-((t : ℝ) ^ 2 / n))) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  choose M hM hMmiss using fun k => exists_conj hL k
  set S : Finset (Finset (Fin n)) := powersetCard t univ with hS
  have hScard : S.card = n.choose t := by rw [hS, card_powersetCard, card_univ, Fintype.card_fin]
  have hS0 : 0 < S.card := hScard ▸ Nat.choose_pos htn
  set c := (n - t).choose t with hc
  have hpair : ∀ k, ∑ X ∈ S, ∑ Y ∈ S, missed (M k) X Y = S.card * (n * c) := by
    intro k
    rw [card_eq_sum_ones S, sum_mul]
    refine sum_congr rfl fun X hX => ?_
    rw [one_mul, hS, sum_missed_columns (hM k), (mem_powersetCard.1 hX).2]
  have htot : ∑ z ∈ S ×ˢ S ×ˢ S,
      (missed (M 0) z.2.1 z.2.2 + missed (M 1) z.2.2 z.1 + missed (M 2) z.1 z.2.1)
        = S.card ^ 2 * (3 * (n * c)) := by
    simp only [sum_add_distrib, sum_product]
    have h0 : ∑ _X ∈ S, ∑ Y ∈ S, ∑ Z ∈ S, missed (M 0) Y Z = S.card * (S.card * (n * c)) := by
      rw [sum_const, hpair, smul_eq_mul]
    have h1 : ∑ X ∈ S, ∑ _Y ∈ S, ∑ Z ∈ S, missed (M 1) Z X = S.card * (S.card * (n * c)) := by
      simp only [sum_const, smul_eq_mul]
      rw [← mul_sum, sum_comm, hpair]
    have h2 : ∑ X ∈ S, ∑ Y ∈ S, ∑ _Z ∈ S, missed (M 2) X Y = S.card * (S.card * (n * c)) := by
      simp only [sum_const, smul_eq_mul, ← mul_sum]
      rw [hpair]
    rw [h0, h1, h2]; ring
  obtain ⟨z, hz, hle⟩ : ∃ z ∈ S ×ˢ S ×ˢ S, ((missed (M 0) z.2.1 z.2.2 + missed (M 1) z.2.2 z.1
      + missed (M 2) z.1 z.2.1 : ℕ) : ℝ) ≤ 3 * (n * Real.exp (-((t : ℝ) ^ 2 / n))) := by
    have hne : (S ×ˢ S ×ˢ S).Nonempty := by
      have := card_pos.1 hS0
      exact this.product (this.product this)
    refine exists_le_of_sum_le hne ?_
    rw [← Nat.cast_sum, htot, sum_const, card_product, card_product, nsmul_eq_mul]
    have h1 : (c : ℝ) ≤ S.card * Real.exp (-((t : ℝ) ^ 2 / n)) := by
      have h2 : (c : ℝ) * n ^ t ≤ n.choose t * ((n - t : ℕ) : ℝ) ^ t := by
        exact_mod_cast choose_sub_mul_pow_le n t t
      have h3 : ((n - t : ℕ) : ℝ) ^ t ≤ n ^ t * Real.exp (-((t : ℝ) ^ 2 / n)) := by
        have h4 : ((n - t : ℕ) : ℝ) ≤ n * Real.exp (-((t : ℝ) / n)) := by
          have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-((t : ℝ) / n))) hn0.le
          rw [mul_add, mul_neg, mul_div_cancel₀ _ hn0.ne', mul_one] at h5
          rw [Nat.cast_sub htn]; linarith
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 t).trans_eq ?_
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      rw [hScard]
      refine le_of_mul_le_mul_right (h6.trans_eq (by ring)) (pow_pos hn0 t)
    have h7 := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ (S.card : ℝ) ^ 2 * (3 * n) by positivity)
    push_cast
    refine le_trans (le_of_eq (by ring)) (h7.trans_eq (by ring))
  obtain ⟨hz0, hz⟩ := mem_product.1 hz
  obtain ⟨hz1, hz2⟩ := mem_product.1 hz
  let B : Fin 3 → Finset (Fin n) := ![z.1, z.2.1, z.2.2]
  have hBt : ∀ k, (B k).card = t := by
    intro k
    fin_cases k
    exacts [(mem_powersetCard.1 hz0).2, (mem_powersetCard.1 hz1).2, (mem_powersetCard.1 hz2).2]
  have hBne : ∀ k, (B k).Nonempty := fun k => card_pos.1 (by rw [hBt]; exact ht)
  choose x hx using hBne
  have hpartner : ∀ (k : Fin 3) (v : Fin n), ∃ p, coord L k p = v ∧ coord L (k + 1) p = x (k + 1) :=
    fun k v => exists_entry hL (fin3_ne k).1.symm v (x (k + 1))
  choose g hg0 hg1 using hpartner
  -- add, for each missed label, its partner to the other set
  set A : Fin 3 → Finset (Fin n) := fun j =>
    B j ∪ (missedIn L (j + 1) (B (j + 1 + 1)) (B (j + 1 + 2))).image
      (fun v => coord L (j + 1 + 2) (g (j + 1) v)) with hA
  refine ⟨A, fun k => ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun v hv => ?_
    have hv' : v ∈ missedIn L k (B (k + 1)) (B (k + 2)) :=
      missedIn_antitone (subset_union_left) (subset_union_left) hv
    have h1 : coord L (k + 2) (g k v) ∈ A (k + 2) := by
      have e : k + 2 + 1 = k := (fin3_add k).2.2.1
      refine mem_union_right _ (mem_image.2 ⟨v, ?_, ?_⟩)
      · rw [e]; exact hv'
      · rw [e]
    have h2 : coord L (k + 1) (g k v) ∈ A (k + 1) := by
      rw [hg1]; exact mem_union_left _ (hx _)
    rw [missedIn, Finset.mem_sdiff] at hv
    exact hv.2 (mem_image.2 ⟨g k v, mem_filter.2 ⟨mem_univ _, h2, h1⟩, hg0 _ _⟩)
  · have h1 : ∀ j, (A j).card ≤ t + missed (M (j + 1)) (B (j + 1 + 1)) (B (j + 1 + 2)) := by
      intro j
      rw [hMmiss]
      exact (card_union_le _ _).trans (add_le_add (hBt j).le card_image_le)
    have h2 : ∑ k, (A k).card ≤ 3 * t + (missed (M 0) z.2.1 z.2.2 + missed (M 1) z.2.2 z.1
        + missed (M 2) z.1 z.2.1) := by
      rw [Fin.sum_univ_three]
      have a0 := h1 0
      have a1 := h1 1
      have a2 := h1 2
      have e1 : missed (M (0 + 1)) (B (0 + 1 + 1)) (B (0 + 1 + 2)) = missed (M 1) z.2.2 z.1 := rfl
      have e2 : missed (M (1 + 1)) (B (1 + 1 + 1)) (B (1 + 1 + 2)) = missed (M 2) z.1 z.2.1 := rfl
      have e3 : missed (M (2 + 1)) (B (2 + 1 + 1)) (B (2 + 1 + 2)) = missed (M 0) z.2.1 z.2.2 :=
        rfl
      omega
    have h3 : ((∑ k, (A k).card : ℕ) : ℝ) ≤ ((3 * t + (missed (M 0) z.2.1 z.2.2
        + missed (M 1) z.2.2 z.1 + missed (M 2) z.1 z.2.1) : ℕ) : ℝ) := by exact_mod_cast h2
    refine h3.trans ?_
    rw [Nat.cast_add]
    push_cast at hle ⊢
    linarith

/-- **Upper bound on the deficit** (`COVER-SIZE.md`), unconditional. -/
theorem deficit_le : ∀ᶠ n : ℕ in atTop,
    3 * (n : ℝ) - gamma n ≤ 3 * Real.sqrt (n * Real.log n / 2)
      + 9 * (Real.sqrt (n / Real.log n) * Real.log (Real.log n)) := by
  filter_upwards [eventually_markCount, eventually_gt_atTop 0] with n hm hn
  obtain ⟨hl, -, -, -, hl2⟩ := hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set l := Real.log n with hlg
  have hl0 : 0 < l := by linarith
  set ll := Real.log l with hllg
  have hll1 : 1 ≤ ll := by
    rw [hllg, Real.le_log_iff_exp_le hl0]
    exact le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) hl)
  have hll : ll ≤ l := by
    have := Real.log_le_sub_one_of_pos hl0
    rw [← hllg] at this; linarith
  have hln : l * 4000 ≤ n := by
    have := mul_le_mul_of_nonneg_left hl hl0.le
    rw [sq] at hl2; linarith
  set r := Real.sqrt (n * (l + ll) / 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos (mul_pos hn0 (by linarith)) two_pos)
  have hr2 : r ^ 2 = n * (l + ll) / 2 := Real.sq_sqrt (by positivity)
  set t := ⌈r⌉₊ with ht
  have ht1 : 1 ≤ t := Nat.ceil_pos.2 hr0
  have htr : r ≤ t := Nat.le_ceil _
  have htr1 : (t : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
  have htn : t ≤ n := by
    have h1 : r ≤ n / 2 := by
      have h2 : n * (l + ll) / 2 ≤ (n / 2) ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_left (show l + ll ≤ n / 2 by linarith) hn0.le
        have e : ((n : ℝ) / 2) ^ 2 = n * (n / 2) / 2 := by ring
        rw [e]; linarith
      exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))
    have : (t : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set w := Real.sqrt (n / l) with hw
  have hw1 : 1 ≤ w := by
    rw [hw, Real.one_le_sqrt, one_le_div hl0]; linarith
  have hexp : (n : ℝ) * Real.exp (-((t : ℝ) ^ 2 / n)) ≤ w := by
    have h1 : Real.exp (-((t : ℝ) ^ 2 / n)) ≤ Real.exp (-((l + ll) / 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [le_div_iff₀ hn0]
      have := pow_le_pow_left₀ hr0.le htr 2
      rw [hr2] at this; linarith
    have h3 : (n : ℝ) * Real.exp (-((l + ll) / 2)) = w := by
      have h4 : (n * Real.exp (-((l + ll) / 2))) ^ 2 = n / l := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have e : ((2 : ℕ) : ℝ) * -((l + ll) / 2) = -l + -ll := by push_cast; ring
        have e1 : Real.exp l = n := Real.exp_log hn0
        have e2 : Real.exp ll = l := Real.exp_log hl0
        rw [e, Real.exp_add, Real.exp_neg, Real.exp_neg, e1, e2]
        field_simp
      rw [hw, ← h4, Real.sqrt_sq (mul_nonneg hn0.le (Real.exp_nonneg _))]
    exact (mul_le_mul_of_nonneg_left h1 hn0.le).trans_eq h3
  obtain ⟨L, hL, hLg⟩ := exists_gamma n
  obtain ⟨A, hA, hAs⟩ := exists_core hL ht1 htn
  have h1 : ((3 * n : ℕ) : ℝ) ≤ ((gammaL L + ∑ k, (A k).card : ℕ) : ℝ) := by
    exact_mod_cast le_gammaL_of_core A hA
  rw [Nat.cast_add, hLg] at h1
  push_cast at h1 hAs
  set q := Real.sqrt (n * l / 2) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (div_pos (mul_pos hn0 hl0) two_pos)
  have hq2 : q ^ 2 = n * l / 2 := Real.sq_sqrt (by positivity)
  have hrq : r ≤ q + w * ll := by
    have h2 : r ^ 2 ≤ (q + w * ll) ^ 2 := by
      -- `2 q w = √2 n ≥ n`
      have h3 : n / 2 ≤ q * w := by
        have h4 : (n / 2) ^ 2 ≤ (q * w) ^ 2 := by
          rw [mul_pow, hq2, hw, Real.sq_sqrt (div_nonneg hn0.le hl0.le)]
          have e : (n : ℝ) * l / 2 * (n / l) = n ^ 2 / 2 := by field_simp
          rw [e, div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by norm_num)
        exact abs_le_of_sq_le_sq' h4 (mul_nonneg hq0.le (Real.sqrt_nonneg _)) |>.2
      have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ll by linarith)
      have h6 := sq_nonneg (w * ll)
      have e : (q + w * ll) ^ 2 = q ^ 2 + 2 * (q * w * ll) + (w * ll) ^ 2 := by ring
      have h0 : 0 ≤ (n : ℝ) * ll := mul_nonneg hn0.le (by linarith)
      rw [hr2, e, hq2]
      linarith
    have h7 : 0 ≤ q + w * ll :=
      add_nonneg hq0.le (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    exact abs_le_of_sq_le_sq' h2 h7 |>.2
  have h8 : 1 ≤ w * ll := one_le_mul_of_one_le_of_one_le hw1 hll1
  have h9 : w ≤ w * ll := le_mul_of_one_le_right (le_trans zero_le_one hw1) hll1
  linarith

/-! ## A square forcing a large deficit -/

/-- In the square of `simultaneous`, every minimal cover has at most `3n - 3√T` entries. -/
lemma cover_le_of_simultaneous {c' : ℝ}
    (hsim : ∀ (k : Fin 3) (X Y : Finset (Fin n)),
      (X.card : ℝ) ≤ 4 * Real.sqrt (n * Real.log n) →
      (Y.card : ℝ) ≤ 4 * Real.sqrt (n * Real.log n) →
      (X.card : ℝ) * Y.card ≤ n * (Real.log n / 2 - 3 * Real.log (Real.log n)) →
      c' * Real.sqrt n * Real.log n ^ 2 ≤ (missedIn L k X Y).card)
    {T : ℝ} (hT : T = n * (Real.log n / 2 - 3 * Real.log (Real.log n)))
    (hbig : 3 * Real.sqrt T < c' * Real.sqrt n * Real.log n ^ 2)
    (h4 : 3 * Real.sqrt T ≤ 4 * Real.sqrt (n * Real.log n))
    {E : Finset (Fin n × Fin n)} (hE : IsMinimalCover L E) :
    (E.card : ℝ) ≤ 3 * n - 3 * Real.sqrt T := by
  classical
  obtain ⟨hcov, hpriv⟩ := hE
  set deg : Fin 3 → Fin n → ℕ := fun k v => (E.filter fun p => coord L k p = v).card with hdeg
  set A : Fin 3 → Finset (Fin n) := fun k => univ.filter fun v => 2 ≤ deg k v with hA
  set P : Finset (Fin 3 × Fin n) := univ.filter fun z => z.2 ∉ A z.1 with hP
  -- a label outside `A` lies on exactly one entry
  have huniq : ∀ k v, v ∉ A k → ∀ p ∈ E, ∀ q ∈ E, coord L k p = v → coord L k q = v → p = q := by
    intro k v hv p hp q hq e1 e2
    have h1 : deg k v ≤ 1 := by
      by_contra h
      exact hv (mem_filter.2 ⟨mem_univ _, by omega⟩)
    exact card_le_one.1 h1 p (mem_filter.2 ⟨hp, e1⟩) q (mem_filter.2 ⟨hq, e2⟩)
  -- private labels of an entry
  set pl : Fin n × Fin n → Finset (Fin 3 × Fin n) := fun p => P.filter fun z => coord L z.1 p = z.2
    with hpl
  have hpl1 : ∀ p ∈ E, 1 ≤ (pl p).card := by
    intro p hp
    obtain ⟨k, hk⟩ := hpriv p hp
    refine card_pos.2 ⟨(k, coord L k p), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun h => ?_⟩, rfl⟩⟩
    have h1 : deg k (coord L k p) ≤ 1 := card_le_one.2 fun a ha b hb => by
      obtain ⟨ha, e1⟩ := mem_filter.1 ha
      obtain ⟨hb, e2⟩ := mem_filter.1 hb
      rw [hk a ha e1, hk b hb e2]
    have h2 := (mem_filter.1 h).2
    change 2 ≤ deg k (coord L k p) at h2
    omega
  have hpldisj : (E : Set (Fin n × Fin n)).PairwiseDisjoint pl := by
    intro p hp q hq hpq
    refine disjoint_left.2 fun z hz hz' => hpq ?_
    obtain ⟨h1, e1⟩ := mem_filter.1 hz
    obtain ⟨-, e2⟩ := mem_filter.1 hz'
    exact huniq z.1 z.2 (mem_filter.1 h1).2 p hp q hq e1 e2
  have hsum : ∑ p ∈ E, (pl p).card ≤ P.card := by
    rw [← card_biUnion hpldisj]
    exact card_le_card (biUnion_subset.2 fun p _ => filter_subset _ _)
  set two := E.filter fun p => 2 ≤ (pl p).card with htwo
  have hcount : E.card + two.card ≤ P.card := by
    refine le_trans ?_ hsum
    rw [htwo, card_filter, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have := hpl1 p hp
    split <;> omega
  have hPA : P.card + ∑ k, (A k).card = 3 * n := by
    have h3 : P.card = ∑ k : Fin 3, (univ \ A k).card := by
      rw [hP, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter, ← card_eq_sum_ones]
      refine congrArg card ?_
      ext v
      simp
    rw [h3, ← sum_add_distrib]
    have h4 : ∀ k : Fin 3, (univ \ A k).card + (A k).card = n := fun k => by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
    simp [h4]
  -- the number of labels missed in each direction
  have hmiss : ∀ k, (missedIn L k (A (k + 1)) (A (k + 2))).card ≤ (A k).card + two.card := by
    intro k
    have h1 : (missedIn L k (A (k + 1)) (A (k + 2)) \ A k).card ≤ two.card := by
      choose f hf hfv using fun v => hcov k v
      refine card_le_card_of_injOn f (fun v hv => ?_) (fun v _ v' _ e => by
        rw [← hfv v, ← hfv v', e])
      obtain ⟨hv, hvA⟩ := Finset.mem_sdiff.1 hv
      refine mem_filter.2 ⟨hf v, ?_⟩
      have h2 : ¬(coord L (k + 1) (f v) ∈ A (k + 1) ∧ coord L (k + 2) (f v) ∈ A (k + 2)) := by
        rintro ⟨a, b⟩
        exact (Finset.mem_sdiff.1 hv).2
          (mem_image.2 ⟨f v, mem_filter.2 ⟨mem_univ _, a, b⟩, hfv v⟩)
      have h3 : (k, v) ∈ pl (f v) :=
        mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hvA⟩, hfv v⟩
      have h4 : ∃ j, j ≠ k ∧ (j, coord L j (f v)) ∈ pl (f v) := by
        rcases not_and_or.1 h2 with h | h
        · exact ⟨k + 1, (fin3_ne k).1, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩
        · exact ⟨k + 2, (fin3_ne k).2.1, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩
      obtain ⟨j, hj, h4⟩ := h4
      exact one_lt_card.2 ⟨_, h3, _, h4, fun e => hj (Prod.mk.inj e).1.symm⟩
    have h5 := card_le_card_sdiff_add_card (s := missedIn L k (A (k + 1)) (A (k + 2))) (t := A k)
    omega
  by_contra hcon
  push Not at hcon
  have hsT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hPA' : (P.card : ℝ) + ((∑ k, (A k).card : ℕ) : ℝ) = 3 * n := by exact_mod_cast hPA
  have hcount' : (E.card : ℝ) + two.card ≤ P.card := by exact_mod_cast hcount
  have htwo0 : (0 : ℝ) ≤ two.card := Nat.cast_nonneg _
  have hD : ((∑ k, (A k).card : ℕ) : ℝ) + two.card < 3 * Real.sqrt T := by linarith
  have hsig0 : (0 : ℝ) ≤ ((∑ k, (A k).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsum3 : ((∑ k, (A k).card : ℕ) : ℝ) = (A 0).card + (A 1).card + (A 2).card := by
    rw [Fin.sum_univ_three]; push_cast; ring
  have hsize : ∀ k, ((A k).card : ℝ) ≤ 4 * Real.sqrt (n * Real.log n) := by
    intro k
    have h1 : (A k).card ≤ ∑ k, (A k).card :=
      single_le_sum (f := fun k => (A k).card) (fun _ _ => Nat.zero_le _) (mem_univ k)
    have h2 : ((A k).card : ℝ) ≤ ((∑ k, (A k).card : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hprod : ∀ k, T < ((A (k + 1)).card : ℝ) * (A (k + 2)).card := by
    intro k
    by_contra h
    push Not at h
    have h1 := hsim k (A (k + 1)) (A (k + 2)) (hsize _) (hsize _) (hT ▸ h)
    have h2 : ((missedIn L k (A (k + 1)) (A (k + 2))).card : ℝ) ≤ (A k).card + two.card := by
      exact_mod_cast hmiss k
    have h3 : (A k).card ≤ ∑ k, (A k).card :=
      single_le_sum (f := fun k => (A k).card) (fun _ _ => Nat.zero_le _) (mem_univ k)
    have h4' : ((A k).card : ℝ) ≤ ((∑ k, (A k).card : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have h0 := hprod 0
  have h1 := hprod 1
  have h2 := hprod 2
  have e1 : (0 : Fin 3) + 1 = 1 := by decide
  have e2 : (0 : Fin 3) + 2 = 2 := by decide
  have e3 : (1 : Fin 3) + 1 = 2 := by decide
  have e4 : (1 : Fin 3) + 2 = 0 := by decide
  have e5 : (2 : Fin 3) + 1 = 0 := by decide
  have e6 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1, e2] at h0
  rw [e3, e4] at h1
  rw [e5, e6] at h2
  generalize ((A 0).card : ℝ) = a at h0 h1 h2 hsum3
  generalize ((A 1).card : ℝ) = b at h0 h1 h2 hsum3
  generalize ((A 2).card : ℝ) = c at h0 h1 h2 hsum3
  generalize ((∑ k, (A k).card : ℕ) : ℝ) = σ at hsum3 hD hsig0
  generalize (two.card : ℝ) = τ at hD htwo0
  have habc : (3 * Real.sqrt T) ^ 2 < (a + b + c) ^ 2 ∨ T < 0 := by
    rcases le_or_gt 0 T with h | h
    swap
    · exact Or.inr h
    left
    rw [mul_pow, Real.sq_sqrt h]
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  rcases habc with h | h
  · have habc0 : 0 ≤ a + b + c := by linarith
    have h3 : 3 * Real.sqrt T < a + b + c := abs_lt_of_sq_lt_sq' h habc0 |>.2
    linarith
  · rw [Real.sqrt_eq_zero_of_nonpos h.le] at hD
    linarith

/-- **Lower bound on the deficit** (`COVER-SIZE.md`), assuming the decomposition theorem. -/
theorem le_deficit (hB : BarberKuhnLoOsthusTaylor) : ∀ᶠ n : ℕ in atTop,
    3 * Real.sqrt (n * Real.log n / 2)
      - 15 * (Real.sqrt (n / Real.log n) * Real.log (Real.log n)) ≤ 3 * (n : ℝ) - gamma n := by
  obtain ⟨c', hc', hsim⟩ := simultaneous hB
  have hll : ∀ᶠ x : ℝ in atTop, 8 * Real.log x ≤ x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 8 by norm_num),
      eventually_ge_atTop 1] with x h1 h2
    simp only [id, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (Real.log_nonneg h2)] at h1
    linarith
  filter_upwards [hsim 4 (by norm_num), eventually_markCount, tendsto_log_nat.eventually hll,
    tendsto_log_nat.eventually_gt_atTop (3 / c'), eventually_gt_atTop 0] with n h hm h8 hc hn
  obtain ⟨L, hL, hsim⟩ := h
  obtain ⟨hl, -, -, -, -⟩ := hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set l := Real.log n with hlg
  have hl0 : 0 < l := by linarith
  set ll := Real.log l with hllg
  have hll0 : 0 ≤ ll := Real.log_nonneg (by linarith)
  have hllbig : 6 * ll ≤ l := by linarith
  set T : ℝ := n * (l / 2 - 3 * ll) with hT
  have hT0 : 0 ≤ T := mul_nonneg hn0.le (by linarith)
  set q := Real.sqrt (n * l / 2) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (div_pos (mul_pos hn0 hl0) two_pos)
  have hq2 : q ^ 2 = n * l / 2 := Real.sq_sqrt (by positivity)
  set u := Real.sqrt T with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = T := Real.sq_sqrt hT0
  have huq : u ≤ q := by
    refine Real.sqrt_le_sqrt ?_
    have h1 := mul_nonneg hn0.le hll0
    rw [hT]; linarith
  have hqnl : q ≤ Real.sqrt (n * l) :=
    Real.sqrt_le_sqrt (div_le_self (mul_nonneg hn0.le hl0.le) one_le_two)
  have hbig : 3 * u < c' * Real.sqrt n * l ^ 2 := by
    have h1 : Real.sqrt (n * l) = Real.sqrt n * Real.sqrt l := Real.sqrt_mul hn0.le _
    have h2 : Real.sqrt l ≤ l := by
      have : l ≤ l ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show 1 ≤ l by linarith) hl0.le
        rw [sq]; linarith
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hl0.le)
    have h3 : 3 < c' * l := by
      rw [div_lt_iff₀ hc'] at hc; linarith
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have h4 : u ≤ Real.sqrt n * l :=
      (huq.trans hqnl).trans (h1 ▸ mul_le_mul_of_nonneg_left h2 hs.le)
    have h5 := mul_lt_mul_of_pos_right h3 (mul_pos hs hl0)
    have e : c' * l * (Real.sqrt n * l) = c' * Real.sqrt n * l ^ 2 := by ring
    linarith
  have h4 : 3 * u ≤ 4 * Real.sqrt (n * l) := by
    have := huq.trans hqnl
    have := Real.sqrt_nonneg ((n : ℝ) * l)
    linarith
  have hcard : (gammaL L : ℝ) ≤ 3 * n - 3 * u := by
    classical
    have h0 : 0 ≤ 3 * (n : ℝ) - 3 * u := by
      have h1 : u ≤ n := by
        refine huq.trans ?_
        have h2 : (n : ℝ) * l / 2 ≤ n ^ 2 := by
          have h3 := Real.log_le_sub_one_of_pos hn0
          rw [← hlg] at h3
          have h5 := mul_le_mul_of_nonneg_left (show l ≤ n by linarith) hn0.le
          have h6 := mul_nonneg hn0.le hl0.le
          rw [sq]; linarith
        exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hn0.le)
      linarith
    have : gammaL L ≤ ⌊3 * (n : ℝ) - 3 * u⌋₊ := by
      refine Finset.sup_le fun E hE => Nat.le_floor ?_
      exact cover_le_of_simultaneous hsim hT hbig h4 (mem_filter.1 hE).2
    exact le_trans (by exact_mod_cast this) (Nat.floor_le h0)
  have hg : (gamma n : ℝ) ≤ gammaL L := by exact_mod_cast gamma_le hL
  set w := Real.sqrt (n / l) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hqu : q - u ≤ 5 * (w * ll) := by
    have h1 : q * (q - u) ≤ q * (5 * (w * ll)) := by
      have h2 : q * (q - u) ≤ q ^ 2 - u ^ 2 := by
        have := mul_le_mul_of_nonneg_right huq (sub_nonneg.2 huq)
        have e : q ^ 2 - u ^ 2 = q * (q - u) + u * (q - u) := by ring
        have := mul_nonneg hu0 (sub_nonneg.2 huq)
        linarith
      have h3 : q ^ 2 - u ^ 2 = 3 * (n * ll) := by rw [hq2, hu2, hT]; ring
      have h4 : 3 * (n : ℝ) / 5 ≤ q * w := by
        have h5 : (3 * (n : ℝ) / 5) ^ 2 ≤ (q * w) ^ 2 := by
          rw [mul_pow, hq2, hw, Real.sq_sqrt (div_nonneg hn0.le hl0.le)]
          have e : (n : ℝ) * l / 2 * (n / l) = n ^ 2 / 2 := by field_simp
          have h6 := sq_nonneg (n : ℝ)
          rw [e]
          linarith
        exact abs_le_of_sq_le_sq' h5 (mul_nonneg hq0.le hw0) |>.2
      have h7 := mul_le_mul_of_nonneg_right h4 hll0
      linarith
    exact le_of_mul_le_mul_left h1 hq0
  linarith

/-- **The largest minimal cover** (`COVER-SIZE.md`), assuming the decomposition theorem:
`3 n - Γ(n) = 3 √(n log n / 2) + O(√(n / log n) log log n)`. -/
theorem cover_size (hB : BarberKuhnLoOsthusTaylor) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    |3 * (n : ℝ) - gamma n - 3 * Real.sqrt (n * Real.log n / 2)|
      ≤ C * (Real.sqrt (n / Real.log n) * Real.log (Real.log n)) := by
  refine ⟨15, ?_⟩
  filter_upwards [deficit_le, le_deficit hB, tendsto_log_nat.eventually_ge_atTop 1] with n h1 h2 h3
  have h4 : 0 ≤ Real.sqrt (n / Real.log n) * Real.log (Real.log n) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg h3)
  rw [abs_le]
  constructor <;> linarith

end LatinSquareSymbolCoverage
