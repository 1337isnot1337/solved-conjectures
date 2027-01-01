import Conjectures.PythagoreanAverages.Mixing
import Conjectures.PythagoreanAverages.Scales
import Conjectures.PythagoreanAverages.Centers

/-!
# Pythagorean averages: the part with inequivalent phases

Decay of the averages when two independent draws from the spectral measure of the first function
are almost surely at infinite distance.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The difference of the valuations of two forms. -/
def valDiff (q : Fin 3 → Quad) (j : Fin 3) (x : ℕ × ℕ) (p : ℕ) : ℤ :=
  (((q j).val x.1 x.2).factorization p : ℤ) - ((q 2).val x.1 x.2).factorization p

theorem ratPart_eq (q : Fin 3 → Quad) (j : Fin 3) (x : ℕ × ℕ) (T : Finset ℕ) :
    ratPart ((q j).val x.1 x.2) ((q 2).val x.1 x.2) T = ∏ p ∈ T, pr p ^ valDiff q j x p := rfl

/-- On the sieving range the ratio is the product prescribed by the label pattern. -/
theorem ratPart_sieve {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) {M Y N : ℕ} (hM : 7 ≤ M) {x : ℕ × ℕ} (hx : x ∈ tri c N)
    (hbad : ¬ SieveBad q M Y x) (j : Fin 3) {e : Fin 4 → ℤ}
    (he : ∀ l, e l = (if l = j.succ then 1 else 0) - if l = (2 : Fin 3).succ then 1 else 0) :
    ratPart ((q j).val x.1 x.2) ((q 2).val x.1 x.2) (primesIn M Y) =
      patProd e (pat q (primesIn M Y) x) := by
  rw [ratPart, patProd, ← prod_coe_sort (primesIn M Y)]
  refine prod_congr rfl fun p _ => ?_
  have hp := mem_primesIn.mp p.2
  have hb : ¬ BadAt q p x := fun h => hbad ⟨p, p.2, h⟩
  rw [factorization_eq_label hq hc hp.1 (by omega) hx hb j,
    factorization_eq_label hq hc hp.1 (by omega) hx hb 2, he]
  simp only [pat]
  push_cast; rfl

/-- The factorization of a ratio into its small, sieved and large parts. -/
theorem ratio_split {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) {M Y X N : ℕ} (hM : 7 ≤ M) (hMY : M ≤ Y) (hYX : Y ≤ X)
    (hX : 2 * N ^ 2 ≤ X) {x : ℕ × ℕ} (hx : x ∈ tri c N) (hbad : ¬ SieveBad q M Y x) (j : Fin 3)
    {e : Fin 4 → ℤ}
    (he : ∀ l, e l = (if l = j.succ then 1 else 0) - if l = (2 : Fin 3).succ then 1 else 0) :
    pr ((q j).val x.1 x.2) / pr ((q 2).val x.1 x.2) =
      patProd e (pat q (primesIn M Y) x) *
        ∏ p ∈ Nat.primesLE M ∪ primesIn Y X, pr p ^ valDiff q j x p := by
  have hx' := mem_tri.mp hx
  have h1 := fun i => (q i).val_pos (hc i) hx'.2 hx'.1.2.1
  have h2 := fun i => ((q i).val_le hx'.1.1.2 hx'.1.2.2).trans hX
  have hd : Disjoint (Nat.primesLE M) (primesIn Y X) := disjoint_left.mpr fun p hp hp' => by
    have := (Nat.mem_primesLE.mp hp).1
    have := (mem_primesIn.mp hp').2.1
    omega
  have hd' : Disjoint (Nat.primesLE M) (primesIn M Y ∪ primesIn Y X) := by
    rw [← primesIn_split hMY hYX]; exact primesLE_disjoint _ _
  rw [div_eq_ratPart (h1 j) (h2 j) (h1 2) (h2 2), primesLE_split (hMY.trans hYX),
    primesIn_split hMY hYX, ratPart_union _ _ hd', ratPart_union _ _ (primesIn_disjoint _ _ _),
    ratPart_sieve hq hc hM hx hbad j he, ← ratPart_eq, ratPart_union _ _ hd]
  exact mul_left_comm _ _ _

/-- Off the exceptional sets a ratio acts like its sieved part times one of boundedly many
products of centers. -/
theorem exists_reduction (U : Rep H) (f : H) {q : Fin 3 → Quad} (hq : Function.Injective q)
    {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) {M Y X N k : ℕ} (hM : 7 ≤ M) (hMY : M ≤ Y) (hYX : Y ≤ X)
    (hX : 2 * N ^ 2 ≤ X) {x : ℕ × ℕ} (hx : x ∈ tri c N) (hbad : ¬ SieveBad q M Y x)
    (hsmall : ¬ SmallBad q M k x) {l : ℝ}
    (hlarge : ∀ i, ∑ p ∈ primesIn Y X, (((q i).val x.1 x.2).factorization p : ℝ) ≤ l)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Q : κ → PosRat) {F : Finset ℕ}
    (hsparse : ¬ SparseBad q F x) {τ : ℝ} (hτ : 0 ≤ τ)
    (hQ : ∀ p ∈ primesIn Y X, p ∉ F → ∃ i, ‖U.op (pr p) f - U.op (Q i) f‖ ≤ τ)
    (j : Fin 3) {e : Fin 4 → ℤ}
    (he : ∀ l, e l = (if l = j.succ then 1 else 0) - if l = (2 : Fin 3).succ then 1 else 0)
    {E : ℕ} (hE : ((M + 1) * (4 * k) : ℕ) + 2 * l ≤ E) :
    ∃ r ∈ expBox (Nat.primesLE M ⊕ κ) E,
      ‖U.op (pr ((q j).val x.1 x.2) / pr ((q 2).val x.1 x.2)) f -
        U.op (patProd e (pat q (primesIn M Y) x) *
          ∏ i, Sum.elim (fun p : Nat.primesLE M => pr p) Q i ^ r i) f‖ ≤ E * τ := by
  have hd : Disjoint (Nat.primesLE M) (primesIn Y X) := disjoint_left.mpr fun p hp hp' => by
    have := (Nat.mem_primesLE.mp hp).1
    have := (mem_primesIn.mp hp').2.1
    omega
  have habs : ∀ p, |valDiff q j x p| ≤ ((q j).val x.1 x.2).factorization p +
      ((q 2).val x.1 x.2).factorization p := fun p => by
    unfold valDiff; rw [abs_le]; constructor <;> omega
  have hS : ((∑ p ∈ Nat.primesLE M ∪ primesIn Y X, |valDiff q j x p| : ℤ) : ℝ) ≤ E := by
    rw [sum_union hd, Int.cast_add]
    refine le_trans (add_le_add ?_ ?_) hE
    · have h1 : ∑ p ∈ Nat.primesLE M, |valDiff q j x p| ≤ ((M + 1) * (4 * k) : ℕ) := by
        refine (sum_le_card_nsmul _ _ ((4 * k : ℕ) : ℤ) fun p hp => ?_).trans ?_
        · have h2 : ∀ i, ((q i).val x.1 x.2).factorization p < 2 * k := fun i => by
            by_contra hcon
            exact hsmall ⟨(p, i), mem_product.mpr ⟨hp, mem_univ _⟩, by simpa using hcon⟩
          have := h2 j; have := h2 2; have := habs p
          push_cast; omega
        · rw [nsmul_eq_mul]
          have h3 : (Nat.primesLE M).card ≤ M + 1 := by
            have : Nat.primesLE M ⊆ range (M + 1) := fun p hp => by
              have := (Nat.mem_primesLE.mp hp).1; exact mem_range.mpr (by omega)
            simpa using card_le_card this
          exact_mod_cast Nat.mul_le_mul_right _ h3
      exact_mod_cast h1
    · push_cast
      have h1 : ∀ p ∈ primesIn Y X, |(valDiff q j x p : ℝ)| ≤
          (((q j).val x.1 x.2).factorization p : ℝ) + ((q 2).val x.1 x.2).factorization p :=
        fun p _ => by exact_mod_cast habs p
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib]; linarith [hlarge j, hlarge 2]
  obtain ⟨r, hr, h⟩ := exists_center_product U f
    (Sum.elim (fun p : Nat.primesLE M => pr p) Q) (Nat.primesLE M ∪ primesIn Y X)
    (valDiff q j x) (E := E) (by exact_mod_cast hS) hτ fun p hp hv => by
      rcases mem_union.mp hp with hp | hp
      · exact ⟨Sum.inl ⟨p, hp⟩, by simpa using hτ⟩
      · have hpF : p ∉ F := by
          intro hpF
          have h1 : ∀ i, ((q i).val x.1 x.2).factorization p = 0 := fun i => by
            by_contra hcon
            exact hsparse ⟨(p, i), mem_product.mpr ⟨hpF, mem_univ _⟩,
              Nat.dvd_of_factorization_pos hcon⟩
          exact hv (by simp [valDiff, h1])
        obtain ⟨i, hi⟩ := hQ p hp hpF
        exact ⟨Sum.inr i, hi⟩
  refine ⟨r, hr, ?_⟩
  rw [ratio_split hq hc hM hMY hYX hX hx hbad j he]
  exact h _

/-- Boundedly many squarings of the scale `⌊N^θ⌋` exceed every value of the forms. -/
theorem exists_cover {θ : ℝ} (hθ : 0 < θ) :
    ∃ L : ℕ, ∀ᶠ N : ℕ in atTop, 2 * N ^ 2 ≤ (scale θ N) ^ 2 ^ L := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (6 / θ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨L, ?_⟩
  filter_upwards [le_log_scale hθ, (tendsto_scale hθ).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with N h1 h2 hN
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h3 : 3 * Real.log N ≤ (2 ^ L : ℕ) * Real.log (scale θ N) := by
    rw [div_lt_iff₀ hθ] at hL
    push_cast
    have h0 : (0 : ℝ) < 2 ^ L := by positivity
    calc 3 * Real.log N ≤ (2 ^ L * θ) / 2 * Real.log N := by gcongr; linarith
      _ = 2 ^ L * (θ / 2 * Real.log N) := by ring
      _ ≤ _ := by gcongr
  have h4 : ((N ^ 3 : ℕ) : ℝ) ≤ ((scale θ N ^ 2 ^ L : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < scale θ N := by exact_mod_cast h2
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    exact_mod_cast h3
  refine le_trans ?_ (show N ^ 3 ≤ _ by exact_mod_cast h4)
  rw [pow_succ N 2, mul_comm]; gcongr

/-- The sum over the triangle that is normalized in the averages. -/
def pairSum {U : Rep H} {G : H} (M : Multiplier U G) (q : Fin 3 → Quad) (c : ℕ) (f : H) (N : ℕ) :
    H := ∑ x ∈ tri c N, M.op (ratB q x) (U.op (ratA q x) f)

omit [CompleteSpace H] in
theorem norm_le_of_inner {v : H} {C : ℝ} (hC : 0 ≤ C) (h : ∀ w : H, ‖w‖ ≤ 1 → ‖⟪w, v⟫_ℂ‖ ≤ C) :
    ‖v‖ ≤ C := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hC
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 := h (((‖v‖⁻¹ : ℝ) : ℂ) • v) (by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hv'])
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, norm_inv, norm_norm,
    inner_self_eq_norm_sq_to_K, norm_pow] at h1
  simp only [RCLike.norm_ofReal, abs_norm] at h1
  rwa [sq, inv_mul_cancel_left₀ hv'] at h1

/-- The points outside which both ratios can be reduced to their sieved parts. -/
def Exceptional (q : Fin 3 → Quad) (M Y R k : ℕ) (F F' : Finset ℕ) (x : ℕ × ℕ) : Prop :=
  SieveBad q M Y x ∨ R < labelled q (primesIn M Y) x ∨ SmallBad q M k x ∨ SparseBad q F x ∨
    SparseBad q F' x

instance (q : Fin 3 → Quad) (M Y R k : ℕ) (F F' : Finset ℕ) :
    DecidablePred (Exceptional q M Y R k F F') := Classical.decPred _

theorem cnt_exceptional_le (q : Fin 3 → Quad) (c N M Y R k : ℕ) (F F' : Finset ℕ) :
    cnt (tri c N) (Exceptional q M Y R k F F') ≤ cnt (box N) (SieveBad q M Y) +
      (cnt (box N) (fun x => R < labelled q (primesIn M Y) x) + (cnt (tri c N) (SmallBad q M k) +
        (cnt (tri c N) (SparseBad q F) + cnt (tri c N) (SparseBad q F')))) := by
  have h1 := cnt_or_le (tri c N) (SparseBad q F) (SparseBad q F')
  have h2 := cnt_or_le (tri c N) (SmallBad q M k) fun x => SparseBad q F x ∨ SparseBad q F' x
  have h3 := cnt_or_le (tri c N) (fun x => R < labelled q (primesIn M Y) x)
    fun x => SmallBad q M k x ∨ SparseBad q F x ∨ SparseBad q F' x
  have h4 := cnt_or_le (tri c N) (SieveBad q M Y)
    fun x => R < labelled q (primesIn M Y) x ∨ SmallBad q M k x ∨ SparseBad q F x ∨ SparseBad q F' x
  have h5 := cnt_mono (tri_subset_box c N) (P := SieveBad q M Y) (Q := SieveBad q M Y)
    fun _ _ h => h
  have h6 := cnt_mono (tri_subset_box c N) (P := fun x => R < labelled q (primesIn M Y) x)
    (Q := fun x => R < labelled q (primesIn M Y) x) fun _ _ h => h
  have h0 := cnt_mono (s := tri c N) subset_rfl (P := Exceptional q M Y R k F F')
    (Q := fun x => SieveBad q M Y x ∨ R < labelled q (primesIn M Y) x ∨ SmallBad q M k x ∨
      SparseBad q F x ∨ SparseBad q F' x) fun _ _ h => h
  linarith

theorem aexp_eq (l : Fin 4) :
    aexp l = (if l = (0 : Fin 3).succ then 1 else 0) - if l = (2 : Fin 3).succ then 1 else 0 := by
  revert l; decide

theorem bexp_eq (l : Fin 4) :
    bexp l = (if l = (1 : Fin 3).succ then 1 else 0) - if l = (2 : Fin 3).succ then 1 else 0 := by
  revert l; decide

/-- One step of the estimate, with all parameters explicit. -/
theorem pairSum_le {U : Rep H} {f G : H} (Mu : Multiplier U G) {ν : Measure Phase}
    (hν : IsSpec U f ν) {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (h0 : q 0 ≠ .add) {M Y X N k R : ℕ} (hM : 28 ≤ M) (hMY : M ≤ Y)
    (hYX : Y ≤ X) (hX : 2 * N ^ 2 ≤ X) (hR : 2 ≤ R) (hRN : 3 * R ^ 5 ≤ N)
    (hlog : ∑ p ∈ primesIn M Y, nz q p * Real.log p ≤ Real.log R / 2) {l : ℝ}
    (hlarge : ∀ a, 0 < a → a ≤ 2 * N ^ 2 → ∑ p ∈ primesIn Y X, (a.factorization p : ℝ) ≤ l)
    {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (Q : κ → PosRat) (Q' : κ' → PosRat) {F F' : Finset ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hQ : ∀ p ∈ primesIn Y X, p ∉ F → ∃ i, ‖U.op (pr p) f - U.op (Q i) f‖ ≤ τ)
    (hQ' : ∀ p ∈ primesIn Y X, p ∉ F' → ∃ i, ‖U.op (pr p) G - U.op (Q' i) G‖ ≤ τ)
    {E : ℕ} (hE : ((M + 1) * (4 * k) : ℕ) + 2 * l ≤ E) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (happ : ∀ a b g : PosRat,
      ‖Mu.op a (U.op g f) - Mu.op b (U.op g f)‖ ≤ D * ‖U.op a G - U.op b G‖ + ε) :
    ‖pairSum Mu q c f N‖ ≤
      cnt (tri c N) (Exceptional q M Y R k F F') * (Mu.bound * ‖f‖) +
      (N : ℝ) ^ 2 * (Mu.bound * (E * τ) + (D * (E * τ) + ε)) +
      (expBox (Nat.primesLE M ⊕ κ) E).card * (expBox (Nat.primesLE M ⊕ κ') E).card *
        (4 * (N : ℝ) ^ 2 * Real.sqrt (Mu.bound ^ 2 *
          Real.sqrt (∫ z, decayKer (primesIn M Y) z.1 z.2 ∂(ν.prod ν)))) := by
  classical
  have hb := Mu.bound_nonneg
  refine norm_le_of_inner (by
    have := cnt_nonneg (tri c N) (Exceptional q M Y R k F F'); positivity) fun w hw => ?_
  set S := primesIn M Y with hS
  set V := Nat.primesLE M ⊕ κ
  set V' := Nat.primesLE M ⊕ κ'
  let ρ : (V → ℤ) → PosRat := fun r => ∏ i, Sum.elim (fun p : Nat.primesLE M => pr p) Q i ^ r i
  let ρ' : (V' → ℤ) → PosRat := fun r => ∏ i, Sum.elim (fun p : Nat.primesLE M => pr p) Q' i ^ r i
  let Φ : (V → ℤ) → (V' → ℤ) → (S → Fin 4) → ℝ := fun r s z =>
    ‖⟪w, Mu.op (patProd bexp z * ρ' s) (U.op (patProd aexp z * ρ r) f)⟫_ℂ‖
  set δ := Mu.bound * (E * τ) + (D * (E * τ) + ε)
  have hwv : ∀ v : H, ‖⟪w, v⟫_ℂ‖ ≤ ‖v‖ := fun v => (norm_inner_le_norm w v).trans
    ((mul_le_mul_of_nonneg_right hw (norm_nonneg v)).trans_eq (one_mul _))
  have hgood : ∀ x ∈ (tri c N).filter (fun x => ¬ Exceptional q M Y R k F F' x),
      ‖⟪w, Mu.op (ratB q x) (U.op (ratA q x) f)⟫_ℂ‖ ≤
        δ + ∑ r ∈ expBox V E, ∑ s ∈ expBox V' E, Φ r s (pat q S x) := by
    intro x hx
    obtain ⟨hx, hg⟩ := mem_filter.mp hx
    simp only [Exceptional, not_or] at hg
    have hx' := mem_tri.mp hx
    have hl : ∀ i, ∑ p ∈ primesIn Y X, (((q i).val x.1 x.2).factorization p : ℝ) ≤ l := fun i =>
      hlarge _ ((q i).val_pos (hc i) hx'.2 hx'.1.2.1) ((q i).val_le hx'.1.1.2 hx'.1.2.2)
    obtain ⟨r, hr, h1⟩ := exists_reduction U f hq hc (by omega) hMY hYX hX hx hg.1 hg.2.2.1 hl Q
      hg.2.2.2.1 hτ hQ 0 aexp_eq hE
    obtain ⟨s, hs, h2⟩ := exists_reduction U G hq hc (by omega) hMY hYX hX hx hg.1 hg.2.2.1 hl Q'
      hg.2.2.2.2 hτ hQ' 1 bexp_eq hE
    have h3 : ‖Mu.op (ratB q x) (U.op (ratA q x) f) -
        Mu.op (patProd bexp (pat q S x) * ρ' s) (U.op (patProd aexp (pat q S x) * ρ r) f)‖ ≤ δ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (Mu.op (ratB q x) (U.op (patProd aexp (pat q S x) * ρ r) f)) _).trans (add_le_add ?_ ?_)
      · rw [← map_sub]
        exact (Mu.norm_apply_le _ _).trans (mul_le_mul_of_nonneg_left h1 hb)
      · exact (happ _ _ _).trans (by
          have := mul_le_mul_of_nonneg_left h2 hD
          simp only [ratB]
          linarith)
    have h4 : Φ r s (pat q S x) ≤ ∑ r ∈ expBox V E, ∑ s ∈ expBox V' E, Φ r s (pat q S x) :=
      (single_le_sum (f := fun s => Φ r s (pat q S x)) (fun _ _ => norm_nonneg _) hs).trans
        (single_le_sum (f := fun r => ∑ s ∈ expBox V' E, Φ r s (pat q S x))
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hr)
    have h5 := (norm_le_norm_sub_add
      (⟪w, Mu.op (ratB q x) (U.op (ratA q x) f)⟫_ℂ)
      (⟪w, Mu.op (patProd bexp (pat q S x) * ρ' s) (U.op (patProd aexp (pat q S x) * ρ r) f)⟫_ℂ))
    rw [← inner_sub_right] at h5
    refine h5.trans (add_le_add ((hwv _).trans h3) h4)
  rw [pairSum, inner_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not (tri c N) (Exceptional q M Y R k F F'), add_assoc]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ (Mu.bound * ‖f‖) fun x _ => ?_).trans_eq ?_
    · refine (hwv _).trans ((Mu.norm_apply_le _ _).trans ?_)
      rw [norm_op]
    · rw [nsmul_eq_mul]; rfl
  refine (sum_le_sum hgood).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := card_le_card ((filter_subset (fun x => ¬ Exceptional q M Y R k F F' x) _).trans
      (tri_subset_box c N))
    rw [card_box] at h1
    exact_mod_cast h1
  · rw [sum_comm]
    have h6 : ∀ r ∈ expBox V E, ∑ x ∈ (tri c N).filter (fun x => ¬ Exceptional q M Y R k F F' x),
        ∑ s ∈ expBox V' E, Φ r s (pat q S x) ≤ ∑ s ∈ expBox V' E,
          (4 * (N : ℝ) ^ 2 * Real.sqrt (Mu.bound ^ 2 *
            Real.sqrt (∫ z, decayKer S z.1 z.2 ∂(ν.prod ν)))) := by
      intro r _
      rw [sum_comm]
      refine sum_le_sum fun s _ => ?_
      have hprime : ∀ p ∈ S, p.Prime := fun p hp => (mem_primesIn.mp hp).1
      have h29 : ∀ p ∈ S, 29 ≤ p := fun p hp => by have := (mem_primesIn.mp hp).2.1; omega
      refine (sum_le_sum_of_subset_of_nonneg (t := (box N).filter fun x => labelled q S x ≤ R)
        (fun x hx => ?_) fun _ _ _ => norm_nonneg _).trans ?_
      · obtain ⟨hx, hg⟩ := mem_filter.mp hx
        simp only [Exceptional, not_or] at hg
        exact mem_filter.mpr ⟨tri_subset_box c N hx, not_lt.mp hg.2.1⟩
      · refine (sum_pattern_le hq hprime h29 hR hRN hlog (Φ := Φ r s)
          fun _ => norm_nonneg _).trans ?_
        exact mul_le_mul_of_nonneg_left
          (model_decay hν hq h0 hprime h29 hb Mu.op Mu.norm_le (ρ r) (ρ' s) hw) (by positivity)
    refine (sum_le_sum h6).trans_eq ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    exact (mul_assoc _ _ _).symm

theorem tendsto_of_eventually_le {g : ℕ → ℝ} {A : ℝ} (hA0 : 0 < A) (hg : ∀ N, 0 ≤ g N)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, g N ≤ A * ε * (N : ℝ) ^ 2) :
    Tendsto (fun N : ℕ => g N / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h (ε / (2 * A)) (by positivity))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h1 := hN₀ N ((le_max_left _ _).trans hN.le)
  have hN1 : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hg N) (by positivity)),
    div_lt_iff₀ (by positivity)]
  refine h1.trans_lt ?_
  have h2 : A * (ε / (2 * A)) = ε / 2 := by field_simp
  rw [h2]
  have : 0 < (N : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Decay for inequivalent phases.**  Suppose both functions satisfy condition (C) and two
independent draws from the spectral measure of `f` are almost surely at infinite distance.
Then the normalized averages tend to zero. -/
theorem decay_inequivalent {U : Rep H} {f G : H} (hf : CondC U f) (hG : CondC U G)
    (Mu : Multiplier U G) {ν : Measure Phase} (hν : IsSpec U f ν)
    (hne : (ν.prod ν) {x | Equi x.1 x.2} = 0) {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (h0 : q 0 ≠ .add) :
    Tendsto (fun N : ℕ => ‖pairSum Mu q c f N‖ / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  have := hν.finite
  have hb := Mu.bound_nonneg
  set A := 5 * (Mu.bound * ‖f‖) + 4 with hA
  have hA0 : 0 < A := by positivity
  refine tendsto_of_eventually_le hA0 (fun _ => norm_nonneg _) ?_
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge (max 28 (13 / ε))
  have hM28 : 28 ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hMε : 13 / ε ≤ M := (le_max_right _ _).trans hM
  obtain ⟨θ, hθ, hθ1, hscale⟩ := exists_scale hq (show 7 ≤ M by omega) hε
  obtain ⟨L, hL⟩ := exists_cover hθ
  obtain ⟨k, hk⟩ := exists_valuation_bound q hc M hε
  obtain ⟨E, hE⟩ := exists_nat_ge ((((M + 1) * (4 * k) : ℕ) : ℝ) + 2 * (6 / θ))
  obtain ⟨D, hD, happ⟩ := Mu.approx_sub f hε
  set B := 1 + Mu.bound * E + D * E + 240 * L with hB
  have hB0 : 0 < B := by positivity
  set τ := ε / B with hτ
  have hτ0 : 0 < τ := by positivity
  have hτB : τ * B = ε := by rw [hτ]; field_simp
  have h1 : Mu.bound * (E * τ) ≤ ε := by
    have : 0 ≤ τ * (1 + D * E + 240 * L) := by positivity
    linarith [hτB, show τ * B = Mu.bound * (E * τ) + τ * (1 + D * E + 240 * L) by rw [hB]; ring]
  have h2 : D * (E * τ) ≤ ε := by
    have : 0 ≤ τ * (1 + Mu.bound * E + 240 * L) := by positivity
    linarith [hτB, show τ * B = D * (E * τ) + τ * (1 + Mu.bound * E + 240 * L) by rw [hB]; ring]
  have h3 : 240 * (L * τ) ≤ ε := by
    have : 0 ≤ τ * (1 + Mu.bound * E + D * E) := by positivity
    linarith [hτB, show τ * B = 240 * (L * τ) + τ * (1 + Mu.bound * E + D * E) by rw [hB]; ring]
  obtain ⟨K, hK⟩ := hf.centers hτ0 L
  obtain ⟨K', hK'⟩ := hG.centers hτ0 L
  set n : ℝ := ((expBox (Nat.primesLE M ⊕ (Fin L × Fin K)) E).card : ℝ) *
    (expBox (Nat.primesLE M ⊕ (Fin L × Fin K')) E).card with hn
  have hJ : Tendsto (fun N => n * (4 * Real.sqrt (Mu.bound ^ 2 * Real.sqrt
      (∫ z, decayKer (primesIn M (scale θ N)) z.1 z.2 ∂(ν.prod ν))))) atTop (𝓝 0) := by
    have h4 := (tendsto_decayKer hne M).comp (tendsto_scale hθ)
    have h5 := ((h4.sqrt.const_mul (Mu.bound ^ 2)).sqrt.const_mul 4).const_mul n
    simpa using h5
  filter_upwards [hscale, hL, hk, (tendsto_scale hθ).eventually hK, (tendsto_scale hθ).eventually hK',
    (tendsto_scale hθ).eventually_ge_atTop M, large_factors_le hθ,
    hJ.eventually_le_const hε, eventually_ge_atTop 1] with N ⟨R, hR, hRN, hlog, hlab⟩ hX hval
      ⟨Q, F, hF, hFs, hQ⟩ ⟨Q', F', hF', hFs', hQ'⟩ hMY hlarge hdec hN
  set Y := scale θ N with hY
  have hY2 : Y ^ 2 ≤ N := scale_pow_le 2 (by push_cast; linarith) hN
  have h6 := pairSum_le Mu hν hq hc h0 hM28 hMY (Nat.le_self_pow (by positivity) Y) hX hR hRN hlog
    (fun a ha haN => hlarge a _ ha haN) Q Q' hτ0.le hQ hQ' hE hD hε.le happ
  have hN2 : 0 ≤ (N : ℝ) ^ 2 := by positivity
  have h7 : cnt (tri c N) (Exceptional q M Y R k F F') ≤ 5 * (ε * (N : ℝ) ^ 2) := by
    refine (cnt_exceptional_le q c N M Y R k F F').trans ?_
    have e1 : cnt (box N) (SieveBad q M Y) ≤ ε * (N : ℝ) ^ 2 := by
      refine (cnt_bad_le q (by omega) hY2).trans ?_
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      rw [div_le_iff₀ hε] at hMε
      rw [div_le_iff₀ hMpos]
      nlinarith
    have e2 : ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime) → ∑ p ∈ F, 1 / (p : ℝ) ≤ L * τ →
        cnt (tri c N) (SparseBad q F) ≤ ε * (N : ℝ) ^ 2 := by
      intro F hF hFs
      refine (cnt_sparse_le q hc hF N).trans ?_
      calc 240 * (N : ℝ) ^ 2 * ∑ p ∈ F, 1 / (p : ℝ) ≤ 240 * (N : ℝ) ^ 2 * (L * τ) := by gcongr
        _ = (240 * (L * τ)) * (N : ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith [e2 F hF hFs, e2 F' hF' hFs', hval, hlab]
  have h8 : cnt (tri c N) (Exceptional q M Y R k F F') * (Mu.bound * ‖f‖) ≤
      5 * (ε * (N : ℝ) ^ 2) * (Mu.bound * ‖f‖) := by gcongr
  have h9 : (N : ℝ) ^ 2 * (Mu.bound * (E * τ) + (D * (E * τ) + ε)) ≤ (N : ℝ) ^ 2 * (3 * ε) := by
    gcongr; linarith
  have h10 := mul_le_mul_of_nonneg_right hdec hN2
  rw [hA]
  refine h6.trans ?_
  rw [← hn] at *
  nlinarith

end PythagoreanAverages

end
