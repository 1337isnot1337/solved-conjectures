import Conjectures.ConwayCroftAngles.LargeAngles
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small angles

Ranks of projections with a Wirtinger inequality give the lower bound. Short
arcs at the vertices of a regular polygon give the upper bound.
-/

open Filter Finset
open scoped Classical Topology Real

namespace ConwayCroftAngles

/-! ## The lower bound for `G`: ranks of projections -/

section Wirtinger

open Complex ZMod

/-- The Wirtinger inequality on `ZMod N` for sequences of mean zero. -/
lemma wirtinger {N : ℕ} [NeZero N] (hN : 2 ≤ N) (h : ZMod N → ℝ) (h0 : ∑ j, h j = 0) :
    4 * Real.sin (π / N) ^ 2 * ∑ j, h j ^ 2 ≤ ∑ j, (h (j + 1) - h j) ^ 2 := by
  set ψ := (stdAddChar (N := N)) with hψ
  have conjψ : ∀ a, (starRingEnd ℂ) (ψ a) = ψ (-a) := fun a => by
    rw [AddChar.starComp_apply (by simp [ringChar.eq (ZMod N) N, NeZero.pos N]),
      AddChar.inv_apply]
  have parseval : ∀ f : ZMod N → ℝ,
      ∑ m, Complex.normSq (∑ j, (f j : ℂ) * ψ (m * j)) = N * ∑ j, f j ^ 2 := by
    intro f
    have : ∑ m, ((Complex.normSq (∑ j, (f j : ℂ) * ψ (m * j)) : ℝ) : ℂ) =
        ((N * ∑ j, f j ^ 2 : ℝ) : ℂ) := by
      have e1 : ∀ m, ((Complex.normSq (∑ j, (f j : ℂ) * ψ (m * j)) : ℝ) : ℂ) =
          ∑ j, ∑ l, (f j : ℂ) * (f l : ℂ) * ψ (m * (j - l)) := by
        intro m
        rw [← Complex.mul_conj, map_sum, sum_mul_sum]
        refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
        rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conjψ, mul_sub, sub_eq_add_neg,
          AddChar.map_add_eq_mul]
        ring
      have e2 : ∀ j l : ZMod N, ∑ m, ψ (m * (j - l)) = if j = l then (N : ℂ) else 0 := by
        intro j l
        rw [AddChar.sum_mulShift (j - l) (isPrimitive_stdAddChar N)]
        simp [sub_eq_zero]
      rw [sum_congr rfl fun m _ => e1 m, sum_comm]
      have e3 : ∀ j : ZMod N, ∑ m, ∑ l, (f j : ℂ) * (f l : ℂ) * ψ (m * (j - l)) =
          (N : ℂ) * (f j : ℂ) ^ 2 := by
        intro j
        rw [sum_comm]
        simp_rw [← mul_sum, e2, mul_ite, mul_zero]
        rw [sum_ite_eq]
        simp
        ring
      rw [sum_congr rfl fun j _ => e3 j, ← mul_sum]
      push_cast
      rfl
    rw [← Complex.ofReal_sum] at this
    exact_mod_cast this
  have shift : ∀ m, ∑ j, ((h (j + 1) - h j : ℝ) : ℂ) * ψ (m * j) =
      (ψ (-m) - 1) * ∑ j, (h j : ℂ) * ψ (m * j) := by
    intro m
    have e1 : ∑ j, (h (j + 1) : ℂ) * ψ (m * j) = ψ (-m) * ∑ j, (h j : ℂ) * ψ (m * j) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j => ?_
      simp only [Equiv.coe_addRight]
      rw [show m * j = -m + m * (j + 1) by ring, AddChar.map_add_eq_mul]
      ring
    simp only [Complex.ofReal_sub, sub_mul]
    rw [sum_sub_distrib, e1, one_mul]
  have bound : ∀ m : ZMod N, m ≠ 0 → 4 * Real.sin (π / N) ^ 2 ≤ Complex.normSq (ψ (-m) - 1) := by
    intro m hm
    set v := (-m).val with hv
    have hv0 : 0 < v := Nat.pos_of_ne_zero fun h => (neg_ne_zero.2 hm) ((ZMod.val_eq_zero _).1 h)
    have hvN : v < N := ZMod.val_lt _
    have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have e1 : ψ (-m) = Complex.exp (Complex.I * ((2 * π * v / N : ℝ) : ℂ)) := by
      rw [hψ, stdAddChar_apply, toCircle_apply, ← hv]
      congr 1
      push_cast
      ring
    rw [e1, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      sq_abs, mul_pow]
    have e2 : 2 * π * v / N / 2 = v * (π / N) := by ring
    rw [e2]
    have hx : 0 ≤ Real.sin (π / N) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      exact div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
    have hle : Real.sin (π / N) ≤ Real.sin (v * (π / N)) := by
      have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv0
      have hvN' : (v : ℝ) + 1 ≤ N := by exact_mod_cast hvN
      have hp : 0 < π / N := by positivity
      have hNp : (N : ℝ) * (π / N) = π := by field_simp
      have h2 : π / N ≤ π / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast hN)
      have mono : ∀ y, π / N ≤ y → y ≤ π / 2 → Real.sin (π / N) ≤ Real.sin y := fun y a b =>
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) b a
      rcases le_or_gt (v * (π / N)) (π / 2) with c | c
      · exact mono _ (le_mul_of_one_le_left hp.le hv1) c
      · rw [← Real.sin_pi_sub (v * (π / N))]
        refine mono _ ?_ (by linarith)
        have := mul_le_mul_of_nonneg_right hvN' hp.le
        nlinarith
    have := pow_le_pow_left₀ hx hle 2
    nlinarith
  have key : 4 * Real.sin (π / N) ^ 2 * (N * ∑ j, h j ^ 2) ≤
      N * ∑ j, (h (j + 1) - h j) ^ 2 := by
    rw [← parseval h, ← parseval (fun j => h (j + 1) - h j), mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [shift, map_mul]
    by_cases hm : m = 0
    · subst hm
      have : ∑ j, (h j : ℂ) * ψ (0 * j) = 0 := by
        simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
        rw [← Complex.ofReal_sum, h0, Complex.ofReal_zero]
      rw [this]
      simp
    · exact mul_le_mul_of_nonneg_right (bound m hm) (Complex.normSq_nonneg _)
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) key) hNR
  ring

end Wirtinger

lemma sum_range_sq_center (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  have h1 : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * m - 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  simp only [sub_sq]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1, h2, sum_const, card_range,
    nsmul_eq_mul]
  ring

/-- The centred ranks of an injective real function have a fixed sum of squares. -/
lemma sum_rank_sq (Q : Finset ℂ) (f : ℂ → ℝ) (hf : Set.InjOn f Q) :
    ∑ v ∈ Q, (((Q.filter (fun u => f v < f u)).card : ℝ) - ((Q.card : ℝ) - 1) / 2) ^ 2 =
      (Q.card : ℝ) * ((Q.card : ℝ) ^ 2 - 1) / 12 := by
  set r : ℂ → ℕ := fun v => (Q.filter (fun u => f v < f u)).card with hr
  have lt : ∀ a ∈ Q, ∀ b ∈ Q, f a < f b → r b < r a := by
    intro a _ b hb h
    refine card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at hu ⊢
      exact ⟨hu.1, h.trans hu.2⟩
    · have := hsub (mem_filter.2 ⟨hb, h⟩)
      exact lt_irrefl _ (mem_filter.1 this).2
  have inj : Set.InjOn r Q := by
    intro a ha b hb h
    refine hf ha hb (le_antisymm ?_ ?_)
    · by_contra c
      exact (lt b hb a ha (not_le.1 c)).ne h
    · by_contra c
      exact (lt a ha b hb (not_le.1 c)).ne h.symm
  have img : Q.image r = range Q.card := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      rw [mem_range]
      refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
      exact lt_irrefl _ (mem_filter.1 (hsub hv)).2
    · rw [card_image_of_injOn inj, card_range]
  rw [← sum_range_sq_center, ← img, sum_image inj]

/-- A rotation for which no segment lies on a sector boundary. -/
lemma exists_generic (Q : Finset ℂ) (k : ℕ) :
    ∃ θ₀ : ℝ, ∀ a ∈ Q, ∀ b ∈ Q, ∀ t : ℤ, (b - a).arg - θ₀ ≠ t * (π / k) := by
  set bad : Set ℝ := ⋃ x ∈ (Q ×ˢ Q : Finset (ℂ × ℂ)),
    Set.range (fun t : ℤ => (x.2 - x.1).arg - t * (π / k)) with hbad
  have hc : bad.Countable :=
    Set.Countable.biUnion (Finset.countable_toSet _) fun x _ => Set.countable_range _
  obtain ⟨θ₀, h⟩ : ∃ θ₀, θ₀ ∉ bad := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hc.mono fun x _ => h x)
  refine ⟨θ₀, fun a ha b hb t ht => h ?_⟩
  rw [hbad]
  refine Set.mem_biUnion (x := (a, b)) (mem_product.2 ⟨ha, hb⟩) ⟨t, ?_⟩
  simp only
  linarith

/-- The half-plane test for the open half-circle starting at the boundary `J`. -/
lemma half_plane {k : ℕ} (hk : 0 < k) (θ₀ : ℝ) {z : ℂ}
    (gen : ∀ t : ℤ, z.arg - θ₀ ≠ t * (π / k)) {J : ℕ} (hJ : J < 2 * k) :
    let x := dir θ₀ z - J * (π / k)
    ((∃ i < k, (sec k θ₀ z : ZMod (2 * k)) = (J : ZMod (2 * k)) + i) ↔ 0 < Real.sin x) ∧
      Real.sin x ≠ 0 := by
  intro x
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) < π / k := by positivity
  have hkp : (k : ℝ) * (π / k) = π := by field_simp
  have gen' : ∀ t : ℤ, dir θ₀ z ≠ t * (π / k) := by
    intro t h
    have e1 : dir θ₀ z =
        z.arg - θ₀ - (toIcoDiv Real.two_pi_pos 0 (z.arg - θ₀) : ℝ) * (2 * π) := by
      unfold dir
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    refine gen (t + toIcoDiv Real.two_pi_pos 0 (z.arg - θ₀) * (2 * k)) ?_
    push_cast
    have : (toIcoDiv Real.two_pi_pos 0 (z.arg - θ₀) : ℝ) * (2 * k) * (π / k) =
        (toIcoDiv Real.two_pi_pos 0 (z.arg - θ₀) : ℝ) * (2 * π) := by
      field_simp
    rw [add_mul, this]
    linarith
  set d := sec k θ₀ z with hd
  have hdlt : d < 2 * k := sec_lt hk θ₀ z
  have h1 : (d : ℝ) * (π / k) < dir θ₀ z :=
    lt_of_le_of_ne (sec_bounds hk θ₀ z).1 (fun h => gen' d (by rw [← h]; norm_num [hd]))
  have h2 : dir θ₀ z < ((d : ℝ) + 1) * (π / k) := (sec_bounds hk θ₀ z).2
  -- the sector offset from `J`
  obtain ⟨i, hi2, hcast, c, hc, hx⟩ : ∃ i < 2 * k, (d : ZMod (2 * k)) = J + i ∧
      ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ (i : ℝ) * (π / k) < x + c * (2 * π) ∧
        x + c * (2 * π) < (i + 1) * (π / k) := by
    rcases le_or_gt J d with h | h
    · refine ⟨d - J, by omega, by rw [Nat.cast_sub h]; ring, 0, Or.inl rfl, ?_⟩
      rw [Nat.cast_sub h]
      simp only [Int.cast_zero, zero_mul, add_zero]
      constructor <;> simp only [x] <;> nlinarith
    · refine ⟨d + 2 * k - J, by omega, ?_, 1, Or.inr rfl, ?_⟩
      · rw [Nat.cast_sub (by omega), Nat.cast_add]
        have : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self _
        rw [this]; ring
      · rw [Nat.cast_sub (by omega)]
        push_cast
        have : (2 : ℝ) * k * (π / k) = 2 * π := by field_simp
        constructor <;> simp only [x] <;> nlinarith
  have hsin : Real.sin x = Real.sin (x + c * (2 * π)) := (Real.sin_add_int_mul_two_pi x c).symm
  have hex : (∃ i' < k, (d : ZMod (2 * k)) = J + i') ↔ i < k := by
    constructor
    · rintro ⟨i', hi', h⟩
      rw [hcast, add_right_inj, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hi2,
        Nat.mod_eq_of_lt (by omega)] at h
      omega
    · intro h
      exact ⟨i, h, hcast⟩
  rw [hex, hsin]
  set y := x + c * (2 * π) with hy
  by_cases h : i < k
  · have h3 : ((i : ℝ) + 1) * (π / k) ≤ π := by
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right this hp.le).trans hkp.le
    have h4 : 0 ≤ (i : ℝ) * (π / k) := by positivity
    have : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    exact ⟨iff_of_true h this, this.ne'⟩
  · have h3 : π ≤ (i : ℝ) * (π / k) := by
      have : (k : ℝ) ≤ i := by exact_mod_cast not_lt.1 h
      exact hkp.symm.le.trans (mul_le_mul_of_nonneg_right this hp.le)
    have h4 : ((i : ℝ) + 1) * (π / k) ≤ 2 * π := by
      have : (i : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hi2
      have e : (2 : ℝ) * k * (π / k) = 2 * π := by field_simp
      exact (mul_le_mul_of_nonneg_right this hp.le).trans e.le
    have : Real.sin y < 0 := by
      have e1 : Real.sin y = -Real.sin (y - π) := by
        rw [Real.sin_sub_pi]; ring
      rw [e1, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    exact ⟨iff_of_false h (not_lt.2 this.le), this.ne⟩

lemma im_rot (θ₀ φ : ℝ) (z : ℂ) :
    (z * Complex.exp (-(((θ₀ + φ : ℝ) : ℂ)) * Complex.I)).im =
      ‖z‖ * Real.sin (dir θ₀ z - φ) := by
  conv_lhs => arg 1; arg 1; rw [polar θ₀ z]
  rw [mul_assoc, ← Complex.exp_add]
  have : ((θ₀ + dir θ₀ z : ℝ) : ℂ) * Complex.I + -(((θ₀ + φ : ℝ) : ℂ)) * Complex.I =
      ((dir θ₀ z - φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The number of small angles of `Q`, bounded below. -/
lemma cnt_small_ge {k : ℕ} (hk : 0 < k) {ε : ℝ} (hkε : π / k ≤ ε) (Q : Finset ℂ) :
    (Q.card : ℝ) * ((Q.card : ℝ) - 1) ^ 2 / (4 * k) +
        k * Real.sin (π / (2 * k)) ^ 2 * ((Q.card : ℝ) * ((Q.card : ℝ) ^ 2 - 1)) / 12 -
        (Q.card : ℝ) * ((Q.card : ℝ) - 1) / 2 ≤ (cnt (fun θ => θ < ε) Q : ℝ) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨θ₀, gen⟩ := exists_generic Q k
  set n := Q.card with hn
  set cls : ℂ → ZMod (2 * k) → Finset ℂ := fun v J =>
    (Q.erase v).filter (fun u => (sec k θ₀ (u - v) : ZMod (2 * k)) = J) with hcls
  set m : ℂ → ZMod (2 * k) → ℝ := fun v J => ((cls v J).card : ℝ) with hm
  -- pairs of rays in one sector give distinct small angles
  have lower : ∑ v ∈ Q, ∑ J, (m v J * (m v J - 1) / 2) ≤ (cnt (fun θ => θ < ε) Q : ℝ) := by
    rw [cnt_eq_sum_vertex, Nat.cast_sum]
    refine sum_le_sum fun v _ => ?_
    have h1 : ∑ J, ((cls v J).card.choose 2) ≤
        (((Q.erase v).powersetCard 2).filter (HasAt (fun θ => θ < ε) v)).card := by
      have hd : (↑(univ : Finset (ZMod (2 * k))) : Set (ZMod (2 * k))).PairwiseDisjoint
          (fun J => (cls v J).powersetCard 2) := by
        intro a _ b _ hab
        refine disjoint_left.2 fun S hS hS' => hab ?_
        rw [mem_powersetCard] at hS hS'
        obtain ⟨u, hu⟩ := card_pos.1 (show 0 < S.card by omega)
        exact (mem_filter.1 (hS.1 hu)).2.symm.trans (mem_filter.1 (hS'.1 hu)).2
      simp_rw [← card_powersetCard]
      rw [← card_biUnion hd]
      refine card_le_card fun S hS => ?_
      obtain ⟨J, -, hS⟩ := mem_biUnion.1 hS
      obtain ⟨hsub, h2⟩ := mem_powersetCard.1 hS
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
      have ha := mem_filter.1 (hsub (mem_insert_self _ _))
      have hb := mem_filter.1 (hsub (mem_insert_of_mem (mem_singleton_self _)))
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨hsub.trans (filter_subset _ _), h2⟩, ?_⟩
      rw [hasAt_pair _ _ _ _ hab, angle_def]
      have hsec : sec k θ₀ (a - v) = sec k θ₀ (b - v) := by
        have h := ha.2.trans hb.2.symm
        rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (sec_lt hk _ _),
          Nat.mod_eq_of_lt (sec_lt hk _ _)] at h
      exact (angle_lt_of_sec hk θ₀ (sub_ne_zero.2 (mem_erase.1 ha.1).1)
        (sub_ne_zero.2 (mem_erase.1 hb.1).1) hsec).trans_le hkε
    have h2 : ∑ J, (m v J * (m v J - 1) / 2) = ((∑ J, ((cls v J).card.choose 2) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun J _ => by rw [Nat.cast_choose_two]
    rw [h2]
    exact_mod_cast h1
  -- the total degree
  have total : ∀ v ∈ Q, ∑ J, m v J = (n : ℝ) - 1 := by
    intro v hv
    have := card_eq_sum_card_fiberwise (s := Q.erase v) (t := (univ : Finset (ZMod (2 * k))))
      (f := fun u => (sec k θ₀ (u - v) : ZMod (2 * k))) (fun _ _ => mem_univ _)
    rw [card_erase_of_mem hv, ← hn] at this
    have h1 : 1 ≤ n := card_pos.2 ⟨v, hv⟩
    simp only [hm, hcls]
    rw [← Nat.cast_sum, ← this, Nat.cast_sub h1, Nat.cast_one]
  set R : ℂ → ZMod (2 * k) → ℝ := fun v j => ∑ i ∈ range k, m v (j + i) with hR
  set h : ℂ → ZMod (2 * k) → ℝ := fun v j => R v j - ((n : ℝ) - 1) / 2 with hh
  have h2k : (k : ZMod (2 * k)) + k = 0 := by
    rw [← Nat.cast_add, ← two_mul]
    exact ZMod.natCast_self _
  -- a half-turn complements the count
  have anti : ∀ v ∈ Q, ∀ j, R v j + R v (j + k) = (n : ℝ) - 1 := by
    intro v hv j
    have h1 : ∑ J, m v (j + J) = ∑ J, m v J :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun _ => rfl)
    have h2 : ∑ J : ZMod (2 * k), m v (j + J) = ∑ i ∈ range (2 * k), m v (j + i) := by
      refine (sum_nbij (fun i : ℕ => (i : ZMod (2 * k))) (fun _ _ => mem_univ _) ?_ ?_
        (fun _ _ => rfl)).symm
      · intro a ha b hb hab
        rw [coe_range, Set.mem_Iio] at ha hb
        rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hb] at hab
      · intro x _
        exact ⟨x.val, by simpa using ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
    rw [← total v hv, ← h1, h2, show range (2 * k) = range (k + k) by rw [two_mul], sum_range_add]
    simp only [hR, Nat.cast_add, add_assoc]
  have step : ∀ v ∈ Q, ∀ j, h v (j + 1) - h v j = m v (j + k) - m v j := by
    intro v _ j
    have h1 : R v (j + 1) + m v j = R v j + m v (j + k) := by
      have e1 := sum_range_succ' (fun i : ℕ => m v (j + i)) k
      have e2 := sum_range_succ (fun i : ℕ => m v (j + i)) k
      rw [e2] at e1
      simp only [Nat.cast_zero, add_zero] at e1
      have e3 : ∑ i ∈ range k, m v (j + ((i + 1 : ℕ) : ZMod (2 * k))) = R v (j + 1) :=
        sum_congr rfl fun i _ => by
          rw [Nat.cast_add, Nat.cast_one, add_comm (i : ZMod (2 * k)), ← add_assoc]
      rw [e3] at e1
      exact e1.symm
    simp only [hh]
    linarith
  have hanti : ∀ v ∈ Q, ∀ j, h v (j + k) = -h v j := by
    intro v hv j
    have := anti v hv j
    simp only [hh]
    linarith
  have mean : ∀ v ∈ Q, ∑ j, h v j = 0 := by
    intro v hv
    have h1 : ∑ j, h v (j + k) = ∑ j, h v j :=
      Fintype.sum_equiv (Equiv.addRight (k : ZMod (2 * k))) _ _ (fun _ => rfl)
    rw [sum_congr rfl fun j _ => hanti v hv j, sum_neg_distrib] at h1
    linarith
  -- the ranks
  have rank : ∀ j : ZMod (2 * k), ∑ v ∈ Q, h v j ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    intro j
    set J := j.val with hJ
    have hJlt : J < 2 * k := ZMod.val_lt j
    have hJj : (J : ZMod (2 * k)) = j := ZMod.natCast_zmod_val j
    set f : ℂ → ℝ := fun u =>
      (u * Complex.exp (-(((θ₀ + J * (π / k) : ℝ) : ℂ)) * Complex.I)).im with hf
    have fsub : ∀ u v : ℂ, f u - f v = ‖u - v‖ * Real.sin (dir θ₀ (u - v) - J * (π / k)) := by
      intro u v
      rw [← im_rot]
      simp only [hf]
      rw [sub_mul, Complex.sub_im]
    have finj : Set.InjOn f Q := by
      intro a ha b hb hab
      by_contra hne
      have hz : a - b ≠ 0 := sub_ne_zero.2 hne
      have := (half_plane hk θ₀ (gen b hb a ha) hJlt).2
      have e1 := fsub a b
      rw [hab, sub_self] at e1
      exact this ((mul_eq_zero.1 e1.symm).resolve_left (norm_ne_zero_iff.2 hz))
    have hRf : ∀ v ∈ Q, R v j = ((Q.filter (fun u => f v < f u)).card : ℝ) := by
      intro v hv
      have hdisj : (↑(range k) : Set ℕ).PairwiseDisjoint (fun i : ℕ => cls v (j + i)) := by
        intro a ha b hb hab
        rw [coe_range, Set.mem_Iio] at ha hb
        refine disjoint_left.2 fun u hu hu' => hab ?_
        have h := (mem_filter.1 hu).2.symm.trans (mem_filter.1 hu').2
        rwa [add_right_inj, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at h
      have : (range k).biUnion (fun i : ℕ => cls v (j + i)) =
          Q.filter (fun u => f v < f u) := by
        ext u
        simp only [mem_biUnion, mem_range, hcls, mem_filter, mem_erase]
        have main : u ≠ v → u ∈ Q →
            ((∃ i < k, (sec k θ₀ (u - v) : ZMod (2 * k)) = j + i) ↔ f v < f u) := by
          intro hne hu
          have hz : u - v ≠ 0 := sub_ne_zero.2 hne
          have := (half_plane hk θ₀ (gen v hv u hu) hJlt).1
          rw [hJj] at this
          rw [this, ← sub_pos (a := f u), fsub]
          exact (mul_pos_iff_of_pos_left (norm_pos_iff.2 hz)).symm
        constructor
        · rintro ⟨i, hi, ⟨hne, hu⟩, hs⟩
          exact ⟨hu, (main hne hu).1 ⟨i, hi, hs⟩⟩
        · rintro ⟨hu, hlt⟩
          have hne : u ≠ v := by
            rintro rfl
            exact lt_irrefl _ hlt
          obtain ⟨i, hi, hs⟩ := (main hne hu).2 hlt
          exact ⟨i, hi, ⟨hne, hu⟩, hs⟩
      simp only [hR, hm]
      rw [← Nat.cast_sum, ← card_biUnion hdisj, this]
    rw [sum_congr rfl fun v hv => show h v j ^ 2 =
        (((Q.filter (fun u => f v < f u)).card : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 by
      simp only [hh, hRf v hv]]
    exact sum_rank_sq Q f finj
  -- per vertex estimate
  have vertex : ∀ v ∈ Q,
      ((n : ℝ) - 1) ^ 2 / (4 * k) + Real.sin (π / (2 * k)) ^ 2 / 2 * ∑ j, h v j ^ 2 -
        ((n : ℝ) - 1) / 2 ≤ ∑ J, (m v J * (m v J - 1) / 2) := by
    intro v hv
    have shiftsum : ∑ J, m v (J + k) = ∑ J, m v J :=
      Fintype.sum_equiv (Equiv.addRight (k : ZMod (2 * k))) _ _ (fun _ => rfl)
    have shiftsq : ∑ J, m v (J + k) ^ 2 = ∑ J, m v J ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (k : ZMod (2 * k))) _ (fun J => m v J ^ 2)
        (fun _ => rfl)
    have e1 : ∑ J, (m v J + m v (J + k)) ^ 2 + ∑ J, (h v (J + 1) - h v J) ^ 2 =
        4 * ∑ J, m v J ^ 2 := by
      have e0 : ∀ J, (m v J + m v (J + k)) ^ 2 + (h v (J + 1) - h v J) ^ 2 =
          2 * m v J ^ 2 + 2 * m v (J + k) ^ 2 := by
        intro J
        rw [step v hv J]
        ring
      rw [← sum_add_distrib, sum_congr rfl fun J _ => e0 J, sum_add_distrib, ← mul_sum,
        ← mul_sum, shiftsq]
      ring
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod (2 * k))))
      (f := fun J => m v J + m v (J + k))
    rw [sum_add_distrib, shiftsum, total v hv, card_univ, ZMod.card] at cs
    have w1 := wirtinger (N := 2 * k) (by omega) (h v) (mean v hv)
    rw [Nat.cast_mul, Nat.cast_ofNat] at w1 cs
    have e2 : ∑ J, (m v J * (m v J - 1) / 2) = (∑ J, m v J ^ 2) / 2 - ((n : ℝ) - 1) / 2 := by
      rw [← total v hv, sum_div, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun J _ => by ring
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have cs' : ((n : ℝ) - 1) ^ 2 * 2 / k ≤ ∑ J, (m v J + m v (J + k)) ^ 2 := by
      rw [div_le_iff₀ hk']
      nlinarith
    have e3 : ((n : ℝ) - 1) ^ 2 / (4 * k) = (((n : ℝ) - 1) ^ 2 * 2 / k) / 8 := by
      field_simp
      ring
    rw [e2, e3]
    linarith
  refine le_trans (le_of_eq ?_) ((sum_le_sum vertex).trans lower)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_comm, sum_congr rfl fun j _ => rank j]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← hn]
  push_cast
  ring

theorem G_lower {k : ℕ} (hk : 0 < k) {ε : ℝ} (hkε : π / k ≤ ε) :
    1 / (2 * k) + k / 6 * Real.sin (π / (2 * k)) ^ 2 ≤ G ε := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set p : ℝ → Prop := fun θ => θ < ε with hp
  set c := Real.sin (π / (2 * k)) ^ 2 with hc
  have hlim : Tendsto (fun n : ℕ => 1 / (2 * (k : ℝ)) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) +
      k / 6 * c * (((n : ℝ) - (-1)) / ((n : ℝ) - 2)) - 1 / ((n : ℝ) - 2)) atTop
      (𝓝 (1 / (2 * k) * 1 + k / 6 * c * 1 - 0)) := by
    refine (((tendsto_natDiv 1 2).const_mul _).add ((tendsto_natDiv (-1) 2).const_mul _)).sub ?_
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ (-2) tendsto_natCast_atTop_atTop
  rw [mul_one, mul_one, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (tendsto_frac p) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨P, hP, -, hcnt⟩ := (minCount_isLeast p n).1
  have h1 := cnt_small_ge hk hkε P
  rw [hcnt, hP, ← hc] at h1
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have a : (n : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < n - 1 := by linarith
    exact this.ne'
  have b : (n : ℝ) - 2 ≠ 0 := by
    have : (0 : ℝ) < n - 2 := by linarith
    exact this.ne'
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have hpos : (0 : ℝ) < 3 * (n.choose 3 : ℝ) := by
    have : 0 < n.choose 3 := Nat.choose_pos hn
    positivity
  unfold frac
  rw [le_div_iff₀ hpos]
  refine le_trans (le_of_eq ?_) h1
  rw [choose_three_cast]
  field_simp
  ring

/-! ## The upper bound for `G`: short arcs on a circle -/

noncomputable def onCircle (α : ℝ) : ℂ := Complex.exp ((α : ℂ) * Complex.I)

lemma onCircle_sub (α β : ℝ) :
    onCircle α - onCircle β =
      (2 * Complex.I) * (((Real.sin ((α - β) / 2) : ℝ) : ℂ) * onCircle ((α + β) / 2)) := by
  have h := Complex.two_sin (((α - β) / 2 : ℝ) : ℂ)
  have e1 : onCircle α = Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) *
      onCircle ((α + β) / 2) := by
    unfold onCircle
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : onCircle β = Complex.exp (-(((α - β) / 2 : ℝ) : ℂ) * Complex.I) *
      onCircle ((α + β) / 2) := by
    unfold onCircle
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2, Complex.ofReal_sin]
  linear_combination (-Complex.I * onCircle ((α + β) / 2)) * h +
    (-onCircle ((α + β) / 2) * (Complex.exp (-(((α - β) / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I))) * Complex.I_sq

/-- The angle between two chords at a common point of the circle, via their midpoints. -/
lemma angle_chords (α β γ : ℝ) :
    EuclideanGeometry.angle (onCircle α) (onCircle β) (onCircle γ) =
      InnerProductGeometry.angle (Real.sin ((α - β) / 2) • onCircle ((α + β) / 2))
        (Real.sin ((γ - β) / 2) • onCircle ((γ + β) / 2)) := by
  rw [angle_def, onCircle_sub, onCircle_sub, Complex.angle_mul_left, Complex.real_smul,
    Complex.real_smul]
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero

lemma angle_onCircle {x y : ℝ} (h : |x - y| < π) :
    InnerProductGeometry.angle (onCircle x) (onCircle y) = |x - y| := by
  have := angle_polar (r := 1) (s := 1) one_pos one_pos h
  simpa [onCircle] using this

/-- The three inscribed angles of points in cyclic order. -/
lemma circle_angles {α β γ : ℝ} (hab : α < β) (hbc : β < γ) (hca : γ < α + 2 * π) :
    EuclideanGeometry.angle (onCircle β) (onCircle α) (onCircle γ) = (γ - β) / 2 ∧
    EuclideanGeometry.angle (onCircle α) (onCircle β) (onCircle γ) = π - (γ - α) / 2 ∧
    EuclideanGeometry.angle (onCircle α) (onCircle γ) (onCircle β) = (β - α) / 2 := by
  have pos : ∀ x : ℝ, 0 < x → x < 2 * π → 0 < Real.sin (x / 2) := fun x h1 h2 =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have neg : ∀ x : ℝ, -(2 * π) < x → x < 0 → Real.sin (x / 2) < 0 := by
    intro x h1 h2
    have := pos (-x) (by linarith) (by linarith)
    rw [neg_div, Real.sin_neg] at this
    linarith
  have A : EuclideanGeometry.angle (onCircle β) (onCircle α) (onCircle γ) = (γ - β) / 2 := by
    have e1 : (β + α) / 2 - (γ + α) / 2 = -((γ - β) / 2) := by ring
    rw [angle_chords, InnerProductGeometry.angle_smul_left_of_pos _ _
        (pos (β - α) (by linarith) (by linarith)),
      InnerProductGeometry.angle_smul_right_of_pos _ _
        (pos (γ - α) (by linarith) (by linarith)),
      angle_onCircle (by rw [e1, abs_neg, abs_of_pos (by linarith)]; linarith),
      e1, abs_neg, abs_of_pos (by linarith)]
  have C : EuclideanGeometry.angle (onCircle α) (onCircle γ) (onCircle β) = (β - α) / 2 := by
    have e1 : (α + γ) / 2 - (β + γ) / 2 = -((β - α) / 2) := by ring
    have h1 := neg (α - γ) (by linarith) (by linarith)
    have h2 := neg (β - γ) (by linarith) (by linarith)
    rw [angle_chords]
    rw [show Real.sin ((α - γ) / 2) • onCircle ((α + γ) / 2) =
        -((-Real.sin ((α - γ) / 2)) • onCircle ((α + γ) / 2)) by rw [neg_smul, neg_neg],
      show Real.sin ((β - γ) / 2) • onCircle ((β + γ) / 2) =
        -((-Real.sin ((β - γ) / 2)) • onCircle ((β + γ) / 2)) by rw [neg_smul, neg_neg],
      InnerProductGeometry.angle_neg_neg,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.2 h1),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (neg_pos.2 h2),
      angle_onCircle (by rw [e1, abs_neg, abs_of_pos (by linarith)]; linarith),
      e1, abs_neg, abs_of_pos (by linarith)]
  refine ⟨A, ?_, C⟩
  have h1 := neg (α - β) (by linarith) (by linarith)
  have h2 := pos (γ - β) (by linarith) (by linarith)
  have e1 : (α + β) / 2 - (γ + β) / 2 = -((γ - α) / 2) := by ring
  rw [angle_chords]
  rw [show Real.sin ((α - β) / 2) • onCircle ((α + β) / 2) =
      -((-Real.sin ((α - β) / 2)) • onCircle ((α + β) / 2)) by rw [neg_smul, neg_neg],
    InnerProductGeometry.angle_neg_left,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.2 h1),
    InnerProductGeometry.angle_smul_right_of_pos _ _ h2,
    angle_onCircle (by rw [e1, abs_neg, abs_of_pos (by linarith)]; linarith),
    e1, abs_neg, abs_of_pos (by linarith)]

/-- The angle of the `i`-th point of the `r`-th arc. -/
noncomputable def arcAngle (s m : ℕ) (ρ : ℝ) (x : ℕ × ℕ) : ℝ :=
  2 * π * x.1 / s + ρ * ((x.2 : ℝ) + 1) / (m + 1)

noncomputable def arcPoint (s m : ℕ) (ρ : ℝ) (x : ℕ × ℕ) : ℂ := onCircle (arcAngle s m ρ x)

section Arcs

variable {s m : ℕ} {ρ : ℝ}

lemma offset_mem (hρ : 0 < ρ) {i : ℕ} (hi : i < m) :
    0 < ρ * ((i : ℝ) + 1) / (m + 1) ∧ ρ * ((i : ℝ) + 1) / (m + 1) < ρ := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hm]
  have : (i : ℝ) < m := by exact_mod_cast hi
  exact mul_lt_mul_of_pos_left (by linarith) hρ

lemma arc_sep (hρ : 0 < ρ) (hρs : ρ < π / s) {x y : ℕ × ℕ} (hx : x.2 < m) (hy : y.2 < m)
    (h : x.1 < y.1) :
    2 * π / s - ρ < arcAngle s m ρ y - arcAngle s m ρ x := by
  have hs : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at hρs
      linarith
    · exact_mod_cast h0
  have h1 : (x.1 : ℝ) + 1 ≤ y.1 := by exact_mod_cast h
  have h2 : 2 * π * x.1 / s + 2 * π / s ≤ 2 * π * y.1 / s := by
    rw [← add_div, div_le_div_iff_of_pos_right hs]
    nlinarith [Real.pi_pos]
  unfold arcAngle
  linarith [(offset_mem hρ hx).2, (offset_mem hρ hy).1]

lemma arc_range (hρ : 0 < ρ) (hρs : ρ < π / s) {x : ℕ × ℕ} (hx1 : x.1 < s) (hx : x.2 < m) :
    0 < arcAngle s m ρ x ∧ arcAngle s m ρ x < 2 * π - π / s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h1 : (x.1 : ℝ) + 1 ≤ s := by exact_mod_cast hx1
  have h2 : 2 * π * x.1 / s ≤ 2 * π - 2 * (π / s) := by
    have e : 2 * π - 2 * (π / s) = 2 * π * ((s : ℝ) - 1) / s := by field_simp
    rw [e, div_le_div_iff_of_pos_right hs]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h0 : (0 : ℝ) ≤ 2 * π * x.1 / s := by positivity
  unfold arcAngle
  constructor <;> linarith [(offset_mem hρ hx).1, (offset_mem hρ hx).2]

/-- Order the indices by cluster and then by position. -/
def Lt (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

lemma arc_lt (hρ : 0 < ρ) (hρs : ρ < π / s) {x y : ℕ × ℕ} (hx : x.2 < m) (hy : y.2 < m)
    (h : Lt x y) : arcAngle s m ρ x < arcAngle s m ρ y := by
  rcases h with h | ⟨h1, h2⟩
  · have := arc_sep hρ hρs hx hy h
    have h3 : π / s ≤ 2 * π / s :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (Nat.cast_nonneg _)
    linarith
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : (x.2 : ℝ) < y.2 := by exact_mod_cast h2
    have h3 : ρ * ((x.2 : ℝ) + 1) / (m + 1) < ρ * ((y.2 : ℝ) + 1) / (m + 1) := by
      rw [div_lt_div_iff_of_pos_right hm]
      exact mul_lt_mul_of_pos_left (by linarith) hρ
    unfold arcAngle
    rw [h1]
    linarith

lemma arc_diff (hρ : 0 < ρ) {x z : ℕ × ℕ} (hz1 : z.1 < s) (hx : x.2 < m) (hz : z.2 < m) :
    arcAngle s m ρ z - arcAngle s m ρ x < 2 * π - 2 * (π / s) + ρ := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h1 : (z.1 : ℝ) + 1 ≤ s := by exact_mod_cast hz1
  have h2 : 2 * π * z.1 / s ≤ 2 * π - 2 * (π / s) := by
    have e : 2 * π - 2 * (π / s) = 2 * π * ((s : ℝ) - 1) / s := by field_simp
    rw [e, div_le_div_iff_of_pos_right hs]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h0 : (0 : ℝ) ≤ 2 * π * x.1 / s := by positivity
  unfold arcAngle
  linarith [(offset_mem hρ hx).1, (offset_mem hρ hz).2]

lemma arc_inj (hρ : 0 < ρ) (hρs : ρ < π / s) :
    Set.InjOn (arcPoint s m ρ) (range s ×ˢ range m : Finset (ℕ × ℕ)) := by
  intro x hx y hy h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  by_contra hne
  have key : ∀ u v : ℕ × ℕ, u.1 < s → u.2 < m → v.1 < s → v.2 < m → Lt u v →
      arcPoint s m ρ u ≠ arcPoint s m ρ v := by
    intro u v hu1 hu hv1 hv huv h
    have hlt := arc_lt hρ hρs hu hv huv
    have ru := arc_range hρ hρs hu1 hu
    have rv := arc_range hρ hρs hv1 hv
    have hp : 0 ≤ π / s := by positivity
    unfold arcPoint onCircle at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h2 : arcAngle s m ρ u = arcAngle s m ρ v + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hn0 : (n : ℝ) < 0 := by
      by_contra c
      have := mul_nonneg (not_lt.1 c) Real.two_pi_pos.le
      linarith
    have hn1 : (-1 : ℝ) < n := by
      by_contra c
      have := mul_le_mul_of_nonneg_right (not_lt.1 c) Real.two_pi_pos.le
      linarith [ru.1, rv.2]
    have a : n < 0 := by exact_mod_cast hn0
    have b : -1 < n := by exact_mod_cast hn1
    omega
  have : Lt x y ∨ Lt y x := by
    unfold Lt
    have : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_contra c
      rw [not_or, not_not, not_not] at c
      exact hne (Prod.ext c.1 c.2)
    omega
  rcases this with c | c
  · exact key x y hx.1 hx.2 hy.1 hy.2 c h
  · exact key y x hy.1 hy.2 hx.1 hx.2 c h.symm

/-- The properties of one triple of the circle construction, with indices in order. -/
lemma arc_triple (hρ : 0 < ρ) {ε : ℝ} (hρε : ρ < ε) (hρ2 : ρ < π / s - ε)
    (hs : 2 ≤ s) {x y z : ℕ × ℕ} (hx1 : x.1 < s) (hy1 : y.1 < s) (hz1 : z.1 < s)
    (hx : x.2 < m) (hy : y.2 < m) (hz : z.2 < m) (hxy : Lt x y) (hyz : Lt y z) :
    cr (arcPoint s m ρ y - arcPoint s m ρ x) (arcPoint s m ρ z - arcPoint s m ρ x) ≠ 0 ∧
    w (fun θ => θ < ε) {arcPoint s m ρ x, arcPoint s m ρ y, arcPoint s m ρ z} ≤
      if x.1 = z.1 then 2 else if x.1 = y.1 ∨ y.1 = z.1 then 1 else 0 := by
  have hρs : ρ < π / s := by linarith
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hps : π / s ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos hs'
  have hab := arc_lt hρ hρs hx hy hxy
  have hbc := arc_lt hρ hρs hy hz hyz
  have ra := arc_range hρ hρs hx1 hx
  have rc := arc_range hρ hρs hz1 hz
  have hca : arcAngle s m ρ z < arcAngle s m ρ x + 2 * π := by
    have : 0 ≤ π / s := by positivity
    linarith [ra.1, rc.2]
  obtain ⟨A, B, C⟩ := circle_angles hab hbc hca
  have mem : ∀ u : ℕ × ℕ, u.1 < s → u.2 < m → u ∈ range s ×ˢ range m := fun u h1 h2 =>
    mem_product.2 ⟨mem_range.2 h1, mem_range.2 h2⟩
  have inj := arc_inj (s := s) (m := m) hρ hρs
  have ne : ∀ u v : ℕ × ℕ, u.1 < s → u.2 < m → v.1 < s → v.2 < m → Lt u v →
      arcPoint s m ρ u ≠ arcPoint s m ρ v := by
    intro u v hu1 hu hv1 hv huv h
    have := inj (mem u hu1 hu) (mem v hv1 hv) h
    subst this
    unfold Lt at huv
    omega
  have nab := ne x y hx1 hx hy1 hy hxy
  have nbc := ne y z hy1 hy hz1 hz hyz
  have nac := ne x z hx1 hx hz1 hz (by unfold Lt at *; omega)
  unfold arcPoint at nab nbc nac ⊢
  have hcr : cr (onCircle (arcAngle s m ρ y) - onCircle (arcAngle s m ρ x))
      (onCircle (arcAngle s m ρ z) - onCircle (arcAngle s m ρ x)) ≠ 0 := by
    have A' : InnerProductGeometry.angle
        (onCircle (arcAngle s m ρ y) - onCircle (arcAngle s m ρ x))
        (onCircle (arcAngle s m ρ z) - onCircle (arcAngle s m ρ x)) =
        (arcAngle s m ρ z - arcAngle s m ρ y) / 2 := A
    refine cr_ne_of_angle (sub_ne_zero.2 nab.symm) (sub_ne_zero.2 nac.symm) ?_ ?_
    · rw [A']; linarith
    · rw [A']; linarith
  refine ⟨hcr, ?_⟩
  rw [w_triple _ nab nac nbc, A, B, C]
  have hxy1 : x.1 ≤ y.1 := by
    unfold Lt at hxy
    omega
  have hyz1 : y.1 ≤ z.1 := by
    unfold Lt at hyz
    omega
  -- an arc between different clusters gives an angle which is not small
  have big : ∀ {u v : ℕ × ℕ}, u.2 < m → v.2 < m → u.1 < v.1 →
      ¬ (arcAngle s m ρ v - arcAngle s m ρ u) / 2 < ε := by
    intro u v hu hv h
    have := arc_sep hρ hρs hu hv h
    have e2 : 2 * π / s = 2 * (π / s) := by ring
    rw [not_lt]
    linarith
  have mid : ¬ π - (arcAngle s m ρ z - arcAngle s m ρ x) / 2 < ε := by
    have := arc_diff (s := s) (m := m) hρ hz1 hx hz
    rw [not_lt]
    linarith
  rw [ite_eq_right mid]
  by_cases h1 : x.1 = y.1
  · by_cases h2 : y.1 = z.1
    · rw [ite_eq_left (h1.trans h2)]
      split_ifs <;> omega
    · rw [ite_eq_right (show x.1 ≠ z.1 by omega), ite_eq_left (Or.inl h1),
        ite_eq_right (big hy hz (show y.1 < z.1 by omega))]
      split_ifs <;> omega
  · have h3 : ¬ x.1 = z.1 := by omega
    rw [ite_eq_right h3, ite_eq_right (big hx hy (show x.1 < y.1 by omega))]
    by_cases h2 : y.1 = z.1
    · rw [ite_eq_left (Or.inr h2)]
      split_ifs <;> omega
    · rw [ite_eq_right (big hy hz (show y.1 < z.1 by omega)), ite_eq_right (by omega)]

end Arcs

lemma sort_three {a b c : ℕ × ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : ℕ × ℕ, ({a, b, c} : Finset (ℕ × ℕ)) = {x, y, z} ∧ Lt x y ∧ Lt y z := by
  have tri : ∀ u v : ℕ × ℕ, u ≠ v → Lt u v ∨ Lt v u := by
    intro u v h
    have : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
      by_contra c
      rw [not_or, not_not, not_not] at c
      exact h (Prod.ext c.1 c.2)
    unfold Lt
    omega
  have trans : ∀ {u v t : ℕ × ℕ}, Lt u v → Lt v t → Lt u t := by
    intro u v t h1 h2
    unfold Lt at *
    omega
  have key : ∀ x y z : ℕ × ℕ, (∀ t, t ∈ ({a, b, c} : Finset (ℕ × ℕ)) ↔
      t ∈ ({x, y, z} : Finset (ℕ × ℕ))) → Lt x y → Lt y z →
      ∃ x y z : ℕ × ℕ, ({a, b, c} : Finset (ℕ × ℕ)) = {x, y, z} ∧ Lt x y ∧ Lt y z :=
    fun x y z h h1 h2 => ⟨x, y, z, Finset.ext h, h1, h2⟩
  rcases tri a b hab with h1 | h1 <;> rcases tri a c hac with h2 | h2 <;>
    rcases tri b c hbc with h3 | h3
  all_goals first
    | exact key a b c (fun t => by simp only [mem_insert, mem_singleton]) h1 h3
    | exact key a c b (fun t => by simp only [mem_insert, mem_singleton]; tauto) h2 h3
    | exact key c a b (fun t => by simp only [mem_insert, mem_singleton]; tauto) h2 h1
    | exact key b a c (fun t => by simp only [mem_insert, mem_singleton]; tauto) h1 h2
    | exact key b c a (fun t => by simp only [mem_insert, mem_singleton]; tauto) h3 h2
    | exact key c b a (fun t => by simp only [mem_insert, mem_singleton]; tauto) h3 h1

/-- The circle construction with `s` clusters of `m` points. -/
lemma circle_construction {s m : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεs : ε < π / s) :
    ∃ Q : Finset ℂ, Q.card = s * m ∧ NC Q ∧
      cnt (fun θ => θ < ε) Q ≤
        2 * (s * m.choose 3) + s * (m.choose 2 * ((s - 1) * m)) := by
  set ρ := min ε (π / s - ε) / 2 with hρdef
  have hmin : 0 < min ε (π / s - ε) := lt_min hε (by linarith)
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hρε : ρ < ε := by
    rw [hρdef]; linarith [min_le_left ε (π / s - ε)]
  have hρ2 : ρ < π / s - ε := by
    rw [hρdef]; linarith [min_le_right ε (π / s - ε)]
  have hρs : ρ < π / s := by linarith
  set I : Finset (ℕ × ℕ) := range s ×ˢ range m with hI
  set P := arcPoint s m ρ with hP
  have inj : Set.InjOn P I := arc_inj hρ hρs
  have memI : ∀ u ∈ I, u.1 < s ∧ u.2 < m := fun u hu => by
    rw [hI, mem_product, mem_range, mem_range] at hu
    exact hu
  -- one triple
  have triple : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a ≠ b → a ≠ c → b ≠ c →
      cr (P b - P a) (P c - P a) ≠ 0 ∧
      w (fun θ => θ < ε) (({a, b, c} : Finset (ℕ × ℕ)).image P) ≤
        (if (({a, b, c} : Finset (ℕ × ℕ)).image Prod.fst).card = 1 then 2 else 0) +
          (if (({a, b, c} : Finset (ℕ × ℕ)).image Prod.fst).card = 2 then 1 else 0) := by
    intro a ha b hb c hc hab hac hbc
    obtain ⟨x, y, z, hxyz, hxy, hyz⟩ := sort_three hab hac hbc
    have mx : x ∈ I := by
      have : x ∈ ({a, b, c} : Finset (ℕ × ℕ)) := hxyz ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> assumption
    have my : y ∈ I := by
      have : y ∈ ({a, b, c} : Finset (ℕ × ℕ)) :=
        hxyz ▸ mem_insert_of_mem (mem_insert_self _ _)
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> assumption
    have mz : z ∈ I := by
      have : z ∈ ({a, b, c} : Finset (ℕ × ℕ)) :=
        hxyz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> assumption
    have T := arc_triple (s := s) (m := m) hρ hρε hρ2 hs (memI x mx).1 (memI y my).1
      (memI z mz).1 (memI x mx).2 (memI y my).2 (memI z mz).2 hxy hyz
    rw [← hP] at T
    constructor
    · -- collinearity does not depend on the order of the three points
      have : Collinear ℝ ({P a, P b, P c} : Set ℂ) ↔ Collinear ℝ ({P x, P y, P z} : Set ℂ) := by
        have h : ({P a, P b, P c} : Set ℂ) = {P x, P y, P z} := by
          have := congrArg (fun U : Finset (ℕ × ℕ) => P '' (U : Set (ℕ × ℕ))) hxyz
          simpa [Set.image_insert_eq] using this
        rw [h]
      have nab : P a ≠ P b := fun h => hab (inj ha hb h)
      have nxy : P x ≠ P y := fun h => by
        have := inj mx my h
        subst this
        unfold Lt at hxy
        omega
      rw [collinear_iff_cr nab, collinear_iff_cr nxy] at this
      exact fun h => T.1 (this.1 h)
    · rw [hxyz, show ({x, y, z} : Finset (ℕ × ℕ)).image P = {P x, P y, P z} by
          simp [image_insert]]
      refine T.2.trans ?_
      have e : ({x, y, z} : Finset (ℕ × ℕ)).image Prod.fst = {x.1, y.1, z.1} := by
        simp [image_insert]
      rw [e]
      have h1 : x.1 ≤ y.1 := by
        unfold Lt at hxy
        omega
      have h2 : y.1 ≤ z.1 := by
        unfold Lt at hyz
        omega
      by_cases c1 : x.1 = y.1
      · by_cases c2 : y.1 = z.1
        · simp [c1, c2]
        · have c3 : y.1 ≠ z.1 := c2
          rw [ite_eq_right (by omega), ite_eq_left (Or.inl c1)]
          have : ({x.1, y.1, z.1} : Finset ℕ).card = 2 := by
            rw [c1, insert_eq_of_mem (mem_insert_self _ _), card_pair c3]
          rw [this]
          norm_num
      · by_cases c2 : y.1 = z.1
        · have : ({x.1, y.1, z.1} : Finset ℕ).card = 2 := by
            rw [← c2, pair_eq_singleton, card_pair c1]
          rw [this, ite_eq_right (by omega), ite_eq_left (Or.inr c2)]
          norm_num
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact Nat.zero_le _
  refine ⟨I.image P, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn inj, hI, card_product, card_range, card_range]
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
    exact (triple a ha' b hb' c hc' (fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl))
      (fun h => hbc (h ▸ rfl))).1
  · set cl : Finset (ℕ × ℕ) → ℕ := fun U => (U.image Prod.fst).card with hcl
    -- transport the triples to the indices
    have h1 : cnt (fun θ => θ < ε) (I.image P) =
        ∑ U ∈ I.powersetCard 3, w (fun θ => θ < ε) (U.image P) := by
      have img : (I.image P).powersetCard 3 = (I.powersetCard 3).image (fun U => U.image P) := by
        ext T
        simp only [mem_powersetCard, mem_image]
        constructor
        · rintro ⟨hT, h3⟩
          obtain ⟨U, hU, rfl⟩ := subset_image_iff.1 hT
          rw [card_image_of_injOn (inj.mono hU)] at h3
          exact ⟨U, ⟨by exact_mod_cast hU, h3⟩, rfl⟩
        · rintro ⟨U, ⟨hU, h3⟩, rfl⟩
          refine ⟨image_subset_image hU, ?_⟩
          rw [card_image_of_injOn (inj.mono (by exact_mod_cast hU)), h3]
      unfold cnt
      rw [img, sum_image]
      intro U hU V hV h
      have hU' := (mem_powersetCard.1 hU).1
      have hV' := (mem_powersetCard.1 hV).1
      have sub : ∀ U V : Finset (ℕ × ℕ), U ⊆ I → V ⊆ I → U.image P = V.image P → U ⊆ V := by
        intro U V hU hV h x hx
        have : P x ∈ V.image P := h ▸ mem_image_of_mem P hx
        obtain ⟨y, hy, e⟩ := mem_image.1 this
        rwa [← inj (hV hy) (hU hx) e]
      exact Subset.antisymm (sub U V hU' hV' h) (sub V U hV' hU' h.symm)
    have h2 : cnt (fun θ => θ < ε) (I.image P) ≤
        2 * ((I.powersetCard 3).filter (fun U => cl U = 1)).card +
          ((I.powersetCard 3).filter (fun U => cl U = 2)).card := by
      rw [h1, card_filter, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun U hU => ?_
      obtain ⟨hUI, h3⟩ := mem_powersetCard.1 hU
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
      refine ((triple a (hUI (by simp)) b (hUI (by simp)) c (hUI (by simp))
        hab hac hbc).2).trans (le_of_eq ?_)
      simp only [hcl, mul_ite, mul_one, mul_zero]
    set A : ℕ → Finset (ℕ × ℕ) := fun r => (range m).image (fun i => (r, i)) with hA
    have Acard : ∀ r, (A r).card = m := fun r => by
      rw [hA, card_image_of_injective _ (Prod.mk_right_injective r), card_range]
    have Asub : ∀ r < s, A r ⊆ I := by
      intro r hr x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact mem_product.2 ⟨mem_range.2 hr, hi⟩
    have memA : ∀ x ∈ I, x ∈ A x.1 := fun x hx =>
      mem_image.2 ⟨x.2, mem_range.2 (memI x hx).2, rfl⟩
    have one : ((I.powersetCard 3).filter (fun U => cl U = 1)).card ≤ s * m.choose 3 := by
      have : (I.powersetCard 3).filter (fun U => cl U = 1) ⊆
          (range s).biUnion (fun r => (A r).powersetCard 3) := by
        intro U hU
        obtain ⟨hU, h1⟩ := mem_filter.1 hU
        obtain ⟨hUI, h3⟩ := mem_powersetCard.1 hU
        obtain ⟨r, hr⟩ := card_eq_one.1 h1
        have hmem : ∀ x ∈ U, x.1 = r := fun x hx => by
          have : x.1 ∈ U.image Prod.fst := mem_image_of_mem _ hx
          rwa [hr, mem_singleton] at this
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < U.card by omega)
        refine mem_biUnion.2 ⟨r, mem_range.2 (hmem x hx ▸ (memI x (hUI hx)).1),
          mem_powersetCard.2 ⟨fun y hy => ?_, h3⟩⟩
        exact hmem y hy ▸ memA y (hUI hy)
      refine (card_le_card this).trans (card_biUnion_le.trans (le_of_eq ?_))
      simp [card_powersetCard, Acard]
    have two : ((I.powersetCard 3).filter (fun U => cl U = 2)).card ≤
        s * (m.choose 2 * ((s - 1) * m)) := by
      have : (I.powersetCard 3).filter (fun U => cl U = 2) ⊆
          (range s).biUnion (fun r => (((A r).powersetCard 2) ×ˢ (I \ A r)).image
            (fun z => insert z.2 z.1)) := by
        intro U hU
        obtain ⟨hU, h2⟩ := mem_filter.1 hU
        obtain ⟨hUI, h3⟩ := mem_powersetCard.1 hU
        -- some cluster contains exactly two of the three points
        have : ∃ r < s, (U.filter (fun x => x.1 = r)).card = 2 := by
          obtain ⟨r, t, hrt, he⟩ := card_eq_two.1 h2
          have hmem : ∀ x ∈ U, x.1 = r ∨ x.1 = t := fun x hx => by
            have : x.1 ∈ U.image Prod.fst := mem_image_of_mem _ hx
            rwa [he, mem_insert, mem_singleton] at this
          have pos : ∀ q ∈ ({r, t} : Finset ℕ), q < s ∧ 0 < (U.filter (fun x => x.1 = q)).card := by
            intro q hq
            rw [← he] at hq
            obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
            exact ⟨(memI x (hUI hx)).1, card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩⟩
          have hsum := card_filter_add_card_filter_not (s := U) (fun x => x.1 = r)
          have hn : U.filter (fun x => ¬ x.1 = r) = U.filter (fun x => x.1 = t) := by
            refine filter_congr fun x hx => ?_
            constructor
            · intro h
              exact (hmem x hx).resolve_left h
            · intro h h'
              exact hrt (h'.symm.trans h)
          rw [hn, h3] at hsum
          have a := pos r (mem_insert_self _ _)
          have b := pos t (mem_insert_of_mem (mem_singleton_self _))
          rcases Nat.lt_or_ge (U.filter (fun x => x.1 = r)).card 2 with c | c
          · exact ⟨t, b.1, by omega⟩
          · exact ⟨r, a.1, by omega⟩
        obtain ⟨r, hr, h2'⟩ := this
        have hsum := card_filter_add_card_filter_not (s := U) (fun x => x.1 = r)
        have h1' : (U.filter (fun x => ¬ x.1 = r)).card = 1 := by omega
        obtain ⟨q, hq⟩ := card_eq_one.1 h1'
        have hqm : q ∈ U.filter (fun x => ¬ x.1 = r) := hq ▸ mem_singleton_self _
        rw [mem_filter] at hqm
        refine mem_biUnion.2 ⟨r, mem_range.2 hr, mem_image.2
          ⟨(U.filter (fun x => x.1 = r), q), mem_product.2 ⟨mem_powersetCard.2 ⟨?_, h2'⟩,
            mem_sdiff.2 ⟨hUI hqm.1, ?_⟩⟩, ?_⟩⟩
        · intro t ht
          have ht' := mem_filter.1 ht
          exact ht'.2 ▸ memA t (hUI ht'.1)
        · intro h
          obtain ⟨i, _, rfl⟩ := mem_image.1 h
          exact hqm.2 rfl
        · change insert q (U.filter (fun x => x.1 = r)) = U
          rw [insert_eq, ← hq, union_comm, filter_union_filter_not_eq]
      refine (card_le_card this).trans (card_biUnion_le.trans ?_)
      have : ∀ r ∈ range s, ((((A r).powersetCard 2) ×ˢ (I \ A r)).image
          (fun z => insert z.2 z.1)).card ≤ m.choose 2 * ((s - 1) * m) := by
        intro r hr
        refine card_image_le.trans (le_of_eq ?_)
        rw [card_product, card_powersetCard, card_sdiff_of_subset (Asub r (mem_range.1 hr)),
          Acard, hI, card_product, card_range, card_range, Nat.sub_mul, one_mul]
      refine (sum_le_sum this).trans (le_of_eq ?_)
      simp
    exact h2.trans (Nat.add_le_add (Nat.mul_le_mul_left _ one) two)

/-- `G(ε) ≤ 1/s - 1/(3 s²)` whenever `ε < π/s` and `s ≥ 2`. -/
theorem G_upper_of_lt {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεs : ε < π / s) :
    G ε ≤ 1 / s - 1 / (3 * (s : ℝ) ^ 2) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlim : Tendsto (fun m : ℕ => (1 / (s : ℝ) - 1 / (3 * (s : ℝ) ^ 2)) *
      (((m : ℝ) - 1) / ((m : ℝ) - 1 / s) *
        (((m : ℝ) - 4 / (3 * s - 1)) / ((m : ℝ) - 2 / s)))) atTop
      (𝓝 ((1 / (s : ℝ) - 1 / (3 * (s : ℝ) ^ 2)) * (1 * 1))) :=
    ((tendsto_natDiv 1 (1 / s)).mul (tendsto_natDiv (4 / (3 * s - 1)) (2 / s))).const_mul _
  rw [mul_one, mul_one] at hlim
  refine tendsto_of_frac_le (q := s) (by omega) hlim ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  obtain ⟨Q, h1, h2, h3⟩ := circle_construction (m := m) hs hε hεs
  have h4 : frac (fun θ => θ < ε) (s * m) ≤
      ((2 * (s * m.choose 3) + s * (m.choose 2 * ((s - 1) * m)) : ℕ) : ℝ) /
        (3 * ((s * m).choose 3 : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (minCount_le h1 h2).trans h3
  refine h4.trans (le_of_eq ?_)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsm : (m : ℝ) * 2 ≤ s * m := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hs' (by positivity)
  have a : (s : ℝ) * m - 1 ≠ 0 := by
    have : (0 : ℝ) < s * m - 1 := by linarith
    exact this.ne'
  have b : (s : ℝ) * m - 2 ≠ 0 := by
    have : (0 : ℝ) < s * m - 2 := by linarith
    exact this.ne'
  have c : (3 : ℝ) * s - 1 ≠ 0 := by
    have : (0 : ℝ) < 3 * s - 1 := by linarith
    exact this.ne'
  have m0 : (m : ℝ) ≠ 0 := by positivity
  have s0 : (s : ℝ) ≠ 0 := by positivity
  have e1 : (m : ℝ) - 1 / s = (s * m - 1) / s := by field_simp
  have e2 : (m : ℝ) - 2 / s = (s * m - 2) / s := by field_simp
  have e3 : (m : ℝ) - 4 / (3 * s - 1) = ((3 * s - 1) * m - 4) / (3 * s - 1) := by
    rw [eq_div_iff c, sub_mul, div_mul_cancel₀ _ c]; ring
  rw [e1, e2, e3]
  push_cast [show 1 ≤ s by omega]
  have key : 1 / (s : ℝ) - 1 / (3 * (s : ℝ) ^ 2) = (3 * s - 1) / (3 * (s : ℝ) ^ 2) := by
    field_simp
  have cancel : ∀ x y z : ℝ, (3 * (s : ℝ) - 1) / (3 * (s : ℝ) ^ 2) *
      (x * (y / (3 * s - 1) / z)) = x * (y / z) / (3 * (s : ℝ) ^ 2) := by
    intro x y z
    rw [div_div, mul_comm (3 * (s : ℝ) - 1) z, ← div_div]
    field_simp
  rw [key, cancel]
  rw [Nat.cast_choose_two, choose_three_cast, choose_three_cast]
  push_cast
  field_simp
  ring

end ConwayCroftAngles
