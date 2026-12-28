import Conjectures.FullStarMatching.Affine

/-!
# Exact values from affine planes

Formula (10): the exact extremal number for `s = r ^ 2` and `s = r ^ 2 - 1` centers and large `m`,
when there is an affine plane of order `r = q - 1`.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {r s q : ℕ}

/-! ### Constructions -/

/-- Words at the noncenters, all allowed doubles, and all noncollinear triples of centers. -/
noncomputable def lineSys {m : ℕ} (b : Fin s → Fin s → Fin q) (v : Fin m → Word s q) :
    Sys (Fin s) (Fin m) where
  G a :=
    { Adj := fun x y => v x a ≠ v y a
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  D x := wordGraph b (v x)
  C := noncol b
  hC := noncol_triple b

theorem lineSys_linkA {m : ℕ} {b : Fin s → Fin s → Fin q} (hb : IsLines b) (v : Fin m → Word s q)
    (a : Fin s) : ((lineSys b v).linkA a).CliqueFree (q + 1) := by
  refine ofLabel_cliqueFree _ (Sum.elim (fun c => b a c) (fun y => v y a)) ?_
  rintro (c | x) (d | y) h
  · exact ((mem_noncol hb a c d).1 (((lineSys b v).linkA_inl a c d).1 h)).2.2
  · have h' : (wordGraph b (v y)).Adj a c := h
    exact h'.2.1.symm
  · have h' : (wordGraph b (v x)).Adj a d := h
    exact h'.2.1
  · exact h

/-- The value of the construction in terms of its part sizes. -/
theorem lineSys_val (hq : 1 ≤ q) {k h : ℕ} (hh : h < q) (b : Fin s → Fin s → Fin q)
    (v : Fin (q * k + h) → Word s q) : ((lineSys b v).val : ℝ) =
      s * SimpleGraph.turanNumber (q * k + h) q -
        (∑ a, ∑ j, ((sz (fun x => v x a) j : ℝ) - k) * (sz (fun x => v x a) j - k - 1)) / 2 +
        ∑ x, (ne (wordGraph b (v x)) : ℝ) + (noncol b).card := by
  have hG : ∀ a, (ne ((lineSys b v).G a) : ℝ) = SimpleGraph.turanNumber (q * k + h) q -
      (∑ j, ((sz (fun x => v x a) j : ℝ) - k) * (sz (fun x => v x a) j - k - 1)) / 2 := by
    intro a
    have h1 := defect_eq hq ((lineSys b v).G a) (fun x => v x a) (fun _ _ h => h)
    have h2 : ∀ x, miss ((lineSys b v).G a) (fun x => v x a) x = 0 := by
      intro x
      rw [miss, card_eq_zero, filter_eq_empty_iff]
      exact fun y _ hy => hy.2 hy.1
    simp only [h2, Nat.cast_zero, sum_const_zero, zero_div, zero_add, dev, Fintype.card_fin] at h1
    have h3 := link_deficit hq hh (fun j => (sz (fun x => v x a) j : ℝ)) (by
      have := sum_sz (fun x => v x a)
      rw [Fintype.card_fin] at this; exact_mod_cast this)
    rw [← h3]; linarith
  rw [Sys.val]; push_cast
  rw [sum_congr rfl fun a _ => hG a, sum_sub_distrib, ← sum_div]
  simp [lineSys]

/-! ### Numerical identities -/

theorem cast_choose_three (n : ℕ) : ((n.choose 3 : ℕ) : ℝ) = n * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ' n 2]; push_cast; rw [ih, Nat.cast_choose_two]; ring

/-- The linear coefficient `U`. -/
noncomputable def planeSlope (r s : ℕ) : ℝ := r / (r + 1) * (s.choose 2 : ℕ)

theorem planeSlope_eq (r s : ℕ) : planeSlope r s = lam (r + 1) * (s.choose 2 : ℕ) := by
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [planeSlope, lam]; push_cast; field_simp; ring

/-- The number of noncollinear triples of an affine plane of order `r`. -/
noncomputable def planeTriples (r : ℕ) : ℝ :=
  ((r ^ 2).choose 3 : ℕ) - (r + 1) * r * (r.choose 3 : ℕ)

/-- The number of noncollinear triples of an affine plane of order `r` without one point. -/
noncomputable def puncturedTriples (r : ℕ) : ℝ :=
  ((r ^ 2 - 1).choose 3 : ℕ) - (r + 1) * ((r - 1) * (r.choose 3 : ℕ) + ((r - 1).choose 3 : ℕ))

theorem card_noncol_full (hr : 2 ≤ r) {b : Fin (r ^ 2) → Fin (r ^ 2) → Fin (r + 1)}
    (hb : IsLines b) (hd : ∀ a j, ldeg b a j = r - 1) : ((noncol b).card : ℝ) = planeTriples r := by
  have h := six_mul_noncol hb
  simp only [hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [planeTriples, cast_choose_three, cast_choose_three]
  have h1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [h1] at h
  push_cast at h ⊢
  linarith

theorem card_noncol_punctured (hr : 2 ≤ r) {b : Fin (r ^ 2 - 1) → Fin (r ^ 2 - 1) → Fin (r + 1)}
    {σ : Fin (r ^ 2 - 1) → Fin (r + 1)} (hb : IsLines b)
    (hd : ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1) :
    ((noncol b).card : ℝ) = puncturedTriples r := by
  have h := six_mul_noncol hb
  have h1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h2 : ∀ a j, (ldeg b a j : ℝ) = r - 1 - if j = σ a then 1 else 0 := by
    intro a j
    rw [← h1, ← hd a j]; push_cast; ring
  have h3 : ∀ a, ∑ j, (ldeg b a j : ℝ) ^ 2 = r * (r - 1) ^ 2 + (r - 2) ^ 2 := by
    intro a
    have : ∀ j, (ldeg b a j : ℝ) ^ 2 = (r - 1) ^ 2 - if j = σ a then (2 * r - 3 : ℝ) else 0 := by
      intro j; rw [h2]; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    simp; ring
  simp only [h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h4 : ((r ^ 2 - 1 : ℕ) : ℝ) = r ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; simp
  rw [puncturedTriples, cast_choose_three, cast_choose_three, cast_choose_three, h1, h4]
  rw [h4] at h
  linarith

/-! ### The full plane -/

theorem ne_wordGraph_full (hr : 2 ≤ r) {b : Fin (r ^ 2) → Fin (r ^ 2) → Fin (r + 1)}
    (hd : ∀ a j, ldeg b a j = r - 1) (v : Word (r ^ 2) (r + 1)) :
    (ne (wordGraph b v) : ℝ) + oneSided b v / 2 = planeSlope r (r ^ 2) := by
  have h := two_mul_ne_wordGraph b v
  have h1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h1] at h
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have h2 : planeSlope r (r ^ 2) = ((r : ℝ) ^ 2 * (r ^ 2 - 1) - r ^ 2 * (r - 1)) / 2 := by
    rw [planeSlope, Nat.cast_choose_two]; push_cast; field_simp; ring
  rw [h2]; push_cast at h; linarith

theorem int_mul_pred_nonneg (n : ℤ) : (0 : ℝ) ≤ (n : ℝ) * (n - 1) := by
  have : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  exact_mod_cast this

theorem mg_int {m : ℕ} (c : Fin s → Fin m → Fin q) (x : Fin m → ℕ) (a : Fin s) (j : Fin q) :
    ∃ n : ℤ, mg c x a j = n :=
  ⟨∑ i, if c a i = j then (x i : ℤ) else 0, by rw [mg]; push_cast; rfl⟩

theorem deficit_nonneg {m : ℕ} (c : Fin s → Fin m → Fin q) (x : Fin m → ℕ) (k : ℕ) (a : Fin s)
    (j : Fin q) : 0 ≤ (mg c x a j - k) * (mg c x a j - k - 1) := by
  obtain ⟨n, hn⟩ := mg_int c x a j
  have := int_mul_pred_nonneg (n - k)
  rw [hn]; push_cast at this; exact this

/-- `exists_upper` with the integral form of the deficit. -/
theorem exists_upper' (hs : 1 ≤ s) (hq : 2 ≤ q) {k h : ℕ} (hh : h < q)
    (hm : threshold s q < q * k + h) (hρ : rho s q = lam q * (s.choose 2 : ℕ))
    (ht : (SimpleGraph.turanNumber s (q - 1) : ℝ) = lam q * (s.choose 2 : ℕ)) :
    ∃ (b : Fin s → Fin s → Fin q) (c : Fin s → Fin (q * k + h) → Fin q)
      (x : Fin (q * k + h) → ℕ), IsLines b ∧
      (∀ a j, ∃ j' < q - 1, ldeg b a j + 1 = s / (q - 1) + if j' < s % (q - 1) then 1 else 0) ∧
      ∑ i, x i = q * k + h ∧ (E s q (q * k + h) : ℝ) ≤
        s * SimpleGraph.turanNumber (q * k + h) q -
        (∑ a, ∑ j, (mg c x a j - k) * (mg c x a j - k - 1)) / 2 +
        ∑ i, (x i : ℝ) * ne (wordGraph b fun a => c a i) + (noncol b).card := by
  obtain ⟨b, c, x, h1, h2, h3, h4⟩ := exists_upper hs hq hm hρ ht
  refine ⟨b, c, x, h1, h2, h3, h4.trans (le_of_eq ?_)⟩
  have h5 : ∀ a, _ := fun a => link_deficit (by omega) hh (fun j => mg c x a j)
    (by rw [sum_mg, mass_cast, h3])
  have h6 := sum_congr rfl fun a (_ : a ∈ (univ : Finset (Fin s))) => h5 a
  simp only [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h6
  linarith

theorem card_mod_eq {h : ℕ} (hh : h < q) (k : ℕ) (j : Fin q) :
    (univ.filter fun x : Fin (q * k + h) => x.val % q = j).card = k + if j.val < h then 1 else 0 := by
  have h4 := card_mod (q * k + h) q j j.2
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hh, Nat.mul_add_mod, Nat.mod_eq_of_lt hh,
    add_zero] at h4
  exact h4

/-- The graphs of the constant words. -/
theorem const_cliqueFree {P : Type*} [Fintype P] (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2)
    {b : P → P → Fin (r + 1)} (hb : IsDirections r b) (f : Fin s → P) (hf : Function.Injective f)
    (j : Fin (r + 1)) : (wordGraph (fun a c => b (f a) (f c)) fun _ => j).CliqueFree (r + 1) := by
  refine SimpleGraph.CliqueFree.anti (H := dirGraph b hb.symm f j) ?_
    (dirGraph_cliqueFree hr hP hb f j)
  intro a c h
  exact ⟨fun e => h.1 (hf e), fun e => h.2.1 e.symm⟩

/-- Formula (10) for `s = r ^ 2`. -/
theorem E_full (hr : 2 ≤ r) (hp : PlaneExists r) {k h : ℕ} (hh : h < r + 1)
    (hm : threshold (r ^ 2) (r + 1) < (r + 1) * k + h) :
    (E (r ^ 2) (r + 1) ((r + 1) * k + h) : ℝ) =
      (r ^ 2 : ℕ) * SimpleGraph.turanNumber ((r + 1) * k + h) (r + 1) +
        planeSlope r (r ^ 2) * ((r + 1) * k + h : ℕ) + planeTriples r := by
  have hs : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  apply le_antisymm
  · obtain ⟨b, c, x, h1, h2, h3, h4⟩ := exists_upper' hs (by omega) hh hm
      (rho_of_plane hr hp hs le_rfl) (turan_full hr)
    have hd := sizes_full hr h2
    rw [card_noncol_full hr h1 hd] at h4
    have h5 : (0 : ℝ) ≤ ∑ a, ∑ j, (mg c x a j - k) * (mg c x a j - k - 1) :=
      sum_nonneg fun a _ => sum_nonneg fun j _ => deficit_nonneg c x k a j
    have h6 : ∑ i, (x i : ℝ) * ne (wordGraph b fun a => c a i) ≤
        planeSlope r (r ^ 2) * ((r + 1) * k + h : ℕ) := by
      have h7 : ((((r + 1) * k + h : ℕ)) : ℝ) = ∑ i, (x i : ℝ) := by
        rw [← Nat.cast_sum]; exact congrArg Nat.cast h3.symm
      rw [h7, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have k1 := ne_wordGraph_full hr hd fun a => c a i
      have k2 : (0 : ℝ) ≤ oneSided b fun a => c a i := Nat.cast_nonneg _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  · obtain ⟨L, hL⟩ := hp
    obtain ⟨b, hb⟩ := hL.exists_directions hr
    let v : Fin ((r + 1) * k + h) → Word (r ^ 2) (r + 1) := fun x _ =>
      ⟨x.val % (r + 1), Nat.mod_lt _ (by omega)⟩
    have hfree : (lineSys b v).Free (r + 1) := by
      refine ⟨lineSys_linkA hb.lines v, fun x => linkB_free _ x ?_⟩
      exact const_cliqueFree hr (by simp) hb id Function.injective_id _
    have h1 := (lineSys b v).val_le_E' (by omega) hfree (Fintype.card_fin _) (Fintype.card_fin _)
    have h2 : ((lineSys b v).val : ℝ) ≤ E (r ^ 2) (r + 1) ((r + 1) * k + h) := by exact_mod_cast h1
    refine le_trans (le_of_eq ?_) h2
    rw [lineSys_val (by omega) hh, card_noncol_full hr hb.lines hb.size]
    have h3 : ∀ a j, ((sz (fun x => v x a) j : ℝ) - k) * (sz (fun x => v x a) j - k - 1) = 0 := by
      intro a j
      have h5 : sz (fun x => v x a) j = k + if j.val < h then 1 else 0 := by
        rw [← card_mod_eq hh k j, sz]
        congr 1
      rw [h5]; split_ifs <;> simp
    have h4 : ∀ x, (ne (wordGraph b (v x)) : ℝ) = planeSlope r (r ^ 2) := by
      intro x
      have k1 := ne_wordGraph_full hr hb.size (v x)
      have k2 : oneSided b (v x) = 0 := by
        rw [oneSided, card_eq_zero, filter_eq_empty_iff]
        rintro ⟨a, d⟩ - ⟨-, e1, e2⟩
        exact e1 (e2.trans (hb.symm d a))
      rw [k2] at k1; simpa using k1
    simp only [h3, h4, sum_const_zero, zero_div, sub_zero, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring

/-! ### The punctured plane -/

theorem ne_wordGraph_punctured (hr : 2 ≤ r)
    {b : Fin (r ^ 2 - 1) → Fin (r ^ 2 - 1) → Fin (r + 1)} {σ : Fin (r ^ 2 - 1) → Fin (r + 1)}
    (hd : ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1) (v : Word (r ^ 2 - 1) (r + 1)) :
    (2 * ne (wordGraph b v) : ℝ) = 2 * planeSlope r (r ^ 2 - 1) - (r - 1) +
      (univ.filter fun a => v a = σ a).card - oneSided b v := by
  have h := two_mul_ne_wordGraph b v
  have h1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h4 : ((r ^ 2 - 1 : ℕ) : ℝ) = r ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; simp
  have h2 : ∑ a, (ldeg b a (v a) : ℝ) = ((r : ℝ) ^ 2 - 1) * (r - 1) -
      (univ.filter fun a => v a = σ a).card := by
    have : ∀ a, (ldeg b a (v a) : ℝ) = r - 1 - if v a = σ a then 1 else 0 := by
      intro a; rw [← h1, ← hd a (v a)]; push_cast; ring
    simp only [this, sum_sub_distrib, card_filter]
    push_cast
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h4]
    ring
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have h3 : 2 * planeSlope r (r ^ 2 - 1) =
      (r ^ 2 - 1) * (r ^ 2 - 2) - (r ^ 2 - 1) * (r - 1) + ((r : ℝ) - 1) := by
    rw [planeSlope, Nat.cast_choose_two, h4]; field_simp; ring
  rw [h2, h4] at h
  rw [h3]; linarith

/-- The additional term of (10) for the punctured plane. -/
noncomputable def extra (r h : ℕ) : ℝ :=
  if 1 ≤ h then ((r : ℝ) - 1) / 2 * max 0 ((r : ℝ) + 2 - 2 * h) else 0

/-- The arithmetic at the end of the upper bound in (10). -/
theorem punctured_arith (hr : 2 ≤ r) {k h : ℕ} (hh : h < r + 1) {A : Type*} [Fintype A]
    (hA : (Fintype.card A : ℤ) = (r - 1) * (r + 1)) (z : A → ℤ) (K Pw Z D : ℤ) (hK : K = ∑ a, z a)
    (hZ : 0 ≤ Z) (hP : |K - (r - 1) * ((r + 1) * k + h) - (r - 1) * r * Z| ≤ Pw)
    (hD : ∑ a, (z a - k) * (z a - k - 1) ≤ D) (hD0 : h = 0 → ∑ a, (z a - k) ≤ D) :
    ((K - (r - 1) * ((r + 1) * k + h) - Pw - D : ℤ) : ℝ) ≤ 2 * extra r h := by
  have hP0 : 0 ≤ Pw := (abs_nonneg _).trans hP
  by_cases h1 : 1 ≤ h
  swap
  · have h0 : h = 0 := by omega
    subst h0
    rw [extra, ite_eq_right h1]
    have h2 := hD0 rfl
    rw [sum_sub_distrib, ← hK, sum_const, card_univ, nsmul_eq_mul, hA] at h2
    have : K - (r - 1) * ((r + 1) * k + (0 : ℕ)) - Pw - D ≤ 0 := by push_cast; linarith
    rw [mul_zero]; exact_mod_cast this
  · -- complete the square
    have h2 : ∑ a, (z a - k) * (z a - k - 1) = ∑ a, (z a - k - 1) ^ 2 + (K - (r - 1) * (r + 1) * (k + 1)) := by
      have e1 : ∀ a, (z a - k) * (z a - k - 1) = (z a - k - 1) ^ 2 + (z a - (k + 1)) := by
        intro a; ring
      simp only [e1, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hA, hK]
      ring
    have h3 : |K - (r - 1) * (r + 1) * (k + 1)| ≤ ∑ a, (z a - k - 1) ^ 2 := by
      have e1 : K - (r - 1) * (r + 1) * (k + 1) = ∑ a, (z a - k - 1) := by
        simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hA, hK]; ring
      rw [e1]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [← sq_abs]
      have := abs_nonneg (z a - k - 1)
      rcases eq_or_lt_of_le this with h | h
      · rw [← h]; norm_num
      · nlinarith
    have h4 : |(r - 1) * (r * Z - (r + 1 - h))| ≤ Pw + ∑ a, (z a - k - 1) ^ 2 := by
      have e1 : ((r : ℤ) - 1) * (r * Z - (r + 1 - h)) = (K - (r - 1) * (r + 1) * (k + 1)) -
          (K - (r - 1) * ((r + 1) * k + h) - (r - 1) * r * Z) := by ring
      rw [e1]
      exact (abs_sub _ _).trans (by linarith)
    have hr1 : (0 : ℤ) < r - 1 := by omega
    rw [abs_mul, abs_of_pos hr1] at h4
    have h5 : K - (r - 1) * ((r + 1) * k + h) - Pw - D ≤
        (r - 1) * ((r + 1 - h) - |r * Z - (r + 1 - h)|) := by
      have e2 : (((r : ℤ) - 1) * ((r + 1 - h) - |r * Z - (r + 1 - h)|)) =
        (r - 1) * (r + 1 - h) - (r - 1) * |r * Z - (r + 1 - h)| := by ring
      rw [e2]; linarith
    have h6 : (r + 1 - h : ℤ) - |r * Z - (r + 1 - h)| ≤ max 0 ((r : ℤ) + 2 - 2 * h) := by
      rcases Int.lt_or_le Z 1 with hz | hz
      · have : Z = 0 := by omega
        subst this
        have h7 : (0 : ℤ) ≤ r + 1 - h := by omega
        rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg h7, sub_self]; exact le_max_left _ _
      · have h8 := le_abs_self (r * Z - (r + 1 - h) : ℤ)
        rcases Int.lt_or_le Z 2 with hz2 | hz2
        · have : Z = 1 := by omega
          subst this
          refine le_trans ?_ (le_max_right _ _); linarith
        · have h9 : (r : ℤ) * 2 ≤ r * Z := mul_le_mul_of_nonneg_left hz2 (by omega)
          refine le_trans ?_ (le_max_left _ _)
          have : (1 : ℤ) ≤ h := by exact_mod_cast h1
          linarith
    have h7 := h5.trans (mul_le_mul_of_nonneg_left h6 hr1.le)
    rw [extra, ite_eq_left h1]
    have h8 : ((K - (r - 1) * ((r + 1) * k + h) - Pw - D : ℤ) : ℝ) ≤
        (((r - 1) * max 0 ((r : ℤ) + 2 - 2 * h) : ℤ) : ℝ) := by exact_mod_cast h7
    refine h8.trans (le_of_eq ?_)
    push_cast; ring

/-- The upper bound in (10) for `s = r ^ 2 - 1`. -/
theorem E_punctured_le (hr : 2 ≤ r) (hp : PlaneExists r) {k h : ℕ} (hh : h < r + 1)
    (hm : threshold (r ^ 2 - 1) (r + 1) < (r + 1) * k + h) :
    (E (r ^ 2 - 1) (r + 1) ((r + 1) * k + h) : ℝ) ≤
      (r ^ 2 - 1 : ℕ) * SimpleGraph.turanNumber ((r + 1) * k + h) (r + 1) +
        planeSlope r (r ^ 2 - 1) * ((r + 1) * k + h : ℕ) + puncturedTriples r + extra r h := by
  obtain ⟨hs, hs1⟩ := one_le_punctured hr
  obtain ⟨b, c, x, h1, h2, h3, h4⟩ := exists_upper' hs (by omega) hh hm
    (rho_of_plane hr hp hs (by omega)) (turan_punctured hr)
  obtain ⟨σ, hd⟩ := sizes_punctured hr h2
  rw [card_noncol_punctured hr h1 hd] at h4
  let κ : Fin ((r + 1) * k + h) → ℕ := fun i => (univ.filter fun a => c a i = σ a).card
  let π : Fin ((r + 1) * k + h) → ℕ := fun i => oneSided b fun a => c a i
  -- replace the number of short choices by one of two constants
  have hch : ∀ i, ∃ e : ℤ, 0 ≤ e ∧ |(κ i : ℤ) - (r - 1) - (r - 1) * r * e| ≤ π i := by
    intro i
    have h7 : ((r - 1 : ℕ) : ℤ) = r - 1 := by omega
    have h8 : ((r ^ 2 - 1 : ℕ) : ℤ) = r ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; simp
    rcases short_choices hr hs1 h1 hd (fun a => c a i) with h | h
    · exact ⟨0, le_rfl, by rw [h7] at h; simpa using h⟩
    · refine ⟨1, by norm_num, ?_⟩
      rw [h8] at h
      have : (κ i : ℤ) - (r - 1) - (r - 1) * r * 1 = κ i - (r ^ 2 - 1) := by ring
      rw [this]; exact h
  choose e he0 he using hch
  let z : Fin (r ^ 2 - 1) → Fin (r + 1) → ℤ := fun a j => ∑ i, if c a i = j then (x i : ℤ) else 0
  have hz : ∀ a j, mg c x a j = z a j := by
    intro a j; rw [mg]; simp only [z]; push_cast; rfl
  have hx : (∑ i, (x i : ℤ)) = (r + 1) * k + h := by exact_mod_cast h3
  have hzs : ∀ a, ∑ j, z a j = (r + 1) * k + h := by
    intro a
    rw [← hx]; simp only [z]; rw [sum_comm]; simp
  have hK : ∑ i, (x i : ℤ) * κ i = ∑ a, z a (σ a) := by
    simp only [z, κ, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    push_cast; rw [mul_sum]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  have hterm : ∀ a j, 0 ≤ (z a j - k) * (z a j - k - 1) := by
    intro a j
    have := int_mul_pred_nonneg (z a j - k)
    exact_mod_cast this
  have key := punctured_arith hr hh (A := Fin (r ^ 2 - 1)) (k := k) (by
      rw [Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring)
    (fun a => z a (σ a)) (∑ i, (x i : ℤ) * κ i) (∑ i, (x i : ℤ) * π i) (∑ i, (x i : ℤ) * e i)
    (∑ a, ∑ j, (z a j - k) * (z a j - k - 1)) hK
    (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (he0 i)) (by
      have e1 : ∑ i, (x i : ℤ) * κ i - (r - 1) * ((r + 1) * k + h) - (r - 1) * r *
          ∑ i, (x i : ℤ) * e i = ∑ i, (x i : ℤ) * ((κ i : ℤ) - (r - 1) - (r - 1) * r * e i) := by
        rw [← hx, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [e1]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (x i))]
      exact mul_le_mul_of_nonneg_left (he i) (Nat.cast_nonneg _)) (by
      refine sum_le_sum fun a _ => ?_
      exact single_le_sum (f := fun j => (z a j - k) * (z a j - k - 1)) (fun j _ => hterm a j)
        (mem_univ (σ a))) (by
      intro h0
      refine sum_le_sum fun a _ => ?_
      have e1 : ∑ j, (z a j - k) = 0 := by
        rw [sum_sub_distrib, hzs, h0]; simp
      have e2 : ∑ j, (z a j - k) * (z a j - k - 1) = ∑ j, (z a j - k) ^ 2 := by
        have : ∀ j, (z a j - k) * (z a j - k - 1) = (z a j - k) ^ 2 - (z a j - k) := by
          intro j; ring
        simp only [this]
        rw [sum_sub_distrib, e1, sub_zero]
      rw [e2]
      refine le_trans ?_ (single_le_sum (f := fun j => (z a j - k) ^ 2) (fun j _ => sq_nonneg _)
        (mem_univ (σ a)))
      exact Int.le_self_sq _)
  have h6 : 2 * ∑ i, (x i : ℝ) * ne (wordGraph b fun a => c a i) =
      2 * planeSlope r (r ^ 2 - 1) * ((r + 1) * k + h : ℕ) +
        ((∑ i, (x i : ℤ) * κ i - (r - 1) * ((r + 1) * k + h) - ∑ i, (x i : ℤ) * π i : ℤ) : ℝ) := by
    have h7 : ((((r + 1) * k + h : ℕ)) : ℝ) = ∑ i, (x i : ℝ) := by
      rw [← Nat.cast_sum]; exact congrArg Nat.cast h3.symm
    rw [← hx]; push_cast [h7]
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := ne_wordGraph_punctured hr hd fun a => c a i
    calc 2 * ((x i : ℝ) * ne (wordGraph b fun a => c a i)) =
        x i * (2 * ne (wordGraph b fun a => c a i)) := by ring
      _ = _ := by rw [this]; ring
  have h7 : ∑ a, ∑ j, (mg c x a j - k) * (mg c x a j - k - 1) =
      ((∑ a, ∑ j, (z a j - k) * (z a j - k - 1) : ℤ) : ℝ) := by
    push_cast; simp only [hz]
  rw [h7] at h4
  push_cast at key h6 h4 ⊢
  linarith

end FullStarMatching
