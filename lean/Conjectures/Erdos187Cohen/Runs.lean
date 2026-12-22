import Conjectures.Erdos187Cohen.Level

/-!
# Repetitions of a key along a progression

Within one box the lifted coordinates are affine in the index.  A key therefore occurs a bounded
number of times, or its visits form a bounded number of runs.
-/

namespace Erdos187Cohen

open Finset

theorem abs_sub_le_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg, ← abs_neg y]; exact abs_add_le _ _

/-- An integer which is a small real number vanishes. -/
theorem int_zero {x : ℝ} (n : ℤ) (h : x = n) (hx : |x| < 1) : x = 0 := by
  rw [h] at hx ⊢
  have : |n| < 1 := by exact_mod_cast hx
  rw [Int.abs_lt_one_iff.1 this]; simp

namespace Lv

variable {V : Lv}

/-- Two points have the same arc on circle `r`. -/
def Same (V : Lv) (r : ℕ) (n n' : ℤ) : Prop :=
  V.z r n % (2 * V.H : ℕ) = V.z r n' % (2 * V.H : ℕ)

theorem box_same {n n' : ℤ} (h : V.box n = V.box n') {r : ℕ} (hr : r ∈ Icc 1 V.D) :
    V.Same r n n' := by
  have := congrFun h r
  unfold box at this
  rwa [ite_eq_left hr, ite_eq_left hr] at this

/-- All lifted coordinates are close. -/
def Close (V : Lv) (n n' : ℤ) : Prop := ∀ r ∈ Icc 1 V.D, |V.w r n - V.w r n'| < 1 / (3 * V.q)

theorem w_affine (h : V.Ok) (a d : ℤ) {m : ℕ} (hm : m ≤ V.H) {r s t u : ℕ} (hs : s < m)
    (ht : t < m) (hu : u < m) (h1 : V.Same r (a + t * d) (a + s * d))
    (h2 : V.Same r (a + u * d) (a + s * d)) :
    ((t : ℝ) - s) * (V.w r (a + u * d) - V.w r (a + s * d)) =
      ((u : ℝ) - s) * (V.w r (a + t * d) - V.w r (a + s * d)) := by
  have hB : (V.B : ℝ) ≠ 0 := by have := h.B; positivity
  have hQ : (V.Q r : ℝ) ≠ 0 := by have := Q_pos h r; positivity
  have hH : (0 : ℝ) < V.H := by exact_mod_cast h.H
  have a1 := w_sub_lt h h1
  have a2 := w_sub_lt h h2
  have hm' : (m : ℝ) ≤ V.H := by exact_mod_cast hm
  have hs' : (s : ℝ) < m := by exact_mod_cast hs
  have ht' : (t : ℝ) < m := by exact_mod_cast ht
  have hu' : (u : ℝ) < m := by exact_mod_cast hu
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hu0 : (0 : ℝ) ≤ u := by positivity
  rw [← sub_eq_zero]
  apply int_zero (-(((t : ℤ) - s) * (V.wind r (a + u * d) - V.wind r (a + s * d)) -
    ((u : ℤ) - s) * (V.wind r (a + t * d) - V.wind r (a + s * d))))
  · unfold w
    push_cast
    field_simp
    ring
  · have b1 : |((t : ℝ) - s) * (V.w r (a + u * d) - V.w r (a + s * d))| ≤ m * (1 / (2 * V.H)) := by
      rw [abs_mul]
      gcongr
      rw [abs_le]; constructor <;> linarith
    have b2 : |((u : ℝ) - s) * (V.w r (a + t * d) - V.w r (a + s * d))| < m * (1 / (2 * V.H)) := by
      rw [abs_mul]
      have : |(u : ℝ) - s| ≤ m := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ m * |V.w r (a + t * d) - V.w r (a + s * d)| := by gcongr
        _ < _ := by
          apply mul_lt_mul_of_pos_left a1; linarith
    have b3 : (m : ℝ) * (1 / (2 * V.H)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc _ ≤ _ := abs_sub_le_add _ _
      _ < 1 := by linarith

/-- Without close pairs a key occurs at most twelve times. -/
theorem mult_le (h : V.Ok) (a d : ℤ) {m : ℕ} (hm : m ≤ V.H) (φ : (ℕ → ℤ) × ℤ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t < m ∧ V.key (a + t * d) = φ)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, s < t → ¬ V.Close (a + s * d) (a + t * d)) : T.card ≤ 12 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (show 13 ≤ T.card by omega)
  let u := T'.orderEmbOfFin hc
  have hu : ∀ i, u i ∈ T := fun i => hT' (T'.orderEmbOfFin_mem hc i)
  have hlt : ∀ i j, i < j → u i < u j := fun i j hij => u.strictMono hij
  have hsame : ∀ r ∈ Icc 1 V.D, ∀ i j, V.Same r (a + u i * d) (a + u j * d) := by
    intro r hr i j
    apply box_same _ hr
    have h1 := (hT _ (hu i)).2
    have h2 := (hT _ (hu j)).2
    exact congrArg Prod.fst (h1.trans h2.symm)
  have hq : (0 : ℝ) < V.q := by have := h.q; positivity
  let c : ℕ → ℝ := fun r => (V.w r (a + u 1 * d) - V.w r (a + u 0 * d)) / ((u 1 : ℝ) - u 0)
  have h01 : (0 : ℝ) < (u 1 : ℝ) - u 0 := by
    have := hlt 0 1 (by decide)
    rw [sub_pos]; exact_mod_cast this
  have hw : ∀ r ∈ Icc 1 V.D, ∀ i, V.w r (a + u i * d) =
      V.w r (a + u 0 * d) + ((u i : ℝ) - u 0) * c r := by
    intro r hr i
    have := w_affine h a d hm (hT _ (hu 0)).1 (hT _ (hu 1)).1 (hT _ (hu i)).1
      (hsame r hr 1 0) (hsame r hr i 0)
    simp only [c]
    field_simp
    linarith
  let α : ℝ := (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, c r ^ 2
  let β : ℝ := (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, 2 * (V.w r (a + u 0 * d) - u 0 * c r) * c r
  let γ : ℝ := (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, (V.w r (a + u 0 * d) - u 0 * c r) ^ 2
  have hform : ∀ i, (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, V.w r (a + u i * d) ^ 2 =
      α * (u i : ℝ) ^ 2 + β * (u i : ℝ) + γ := by
    intro i
    simp only [α, β, γ]
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add, sum_mul, sum_mul, ← sum_add_distrib,
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    rw [hw r hr i]; ring
  refine quad_sep (α := α) (β := β) (γ := γ) (f := (φ.2 : ℝ)) (by positivity)
    (fun i => (u i : ℝ)) (fun i j hij => by exact_mod_cast hlt i j hij) ?_ ?_
  · intro i
    have h1 := congrArg Prod.snd (hT _ (hu i)).2
    have h2 : V.nrm (a + u i * d) = φ.2 := h1
    unfold nrm at h2
    rw [Int.floor_eq_iff] at h2
    have h3 := abs_le.1 (norm_err h (a + u i * d))
    rw [hform i] at h3
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · intro i j hij
    have h1 := hsep _ (hu i) _ (hu j) (hlt i j hij)
    unfold Close at h1
    push Not at h1
    obtain ⟨r, hr, hr'⟩ := h1
    rw [hw r hr i, hw r hr j] at hr'
    have h2 : V.w r (a + u 0 * d) + ((u i : ℝ) - u 0) * c r -
        (V.w r (a + u 0 * d) + ((u j : ℝ) - u 0) * c r) = -(((u j : ℝ) - u i) * c r) := by ring
    rw [h2, abs_neg, div_le_iff₀ (by positivity)] at hr'
    have h3 : 1 / 9 ≤ (V.q : ℝ) ^ 2 * (((u j : ℝ) - u i) * c r) ^ 2 := by
      rw [← sq_abs (((u j : ℝ) - u i) * c r), ← mul_pow]
      have : (1 / 3 : ℝ) ≤ V.q * |((u j : ℝ) - u i) * c r| := by linarith
      calc (1 / 9 : ℝ) = (1 / 3) ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    calc (1 / 9 : ℝ) ≤ (V.q : ℝ) ^ 2 * (((u j : ℝ) - u i) * c r) ^ 2 := h3
      _ = (V.q : ℝ) ^ 2 * c r ^ 2 * ((u j : ℝ) - u i) ^ 2 := by ring
      _ ≤ _ := by
        simp only [α]
        gcongr
        exact single_le_sum (f := fun r => c r ^ 2) (fun r _ => sq_nonneg _) hr

theorem X_step (h : V.Ok) (r : ℕ) (n n' : ℤ) :
    ∃ l : ℤ, V.q * (V.w (r + 1) n - V.w (r + 1) n') - (V.w r n - V.w r n') = l := by
  refine ⟨-(V.q * (V.wind (r + 1) n - V.wind (r + 1) n') - (V.wind r n - V.wind r n')), ?_⟩
  have hB : (V.B : ℝ) ≠ 0 := by have := h.B; positivity
  have hQ : (V.Q r : ℝ) ≠ 0 := by have := Q_pos h r; positivity
  have hq : (V.q : ℝ) ≠ 0 := by have := h.q; positivity
  have hQ' : (V.Q (r + 1) : ℝ) = V.q * V.Q r := by unfold Q; push_cast; ring
  unfold w
  rw [hQ']
  push_cast
  field_simp
  ring

/-- For a close pair the coordinate differences are proportional to the grid steps. -/
theorem close_geom (h : V.Ok) {n n' : ℤ} (hc : V.Close n n') (i : ℕ) (hi : i < V.D) :
    V.w (V.D - i) n - V.w (V.D - i) n' = V.q ^ i * (V.w V.D n - V.w V.D n') := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ih := ih (by omega)
    obtain ⟨l, hl⟩ := X_step h (V.D - (i + 1)) n n'
    have e : V.D - (i + 1) + 1 = V.D - i := by omega
    rw [e] at hl
    have hq : (2 : ℝ) ≤ V.q := by exact_mod_cast h.q
    have c1 := hc (V.D - (i + 1)) (mem_Icc.2 ⟨by omega, by omega⟩)
    have c2 := hc (V.D - i) (mem_Icc.2 ⟨by omega, by omega⟩)
    have h0 := int_zero l hl (by
      calc _ ≤ _ := abs_sub_le_add _ _
        _ < 1 / 3 + 1 / 6 := by
          apply add_lt_add
          · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < V.q)]
            calc _ < (V.q : ℝ) * (1 / (3 * V.q)) := by
                  apply mul_lt_mul_of_pos_left c2; linarith
              _ = 1 / 3 := by field_simp
          · refine c1.trans_le ?_
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        _ < 1 := by norm_num)
    rw [pow_succ, mul_comm _ (V.q : ℝ), mul_assoc, ← ih]
    linarith

theorem close_top (h : V.Ok) {n n' : ℤ} (hc : V.Close n n') :
    |V.w V.D n - V.w V.D n'| < 1 / (3 * V.q ^ V.D) := by
  have hD := h.D
  have h1 := close_geom h hc (V.D - 1) (by omega)
  have e : V.D - (V.D - 1) = 1 := by omega
  rw [e] at h1
  have h2 := hc 1 (mem_Icc.2 ⟨le_rfl, hD⟩)
  have hq : (0 : ℝ) < V.q := by have := h.q; positivity
  rw [h1, abs_mul, abs_of_pos (by positivity), lt_div_iff₀ (by positivity)] at h2
  rw [lt_div_iff₀ (by positivity)]
  have e2 : (V.q : ℝ) ^ V.D = V.q ^ (V.D - 1) * V.q := by
    rw [← pow_succ]; congr 1; omega
  rw [e2]; linarith

/-- With a close pair in a box, every key has at most two runs in that box. -/
theorem no_alt (h : V.Ok) (a d : ℤ) {m : ℕ} (hm : m ≤ V.H) (p : Fin 5 → ℕ) (hp : StrictMono p)
    (hpm : ∀ i, p i < m) (hbox : ∀ i, V.box (a + p i * d) = V.box (a + p 0 * d)) {s t : ℕ}
    (hst : s < t) (ht : t < m) (hs : V.box (a + s * d) = V.box (a + p 0 * d))
    (ht' : V.box (a + t * d) = V.box (a + p 0 * d)) (hc : V.Close (a + t * d) (a + s * d))
    {f : ℤ} (h0 : V.nrm (a + p 0 * d) = f) (h1 : V.nrm (a + p 1 * d) ≠ f)
    (h2 : V.nrm (a + p 2 * d) = f) (h3 : V.nrm (a + p 3 * d) ≠ f)
    (h4 : V.nrm (a + p 4 * d) = f) : False := by
  have hq : (0 : ℝ) < V.q := by have := h.q; positivity
  have hB : (V.B : ℝ) ≠ 0 := by have := h.B; positivity
  have hD : V.D ∈ Icc 1 V.D := mem_Icc.2 ⟨h.D, le_rfl⟩
  have hts : (0 : ℝ) < (t : ℝ) - s := by rw [sub_pos]; exact_mod_cast hst
  set θ := V.w V.D (a + t * d) - V.w V.D (a + s * d) with hθ
  let c : ℝ := θ * V.Q V.D / ((t : ℝ) - s)
  let I : Fin 5 → ℝ := fun i =>
    c * ((p i : ℝ) - s) + V.del (a + s * d) - V.del (a + p i * d)
  have hsame : ∀ r ∈ Icc 1 V.D, ∀ i, V.Same r (a + p i * d) (a + s * d) := fun r hr i =>
    box_same ((hbox i).trans hs.symm) hr
  have hsamet : ∀ r ∈ Icc 1 V.D, V.Same r (a + t * d) (a + s * d) := fun r hr =>
    box_same (ht'.trans hs.symm) hr
  -- the coordinates
  have hy : ∀ r ∈ Icc 1 V.D, ∀ i, V.y r (a + p i * d) =
      V.y r (a + s * d) + I i / V.Q r := by
    intro r hr i
    have hr' := mem_Icc.1 hr
    have hQ : (V.Q r : ℝ) ≠ 0 := by have := Q_pos h r; positivity
    have g1 := w_affine h a d hm (hst.trans ht) ht (hpm i) (hsamet r hr) (hsame r hr i)
    have g2 := close_geom h hc (V.D - r) (by omega)
    have e : V.D - (V.D - r) = r := by omega
    rw [e, ← hθ] at g2
    rw [g2] at g1
    have hQQ : (V.Q V.D : ℝ) = V.q ^ (V.D - r) * V.Q r := by
      unfold Q; push_cast
      have : (V.q : ℝ) ^ V.D = V.q ^ (V.D - r) * V.q ^ r := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have g3 : V.w r (a + p i * d) = V.w r (a + s * d) +
        ((p i : ℝ) - s) * (V.q ^ (V.D - r) * θ) / ((t : ℝ) - s) := by
      field_simp; linarith
    rw [y_eq h, y_eq h, g3]
    simp only [I, c]
    rw [hQQ]
    field_simp
    ring
  -- integrality
  have hint : ∀ i, ∃ l : ℤ, I i = l := by
    intro i
    have g := hy V.D hD i
    have hQ : (V.Q V.D : ℝ) ≠ 0 := by have := Q_pos h V.D; positivity
    refine ⟨(a + p i * d) / (V.B : ℤ) - (a + s * d) / (V.B : ℤ) -
      V.Q V.D * (V.wind V.D (a + p i * d) - V.wind V.D (a + s * d)), ?_⟩
    have g' : I i = V.Q V.D * (V.y V.D (a + p i * d) - V.y V.D (a + s * d)) := by
      rw [g]; field_simp; ring
    rw [g']; unfold y; push_cast; field_simp; ring
  have hmono : Monotone I ∨ Antitone I := by
    have hstep : ∀ i j, i ≤ j → I j - I i = c * ((p j : ℝ) - p i) +
        (V.del (a + p i * d) - V.del (a + p j * d)) := by
      intro i j _; simp only [I]; ring
    have hpp : ∀ i j, i ≤ j → (0 : ℝ) ≤ (p j : ℝ) - p i := by
      intro i j hij; rw [sub_nonneg]; exact_mod_cast hp.monotone hij
    rcases le_total 0 c with hc0 | hc0
    · left
      intro i j hij
      obtain ⟨l, hl⟩ := hint i
      obtain ⟨l', hl'⟩ := hint j
      have g := hstep i j hij
      have g1 := mul_nonneg hc0 (hpp i j hij)
      have g2 := del_nonneg h (a + p i * d)
      have g3 := del_lt_one h (a + p j * d)
      rw [hl, hl'] at g ⊢
      have : (-1 : ℝ) < l' - l := by linarith
      have : (-1 : ℤ) < l' - l := by exact_mod_cast this
      exact_mod_cast (by omega : l ≤ l')
    · right
      intro i j hij
      obtain ⟨l, hl⟩ := hint i
      obtain ⟨l', hl'⟩ := hint j
      have g := hstep i j hij
      have g1 := mul_nonpos_of_nonpos_of_nonneg hc0 (hpp i j hij)
      have g2 := del_nonneg h (a + p j * d)
      have g3 := del_lt_one h (a + p i * d)
      rw [hl, hl'] at g ⊢
      have : (l' - l : ℝ) < 1 := by linarith
      have : (l' - l : ℤ) < 1 := by exact_mod_cast this
      exact_mod_cast (by omega : l' ≤ l)
  let A : ℝ := (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, (1 / (V.Q r : ℝ)) ^ 2
  let β : ℝ := (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, 2 * V.y r (a + s * d) * (1 / (V.Q r : ℝ))
  let γ : ℝ := (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, V.y r (a + s * d) ^ 2
  have hform : ∀ i, V.nrm (a + p i * d) = ⌊A * I i ^ 2 + β * I i + γ⌋ := by
    intro i
    unfold nrm
    congr 1
    simp only [A, β, γ]
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add, sum_mul, sum_mul, ← sum_add_distrib,
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    rw [hy r hr i]; ring
  rw [hform] at h0 h1 h2 h3 h4
  exact quad_alt (by positivity) hmono h0 h1 h2 h3 h4

/-- The difference of the last coordinates of two terms, modulo one. -/
theorem w_top_int (h : V.Ok) (a d : ℤ) (s t : ℕ) : ∃ l : ℤ,
    ((t : ℝ) - s) * (d / (V.B * V.Q V.D)) - (V.w V.D (a + t * d) - V.w V.D (a + s * d)) = l := by
  have hB : (V.B : ℝ) ≠ 0 := by have := h.B; positivity
  have hQ : (V.Q V.D : ℝ) ≠ 0 := by have := Q_pos h V.D; positivity
  refine ⟨V.wind V.D (a + t * d) - V.wind V.D (a + s * d), ?_⟩
  unfold w; push_cast; field_simp; ring

/-- In the range of the level there are no close pairs. -/
theorem not_close (h : V.Ok) (a d : ℤ) {k s t : ℕ} (hst : s < t) (ht : t < k)
    (hd : (V.B * (2 * V.H * V.S) : ℕ) ≤ d) (hk : 2 * (k * d) ≤ (V.B * V.Q V.D : ℕ)) :
    ¬ V.Close (a + t * d) (a + s * d) := by
  intro hc
  have h1 := close_top h hc
  obtain ⟨l, hl⟩ := w_top_int h a d s t
  have hq : (1 : ℝ) < V.q := by exact_mod_cast h.q
  have hB : (0 : ℝ) < V.B := by exact_mod_cast h.B
  have hS : (0 : ℝ) < V.S := by exact_mod_cast h.S
  have hH : (0 : ℝ) < V.H := by exact_mod_cast h.H
  have hqD : (1 : ℝ) ≤ V.q ^ V.D := one_le_pow₀ hq.le
  have hP : (V.B * V.Q V.D : ℝ) = V.B * (2 * V.H * V.S) * V.q ^ V.D := by
    unfold Q; push_cast; ring
  have hd' : (V.B * (2 * V.H * V.S) : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : 2 * ((k : ℝ) * d) ≤ V.B * V.Q V.D := by exact_mod_cast hk
  have hts : (1 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    linarith
  have htk : (t : ℝ) - s ≤ k := by
    have : (t : ℝ) ≤ k := by exact_mod_cast ht.le
    have : (0 : ℝ) ≤ s := by positivity
    linarith
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd'
  have hP0 : (0 : ℝ) < V.B * V.Q V.D := by rw [hP]; positivity
  set x := ((t : ℝ) - s) * (d / (V.B * V.Q V.D)) with hx
  have x1 : 1 / V.q ^ V.D ≤ x := by
    rw [hx, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hP0, hP, one_mul]
    calc _ ≤ (d : ℝ) * V.q ^ V.D := by gcongr
      _ = 1 * d * V.q ^ V.D := by ring
      _ ≤ _ := by gcongr
  have x2 : x ≤ 1 / 2 := by
    rw [hx, ← mul_div_assoc, div_le_div_iff₀ hP0 (by norm_num)]
    have : ((t : ℝ) - s) * d ≤ k * d := by gcongr
    linarith
  have e1 : 1 / (3 * (V.q : ℝ) ^ V.D) = (1 / V.q ^ V.D) / 3 := by field_simp
  rw [e1] at h1
  have e2 : 1 / (V.q : ℝ) ^ V.D ≤ 1 := by rw [div_le_one (by positivity)]; exact hqD
  have e3 : 0 < 1 / (V.q : ℝ) ^ V.D := by positivity
  have h3 := abs_lt.1 h1
  have l1 : (l : ℝ) < 1 := by rw [← hl]; linarith
  have l2 : (0 : ℝ) < l := by rw [← hl]; linarith
  have l1' : l < 1 := by exact_mod_cast l1
  have l2' : 0 < l := by exact_mod_cast l2
  omega

/-- A close pair on a slow progression makes every box visited on one interval. -/
theorem slow_contig (h : V.Ok) (a d : ℤ) {k : ℕ} (hk : k ≤ V.H) (hkq : 2 * V.H * k ≤ 3 * V.q)
    {l : ℤ} (hl : |(d : ℝ) / (V.B * V.Q V.D) - l| ≤ 1 / (2 * V.H)) {s t : ℕ} (hst : s < t)
    (ht : t < k) (hc : V.Close (a + t * d) (a + s * d)) {s' u t' : ℕ} (h1 : s' ≤ u)
    (h2 : u ≤ t') (h3 : t' < k) (hbox : V.box (a + s' * d) = V.box (a + t' * d)) :
    V.box (a + u * d) = V.box (a + s' * d) := by
  have hB : (0 : ℝ) < V.B := by exact_mod_cast h.B
  have hS : (0 : ℝ) < V.S := by exact_mod_cast h.S
  have hH : (0 : ℝ) < V.H := by exact_mod_cast h.H
  have hq : (0 : ℝ) < V.q := by have := h.q; positivity
  have hq1 : (2 : ℝ) ≤ V.q := by exact_mod_cast h.q
  set v := (d : ℝ) / (V.B * V.Q V.D) - l with hv
  have hts : (1 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    linarith
  have htk : (t : ℝ) - s ≤ k := by
    have : (t : ℝ) ≤ k := by exact_mod_cast ht.le
    have : (0 : ℝ) ≤ s := by positivity
    linarith
  have hqD : (2 : ℝ) ≤ V.q ^ V.D := by
    calc (2 : ℝ) ≤ V.q ^ 1 := by simpa using hq1
      _ ≤ _ := pow_le_pow_right₀ (by linarith) h.D
  -- the speed on the last circle
  have hvs : |v| < 1 / (3 * V.q ^ V.D) := by
    have c1 := close_top h hc
    obtain ⟨n, hn⟩ := w_top_int h a d s t
    have c2 : ((t : ℝ) - s) * v - (V.w V.D (a + t * d) - V.w V.D (a + s * d)) =
        ((n - (t - s) * l : ℤ) : ℝ) := by
      push_cast; rw [← hn, hv]; ring
    have c3 : |((t : ℝ) - s) * v| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by linarith)]
      calc _ ≤ (k : ℝ) * (1 / (2 * V.H)) := by gcongr
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (k : ℝ) ≤ V.H := by exact_mod_cast hk
          linarith
    have c4 : 1 / (3 * (V.q : ℝ) ^ V.D) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have c5 := int_zero _ c2 (by
      calc _ ≤ _ := abs_sub_le_add _ _
        _ < 1 := by linarith)
    have c6 : ((t : ℝ) - s) * v = V.w V.D (a + t * d) - V.w V.D (a + s * d) := by linarith
    calc |v| ≤ ((t : ℝ) - s) * |v| := le_mul_of_one_le_left (abs_nonneg _) hts
      _ = |((t : ℝ) - s) * v| := by rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t - s)]
      _ < _ := by rw [c6]; exact c1
  funext r
  unfold box
  by_cases hr : r ∈ Icc 1 V.D
  swap
  · rw [ite_eq_right hr, ite_eq_right hr]
  rw [ite_eq_left hr, ite_eq_left hr]
  have hsame := box_same hbox hr
  unfold Same at hsame
  have hr' := mem_Icc.1 hr
  let e : ℝ := 2 * V.H * (V.q ^ (V.D - r) * v)
  let ζ : ℕ → ℤ := fun t => ⌊(a : ℝ) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℝ) + t * e⌋
  have hζ : ∀ t : ℕ, V.z r (a + t * d) = ζ t + (2 * V.H : ℕ) * (t * (V.q ^ (V.D - r) * l)) := by
    intro t
    have hm : 0 < V.B * (V.S * V.q ^ r) := by
      have := h.B; have := h.S; have := h.q; positivity
    have hm' : (0 : ℝ) < ((V.B * (V.S * V.q ^ r) : ℕ) : ℝ) := by exact_mod_cast hm
    have e1 : V.z r (a + t * d) = ⌊((a + t * d : ℤ) : ℝ) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℝ)⌋ := by
      symm; rw [Int.floor_eq_iff]
      obtain ⟨g1, g2⟩ := ediv_real hm (a + t * d)
      exact ⟨by rw [le_div_iff₀ hm']; exact g1, by rw [div_lt_iff₀ hm']; exact g2⟩
    rw [e1]
    simp only [ζ]
    rw [← Int.floor_add_intCast]
    congr 1
    have hd : (d : ℝ) = (v + l) * (V.B * V.Q V.D) := by
      have : (V.B * V.Q V.D : ℝ) ≠ 0 := by have := Q_pos h V.D; positivity
      rw [hv, sub_add_cancel, div_mul_cancel₀ _ this]
    have hqq : (V.q : ℝ) ^ V.D = V.q ^ (V.D - r) * V.q ^ r := by
      rw [← pow_add]; congr 1; omega
    simp only [e]
    push_cast
    rw [hd]
    unfold Q
    push_cast
    rw [hqq]
    field_simp
    ring
  have he : |e| * k < 1 := by
    have g1 : |e| = 2 * V.H * (V.q ^ (V.D - r) * |v|) := by
      simp only [e]
      rw [abs_mul (2 * V.H : ℝ), abs_mul (_ ^ _), abs_of_pos (by positivity : (0 : ℝ) < 2 * V.H),
        abs_of_pos (by positivity : (0 : ℝ) < V.q ^ (V.D - r))]
    have g2 : (V.q : ℝ) ^ (V.D - r) * |v| < 1 / (3 * V.q) := by
      calc _ < (V.q : ℝ) ^ (V.D - r) * (1 / (3 * V.q ^ V.D)) := by
            apply mul_lt_mul_of_pos_left hvs; positivity
        _ ≤ _ := by
          have hqq : (V.q : ℝ) ^ V.D = V.q ^ (V.D - r) * V.q ^ (r - 1) * V.q := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [hqq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (1 : ℝ) ≤ V.q ^ (r - 1) := one_le_pow₀ (by linarith)
          calc _ = (V.q : ℝ) ^ (V.D - r) * 1 * (3 * V.q) := by ring
            _ ≤ (V.q : ℝ) ^ (V.D - r) * V.q ^ (r - 1) * (3 * V.q) := by gcongr
            _ = _ := by ring
    have hk0 : (0 : ℝ) < k := by
      have : 0 < k := by omega
      exact_mod_cast this
    have g3 : (2 * V.H * k : ℝ) ≤ 3 * V.q := by exact_mod_cast hkq
    calc |e| * k = (2 * V.H * k) * (V.q ^ (V.D - r) * |v|) := by rw [g1]; ring
      _ < (2 * V.H * k) * (1 / (3 * V.q)) := by
          apply mul_lt_mul_of_pos_left g2; positivity
      _ ≤ (3 * V.q) * (1 / (3 * V.q)) := by gcongr
      _ = 1 := by field_simp
  have hmod : ∀ t : ℕ, V.z r (a + t * d) % (2 * V.H : ℕ) = ζ t % (2 * V.H : ℕ) := by
    intro t; rw [hζ, Int.add_mul_emod_self_left]
  rw [hmod, hmod] at hsame ⊢
  have hH2 : (2 : ℤ) ≤ (2 * V.H : ℕ) := by have := h.H; push_cast; omega
  -- floors move by at most one and are monotone
  have hu1 : (s' : ℝ) ≤ u := by exact_mod_cast h1
  have hu2 : (u : ℝ) ≤ t' := by exact_mod_cast h2
  have hu3 : (t' : ℝ) - s' ≤ k := by
    have : (t' : ℝ) ≤ k := by exact_mod_cast h3.le
    have : (0 : ℝ) ≤ s' := by positivity
    linarith
  have hdiff : |ζ t' - ζ s'| ≤ 1 := by
    have g : |((t' : ℝ) - s') * e| < 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t' - s')]
      calc _ ≤ (k : ℝ) * |e| := by gcongr
        _ < 1 := by linarith
    have g' := abs_lt.1 g
    simp only [ζ]
    set b := (a : ℝ) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℝ)
    have i1 := Int.floor_le (b + t' * e)
    have i2 := Int.lt_floor_add_one (b + t' * e)
    have i3 := Int.floor_le (b + s' * e)
    have i4 := Int.lt_floor_add_one (b + s' * e)
    have j1 : ((⌊b + t' * e⌋ - ⌊b + s' * e⌋ : ℤ) : ℝ) < 2 := by push_cast; linarith
    have j2 : (-2 : ℝ) < ((⌊b + t' * e⌋ - ⌊b + s' * e⌋ : ℤ) : ℝ) := by push_cast; linarith
    have j1' : (⌊b + t' * e⌋ - ⌊b + s' * e⌋ : ℤ) < 2 := by exact_mod_cast j1
    have j2' : (-2 : ℤ) < (⌊b + t' * e⌋ - ⌊b + s' * e⌋ : ℤ) := by exact_mod_cast j2
    rw [abs_le]; omega
  have heq : ζ s' = ζ t' := by
    have g : ((2 * V.H : ℕ) : ℤ) ∣ ζ t' - ζ s' := Int.ModEq.dvd hsame
    have : ζ t' - ζ s' = 0 := Int.eq_zero_of_abs_lt_dvd g (by omega)
    omega
  have hmid : ζ u = ζ s' := by
    rcases le_total 0 e with h0 | h0
    · have m1 : ζ s' ≤ ζ u := Int.floor_mono (by gcongr)
      have m2 : ζ u ≤ ζ t' := Int.floor_mono (by gcongr)
      omega
    · have m1 : ζ u ≤ ζ s' := Int.floor_mono (by
        have := mul_le_mul_of_nonpos_right hu1 h0; linarith)
      have m2 : ζ t' ≤ ζ u := Int.floor_mono (by
        have := mul_le_mul_of_nonpos_right hu2 h0; linarith)
      omega
  rw [hmid]

end Lv

end Erdos187Cohen
