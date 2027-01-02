import Conjectures.Erdos132RareDistances.Excess

/-!
# The cyclic order of a strictly convex finite set

The points of an exposed set are ordered by the directions of exposing normals, and this order is
extended periodically.  Every chord then has a real direction angle, increasing along the boundary.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- A strictly convex polygon with `N` vertices, listed periodically; `α s` is the angle of a normal
exposing `v s`. -/
structure Cyclic (N : ℕ) (v : ℕ → ℂ) (α : ℕ → ℝ) : Prop where
  pos : 0 < N
  mono : StrictMono α
  period : ∀ s, v (s + N) = v s
  turn : ∀ s, α (s + N) = α s + 2 * Real.pi
  neg : ∀ i j, i < j → j < i + N →
    Real.cos (α i) * ((v j).re - (v i).re) + Real.sin (α i) * ((v j).im - (v i).im) < 0
  pos' : ∀ i j, i < j → j < i + N →
    0 < Real.cos (α j) * ((v j).re - (v i).re) + Real.sin (α j) * ((v j).im - (v i).im)

theorem exists_polar {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) (lo : ℝ) :
    ∃ θ, lo < θ ∧ θ ≤ lo + 2 * Real.pi ∧ x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ := by
  set z : ℂ := ⟨x, y⟩ with hz
  have hn : ‖z‖ = √(x ^ 2 + y ^ 2) := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [hz]; ring
  have h0 : ‖z‖ ≠ 0 := by rw [hn]; exact (Real.sqrt_pos.2 h).ne'
  have hp := Real.two_pi_pos
  obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc hp lo (Complex.arg z)
  refine ⟨toIocMod hp lo (Complex.arg z), h1, h2, ?_, ?_⟩
  · have : toIocMod hp lo (Complex.arg z) = Complex.arg z - toIocDiv hp lo (Complex.arg z) * (2 * Real.pi) := by
      rw [toIocMod, zsmul_eq_mul]
    rw [this, Real.cos_sub_int_mul_two_pi, Complex.cos_arg (norm_ne_zero_iff.1 h0), hn.symm,
      mul_div_cancel₀ _ h0]
  · have : toIocMod hp lo (Complex.arg z) = Complex.arg z - toIocDiv hp lo (Complex.arg z) * (2 * Real.pi) := by
      rw [toIocMod, zsmul_eq_mul]
    rw [this, Real.sin_sub_int_mul_two_pi, Complex.sin_arg, hn.symm, mul_div_cancel₀ _ h0]

theorem exists_angle {α β x y : ℝ} (hab : α < β)
    (h1 : Real.cos α * x + Real.sin α * y < 0) (h2 : 0 < Real.cos β * x + Real.sin β * y) :
    ∃ θ, α + Real.pi / 2 < θ ∧ θ < β + Real.pi / 2 ∧ x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧
      y = √(x ^ 2 + y ^ 2) * Real.sin θ := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    by_contra h
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    rw [hx, hy] at h1; simp at h1
  obtain ⟨θ, h3, h4, h5, h6⟩ := exists_polar hpos (α + Real.pi / 2)
  refine ⟨θ, h3, ?_, h5, h6⟩
  set r := √(x ^ 2 + y ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e1 : Real.cos α * x + Real.sin α * y = r * Real.cos (θ - α) := by rw [h5, h6, Real.cos_sub]; ring
  have e2 : Real.cos β * x + Real.sin β * y = r * Real.cos (θ - β) := by rw [h5, h6, Real.cos_sub]; ring
  rw [e1] at h1; rw [e2] at h2
  by_contra h
  push Not at h
  have h7 : θ < α + 3 * Real.pi / 2 := by
    by_contra h8
    push Not at h8
    have : 0 ≤ Real.cos (θ - α) := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have := mul_nonneg hr this; linarith
  have : Real.cos (θ - β) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have := mul_nonpos_of_nonneg_of_nonpos hr this
  linarith

namespace Cyclic
variable {N : ℕ} {v : ℕ → ℂ} {α : ℕ → ℝ}

theorem exists_dir (h : Cyclic N v α) {i j : ℕ} (hij : i < j) (hj : j < i + N) :
    ∃ θ, α i + Real.pi / 2 < θ ∧ θ < α j + Real.pi / 2 ∧ (v j).re - (v i).re = dist (v i) (v j) * Real.cos θ ∧
      (v j).im - (v i).im = dist (v i) (v j) * Real.sin θ := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_angle (h.mono hij) (h.neg i j hij hj) (h.pos' i j hij hj)
  have : √(((v j).re - (v i).re) ^ 2 + ((v j).im - (v i).im) ^ 2) = dist (v i) (v j) := by
    rw [dist_comm, ← dist_sq, Real.sqrt_sq dist_nonneg]
  rw [this] at h3 h4
  exact ⟨θ, h1, h2, h3, h4⟩

/-- The direction angle of the chord from `v i` to `v j`. -/
def ang (v : ℕ → ℂ) (α : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if h : ∃ θ, α i + Real.pi / 2 < θ ∧ θ < α j + Real.pi / 2 ∧ (v j).re - (v i).re = dist (v i) (v j) * Real.cos θ ∧
      (v j).im - (v i).im = dist (v i) (v j) * Real.sin θ then h.choose else 0

theorem ang_spec (h : Cyclic N v α) {i j : ℕ} (hij : i < j) (hj : j < i + N) :
    α i + Real.pi / 2 < ang v α i j ∧ ang v α i j < α j + Real.pi / 2 ∧
      (v j).re - (v i).re = dist (v i) (v j) * Real.cos (ang v α i j) ∧
      (v j).im - (v i).im = dist (v i) (v j) * Real.sin (ang v α i j) := by
  have hex := h.exists_dir hij hj
  rw [ang, dite_eq_left hex]; exact hex.choose_spec

theorem dist_pos (h : Cyclic N v α) {i j : ℕ} (hij : i < j) (hj : j < i + N) : 0 < dist (v i) (v j) := by
  refine _root_.dist_pos.2 fun he => ?_
  have := h.neg i j hij hj
  rw [he] at this; simp at this

theorem eq_of_trig {x y : ℝ} (h1 : x < y + 2 * Real.pi) (h2 : y < x + 2 * Real.pi) (hc : Real.cos (x - y) = 1) :
    x = y := by
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hc
  linarith

private theorem sin_neg_of {x : ℝ} (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) : Real.sin x < 0 := by
  rw [← Real.sin_sub_two_pi]; exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

private theorem sin_nonpos_of {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x < 2 * Real.pi) : Real.sin x ≤ 0 := by
  rw [← Real.sin_sub_two_pi]; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- In a closed triangle with increasing directions every turn is less than a half turn. -/
private theorem turn_lt {p q r x z w : ℝ} (hq : 0 < q) (hr : 0 < r) (hzw : z < w)
    (hw : w < x + 2 * Real.pi) (h1 : p * Real.cos x + r * Real.cos z + q * Real.cos w = 0)
    (h2 : p * Real.sin x + r * Real.sin z + q * Real.sin w = 0) : z - x < Real.pi := by
  by_contra hn
  push Not at hn
  have e : r * Real.sin (z - x) + q * Real.sin (w - x) = 0 := by
    rw [Real.sin_sub, Real.sin_sub]; linear_combination Real.cos x * h2 - Real.sin x * h1
  have a := mul_nonpos_of_nonneg_of_nonpos hr.le (sin_nonpos_of hn (by linarith))
  have b := mul_neg_of_pos_of_neg hq (sin_neg_of (x := w - x) (by linarith) (by linarith))
  linarith

/-- The reversed chord. -/
theorem ang_rev (h : Cyclic N v α) {i j : ℕ} (hij : i < j) (hj : j < i + N) :
    ang v α j (i + N) = ang v α i j + Real.pi := by
  obtain ⟨a1, a2, a3, a4⟩ := h.ang_spec hij hj
  obtain ⟨b1, b2, b3, b4⟩ := h.ang_spec hj (by omega : i + N < j + N)
  rw [h.period, dist_comm] at b3 b4
  rw [h.turn] at b2
  have hp := h.dist_pos hij hj
  have e1 : Real.cos (ang v α j (i + N)) = -Real.cos (ang v α i j) := mul_left_cancel₀ hp.ne' (by linarith)
  have e2 : Real.sin (ang v α j (i + N)) = -Real.sin (ang v α i j) := mul_left_cancel₀ hp.ne' (by linarith)
  refine eq_of_trig (by linarith) (by linarith) ?_
  rw [Real.cos_sub, Real.cos_add_pi, Real.sin_add_pi, e1, e2]
  linarith [Real.sin_sq_add_cos_sq (ang v α i j)]

/-- Directions along three consecutive points. -/
theorem ang_lt (h : Cyclic N v α) {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < i + N) :
    ang v α i j < ang v α i k ∧ ang v α i k < ang v α j k ∧ ang v α j k < ang v α i j + Real.pi := by
  obtain ⟨a1, a2, a3, a4⟩ := h.ang_spec hij (hjk.trans hk)
  obtain ⟨b1, b2, b3, b4⟩ := h.ang_spec hk (by omega : i + N < k + N)
  obtain ⟨c1, c2, c3, c4⟩ := h.ang_spec hjk (by omega : k < j + N)
  have p1 := h.dist_pos hij (hjk.trans hk)
  have p2 := h.dist_pos hk (by omega : i + N < k + N)
  have p3 := h.dist_pos hjk (by omega : k < j + N)
  have er := h.ang_rev (hij.trans hjk) hk
  rw [h.period] at b3 b4 p2
  rw [h.turn] at b2
  have t1 := turn_lt (p := dist (v i) (v j)) (r := dist (v j) (v k)) (q := dist (v k) (v i)) (x := ang v α i j)
    (z := ang v α j k) (w := ang v α k (i + N)) p2 p3 (by linarith) (by linarith) (by linarith) (by linarith)
  have t2 := turn_lt (p := dist (v j) (v k)) (r := dist (v k) (v i)) (q := dist (v i) (v j)) (x := ang v α j k)
    (z := ang v α k (i + N)) (w := ang v α i j + 2 * Real.pi) p1 p2 (by linarith) (by linarith)
    (by rw [Real.cos_add_two_pi]; linarith) (by rw [Real.sin_add_two_pi]; linarith)
  have t3 := turn_lt (p := dist (v k) (v i)) (r := dist (v i) (v j)) (q := dist (v j) (v k)) (x := ang v α k (i + N))
    (z := ang v α i j + 2 * Real.pi) (w := ang v α j k + 2 * Real.pi) p3 p1 (by linarith) (by linarith)
    (by rw [Real.cos_add_two_pi, Real.cos_add_two_pi]; linarith)
    (by rw [Real.sin_add_two_pi, Real.sin_add_two_pi]; linarith)
  rw [er] at t2 t3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The direction of an edge. -/
theorem edge_lt (h : Cyclic N v α) {s t : ℕ} (hN : 1 < N) (hst : s < t) : ang v α s (s + 1) < ang v α t (t + 1) := by
  have h1 := (h.ang_spec (Nat.lt_succ_self s) (by omega : s + 1 < s + N)).2.1
  have h2 := (h.ang_spec (Nat.lt_succ_self t) (by omega : t + 1 < t + N)).1
  have := h.mono.monotone (Nat.succ_le_of_lt hst)
  linarith

theorem edge_lt_turn (h : Cyclic N v α) {s t : ℕ} (hN : 1 < N) (hst : t < s + N) :
    ang v α t (t + 1) < ang v α s (s + 1) + 2 * Real.pi := by
  have h1 := (h.ang_spec (Nat.lt_succ_self s) (by omega : s + 1 < s + N)).1
  have h2 := (h.ang_spec (Nat.lt_succ_self t) (by omega : t + 1 < t + N)).2.1
  have := h.mono.monotone (Nat.succ_le_of_lt hst)
  rw [Nat.succ_eq_add_one, h.turn] at this
  linarith

/-- A chord direction lies between the directions of its first and last boundary edge. -/
theorem edge_le_ang (h : Cyclic N v α) {i j : ℕ} (hij : i < j) (hj : j < i + N) :
    ang v α i (i + 1) ≤ ang v α i j ∧ ang v α i j ≤ ang v α (j - 1) j := by
  rcases (Nat.succ_le_of_lt hij).eq_or_lt with h1 | h1
  · subst h1; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(h.ang_lt (Nat.lt_succ_self i) h1 hj).1.le, (h.ang_lt (by omega : i < j - 1) (by omega) hj).2.1.le⟩

theorem inj (h : Cyclic N v α) {i j : ℕ} (hi : i < N) (hj : j < N) (he : v i = v j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd he (_root_.dist_pos.1 (h.dist_pos h1 (by omega)))
  · exact h1
  · exact absurd he.symm (_root_.dist_pos.1 (h.dist_pos h1 (by omega)))

end Cyclic

/-- Every exposed set with at least two points has a cyclic order. -/
theorem Exposed.exists_cyclic {P : Finset ℂ} (h : Exposed P) (hP : 2 ≤ P.card) :
    ∃ v α, Cyclic P.card v α ∧ (range P.card).image v = P := by
  have hpi := Real.pi_pos
  have h1 : ∀ x ∈ P, ∃ a : ℝ, -Real.pi < a ∧ a ≤ Real.pi ∧ ∀ z ∈ P, z ≠ x →
      Real.cos a * (z.re - x.re) + Real.sin a * (z.im - x.im) < 0 := by
    intro x hx
    obtain ⟨ν, hν⟩ := h x hx
    obtain ⟨z, hz⟩ : (P.erase x).Nonempty := card_pos.1 (by rw [card_erase_of_mem hx]; omega)
    have hz' := hν z (mem_erase.1 hz).2 (mem_erase.1 hz).1
    have hpos : 0 < ν.re ^ 2 + ν.im ^ 2 := by
      by_contra hn
      have e1 : ν.re = 0 := by nlinarith [sq_nonneg ν.re, sq_nonneg ν.im]
      have e2 : ν.im = 0 := by nlinarith [sq_nonneg ν.re, sq_nonneg ν.im]
      rw [e1, e2] at hz'; simp at hz'
    obtain ⟨a, a1, a2, a3, a4⟩ := exists_polar hpos (-Real.pi)
    refine ⟨a, a1, by linarith, fun z hz hzx => ?_⟩
    have := hν z hz hzx
    set r := √(ν.re ^ 2 + ν.im ^ 2)
    rw [a3, a4] at this
    refine neg_of_mul_neg_right (a := r) ?_ (Real.sqrt_nonneg _)
    linarith
  choose! a ha1 ha2 ha3 using h1
  have hinj : Set.InjOn a P := by
    intro x hx y hy hxy
    by_contra hne
    have e1 := ha3 x hx y hy (Ne.symm hne)
    have e2 := ha3 y hy x hx hne
    rw [hxy] at e1; linarith
  set N := P.card with hN
  have hc : (P.image a).card = N := card_image_of_injOn hinj
  let e := (P.image a).orderEmbOfFin hc
  have he : ∀ k : Fin N, ∃ x ∈ P, a x = e k := fun k => mem_image.1 (orderEmbOfFin_mem _ hc k)
  choose w hw1 hw2 using he
  have hN0 : 0 < N := by omega
  let m : ℕ → Fin N := fun s => ⟨s % N, Nat.mod_lt _ hN0⟩
  let α : ℕ → ℝ := fun s => e (m s) + (s / N : ℕ) * (2 * Real.pi)
  have hturn : ∀ s, α (s + N) = α s + 2 * Real.pi := by
    intro s
    have : m (s + N) = m s := Fin.ext (Nat.add_mod_right s N)
    simp only [α, this, Nat.add_div_right s hN0]; push_cast; ring
  have hmono : StrictMono α := by
    refine strictMono_nat_of_lt_succ fun s => ?_
    have hdm := Nat.div_add_mod s N
    have hlt := Nat.mod_lt s hN0
    by_cases h1 : s % N + 1 < N
    · have e1 : (s + 1) % N = s % N + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt h1]
      have e2 : (s + 1) / N = s / N := by
        rw [Nat.div_eq_iff hN0]; rw [mul_comm] at hdm; constructor <;> omega
      have : e (m s) < e (m (s + 1)) := e.strictMono (Fin.mk_lt_mk.2 (by rw [e1]; exact Nat.lt_succ_self _))
      simp only [α, e2]; linarith
    · have e2 : (s + 1) / N = s / N + 1 := by
        rw [Nat.div_eq_iff hN0, Nat.add_mul]; rw [mul_comm] at hdm; constructor <;> omega
      have b1 : e (m s) ≤ Real.pi := by rw [← hw2]; exact ha2 _ (hw1 _)
      have b2 : -Real.pi < e (m (s + 1)) := by rw [← hw2]; exact ha1 _ (hw1 _)
      simp only [α, e2]; push_cast; linarith
  have hne : ∀ i j, i < j → j < i + N → w (m i) ≠ w (m j) := by
    intro i j hij hj heq
    have e1 : m i = m j := e.injective (by rw [← hw2, ← hw2, heq])
    have e2 : i % N = j % N := congrArg Fin.val e1
    have e3 : N ∣ j - i := (Nat.modEq_iff_dvd' hij.le).1 e2
    exact absurd (Nat.le_of_dvd (by omega) e3) (by omega)
  have hcos : ∀ s, Real.cos (α s) = Real.cos (a (w (m s))) ∧ Real.sin (α s) = Real.sin (a (w (m s))) := fun s => by
    rw [hw2]; exact ⟨Real.cos_add_nat_mul_two_pi _ _, Real.sin_add_nat_mul_two_pi _ _⟩
  refine ⟨fun s => w (m s), α, ⟨hN0, hmono, fun s => ?_, hturn, fun i j hij hj => ?_, fun i j hij hj => ?_⟩, ?_⟩
  · have : m (s + N) = m s := Fin.ext (Nat.add_mod_right s N)
    rw [this]
  · rw [(hcos i).1, (hcos i).2]
    exact ha3 _ (hw1 _) _ (hw1 _) (hne i j hij hj).symm
  · rw [(hcos j).1, (hcos j).2]
    have := ha3 _ (hw1 (m j)) _ (hw1 (m i)) (hne i j hij hj)
    linarith
  · refine eq_of_subset_of_card_le (image_subset_iff.2 fun s _ => hw1 _) (le_of_eq ?_)
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have hi := mem_range.1 (mem_coe.1 hi); have hj := mem_range.1 (mem_coe.1 hj)
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd hij (hne i j h1 (by omega))
    · exact h1
    · exact absurd hij.symm (hne j i h1 (by omega))

end

end Erdos132RareDistances
