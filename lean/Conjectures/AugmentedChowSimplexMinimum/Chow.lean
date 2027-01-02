import Conjectures.AugmentedChowSimplexMinimum.PosetMaps

/-!
# Eulerian Chow functions and augmented Chow polynomials

For an Eulerian poset with rank function `r`, the Eulerian kernel is `ε[x, z] = (t - 1) ^ ρ(x, z)`, the
reduced kernel is `ε'[x, z] = (t - 1) ^ (ρ(x, z) - 1)` for `x < z` and `ε'[x, x] = -1`. The Eulerian Chow
function is `H = -ε'⁻¹` in the incidence algebra. The left Kazhdan–Lusztig–Stanley function `g` is the toric
`g`-polynomial, the right one `f` is the toric `g`-polynomial of the dual poset. The right and left augmented
Chow functions are `F = H · f^rev` and `G = g^rev · H`, where `a^rev[x, z] = t ^ ρ(x, z) a[x, z](1 / t)`.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset W

set_option linter.unusedSectionVars false

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

open scoped Classical in
/-- The reduced Eulerian kernel. -/
noncomputable def epsBar (r : α → ℕ) (x z : α) : ℝ[X] :=
  if x = z then -1 else (X - 1) ^ (r z - r x - 1)

open scoped Classical in
/-- The Eulerian Chow function `H`, by its recursion `H[x, x] = 1` and
`H[x, z] = ∑ H[x, y] (t - 1) ^ (ρ(y, z) - 1)` over `x ≤ y < z`, which says that `H · ε' = -1`. -/
noncomputable def chowH (r : α → ℕ) (x z : α) : ℝ[X] :=
  if x = z then 1 else
    ∑ y ∈ (Ico x z).attach, chowH r x y.1 * (X - 1) ^ (r z - r y.1 - 1)
termination_by #(Ico x z)
decreasing_by
  have hy := mem_Ico.1 y.2
  refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · have := mem_Ico.1 hw; exact mem_Ico.2 ⟨this.1, this.2.trans hy.2⟩
  · exact lt_irrefl _ (mem_Ico.1 (h y.2)).2

open scoped Classical in
/-- The right Kazhdan–Lusztig–Stanley function of the Eulerian kernel, by its recursion: `f[x, x] = 1`, and
`f[x, z]` is the truncation in degrees at most `(ρ - 1) / 2` of `(1 - t) ∑ (t - 1) ^ (ρ(x, y) - 1) f[y, z]`, where
`x < y ≤ z` and `ρ = ρ(x, z)`. -/
noncomputable def rightG (r : α → ℕ) (x z : α) : ℝ[X] :=
  if x = z then 1 else tr (r z - r x - 1)
    ((1 - X) * ∑ y ∈ (Ioc x z).attach, rightG r y.1 z * (X - 1) ^ (r y.1 - r x - 1))
termination_by #(Ioc x z)
decreasing_by
  have hy := mem_Ioc.1 y.2
  refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · have := mem_Ioc.1 hw; exact mem_Ioc.2 ⟨hy.1.trans this.1, this.2⟩
  · exact lt_irrefl _ (mem_Ioc.1 (h y.2)).1

/-- The left augmented Eulerian Chow function `G = g^rev · H`. -/
noncomputable def leftAug (r : α → ℕ) (x z : α) : ℝ[X] :=
  ∑ y ∈ Icc x z, reflect (r y - r x) (toricG r x y) * chowH r y z

/-- The right augmented Eulerian Chow function `F = H · f^rev`. -/
noncomputable def rightAug (r : α → ℕ) (x z : α) : ℝ[X] :=
  ∑ y ∈ Icc x z, chowH r x y * reflect (r z - r y) (rightG r y z)

lemma epsBar_ne (r : α → ℕ) {x z : α} (h : x ≠ z) : epsBar r x z = (X - 1) ^ (r z - r x - 1) := by
  rw [epsBar, ite_eq_right h]

@[simp] lemma chowH_self (r : α → ℕ) (x : α) : chowH r x x = 1 := by rw [chowH]; simp

lemma chowH_eq (r : α → ℕ) {x z : α} (h : x < z) :
    chowH r x z = ∑ y ∈ Ico x z, chowH r x y * (X - 1) ^ (r z - r y - 1) := by
  rw [chowH, ite_eq_right h.ne, sum_attach (Ico x z) fun y => chowH r x y * (X - 1) ^ (r z - r y - 1)]

@[simp] lemma rightG_self (r : α → ℕ) (x : α) : rightG r x x = 1 := by rw [rightG]; simp

lemma rightG_eq (r : α → ℕ) {x z : α} (h : x < z) :
    rightG r x z = tr (r z - r x - 1) ((1 - X) * ∑ y ∈ Ioc x z, rightG r y z * (X - 1) ^ (r y - r x - 1)) := by
  rw [rightG, ite_eq_right h.ne, sum_attach (Ioc x z) fun y => rightG r y z * (X - 1) ^ (r y - r x - 1)]

open scoped Classical in
/-- `H · ε' = -1`. -/
theorem chowH_mul_epsBar (r : α → ℕ) {x z : α} (h : x ≤ z) :
    ∑ y ∈ Icc x z, chowH r x y * epsBar r y z = if x = z then -1 else 0 := by
  rcases h.eq_or_lt with rfl | h
  · simp [epsBar]
  · rw [ite_eq_right h.ne, ← Ico_insert_right h.le, sum_insert (by simp), epsBar, ite_eq_left rfl, chowH_eq r h]
    have e : ∑ y ∈ Ico x z, chowH r x y * epsBar r y z = ∑ y ∈ Ico x z, chowH r x y * (X - 1) ^ (r z - r y - 1) :=
      sum_congr rfl fun y hy => by rw [epsBar_ne r (mem_Ico.1 hy).2.ne]
    rw [e]
    ring

/-! ### The Chow function and the `cd`-index -/

/-- `H(w) = w(1 + t, 2 t)`. -/
noncomputable def hh : W → ℝ[X]
  | W.one => 1
  | W.c w => (1 + X) * hh w
  | W.d w => 2 * X * hh w

lemma hh_mul (u v : W) : hh (u * v) = hh u * hh v := by
  induction v with
  | one => rw [mul_one']; simp [hh]
  | c v ih => rw [mul_c, hh, hh, ih]; ring
  | d v ih => rw [mul_d, hh, hh, ih]; ring

lemma hh_rev (w : W) : hh (rev w) = hh w := by
  induction w with
  | one => rfl
  | c w ih => rw [rev, hh_mul, ih, hh, hh, hh]; ring
  | d w ih => rw [rev, hh_mul, ih, hh, hh, hh]; ring

lemma cop_const_mul (a : ℝ[X]) (B : W → W → ℝ[X]) (w : W) : cop (fun x y => a * B x y) w = a * cop B w :=
  cop_map (LinearMap.mulLeft ℝ a) B w

lemma hh_right (w : W) : hh w = eps w • (X - 1 : ℝ[X]) ^ w.deg +
    cop (fun u v => eps v • (hh u * (X - 1) ^ v.deg)) w := by
  induction w with
  | one => simp [hh]
  | c w ih =>
    have h1 : cop (fun x y => eps (c y) • (hh x * (X - 1 : ℝ[X]) ^ (c y).deg)) w =
        (X - 1) * cop (fun u v => eps v • (hh u * (X - 1) ^ v.deg)) w := by
      rw [← cop_const_mul]
      refine cop_congr _ fun x y _ => ?_
      simp only [eps_c, deg_c, pow_succ, smul_eq_C_mul]; ring
    have h2 : cop (fun u v => eps v • (hh u * (X - 1 : ℝ[X]) ^ v.deg)) w = hh w - eps w • (X - 1 : ℝ[X]) ^ w.deg :=
      eq_sub_of_add_eq' ih.symm
    rw [cop_c, h1, h2]
    simp only [hh, eps_one, eps_c, deg_one, deg_c, pow_zero, one_smul, mul_one, pow_succ, smul_eq_C_mul, map_ofNat]
    ring
  | d w ih =>
    have h1 : cop (fun x y => eps (d y) • (hh x * (X - 1 : ℝ[X]) ^ (d y).deg)) w = 0 := by
      simp only [eps_d, zero_smul]; exact cop_zero w
    rw [cop_d, h1]
    simp only [hh, eps_one, eps_c, eps_d, deg_one, deg_c, pow_zero, one_smul, mul_one, zero_smul, zero_add, pow_one, add_zero]
    ring

lemma hh_left (w : W) : hh w = eps w • (X - 1 : ℝ[X]) ^ w.deg +
    cop (fun u v => eps u • ((X - 1) ^ u.deg * hh v)) w := by
  induction w with
  | one => simp [hh]
  | c w ih =>
    have h1 : cop (fun x y => eps x • ((X - 1 : ℝ[X]) ^ x.deg * hh (c y))) w =
        (1 + X) * cop (fun u v => eps u • ((X - 1) ^ u.deg * hh v)) w := by
      rw [← cop_const_mul]
      refine cop_congr _ fun x y _ => ?_
      simp only [hh, smul_eq_C_mul]; ring
    have h2 : cop (fun u v => eps u • ((X - 1 : ℝ[X]) ^ u.deg * hh v)) w = hh w - eps w • (X - 1 : ℝ[X]) ^ w.deg :=
      eq_sub_of_add_eq' ih.symm
    rw [cop_c, h1, h2]
    simp only [hh, eps_c, deg_c, mul_one, pow_succ, smul_eq_C_mul, map_ofNat]
    ring
  | d w ih =>
    have h1 : cop (fun x y => eps x • ((X - 1 : ℝ[X]) ^ x.deg * hh (d y))) w =
        2 * X * cop (fun u v => eps u • ((X - 1) ^ u.deg * hh v)) w := by
      rw [← cop_const_mul]
      refine cop_congr _ fun x y _ => ?_
      simp only [hh, smul_eq_C_mul]; ring
    have h2 : cop (fun u v => eps u • ((X - 1 : ℝ[X]) ^ u.deg * hh v)) w = hh w - eps w • (X - 1 : ℝ[X]) ^ w.deg :=
      eq_sub_of_add_eq' ih.symm
    rw [cop_d, h1, h2]
    simp only [hh, eps_c, eps_d, deg_c, mul_one, pow_succ, smul_eq_C_mul, map_zero, zero_mul]
    ring

section eul

variable {r : α → ℕ} (hr : IsEulerian r)
include hr

lemma ev_eps_pow {x z : α} (h : x < z) (q : ℝ[X]) :
    ev (fun w => eps w • (q * (X - 1 : ℝ[X]) ^ w.deg)) (cdx r x z) = q * (X - 1) ^ (r z - r x - 1) := by
  have h0 := hr.mono h
  rw [ev_cdx_congr hr.mono x z h _ (fun w => eps w • (q * (X - 1 : ℝ[X]) ^ (r z - r x - 1)))
    fun w hw => by rw [show w.deg = r z - r x - 1 by omega]]
  have := ev_map (LinearMap.toSpanSingleton ℝ ℝ[X] (q * (X - 1 : ℝ[X]) ^ (r z - r x - 1))) eps (cdx r x z)
  simp only [LinearMap.toSpanSingleton_apply] at this
  rw [← this, hr.eps_cdx x z h, one_smul]

lemma ev_eps_pow' {x z : α} (h : x < z) :
    ev (fun w => eps w • (X - 1 : ℝ[X]) ^ w.deg) (cdx r x z) = (X - 1) ^ (r z - r x - 1) := by
  have := ev_eps_pow hr h 1
  simpa only [one_mul] using this

/-- The Chow polynomial of an interval is `Φ(1 + t, 2 t)`. -/
theorem chowH_eq_ev {x z : α} (hxz : x < z) : chowH r x z = ev hh (cdx r x z) := by
  revert hxz
  refine Ioo_right_induction (P := fun x z => x < z → chowH r x z = ev hh (cdx r x z)) ?_ x z
  intro x z ih hxz
  rw [show hh = fun w => eps w • (X - 1 : ℝ[X]) ^ w.deg + cop (fun u v => eps v • (hh u * (X - 1) ^ v.deg)) w from
    funext hh_right, ev_add_fun, ev_eps_pow' hr hxz, ← hr.coproduct, chowH_eq r hxz,
    sum_Ico_eq hxz, chowH_self, one_mul]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h1, h2⟩ := mem_Ioo.1 hy
  rw [ih y hy h1]
  have : (fun u => ev (fun v => eps v • (hh u * (X - 1 : ℝ[X]) ^ v.deg)) (cdx r y z)) =
      fun u => hh u * (X - 1 : ℝ[X]) ^ (r z - r y - 1) := funext fun u => ev_eps_pow hr h2 _
  rw [this]
  exact ev_map (LinearMap.mulRight ℝ ((X - 1 : ℝ[X]) ^ (r z - r y - 1))) hh _

/-- The recursion for the Chow function from the other side. -/
lemma chowH_eq_left {x z : α} (hxz : x < z) :
    chowH r x z = ∑ y ∈ Ioc x z, (X - 1) ^ (r y - r x - 1) * chowH r y z := by
  rw [chowH_eq_ev hr hxz, show hh = fun w => eps w • (X - 1 : ℝ[X]) ^ w.deg +
    cop (fun u v => eps u • ((X - 1) ^ u.deg * hh v)) w from funext hh_left, ev_add_fun, ev_eps_pow' hr hxz, ← hr.coproduct,
    sum_Ioc_eq hxz, chowH_self, mul_one]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h1, h2⟩ := mem_Ioo.1 hy
  rw [chowH_eq_ev hr h2]
  have h3 : (fun u => ev (fun v => eps u • ((X - 1 : ℝ[X]) ^ u.deg * hh v)) (cdx r y z)) =
      fun u => eps u • (ev hh (cdx r y z) * (X - 1 : ℝ[X]) ^ u.deg) := by
    funext u
    have := ev_map (LinearMap.mulLeft ℝ ((X - 1 : ℝ[X]) ^ u.deg)) hh (cdx r y z)
    simp only [LinearMap.mulLeft_apply] at this
    rw [ev_smul_fun, ← this, mul_comm]
  rw [h3, ev_eps_pow hr h1, mul_comm]

open scoped Classical in
/-- `ε' · H = -1`. -/
theorem epsBar_mul_chowH {x z : α} (h : x ≤ z) :
    ∑ y ∈ Icc x z, epsBar r x y * chowH r y z = if x = z then -1 else 0 := by
  rcases h.eq_or_lt with rfl | h
  · simp [epsBar]
  · rw [ite_eq_right h.ne, ← Ioc_insert_left h.le, sum_insert (by simp), epsBar, ite_eq_left rfl, chowH_eq_left hr h]
    have e : ∑ y ∈ Ioc x z, epsBar r x y * chowH r y z = ∑ y ∈ Ioc x z, (X - 1) ^ (r y - r x - 1) * chowH r y z :=
      sum_congr rfl fun y hy => by rw [epsBar_ne r (mem_Ioc.1 hy).1.ne]
    rw [e]
    ring

/-- The toric `g`-polynomials are the left Kazhdan–Lusztig–Stanley function: `g^rev = g · ε`. -/
theorem toricG_rev {x z : α} (h : x ≤ z) :
    reflect (r z - r x) (toricG r x z) = ∑ y ∈ Icc x z, toricG r x y * (X - 1) ^ (r z - r y) := by
  classical
  rcases h.eq_or_lt with rfl | h
  · simp
  have h0 := hr.mono h
  have h1 := (toricG_eq_gam hr x z h).2
  rw [hat, show r z - r x - 1 + 1 = r z - r x by omega, toricH] at h1
  rw [← Ico_insert_right h.le, sum_insert (by simp), Nat.sub_self, pow_zero, mul_one]
  have h2 : ∑ y ∈ Ico x z, toricG r x y * (X - 1 : ℝ[X]) ^ (r z - r y) =
      (X - 1) * ∑ y ∈ Ico x z, toricG r x y * (X - 1) ^ (r z - r y - 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have := hr.mono (mem_Ico.1 hy).2
    obtain ⟨k, hk⟩ : ∃ k, r z - r y = k + 1 := ⟨r z - r y - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]; ring
  rw [h2]; linear_combination h1

/-- The degree condition for the left Kazhdan–Lusztig–Stanley function. -/
theorem toricG_degree {x z : α} (h : x < z) (i : ℕ) (hi : r z - r x ≤ 2 * i) : (toricG r x z).coeff i = 0 := by
  have h0 := hr.mono h
  rw [(toricG_eq_gam hr x z h).1]
  exact Lo_gam_cdx hr h i (by omega)

/-- The value of the left augmented Chow function on a word. -/
noncomputable def augW (w : W) : ℝ[X] := gam w + X * hh w + X * cop (fun u v => gam u * hh v) w

omit hr in
lemma augW_one : augW W.one = 1 + X := by simp [augW, hh]

omit hr in
lemma augW_c (w : W) : augW (c w) = (1 + X) * augW w + gam (d w) := by
  have h1 : cop (fun x y => gam x * hh (c y)) w = (1 + X) * cop (fun u v => gam u * hh v) w := by
    rw [← cop_const_mul]; exact cop_congr _ fun x y _ => by rw [hh]; ring
  rw [augW, augW, cop_c, h1, gam_c]
  simp only [hh, smul_eq_C_mul, map_ofNat]; ring

omit hr in
lemma augW_d (w : W) : augW (d w) = 2 * X * augW w + (1 + X) * gam (d w) := by
  have h1 : cop (fun x y => gam x * hh (d y)) w = 2 * X * cop (fun u v => gam u * hh v) w := by
    rw [← cop_const_mul]; exact cop_congr _ fun x y _ => by rw [hh]; ring
  rw [augW, augW, cop_d, h1, gam_c]
  simp only [hh]; ring

/-- **The left augmented Chow polynomial in terms of the `cd`-index** (Theorem 6.1 of Faustini, Ferroni and
Piazza, for the dual poset). -/
theorem leftAug_eq_ev {x z : α} (hxz : x < z) : leftAug r x z = ev augW (cdx r x z) := by
  classical
  have h1 : ∀ y, x ≤ y → y ≤ z → ∑ w ∈ Icc y z, (X - 1 : ℝ[X]) ^ (r w - r y) * chowH r w z =
      if y = z then 1 else X * chowH r y z := by
    intro y _ hy
    rcases hy.eq_or_lt with rfl | hy
    · simp
    rw [ite_eq_right hy.ne, ← Ioc_insert_left hy.le, sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
    have h2 : ∑ w ∈ Ioc y z, (X - 1 : ℝ[X]) ^ (r w - r y) * chowH r w z = (X - 1) * chowH r y z := by
      rw [chowH_eq_left hr hy, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      have := hr.mono (mem_Ioc.1 hw).1
      obtain ⟨k, hk⟩ : ∃ k, r w - r y = k + 1 := ⟨r w - r y - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]; ring
    rw [h2]; ring
  have h2 : leftAug r x z = ∑ y ∈ Icc x z, toricG r x y * if y = z then 1 else X * chowH r y z := by
    have h3 : ∀ w ∈ Icc x z, reflect (r w - r x) (toricG r x w) * chowH r w z =
        ∑ y ∈ Icc x w, toricG r x y * ((X - 1) ^ (r w - r y) * chowH r w z) := fun w hw => by
      rw [toricG_rev hr (mem_Icc.1 hw).1, sum_mul]
      exact sum_congr rfl fun y _ => mul_assoc _ _ _
    rw [leftAug, sum_congr rfl h3]
    rw [sum_comm' (t' := Icc x z) (s' := fun y => Icc y z) (by
      intro w y; simp only [mem_Icc]
      exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1, h.2.2.trans h.1.2⟩, fun h => ⟨⟨h.2.1.trans h.1.1, h.1.2⟩, h.2.1, h.1.1⟩⟩)]
    refine sum_congr rfl fun y hy => ?_
    rw [← mul_sum, h1 y (mem_Icc.1 hy).1 (mem_Icc.1 hy).2]
  rw [h2, sum_Icc_eq hxz, ite_eq_right hxz.ne, ite_eq_left rfl, toricG_self, one_mul, mul_one]
  have h4 : ev augW (cdx r x z) = ev gam (cdx r x z) + X * ev hh (cdx r x z) +
      X * ev (cop fun u v => gam u * hh v) (cdx r x z) := by
    have e1 := ev_map (LinearMap.mulLeft ℝ (X : ℝ[X])) hh (cdx r x z)
    have e2 := ev_map (LinearMap.mulLeft ℝ (X : ℝ[X])) (cop fun u v => gam u * hh v) (cdx r x z)
    simp only [LinearMap.mulLeft_apply] at e1 e2
    rw [e1, e2, ← ev_add_fun, ← ev_add_fun]; rfl
  rw [h4, ← hr.coproduct, (toricG_eq_gam hr x z hxz).1, chowH_eq_ev hr hxz, mul_sum,
    add_comm (X * ev hh (cdx r x z))]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h5, h6⟩ := mem_Ioo.1 hy
  rw [ite_eq_right h6.ne, (toricG_eq_gam hr x y h5).1, chowH_eq_ev hr h6]
  have h7 : (fun u => ev (fun v => gam u * hh v) (cdx r y z)) = fun u => gam u * ev hh (cdx r y z) := by
    funext u; exact (ev_map (LinearMap.mulLeft ℝ (gam u)) hh _).symm
  have h8 := ev_map (LinearMap.mulRight ℝ (ev hh (cdx r y z))) gam (cdx r x y)
  simp only [LinearMap.mulRight_apply] at h8
  rw [h7, ← h8]; ring

end eul

/-! ### Duality -/

section dual

variable {β : Type*} [PartialOrder β] [LocallyFiniteOrder β] (f : α → β) (hle : ∀ a b, f a ≤ f b ↔ b ≤ a)
  {r : α → ℕ} {s : β → ℕ} {R : ℕ} (hk : ∀ a, s (f a) + r a = R) (hf : Function.Surjective f)
include hle hk hf

lemma dual_inj : Function.Injective f := fun a b h => le_antisymm ((hle b a).1 h.ge) ((hle a b).1 h.le)

lemma sum_dual {N : Type*} [AddCommMonoid N] (S : Finset α) (T : Finset β) (h : ∀ a, f a ∈ T ↔ a ∈ S) (F : β → N) :
    ∑ b ∈ T, F b = ∑ a ∈ S, F (f a) := by
  symm
  refine sum_bij (fun a _ => f a) (fun a ha => (h a).2 ha) (fun a _ b _ e => dual_inj f hle hk hf e) ?_ fun _ _ => rfl
  intro b hb
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨a, (h a).1 hb, rfl⟩

lemma dual_lt (a b : α) : f a < f b ↔ b < a := by rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]

lemma IsEulerian.dual (hr : IsEulerian r) : IsEulerian s where
  mono x y h := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    have := hr.mono ((dual_lt f hle hk hf a b).1 h)
    have := hk a; have := hk b; omega
  cov x y h := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    have h1 : b ⋖ a := ⟨(dual_lt f hle hk hf a b).1 h.1, fun c h2 h3 =>
      h.2 ((dual_lt f hle hk hf a c).2 h3) ((dual_lt f hle hk hf c b).2 h2)⟩
    have := hr.cov _ _ h1
    have := hk a; have := hk b; omega
  alt x y h := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    have h1 := hr.alt b a ((dual_lt f hle hk hf a b).1 h)
    rw [sum_dual f hle hk hf (Icc b a) _ (fun c => by rw [mem_Icc, mem_Icc, hle, hle, and_comm])]
    have h2 : ∀ c ∈ Icc b a, (-1 : ℝ) ^ s (f c) = (-1) ^ R * (-1) ^ r c := fun c _ => by
      have h3 : (-1 : ℝ) ^ r c * (-1) ^ r c = 1 := by rw [← mul_pow]; simp
      rw [← hk c, pow_add, mul_assoc, h3, mul_one]
    rw [sum_congr rfl h2, ← mul_sum, h1, mul_zero]

/-- The right Kazhdan–Lusztig–Stanley function is the toric `g`-polynomial of the dual poset. -/
theorem rightG_eq_dual (x z : α) (h : x ≤ z) : rightG r x z = toricG s (f z) (f x) := by
  revert h
  refine Ioo_left_induction (P := fun x z => x ≤ z → rightG r x z = toricG s (f z) (f x)) ?_ x z
  intro x z ih h
  rcases h.eq_or_lt with rfl | h
  · simp
  rw [rightG_eq r h, toricG_eq s ((dual_lt f hle hk hf z x).2 h), toricH,
    sum_dual f hle hk hf (Ioc x z) _ (fun c => by rw [mem_Ico, mem_Ioc, hle, dual_lt f hle hk hf, and_comm])]
  have h1 := hk x; have h2 := hk z
  rw [show s (f x) - s (f z) - 1 = r z - r x - 1 by omega]
  · congr 2
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨h3, h4⟩ := mem_Ioc.1 hy
    have h5 := hk y
    rw [show s (f x) - s (f y) - 1 = r y - r x - 1 by omega]
    rcases h4.eq_or_lt with rfl | h4
    · simp
    · rw [ih y (mem_Ioo.2 ⟨h3, h4⟩) h4.le]

lemma chowH_dual (hr : IsEulerian r) (x z : α) (h : x ≤ z) : chowH s (f z) (f x) = chowH r x z := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have hs := IsEulerian.dual f hle hk hf hr
  rw [chowH_eq_ev hs ((dual_lt f hle hk hf z x).2 h), chowH_eq_ev hr h, cdx_dual f hle hr hk hf x z h, ev_revCD]
  exact congrArg (fun B => ev B _) (funext hh_rev)

/-- The right augmented Chow polynomial is the left augmented Chow polynomial of the dual poset. -/
theorem rightAug_eq_dual (hr : IsEulerian r) (x z : α) : rightAug r x z = leftAug s (f z) (f x) := by
  rw [rightAug, leftAug, sum_dual f hle hk hf (Icc x z) _ (fun c => by rw [mem_Icc, mem_Icc, hle, hle, and_comm])]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h3, h4⟩ := mem_Icc.1 hy
  have h1 := hk y; have h2 := hk z
  rw [chowH_dual f hle hk hf hr x y h3, rightG_eq_dual f hle hk hf y z h4, mul_comm,
    show s (f y) - s (f z) = r z - r y by omega]

end dual

end AugmentedChowSimplexMinimum
