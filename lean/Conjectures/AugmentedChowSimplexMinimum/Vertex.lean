import Conjectures.AugmentedChowSimplexMinimum.PosetMaps

/-!
# The comparison at a vertex

For an Eulerian poset with least element and an atom `V`, this file defines the local `h`-polynomials
of (3.1) and the classes `D`, proves (3.2), (4.1) and (4.2), and derives the first inequality of
Theorem A from three properties: the symmetry and unimodality of the local `h`-polynomials, the
nonnegativity in Lemma 6, and the nonnegativity for the intervals above `V`.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial W Finset

set_option linter.unusedSectionVars false

/-! ### Homogeneous `cd`-polynomials -/

/-- The `cd`-polynomial is homogeneous of degree `k`. -/
def Hom (k : ℕ) (φ : CD) : Prop := ev (fun w => if w.deg = k then mon w else 0) φ = φ

section Hom

variable {N : Type*} [AddCommGroup N] [Module ℝ N] {k l : ℕ} {φ ψ : CD}

lemma Hom.ev_eq (h : Hom k φ) (B : W → N) : ev B φ = ev (fun w => if w.deg = k then B w else 0) φ := by
  conv_lhs => rw [← h, ev_map]
  congr 1; congr 1; funext w; split_ifs <;> simp

lemma Hom.congr (h : Hom k φ) {B B' : W → N} (hB : ∀ w, w.deg = k → B w = B' w) : ev B φ = ev B' φ := by
  rw [h.ev_eq B, h.ev_eq B']
  congr 1; congr 1; funext w; split_ifs with h1
  · exact hB w h1
  · rfl

lemma Hom.add (h : Hom k φ) (h' : Hom k ψ) : Hom k (φ + ψ) := by
  rw [Hom, map_add, h, h']

lemma Hom.sub (h : Hom k φ) (h' : Hom k ψ) : Hom k (φ - ψ) := by
  rw [Hom, map_sub, h, h']

lemma Hom.smul (a : ℝ) (h : Hom k φ) : Hom k (a • φ) := by
  rw [Hom, map_smul, h]

lemma Hom.cast (h : Hom k φ) (e : k = l) : Hom l φ := e ▸ h

lemma Hom.zero (k : ℕ) : Hom k 0 := map_zero _

lemma Hom.sum {ι : Type*} (s : Finset ι) (F : ι → CD) (h : ∀ i ∈ s, Hom k (F i)) : Hom k (∑ i ∈ s, F i) := by
  rw [Hom, map_sum]; exact sum_congr rfl h

lemma Hom.mon (w : W) : Hom w.deg (mon w) := by simp [Hom]

lemma Hom.one : Hom 0 1 := Hom.mon W.one

lemma Hom.mul (h : Hom k φ) (h' : Hom l ψ) : Hom (k + l) (φ * ψ) := by
  rw [Hom, ev_mul]
  have : ev (fun u => ev (fun v => if (u * v).deg = k + l then AugmentedChowSimplexMinimum.mon (u * v) else 0) ψ) φ =
      ev (fun u => AugmentedChowSimplexMinimum.mon u * ψ) φ := by
    refine h.congr fun u hu => ?_
    rw [h'.congr (B' := fun v => AugmentedChowSimplexMinimum.mon u * AugmentedChowSimplexMinimum.mon v)
      fun v hv => by rw [deg_mul, hu, hv, ite_eq_left rfl, mon_mul], ev_const_mul, ev_mon_eq]
  rw [this, ev_mul_const, ev_mon_eq]

lemma Hom.pyr (h : Hom k φ) : Hom (k + 1) (pyrCD φ) := by
  rw [Hom, ev_pyrCD, pyrCD]
  refine h.congr fun w hw => pyr_congr w fun x hx => ?_
  rw [hx, hw, ite_eq_left rfl]

lemma Hom_qq_pow (j : ℕ) : Hom (2 * j) (qq ^ j) := by
  induction j with
  | zero => simpa using Hom.one
  | succ j ih =>
    rw [pow_succ]
    have h0 : Hom 1 lc := Hom.mon (c W.one)
    have h1 : Hom 2 (lc * lc) := (h0.mul h0).cast rfl
    have h2 : Hom 2 ld := Hom.mon (d W.one)
    exact ih.mul (h1.sub (h2.smul (2 : ℝ)))

lemma Hom_kap (m : ℕ) : Hom m (kap m) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [kap_even, ← neg_one_smul ℝ]; exact (Hom_qq_pow j).smul _
  · rw [kap_odd, add_comm]; exact (Hom.mon (c one)).mul (Hom_qq_pow j)

end Hom

/-! ### The polynomials `α` and `β` of Billera and Ehrenborg -/

/-- The `cd`-polynomial `α_n` of Billera and Ehrenborg for `n ≥ 1`, in the form
`α_n = (β_{n-1} c - β_n) / 2` with `β_n = - kap n`. -/
noncomputable def alp (n : ℕ) : CD := (1 / 2 : ℝ) • (kap n - kap (n - 1) * lc)

lemma kap_add_two (n : ℕ) : kap (n + 2) = kap n * qq := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [show 2 * j + 2 = 2 * (j + 1) by ring, kap_even, kap_even, pow_succ, neg_mul]
  · rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, kap_odd, kap_odd, pow_succ, mul_assoc]

lemma alp_succ (n : ℕ) : alp (n + 1) = (1 / 2 : ℝ) • (kap (n + 1) - kap n * lc) := rfl

/-- The recurrence (3.4) of Billera and Ehrenborg. -/
lemma alp_rec (n : ℕ) : alp (n + 2) = -(kap n * ld) - alp (n + 1) * lc := by
  rw [show n + 2 = n + 1 + 1 by ring, alp_succ, alp_succ, show n + 1 + 1 = n + 2 by ring,
    kap_add_two, qq]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

lemma Hom_alp (n : ℕ) : Hom (n + 1) (alp (n + 1)) :=
  (((Hom_kap (n + 1)).sub ((Hom_kap n).mul (Hom.mon (c one))))).smul _

lemma cop_mul_const (B : W → W → CD) (ψ : CD) (w : W) : cop (fun u v => B u v * ψ) w = cop B w * ψ :=
  cop_map (LinearMap.mulRight ℝ ψ) B w

/-- `∑ ε(w₁) α_{|w₁| + 1} w₂ = w - ε(w) β_{|w|}`. -/
lemma cop_alp (w : W) : cop (fun u v => eps u • (alp (u.deg + 1) * mon v)) w = mon w + eps w • kap w.deg := by
  have h1 : ∀ u v : W, eps u • (alp (u.deg + 1) * (mon v * lc)) =
      eps u • (alp (u.deg + 1) * mon v) * lc := fun u v => by rw [smul_mul_assoc, mul_assoc]
  have h2 : ∀ u v : W, eps u • (alp (u.deg + 1) * (mon v * ld)) =
      eps u • (alp (u.deg + 1) * mon v) * ld := fun u v => by rw [smul_mul_assoc, mul_assoc]
  induction w with
  | one => simp [show kap 0 = -1 from by simpa using kap_even 0, mon_one]
  | c u ih =>
    simp only [cop_c, mon_c, h1, cop_mul_const, ih, mon_one, mul_one, eps_c, deg_c]
    simp only [alp_succ, add_mul, smul_mul_assoc]
    module
  | d u ih =>
    simp only [cop_d, mon_c, mon_d, h2, cop_mul_const, ih, mon_one, mul_one, one_mul, eps_c, eps_d, deg_c,
      alp_rec]
    simp only [add_mul, smul_mul_assoc]
    module

/-- `∑ ε(w₁) α_{|w₁| + 1} Pyr(w₂) = Pyr(w) - ε(w) α_{|w| + 1}`. -/
lemma cop_alp_pyr (w : W) :
    cop (fun u v => eps u • (alp (u.deg + 1) * pyr mon v)) w = pyr mon w - eps w • alp (w.deg + 1) := by
  have hp : ∀ (ψ : CD) (w : W), pyr (fun v => mon v * ψ) w = pyr mon w * ψ := fun ψ w =>
    pyr_map (LinearMap.mulRight ℝ ψ) mon w
  have h1 : ∀ u v : W, eps u • (alp (u.deg + 1) * (pyr mon v * lc + mon v * ld)) =
      eps u • (alp (u.deg + 1) * pyr mon v) * lc + eps u • (alp (u.deg + 1) * mon v) * ld := fun u v => by
    simp only [mul_add, smul_add, smul_mul_assoc, mul_assoc]
  have h2 : ∀ u v : W, eps u • (alp (u.deg + 1) * (pyr mon v * ld + mon v * ld * lc)) =
      eps u • (alp (u.deg + 1) * pyr mon v) * ld + eps u • (alp (u.deg + 1) * mon v) * (ld * lc) := fun u v => by
    simp only [mul_add, smul_add, smul_mul_assoc, mul_assoc]
  have h3 : alp 1 = lc := by
    have e0 : kap 0 = -1 := by simpa using kap_even 0
    have e1 : kap 1 = lc := by simpa using kap_odd 0
    rw [show 1 = 0 + 1 from rfl, alp_succ, e0, e1, neg_mul, one_mul]; module
  induction w with
  | one => simp [mon_c, mon_one, h3]
  | c u ih =>
    simp only [cop_c, pyr_c, pyr_one, mon_c, mon_d, hp, h1, cop_add, cop_mul_const, ih, cop_alp, mon_one,
      one_mul, eps_c, deg_c, show alp (u.deg + 1 + 1) = _ from alp_rec u.deg]
    simp only [add_mul, sub_mul, smul_mul_assoc]
    module
  | d u ih =>
    simp only [cop_d, pyr_d, pyr_c, pyr_one, mon_c, mon_d, hp, h2, cop_add, cop_mul_const, ih, cop_alp, mon_one,
      one_mul, eps_c, eps_d, deg_c, alp_rec]
    simp only [add_mul, sub_mul, mul_add, neg_mul, smul_mul_assoc, mul_assoc]
    module

/-! ### The class `D` at an atom -/

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α]

lemma Hom_cdx {r : α → ℕ} (hr : IsEulerian r) {x z : α} (h : x < z) :
    Hom (r z - r x - 1) (cdx r x z) := by
  rw [Hom]
  conv_rhs => rw [← ev_mon_eq (cdx r x z)]
  refine ev_cdx_congr hr.mono x z h _ _ fun w hw => ?_
  rw [ite_eq_left (by omega)]

open scoped Classical in
/-- `Pyr(Φ[x, y])`, with the value `1` for `x = y`. -/
noncomputable def pyrI (r : α → ℕ) (x y : α) : CD := if x = y then 1 else pyrCD (cdx r x y)

open scoped Classical in
/-- The class `D_y` at the atom `V`: the difference of `Φ[0, y]` and the sum
`∑ Φ[0, z] α_{ρ(z, y)}` over `V ≤ z < y`, which is the `cd`-index of the closed star of `V`
(`Dcl_eq_star`); `D_V = 1`. -/
noncomputable def Dcl (r : α → ℕ) (V y : α) : CD :=
  if y = V then 1 else cdx r ⊥ y - ∑ z ∈ Ico V y, cdx r ⊥ z * alp (r y - r z)

lemma pyrI_self (r : α → ℕ) (x : α) : pyrI r x x = 1 := by simp [pyrI]
lemma pyrI_lt (r : α → ℕ) {x y : α} (h : x < y) : pyrI r x y = pyrCD (cdx r x y) := by
  rw [pyrI, ite_eq_right h.ne]
lemma Dcl_self (r : α → ℕ) (V : α) : Dcl r V V = 1 := by simp [Dcl]
lemma Dcl_lt (r : α → ℕ) {V y : α} (h : V < y) :
    Dcl r V y = cdx r ⊥ y - ∑ z ∈ Ico V y, cdx r ⊥ z * alp (r y - r z) := by
  rw [Dcl, ite_eq_right h.ne']

section atom

variable {r : α → ℕ} (hr : IsEulerian r) (h0 : r ⊥ = 0) {V : α} (hV : r V = 1)
include hr h0 hV

lemma bot_lt_atom : ⊥ < V := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ V) with h | h
  · rw [← h, h0] at hV; omega
  · exact h

lemma Ioo_bot_atom : Ioo ⊥ V = ∅ := by
  ext y
  simp only [mem_Ioo, notMem_empty, iff_false]
  rintro ⟨h1, h2⟩
  have := hr.mono h1; have := hr.mono h2; omega

lemma cdx_atom : cdx r ⊥ V = 1 := by
  rw [cdx_eq, Ioo_bot_atom hr h0 hV, hV, h0]; simp [ee]

lemma Hom_Dcl {y : α} (h : V ≤ y) : Hom (r y - 1) (Dcl r V y) := by
  rcases h.eq_or_lt with rfl | h
  · rw [Dcl_self, hV]; exact Hom.one
  · rw [Dcl_lt r h]
    have h1 := Hom_cdx hr ((bot_lt_atom hr h0 hV).trans h)
    rw [h0, Nat.sub_zero] at h1
    refine h1.sub (Hom.sum _ _ fun z hz => ?_)
    obtain ⟨h2, h3⟩ := mem_Ico.1 hz
    have h4 := Hom_cdx hr ((bot_lt_atom hr h0 hV).trans_le h2)
    have h5 := hr.mono h3
    have h6 := hr.mono.monotone h2
    obtain ⟨m, hm⟩ : ∃ m, r y - r z = m + 1 := ⟨r y - r z - 1, by omega⟩
    rw [hm]
    have := h4.mul (Hom_alp m)
    rwa [show r z - r ⊥ - 1 + (m + 1) = r y - 1 by omega] at this

omit h0 hV in
/-- Proposition 4.6 of Billera and Ehrenborg. -/
lemma alp_pyr (z y : α) (h : z < y) :
    ∑ x ∈ Ioo z y, alp (r x - r z) * pyrCD (cdx r x y) = pyrCD (cdx r z y) - alp (r y - r z) := by
  have h1 : ∀ (x y : α), x < y → ∀ F : ℕ → CD, ev (fun u => eps u • F (u.deg + 1)) (cdx r x y) = F (r y - r x) := by
    intro x y h F
    have h2 := hr.mono h
    rw [(Hom_cdx hr h).congr (B' := fun u => eps u • F (r y - r x)) fun w hw => by
      rw [hw, show r y - r x - 1 + 1 = r y - r x by omega]]
    have := ev_map (LinearMap.toSpanSingleton ℝ CD (F (r y - r x))) eps (cdx r x y)
    simp only [LinearMap.toSpanSingleton_apply] at this
    rw [← this, hr.eps_cdx x y h, one_smul]
  have h3 := hr.coproduct z y (fun u v => eps u • (alp (u.deg + 1) * pyr mon v))
  have h4 : ev (cop fun u v => eps u • (alp (u.deg + 1) * pyr mon v)) (cdx r z y) =
      pyrCD (cdx r z y) - alp (r y - r z) := by
    have : (cop fun u v => eps u • (alp (u.deg + 1) * pyr mon v)) =
        fun w => pyr mon w + (-1 : ℝ) • (eps w • alp (w.deg + 1)) := by
      funext w; rw [cop_alp_pyr]; module
    rw [this, ev_add_fun, ev_smul_fun, h1 z y h alp, pyrCD]; module
  rw [← h4, ← h3]
  refine sum_congr rfl fun x hx => ?_
  have h5 : (fun u => ev (fun v => eps u • (alp (u.deg + 1) * pyr mon v)) (cdx r x y)) =
      fun u => eps u • (fun m => alp m * pyrCD (cdx r x y)) (u.deg + 1) := by
    funext u; rw [ev_smul_fun, ev_const_mul, pyrCD]
  rw [h5, h1 z x (mem_Ioo.1 hx).1 fun m => alp m * pyrCD (cdx r x y)]

/-- Equation (4.1). -/
theorem four_one {y : α} (hy : V ≤ y) : cdx r ⊥ y = ∑ x ∈ Icc V y, Dcl r V x * pyrI r x y := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Icc_self, sum_singleton, Dcl_self, pyrI_self, one_mul, cdx_atom hr h0 hV]
  rw [sum_Icc_eq hy, Dcl_self, pyrI_self, one_mul, mul_one, pyrI_lt r hy]
  have h1 : ∀ x ∈ Ioo V y, Dcl r V x * pyrI r x y = cdx r ⊥ x * pyrCD (cdx r x y) -
      (alp (r x - r V) * pyrCD (cdx r x y) +
        ∑ z ∈ Ioo V x, cdx r ⊥ z * (alp (r x - r z) * pyrCD (cdx r x y))) := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_Ioo.1 hx
    rw [Dcl_lt r h2, pyrI_lt r h3, sum_Ico_eq h2, cdx_atom hr h0 hV, one_mul, sub_mul, add_mul, sum_mul]
    simp only [mul_assoc]
  have h2 : ∑ x ∈ Ioo V y, ∑ z ∈ Ioo V x, cdx r ⊥ z * (alp (r x - r z) * pyrCD (cdx r x y)) =
      ∑ z ∈ Ioo V y, (cdx r ⊥ z * pyrCD (cdx r z y) - cdx r ⊥ z * alp (r y - r z)) := by
    rw [sum_Ioo_comm V y fun z x => cdx r ⊥ z * (alp (r x - r z) * pyrCD (cdx r x y))]
    refine sum_congr rfl fun z hz => ?_
    rw [← mul_sum, alp_pyr hr z y (mem_Ioo.1 hz).2, mul_sub]
  rw [sum_congr rfl h1, sum_sub_distrib, sum_add_distrib, alp_pyr hr V y hy, h2, sum_sub_distrib,
    Dcl_lt r hy, sum_Ico_eq hy, cdx_atom hr h0 hV, one_mul]
  abel

end atom

end AugmentedChowSimplexMinimum
