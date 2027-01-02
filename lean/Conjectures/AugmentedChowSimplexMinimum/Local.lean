import Conjectures.AugmentedChowSimplexMinimum.Vertex

/-!
# Local `h`-polynomials at an atom: Lemmas 4 and 5
-/

namespace AugmentedChowSimplexMinimum

open Polynomial W Finset

set_option linter.unusedSectionVars false

/-- The word `w` acting on the polynomials on the right is a module action. -/
lemma act_mul (p : ℕ) (f : ℝ[X]) (u v : W) : act p f (u * v) = act (p + u.deg) (act p f u) v := by
  induction v with
  | one => rfl
  | c v ih => rw [mul_c, act_c, act_c, ih, deg_mul, add_assoc]
  | d v ih => rw [mul_d, act_d, act_d, ih, deg_mul, add_assoc]

lemma gam_mul (u v : W) : gam (u * v) = act u.deg (gam u) v := by
  rw [gam, act_mul, zero_add]; rfl

lemma ev_swap {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → W → N) (φ ψ : CD) :
    ev (fun w => ev (fun u => B u w) φ) ψ = ev (fun u => ev (B u) ψ) φ := by
  refine CD.induction (P := fun ψ => ev (fun w => ev (fun u => B u w) φ) ψ =
    ev (fun u => ev (B u) ψ) φ) ψ (fun w => by simp only [ev_mon]) ?_ ?_
  · intro a b h1 h2; simp only [map_add, h1, h2, ev_add_fun]
  · intro a b h1; simp only [map_smul, h1, ev_smul_fun]

lemma pyr_ev {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → W → N) (φ : CD) (w : W) :
    pyr (fun w => ev (fun u => B u w) φ) w = ev (fun u => pyr (B u) w) φ := by
  refine CD.induction (P := fun φ => pyr (fun w => ev (fun u => B u w) φ) w =
    ev (fun u => pyr (B u) w) φ) φ (fun u => by simp only [ev_mon]) ?_ ?_
  · intro a b h1 h2; simp only [map_add, pyr_add, h1, h2]
  · intro a b h1; simp only [map_smul, ← h1]; exact pyr_map (a • (LinearMap.id : N →ₗ[ℝ] N)) _ w

/-- Evaluation of a product in which the left factor is homogeneous. -/
lemma ev_gam_mul {k : ℕ} {φ : CD} (hφ : Hom k φ) (ψ : CD) :
    ev gam (φ * ψ) = ev (act k (ev gam φ)) ψ := by
  rw [ev_mul]
  have h1 : ∀ v, act k (ev gam φ) v = ev (fun u => act k (gam u) v) φ := fun v => by
    rw [act_eq_actL, ev_map]; simp only [act_eq_actL]
  rw [funext h1, ev_swap (fun u v => act k (gam u) v)]
  refine hφ.congr fun u hu => ?_
  rw [← hu]; simp only [gam_mul]

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

open scoped Classical in
/-- `t ^ (dim y - dim x) g(y / x)(1 / t)`, with the value `1` for `x = y`. -/
noncomputable def ghat (r : α → ℕ) (x y : α) : ℝ[X] :=
  if x = y then 1 else hat (r y - r x - 1) (toricG r x y)

@[simp] lemma ghat_self (r : α → ℕ) (x : α) : ghat r x x = 1 := by simp [ghat]
lemma ghat_lt (r : α → ℕ) {x y : α} (h : x < y) : ghat r x y = hat (r y - r x - 1) (toricG r x y) := by
  rw [ghat, ite_eq_right h.ne]

variable [OrderBot α]

open scoped Classical in
/-- The local `h`-polynomials at the element `V`, defined recursively by equation (3.1). -/
noncomputable def locH (r : α → ℕ) (V y : α) : ℝ[X] :=
  ∑ F ∈ Ico ⊥ y with ¬ V ≤ F, toricG r ⊥ F * (X - 1) ^ (r y - r F - 1) -
    ∑ x ∈ (Ico V y).attach, locH r V x.1 * ghat r x.1 y
termination_by #(Ico V y)
decreasing_by
  have hy := mem_Ico.1 x.2
  refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · have := mem_Ico.1 hw; exact mem_Ico.2 ⟨this.1, this.2.trans hy.2⟩
  · exact lt_irrefl _ (mem_Ico.1 (h x.2)).2

open scoped Classical in
/-- Equation (3.1). -/
theorem three_one (r : α → ℕ) {V y : α} (hy : V ≤ y) :
    ∑ F ∈ Ico ⊥ y with ¬ V ≤ F, toricG r ⊥ F * (X - 1) ^ (r y - r F - 1) =
      ∑ x ∈ Icc V y, locH r V x * ghat r x y := by
  have h1 : ∑ x ∈ Icc V y, locH r V x * ghat r x y =
      locH r V y + ∑ x ∈ Ico V y, locH r V x * ghat r x y := by
    rw [← Ico_insert_right hy, sum_insert (by simp), ghat_self, mul_one]
  rw [h1, locH, sum_attach (Ico V y) fun x => locH r V x * ghat r x y]
  abel

/-- `∇ℓ_x`, the truncation of `(1 - t) ℓ_x` in degrees at most `dim x / 2`. -/
noncomputable def nab (r : α → ℕ) (V x : α) : ℝ[X] := tr (r x - 1) ((1 - X) * locH r V x)

lemma Lo_nab (r : α → ℕ) (V x : α) : Lo (r x - 1) (nab r V x) := Lo_tr _ _

/-- A polynomial with `f = t ^ p f(1 / t)` satisfies `(1 - t) f = ∇ f - t ^ (p + 1) (∇ f)(1 / t)`. -/
lemma one_sub_X_mul_symm {p : ℕ} {f : ℝ[X]} (hd : f.natDegree ≤ p) (hf : reflect p f = f) :
    (1 - X) * f = tr p ((1 - X) * f) - hat p (tr p ((1 - X) * f)) := by
  have h1 : reflect (p + 1) ((1 - X) * f) = -((1 - X) * f) := by
    have := reflect_mul (1 - X : ℝ[X]) f (F := 1) (G := p) (by compute_degree) hd
    rw [add_comm p 1, this, hf, reflect_sub, reflect_one_X, reflect_one]; ring
  have hdeg : ((1 - X) * f).natDegree ≤ p + 1 := by
    refine natDegree_mul_le.trans ?_
    have : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    omega
  ext i
  have h2 := congrArg (fun q => coeff q i) h1
  simp only [coeff_reflect, coeff_neg] at h2
  rw [coeff_sub]
  by_cases hi : i ≤ p + 1
  · rw [revAt_le hi] at h2
    rw [coeff_hat _ hi, coeff_tr, coeff_tr]
    split_ifs with h3 h4 h4
    · omega
    · rw [sub_zero]
    · rw [h2]; ring
    · have : p + 1 - i = i := by omega
      rw [this] at h2; linarith
  · rw [hat, coeff_reflect, revAt_eq_self_of_lt (by omega), coeff_tr, ite_eq_right (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

lemma nab_symm {r : α → ℕ} {V x : α} (hd : (locH r V x).natDegree ≤ r x - 1)
    (hf : reflect (r x - 1) (locH r V x) = locH r V x) :
    (1 - X) * locH r V x = nab r V x - hat (r x - 1) (nab r V x) := one_sub_X_mul_symm hd hf

section atom

variable {r : α → ℕ} (hr : IsEulerian r) (h0 : r ⊥ = 0) {V : α} (hV : r V = 1)
include hr h0 hV

lemma r_pos {x : α} (h : V ≤ x) : 1 ≤ r x := hV ▸ hr.mono.monotone h

omit hV [OrderBot α] h0 in
lemma Lo_toricG {x y : α} (h : x < y) : Lo (r y - r x - 1) (toricG r x y) := by
  rw [toricG_eq r h]; exact Lo_tr _ _

/-- The value at the atom itself: `ℓ_V = 1`. -/
lemma locH_atom : locH r V V = 1 := by
  classical
  have h1 := three_one r (le_refl V)
  rw [Icc_self, sum_singleton, ghat_self, mul_one] at h1
  rw [← h1]
  have h2 : {F ∈ Ico ⊥ V | ¬ V ≤ F} = {(⊥ : α)} := by
    ext F
    simp only [mem_filter, mem_Ico, bot_le, true_and, mem_singleton]
    constructor
    · rintro ⟨h2, -⟩
      by_contra h3
      have : F ∈ Ioo ⊥ V := mem_Ioo.2 ⟨bot_lt_iff_ne_bot.2 h3, h2⟩
      rw [Ioo_bot_atom hr h0 hV] at this; simp at this
    · rintro rfl
      have := bot_lt_atom hr h0 hV
      exact ⟨this, this.not_ge⟩
  rw [h2, sum_singleton, toricG_self, hV, h0]; simp

lemma nab_atom : nab r V V = 1 := by
  rw [nab, locH_atom hr h0 hV, hV, mul_one]
  ext i
  rw [coeff_tr]
  split_ifs with h
  · have : i = 0 := by omega
    subst this; simp
  · rw [coeff_one, ite_eq_right (by omega)]

/-- **Lemma 4**, equation (3.2). -/
theorem three_two (hl : ∀ x, V ≤ x → (locH r V x).natDegree ≤ r x - 1 ∧
    reflect (r x - 1) (locH r V x) = locH r V x) {y : α} (hy : V ≤ y) :
    toricG r ⊥ y = ∑ x ∈ Icc V y, nab r V x * toricG r x y := by
  classical
  have hbV := bot_lt_atom hr h0 hV
  revert hy
  refine Ioo_right_induction (P := fun V' y => V' = V → V ≤ y →
    toricG r ⊥ y = ∑ x ∈ Icc V y, nab r V x * toricG r x y) ?_ V y rfl
  rintro V' y ih rfl hy
  rcases hy.eq_or_lt with rfl | hy
  · rw [Icc_self, sum_singleton, toricG_self, nab_atom hr h0 hV, mul_one,
      (toricG_eq_gam hr _ _ hbV).1, cdx_atom hr h0 hV, ev_one, gam_one]
  have hby := hbV.trans hy
  have ih' : ∀ z ∈ Ico V' y, toricG r ⊥ z = ∑ x ∈ Icc V' z, nab r V' x * toricG r x z := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Ico.1 hz
    rcases h1.eq_or_lt with rfl | h1
    · rw [Icc_self, sum_singleton, toricG_self, nab_atom hr h0 hV, mul_one,
        (toricG_eq_gam hr _ _ hbV).1, cdx_atom hr h0 hV, ev_one, gam_one]
    · exact ih z (mem_Ioo.2 ⟨h1, h2⟩) rfl h1.le
  have h1 : toricH r ⊥ y = ∑ x ∈ Icc V' y, locH r V' x * ghat r x y +
      ∑ x ∈ Ico V' y, nab r V' x * toricH r x y := by
    rw [toricH, ← sum_filter_add_sum_filter_not (Ico ⊥ y) (fun F => ¬ V' ≤ F), three_one r hy.le]
    congr 1
    have e1 : {F ∈ Ico ⊥ y | ¬ ¬ V' ≤ F} = Ico V' y := by
      ext F; simp only [mem_filter, mem_Ico, bot_le, true_and, not_not]; tauto
    rw [e1, sum_congr rfl fun z hz => by rw [ih' z hz, sum_mul]]
    simp only [toricH, mul_sum]
    rw [sum_comm' (t' := Ico V' y) (s' := fun x => Ico x y)]
    · simp only [mul_assoc]
    · intro z x
      simp only [mem_Ico, mem_Icc]
      exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1, h.2.2.trans_lt h.1.2⟩,
        fun h => ⟨⟨h.2.1.trans h.1.1, h.1.2⟩, h.2.1, h.1.1⟩⟩
  have h2 : (1 - X) * toricH r ⊥ y = ∑ x ∈ Icc V' y, (nab r V' x * toricG r x y -
      hat (r x - 1) (nab r V' x) * ghat r x y) := by
    rw [h1, mul_add, mul_sum, mul_sum]
    have e1 : ∀ s : Finset α, s = Icc V' y → ∑ x ∈ s, (1 - X) * (locH r V' x * ghat r x y) =
        ∑ x ∈ Icc V' y, (nab r V' x - hat (r x - 1) (nab r V' x)) * ghat r x y := by
      rintro _ rfl
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨e1, e2⟩ := hl x (mem_Icc.1 hx).1
      rw [← mul_assoc, nab_symm e1 e2]
    have e2 : ∑ x ∈ Ico V' y, (1 - X) * (nab r V' x * toricH r x y) =
        ∑ x ∈ Icc V' y, nab r V' x * (toricG r x y - ghat r x y) := by
      rw [← Ico_insert_right hy.le, sum_insert (by simp), toricG_self, ghat_self, sub_self, mul_zero,
        zero_add]
      refine sum_congr rfl fun x hx => ?_
      have h3 := (mem_Ico.1 hx).2
      rw [mul_left_comm, (toricG_eq_gam hr x y h3).2, ghat_lt r h3]
    rw [e1 _ rfl, e2, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [toricG_eq r hby, h2, map_sum, h0, Nat.sub_zero]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h3, h4⟩ := mem_Icc.1 hx
  have h5 := r_pos hr h0 hV h3
  have h6 := Hi_hat (Lo_nab r V' x)
  rcases h4.eq_or_lt with rfl | h4
  · rw [toricG_self, ghat_self, mul_one, mul_one, map_sub, tr_of_Lo (Lo_nab r V' x),
      tr_of_Hi (h6.mono (Nat.le_succ _)), sub_zero]
  · have h7 := hr.mono h4
    have h8 := Lo_toricG hr h4
    rw [map_sub, tr_of_Lo (((Lo_nab r V' x).mul h8).mono (by omega)), ghat_lt r h4,
      tr_of_Hi ((h6.mul (Hi_hat h8)).mono (by omega)), sub_zero]

/-- The term of (4.2) for `V ≤ z ≤ x`. -/
lemma Rterm {z x : α} (h : z < x) (p : ℕ) (f : ℝ[X]) :
    tr (p + (r x - r z - 1) + 1) (f * ghat r z x) = ev (Af p f) (cdx r z x) := by
  have e : ghat r z x = ev hgam (cdx r z x) := by
    rw [ghat_lt r h, (toricG_eq_gam hr z x h).1, ← hatL_apply, ev_map]
    refine ev_cdx_congr hr.mono z x h _ _ fun w hw => ?_
    rw [hgam, hatL_apply, show r x - r z - 1 = w.deg by omega]
  rw [e]
  have := ev_map ((tr (p + (r x - r z - 1) + 1)).comp (LinearMap.mulLeft ℝ f)) hgam (cdx r z x)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
  rw [this]
  refine ev_cdx_congr hr.mono z x h _ _ fun w hw => ?_
  rw [Af, show r x - r z - 1 = w.deg by omega]

/-- The coproduct form of the left sides of (2.2) and (5.2), for one element `x`. -/
lemma act_tr_ev {z x : α} (h : z < x) (p : ℕ) (f : ℝ[X]) (w : W) :
    act (p + (r x - r z - 1) + 1) (tr (p + (r x - r z - 1) + 1) (f * ghat r z x)) w =
      ev (fun u => act (p + u.deg + 1) (Af p f u) w) (cdx r z x) := by
  rw [Rterm hr h0 hV h, act_eq_actL, ev_map]
  refine ev_cdx_congr hr.mono z x h _ _ fun u hu => ?_
  rw [act_eq_actL, show r x - r z - 1 = u.deg by omega]

/-- Equation (2.2) summed over an interval. -/
lemma two_two_sum {z y : α} (h1 : V ≤ z) (h2 : z < y) :
    tr (r y - 1) (nab r V z * ghat r z y) +
      ∑ x ∈ Ico z y, ev (act (r x - 1) (tr (r x - 1) (nab r V z * ghat r z x)))
        (pyrCD (cdx r x y)) = nab r V z * toricG r z y := by
  have h3 := hr.mono h2
  have h4 := r_pos hr h0 hV h1
  have h5 : ev (fun w => Xf (r z - 1) (nab r V z) w + Af (r z - 1) (nab r V z) w) (cdx r z y) =
      nab r V z * toricG r z y := by
    have : (fun w => Xf (r z - 1) (nab r V z) w + Af (r z - 1) (nab r V z) w) =
        fun w => nab r V z * gam w := by
      funext w; rw [(lemma_two (Lo_nab r V z) w).2]; ring
    rw [this, (toricG_eq_gam hr z y h2).1]
    exact (ev_map (LinearMap.mulLeft ℝ (nab r V z)) gam _).symm
  rw [← h5, ev_add_fun, ← Rterm hr h0 hV h2, show r z - 1 + (r y - r z - 1) + 1 = r y - 1 by omega,
    add_comm]
  congr 1
  have h6 : Xf (r z - 1) (nab r V z) = fun w => pyr (act (r z - 1) (nab r V z)) w +
      cop (fun x y => pyr (act (r z - 1 + x.deg + 1) (Af (r z - 1) (nab r V z) x)) y) w := rfl
  rw [h6, ev_add_fun, sum_Ico_eq h2, ghat_self, mul_one, tr_of_Lo (Lo_nab r V z), ev_pyrCD,
    ← hr.coproduct]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h7, h8⟩ := mem_Ioo.1 hx
  have h9 := hr.mono h7
  have e1 := funext (act_tr_ev hr h0 hV h7 (r z - 1) (nab r V z))
  have e2 := funext (pyr_ev (fun u => act (r z - 1 + u.deg + 1) (Af (r z - 1) (nab r V z) u)) (cdx r z x))
  rw [show r x - 1 = r z - 1 + (r x - r z - 1) + 1 by omega, ev_pyrCD, e1]
  exact (congrArg (fun B => ev B (cdx r x y)) e2).trans (ev_swap _ _ _)

/-- **Lemma 5**, equation (4.2). -/
theorem four_two (hl : ∀ x, V ≤ x → (locH r V x).natDegree ≤ r x - 1 ∧
    reflect (r x - 1) (locH r V x) = locH r V x) {y : α} (hy : V ≤ y) :
    ev gam (Dcl r V y) = ∑ z ∈ Icc V y, tr (r y - 1) (nab r V z * ghat r z y) := by
  have hbV := bot_lt_atom hr h0 hV
  classical
  have key : ∀ y, V < y → ev (act (r y - 1)
      (∑ z ∈ Icc V y, tr (r y - 1) (nab r V z * ghat r z y))) 1 +
      ∑ x ∈ Ico V y, ev (act (r x - 1) (∑ z ∈ Icc V x, tr (r x - 1) (nab r V z * ghat r z x)))
        (pyrCD (cdx r x y)) = toricG r ⊥ y := by
    intro y hy
    rw [three_two hr h0 hV hl hy.le, ev_one, act_one]
    have e1 : ∀ x ∈ Ico V y, ev (act (r x - 1) (∑ z ∈ Icc V x, tr (r x - 1) (nab r V z * ghat r z x)))
        (pyrCD (cdx r x y)) = ∑ z ∈ Icc V x, ev (act (r x - 1) (tr (r x - 1) (nab r V z * ghat r z x)))
        (pyrCD (cdx r x y)) := by
      intro x _
      rw [← ev_sum_fun]
      congr 2; funext w
      simp only [act_eq_actL, map_sum]
    rw [sum_congr rfl e1, sum_comm' (t' := Ico V y) (s' := fun z => Ico z y) (by
      intro x z
      simp only [mem_Ico, mem_Icc]
      exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1, h.2.2.trans_lt h.1.2⟩,
        fun h => ⟨⟨h.2.1.trans h.1.1, h.1.2⟩, h.2.1, h.1.1⟩⟩),
      ← Ico_insert_right hy.le, sum_insert (by simp), sum_insert (by simp), ghat_self, toricG_self,
      add_assoc, ← sum_add_distrib, mul_one, tr_of_Lo (Lo_nab r V y)]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hz
    exact two_two_sum hr h0 hV h1 h2
  revert hy
  refine Ioo_right_induction (P := fun V' y => V' = V → V ≤ y → ev gam (Dcl r V y) =
    ∑ z ∈ Icc V y, tr (r y - 1) (nab r V z * ghat r z y)) ?_ V y rfl
  rintro V' y ih rfl hy
  have base : ev gam (Dcl r V' V') = ∑ z ∈ Icc V' V', tr (r V' - 1) (nab r V' z * ghat r z V') := by
    rw [Icc_self, sum_singleton, ghat_self, mul_one, nab_atom hr h0 hV, hV, tr_of_Lo Lo_one, Dcl_self,
      ev_one, gam_one]
  rcases hy.eq_or_lt with rfl | hy
  · exact base
  have h1 := key y hy
  have h2 : toricG r ⊥ y = ev gam (Dcl r V' y) + ∑ x ∈ Ico V' y,
      ev (act (r x - 1) (ev gam (Dcl r V' x))) (pyrCD (cdx r x y)) := by
    rw [(toricG_eq_gam hr _ _ (hbV.trans hy)).1, four_one hr h0 hV hy.le, map_sum,
      ← Ico_insert_right hy.le, sum_insert (by simp), pyrI_self, mul_one]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h3, h4⟩ := mem_Ico.1 hx
    rw [pyrI_lt r h4, ev_gam_mul (Hom_Dcl hr h0 hV h3)]
  rw [h2, ev_one, act_one] at h1
  have h3 : ∀ x ∈ Ico V' y, ev gam (Dcl r V' x) =
      ∑ z ∈ Icc V' x, tr (r x - 1) (nab r V' z * ghat r z x) := by
    intro x hx
    obtain ⟨h3, h4⟩ := mem_Ico.1 hx
    rcases h3.eq_or_lt with rfl | h3
    · exact base
    · exact ih x (mem_Ioo.2 ⟨h3, h4⟩) rfl h3.le
  have h4 : ∑ x ∈ Ico V' y, ev (act (r x - 1) (ev gam (Dcl r V' x))) (pyrCD (cdx r x y)) =
      ∑ x ∈ Ico V' y, ev (act (r x - 1) (∑ z ∈ Icc V' x, tr (r x - 1) (nab r V' z * ghat r z x)))
        (pyrCD (cdx r x y)) := sum_congr rfl fun x hx => by rw [h3 x hx]
  rw [h4] at h1
  exact (add_right_cancel h1).symm

end atom

end AugmentedChowSimplexMinimum
