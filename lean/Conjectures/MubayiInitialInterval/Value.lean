import Conjectures.MubayiInitialInterval.List
import Conjectures.MubayiInitialInterval.Localize

/-!
# The Lagrangian of the finite constructions

The maximum of the edge polynomial of the construction for a word `p` is the value `VV` of a
finite-dimensional optimization problem in which the word enters only through its root coefficient.
-/

set_option linter.unusedSectionVars false

open Finset
open Erdos1075UniformityFour (Pg)

namespace MubayiInitialInterval

instance : Nonempty JJ := ⟨.inr (.inr (.inr ()))⟩

theorem QQ_pos : 0 < QQ := by rw [← card_JJ]; exact Fintype.card_pos

/-- The selector of a component: an injection of the labels into the cycle. -/
noncomputable def iota (m : ℕ) (j : JJ) : Fin (QQ + m) :=
  Fin.castAdd m (Fin.cast card_JJ (Fintype.equivFin JJ j))

theorem iota_inj (m : ℕ) : Function.Injective (iota m) := fun a b h => by
  simpa [iota] using h

/-! ## Dependence of the component bound on its parameters -/

theorem rootT_anti {ν β e e' : ℝ} (hν : 0 < ν) (hβ : 0 < β) (he : 0 < e) (h : e ≤ e') :
    rootT ν β e' ≤ rootT ν β e := by
  unfold rootT
  have h1 := mul_le_mul_of_nonneg_left h hν.le
  have h2 : 0 < ν * e := mul_pos hν he
  have h3 : (ν * e + β) ^ 2 ≤ (ν * e' + β) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  gcongr

theorem rootT_le {ν β e : ℝ} (hν : 0 < ν) (hβ : 0 < β) (he : 0 < e) : rootT ν β e ≤ β := by
  unfold rootT
  have h2 : 0 < ν * e := mul_pos hν he
  rw [div_le_iff₀ (by positivity)]
  have h3 : β ^ 2 ≤ (ν * e + β) ^ 2 := pow_le_pow_left₀ hβ.le (by linarith) 2
  have h4 := mul_le_mul_of_nonneg_left h3 hβ.le
  have h5 : 0 < β ^ 3 := by positivity
  linarith

theorem rootT_lip {ν β e e' : ℝ} (hν : 0 < ν) (hβ : 0 < β) (he : 0 < e) (h : e ≤ e') :
    rootT ν β e - rootT ν β e' ≤ ν * (e' - e) := by
  have h2 : 0 < ν * e := mul_pos hν he
  have h1 := mul_le_mul_of_nonneg_left h hν.le
  unfold rootT
  set a := ν * e + β with ha
  set b := ν * e' + β with hb
  have a0 : β ≤ a := by linarith
  have b0 : β ≤ b := by linarith
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have hab : ν * (e' - e) = b - a := by rw [ha, hb]; ring
  rw [hab, div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  have hba : 0 ≤ b - a := by linarith
  have k1 : β ^ 3 * a ≤ a ^ 2 * b ^ 2 := by
    calc β ^ 3 * a = β * β ^ 2 * a := by ring
      _ ≤ a * b ^ 2 * a := by gcongr
      _ = _ := by ring
  have k2 : β ^ 3 * b ≤ a ^ 2 * b ^ 2 := by
    calc β ^ 3 * b = β ^ 2 * β * b := by ring
      _ ≤ a ^ 2 * b * b := by gcongr
      _ = _ := by ring
  have k3 : 36 * (β ^ 3 * a + β ^ 3 * b) ≤ 81 * (a ^ 2 * b ^ 2) := by
    have : 0 < a ^ 2 * b ^ 2 := by positivity
    linarith
  calc 4 * β ^ 3 * (9 * b ^ 2) - 9 * a ^ 2 * (4 * β ^ 3)
      = (b - a) * (36 * (β ^ 3 * a + β ^ 3 * b)) := by ring
    _ ≤ (b - a) * (81 * (a ^ 2 * b ^ 2)) := mul_le_mul_of_nonneg_left k3 hba
    _ = _ := by ring

theorem Bf_le {θ : JJ → ℝ} (hθ : Box θ) {e : ℝ} (he : 0 < e) : Bf θ e ≤ ∑ j, θ j := by
  obtain ⟨h1, h2, -⟩ := box_facts hθ
  have := rootT_le h1 h2 he
  unfold Bf; linarith

theorem Bf_anti {θ : JJ → ℝ} (hθ : Box θ) {e e' : ℝ} (he : 0 < e) (h : e ≤ e') :
    Bf θ e' ≤ Bf θ e := by
  obtain ⟨h1, h2, -⟩ := box_facts hθ
  have := rootT_anti h1 h2 he h
  unfold Bf; linarith

theorem Bf_lip {θ : JJ → ℝ} (hθ : Box θ) {e e' : ℝ} (he : 0 < e) (h : e ≤ e') :
    Bf θ e - Bf θ e' ≤ 2 ^ 17 * (e' - e) := by
  obtain ⟨h1, h2, -, -, -, -, h3, -⟩ := box_facts hθ
  have h4 := rootT_lip h1 h2 he h
  have h5 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h)
  unfold Bf; linarith

theorem Bf_pos {θ : JJ → ℝ} (hθ : Box θ) {e : ℝ} (he : 0 < e) : 0 < Bf θ e := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := box_facts hθ
  have h6 := rootT_pos h1 h2 he
  have h7 : 0 < gaC θ := by rw [h4]; have := h3.er.pos; positivity
  rw [Bf_eq]
  have : 0 ≤ ∑ l, ∑ τ, muC θ l τ := sum_nonneg fun l _ => sum_nonneg fun τ _ =>
    le_trans (by positivity) (h5 l τ)
  linarith

/-! ## The optimization problem -/

/-- The normalized list coefficients of a point. -/
noncomputable def th {n : ℕ} (z : Pt n JJ) (j : JJ) : ℝ := Fintype.card JJ * z.u j / z.U

theorem sum_th {n : ℕ} {z : Pt n JJ} (hU : 0 < z.U) : ∑ j, th z j = Fintype.card JJ := by
  unfold th
  rw [← sum_div, ← mul_sum]
  change _ * z.U / z.U = _
  field_simp

/-- Admissible points. -/
def Om (m : ℕ) : Set (Pt (QQ + m) JJ) := {z | z.OK ∧ 0 < z.U ∧ Box (th z)}

/-- The gain factor in front of the component bound. -/
noncomputable def gf {n : ℕ} (z : Pt n JJ) : ℝ :=
  z.v * z.U / Fintype.card JJ * (z.D / 3) ^ 3

/-- The objective for a root coefficient function `E` of the ratio. -/
noncomputable def Obj (m : ℕ) (E : ℝ → ℝ) (z : Pt (QQ + m) JJ) : ℝ :=
  z.base (iota m) + gf z * Bf (th z) (E (sC (th z)))

/-- The value of the optimization problem. -/
noncomputable def VV (m : ℕ) (E : ℝ → ℝ) : ℝ := sSup (Obj m E '' Om m)

theorem gf_nonneg {n : ℕ} {z : Pt n JJ} (h : z.OK) : 0 ≤ gf z := by
  have := h.hv
  have := Pt.U_nonneg h
  have := h.hD
  unfold gf; positivity

theorem cardR : (1:ℝ) ≤ Fintype.card JJ := by exact_mod_cast Fintype.card_pos

theorem gf_card {n : ℕ} {z : Pt n JJ} :
    gf z * Fintype.card JJ = z.v * z.U * (z.D / 3) ^ 3 := by
  have := cardR
  unfold gf; field_simp

theorem gfc_le_one {n : ℕ} {z : Pt n JJ} (h : z.OK) : z.v * z.U * (z.D / 3) ^ 3 ≤ 1 := by
  have h1 := h.hv
  have h2 := Pt.U_nonneg h
  have h3 := h.hD
  have h4 := Pt.D_le h
  have h5 := (Pt.q_bounds h).2
  have h6 : z.v * z.U ≤ 1 := by nlinarith [sq_nonneg (z.v - z.U)]
  have h7 : (z.D / 3) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  exact (mul_le_mul h6 h7 (by positivity) one_pos.le).trans_eq (one_mul 1)

/-- The coefficient functions which occur. -/
def EOK (E : ℝ → ℝ) : Prop := ∀ s, SR s → ER (E s)

theorem gain_le {m : ℕ} {E : ℝ → ℝ} (hE : EOK E) {z : Pt (QQ + m) JJ} (hz : z ∈ Om m) :
    gf z * Bf (th z) (E (sC (th z))) ≤ z.v * z.U * (z.D / 3) ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have h4 := Bf_le h3 (hE _ (box_facts h3).2.2.1).pos
  rw [sum_th h2] at h4
  rw [← gf_card]
  exact mul_le_mul_of_nonneg_left h4 (gf_nonneg h1)

theorem Obj_le_two {m : ℕ} {E : ℝ → ℝ} (hE : EOK E) {z : Pt (QQ + m) JJ} (hz : z ∈ Om m) :
    Obj m E z ≤ 2 := by
  have h1 := gain_le hE hz
  have h2 := gfc_le_one hz.1
  have h3 := Pt.base_le_one hz.1 (iota_inj m)
  unfold Obj; linarith

theorem bdd {m : ℕ} {E : ℝ → ℝ} (hE : EOK E) : BddAbove (Obj m E '' Om m) :=
  ⟨2, by rintro _ ⟨z, hz, rfl⟩; exact Obj_le_two hE hz⟩

theorem Obj_le_VV {m : ℕ} {E : ℝ → ℝ} (hE : EOK E) {z : Pt (QQ + m) JJ} (hz : z ∈ Om m) :
    Obj m E z ≤ VV m E := le_csSup (bdd hE) ⟨z, hz, rfl⟩

theorem th_test (n : ℕ) (j : JJ) : th (Pt.test n JJ) j = 1 := by
  have := cardR
  unfold th
  rw [Pt.test_U]; simp only [Pt.test]; field_simp

theorem test_mem (m : ℕ) : Pt.test (QQ + m) JJ ∈ Om m := by
  refine ⟨Pt.test_ok (by have := QQ_pos; omega), ?_, fun j => ?_⟩
  · rw [Pt.test_U]; norm_num
  · rw [th_test]; norm_num

/-- The length of the cycle as a real number. -/
def nr (m : ℕ) : ℝ := ((QQ + m : ℕ) : ℝ)

theorem nr_pos (m : ℕ) : 0 < nr m := by
  unfold nr; exact_mod_cast (by have := QQ_pos; omega : 0 < QQ + m)

/-- The minimum gain. -/
noncomputable def g0 (m : ℕ) : ℝ := 1 / (108 * Fintype.card JJ * nr m ^ 3)

theorem g0_pos (m : ℕ) : 0 < g0 m := by
  have := cardR
  have := nr_pos m
  unfold g0; positivity

theorem Obj_test (m : ℕ) (E : ℝ → ℝ) : Obj m E (Pt.test (QQ + m) JJ)
    = 1 + g0 m * Bf (fun _ => 1) (E (sC fun _ => 1)) := by
  have h1 := cardR
  have h2 := nr_pos m
  have e : th (Pt.test (QQ + m) JJ) = fun _ => 1 := funext fun j => th_test _ j
  unfold Obj
  rw [Pt.test_base (by have := QQ_pos; omega), e]
  congr 2
  unfold gf g0
  rw [Pt.test_U]
  change 1 / 2 * (1 / 2) / _ * (1 / nr m / 3) ^ 3 = _
  field_simp; norm_num

theorem box_one : Box fun _ => 1 := fun _ => by norm_num

theorem VV_ge_test {m : ℕ} {E : ℝ → ℝ} (hE : EOK E) :
    1 + g0 m * Bf (fun _ => 1) (E (sC fun _ => 1)) ≤ VV m E := by
  rw [← Obj_test]; exact Obj_le_VV hE (test_mem m)

theorem VV_le {m : ℕ} {E : ℝ → ℝ} {b : ℝ} (h : ∀ z ∈ Om m, Obj m E z ≤ b) : VV m E ≤ b :=
  csSup_le (Set.Nonempty.image _ ⟨_, test_mem m⟩) (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

theorem VV_anti {m : ℕ} {E E' : ℝ → ℝ} (hE : EOK E) (h : ∀ s, SR s → E s ≤ E' s) :
    VV m E' ≤ VV m E := by
  refine VV_le fun z hz => le_trans ?_ (Obj_le_VV hE hz)
  have hs := (box_facts hz.2.2).2.2.1
  have := mul_le_mul_of_nonneg_left (Bf_anti hz.2.2 (hE _ hs).pos (h _ hs)) (gf_nonneg hz.1)
  unfold Obj; linarith

theorem VV_lip {m : ℕ} {E E' : ℝ → ℝ} (hE : EOK E) (hE' : EOK E') {δ : ℝ}
    (h : ∀ s, SR s → E s ≤ E' s) (hd : ∀ s, SR s → E' s - E s ≤ δ) :
    VV m E ≤ VV m E' + 2 ^ 17 * δ := by
  refine VV_le fun z hz => ?_
  have h0 := Obj_le_VV hE' hz
  have hs := (box_facts hz.2.2).2.2.1
  have h1 := Bf_lip hz.2.2 (hE _ hs).pos (h _ hs)
  have h2 := mul_le_mul_of_nonneg_left h1 (gf_nonneg hz.1)
  have h3 : gf z ≤ 1 := by
    have h4 := gfc_le_one hz.1
    rw [← gf_card] at h4
    exact (le_mul_of_one_le_right (gf_nonneg hz.1) cardR).trans h4
  have h5 : 0 ≤ 2 ^ 17 * (E' (sC (th z)) - E (sC (th z))) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 (h _ hs))
  have h6 := mul_le_mul_of_nonneg_right h3 h5
  have h7 := hd _ hs
  unfold Obj at h0 ⊢
  linarith

/-! ## The constructions -/

/-- The construction for the word `p` and the cycle length `QQ + m`. -/
noncomputable def GW (m : ℕ) (p : List ℕ) :
    Finset (Finset (Core (QQ + m) (Fin 3 × Idx p.length) ⊕ Sec JJ)) :=
  GG cyc (iota m) (DL p)

/-- The outer point of a weighting. -/
def outer {n : ℕ} {Y : Type} [Fintype Y] (x : Core n Y → ℝ) (z : Sec JJ → ℝ) : Pt n JJ where
  a := fun i => x (va i)
  b := fun i => x (vb i)
  c := x vc
  D := ∑ t, x (vy t)
  w0 := z w0
  w1 := z w1
  v := z sv
  u := fun j => z (su j)

theorem outer_ok {n : ℕ} {Y : Type} [Fintype Y] {x : Core n Y → ℝ} {z : Sec JJ → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hz : ∀ v, 0 ≤ z v) (hx3 : ∑ v, x v = 3) (hz2 : ∑ v, z v = 2) :
    (outer x z).OK where
  ha := fun i => hx _
  hb := fun i => hx _
  hc := hx _
  hD := sum_nonneg fun t _ => hx _
  hw0 := hz _
  hw1 := hz _
  hv := hz _
  hu := fun j => hz _
  core := by
    rw [← hx3, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [outer]; ring
  sec := by rw [← hz2, sum_Sec]; simp only [outer]

theorem Pg_GW {m : ℕ} {p : List ℕ} {x : Core (QQ + m) (Fin 3 × Idx p.length) → ℝ}
    {z : Sec JJ → ℝ} (hz2 : ∑ v, z v = 2) (h3 : 3 ≤ QQ + m) :
    Pg (GW m p) (Sum.elim x z) = (outer x z).base (iota m)
      + z sv * ∑ j, z (su j) * Pg (DL p j) fun t => x (vy t) := by
  have h := Pg_GG cyc (cyc_ne (by omega)) (cyc_cyc_ne h3) (iota_inj m) (DL p) (Sum.elim x z)
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [GW, h, hz2, Pg_T1, Pg_T2]
  rfl

end MubayiInitialInterval
