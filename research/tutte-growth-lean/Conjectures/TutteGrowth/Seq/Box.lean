import Conjectures.TutteGrowth.Seq.Local

/-!
# Weights in the unit interval

If all weights lie in `[0, 1]` and every component contains a vertex of weight `0` (a pin), then the
sum `Z` is positive and the ratio at `v` lies in `[0, ζ v]`.  For `c < 0` a new pin increases `Z`, by a
factor of at most `C ^ m` if there is already a pin at distance `m`.
-/

set_option linter.unusedSectionVars false

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {E F : Finset (Sym2 V)} {P Q X : Finset V}
  {v u x p : V} {w c z : ℝ} {ζ : V → ℝ} {m n : ℕ}

/-- Weights in `[0, 1]` with a zero in every component. -/
structure Box (E : Finset (Sym2 V)) (ζ : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ζ x
  le_one : ∀ x, ζ x ≤ 1
  pin : ∀ x, ∃ g, ζ g = 0 ∧ join ⊥ E g x

theorem Box.mono_nonneg (h : Box E ζ) : 0 ≤ mono ζ X := Finset.prod_nonneg fun x _ => h.nonneg x

theorem Box.mono_le_one (h : Box E ζ) : mono ζ X ≤ 1 :=
  Finset.prod_le_one₀ (fun x _ => h.nonneg x) fun x _ => h.le_one x

theorem Box.mono_le (h : Box E ζ) (hv : v ∈ X) : mono ζ X ≤ ζ v := by
  rw [mono, ← Finset.mul_prod_erase _ _ hv]
  exact (mul_le_mul_of_nonneg_left (h.mono_le_one (X := X.erase v)) (h.nonneg v)).trans_eq
    (mul_one _)

theorem Box.star (h : Box E ζ) (hc : c ≠ 0) (s : Setoid V) (E' : Finset (Sym2 V)) :
    Star c s E' ζ := by
  rcases lt_or_gt_of_ne hc with hc | hc
  · exact .inl ⟨hc, fun F _ x => h.mono_le_one⟩
  · exact .inr ⟨hc, fun F _ x => h.mono_nonneg⟩

theorem anchor_of_zero (h : ζ p = 0) (s : Setoid V) : Anchor c s E ζ p :=
  ⟨0, le_rfl, zero_lt_one, fun F _ => by
    rw [mono, Finset.prod_eq_zero self_mem_cls h, mul_zero]⟩

theorem Box.update_zero (h : Box E ζ) (v : V) : Box E (Function.update ζ v 0) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = v
    · subst hx; simp
    · rw [Function.update_of_ne hx]; exact h.nonneg x
  · by_cases hx : x = v
    · subst hx; simp
    · rw [Function.update_of_ne hx]; exact h.le_one x
  · obtain ⟨g, hg, hj⟩ := h.pin x
    refine ⟨g, ?_, hj⟩
    by_cases hx : g = v
    · subst hx; simp
    · rw [Function.update_of_ne hx]; exact hg

theorem Box.Z_pos (h : Box E ζ) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) :
    0 < Z w c ⊥ E ζ :=
  TutteGrowth.Z_pos hw hc (h.star hc0 _ _) fun x => by
    obtain ⟨g, hg, hj⟩ := h.pin x
    exact ⟨g, hj, anchor_of_zero hg _⟩

theorem Box.hull (h : Box E ζ) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (v : V) :
    Hull w c ⊥ E ζ v :=
  TutteGrowth.hull hw hc (h.star hc0 _ _) fun x => by
    obtain ⟨g, hg, hj⟩ := h.pin x
    exact .inr ⟨g, hj, anchor_of_zero hg _⟩

theorem Box.rho_mem (h : Box E ζ) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (v : V) :
    0 ≤ rho w c E ζ v ∧ rho w c E ζ v ≤ ζ v := by
  obtain ⟨h₀, h₁⟩ := h.hull hw hc hc0 v
  rw [rho, le_div_iff₀ h₀, div_le_iff₀ h₀]
  have h₂ := h₁ (-1) 0 le_rfl fun F _ => by
    have := h.mono_nonneg (X := cls (join ⊥ F) v)
    linarith
  have h₃ := h₁ 1 (ζ v) (h.nonneg v) fun F _ => by
    rw [one_mul]
    exact h.mono_le self_mem_cls
  constructor <;> linarith

theorem Z_eq_rho (h : 0 < W₀ w c ⊥ E ζ v) :
    Z w c ⊥ E ζ = W₀ w c ⊥ E ζ v * (1 + c * rho w c E ζ v) := by
  rw [Z_eq (v := v), rho]
  field_simp

/-- The denominators in the logarithmic derivative stay away from zero. -/
theorem Box.one_add_ge (h : Box E ζ) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0)
    (hv : 0 < ζ v) : 0 ≤ ζ v + c * rho w c E ζ v ∧ 1 - ζ v ≤ 1 + c * rho w c E ζ v := by
  have h₀ := (h.hull hw hc hc0.ne v).1
  have hb : Box E (Function.update ζ v ((ζ v)⁻¹ * ζ v)) := by
    rw [inv_mul_cancel₀ hv.ne']
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x = v
      · subst hx; simp
      · rw [Function.update_of_ne hx]; exact h.nonneg x
    · by_cases hx : x = v
      · subst hx; simp
      · rw [Function.update_of_ne hx]; exact h.le_one x
    · obtain ⟨g, hg, hj⟩ := h.pin x
      refine ⟨g, ?_, hj⟩
      rw [Function.update_of_ne, hg]
      rintro rfl
      exact hv.ne' hg
  have h₁ := hb.Z_pos hw hc hc0.ne
  rw [Z_update] at h₁
  have h₂ : 0 < W₀ w c ⊥ E ζ v * ((ζ v)⁻¹ * (ζ v + c * rho w c E ζ v)) := by
    have : W₀ w c ⊥ E ζ v * ((ζ v)⁻¹ * (ζ v + c * rho w c E ζ v)) =
        W₀ w c ⊥ E ζ v + c * ((ζ v)⁻¹ * W₁ w c ⊥ E ζ v) := by
      rw [rho]; field_simp
    rwa [this]
  have h₃ : 0 < ζ v + c * rho w c E ζ v :=
    pos_of_mul_pos_right (pos_of_mul_pos_right h₂ h₀.le) (inv_nonneg.2 hv.le)
  constructor <;> linarith

/-! ### New pins -/

/-- Interpolation in one weight. -/
theorem Z_interp (t : ℝ) : Z w c ⊥ E (Function.update ζ v (t * ζ v)) =
    t * Z w c ⊥ E ζ + (1 - t) * Z w c ⊥ E (Function.update ζ v 0) := by
  rw [Z_update, Z_update_zero, Z_eq (v := v)]
  ring

theorem Box.Z_le_pin (h : Box E ζ) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0) (v : V) :
    Z w c ⊥ E ζ ≤ Z w c ⊥ E (Function.update ζ v 0) := by
  have h₀ := (h.hull hw hc hc0.ne v).1
  rw [Z_update_zero, Z_eq_rho h₀]
  have := mul_nonneg h₀.le (mul_nonneg (neg_nonneg.2 hc0.le) (h.rho_mem hw hc hc0.ne v).1)
  linarith

theorem Box.pin_le_Z (h : Box E ζ) (hw : 0 < w) (hc : 0 < c) (v : V) :
    Z w c ⊥ E (Function.update ζ v 0) ≤ Z w c ⊥ E ζ := by
  have hc' : -1 - w < c := by linarith
  have h₀ := (h.hull hw hc' hc.ne' v).1
  rw [Z_update_zero, Z_eq_rho h₀]
  have := mul_nonneg h₀.le (mul_nonneg hc.le (h.rho_mem hw hc' hc.ne' v).1)
  linarith

/-- The factor for a pin next to another pin. -/
noncomputable def pinCost (w c : ℝ) : ℝ := (1 + w) / (1 + w + c)

theorem one_le_pinCost (hc : -1 - w < c) (hc0 : c < 0) : 1 ≤ pinCost w c := by
  rw [pinCost, le_div_iff₀ (by linarith)]
  linarith

theorem Box.pin_adj (h : Box E ζ) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0) (hp : ζ p = 0)
    (he : s(p, v) ∈ E) : Z w c ⊥ E (Function.update ζ v 0) ≤ pinCost w c * Z w c ⊥ E ζ := by
  by_cases hv : v = p
  · subst hv
    rw [Function.update_eq_self_iff.2 hp.symm]
    exact le_mul_of_one_le_left (h.Z_pos hw hc hc0.ne).le (one_le_pinCost hc hc0)
  have he' : s(v, p) ∈ E := Sym2.eq_swap ▸ he
  set E' := E.erase s(v, p)
  have hH : Hull w c ⊥ E' ζ v := by
    refine TutteGrowth.hull hw hc (h.star hc0.ne _ _) fun x => ?_
    obtain ⟨g, hg, hj⟩ := h.pin x
    rcases (join_erase_iff he').1 hj with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact .inr ⟨g, h, anchor_of_zero hg _⟩
    · exact .inr ⟨p, h, anchor_of_zero hp _⟩
    · exact .inl h
  obtain ⟨h₀, h₁⟩ := hH
  have hu : ζ = Function.update ζ p 0 := (Function.update_eq_self_iff.2 hp.symm).symm
  have e₀ : W₀ w c ⊥ E' ζ v = pP w c ⊥ E' ζ v p := by
    conv_lhs => rw [hu]
    exact W₀_pin
  have e₁ : W₁ w c ⊥ E' ζ v = pV w c ⊥ E' ζ v p := by
    conv_lhs => rw [hu]
    exact W₁_pin
  have h₂ : W₁ w c ⊥ E' ζ v ≤ W₀ w c ⊥ E' ζ v := by
    have := h₁ 1 1 zero_le_one fun F _ => by rw [one_mul]; exact h.mono_le_one
    linarith
  have hz : ∀ F ⊆ E', mono ζ (cls (join ⊥ F) p) = 0 := fun F _ =>
    Finset.prod_eq_zero self_mem_cls hp
  have z₁ : pU w c ⊥ E' ζ v p = 0 := by
    rw [pU, cs_congr (h := fun _ => 0) fun F hF => by rw [hz F hF, zero_mul, ite_self], cs_const,
      mul_zero]
  have z₂ : pD w c ⊥ E' ζ v p = 0 := by
    rw [pD, cs_congr (h := fun _ => 0) fun F hF => by
      rw [hz F hF, mul_zero, zero_mul, ite_self], cs_const, mul_zero]
  have z₃ : pR w c ⊥ E' ζ v p = 0 := by
    rw [pR, cs_congr (h := fun _ => 0) fun F hF => by
      split_ifs with hj
      · rw [cls_eq_iff.2 hj, hz F hF, zero_mul]
      · rfl, cs_const, mul_zero]
  have f₀ : W₀ w c ⊥ E ζ v = (1 + w) * W₀ w c ⊥ E' ζ v := by
    rw [W₀_edge he', z₁, e₀]; ring
  have f₁ : W₁ w c ⊥ E ζ v = W₁ w c ⊥ E' ζ v := by
    rw [W₁_edge he', z₂, z₃, e₁]; ring
  have h1 : 0 < 1 + w + c := by linarith
  rw [Z_update_zero, Z_eq (v := v), f₀, f₁, pinCost, div_mul_eq_mul_div, le_div_iff₀ h1]
  have h₃ : 0 ≤ -c * (W₀ w c ⊥ E' ζ v - W₁ w c ⊥ E' ζ v) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- A pin at distance at most `m` from another pin costs at most `pinCost ^ m`. -/
theorem Box.pin_near (h : Box E ζ) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0) (hp : ζ p = 0)
    (hn : Near E m p v) :
    Z w c ⊥ E (Function.update ζ v 0) ≤ pinCost w c ^ m * Z w c ⊥ E ζ := by
  have hC := one_le_pinCost hc hc0
  induction m generalizing ζ p with
  | zero =>
    have hn := hn.zero
    subst hn
    rw [Function.update_eq_self_iff.2 hp.symm, pow_zero, one_mul]
  | succ m ih =>
    by_cases hv : p = v
    · subst hv
      rw [Function.update_eq_self_iff.2 hp.symm]
      exact le_mul_of_one_le_left (h.Z_pos hw hc hc0.ne).le (one_le_pow₀ hC)
    obtain ⟨x, he, hx⟩ := hn.head hv
    have h₁ := h.pin_adj hw hc hc0 hp he
    have h₂ := ih (h.update_zero x) (Function.update_self ..) hx
    have h₃ : Z w c ⊥ E (Function.update ζ v 0) ≤
        Z w c ⊥ E (Function.update (Function.update ζ x 0) v 0) := by
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_idem]
      · rw [Function.update_comm hxv]
        exact (h.update_zero v).Z_le_pin hw hc hc0 x
    calc _ ≤ _ := h₃
      _ ≤ _ := h₂
      _ ≤ pinCost w c ^ m * (pinCost w c * Z w c ⊥ E ζ) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-! ### Constant weights with pins -/

/-- The weight `z` with pins `P`. -/
def pw (z : ℝ) (P : Finset V) (x : V) : ℝ := if x ∈ P then 0 else z

theorem pw_eq_wt (a : ℝ) : pw z P = wt z a P ∅ := by
  funext x
  simp [pw, wt]

theorem pw_insert : pw z (insert v P) = Function.update (pw z P) v 0 := by
  funext x
  by_cases h : x = v
  · subst h; simp [pw]
  · simp [pw, h]

/-- Every component of `E` contains an element of `P`. -/
def Pinned (E : Finset (Sym2 V)) (P : Finset V) : Prop := ∀ x, ∃ g ∈ P, join ⊥ E g x

theorem Pinned.mono (h : Pinned E P) (hPQ : P ⊆ Q) : Pinned E Q := fun x =>
  (h x).imp fun _ hg => ⟨hPQ hg.1, hg.2⟩

theorem box_pw (hz : 0 ≤ z) (hz1 : z ≤ 1) (hP : Pinned E P) : Box E (pw z P) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [pw]; split_ifs <;> [exact le_rfl; exact hz]
  · rw [pw]; split_ifs <;> [exact zero_le_one; exact hz1]
  · obtain ⟨g, hg, h⟩ := hP x
    exact ⟨g, by rw [pw, ite_eq_left hg], h⟩

theorem Z_pw_mono (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hP : Pinned E P) (hPQ : P ⊆ Q) : Z w c ⊥ E (pw z P) ≤ Z w c ⊥ E (pw z Q) := by
  obtain ⟨T, rfl⟩ : ∃ T, Q = T ∪ P := ⟨Q, (Finset.union_eq_left.2 hPQ).symm⟩
  clear hPQ
  induction T using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | insert v T _ ih =>
    rw [Finset.insert_union, pw_insert]
    exact ih.trans ((box_pw hz hz1 (hP.mono Finset.subset_union_right)).Z_le_pin hw hc hc0 v)

/-- The weight that is `0` on `P`, `1` on `T` and `z` elsewhere. -/
def pwt (z : ℝ) (P T : Finset V) (x : V) : ℝ := if x ∈ P then 0 else if x ∈ T then 1 else z

theorem box_pwt (T : Finset V) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hP : Pinned E P) :
    Box E (pwt z P T) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [pwt]; split_ifs <;> [exact le_rfl; exact zero_le_one; exact hz]
  · rw [pwt]; split_ifs <;> [exact zero_le_one; exact le_rfl; exact hz1]
  · obtain ⟨g, hg, h⟩ := hP x
    exact ⟨g, by rw [pwt, ite_eq_left hg], h⟩

theorem pwt_step {T : Finset V} (hv : v ∉ T) : pwt z P T =
    Function.update (pwt z P (insert v T)) v (z * pwt z P (insert v T) v) := by
  funext x
  by_cases h : x = v
  · subst h
    by_cases hP : x ∈ P <;> simp [pwt, hP, hv]
  · simp [pwt, h]

theorem Z_pwt_induction {K : ℝ} (hK : 0 ≤ K) (H : ∀ (T : Finset V) (v : V), v ∉ T →
    Z w c ⊥ E (pwt z P T) ≤ K * Z w c ⊥ E (pwt z P (insert v T))) :
    Z w c ⊥ E (pw z P) ≤ K ^ Fintype.card V * Z w c ⊥ E (pw 1 P) := by
  have key : ∀ T : Finset V, Z w c ⊥ E (pw z P) ≤ K ^ T.card * Z w c ⊥ E (pwt z P T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : pwt z P ∅ = pw z P := by funext x; simp [pw, pwt]
      rw [this]; simp
    | insert v T hv ih =>
      rw [Finset.card_insert_of_notMem hv, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (H T v hv) (pow_nonneg hK _))
  have h : pwt z P univ = pw 1 P := by funext x; simp [pw, pwt]
  have := key univ
  rwa [h, Finset.card_univ] at this

/-- **Endpoint comparison with a net of pins.** -/
theorem Z_pw_le_one (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hP : Pinned E P) (hn : ∀ x, ∃ g ∈ P, Near E m g x) :
    Z w c ⊥ E (pw z P) ≤
      (1 + (1 - z) * pinCost w c ^ m) ^ Fintype.card V * Z w c ⊥ E (pw 1 P) := by
  have hC := one_le_pinCost hc hc0
  have h1z : 0 ≤ 1 - z := by linarith
  refine Z_pwt_induction (by positivity) fun T v hv => ?_
  have hb := box_pwt (insert v T) hz hz1 hP
  obtain ⟨g, hg, hnear⟩ := hn v
  have h₁ := hb.pin_near hw hc hc0 (by rw [pwt, ite_eq_left hg]) hnear
  have h₂ := hb.Z_pos hw hc hc0.ne
  rw [pwt_step hv, Z_interp]
  have h₃ := mul_le_mul_of_nonneg_left h₁ h1z
  nlinarith

theorem Z_one_le (hw : 0 < w) (hc : 0 < c) (hz : 0 < z) (hz1 : z ≤ 1) (hP : Pinned E P) :
    z ^ Fintype.card V * Z w c ⊥ E (pw 1 P) ≤ Z w c ⊥ E (pw z P) ∧
      Z w c ⊥ E (pw z P) ≤ Z w c ⊥ E (pw 1 P) := by
  have hc' : -1 - w < c := by linarith
  constructor
  · have key : ∀ T : Finset V, z ^ T.card * Z w c ⊥ E (pwt z P T) ≤ Z w c ⊥ E (pw z P) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have : pwt z P ∅ = pw z P := by funext x; simp [pw, pwt]
        rw [this]; simp
      | insert v T hv ih =>
        refine le_trans ?_ ih
        rw [Finset.card_insert_of_notMem hv, pow_succ, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [pwt_step hv, Z_interp]
        have hb := box_pwt (insert v T) hz.le hz1 hP
        have := mul_nonneg (sub_nonneg.2 hz1) ((hb.update_zero v).Z_pos hw hc' hc.ne').le
        linarith
    have h : pwt z P univ = pw 1 P := by funext x; simp [pw, pwt]
    have := key univ
    rwa [h, Finset.card_univ] at this
  · have := Z_pwt_induction (E := E) (P := P) (w := w) (c := c) (z := z) zero_le_one fun T v hv => by
      have hb := box_pwt (insert v T) hz.le hz1 hP
      have h₁ := hb.pin_le_Z hw hc v
      rw [pwt_step hv, Z_interp]
      have := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hz1)
      linarith
    simpa using this

theorem Z_one_le_pw (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hP : Pinned E P) : Z w c ⊥ E (pw 1 P) ≤ Z w c ⊥ E (pw z P) := by
  have key : ∀ T : Finset V, Z w c ⊥ E (pwt z P T) ≤ Z w c ⊥ E (pw z P) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : pwt z P ∅ = pw z P := by funext x; simp [pw, pwt]
      rw [this]
    | insert v T hv ih =>
      refine le_trans ?_ ih
      rw [pwt_step hv, Z_interp]
      have h₁ := (box_pwt (insert v T) hz hz1 hP).Z_le_pin hw hc hc0 v
      have := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hz1)
      linarith
  have h : pwt z P univ = pw 1 P := by funext x; simp [pw, pwt]
  exact h ▸ key univ

end TutteGrowth
