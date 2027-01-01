import Conjectures.UniquenessThresholdSpanningTrees.Words
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Tactic.Group

/-!
# The group `Λ`

`L` is the free product of `⟨ω⟩` of order 100 and `⟨η⟩` of order three, written as the semidirect
product of the free product of the conjugates `ω^i ⟨η⟩ ω^{-i}` with `⟨ω⟩`. The theorem
`lamEquiv` is the isomorphism with the free product. `om j` is `ω^j`, `et u` is a power of `η` and
`jL` is the embedding of `C` with `η ↦ η` and `η' ↦ ω⁻¹ η ω`.

For `x : L` the value `qq x` is the power of `η` with which the reduced word of `x` begins. It is the
polygon at the edge `⟨η⟩` beyond which the element `x` lies.
-/

open Monoid
open MinimalSpanningForests (FP ltr idx len idx_one idx_cons len_cons idx_ltr fp_induction fp_cases
  idx_eq_none ltr_eq_one idx_mul_ltr relabel relabel_ltr relabel_idx_len relabel_comp relabel_id)

namespace UniquenessThresholdSpanningTrees

/-- The number of sides of the polygons. -/
abbrev nn : ℕ := 100

/-- The cyclic group of order 100. -/
abbrev Zn := Multiplicative (ZMod nn)

/-- The action of `⟨ω⟩` on the free product of the conjugates of `⟨η⟩`. -/
noncomputable def rot : Zn →* MulAut (FP (ZMod nn) Z3) where
  toFun j :=
    { relabel (M := Z3) (fun i : ZMod nn ↦ j.toAdd + i) with
      invFun := relabel fun i : ZMod nn ↦ -j.toAdd + i
      left_inv := fun w ↦ by
        change relabel _ (relabel _ w) = w
        rw [relabel_comp, show _ ∘ _ = id from funext fun y ↦ by simp]
        exact relabel_id w
      right_inv := fun w ↦ by
        change relabel _ (relabel _ w) = w
        rw [relabel_comp, show _ ∘ _ = id from funext fun y ↦ by simp]
        exact relabel_id w }
  map_one' := MulEquiv.ext fun w ↦ by
    change relabel (fun i : ZMod nn ↦ 0 + i) w = w
    rw [show (fun i : ZMod nn ↦ 0 + i) = id from funext zero_add]
    exact relabel_id w
  map_mul' x y := MulEquiv.ext fun w ↦ by
    change relabel _ w = relabel _ (relabel _ w)
    rw [relabel_comp]
    congr 2
    ext z; simp [add_assoc]

/-- The group `Λ`. -/
abbrev L := FP (ZMod nn) Z3 ⋊[rot] Zn

lemma rot_ltr (j : Zn) (i : ZMod nn) (u : Z3) : rot j (ltr i u) = ltr (j.toAdd + i) u :=
  relabel_ltr _ _ _

/-- The element `ω^j`. -/
noncomputable def om (j : ZMod nn) : L := SemidirectProduct.inr (Multiplicative.ofAdd j)

/-- The powers of `η`. -/
noncomputable def et : Z3 →* L := SemidirectProduct.inl.comp (ltr 0)

/-- The exponent of `ω`. -/
def ix (x : L) : ZMod nn := x.right.toAdd

@[simp] lemma om_left (j : ZMod nn) : (om j).left = 1 := rfl
@[simp] lemma ix_om (j : ZMod nn) : ix (om j) = j := rfl
@[simp] lemma et_left (u : Z3) : (et u).left = ltr 0 u := rfl
@[simp] lemma ix_et (u : Z3) : ix (et u) = 0 := rfl
@[simp] lemma ix_one : ix 1 = 0 := rfl
@[simp] lemma ix_mul (x y : L) : ix (x * y) = ix x + ix y := rfl

lemma lam_ext {x y : L} (h1 : x.left = y.left) (h2 : ix x = ix y) : x = y :=
  SemidirectProduct.ext h1 h2

@[simp] lemma mul_om_left (x : L) (j : ZMod nn) : (x * om j).left = x.left := by
  rw [SemidirectProduct.mul_left, om_left, map_one, mul_one]

@[simp] lemma mul_et_left (x : L) (u : Z3) : (x * et u).left = x.left * ltr (ix x) u := by
  rw [SemidirectProduct.mul_left, et_left, rot_ltr, add_zero]; rfl

lemma om_add (i j : ZMod nn) : om (i + j) = om i * om j :=
  lam_ext (by rw [mul_om_left]; rfl) (by simp)

@[simp] lemma om_zero : om 0 = 1 := rfl

lemma om_neg (j : ZMod nn) : om (-j) = (om j)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← om_add, neg_add_cancel, om_zero])

lemma om_inj {i j : ZMod nn} : om i = om j ↔ i = j :=
  ⟨fun h ↦ by have := congrArg ix h; simpa using this, fun h ↦ by rw [h]⟩

lemma et_inj {u v : Z3} : et u = et v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg SemidirectProduct.left h
  exact Monoid.CoprodI.of_injective (M := fun _ : ZMod nn ↦ Z3) _ this

/-- The conjugate `ω^j η^u ω^{-j}`. -/
lemma om_mul_et (j : ZMod nn) (u : Z3) :
    om j * et u * om (-j) = SemidirectProduct.inl (ltr j u) :=
  lam_ext (by rw [mul_om_left, mul_et_left, om_left, one_mul, ix_om]; rfl) (by simp; rfl)

/-- Induction on the number of letters, appending letters on the right. -/
lemma lam_induction {P : L → Prop} (h1 : P 1) (h2 : ∀ x j, P x → P (x * om j))
    (h3 : ∀ x u, P x → P (x * et u)) (x : L) : P x := by
  have key : ∀ w : FP (ZMod nn) Z3, ∀ i : ZMod nn, P ⟨w, Multiplicative.ofAdd i⟩ := by
    intro w
    induction w using c_induction with
    | h1 => intro i; have := h2 1 i h1; rwa [one_mul] at this
    | h2 g t u ih =>
      intro i
      have := h2 _ (i - t) (h3 _ u (ih t))
      convert this using 1
      refine lam_ext ?_ ?_
      · rw [mul_om_left, mul_et_left]; rfl
      · rw [ix_mul, ix_mul, ix_et, ix_om]; change i = t + 0 + (i - t); ring
  exact key x.left (ix x)

/-- The homomorphism on the free product of the conjugates of `⟨η⟩`. -/
noncomputable def liftN : FP (ZMod nn) Z3 →* Coprod Zn Z3 := CoprodI.lift fun i : ZMod nn ↦
  (MulAut.conj (Coprod.inl (N := Z3) (Multiplicative.ofAdd i))).toMonoidHom.comp
    (Coprod.inr (M := Zn))

private lemma liftN_ltr (i : ZMod nn) (u : Z3) : liftN (ltr i u) =
    Coprod.inl (Multiplicative.ofAdd i) * Coprod.inr u *
      (Coprod.inl (Multiplicative.ofAdd i))⁻¹ := CoprodI.lift_of _ _

private lemma liftN_rot (j : Zn) : liftN.comp (rot j).toMonoidHom =
    (MulAut.conj (Coprod.inl (N := Z3) j)).toMonoidHom.comp liftN := by
  refine CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun u ↦ ?_
  change liftN (rot j (ltr i u)) = Coprod.inl j * liftN (ltr i u) * (Coprod.inl j)⁻¹
  rw [rot_ltr, liftN_ltr, liftN_ltr, ofAdd_add, map_mul, ofAdd_toAdd]; group

/-- The isomorphism of `L` with the free product of cyclic groups of orders 100 and 3. -/
noncomputable def lamEquiv : Coprod Zn Z3 ≃* L := by
  refine MulEquiv.ofBijective (Coprod.lift SemidirectProduct.inr et) ?_
  let F : L →* Coprod Zn Z3 := SemidirectProduct.lift liftN Coprod.inl liftN_rot
  have e1 : F.comp (Coprod.lift SemidirectProduct.inr et) = MonoidHom.id _ := by
    refine Coprod.hom_ext (MonoidHom.ext fun j ↦ ?_) (MonoidHom.ext fun u ↦ ?_)
    · change F (Coprod.lift SemidirectProduct.inr et (Coprod.inl j)) = Coprod.inl j
      rw [Coprod.lift_apply_inl]
      exact SemidirectProduct.lift_inr _ _ _ _
    · change F (Coprod.lift SemidirectProduct.inr et (Coprod.inr u)) = Coprod.inr u
      rw [Coprod.lift_apply_inr]
      refine (SemidirectProduct.lift_inl _ _ _ _).trans ?_
      rw [liftN_ltr, ofAdd_zero, map_one, one_mul, inv_one, mul_one]
  refine ⟨Function.LeftInverse.injective (g := F) (DFunLike.congr_fun e1), fun x ↦ ?_⟩
  · induction x using lam_induction with
    | h1 => exact ⟨1, map_one _⟩
    | h2 x j ih =>
      obtain ⟨a, rfl⟩ := ih
      exact ⟨a * Coprod.inl (Multiplicative.ofAdd j), by rw [map_mul, Coprod.lift_apply_inl]; rfl⟩
    | h3 x u ih =>
      obtain ⟨a, rfl⟩ := ih
      exact ⟨a * Coprod.inr u, by rw [map_mul, Coprod.lift_apply_inr]⟩

/-! ## The subgroup `C` -/

/-- The index of the conjugate for the two factors of `C`. -/
def pos : Bool → ZMod nn
  | true => 0
  | false => -1

lemma pos_injective : Function.Injective pos := by
  decide

/-- The embedding of `C` into the free product of the conjugates of `⟨η⟩`. -/
noncomputable def emb : C →* FP (ZMod nn) Z3 := CoprodI.lift fun t ↦ ltr (pos t)

@[simp] lemma emb_ltr (t : Bool) (u : Z3) : emb (ltr t u) = ltr (pos t) u := CoprodI.lift_of _ _

/-- The embedding `η ↦ η`, `η' ↦ ω⁻¹ η ω`. -/
noncomputable def jL : C →* L := SemidirectProduct.inl.comp emb

@[simp] lemma jL_left (c : C) : (jL c).left = emb c := rfl
@[simp] lemma ix_jL (c : C) : ix (jL c) = 0 := rfl

lemma jL_true (u : Z3) : jL (ltr true u) = et u := by rw [jL, MonoidHom.comp_apply, emb_ltr]; rfl

lemma jL_false (u : Z3) : jL (ltr false u) = om (-1) * et u * om 1 := by
  have := om_mul_et (-1) u
  rw [neg_neg] at this
  rw [this, jL, MonoidHom.comp_apply, emb_ltr]; rfl

lemma emb_idx_len (w : C) : idx (emb w) = (idx w).map pos ∧ len (emb w) = len w := by
  induction w using fp_induction with
  | h1 => simp [len_one]
  | h2 i m w hm hi ih =>
    have : idx (emb w) ≠ some (pos i) := by
      rw [ih.1]
      intro e
      obtain ⟨j, hj, hj'⟩ := Option.map_eq_some_iff.1 e
      exact hi (by rw [hj, pos_injective hj'])
    rw [map_mul, emb_ltr, idx_cons hm this, len_cons hm this, idx_cons hm hi, len_cons hm hi,
      ih.2]
    exact ⟨rfl, rfl⟩

lemma emb_injective : Function.Injective emb := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦ ?_
  have := (emb_idx_len w).2
  rw [hw, len_one] at this
  exact len_eq_zero.1 this.symm

lemma jL_injective : Function.Injective jL := fun _ _ h ↦
  emb_injective (congrArg SemidirectProduct.left h)

lemma pt_emb (t : Bool) (w : C) : pt (pos t) (emb w) = pt t w := by
  induction w using fp_induction with
  | h1 => simp
  | h2 i m w hm hi ih =>
    rw [map_mul, emb_ltr]
    by_cases h : i = t
    · subst h; rw [pt_ltr_mul, pt_ltr_mul, ih]
    · have h1 := (emb_idx_len (ltr i m * w)).1
      rw [idx_cons hm hi, map_mul, emb_ltr] at h1
      rw [pt_of_idx (by rw [h1]; exact fun e ↦ h (pos_injective (Option.some.inj e))),
        pt_of_idx (by rw [idx_cons hm hi]; exact fun e ↦ h (Option.some.inj e))]

/-- The subgroup `C` of `Λ`. -/
noncomputable def CL : Subgroup L := jL.range

/-- The vertices of the complex `X`. -/
abbrev Ver := L ⧸ CL

/-- The vertex `x C`. -/
noncomputable def ve (x : L) : Ver := QuotientGroup.mk x

lemma ve_eq {x y : L} : ve x = ve y ↔ ∃ c, y = x * jL c := by
  rw [ve, ve, QuotientGroup.eq]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, mul_inv_cancel_left]⟩, fun ⟨c, hc⟩ ↦
    ⟨c, by rw [hc, inv_mul_cancel_left]⟩⟩

@[simp] lemma ve_mul_jL (x : L) (c : C) : ve (x * jL c) = ve x := (ve_eq.2 ⟨c, rfl⟩).symm

lemma ve_mul_et (x : L) (u : Z3) : ve (x * et u) = ve x := by rw [← jL_true, ve_mul_jL]

lemma ve_mul_et_om (x : L) (u : Z3) : ve (x * et u * om 1) = ve (x * om 1) := by
  have : x * et u * om 1 = x * om 1 * jL (ltr false u) := by
    rw [jL_false, om_neg]; group
  rw [this, ve_mul_jL]

lemma smul_ve (x y : L) : x • ve y = ve (x * y) := rfl

lemma ve_mul_left {g x y : L} : ve (g * x) = ve (g * y) ↔ ve x = ve y := by
  rw [ve_eq, ve_eq]; exact exists_congr fun c ↦ by rw [mul_assoc, mul_right_inj]

/-! ## The three parts at an edge -/

/-- The power of `η` with which the reduced word of `x` begins. -/
noncomputable def qq (x : L) : Z3 := pt 0 x.left

@[simp] lemma qq_one : qq 1 = 1 := pt_one _
@[simp] lemma qq_et (u : Z3) : qq (et u) = u := pt_ltr _ _
@[simp] lemma qq_om (j : ZMod nn) : qq (om j) = 1 := pt_one _
@[simp] lemma qq_mul_om (x : L) (j : ZMod nn) : qq (x * om j) = qq x := by rw [qq, mul_om_left]; rfl

lemma qq_et_mul (u : Z3) (x : L) : qq (et u * x) = u * qq x := by
  have : (et u * x).left = ltr 0 u * x.left := by
    rw [SemidirectProduct.mul_left]; change _ * rot 1 _ = _; rw [map_one]; rfl
  rw [qq, this, pt_ltr_mul]; rfl

lemma qq_mul_et {x : L} (h : ∀ v, x ≠ et v) (u : Z3) : qq (x * et u) = qq x := by
  rw [qq, mul_et_left]
  by_cases hx : ix x = 0
  · rw [hx]
    exact pt_mul_eq (fun v hv ↦ h v (lam_ext hv hx)) u
  · exact pt_mul_ne hx _ _

lemma qq_jL (c : C) : qq (jL c) = pt true c := pt_emb true c

/-- For the face `ω C` the part of a vertex is its first syllable of the other type. -/
lemma qq_om_mul_jL (c : C) : qq (om 1 * jL c) = pt false c := by
  have h : (om 1 * jL c).left = rot (Multiplicative.ofAdd 1) (emb c) := by
    rw [SemidirectProduct.mul_left, om_left, one_mul]; rfl
  rw [qq, h]
  induction c using fp_induction with
  | h1 => simp
  | h2 i m w hm hi ih =>
    have h1 : idx (rot (Multiplicative.ofAdd 1) (emb (ltr i m * w))) = some (1 + pos i) := by
      have h2 := (relabel_idx_len (M := Z3) (add_right_injective (1 : ZMod nn))
        (emb (ltr i m * w))).1
      rw [(emb_idx_len _).1, idx_cons hm hi] at h2
      exact h2
    by_cases h : i = false
    · subst h
      rw [map_mul, map_mul, emb_ltr, rot_ltr]
      have : (Multiplicative.ofAdd (1 : ZMod nn)).toAdd + pos false = 0 := by decide
      rw [this, pt_ltr_mul, pt_ltr_mul, ih]
      rw [SemidirectProduct.mul_left, om_left, one_mul]; rfl
    · have h3 : i = true := by simpa using h
      subst h3
      rw [pt_of_idx (by rw [h1]; decide), pt_of_idx (by rw [idx_cons hm hi]; decide)]

end UniquenessThresholdSpanningTrees
