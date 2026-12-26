import Conjectures.CillerueloQuasiSidon.RolesBinary
import Mathlib.Data.Fintype.BigOperators

/-!
# One coordinate plane of the role-separating code (roles.md)

Fix a finite field `F` with `2 ≠ 0` and a nonsquare `q` outside `{-1, -3, -1/3}`
(`GoodQ q`), and put `c = (1+q)/2`, `d = -(1+q⁻¹)/2`. For each possible largest scale `k`,
roles.md uses a plane over `F` with the points

| role `X`, scale `a` | point | role `Y`, scale `b` | point |
| --- | --- | --- | --- |
| `a < k` | `P_1(x)` | `b ≠ k` | `P_{-1}(y)` |
| `a = k` | `P_c(x)` | `b = k` | `P_d(y)` |
| `a > k` | `V(x)` | | |

where `P_α(x) = (x, α x^2)` and `V(x) = (0, x)`, together with three binary codes (from
`RolesBinary`) for the pairs `(P_c, P_{-1})`, `(P_d, P_1)` and `(P_c, P_d)`. In each pair the
first curve belongs to the role whose scale equals `k`.

* `XSet q a k` and `YSet q b k` are the sets of components of the two roles.
* `plane_order`: if `a = k > b` and `a' < k = b'`, equal plane sums force the linear relation
  `2y + (1+q)u = 0` between the parameters of the first configuration (the quadratic character
  test); such pairs are discarded.
* `plane_recover`: once the scales are known, the sum of the components determines both
  components, provided `x + y ≠ 0` in the case `(P_1, P_{-1})`.
* `card_XSet`, `card_YSet`: `(16 if a = k) |XSet| = |F| 2^{e₁} 2^μ 2^{e₃}` and
  `(4 if b = k) |YSet| = |F| 2^μ 2^{e₂} 2^μ`, so that the product of the two counts over all
  planes loses exactly the factor `64`.
* `card_YSet_filter`: the parameter of `Y` takes each value equally often.
-/

namespace CillerueloQuasiSidon

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The admissible nonsquares. -/
structure GoodQ (q : F) : Prop where
  two : (2 : F) ≠ 0
  nsq : ¬ IsSquare q
  ne_neg_one : q + 1 ≠ 0
  ne_neg_three : q + 3 ≠ 0
  ne_neg_third : 3 * q + 1 ≠ 0

/-- `c = (1+q)/2`. -/
noncomputable def cc (q : F) : F := (1 + q) / 2

/-- `d = -(1+q⁻¹)/2`. -/
noncomputable def dd (q : F) : F := -(1 + q⁻¹) / 2

/-- The parabola point `P_α(x) = (x, α x^2)`. -/
def para (α x : F) : F × F := (x, α * x ^ 2)

/-- The vertical point `V(x) = (0, x)`. -/
def vert (x : F) : F × F := (0, x)

namespace GoodQ

variable {q : F} (hq : GoodQ q)
include hq
omit [Fintype F] [DecidableEq F]

lemma ne_zero : q ≠ 0 := fun h => hq.nsq (h ▸ ⟨0, by ring⟩)
lemma ne_one : q - 1 ≠ 0 := fun h => hq.nsq ⟨1, by linear_combination h⟩

lemma cc_ne_zero : cc q ≠ 0 := by
  unfold cc; intro h; apply hq.ne_neg_one
  field_simp [hq.two] at h; linear_combination h
lemma cc_add_neg_one : cc q + -1 ≠ 0 := by
  unfold cc; intro h; apply hq.ne_one
  field_simp [hq.two] at h; linear_combination h
lemma cc_ne_neg_one : cc q ≠ -1 := by
  unfold cc; intro h; apply hq.ne_neg_three
  field_simp [hq.two] at h; linear_combination h
lemma dd_ne_zero : dd q ≠ 0 := by
  unfold dd; intro h; apply hq.ne_neg_one
  have := hq.ne_zero
  field_simp [hq.two] at h; linear_combination -h
lemma dd_add_one : dd q + 1 ≠ 0 := by
  unfold dd; intro h; apply hq.ne_one
  have := hq.ne_zero
  field_simp [hq.two] at h; linear_combination h
lemma dd_ne_one : dd q ≠ 1 := by
  unfold dd; intro h; apply hq.ne_neg_third
  have := hq.ne_zero
  field_simp [hq.two] at h; linear_combination -h
lemma cc_add_dd : cc q + dd q ≠ 0 := by
  unfold cc dd; intro h
  have h0 := hq.ne_zero
  field_simp [hq.two] at h
  have : (q - 1) * (q + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact hq.ne_one h'
  · exact hq.ne_neg_one h'
lemma cc_ne_dd : cc q ≠ dd q := by
  unfold cc dd; intro h
  have h0 := hq.ne_zero
  field_simp [hq.two] at h
  have : (q + 1) * (q + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h' <;> exact hq.ne_neg_one h'
lemma two_cc : 2 * cc q = 1 + q := by unfold cc; field_simp [hq.two]
lemma two_dd_q : 2 * dd q * q = -(1 + q) := by
  unfold dd; have := hq.ne_zero; field_simp [hq.two]; ring

end GoodQ

/-! ### Decoding one pair of parabolas -/

/-- The two preimages and the binary vectors together: equal sums with the first role on its
curve and the second role on its curve force equal parameters and equal vectors. -/
theorem pair_decode {α β : F} (h2 : (2 : F) ≠ 0) (hβ : β ≠ 0) (hab : α + β ≠ 0)
    (hamb : α ≠ β) {x y x' y' : F} (hs : x + y = x' + y')
    (hsq : α * x ^ 2 + β * y ^ 2 = α * x' ^ 2 + β * y' ^ 2)
    {f f' : BCode α β} (hf : f ∈ firstOn α β x) (hf' : f' ∈ firstOn α β x')
    {u u' : Fin (msgLen F) → ZMod 2}
    (h : f + secondVec α β (orbitsSnd α β y) u = f' + secondVec α β (orbitsSnd α β y') u') :
    x = x' ∧ y = y' ∧ f = f' ∧ u = u' := by
  have hxy : (x', y') = (x, y) := by
    rcases parabola_pair_preimages hab hs hsq with h1 | h1
    · exact h1
    · have hsig : sig α β (x, y) = (x', y') := h1.symm
      by_cases hfix : sig α β (x, y) = (x, y)
      · rw [← hsig, hfix]
      · exfalso
        have key := binary_resolve h2 hab hfix hf (by rw [hsig]; exact hf') u u'
        rw [hsig] at key
        exact key h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  exact ⟨rfl, rfl, binary_recover_on (fun z => msgLen_le_sSet_snd h2 hβ hab hamb _ z) hf hf' h⟩

/-! ### The components of one plane -/

/-- The components of one plane: a point and three binary vectors. -/
abbrev PComp (q : F) :=
  (F × F) × (BCode (cc q) (-1) × (BCode (dd q) 1 × BCode (cc q) (dd q)))

noncomputable instance instFintypePComp (q : F) : Fintype (PComp q) :=
  inferInstanceAs (Fintype ((F × F) × (BCode (cc q) (-1) × (BCode (dd q) 1 × BCode (cc q) (dd q)))))

noncomputable instance instDecidableEqPComp (q : F) : DecidableEq (PComp q) :=
  inferInstanceAs (DecidableEq ((F × F) × (BCode (cc q) (-1) ×
    (BCode (dd q) 1 × BCode (cc q) (dd q)))))

/-- The components of role `X` at scale `a` in the plane of `k`. -/
noncomputable def XSet (q : F) (a k : ℕ) : Finset (PComp q) :=
  if a < k then
    univ.biUnion fun x => {para 1 x} ×ˢ (firstOff (cc q) (-1) ×ˢ
      (secondOn (dd q) 1 x ×ˢ firstOff (cc q) (dd q)))
  else if a = k then
    univ.biUnion fun x => {para (cc q) x} ×ˢ (firstOn (cc q) (-1) x ×ˢ
      (secondOff (dd q) 1 ×ˢ firstOn (cc q) (dd q) x))
  else
    univ.biUnion fun x => {vert x} ×ˢ (firstOff (cc q) (-1) ×ˢ
      (secondOff (dd q) 1 ×ˢ firstOff (cc q) (dd q)))

/-- The components of role `Y` at scale `b` in the plane of `k`. -/
noncomputable def YSet (q : F) (b k : ℕ) : Finset (PComp q) :=
  if b = k then
    univ.biUnion fun y => {para (dd q) y} ×ˢ (secondOff (cc q) (-1) ×ˢ
      (firstOn (dd q) 1 y ×ˢ secondOn (cc q) (dd q) y))
  else
    univ.biUnion fun y => {para (-1) y} ×ˢ (secondOn (cc q) (-1) y ×ˢ
      (firstOff (dd q) 1 ×ˢ secondOff (cc q) (dd q)))

section Decode

variable {q : F} (hq : GoodQ q)
include hq

/-- **The character test in one plane.** If `a = k > b` and `a' < k = b'`, equal sums of
the plane points force `2y + (1+q)u = 0` for the parameters `u` of `X` and `y` of `Y` in the
first configuration. -/
theorem plane_order {k b a' : ℕ} (hb : b ≠ k) (ha' : a' < k) {X Y X' Y' : PComp q}
    (hX : X ∈ XSet q k k) (hY : Y ∈ YSet q b k) (hX' : X' ∈ XSet q a' k)
    (hY' : Y' ∈ YSet q k k) (h : X.1 + Y.1 = X'.1 + Y'.1) :
    2 * Y.1.1 + (1 + q) * X.1.1 = 0 := by
  simp only [XSet, YSet, lt_irrefl, ite_false, ite_true, hb, ha'] at hX hY hX' hY'
  simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hX hY hX' hY'
  obtain ⟨u, hu, -⟩ := hX
  obtain ⟨y, hy, -⟩ := hY
  obtain ⟨x, hx, -⟩ := hX'
  obtain ⟨v, hv, -⟩ := hY'
  rw [hu, hy, hx, hv] at h
  rw [hu, hy]
  simp only [para, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, -, h3⟩ := parabola_character_test hq.nsq hq.two_cc hq.two_dd_q h1
    (by linear_combination h2)
  have : v = -q * u := (parabola_character_test hq.nsq hq.two_cc hq.two_dd_q h1
    (by linear_combination h2)).1
  linear_combination h3 + this

/-- **Recovery in one plane.** With both scales known, the sum of the components determines
both components, provided the parameters satisfy `x + y ≠ 0` in the case `(P_1, P_{-1})`. -/
theorem plane_recover {a b k : ℕ} {X X' Y Y' : PComp q}
    (hX : X ∈ XSet q a k) (hX' : X' ∈ XSet q a k) (hY : Y ∈ YSet q b k)
    (hY' : Y' ∈ YSet q b k) (h : X + Y = X' + Y')
    (hret : a < k → b ≠ k → X.1.1 + Y.1.1 ≠ 0) : X = X' ∧ Y = Y' := by
  have h2 := hq.two
  rcases lt_trichotomy a k with hak | rfl | hak
  · by_cases hbk : b = k
    · -- `(P_1, P_d)`: pair 2 with first role `Y`
      subst hbk
      simp only [XSet, YSet, hak, ite_true] at hX hX' hY hY'
      simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hX hX' hY hY'
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hX
      obtain ⟨x', hx1', hx2', hx3', hx4'⟩ := hX'
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hY
      obtain ⟨y', hy1', hy2', hy3', hy4'⟩ := hY'
      obtain ⟨X1, X2, X3, X4⟩ := X
      obtain ⟨X1', X2', X3', X4'⟩ := X'
      obtain ⟨Y1, Y2, Y3, Y4⟩ := Y
      obtain ⟨Y1', Y2', Y3', Y4'⟩ := Y'
      simp only at hx1 hx2 hx3 hx4 hx1' hx2' hx3' hx4' hy1 hy2 hy3 hy4 hy1' hy2' hy3' hy4'
      subst hx1 hx1' hy1 hy1'
      simp only [para, Prod.mk_add_mk, Prod.mk.injEq] at h
      obtain ⟨⟨hp1, hp2⟩, hb1, hb2, hb3⟩ := h
      obtain ⟨u, -, rfl⟩ := mem_image.1 hx3
      obtain ⟨u', -, rfl⟩ := mem_image.1 hx3'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := pair_decode h2 one_ne_zero hq.dd_add_one hq.dd_ne_one
        (x := y) (y := x) (x' := y') (y' := x') (by linear_combination hp1)
        (by linear_combination hp2) hy3 hy3' (by rw [add_comm, hb2, add_comm])
      obtain ⟨s, -, rfl⟩ := mem_image.1 hy2
      obtain ⟨s', -, rfl⟩ := mem_image.1 hy2'
      obtain ⟨t, -, rfl⟩ := mem_image.1 hy4
      obtain ⟨t', -, rfl⟩ := mem_image.1 hy4'
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx2 hx2' hb1 rfl
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx4 hx4' hb3 rfl
      exact ⟨rfl, rfl⟩
    · simp only [XSet, YSet, hak, ite_true, hbk, ite_false] at hX hX' hY hY'
      simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hX hX' hY hY'
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hX
      obtain ⟨x', hx1', hx2', hx3', hx4'⟩ := hX'
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hY
      obtain ⟨y', hy1', hy2', hy3', hy4'⟩ := hY'
      have hne : x + y ≠ 0 := by
        have := hret hak hbk; rwa [hx1, hy1] at this
      obtain ⟨X1, X2, X3, X4⟩ := X
      obtain ⟨X1', X2', X3', X4'⟩ := X'
      obtain ⟨Y1, Y2, Y3, Y4⟩ := Y
      obtain ⟨Y1', Y2', Y3', Y4'⟩ := Y'
      simp only at hx1 hx2 hx3 hx4 hx1' hx2' hx3' hx4' hy1 hy2 hy3 hy4 hy1' hy2' hy3' hy4'
      subst hx1 hx1' hy1 hy1'
      simp only [para, Prod.mk_add_mk, Prod.mk.injEq] at h
      obtain ⟨⟨hp1, hp2⟩, hb1, hb2, hb3⟩ := h
      obtain ⟨rfl, rfl⟩ := parabola_one_neg_one h2 hne hp1 (by linear_combination hp2)
      obtain ⟨s, -, rfl⟩ := mem_image.1 hy2
      obtain ⟨s', -, rfl⟩ := mem_image.1 hy2'
      obtain ⟨u, -, rfl⟩ := mem_image.1 hx3
      obtain ⟨u', -, rfl⟩ := mem_image.1 hx3'
      obtain ⟨v, -, rfl⟩ := mem_image.1 hy4
      obtain ⟨v', -, rfl⟩ := mem_image.1 hy4'
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx2 hx2' hb1 rfl
      obtain ⟨rfl, rfl⟩ := binary_recover_off hy3 hy3' (by rw [add_comm, hb2, add_comm]) rfl
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx4 hx4' hb3 rfl
      exact ⟨rfl, rfl⟩
  · by_cases hbk : b = a
    · -- `(P_c, P_d)`: pair 3
      subst hbk
      simp only [XSet, YSet, lt_irrefl, ite_false, ite_true] at hX hX' hY hY'
      simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hX hX' hY hY'
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hX
      obtain ⟨x', hx1', hx2', hx3', hx4'⟩ := hX'
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hY
      obtain ⟨y', hy1', hy2', hy3', hy4'⟩ := hY'
      obtain ⟨X1, X2, X3, X4⟩ := X
      obtain ⟨X1', X2', X3', X4'⟩ := X'
      obtain ⟨Y1, Y2, Y3, Y4⟩ := Y
      obtain ⟨Y1', Y2', Y3', Y4'⟩ := Y'
      simp only at hx1 hx2 hx3 hx4 hx1' hx2' hx3' hx4' hy1 hy2 hy3 hy4 hy1' hy2' hy3' hy4'
      subst hx1 hx1' hy1 hy1'
      simp only [para, Prod.mk_add_mk, Prod.mk.injEq] at h
      obtain ⟨⟨hp1, hp2⟩, hb1, hb2, hb3⟩ := h
      obtain ⟨u, -, rfl⟩ := mem_image.1 hy4
      obtain ⟨u', -, rfl⟩ := mem_image.1 hy4'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := pair_decode h2 hq.dd_ne_zero hq.cc_add_dd hq.cc_ne_dd hp1
        hp2 hx4 hx4' hb3
      obtain ⟨s, -, rfl⟩ := mem_image.1 hy2
      obtain ⟨s', -, rfl⟩ := mem_image.1 hy2'
      obtain ⟨t, -, rfl⟩ := mem_image.1 hx3
      obtain ⟨t', -, rfl⟩ := mem_image.1 hx3'
      obtain ⟨rfl, rfl⟩ := binary_recover_on
        (fun z => msgLen_le_sSet_empty h2 (by norm_num) hq.cc_add_neg_one z) hx2 hx2' hb1
      obtain ⟨rfl, rfl⟩ := binary_recover_on
        (fun z => msgLen_le_sSet_empty h2 one_ne_zero hq.dd_add_one z) hy3 hy3'
        (by rw [add_comm, hb2, add_comm])
      exact ⟨rfl, rfl⟩
    · -- `(P_c, P_{-1})`: pair 1
      simp only [XSet, YSet, lt_irrefl, ite_false, ite_true, hbk] at hX hX' hY hY'
      simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hX hX' hY hY'
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hX
      obtain ⟨x', hx1', hx2', hx3', hx4'⟩ := hX'
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hY
      obtain ⟨y', hy1', hy2', hy3', hy4'⟩ := hY'
      obtain ⟨X1, X2, X3, X4⟩ := X
      obtain ⟨X1', X2', X3', X4'⟩ := X'
      obtain ⟨Y1, Y2, Y3, Y4⟩ := Y
      obtain ⟨Y1', Y2', Y3', Y4'⟩ := Y'
      simp only at hx1 hx2 hx3 hx4 hx1' hx2' hx3' hx4' hy1 hy2 hy3 hy4 hy1' hy2' hy3' hy4'
      subst hx1 hx1' hy1 hy1'
      simp only [para, Prod.mk_add_mk, Prod.mk.injEq] at h
      obtain ⟨⟨hp1, hp2⟩, hb1, hb2, hb3⟩ := h
      obtain ⟨u, -, rfl⟩ := mem_image.1 hy2
      obtain ⟨u', -, rfl⟩ := mem_image.1 hy2'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := pair_decode h2 (by norm_num) hq.cc_add_neg_one
        hq.cc_ne_neg_one hp1 hp2 hx2 hx2' hb1
      obtain ⟨s, -, rfl⟩ := mem_image.1 hx3
      obtain ⟨s', -, rfl⟩ := mem_image.1 hx3'
      obtain ⟨t, -, rfl⟩ := mem_image.1 hy4
      obtain ⟨t', -, rfl⟩ := mem_image.1 hy4'
      obtain ⟨rfl, rfl⟩ := binary_recover_off hy3 hy3' (by rw [add_comm, hb2, add_comm]) rfl
      obtain ⟨rfl, rfl⟩ := binary_recover_on
        (fun z => msgLen_le_sSet_empty h2 hq.dd_ne_zero hq.cc_add_dd z) hx4 hx4' hb3
      exact ⟨rfl, rfl⟩
  · have hnlt : ¬ a < k := not_lt.2 hak.le
    have hne : a ≠ k := (ne_of_lt hak).symm
    by_cases hbk : b = k
    · subst hbk
      simp only [XSet, YSet, hnlt, hne, ite_false, ite_true] at hX hX' hY hY'
      simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hX hX' hY hY'
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hX
      obtain ⟨x', hx1', hx2', hx3', hx4'⟩ := hX'
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hY
      obtain ⟨y', hy1', hy2', hy3', hy4'⟩ := hY'
      obtain ⟨X1, X2, X3, X4⟩ := X
      obtain ⟨X1', X2', X3', X4'⟩ := X'
      obtain ⟨Y1, Y2, Y3, Y4⟩ := Y
      obtain ⟨Y1', Y2', Y3', Y4'⟩ := Y'
      simp only at hx1 hx2 hx3 hx4 hx1' hx2' hx3' hx4' hy1 hy2 hy3 hy4 hy1' hy2' hy3' hy4'
      subst hx1 hx1' hy1 hy1'
      simp only [para, vert, Prod.mk_add_mk, Prod.mk.injEq, zero_add] at h
      obtain ⟨⟨rfl, hp2⟩, hb1, hb2, hb3⟩ := h
      obtain rfl : x = x' := by linear_combination hp2
      obtain ⟨s, -, rfl⟩ := mem_image.1 hy2
      obtain ⟨s', -, rfl⟩ := mem_image.1 hy2'
      obtain ⟨t, -, rfl⟩ := mem_image.1 hx3
      obtain ⟨t', -, rfl⟩ := mem_image.1 hx3'
      obtain ⟨v, -, rfl⟩ := mem_image.1 hy4
      obtain ⟨v', -, rfl⟩ := mem_image.1 hy4'
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx2 hx2' hb1 rfl
      obtain ⟨rfl, rfl⟩ := binary_recover_on
        (fun z => msgLen_le_sSet_empty h2 one_ne_zero hq.dd_add_one z) hy3 hy3'
        (by rw [add_comm, hb2, add_comm])
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx4 hx4' hb3 rfl
      exact ⟨rfl, rfl⟩
    · simp only [XSet, YSet, hnlt, hne, hbk, ite_false] at hX hX' hY hY'
      simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hX hX' hY hY'
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hX
      obtain ⟨x', hx1', hx2', hx3', hx4'⟩ := hX'
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hY
      obtain ⟨y', hy1', hy2', hy3', hy4'⟩ := hY'
      obtain ⟨X1, X2, X3, X4⟩ := X
      obtain ⟨X1', X2', X3', X4'⟩ := X'
      obtain ⟨Y1, Y2, Y3, Y4⟩ := Y
      obtain ⟨Y1', Y2', Y3', Y4'⟩ := Y'
      simp only at hx1 hx2 hx3 hx4 hx1' hx2' hx3' hx4' hy1 hy2 hy3 hy4 hy1' hy2' hy3' hy4'
      subst hx1 hx1' hy1 hy1'
      simp only [para, vert, Prod.mk_add_mk, Prod.mk.injEq, zero_add] at h
      obtain ⟨⟨rfl, hp2⟩, hb1, hb2, hb3⟩ := h
      obtain rfl : x = x' := by linear_combination hp2
      obtain ⟨s, -, rfl⟩ := mem_image.1 hy2
      obtain ⟨s', -, rfl⟩ := mem_image.1 hy2'
      obtain ⟨t, -, rfl⟩ := mem_image.1 hx3
      obtain ⟨t', -, rfl⟩ := mem_image.1 hx3'
      obtain ⟨v, -, rfl⟩ := mem_image.1 hy4
      obtain ⟨v', -, rfl⟩ := mem_image.1 hy4'
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx2 hx2' hb1 rfl
      obtain ⟨rfl, rfl⟩ := binary_recover_off hy3 hy3' (by rw [add_comm, hb2, add_comm]) rfl
      obtain ⟨rfl, rfl⟩ := binary_recover_off hx4 hx4' hb3 rfl
      exact ⟨rfl, rfl⟩

end Decode

/-! ### Counting -/

omit [Field F] [DecidableEq F] in
/-- A disjoint union of slices, one for each value of the parameter. -/
lemma card_biUnion_slices {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (pt : F → γ)
    (hpt : Function.Injective pt) (S : F → Finset δ) (m : ℕ) (hS : ∀ x, (S x).card = m) :
    (univ.biUnion fun x => {pt x} ×ˢ S x).card = Fintype.card F * m := by
  rw [card_biUnion]
  · simp [hS]
  · intro x _ y _ hxy
    rw [Function.onFun, disjoint_left]
    intro c hc hc'
    simp only [mem_product, mem_singleton] at hc hc'
    exact hxy (hpt (hc.1.symm.trans hc'.1))

omit [Field F] in
/-- One slice of a disjoint union of slices. -/
lemma card_biUnion_slices_filter {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (pt : F → γ)
    (key : γ → F) (hkey : ∀ x, key (pt x) = x) (S : F → Finset δ) (m : ℕ)
    (hS : ∀ x, (S x).card = m) (v : F) :
    ((univ.biUnion fun x => {pt x} ×ˢ S x).filter fun c => key c.1 = v).card = m := by
  have : ((univ.biUnion fun x => {pt x} ×ˢ S x).filter fun c => key c.1 = v) =
      {pt v} ×ˢ S v := by
    ext c
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨x, hx, hs⟩, hk⟩
      rw [hx, hkey] at hk; subst hk; exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨⟨v, hx, hs⟩, by rw [hx, hkey]⟩
  rw [this, card_product, card_singleton, one_mul, hS]

omit [Fintype F] [DecidableEq F] in
lemma para_inj (α : F) : Function.Injective (para α) := fun _ _ h => (Prod.mk.inj h).1
omit [Fintype F] [DecidableEq F] in
lemma vert_inj : Function.Injective (vert : F → F × F) := fun _ _ h => (Prod.mk.inj h).2

lemma card_firstOn' {α β : F} (h2 : (2 : F) ≠ 0) (hβ : β ≠ 0) (hab : α + β ≠ 0)
    (h3 : 3 ≤ Fintype.card F) (x : F) :
    (firstOn α β x).card = 2 ^ Fintype.card (Orb α β) / 4 := by
  rw [← card_firstOn h2 hβ hab h3 x]; omega

section Count

variable {q : F} (hq : GoodQ q) (h3 : 3 ≤ Fintype.card F)
include hq h3

/-- The count of role `X` in one plane. -/
theorem card_XSet (a k : ℕ) :
    (if a = k then 16 else 1) * (XSet q a k).card =
      Fintype.card F * (2 ^ Fintype.card (Orb (cc q) (-1)) *
        (2 ^ msgLen F * 2 ^ Fintype.card (Orb (cc q) (dd q)))) := by
  have h2 := hq.two
  rcases lt_trichotomy a k with hak | rfl | hak
  · simp only [XSet, hak, ite_true, (ne_of_lt hak), ite_false, one_mul]
    rw [card_biUnion_slices _ (para_inj (F := F) 1) _ _ (fun x => by
      rw [card_product, card_product, card_firstOff, secondOn, card_secondVec_image,
        card_firstOff])]
  · simp only [XSet, lt_irrefl, ite_false, ite_true]
    rw [card_biUnion_slices _ (para_inj (F := F) (cc q)) _
      ((firstOn (cc q) (-1) 0).card * ((secondOff (dd q) 1).card *
        (firstOn (cc q) (dd q) 0).card)) (fun x => by
      simp only [card_product, card_firstOn' h2 (by norm_num : (-1 : F) ≠ 0)
        hq.cc_add_neg_one h3, card_firstOn' h2 hq.dd_ne_zero hq.cc_add_dd h3])]
    have e1 := card_firstOn h2 (by norm_num) hq.cc_add_neg_one h3 (0 : F)
    have e3 := card_firstOn h2 hq.dd_ne_zero hq.cc_add_dd h3 (0 : F)
    rw [secondOff, card_secondVec_image, ← e1, ← e3]
    ring
  · have hnlt : ¬ a < k := not_lt.2 hak.le
    have hne : a ≠ k := (ne_of_lt hak).symm
    simp only [XSet, hnlt, hne, ite_false, one_mul]
    rw [card_biUnion_slices _ (vert_inj (F := F)) _ _ (fun x => by
      rw [card_product, card_product, card_firstOff, secondOff, card_secondVec_image,
        card_firstOff])]

/-- The count of role `Y` in one plane. -/
theorem card_YSet (b k : ℕ) :
    (if b = k then 4 else 1) * (YSet q b k).card =
      Fintype.card F * (2 ^ msgLen F * (2 ^ Fintype.card (Orb (dd q) 1) * 2 ^ msgLen F)) := by
  have h2 := hq.two
  by_cases hbk : b = k
  · simp only [YSet, hbk, ite_true]
    rw [card_biUnion_slices _ (para_inj (F := F) (dd q)) _
      ((secondOff (cc q) (-1)).card * ((firstOn (dd q) 1 0).card *
        (secondOn (cc q) (dd q) 0).card)) (fun x => by
      simp only [card_product, card_firstOn' h2 one_ne_zero hq.dd_add_one h3, secondOn,
        card_secondVec_image])]
    have e2 := card_firstOn h2 one_ne_zero hq.dd_add_one h3 (0 : F)
    rw [secondOff, secondOn, card_secondVec_image, card_secondVec_image, ← e2]
    ring
  · simp only [YSet, hbk, ite_false, one_mul]
    rw [card_biUnion_slices _ (para_inj (F := F) (-1)) _ _ (fun x => by
      rw [card_product, card_product, card_firstOff, secondOn, secondOff, card_secondVec_image,
        card_secondVec_image])]

/-- The parameter of role `Y` takes each value equally often. -/
theorem card_YSet_filter (b k : ℕ) (v : F) :
    Fintype.card F * ((YSet q b k).filter fun c => c.1.1 = v).card = (YSet q b k).card := by
  have h2 := hq.two
  by_cases hbk : b = k
  · simp only [YSet, hbk, ite_true]
    have hS : ∀ x, (secondOff (cc q) (-1) ×ˢ (firstOn (dd q) 1 x ×ˢ
        secondOn (cc q) (dd q) x)).card = (secondOff (cc q) (-1)).card *
        ((firstOn (dd q) 1 0).card * (secondOn (cc q) (dd q) 0).card) := fun x => by
      simp only [card_product, card_firstOn' h2 one_ne_zero hq.dd_add_one h3, secondOn,
        card_secondVec_image]
    rw [card_biUnion_slices_filter _ Prod.fst (fun x => rfl) _ _ hS,
      card_biUnion_slices _ (para_inj (F := F) (dd q)) _ _ hS]
  · simp only [YSet, hbk, ite_false]
    have hS : ∀ x, (secondOn (cc q) (-1) x ×ˢ (firstOff (dd q) 1 ×ˢ
        secondOff (cc q) (dd q))).card = (secondOn (cc q) (-1) 0).card *
        ((firstOff (dd q) 1).card * (secondOff (cc q) (dd q)).card) := fun x => by
      simp only [card_product, secondOn, card_secondVec_image]
    rw [card_biUnion_slices_filter _ Prod.fst (fun x => rfl) _ _ hS,
      card_biUnion_slices _ (para_inj (F := F) (-1)) _ _ hS]

end Count

end CillerueloQuasiSidon
