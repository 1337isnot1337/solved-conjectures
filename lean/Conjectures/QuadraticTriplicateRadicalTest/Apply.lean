import Conjectures.QuadraticTriplicateRadicalTest.Stab3
import Conjectures.QuadraticTriplicateRadicalTest.Fail

/-!
# From a single good input to an almost scalar quadratic

Section "From a single input to an almost scalar quadratic" of
`results/quadratic-triplicate-functions/RADICALS.md`, followed by the application of the
stability lemma. If `x ≠ 0` has `4 E_x < Q`, then
`F(y) = B(y, J y) + ε B(x, y) + h(y) p` for a linear `J`, a nonzero `p` and a function `h` that is
zero or the indicator of the intersection of two independent affine hyperplanes, both invariant
under translation by `x`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma polar_smul_self (x : V) (t : ZMod 2) : polar F x (t • x) = 0 := by
  rcases zmod2_cases t with rfl | rfl
  · rw [zero_smul, hF.polar_zero_right]
  · rw [one_smul, hF.polar_self]

lemma polar_smul_right (x y : V) (t : ZMod 2) : polar F x (t • y) = t • polar F x y := by
  rcases zmod2_cases t with rfl | rfl
  · rw [zero_smul, zero_smul, hF.polar_zero_right]
  · rw [one_smul, one_smul]

lemma cardV_pow : Fintype.card V = 2 ^ (2 * m) := by
  rw [hF.cardV, pow_mul]; norm_num

/-- If `4 E_x < Q`, the image of `B(u_x, ·)` lies in the image of `B(x, ·)`. -/
lemma image_sub {x u : V} (hx : x ≠ 0) (hE : 4 * Ex F x < 4 ^ m) (hu : polar F x u = F x) :
    ∀ y, ∃ v, polar F x v = polar F u y := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨y0, hy0⟩ := hcon
  set S := univ.filter fun y => ∃ v, polar F x v = polar F u y with hSdef
  have hS : IsSub S := by
    refine ⟨?_, fun a ha b hb => ?_⟩
    · simp only [hSdef, mem_filter, mem_univ, true_and]
      exact ⟨0, by rw [hF.polar_zero_right, hF.polar_zero_right]⟩
    · simp only [hSdef, mem_filter, mem_univ, true_and] at ha hb ⊢
      obtain ⟨va, hva⟩ := ha
      obtain ⟨vb, hvb⟩ := hb
      exact ⟨va + vb, by rw [hF.polar_add_right, hF.polar_add_right, hva, hvb]⟩
  have hne : S ≠ univ := by
    intro h
    have : y0 ∈ S := by rw [h]; exact mem_univ _
    simp only [hSdef, mem_filter, mem_univ, true_and] at this
    obtain ⟨v, hv⟩ := this
    exact hy0 v hv
  have hhalf := hS.half (cardV_pow hF) hne
  have hfail : ∀ y ∈ univ \ S, Fail F x y := by
    intro y hy
    rw [mem_sdiff] at hy
    have hy0' : y ≠ 0 := by rintro rfl; exact hy.2 hS.1
    obtain ⟨u', hu'⟩ := hF.exists_u hy0'
    rw [fail_iff hF hx hy0' hu hu']
    refine ⟨fun h => hy.2 ?_, fun h => hy.2 ?_⟩
    · simp only [hSdef, mem_filter, mem_univ, true_and]
      exact ⟨u', (eq_iff_add_eq_zero.2 h).symm⟩
    · simp only [hSdef, mem_filter, mem_univ, true_and]
      refine ⟨u' + y, ?_⟩
      rw [hF.polar_add_right, ← h]; c2
  have h1 := card_le_Ex hF hfail
  rw [card_sdiff_of_subset (subset_univ _), card_univ, cardV_pow hF] at h1
  have h2 : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  have h3 : 0 < 2 ^ (2 * m) := by positivity
  omega

/-- The outcome of the stability lemma, pulled back to `V`. -/
theorem exists_rep (hm : 3 ≤ m) {x : V} (hx : x ≠ 0) (hE : 4 * Ex F x < 4 ^ m) :
    ∃ (J : V →+ V) (ε : ZMod 2) (P : W) (α β : V →+ ZMod 2) (a' b' : ZMod 2),
      P ≠ 0 ∧ α x = 0 ∧ β x = 0 ∧
      (∀ w, (∀ z, α w * β z + α z * β w = 0) → α w = 0 ∧ β w = 0) ∧
      ∀ y, F y = polar F y (J y) + ε • polar F x y + ((α y + a') * (β y + b')) • P := by
  classical
  obtain ⟨u, hu⟩ := hF.exists_u hx
  have himg := image_sub hF hx hE hu
  obtain ⟨L0, hL0⟩ := exists_lift (hF.B x) (hF.B u) (fun y => himg y)
  have hL0' : ∀ y, polar F x (L0 y) = polar F u y := hL0
  obtain ⟨f0, hf0⟩ := exists_fn hx
  have hf0s : ∀ t : ZMod 2, f0 (t • x) = t := by
    intro t; rcases zmod2_cases t with rfl | rfl
    · rw [zero_smul, map_zero]
    · rw [one_smul, hf0]
  -- the linear map `L`
  obtain ⟨L, hL, hLx⟩ : ∃ L : V →+ V, (∀ y, polar F x (L y) = polar F u y) ∧ L x = u + x := by
    have h1 : polar F x (L0 x + u + x) = 0 := by
      rw [hF.polar_add_right, hF.polar_add_right, hL0', polar_comm F u x, hu, hF.polar_self, a2,
        add_zero]
    rcases hF.apn hx h1 with h | h
    · refine ⟨L0, hL0', ?_⟩
      rw [eq_iff_add_eq_zero, ← add_assoc]; exact h
    · refine ⟨L0 + AddMonoidHom.mk' (fun y => f0 y • x) (fun a b => by rw [map_add, add_smul]),
        fun y => ?_, ?_⟩
      · simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply]
        rw [hF.polar_add_right, hL0', polar_smul_self hF, add_zero]
      · have e : L0 x + u = 0 := add_right_cancel (h.trans (zero_add x).symm)
        simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply]
        rw [hf0, one_smul, eq_iff_add_eq_zero.2 e]
  -- the quadratic `k`
  set k : V → W := fun y => F y + polar F y (L y) with hk
  have hpolk : ∀ a c, polar k a c = polar F a c + polar F a (L c) + polar F c (L a) := by
    intro a c
    show k (a + c) + k a + k c = _
    simp only [hk]
    rw [hF.map_add, map_add L, hF.polar_add_both]
    unfold polar; c2
  have hkq : ∀ a b c, polar k (a + b) c = polar k a c + polar k b c := by
    intro a b c
    rw [hpolk, hpolk, hpolk, hF.polar_add, map_add, hF.polar_add_right, hF.polar_add]; c2
  have hk0 : k 0 = 0 := by simp only [hk, hF.F_zero, hF.polar_zero_left, add_zero]
  have hkx : ∀ y, k (y + x) = k y := by
    intro y
    simp only [hk]
    rw [hF.map_add, map_add L, hLx]
    simp only [hF.polar_add, hF.polar_add_right]
    rw [hL, hu, hF.polar_self, polar_comm F u y]; c2
  have hexc : ∀ y, y ≠ 0 → k y ≠ 0 → k y ≠ polar F x y → Fail F x y := by
    intro y hy h1 h2
    obtain ⟨u', hu'⟩ := hF.exists_u hy
    rw [fail_iff hF hx hy hu hu']
    have hkw : k y = polar F y (L y + u') := by
      simp only [hk]; rw [hF.polar_add_right, hu', add_comm]
    have hDw : polar F u y + polar F x u' = polar F x (L y + u') := by
      rw [hF.polar_add_right, hL]
    rw [hDw]
    constructor
    · intro h
      rcases hF.apn hx h with e | e
      · apply h1; rw [hkw, e, hF.polar_zero_right]
      · apply h2; rw [hkw, e, polar_comm]
    · intro h
      have h' : polar F x (L y + u' + y) = 0 := by rw [hF.polar_add_right, h, a2]
      rcases hF.apn hx h' with e | e
      · apply h1
        have : L y + u' = y := eq_iff_add_eq_zero.2 e
        rw [hkw, this, hF.polar_self]
      · apply h2
        have : L y + u' = x + y := by
          calc L y + u' = (L y + u' + y) + y := by rw [add_assoc, a2, add_zero]
            _ = x + y := by rw [e]
        rw [hkw, this, hF.polar_add_right, polar_comm F y x, hF.polar_self, add_zero]
  -- the hyperplane `f0 = 0`
  set Xs := LinearMap.ker (f0.toZModLinearMap 2) with hXs
  have hmemX : ∀ z, z ∈ Xs ↔ f0 z = 0 := fun z => Iff.rfl
  have hQ := cardV_pow hF
  set d := 2 * m - 1 with hd
  have hQd : 2 ^ (2 * m) = 2 * 2 ^ d := by
    rw [← pow_succ']; congr 1; omega
  have hf0ne : f0 ≠ 0 := by intro h; rw [h] at hf0; exact zero_ne_one hf0
  have hhalf := card_hom_ne_zero f0 hf0ne
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun z => f0 z = 0)
  have hcardX : Fintype.card Xs = 2 ^ d := by
    rw [Fintype.card_of_subtype (univ.filter fun z => f0 z = 0) (fun z => by
      simp only [mem_filter, mem_univ, true_and]; exact (hmemX z).symm)]
    rw [card_univ] at hsplit
    have : (univ.filter fun z => ¬ f0 z = 0) = univ.filter fun z => f0 z ≠ 0 := rfl
    rw [this] at hsplit
    omega
  let ψ : Xs →+ W := (hF.B x).comp Xs.subtype.toAddMonoidHom
  have hψv : ∀ z : Xs, ψ z = polar F x z := fun z => rfl
  have hψ : Function.Injective ψ := by
    intro a b hab
    rw [hψv, hψv] at hab
    have h0 : polar F x ((a : V) + b) = 0 := by rw [hF.polar_add_right, hab, a2]
    rcases hF.apn hx h0 with e | e
    · exact Subtype.ext (eq_iff_add_eq_zero.2 e)
    · exfalso
      have := congrArg f0 e
      rw [map_add, (hmemX a).1 a.2, (hmemX b).1 b.2, hf0, add_zero] at this
      exact zero_ne_one this
  let K : Xs → W := fun z => k z
  have hK : ∀ a b c, polar K (a + b) c = polar K a c + polar K b c := fun a b c => hkq a b c
  have hK0 : K 0 = 0 := hk0
  have hEX : 4 * (univ.filter fun z : Xs => K z ≠ 0 ∧ K z ≠ ψ z).card < 2 ^ d := by
    set EX := univ.filter fun z : Xs => K z ≠ 0 ∧ K z ≠ ψ z with hEXd
    set EV := univ.filter fun y : V => y ≠ 0 ∧ k y ≠ 0 ∧ k y ≠ polar F x y with hEVd
    have hEV : EV.card ≤ Ex F x := card_le_Ex hF fun y hy => by
      simp only [hEVd, mem_filter, mem_univ, true_and] at hy
      exact hexc y hy.1 hy.2.1 hy.2.2
    have hsub : EX.image (fun z : Xs => (z : V)) ∪ EX.image (fun z : Xs => (z : V) + x) ⊆ EV := by
      intro y hy
      simp only [hEVd, mem_filter, mem_univ, true_and]
      rcases mem_union.1 hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        simp only [hEXd, mem_filter, mem_univ, true_and] at hz
        refine ⟨fun h => hz.1 ?_, hz.1, hz.2⟩
        show k z = 0
        rw [h, hk0]
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        simp only [hEXd, mem_filter, mem_univ, true_and] at hz
        refine ⟨fun h => ?_, by rw [hkx]; exact hz.1, ?_⟩
        · have := congrArg f0 h
          rw [map_add, (hmemX z).1 z.2, hf0, zero_add, map_zero] at this
          exact one_ne_zero this
        · rw [hkx, hF.polar_add_right, hF.polar_self, add_zero]; exact hz.2
    have hdisj : Disjoint (EX.image (fun z : Xs => (z : V))) (EX.image (fun z : Xs => (z : V) + x)) := by
      rw [disjoint_left]
      intro y hy1 hy2
      obtain ⟨z, -, rfl⟩ := mem_image.1 hy1
      obtain ⟨z', -, hz'⟩ := mem_image.1 hy2
      have := congrArg f0 hz'
      rw [map_add, (hmemX z).1 z.2, (hmemX z').1 z'.2, hf0, zero_add] at this
      exact one_ne_zero this
    have hc1 : (EX.image (fun z : Xs => (z : V))).card = EX.card :=
      card_image_of_injective _ Subtype.val_injective
    have hc2 : (EX.image (fun z : Xs => (z : V) + x)).card = EX.card :=
      card_image_of_injective _ fun a b h => Subtype.ext (add_right_cancel h)
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hc1, hc2] at this
    rw [hQ, hQd] at hhalf
    have h4 : 4 ^ m = 2 * 2 ^ d := by rw [← hQd, pow_mul]; norm_num
    omega
  obtain ⟨ε, μ, hcase⟩ := stability (by omega : 4 ≤ d) hcardX ψ hψ K hK hK0 hEX
  -- the projection onto the hyperplane along `x`
  let π0 : V →+ Xs := AddMonoidHom.mk' (fun y => ⟨y + f0 y • x, by
      rw [hmemX, map_add, hf0s, a2]⟩) (fun a b => by
      apply Subtype.ext
      show a + b + f0 (a + b) • x = a + f0 a • x + (b + f0 b • x)
      rw [map_add, add_smul]; abel)
  have hkπ : ∀ y, K (π0 y) = k y := by
    intro y
    show k (y + f0 y • x) = k y
    rcases zmod2_cases (f0 y) with e | e
    · rw [e, zero_smul, add_zero]
    · rw [e, one_smul, hkx]
  have hψπ : ∀ y, ψ (π0 y) = polar F x y := by
    intro y
    show polar F x (y + f0 y • x) = _
    rw [hF.polar_add_right, polar_smul_self hF, add_zero]
  have hπX : ∀ z : Xs, π0 z = z := by
    intro z
    apply Subtype.ext
    show (z : V) + f0 z • x = z
    rw [(hmemX z).1 z.2, zero_smul, add_zero]
  have hπx : π0 x = 0 := Subtype.ext (show x + f0 x • x = 0 by rw [hf0, one_smul, a2])
  let J : V →+ V := L + AddMonoidHom.mk' (fun y => μ (π0 y) • x)
    (fun a b => by rw [map_add, map_add, add_smul])
  have hJ : ∀ y, polar F y (J y) = polar F y (L y) + μ (π0 y) • polar F x y := by
    intro y
    show polar F y (L y + μ (π0 y) • x) = _
    rw [hF.polar_add_right, polar_smul_right hF, polar_comm F y x]
  have hFk : ∀ y, F y = k y + polar F y (L y) := by
    intro y; simp only [hk]; rw [add_assoc, a2, add_zero]
  rcases hcase with h1 | ⟨α, β, a, b, p, ⟨z1, z2, h11, h12, h21, h22⟩, hab, hpa, hpb, h1⟩
  · refine ⟨J, ε, F x, 0, 0, 0, 0, fun h => hx ((hF.zero_iff x).1 h), rfl, rfl,
      fun w _ => ⟨rfl, rfl⟩, fun y => ?_⟩
    have e := h1 (π0 y)
    rw [hkπ, hψπ] at e
    rw [hJ, hFk, e, add_smul]
    simp only [AddMonoidHom.zero_apply, mul_zero, zero_smul, add_zero]
    abel
  · refine ⟨J, ε, ψ p, α.comp π0, β.comp π0, a + 1, b + 1, ?_, ?_, ?_, ?_, fun y => ?_⟩
    · intro h
      have hp : p = 0 := hψ (by rw [h, map_zero])
      apply hab
      rw [← hpa, ← hpb, hp, map_zero, map_zero]
      exact ⟨rfl, rfl⟩
    · show α (π0 x) = 0; rw [hπx, map_zero]
    · show β (π0 x) = 0; rw [hπx, map_zero]
    · intro w hw
      have e1 := hw z1
      have e2 := hw z2
      simp only [AddMonoidHom.comp_apply, hπX, h11, h12, h21, h22] at e1 e2
      simp only [mul_zero, zero_add, one_mul] at e1
      simp only [mul_one, zero_mul, add_zero] at e2
      exact ⟨e2, e1⟩
    · have e := h1 (π0 y)
      rw [hkπ, hψπ] at e
      have key : ∀ s t a b : ZMod 2,
          (if s = a ∧ t = b then (1 : ZMod 2) else 0) = (s + (a + 1)) * (t + (b + 1)) := by
        decide
      have hind : (if α (π0 y) = a ∧ β (π0 y) = b then ψ p else 0)
          = ((α (π0 y) + (a + 1)) * (β (π0 y) + (b + 1))) • ψ p := by
        rw [← key]
        split_ifs <;> simp
      simp only [AddMonoidHom.comp_apply]
      rw [hJ, hFk, e, hind, add_smul]
      abel

end RadTest

end QuadraticTriplicateRadicalTest
