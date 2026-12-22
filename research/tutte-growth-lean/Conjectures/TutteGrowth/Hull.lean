import Conjectures.TutteGrowth.Split
import Mathlib.Tactic.Linarith

/-!
# Positivity of the rooted sums

Let `c > -1 - w`.  Suppose the monomials of all classes are at most `1` if `c < 0`, and nonnegative if
`c > 0` (`Star`).  A vertex `g` is an anchor if `1 + c * mono ζ X` stays bounded below by a positive
number for the classes `X` of `g`.  If every class of `join s E` contains the root `v` or an anchor,
then `W₀ > 0`, and `W₁ / W₀` lies in the convex hull of `0` and the monomials of the classes of `v`
(`hull`).  The terms of these sums can have both signs.  The proof is an induction on the number of
edges: an edge at the root that is not a bridge is deleted or contracted, and a bridge splits the sum.
-/

set_option linter.unusedSectionVars false

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {s s' : Setoid V} {E E' F : Finset (Sym2 V)}
  {v u x y g : V} {w c : ℝ} {ζ : V → ℝ}

/-- The sign condition on the monomials of the classes. -/
def Star (c : ℝ) (s : Setoid V) (E : Finset (Sym2 V)) (ζ : V → ℝ) : Prop :=
  (c < 0 ∧ ∀ F ⊆ E, ∀ x, mono ζ (cls (join s F) x) ≤ 1) ∨
    (0 < c ∧ ∀ F ⊆ E, ∀ x, 0 ≤ mono ζ (cls (join s F) x))

/-- The factors of the classes of `g` are bounded below by a positive number. -/
def Anchor (c : ℝ) (s : Setoid V) (E : Finset (Sym2 V)) (ζ : V → ℝ) (g : V) : Prop :=
  ∃ β, 0 ≤ β ∧ β < 1 ∧ ∀ F ⊆ E, -c * mono ζ (cls (join s F) g) ≤ β

/-- `W₀` is positive and `W₁ / W₀` lies in the convex hull of `0` and the monomials of the classes
of `v`, expressed by linear inequalities. -/
def Hull (w c : ℝ) (s : Setoid V) (E : Finset (Sym2 V)) (ζ : V → ℝ) (v : V) : Prop :=
  0 < W₀ w c s E ζ v ∧ ∀ t m : ℝ, 0 ≤ m → (∀ F ⊆ E, t * mono ζ (cls (join s F) v) ≤ m) →
    t * W₁ w c s E ζ v ≤ m * W₀ w c s E ζ v

/-- Every partition generated in `(s', E')` is generated in `(s, E)`. -/
def Below (s' : Setoid V) (E' : Finset (Sym2 V)) (s : Setoid V) (E : Finset (Sym2 V)) : Prop :=
  ∀ F' ⊆ E', ∃ F ⊆ E, join s' F' = join s F

theorem below_of_subset (h : E' ⊆ E) : Below s E' s E := fun F hF => ⟨F, hF.trans h, rfl⟩

theorem below_glue (he : s(x, y) ∈ E) (h : E' ⊆ E) : Below (glue s x y) E' s E := fun F hF =>
  ⟨insert s(x, y) F, Finset.insert_subset he (hF.trans h), join_insert.symm⟩

theorem Star.below (h : Star c s E ζ) (hb : Below s' E' s E) : Star c s' E' ζ := by
  rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
  · refine .inl ⟨hc, fun F hF x => ?_⟩
    obtain ⟨F', hF', he⟩ := hb F hF
    exact he ▸ h F' hF' x
  · refine .inr ⟨hc, fun F hF x => ?_⟩
    obtain ⟨F', hF', he⟩ := hb F hF
    exact he ▸ h F' hF' x

theorem Anchor.below (h : Anchor c s E ζ g) (hb : Below s' E' s E) : Anchor c s' E' ζ g := by
  obtain ⟨β, h₀, h₁, h⟩ := h
  refine ⟨β, h₀, h₁, fun F hF => ?_⟩
  obtain ⟨F', hF', he⟩ := hb F hF
  exact he ▸ h F' hF'

theorem mono_pin (X : Finset V) : mono (Function.update ζ u 0) X = if u ∈ X then 0 else mono ζ X := by
  split_ifs with h
  · exact mono_update_zero h
  · exact mono_update_of_notMem h _

theorem Star.pin (h : Star c s E ζ) : Star c s E (Function.update ζ u 0) := by
  rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
  · refine .inl ⟨hc, fun F hF x => ?_⟩
    rw [mono_pin]
    split_ifs
    · exact zero_le_one
    · exact h F hF x
  · refine .inr ⟨hc, fun F hF x => ?_⟩
    rw [mono_pin]
    split_ifs
    · exact le_rfl
    · exact h F hF x

theorem Anchor.pin (h : Anchor c s E ζ g) : Anchor c s E (Function.update ζ u 0) g := by
  obtain ⟨β, h₀, h₁, h⟩ := h
  refine ⟨β, h₀, h₁, fun F hF => ?_⟩
  rw [mono_pin]
  split_ifs
  · simpa using h₀
  · exact h F hF

theorem anchor_pin : Anchor c s E (Function.update ζ u 0) u :=
  ⟨0, le_rfl, zero_lt_one, fun F _ => by rw [mono_pin, ite_eq_left self_mem_cls]; simp⟩

theorem hull_congr (h : s v x) (H : Hull w c s E ζ x) : Hull w c s E ζ v := by
  have h₀ : W₀ w c s E ζ v = W₀ w c s E ζ x := cs_congr fun F _ => rest_congr (le_join h)
  have hc : ∀ F, cls (join s F) v = cls (join s F) x := fun F => cls_eq_iff.2 (le_join h)
  have h₁ : W₁ w c s E ζ v = W₁ w c s E ζ x := cs_congr fun F _ => by
    rw [hc, rest_congr (le_join h)]
  refine ⟨h₀ ▸ H.1, fun t m hm hF => ?_⟩
  rw [h₀, h₁]
  exact H.2 t m hm fun F hF' => hc F ▸ hF F hF'

/-- The scalar inequality at a bridge. -/
theorem bridge_ineq {N U T m : ℝ} (hw : 0 < w) (hc : -1 - w < c) (hN : 0 < N) (hm : 0 ≤ m)
    (hU : (c < 0 ∧ U ≤ N) ∨ (0 < c ∧ 0 ≤ U)) (hT : T ≤ m) (hTU : T * U ≤ m * N) :
    T * (N + (c + w) * U) ≤ m * ((1 + w) * N + c * U) := by
  rcases hU with ⟨hc0, hU⟩ | ⟨hc0, hU⟩
  · have hAB : N + (c + w) * U ≤ (1 + w) * N + c * U := by nlinarith
    have hA : 0 ≤ (1 + w) * N + c * U := by nlinarith
    rcases le_total 0 T with hT0 | hT0
    · rcases le_total 0 (N + (c + w) * U) with hB | hB
      · exact (mul_le_mul_of_nonneg_right hT hB).trans (mul_le_mul_of_nonneg_left hAB hm)
      · exact (mul_nonpos_of_nonneg_of_nonpos hT0 hB).trans (mul_nonneg hm hA)
    · rcases le_total 0 (N + (c + w) * U) with hB | hB
      · exact (mul_nonpos_of_nonpos_of_nonneg hT0 hB).trans (mul_nonneg hm hA)
      · rcases le_total 0 (c + w) with hcw | hcw
        · have h₁ : T * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hT0 hN.le
          have h₂ : (c + w) * (T * U) ≤ (c + w) * (m * N) := mul_le_mul_of_nonneg_left hTU hcw
          have hU0 : U ≤ 0 := by
            by_contra hU0
            push Not at hU0
            nlinarith [mul_nonneg hcw hU0.le]
          have h₃ : 0 ≤ m * (c * U) := mul_nonneg hm (mul_nonneg_of_nonpos_of_nonpos hc0.le hU0)
          have h₄ : 0 ≤ m * N * (1 - c) := by
            have := mul_nonneg hm hN.le
            nlinarith
          nlinarith
        · exfalso
          nlinarith
  · have hcw : 0 < c + w := by linarith
    have hB : 0 < N + (c + w) * U := by positivity
    have hA : 0 ≤ (1 + w) * N + c * U := by positivity
    rcases le_total T 0 with hT0 | hT0
    · exact (mul_nonpos_of_nonpos_of_nonneg hT0 hB.le).trans (mul_nonneg hm hA)
    · rcases le_total U N with h | h
      · have hAB : N + (c + w) * U ≤ (1 + w) * N + c * U := by nlinarith
        exact (mul_le_mul_of_nonneg_right hT hB.le).trans (mul_le_mul_of_nonneg_left hAB hm)
      · have h₁ : T * N ≤ T * U := mul_le_mul_of_nonneg_left h hT0
        have h₂ : (c + w) * (T * U) ≤ (c + w) * (m * N) := mul_le_mul_of_nonneg_left hTU hcw.le
        have h₃ : 0 ≤ m * (c * (U - N)) := mul_nonneg hm (mul_nonneg hc0.le (by linarith))
        nlinarith

/-- The induction hypothesis for the edge set `E`. -/
def HullFor (w c : ℝ) (E : Finset (Sym2 V)) : Prop :=
  ∀ (s : Setoid V) (ζ : V → ℝ) (v : V), Star c s E ζ →
    (∀ x, join s E v x ∨ ∃ g, join s E g x ∧ Anchor c s E ζ g) → Hull w c s E ζ v

/-- The induction step at an edge that leaves the class of the root. -/
theorem hull_step (hw : 0 < w) (hc : -1 - w < c) (he : s(v, u) ∈ E)
    (IH : HullFor w c (E.erase s(v, u))) (hS : Star c s E ζ)
    (hC : ∀ x, join s E v x ∨ ∃ g, join s E g x ∧ Anchor c s E ζ g) : Hull w c s E ζ v := by
  set E' := E.erase s(v, u) with hE'
  have hsub : E' ⊆ E := Finset.erase_subset _ _
  have hb₁ : Below s E' s E := below_of_subset hsub
  have hb₂ : Below (glue s v u) E' s E := below_glue he hsub
  by_cases hvu : join s E' v u
  · -- the edge is not a bridge
    have hj : join s E' = join s E := join_erase hvu
    have hj' : join (glue s v u) E' = join s E := by
      rw [← join_insert, hE', Finset.insert_erase he]
    obtain ⟨p₁, q₁⟩ := IH s ζ v (hS.below hb₁) fun x => by
      rw [hj]
      exact (hC x).imp_right fun ⟨g, hg, ha⟩ => ⟨g, hg, ha.below hb₁⟩
    obtain ⟨p₂, q₂⟩ := IH (glue s v u) ζ v (hS.below hb₂) fun x => by
      rw [hj']
      exact (hC x).imp_right fun ⟨g, hg, ha⟩ => ⟨g, hg, ha.below hb₂⟩
    have e₀ : W₀ w c s E ζ v = W₀ w c s E' ζ v + w * W₀ w c (glue s v u) E' ζ v := cs_erase he
    have e₁ : W₁ w c s E ζ v = W₁ w c s E' ζ v + w * W₁ w c (glue s v u) E' ζ v := cs_erase he
    refine ⟨by rw [e₀]; positivity, fun t m hm hF => ?_⟩
    have r₁ := q₁ t m hm fun F hF' => hF F (hF'.trans hsub)
    have r₂ := q₂ t m hm fun F hF' => by
      obtain ⟨F₁, hF₁, h⟩ := hb₂ F hF'
      exact h ▸ hF F₁ hF₁
    rw [e₀, e₁]
    nlinarith [mul_le_mul_of_nonneg_left r₂ hw.le]
  · -- the edge is a bridge
    have hn : ∀ F ⊆ E', ¬ join s F v u := fun F hF h => hvu (join_mono_right hF h)
    have hcon : ∀ x, join s E' v x ∨ join s E' u x ∨ ∃ g, join s E' g x ∧ Anchor c s E ζ g := by
      intro x
      rcases hC x with h | ⟨g, hg, ha⟩
      · rcases (join_erase_iff he).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inl h
      · rcases (join_erase_iff he).1 hg with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact .inr (.inr ⟨g, h, ha⟩)
        · exact .inr (.inl h)
        · exact .inl h
    obtain ⟨hN, q₁⟩ := IH s (Function.update ζ u 0) v (hS.below hb₁).pin fun x => by
      rcases hcon x with h | h | ⟨g, h, ha⟩
      · exact .inl h
      · exact .inr ⟨u, h, anchor_pin⟩
      · exact .inr ⟨g, h, (ha.below hb₁).pin⟩
    obtain ⟨-, q₂⟩ := IH s (Function.update ζ v 0) u (hS.below hb₁).pin fun x => by
      rcases hcon x with h | h | ⟨g, h, ha⟩
      · exact .inr ⟨v, h, anchor_pin⟩
      · exact .inl h
      · exact .inr ⟨g, h, (ha.below hb₁).pin⟩
    rw [W₀_pin] at hN
    rw [W₀_pin, W₁_pin] at q₁
    rw [W₀_pin', W₁_pin'] at q₂
    have hR : pR w c s E' ζ v u = 0 := by
      rw [pR, cs_congr (h := fun _ => 0) fun F hF => by rw [ite_eq_right (hn F hF)], cs_const,
        mul_zero]
    have hD : pP w c s E' ζ v u * pD w c s E' ζ v u = pV w c s E' ζ v u * pU w c s E' ζ v u :=
      pP_mul_pD hvu
    have m₁ : ∀ F ⊆ E', mono (Function.update ζ u 0) (cls (join s F) v) = mono ζ (cls (join s F) v) :=
      fun F hF => by rw [mono_pin, ite_eq_right fun h => hn F hF (mem_cls.1 h)]
    have m₂ : ∀ F ⊆ E', mono (Function.update ζ v 0) (cls (join s F) u) = mono ζ (cls (join s F) u) :=
      fun F hF => by
        rw [mono_pin, ite_eq_right fun h => hn F hF ((join s F).symm' (mem_cls.1 h))]
    have hU : (c < 0 ∧ pU w c s E' ζ v u ≤ pP w c s E' ζ v u) ∨ (0 < c ∧ 0 ≤ pU w c s E' ζ v u) := by
      rcases hS with ⟨hc0, h⟩ | ⟨hc0, h⟩
      · refine .inl ⟨hc0, ?_⟩
        have := q₂ 1 1 zero_le_one fun F hF => by rw [m₂ F hF, one_mul]; exact h F (hF.trans hsub) u
        linarith
      · refine .inr ⟨hc0, ?_⟩
        have := q₂ (-1) 0 le_rfl fun F hF => by
          rw [m₂ F hF]
          linarith [h F (hF.trans hsub) u]
        linarith
    have hA : 0 < (1 + w) * pP w c s E' ζ v u + c * pU w c s E' ζ v u := by
      rcases hU with ⟨hc0, h⟩ | ⟨hc0, h⟩
      · nlinarith
      · positivity
    refine ⟨by rw [W₀_edge he]; exact hA, fun t m hm hF => ?_⟩
    rw [W₀_edge he, W₁_edge he, ← hE', hR]
    refine le_of_mul_le_mul_right ?_ hN
    have key := q₁ (t * (pP w c s E' ζ v u + (c + w) * pU w c s E' ζ v u))
      (m * ((1 + w) * pP w c s E' ζ v u + c * pU w c s E' ζ v u)) (mul_nonneg hm hA.le)
      fun F₁ hF₁ => by
        rw [m₁ F₁ hF₁]
        have hT := hF F₁ (hF₁.trans hsub)
        have hTU := q₂ (t * mono ζ (cls (join s F₁) v)) m hm fun F₂ hF₂ => by
          rw [m₂ F₂ hF₂]
          obtain ⟨F₃, hF₃, k₁, k₂⟩ := exists_common hvu hF₁ hF₂
          have := hF (insert s(v, u) F₃) (Finset.insert_subset he (hF₃.trans hsub))
          rw [join_insert', mono_cls_glue (hn _ hF₃), k₁, k₂] at this
          linarith
        have := bridge_ineq hw hc hN hm hU hT hTU
        linarith
    linear_combination key + t * (c + w) * hD

/-- If no edge leaves the class of `v`, then this class is constant. -/
theorem cls_const (h : ¬ ∃ x y, s(x, y) ∈ E ∧ s v x ∧ ¬ s v y) (hF : F ⊆ E) :
    cls (join s F) v = cls s v := by
  ext b
  rw [mem_cls, mem_cls]
  refine ⟨fun hb => ?_, fun hb => le_join hb⟩
  by_contra hn
  obtain ⟨x, y, he, hx, hy⟩ := exists_edge hb hn
  exact h ⟨x, y, hF he, hx, hy⟩

/-- The step for an edge that starts anywhere in the class of the root. -/
theorem hull_step' (hw : 0 < w) (hc : -1 - w < c) (IH : ∀ E' : Finset (Sym2 V), E' ⊂ E → HullFor w c E')
    (hS : Star c s E ζ) (hC : ∀ x, join s E v x ∨ ∃ g, join s E g x ∧ Anchor c s E ζ g)
    (h : ∃ x y, s(x, y) ∈ E ∧ s v x ∧ ¬ s v y) : Hull w c s E ζ v := by
  obtain ⟨x, y, he, hx, -⟩ := h
  refine hull_congr hx (hull_step hw hc he (IH _ (Finset.erase_ssubset he)) hS fun z => ?_)
  exact (hC z).imp_left fun h => (join s E).trans' (le_join (s.symm' hx)) h

/-- The full sum is positive if every class contains an anchor. -/
theorem Z_pos_step (hw : 0 < w) (hc : -1 - w < c)
    (IH : ∀ E' : Finset (Sym2 V), E' ⊂ E → HullFor w c E')
    (hS : Star c s E ζ) (hC : ∀ x, ∃ g, join s E g x ∧ Anchor c s E ζ g) : 0 < Z w c s E ζ := by
  by_cases h : ∃ x y, s(x, y) ∈ E ∧ ¬ s x y
  · obtain ⟨x, y, he, hxy⟩ := h
    obtain ⟨g, hg, β, h₀, h₁, hβ⟩ := hC x
    have hg' : ∃ b, join s E g b ∧ ¬ s g b := by
      by_cases hgx : s g x
      · exact ⟨y, (join s E).trans' hg (join_edge he), fun hgy => hxy (s.trans' (s.symm' hgx) hgy)⟩
      · exact ⟨x, hg, hgx⟩
    obtain ⟨b, hb, hb'⟩ := hg'
    obtain ⟨hp, H⟩ := hull_step' hw hc IH hS (fun x => .inr (hC x)) (exists_edge hb hb')
    have := H (-c) β h₀ hβ
    rw [Z_eq (v := g)]
    nlinarith
  · push Not at h
    have hj : ∀ F ⊆ E, join s F = s := fun F hF =>
      le_antisymm (join_le.2 ⟨le_rfl, fun x y hxy => h x y (hF hxy)⟩) le_join
    rw [Z, cs_congr (h := fun _ => full c ζ s) fun F hF => by rw [hj F hF], cs_const]
    refine mul_pos (by positivity) (Finset.prod_pos fun X hX => ?_)
    obtain ⟨x, rfl⟩ := mem_classes.1 hX
    obtain ⟨g, hg, β, h₀, h₁, hβ⟩ := hC x
    have := hβ ∅ (Finset.empty_subset _)
    rw [join_empty, cls_eq_iff.2 (hj E subset_rfl ▸ hg)] at this
    rw [fac]
    linarith

theorem hullFor (hw : 0 < w) (hc : -1 - w < c) (E : Finset (Sym2 V)) : HullFor w c E := by
  induction E using Finset.strongInduction with
  | H E IH =>
    intro s ζ v hS hC
    by_cases h : ∃ x y, s(x, y) ∈ E ∧ s v x ∧ ¬ s v y
    · exact hull_step' hw hc IH hS hC h
    · have hp : 0 < W₀ w c s E ζ v := by
        rw [← Z_update_zero]
        refine Z_pos_step hw hc IH hS.pin fun x => ?_
        rcases hC x with h | ⟨g, hg, ha⟩
        · exact ⟨v, h, anchor_pin⟩
        · exact ⟨g, hg, ha.pin⟩
      refine ⟨hp, fun t m _ hF => ?_⟩
      have h₁ : W₁ w c s E ζ v = mono ζ (cls s v) * W₀ w c s E ζ v := by
        rw [W₁, W₀, ← cs_mul]
        exact cs_congr fun F hF => by rw [cls_const h hF]
      have h₂ := hF ∅ (Finset.empty_subset _)
      rw [join_empty] at h₂
      rw [h₁]
      nlinarith

/-- **Positivity and the hull of the monomials.** -/
theorem hull (hw : 0 < w) (hc : -1 - w < c) (hS : Star c s E ζ)
    (hC : ∀ x, join s E v x ∨ ∃ g, join s E g x ∧ Anchor c s E ζ g) : Hull w c s E ζ v :=
  hullFor hw hc E s ζ v hS hC

theorem Z_pos (hw : 0 < w) (hc : -1 - w < c) (hS : Star c s E ζ)
    (hC : ∀ x, ∃ g, join s E g x ∧ Anchor c s E ζ g) : 0 < Z w c s E ζ :=
  Z_pos_step hw hc (fun E' _ => hullFor hw hc E') hS hC

/-- With both vertices pinned the sum is positive. -/
theorem pP_pos (hw : 0 < w) (hc : -1 - w < c) (hS : Star c s E ζ)
    (hC : ∀ x, join s E v x ∨ join s E u x ∨ ∃ g, join s E g x ∧ Anchor c s E ζ g) :
    0 < pP w c s E ζ v u := by
  rw [← W₀_pin]
  refine (hull hw hc hS.pin fun x => ?_).1
  rcases hC x with h | h | ⟨g, h, ha⟩
  · exact .inl h
  · exact .inr ⟨u, h, anchor_pin⟩
  · exact .inr ⟨g, h, ha.pin⟩

/-- **The connection bound.**  The sum over the edge sets that connect `v` and `u` is controlled by
the monomials of the classes containing both. -/
theorem pR_le (hw : 0 < w) (hc : -1 - w < c) (hS : Star c s E ζ)
    (hC : ∀ x, join s E v x ∨ join s E u x ∨ ∃ g, join s E g x ∧ Anchor c s E ζ g)
    {t m : ℝ} (hm : 0 ≤ m)
    (hF : ∀ F ⊆ E, join s F v u → t * mono ζ (cls (join s F) v) ≤ m) :
    t * pR w c s E ζ v u ≤ m * pP w c s E ζ v u := by
  induction E using Finset.strongInduction generalizing s with
  | H E IH =>
    by_cases h₁ : s v u
    · have hP : pP w c s E ζ v u = W₀ w c s E ζ v := cs_congr fun F _ => rest₂_of_rel (le_join h₁)
      have hR : pR w c s E ζ v u = W₁ w c s E ζ v := cs_congr fun F _ => by
        rw [ite_eq_left (le_join h₁), rest₂_of_rel (le_join h₁)]
      rw [hP, hR]
      refine (hull hw hc hS fun x => ?_).2 t m hm fun F hF' => hF F hF' (le_join h₁)
      rcases hC x with h | h | h
      · exact .inl h
      · exact .inl ((join s E).trans' (le_join h₁) h)
      · exact .inr h
    · by_cases h₂ : join s E v u
      · obtain ⟨x, y, he, hx, hy, hyu⟩ := exists_edge_toward h₂ h₁
        have hsub := Finset.erase_subset s(x, y) E
        have hb₁ : Below s (E.erase s(x, y)) s E := below_of_subset hsub
        have hb₂ : Below (glue s x y) (E.erase s(x, y)) s E := below_glue he hsub
        have hj : join (glue s x y) (E.erase s(x, y)) = join s E := by
          rw [← join_insert, Finset.insert_erase he]
        have r₁ := IH _ (Finset.erase_ssubset he) (hS.below hb₁) (fun z => ?_)
          fun F hF' => hF F (hF'.trans hsub)
        · have r₂ := IH _ (Finset.erase_ssubset he) (hS.below hb₂) (fun z => ?_) fun F hF' => by
            obtain ⟨F₁, hF₁, h⟩ := hb₂ F hF'
            exact h ▸ hF F₁ hF₁
          · rw [pR, pP, cs_erase he, cs_erase (g := fun r => rest₂ c ζ r v u) he]
            change t * (pR w c s _ ζ v u + w * pR w c (glue s x y) _ ζ v u) ≤
              m * (pP w c s _ ζ v u + w * pP w c (glue s x y) _ ζ v u)
            nlinarith [mul_le_mul_of_nonneg_left r₂ hw.le]
          · rw [hj]
            exact (hC z).imp_right fun h => h.imp_right fun ⟨g, hg, ha⟩ => ⟨g, hg, ha.below hb₂⟩
        · have hvx : join s (E.erase s(x, y)) v x := le_join hx
          have huy := (join s (E.erase s(x, y))).symm' hyu
          have key : ∀ a, (join s (E.erase s(x, y)) a z) ∨ join s (E.erase s(x, y)) v z ∨
              join s (E.erase s(x, y)) u z ∨ ¬ join s E a z := by
            intro a
            by_cases ha : join s E a z
            · rcases (join_erase_iff he).1 ha with h | ⟨-, h⟩ | ⟨-, h⟩
              · exact .inl h
              · exact .inr (.inr (.inl ((join s _).trans' huy h)))
              · exact .inr (.inl ((join s _).trans' hvx h))
            · exact .inr (.inr (.inr ha))
          rcases hC z with h | h | ⟨g, h, ha⟩
          · rcases key v with k | k | k | k
            exacts [.inl k, .inl k, .inr (.inl k), absurd h k]
          · rcases key u with k | k | k | k
            exacts [.inr (.inl k), .inl k, .inr (.inl k), absurd h k]
          · rcases key g with k | k | k | k
            exacts [.inr (.inr ⟨g, k, ha.below hb₁⟩), .inl k, .inr (.inl k), absurd h k]
      · have hR : pR w c s E ζ v u = 0 := by
          rw [pR, cs_congr (h := fun _ => 0) fun F hF' => by
            rw [ite_eq_right fun h => h₂ (join_mono_right hF' h)], cs_const, mul_zero]
        rw [hR, mul_zero]
        exact mul_nonneg hm (pP_pos hw hc hS hC).le

end TutteGrowth
