import Conjectures.MinimalSpanningForests.Separation

/-!
# Invariance of the barrier

The group acts on the labels, and the set `Σ'` of the proof of Proposition 5 is translated.
-/

open Set
open scoped Pointwise
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-- The translate of a finite set of vertices. -/
noncomputable def trF (g : Gam B) (W : Finset (Gam B)) : Finset (Gam B) :=
  W.map ⟨(g * ·), mul_right_injective g⟩

lemma mem_trF {g : Gam B} {W : Finset (Gam B)} {x : Gam B} : x ∈ trF g W ↔ ∃ y ∈ W, g * y = x := by
  rw [trF, Finset.mem_map]; rfl

lemma mul_mem_trF {g : Gam B} {W : Finset (Gam B)} {x : Gam B} : g * x ∈ trF g W ↔ x ∈ W := by
  rw [mem_trF]
  exact ⟨fun ⟨y, h1, h2⟩ ↦ mul_left_cancel h2 ▸ h1, fun h ↦ ⟨x, h, rfl⟩⟩

lemma trF_mem_an {g : Gam B} {W : Finset (Gam B)} {x : Gam B} (h : W ∈ an (Gr B) x) :
    trF g W ∈ an (Gr B) (g * x) := by
  refine ⟨mul_mem_trF.2 h.1, ?_⟩
  let f : (Gr B).induce (W : Set (Gam B)) →g (Gr B).induce (trF g W : Set (Gam B)) :=
    ⟨fun y ↦ ⟨g * y, mul_mem_trF.2 y.2⟩, fun {a b} hab ↦ (gr_adj_mul g).2 hab⟩
  refine h.2.map f ?_
  rintro ⟨y, hy⟩
  obtain ⟨z, hz, rfl⟩ := mem_trF.1 hy
  exact ⟨⟨z, hz⟩, rfl⟩

lemma UB_trF {g : Gam B} {ω : Om B} {p : ℝ} {W : Finset (Gam B)}
    (h : UB (shift (tr g) ω) p W) : UB ω p (trF g W) := by
  constructor
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_trF.1 hx
    rw [← good_shift]; exact h.1 y hy
  · intro x hx z hz hxz
    obtain ⟨y, hy, rfl⟩ := mem_trF.1 hx
    obtain ⟨z, rfl⟩ : ∃ z', z = g * z' := ⟨g⁻¹ * z, (mul_inv_cancel_left _ _).symm⟩
    rw [← good_shift]
    exact h.2 y hy z (fun h ↦ hz (mul_mem_trF.2 h)) ((gr_adj_mul g).1 hxz)

lemma RH_trF {g : Gam B} {W : Finset (Gam B)} {μ : Lam} : g.right * μ ∈ RH (trF g W) ↔ μ ∈ RH W := by
  constructor
  · rintro ⟨_, hy, h⟩
    obtain ⟨y, hy', rfl⟩ := mem_trF.1 hy
    rw [SemidirectProduct.mul_right, mul_assoc] at h
    exact ⟨y, hy', h.imp mul_left_cancel mul_left_cancel⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨g * y, mul_mem_trF.2 hy, ?_⟩
    rw [SemidirectProduct.mul_right, mul_assoc]
    exact h.imp (congrArg _) (congrArg _)

lemma Exits_trF {g : Gam B} {W : Finset (Gam B)} {x : Gam B} (h : x ∈ Exits W) :
    g * x ∈ Exits (trF g W) := by
  obtain ⟨⟨y, hy, hyx⟩, h1, d, h2⟩ := h
  refine ⟨⟨g * y, mul_mem_trF.2 hy, ?_⟩, ?_, d, ?_⟩
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hyx]
  · rw [SemidirectProduct.mul_right, RH_trF]; exact h1
  · rw [SemidirectProduct.mul_right, mul_assoc, mul_assoc, RH_trF, ← mul_assoc]; exact h2

lemma bE_mul (g x : Gam B) : (bE (g * x) : (Gr B).edgeSet) = (tr g).mapEdgeSet (bE x) := by
  refine Subtype.ext ?_
  change s(g * x, g * x * brg) = s(g * x, g * (x * brg))
  rw [mul_assoc]

lemma Nw_shift {g : Gam B} {ω : Om B} {p p' : ℝ} {e : (Gr B).edgeSet} :
    Nw (shift (tr g) ω) p p' e ↔ Nw ω p p' ((tr g).mapEdgeSet e) := by
  unfold Nw; rw [shift_apply]

lemma InDang_shift' {g : Gam B} {ω : Om B} {p : ℝ} {x : Gam B} (h : shift (tr g) ω ∈ InDang p x) :
    ω ∈ InDang p (g * x) := by
  obtain ⟨W, hW, hUB, s, h1, h2, h3⟩ := h
  refine ⟨trF g W, trF_mem_an hW, UB_trF hUB, trF g s, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_trF.1 hy
    exact Exits_trF (h1 hz)
  · rw [trF, Finset.card_map, h2]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_trF.1 hy
    exact (sig_shift g ω p z).1 (h3 z hz)

lemma Flip_shift' {g : Gam B} {ω : Om B} {p p' : ℝ} {x : Gam B}
    (h : shift (tr g) ω ∈ Flip p p' x) : ω ∈ Flip p p' (g * x) := by
  obtain ⟨W, hW, hUB, e, ⟨v, hv, hve⟩, h2⟩ := h
  refine ⟨trF g W, trF_mem_an hW, UB_trF hUB, (tr g).mapEdgeSet e, ⟨g * v, mul_mem_trF.2 hv, ?_⟩,
    Nw_shift.1 h2⟩
  exact Sym2.mem_map.2 ⟨v, hve, rfl⟩

lemma shift_inv (g : Gam B) (ω : Om B) : shift (tr g⁻¹) (shift (tr g) ω) = ω := by
  ext e
  rw [shift_apply, shift_apply]
  congr 2
  refine Subtype.ext ?_
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    change s(g * (g⁻¹ * a), g * (g⁻¹ * b)) = s(a, b)
    rw [mul_inv_cancel_left, mul_inv_cancel_left]

lemma InDang_shift {g : Gam B} {ω : Om B} {p : ℝ} {x : Gam B} :
    shift (tr g) ω ∈ InDang p x ↔ ω ∈ InDang p (g * x) := by
  refine ⟨InDang_shift', fun h ↦ ?_⟩
  have := InDang_shift' (g := g⁻¹) (ω := shift (tr g) ω) (x := g * x) (by rwa [shift_inv])
  rwa [inv_mul_cancel_left] at this

lemma Flip_shift {g : Gam B} {ω : Om B} {p p' : ℝ} {x : Gam B} :
    shift (tr g) ω ∈ Flip p p' x ↔ ω ∈ Flip p p' (g * x) := by
  refine ⟨Flip_shift', fun h ↦ ?_⟩
  have := Flip_shift' (g := g⁻¹) (ω := shift (tr g) ω) (x := g * x) (by rwa [shift_inv])
  rwa [inv_mul_cancel_left] at this

lemma sgp_shift (g : Gam B) (ω : Om B) (p p' : ℝ) (x : Gam B) :
    Sgp (shift (tr g) ω) p p' x ↔ Sgp ω p p' (g * x) := by
  unfold Sgp
  rw [sig_shift, Nw_shift, bE_mul, InDang_shift, InDang_shift, Flip_shift, Flip_shift, mul_assoc]

end MinimalSpanningForests
