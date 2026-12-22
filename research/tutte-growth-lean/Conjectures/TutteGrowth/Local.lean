import Conjectures.TutteGrowth.Sign

/-!
# The root message under local hypotheses

The sign and accessibility conditions suffice to divide by the pinned sum.
Classes carrying the root have products between zero and the ordinary weight
unless they are large enough for the tail bound. The root edge estimate now
applies under hypotheses preserved by deletion.
-/

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] {w c z K : ℝ} {v u : V} {M L d h : ℕ}
  {E : Finset (Sym2 V)} {ζ : V → ℝ} {S : Finset V}

namespace Marks

theorem root_class (m : Marks w c z E ζ S v M L) (p : Regime w c z K)
    (F : Finset (Sym2 V)) (hf : F ⊆ E) :
    mono ζ (cls (join ⊥ F) v) ∈ Set.Icc (-tailSize z K M L) (z + tailSize z K M L) := by
  classical
  rcases le_or_gt (L + 1) (cls (join ⊥ F) v).card with h | h
  · obtain ⟨a, b⟩ := abs_le.mp (m.large p h)
    exact ⟨a, b.trans (le_add_of_nonneg_left p.field.le)⟩
  let X := cls (join ⊥ F) v
  have hs := m.plain_prod p (X := X.erase v) fun x hx =>
    (m.clear x (close hf h (mem_erase.mp hx).2)).1
  have he : mono ζ X = z * mono ζ (X.erase v) := by
    rw [← (m.clear v .refl).2]
    exact (mul_prod_erase X ζ self_mem_cls).symm
  rw [he]
  have ht := p.tail_nonneg M L
  exact ⟨(neg_nonpos.mpr ht).trans (mul_nonneg p.field.le hs.1),
    (mul_le_of_le_one_right p.field.le hs.2).trans (le_add_of_nonneg_right ht)⟩

variable [DecidableEq V]

theorem valid (m : Marks w c z E ζ S v M L) (p : Regime w c z K) (hl : Light c z K M L) :
    Hull w c ⊥ E ζ v := by
  apply hull p.edge p.lower (m.star p hl)
  intro x
  rcases m.access x with h | ⟨y, h, hy⟩
  · exact .inl h
  · exact .inr ⟨y, h, m.anchor p hl hy⟩

theorem root_bound (m : Marks w c z E ζ S v M L) (p : Regime w c z K) (hl : Light c z K M L) :
    rho w c ⊥ E ζ v ∈ Set.Icc (-tailSize z K M L) (z + tailSize z K M L) := by
  have h := m.valid p hl
  have ht := p.tail_nonneg M L
  unfold rho
  constructor
  · apply (le_div_iff₀ h.1).mpr
    have hr := h.2 (-1) _ ht fun F hf => by linarith [(m.root_class p F hf).1]
    linarith
  · apply (div_le_iff₀ h.1).mpr
    simpa only [one_mul] using h.2 1 _ (add_nonneg p.field.le ht)
      (fun F hf => by rw [one_mul]; exact (m.root_class p F hf).2)

theorem isolated (m : Marks w c z E ζ S v M L) (p : Regime w c z K) (hl : Light c z K M L)
    (g : Geometry E v d 0 L) : rho w c ⊥ E ζ v = z := by
  have hide : ¬ ∃ x y, s(x, y) ∈ E ∧ (⊥ : Setoid V) v x ∧ ¬ (⊥ : Setoid V) v y := by
    rintro ⟨x, y, he, hv, _⟩
    change v = x at hv
    subst x
    have hy := mem_nbr.mpr he
    rw [card_eq_zero.mp g.degree] at hy
    exact notMem_empty _ hy
  unfold rho
  apply (div_eq_iff (m.valid p hl).1.ne').mpr
  unfold W₀ W₁
  rw [← cs_mul]
  apply cs_congr
  intro F hf
  have hs : cls (⊥ : Setoid V) v = {v} := by
    ext x
    rw [mem_cls, mem_singleton]
    exact eq_comm
  rw [cls_const hide hf, hs, mono, prod_singleton, (m.clear v .refl).2]

theorem cover (m : Marks w c z E ζ S v M L) (p : Regime w c z K) (hl : Light c z K M L)
    (e : s(v, u) ∈ E) : Covered c ⊥ (E.erase s(v, u)) ζ v u := by
  intro x
  rcases m.split e x with h | h | ⟨y, h, hy⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨y, h, (m.anchor p hl hy).below (below_of_subset (erase_subset _ _))⟩)

theorem step_error (m : Marks w c z E ζ S v M (L + 1)) (p : Regime w c z K)
    (g : Geometry E v d h (L + 1)) (hl : Light c z K M (L + 1))
    (hn : Light c z K (M + 1) L) (e : s(v, u) ∈ E) :
    |rho w c ⊥ E ζ v - rho w c ⊥ (E.erase s(v, u)) (mark w c ζ u) v *
      rootMap w c (rho w c ⊥ (E.erase s(v, u)) (Function.update ζ v 0) u)| ≤
      |w * (1 - 1 / c)| * tailSize z K M (L + 1) / rootFloor w c := by
  have hm := ((m.stay g e).valid p hn).1.ne'
  have hs := (m.star p hl).below (below_of_subset (erase_subset s(v, u) E))
  have hr := root_step_decay (notMem_erase _ _) p.edge p.lower hs (m.cover p hl e) hm
    (m.budget p.field.le p.unit p.factor) p.unit p.field.le p.strict.le
    (separated_of_far (g.after_delete e))
  rwa [insert_erase e] at hr

end Marks

end TutteGrowth
