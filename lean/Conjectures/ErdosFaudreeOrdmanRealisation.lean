import Conjectures.ErdosFaudreeOrdmanLabels
import Conjectures.ErdosFaudreeOrdmanSymmetry
import Mathlib.Data.Fintype.Sigma

/-! Spread each profile coefficient uniformly over all type-preserving
permutations of a fixed embedding. The edge-load formula does not divide
by a type mass, so it also covers zero masses. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset Lift.Symmetry
open scoped Classical
noncomputable section

variable {V X I C A : Type} [Fintype V] [Fintype X] {S : C → Finset I}

private theorem positive (g : V → I) : 0 < (Fintype.card (Relabel g) : ℝ) := by
  have h : Nonempty (Relabel g) := ⟨⟨Equiv.refl V,fun _ => rfl⟩⟩
  exact_mod_cast (Fintype.card_pos_iff.mpr h)

private theorem contribution (g : V → I) (e : X ↪ V) (w : ℝ) {u v : V} (hne : u ≠ v) :
    (∑ σ : Relabel g, if u ∈ placed e σ ∧ v ∈ placed e σ then
      w / Fintype.card (Relabel g) else 0) * ((pairs g (g u) (g v)).card : ℝ) =
      w * ((pairs (g ∘ e) (g u) (g v)).card:ℝ) := by
  have eq : (∑ σ : Relabel g, if u ∈ placed e σ ∧ v ∈ placed e σ then
      w / Fintype.card (Relabel g) else 0) = w / Fintype.card (Relabel g) * load g e u v := by
    rw [load,mul_sum]
    apply sum_congr rfl
    intro σ _
    split <;> simp
  rw [eq,mul_assoc,load_count g e hne,← mul_assoc,div_mul_cancel₀ _ (positive g).ne']

private def assign (m : I → ℕ) (q : Profile S)
    (h : ∀ i, Fintype.card q.V ≤ m i) : q.V ↪ (Σ i : I, Fin (m i)) where
  toFun t := ⟨q.labels t, Fin.castLE (h _) (Fintype.equivFin q.V t)⟩
  inj' := by
    intro a b hab
    exact (Fintype.equivFin q.V).injective
      (Fin.ext (congrArg (fun v : Σ i : I, Fin (m i) => v.2.val) hab))

variable [Fintype I]

private theorem base_count (m : I → ℕ) (i : I) :
    ((univ.filter fun v : Σ t : I, Fin (m t) => v.1 = i).card:ℝ) = m i := by
  rw [← sum_boole,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

variable [Fintype A] {p : A → Profile S} {b : A → ℝ} {x : I → ℝ}

omit [Fintype I] in
private theorem family (hb : ∀ a, 0 ≤ b a)
    (he : ∀ i j, (∑ a, b a * ((p a).pairs i j).card) = if meet S i j then x i*x j else 0)
    (g : V → I) (e : ∀ a, (p a).V ↪ V)
    (heq : ∀ a t, g (e a t) = (p a).labels t) (d : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (K : B → Finset V) (w : B → ℝ),
      (∀ t, 0 ≤ w t) ∧
      (∀ t, ∀ u ∈ K t, ∀ v ∈ K t, u ≠ v → meet S (g u) (g v)) ∧
      (∑ t, w t) = (∑ a, b a) * d^2 ∧
      ∀ u v, u ≠ v → meet S (g u) (g v) →
        (∑ t ∈ Lift.fibre K u v, w t) * ((pairs g (g u) (g v)).card:ℝ) =
          (x (g u) * d) * (x (g v) * d) := by
  let K (t : A × Relabel g) := placed (e t.1) t.2
  let w (t : A × Relabel g) := b t.1 * (d:ℝ)^2 / Fintype.card (Relabel g)
  have hg (a : A) (σ : Relabel g) (t : (p a).V) :
      g (σ.val (e a t)) = (p a).labels t := (σ.property _).trans (heq a t)
  refine ⟨A × Relabel g,inferInstance,K,w,?_,?_,?_,?_⟩
  · intro t
    unfold w
    exact div_nonneg (mul_nonneg (hb t.1) (sq_nonneg (d:ℝ))) (positive g).le
  · rintro ⟨a,σ⟩ u hu v hv hne
    obtain ⟨s,hs⟩ := (mem_placed (e a) σ u).mp hu
    obtain ⟨t,ht⟩ := (mem_placed (e a) σ v).mp hv
    rw [← hs,← ht,hg,hg]
    exact (p a).ok s t fun heq => hne (hs.symm.trans ((congrArg (fun i => σ.val (e a i)) heq).trans ht))
  · rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    simp only [w,sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (positive g).ne'
  intro u v hne hadj
  rw [Lift.fibre,sum_filter,Fintype.sum_prod_type,sum_mul]
  calc
    _ = ∑ a, b a * (d:ℝ)^2 * ((p a).pairs (g u) (g v)).card := by
      refine sum_congr rfl fun a _ => ?_
      have h := contribution g (e a) (b a * (d:ℝ)^2) hne
      rw [show (g ∘ e a) = (p a).labels from funext (heq a)] at h
      exact h
    _ = (∑ a, b a * ((p a).pairs (g u) (g v)).card) * (d:ℝ)^2 := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he,ite_eq_left hadj]; ring

theorem realise (hb : ∀ a, 0 ≤ b a)
    (he : ∀ i j, (∑ a, b a * ((p a).pairs i j).card) = if meet S i j then x i*x j else 0)
    (m : I → ℕ) (hm : ∀ a i, Fintype.card (p a).V ≤ m i) (d : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (K : B → Finset (Σ i : I, Fin (m i))) (w : B → ℝ),
      (∀ t, 0 ≤ w t) ∧
      (∀ t, ∀ u ∈ K t, ∀ v ∈ K t, u ≠ v → meet S u.1 v.1) ∧
      (∑ t, w t) = (∑ a, b a) * d^2 ∧
      ∀ u v, u ≠ v → meet S u.1 v.1 →
        (∑ t ∈ Lift.fibre K u v, w t) *
          ((m u.1 : ℝ) * ((m v.1 : ℝ) - if u.1 = v.1 then 1 else 0)) =
          (x u.1 * d) * (x v.1 * d) := by
  let g : (Σ i : I, Fin (m i)) → I := Sigma.fst
  obtain ⟨B,fb,K,w,hw,hK,hs,hl⟩ :=
    family hb he g (fun a => assign m (p a) (hm a)) (fun _ _ => rfl) d
  refine ⟨B,fb,K,w,hw,hK,hs,?_⟩
  intro u v hne hmeet
  have h := hl u v hne hmeet
  rw [pair_count] at h
  simp only [g,base_count] at h
  exact h

end
end ErdosFaudreeOrdmanRectangle.Profiles
