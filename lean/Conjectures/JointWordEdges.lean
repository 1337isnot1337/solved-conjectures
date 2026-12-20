import Conjectures.JointWordRoots
import Conjectures.NonpowerWordPhaseLimit

/-! A signed phase array may depend on the entire tuple of permutations.
An oriented occurrence test compares all coordinates for the same generator
using one permutation and one set of exceptional labels. -/

namespace FerayNonpower.Joint

open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    (c : Circuits I A) (r : A → I → Equiv.Perm C)

/-- Follow the oriented name a from a label v to its neighbor g v. -/
def EdgeTest (x : V → I → C) (B : ℕ) (a : A) (g : Equiv.Perm V) : Prop :=
  ∃ E : Finset V, E.card ≤ B ∧ ∀ v ∉ E, ∀ i ∈ c.port a,
    x (g v) (c.move a i) = r a i (x v i)

/-- Index each independent permutation by its target. Both tests use the
same permutation, traversed in opposite directions. -/
def Admits (target : A → Bool) (x : V → I → C) (B : ℕ)
    (g : {a // target a = true} → Equiv.Perm V) : Prop :=
  (∀ b, c.EdgeTest r x B (c.flip b.val) (g b)) ∧
  (∀ b, c.EdgeTest r x B b.val (g b).symm)

variable {c r} {target : A → Bool} {x : V → I → C} {B : ℕ}
    {g : {a // target a = true} → Equiv.Perm V}

omit [Fintype V] [Fintype C] in
theorem Admits.edge (ht : ∀ a, target (c.flip a) = !target a) (h : c.Admits r target x B g)
    (a : A) : ∃ f, c.EdgeTest r x B a f := by
  cases ha : target a with
  | true => exact ⟨_,h.2 ⟨a,ha⟩⟩
  | false =>
    let b : {a // target a = true} := ⟨c.flip a,by rw [ht,ha]; rfl⟩
    refine ⟨g b,?_⟩
    simpa only [b,c.invol a] using h.1 b

theorem Admits.near (ht : ∀ a, target (c.flip a) = !target a)
    (h : c.Admits r target x B g) :
    c.Near r (empirical x) ((B : ℝ) / Fintype.card V) := by
  intro a y s hs
  obtain ⟨f,E,hE,hf⟩ := h.edge ht a
  let P := fun v => ∀ i ∈ s, x v i = y i
  let Q := fun v => ∀ j ∈ s.map (c.move a).toEmbedding, x v j = carry (c.move a) (r a) y j
  have same (v : V) (hv : v ∉ E) : P v ↔ Q (f v) := by
    simp only [P,Q,Finset.forall_mem_map,Equiv.toEmbedding_apply,carry,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply]
    exact forall_congr' fun i => forall_congr' fun hi => by
      rw [hf v hv i (hs hi), Equiv.apply_eq_iff_eq]
  rw [empirical_cylinder, empirical_cylinder, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |(∑ v, if P v then (1 : ℝ) else 0) - (∑ v, if Q v then (1 : ℝ) else 0)| ≤ _
  rw [← Equiv.sum_comp f (fun v => if Q v then (1 : ℝ) else 0), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v, if v ∈ E then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ E
      · by_cases hp : P v <;> by_cases hq : Q (f v) <;> simp [hv,hp,hq]
      · simp [hv, same v hv]
    _ ≤ B := by simpa using (Nat.cast_le (α := ℝ)).mpr hE

variable [Nonempty V] (c r x B)

theorem edge_ratio (a : A) :
    (Fintype.card {f // c.EdgeTest r x B (c.flip a) f} : ℝ) / (Fintype.card V).factorial ≤
      Real.exp (testCost (Fintype.card V) (Fintype.card (I → C)) B -
        Fintype.card V * projectedEntropy (empirical x) (c.port a)) := by
  let d := x (Classical.arbitrary V)
  let t := project d (c.port a) ∘ x
  let f := project d (c.port a) ∘ carry (c.move (c.flip a)) (r (c.flip a)) ∘ x
  have sub (u : Equiv.Perm V) (h : c.EdgeTest r x B (c.flip a) u) : CloseRows f (t ∘ u) B := by
    obtain ⟨E,hE,he⟩ := h
    refine ⟨E,hE,?_⟩
    intro v hv
    apply (project_eq d (c.port a) _ _).mpr
    intro j hj
    have hr := c.move_port (c.flip a)
    rw [c.invol] at hr
    rw [← hr] at hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    simpa only [Function.comp_apply,carry,Equiv.coe_fn_mk,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
      using he v hv i hi
  have hh := Fintype.card_le_of_injective
    (fun u : {u // c.EdgeTest r x B (c.flip a) u} =>
      (⟨u.val,sub _ u.property⟩ : {u : Equiv.Perm V // CloseRows f (t ∘ u) B}))
    (fun _ _ e => Subtype.ext (congrArg (fun z : {u : Equiv.Perm V // CloseRows f (t ∘ u) B} => z.val) e))
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)).trans ?_
  rw [← entropy_project x d]
  exact close_orders_ratio f t B

variable [Fintype A] (target)

/-- Count one independent test per generator. The inverse tests may be
discarded here because they are imposed on the same permutations. -/
theorem admits_ratio :
    fraction (c.Admits r target x B) ≤
      Real.exp (Fintype.card {a // target a = true} *
        testCost (Fintype.card V) (Fintype.card (I → C)) B -
        Fintype.card V * (c.excess target (empirical x) + projectedEntropy (empirical x) univ)) := by
  let G := {a // target a = true}
  let T := fun b : G => {u // c.EdgeTest r x B (c.flip b.val) u}
  let encode : {u // c.Admits r target x B u} → ((b : G) → T b) :=
    fun u b => ⟨u.val b, u.property.1 b⟩
  have inj : Function.Injective encode := by
    intro u v e
    exact Subtype.ext (funext fun b => congrArg Subtype.val (congrFun e b))
  have H := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_pi] at H
  let F := fun a => projectedEntropy (empirical x) (c.port a)
  have hs : ∑ b : G, F b.val = ∑ a, if target a then F a else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) F).symm
  unfold fraction
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr H) (by positivity)).trans ?_
  rw [Nat.cast_prod, Fintype.card_fun, Fintype.card_perm, Nat.cast_pow]
  have hdiv : (∏ b : G, (Fintype.card (T b) : ℝ)) /
      ((Fintype.card V).factorial : ℝ) ^ Fintype.card G =
      ∏ b : G, (Fintype.card (T b) : ℝ) / (Fintype.card V).factorial := by
    rw [prod_div_distrib,prod_const,card_univ]
  rw [hdiv]
  refine (prod_le_prod₀ (fun b _ => by positivity)
    (fun b _ => c.edge_ratio r x B b.val)).trans_eq ?_
  rw [← Real.exp_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,hs]
  unfold excess
  rw [sub_add_cancel]

end Circuits

end
end FerayNonpower.Joint
