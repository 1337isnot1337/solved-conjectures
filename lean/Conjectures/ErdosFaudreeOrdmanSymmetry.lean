import Conjectures.ErdosFaudreeOrdmanColours
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.ErdosFaudreeOrdmanRectangle
import Mathlib.Data.Fintype.BigOperators

/-! Average a fixed embedding over permutations preserving all vertex
types. Two swaps suffice to identify the loads of any two ordered pairs
of distinct vertices with the same ordered types. -/

namespace ErdosFaudreeOrdmanRectangle.Lift.Symmetry
open Finset
open scoped Classical
noncomputable section

variable {I V X : Type} {g : V → I}

abbrev Relabel (g : V → I) := {σ : Equiv.Perm V // ∀ x, g (σ x) = g x}

def shift (τ : Relabel g) : Equiv.Perm (Relabel g) where
  toFun σ := ⟨σ.val.trans τ.val,fun x => (τ.property _).trans (σ.property x)⟩
  invFun σ := ⟨σ.val.trans τ.val.symm,fun x => by
    simp only [Equiv.trans_apply,← σ.property x]
    exact (τ.property _).symm.trans (by rw [Equiv.apply_symm_apply])⟩
  left_inv σ := Subtype.ext (Equiv.ext fun x => τ.val.symm_apply_apply (σ.val x))
  right_inv σ := Subtype.ext (Equiv.ext fun x => τ.val.apply_symm_apply (σ.val x))

private theorem swap_type {u v : V} (h : g u = g v) (x : V) :
    g (Equiv.swap u v x) = g x := by
  rw [Equiv.swap_apply_def]
  split
  · rename_i e
    rw [e,h]
  split
  · rename_i e
    rw [e,h]
  rfl

theorem transport {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hx : g u = g x) (hy : g v = g y) :
    ∃ τ : Relabel g, τ.val u = x ∧ τ.val v = y := by
  let a := Equiv.swap u x
  have h : x ≠ a v := by
    intro he
    exact huv (a.injective ((Equiv.swap_apply_left u x).trans he))
  have hv : g (a v) = g y := (swap_type hx v).trans hy
  refine ⟨⟨a.trans (Equiv.swap (a v) y),fun t => (swap_type hv _).trans (swap_type hx t)⟩,?_,?_⟩
  · exact congrArg (Equiv.swap (a v) y) (Equiv.swap_apply_left u x) |>.trans
      (Equiv.swap_apply_of_ne_of_ne h hxy)
  exact Equiv.swap_apply_left _ _

variable [Fintype V] [Fintype X]

def pairs (g : V → I) (i j : I) :=
  univ.filter fun t : V × V => t.1 ≠ t.2 ∧ g t.1 = i ∧ g t.2 = j

theorem pair_count (g : V → I) (i j : I) :
    ((pairs g i j).card : ℝ) =
      ((univ.filter fun v => g v = i).card : ℝ) *
      (((univ.filter fun v => g v = j).card : ℝ) - if i = j then 1 else 0) := by
  have row (u v : V) :
      (if u ≠ v ∧ g u = i ∧ g v = j then (1:ℝ) else 0) =
        (if g u = i then (1:ℝ) else 0) *
          ((if g v = j then 1 else 0) - (if v = u then if i = j then 1 else 0 else 0)) := by
    by_cases huv : u = v
    · subst v
      by_cases h : g u = i <;> simp [h]
    by_cases h : g u = i <;> simp [h,huv,Ne.symm huv]
  rw [pairs,← sum_boole,Fintype.sum_prod_type]
  simp only [row,← mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_boole,← sum_mul]

def placed (e : X ↪ V) (σ : Relabel g) : Finset V :=
  univ.map (e.trans σ.val.toEmbedding)

omit [Fintype V] in
theorem mem_placed (e : X ↪ V) (σ : Relabel g) (v : V) :
    v ∈ placed e σ ↔ ∃ x, σ.val (e x) = v := by
  simp [placed]

omit [Fintype V] in
private theorem shifted (e : X ↪ V) (τ σ : Relabel g) (x : V) :
    τ.val x ∈ placed e (shift τ σ) ↔ x ∈ placed e σ := by
  simp only [mem_placed]
  change (∃ t, τ.val (σ.val (e t)) = τ.val x) ↔ _
  simp only [Equiv.apply_eq_iff_eq]

def load (g : V → I) (e : X ↪ V) (u v : V) : ℝ :=
  ∑ σ : Relabel g, if u ∈ placed e σ ∧ v ∈ placed e σ then 1 else 0

theorem uniform (e : X ↪ V) {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hx : g u = g x) (hy : g v = g y) :
    load g e u v = load g e x y := by
  obtain ⟨τ,rfl,rfl⟩ := transport huv hxy hx hy
  refine Fintype.sum_equiv (shift τ) _ _ fun σ => ?_
  simp only [shifted]

private theorem within (e : X ↪ V) (σ : Relabel g) (i j : I) :
    (∑ t ∈ pairs g i j, if t.1 ∈ placed e σ ∧ t.2 ∈ placed e σ then (1:ℝ) else 0) =
      ((pairs (g ∘ e) i j).card : ℝ) := by
  rw [sum_boole]
  congr 1
  symm
  let f := e.trans σ.val.toEmbedding
  have same (x : X) : g (f x) = g (e x) := σ.property _
  apply card_bij (fun t _ => (f t.1,f t.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨hne,hx,hy⟩ := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun he => hne (f.injective he),
      (same _).trans hx,(same _).trans hy⟩,?_,?_⟩
    · exact (mem_placed _ _ _).mpr ⟨x,rfl⟩
    exact (mem_placed _ _ _).mpr ⟨y,rfl⟩
  · intro t _ s _ he
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (f.injective (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ h
    obtain ⟨hp,hx,hy⟩ := mem_filter.mp h
    obtain ⟨hne,hi,hj⟩ := (mem_filter.mp hp).2
    obtain ⟨a,ha⟩ := (mem_placed _ _ _).mp hx
    obtain ⟨b,hb⟩ := (mem_placed _ _ _).mp hy
    change f a = x at ha
    change f b = y at hb
    refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,Prod.ext ha hb⟩
    · exact fun hab => hne (ha.symm.trans ((congrArg f hab).trans hb))
    · exact (same a).symm.trans ((congrArg g ha).trans hi)
    exact (same b).symm.trans ((congrArg g hb).trans hj)

theorem load_count (g : V → I) (e : X ↪ V) {u v : V} (hne : u ≠ v) :
    load g e u v * ((pairs g (g u) (g v)).card:ℝ) =
      Fintype.card (Relabel g) * ((pairs (g ∘ e) (g u) (g v)).card:ℝ) := by
  let s := pairs g (g u) (g v)
  calc
    _ = ∑ _t ∈ s, load g e u v := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ t ∈ s, load g e t.1 t.2 := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨ne,hi,hj⟩ := (mem_filter.mp ht).2
      exact uniform e hne ne hi.symm hj.symm
    _ = _ := by
      unfold load s
      rw [sum_comm]
      simp only [within,sum_const,card_univ,nsmul_eq_mul]

end
end ErdosFaudreeOrdmanRectangle.Lift.Symmetry
