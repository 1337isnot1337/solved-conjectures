import Conjectures.GrekosGroupOrders

/-! A finite collection of exceptional deletions for an asymptotically
translation-invariant set T. Only the translated omissions need to stay
inside T when applying the basis hypothesis. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums aeq mem_sums_diff)
open Pointwise

variable {G : Type*} [AddCommGroup G]

def Bad (T A : Set G) (m : ℕ) (c : G) : Prop :=
  c ∈ A ∧ (T \ Sums (A \ {c}) (2*m+1)).Infinite

structure Hyp (T A : Set G) (m : ℕ) (pool : Finset G) : Prop where
  hm : 1 ≤ m
  shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite
  base : (T \ Sums A (m+1)).Finite
  bad : ∀ c ∈ pool, Bad T A m c

variable {T A : Set G} {m : ℕ} {pool : Finset G}

theorem Bad.omit {c : G} (hc : Bad T A m c) {F : Set G} (hF : F.Finite) :
    ∃ n ∈ T, n ∉ F ∧ n ∉ Sums (A \ {c}) (2*m+1) := by
  obtain ⟨n,⟨ht,hn⟩,hf⟩ := (hc.2.sdiff hF).nonempty
  exact ⟨n,ht,hf,hn⟩

theorem Hyp.translate (H : Hyp T A m pool) (g : G) :
    {n | n ∈ T ∧ n - g ∉ Sums A (m+1)}.Finite := by
  refine ((H.shift g).union (H.base.image (fun x => x+g))).subset ?_
  rintro n ⟨hn,he⟩
  by_cases ht : n-g ∈ T
  · exact Or.inr ⟨n-g,⟨ht,he⟩,sub_add_cancel _ _⟩
  exact Or.inl ⟨hn,ht⟩

theorem Hyp.base_avoid (H : Hyp T A m pool) {ι : Type*} (I : Finset ι) (f : ι → G) :
    ∃ X : Set G, X.Finite ∧ ∀ n ∈ T, n ∉ X → ∀ i ∈ I, n - f i ∈ Sums A (m+1) := by
  refine ⟨⋃ i ∈ I, {n | n ∈ T ∧ n - f i ∉ Sums A (m+1)},
    I.finite_toSet.biUnion fun i _ => H.translate (f i),fun n hn he i hi => ?_⟩
  exact Classical.byContradiction fun e => he (Set.mem_biUnion hi ⟨hn,e⟩)

end GrekosOrderGrowth.Uniform
