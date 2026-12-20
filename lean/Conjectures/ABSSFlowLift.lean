import Conjectures.ABSSFlowBirkhoff

/-! Put all block assignments on a common sample type by extending a bijection off its block. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {S T : Type} [Fintype S] [Fintype T] {p : S → ℝ}

private theorem push (f : S → T) (nn : ∀ s, 0 ≤ p s) (one : ∑ s, p s = 1) :
    ∃ q : T → ℝ, (∀ t, 0 ≤ q t) ∧ ∑ t, q t = 1 ∧
      (∀ t, 0 < q t → ∃ s, f s = t) ∧
      ∀ E : T → Prop, chance q E = chance p (fun s => E (f s)) := by
  let q (t : T) := ∑ s, if f s = t then p s else 0
  refine ⟨q,fun t => sum_nonneg fun s _ => ite_nonneg (nn _) le_rfl,?_,?_,?_⟩
  · unfold q
    rw [sum_comm]
    simpa using one
  · intro t ht
    by_contra! h
    simp [q,h] at ht
  intro E
  unfold chance q
  rw [sum_comm,sum_filter (p:=fun s => E (f s))]
  exact sum_congr rfl fun s _ => by simp

variable {V : Type} [Fintype V] [DecidableEq V] {X I : Finset V} {P : V → V → ℝ}

theorem lift (size : X.card = I.card)
    (nonneg : ∀ x i, 0 ≤ P x i)
    (rows : ∀ x ∈ X, ∑ i ∈ I, P x i = 1)
    (cols : ∀ i ∈ I, ∑ x ∈ X, P x i = 1) :
    ∃ p : (V → V) → ℝ, (∀ f, 0 ≤ p f) ∧ ∑ f, p f = 1 ∧
      (∀ f, 0 < p f → Set.BijOn f ↑X ↑I) ∧
      ∀ x ∈ X, ∀ i ∈ I, chance p (fun f => f x = i) = P x i := by
  let e : X ≃ I := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size)
  let : DecidableEq X := @Subtype.instDecidableEq V (Membership.mem X)
    (fun a b => Classical.propDecidable (a = b))
  obtain ⟨p,nn,one,hit⟩ := birkhoff e nonneg rows cols
  let translate (σ : Equiv.Perm X) (x : V) := if h : x ∈ X then (e (σ ⟨x,h⟩)).val else x
  have atX (σ : Equiv.Perm X) (x : X) : translate σ x = (e (σ x)).val := by
    simp [translate,x.2]
  obtain ⟨q,nn',one',support,marg⟩ := push translate nn one
  refine ⟨q,nn',one',?_,?_⟩
  · intro f hf
    obtain ⟨σ,rfl⟩ := support f hf
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rw [atX σ ⟨x,hx⟩]
      exact (e _).2
    · intro x hx y hy eq
      rw [atX σ ⟨x,hx⟩,atX σ ⟨y,hy⟩] at eq
      exact congrArg Subtype.val (σ.injective (e.injective (Subtype.ext eq)))
    · intro y hy
      let x := σ.symm (e.symm ⟨y,hy⟩)
      exact ⟨x,x.2,by rw [atX]; simp [x]⟩
  intro x hx i hi
  rw [marg]
  have eq : (fun σ => translate σ x = i) = (fun σ => e (σ ⟨x,hx⟩) = ⟨i,hi⟩) := by
    funext σ
    rw [atX σ ⟨x,hx⟩]
    exact propext ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [eq]
  exact hit ⟨x,hx⟩ ⟨i,hi⟩

end
end ABSS.Flow
