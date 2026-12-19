import Conjectures.SquareBracketClosure

/-! Ulam matrix argument for disjoint sets meeting every prescribed closure. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def Often (I : Type) (S : Set K) : Prop :=
  ∀ f : K → K, ∃ δ ∈ S, Tall I δ ∧ ClosedAt f δ

namespace Frame
variable (d : Frame I K)
include d

theorem big_fiber {X : Type} (h : #X ≤ #I) (f : K → X) :
    ∃ i, #({x | f x = i} : Set K) = #K := by
  by_contra! he
  have hs : ∀ i, #({x | f x = i} : Set K) ≤ #I := by
    intro i
    have hc := lt_of_le_of_ne (mk_set_le _) (he i)
    rw [d.suc] at hc
    exact Order.lt_succ_iff.mp hc
  choose b hb using fun i => d.boundK _ (hs i)
  obtain ⟨y,hy⟩ := d.dominate h b
  exact (hy (f y)).not_ge (hb (f y) y rfl).le

variable [WellFoundedLT I] [WellFoundedLT K] [OrderBot I]

lemma col (z : K) : ∃ i, Often I {δ | z < δ ∧ d.code δ z = i} := by
  by_contra! h
  have h' : ∀ i, ∃ f : K → K, ∀ δ, z < δ → d.code δ z = i → Tall I δ → ¬ ClosedAt f δ := by
    intro i
    by_contra! h'
    exact h i fun f => by
      obtain ⟨δ,hz,hi,ht,hc⟩ := h' f
      exact ⟨δ,⟨hz,hi⟩,ht,hc⟩
  choose f hf using h'
  let g (x : K) := max z (d.cap le_rfl (fun i => f i x))
  obtain ⟨δ,hδ,hg⟩ := d.exists_closed g
  obtain ⟨x,hx⟩ := hδ.start d
  have hz : z < δ := (le_max_left _ _).trans_lt (hg x hx)
  exact hf _ δ hz rfl hδ fun y hy => (d.lt_cap le_rfl (fun i => f i y) _).trans
    ((le_max_right _ _).trans_lt (hg y hy))

variable [OrderBot K]

theorem partition : ∃ p : K → K, ∀ z, Often I {δ | p δ = z} := by
  choose c hc using d.col
  obtain ⟨i,hi⟩ := d.big_fiber le_rfl c
  obtain ⟨e⟩ := (le_def _ _).mp hi.ge
  let v (z : K) := (e z).val
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let P (x z : K) := v z < x ∧ d.code x (v z) = i
  let p (x : K) := if h : ∃ z, P x z then h.choose else ⊥
  refine ⟨p,fun z f => ?_⟩
  obtain ⟨x,⟨hx,hh⟩,ht,hf⟩ := hc (v z) f
  have h : P x z := ⟨hx,hh.trans (e z).property⟩
  have hp : P x (p x) := by
    have he : ∃ z, P x z := ⟨z,h⟩
    simp only [p,dite_eq_left he]
    exact he.choose_spec
  exact ⟨x,inj (d.inj x hp.1.le hx.le (hp.2.trans h.2.symm)),ht,hf⟩

end Frame

end
end SquareBracket
