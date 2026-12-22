import Conjectures.EightCycleBoundaryUniform

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

theorem small_side (deg : Degrees R t D) (deg' : Degrees (flip R) t D)
    (priv : Private R t) (size : 100*(D+1) ≤ t) (sub : ∀ ⦃x b⦄, S x b → R x b)
    (g : Quad.Closed S) : min (active S).card (active (flip S)).card ≤ t^68 := by
  by_contra! many
  obtain ⟨left,right⟩ := lt_min_iff.mp many
  let U := active S
  let V := active (flip S)
  have us : 0 < U.card := (Nat.zero_le _).trans_lt left
  have vs : 0 < V.card := (Nat.zero_le _).trans_lt right
  let : Nonempty U := (card_pos.mp us).to_subtype
  let : Nonempty V := (card_pos.mp vs).to_subtype
  have path (x : U) (y : V) : ∃ b a, R x b ∧ R a b ∧ R a y := by
    by_cases h : S x y
    · exact ⟨y,x,sub h,sub h,sub h⟩
    obtain ⟨b,m⟩ := active_iff.mp x.property
    obtain ⟨a,n⟩ := active_iff.mp y.property
    obtain ⟨d,z,p,q,r⟩ := g.step m n h
    exact ⟨d,z,sub p,sub q,sub r⟩
  choose f l route using path
  obtain ⟨X,Y,hx,hy⟩ := clean_pair (U:=U) (V:=V) deg deg' left.le right.le size f (flip l)
  apply priv (fun i => X i) (fun j => Y j)
  constructor
  · intro i j adj
    exact hx ⟨(i,j,i),by simpa [target] using adj⟩
  intro i j
  obtain ⟨p,q,r⟩ := route (X i) (Y j)
  refine ⟨l (X i) (Y j),mem_own.mpr ⟨r,?_⟩,f (X i) (Y j),mem_own.mpr ⟨p,?_⟩,q⟩
  · intro k ne adj
    apply hy
    exact ⟨(j,i,k),by simpa [target,ne.symm,flip] using adj⟩
  intro k ne adj
  apply hx
  exact ⟨(i,j,k),by simpa [target,ne.symm] using adj⟩

end
end EightCycle.Boundary
