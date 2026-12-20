import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose

/-!
# The active indices in the strong six-cycle construction

The graph is a bipartite relation on triples. All cycle edges belong to
the subgraph itself. The final threshold bound uses the dense rigidity
lemma and the separating-direction property of the slopes as hypotheses.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

section Cycles
variable {L R : Type*} {E : L → R → Prop} {x y : L} {s t : R}

/-- Column i joins consecutive rows i and i+1 on an alternating cycle. -/
def OnRing {n : ℕ} [NeZero n] (u : Fin n → L) (v : Fin n → R) (x : L) (s : R) :=
  ∃ i, (u i = x ∨ u (i+1) = x) ∧ v i = s

def Together (E : L → R → Prop) (n : ℕ) [NeZero n] (x : L) (s : R) (y : L) (t : R) :=
  ∃ (u : Fin n → L) (v : Fin n → R), Function.Injective u ∧ Function.Injective v ∧
    (∀ i, E (u i) (v i) ∧ E (u (i+1)) (v i)) ∧ OnRing u v x s ∧ OnRing u v y t

def Strong (E : L → R → Prop) :=
  ∀ ⦃x s y t⦄, E x s → E y t → (x ≠ y ∨ s ≠ t) →
    Together E 2 x s y t ∨ (x ≠ y ∧ s ≠ t ∧ Together E 3 x s y t)

private theorem shared {n : ℕ} [NeZero n] (hn : n = 2 ∨ n = 3)
    (h : Together E n x s y t) :
    (∃ w, E x w ∧ E y w) ∧ ∃ z, E z s ∧ E z t := by
  obtain ⟨u,v,_,_,adj,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩ := h
  have near : ∀ a b : Fin n, a = b ∨ a = b+1 ∨ b = a+1 := by
    have h₂ : ∀ a b : Fin 2, a = b ∨ a = b+1 ∨ b = a+1 := by decide
    have h₃ : ∀ a b : Fin 3, a = b ∨ a = b+1 ∨ b = a+1 := by decide
    rcases hn with rfl|rfl
    · exact h₂
    · exact h₃
  constructor
  · obtain ⟨a,rfl⟩ : ∃ a, u a = x := hi.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    obtain ⟨b,rfl⟩ : ∃ b, u b = y := hj.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    rcases near a b with rfl|rfl|rfl
    · exact ⟨v a,(adj a).1,(adj a).1⟩
    · exact ⟨v b,(adj b).2,(adj b).1⟩
    · exact ⟨v a,(adj a).1,(adj a).2⟩
  rcases near i j with rfl|rfl|rfl
  · exact ⟨u i,(adj i).1,(adj i).1⟩
  · exact ⟨u (j+1),(adj _).1,(adj j).2⟩
  · exact ⟨u (i+1),(adj i).2,(adj _).1⟩

/-- The common neighbor supplied by a short cycle puts two incident
edges in a square, yielding two distinct common neighbors. -/
theorem Strong.two (h : Strong E) (hx : E x s) (hy : E y t) (hne : x ≠ y) :
    ∃ w w', w ≠ w' ∧ E x w ∧ E y w ∧ E x w' ∧ E y w' := by
  obtain ⟨z,hx',hy'⟩ : ∃ z, E x z ∧ E y z := by
    rcases h hx hy (.inl hne) with h2|⟨_,_,h3⟩
    · exact (shared (.inl rfl) h2).1
    · exact (shared (.inr rfl) h3).1
  obtain ⟨u,v,_,hv,adj,⟨i,hi,_⟩,⟨j,hj,_⟩⟩ :=
    (h hx' hy' (.inl hne)).resolve_right (fun bad => bad.2.1 rfl)
  have all (a b : Fin 2) : E (u a) (v b) := by
    have hh : ∀ a b : Fin 2, a = b ∨ a = b+1 := by decide
    rcases hh a b with rfl|rfl
    · exact (adj a).1
    · exact (adj b).2
  obtain ⟨a,rfl⟩ : ∃ a, u a = x := hi.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨b,rfl⟩ : ∃ b, u b = y := hj.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  exact ⟨v 0,v 1,hv.ne (by decide),all a 0,all b 0,all a 1,all b 1⟩

end Cycles

variable {K I J F T : Type} [Field F] [Fintype I] [AddCommGroup T]

abbrev Left (K I J F T : Type) := Matrix K I F × Matrix K J F × T
abbrev Right (K I J F T : Type) := Matrix I J F × Matrix K J F × T

variable {E : Left K I J F T → Right K I J F T → Prop}
  {C : Set (Matrix I J F)} {ξ : Matrix K I F → Matrix I J F → T}

/-- A subgraph of the matrix lift with additive shifts on the last coordinate. -/
def Lifted (E : Left K I J F T → Right K I J F T → Prop) (C : Set (Matrix I J F))
    (ξ : Matrix K I F → Matrix I J F → T) :=
  ∀ ⦃x s⦄, E x s → s.1 ∈ C ∧ x.2.1 = x.1 * s.1 + s.2.1 ∧ x.2.2 = s.2.2 + ξ x.1 s.1

variable {x y : Left K I J F T} {s t : Right K I J F T}

theorem left_unique (h : Strong E) (hl : Lifted E C ξ) (hx : E x s) (hy : E y t)
    (he : x.1 = y.1) : x = y := by
  by_contra hne
  obtain ⟨w,_,_,hu,hv,_⟩ := h.two hx hy hne
  obtain ⟨_,hu₁,hu₂⟩ := hl hu
  obtain ⟨_,hv₁,hv₂⟩ := hl hv
  rw [he] at hu₁ hu₂
  exact hne (Prod.ext he (Prod.ext (hu₁.trans hv₁.symm) (hu₂.trans hv₂.symm)))

theorem right_unique (h : Strong E) (hl : Lifted E C ξ) (hx : E x s) (hy : E y t)
    (he : s.1 = t.1) : s = t := by
  by_contra hne
  obtain ⟨z,hu,hv⟩ : ∃ z, E z s ∧ E z t := by
    rcases h hx hy (.inr hne) with h2|⟨_,_,h3⟩
    · exact (shared (.inl rfl) h2).2
    · exact (shared (.inr rfl) h3).2
  obtain ⟨_,hu₁,hu₂⟩ := hl hu
  obtain ⟨_,hv₁,hv₂⟩ := hl hv
  rw [he] at hu₁ hu₂
  exact hne (Prod.ext he (Prod.ext (add_left_cancel (hu₁.symm.trans hv₁))
    (add_right_cancel (hu₂.symm.trans hv₂))))

theorem two_slopes (h : Strong E) (hl : Lifted E C ξ) (hx : E x s) (hy : E y t)
    (hne : x ≠ y) :
    ∃ S ∈ C, ∃ U ∈ C, S ≠ U ∧ x.2.1 - y.2.1 = (x.1-y.1)*S ∧
      x.2.1 - y.2.1 = (x.1-y.1)*U := by
  obtain ⟨a,b,hab,hxa,hya,hxb,hyb⟩ := h.two hx hy hne
  have diff {w} (hu : E x w) (hv : E y w) : x.2.1-y.2.1 = (x.1-y.1)*w.1 := by
    rw [(hl hu).2.1,(hl hv).2.1,Matrix.sub_mul,add_sub_add_right_eq_sub]
  exact ⟨a.1,(hl hxa).1,b.1,(hl hxb).1,fun e => hab (right_unique h hl hxa hxb e),
    diff hxa hya,diff hxb hyb⟩

variable [Fintype K]

def Separates (K : Type) (C : Set (Matrix I J F)) :=
  ∀ L : Matrix I J F, ∃ D : Matrix K I F, D ≠ 0 ∧
    ∀ S ∈ C, ∀ U ∈ C, D*S = D*L → D*U = D*L → S = U

def Witnesses (C : Set (Matrix I J F)) (A : Finset (Matrix K I F))
    (f : Matrix K I F → Matrix K J F) :=
  ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → ∃ S ∈ C, ∃ U ∈ C, S ≠ U ∧
    f X - f Y = (X-Y)*S ∧ f X - f Y = (X-Y)*U

variable {A : Finset (Matrix K I F)} {f : Matrix K I F → Matrix K J F}

def Compatible (A : Finset (Matrix K I F)) (f : Matrix K I F → Matrix K J F) :=
  ∀ X ∈ A, ∀ Y ∈ A, ∀ w : K → F, w ᵥ* X = w ᵥ* Y → w ᵥ* f X = w ᵥ* f Y

theorem Witnesses.compatible (h : Witnesses C A f) : Compatible A f := by
  intro X hx Y hy w hw
  by_cases he : X = Y
  · rw [he]
  obtain ⟨S,_,_,_,_,hs,_⟩ := h X hx Y hy he
  have eq := congrArg (fun Z => w ᵥ* Z) hs
  rw [vecMul_sub,← vecMul_vecMul,vecMul_sub,hw,sub_self,zero_vecMul] at eq
  exact sub_eq_zero.mp eq

variable [Fintype F] [DecidableEq K] [DecidableEq I]

/-- Translates of the affine piece along its separating direction are
pairwise disjoint. This gives the exact bound without choosing coset representatives. -/
theorem piece_bound (h : Witnesses C A f) (sep : Separates K C)
    (L : Matrix I J F) (B : Matrix K J F) :
    (A.filter fun X => f X = X*L + B).card * Fintype.card F ≤ Fintype.card (Matrix K I F) := by
  obtain ⟨D,hD,uniq⟩ := sep L
  let P := A.filter fun X => f X = X*L + B
  have bound : (P ×ˢ (univ : Finset F)).card ≤ (univ : Finset (Matrix K I F)).card := by
    apply card_le_card_of_injOn (fun z => z.1 + z.2 • D) (fun _ _ => mem_univ _)
    rintro ⟨X,a⟩ hx ⟨Y,b⟩ hy eq
    obtain ⟨hx,hx'⟩ := mem_filter.mp (mem_product.mp hx).1
    obtain ⟨hy,hy'⟩ := mem_filter.mp (mem_product.mp hy).1
    change X + a • D = Y + b • D at eq
    change f X = X*L + B at hx'
    change f Y = Y*L + B at hy'
    have ht : X-Y = (b-a) • D := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (b • D)]
      exact eq
    by_cases hab : b = a
    · subst b
      exact Prod.ext (add_right_cancel eq) rfl
    have hn := sub_ne_zero.mpr hab
    have hxy : X ≠ Y := by
      intro e
      rw [e,sub_self] at ht
      have hz := congrArg (fun M => (b-a)⁻¹ • M) ht
      exact hD (by simpa [smul_smul,hn] using hz.symm)
    have agree (S : Matrix I J F) (hs : f X - f Y = (X-Y)*S) : D*S = D*L := by
      rw [hx',hy',add_sub_add_right_eq_sub,← Matrix.sub_mul,ht,
        Matrix.smul_mul,Matrix.smul_mul] at hs
      have hz := congrArg (fun M => (b-a)⁻¹ • M) hs
      simpa [smul_smul,hn] using hz.symm
    obtain ⟨S,hs,U,hu,hne,h1,h2⟩ := h X hx Y hy hxy
    exact (hne (uniq S hs U hu (agree S h1) (agree U h2))).elim
  simpa only [card_product,card_univ] using bound

/-- Lemma 1 at a specified integer threshold. -/
def Rigidity (K I J F : Type) [Field F] [Fintype K] [Fintype I] [Fintype F]
    [DecidableEq K] [DecidableEq I] (m : ℕ) :=
  ∀ (A : Finset (Matrix K I F)) (f : Matrix K I F → Matrix K J F),
    m ≤ A.card → Compatible A f → ∃ L : Matrix I J F, ∃ B : Matrix K J F,
      Fintype.card (Matrix K I F) < (A.filter fun X => f X = X*L + B).card * Fintype.card F

/-- For any finite set of active left vertices of a strong subgraph,
the rigidity threshold is an upper bound that cannot be attained. -/
theorem active_bound {m : ℕ} (h : Strong E) (hl : Lifted E C ξ)
    (sep : Separates K C) (rig : Rigidity K I J F m)
    (V : Finset (Left K I J F T)) (active : ∀ x ∈ V, ∃ s, E x s) :
    V.card < m := by
  let A := V.image Prod.fst
  have card : A.card = V.card := by
    apply card_image_iff.mpr
    intro x hx y hy he
    obtain ⟨s,hs⟩ := active x hx
    obtain ⟨t,ht⟩ := active y hy
    exact left_unique h hl hs ht he
  have lift (X : Matrix K I F) : ∃ x : Left K I J F T, X ∈ A → x ∈ V ∧ x.1 = X := by
    by_cases hx : X ∈ A
    · obtain ⟨x,hx,he⟩ := mem_image.mp hx
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    exact ⟨(X,0,0),fun e => (hx e).elim⟩
  choose u hu using lift
  have wit : Witnesses C A (fun X => (u X).2.1) := by
    intro X hx Y hy hne
    obtain ⟨s,hs⟩ := active _ (hu X hx).1
    obtain ⟨t,ht⟩ := active _ (hu Y hy).1
    have hn : u X ≠ u Y := by
      intro he
      exact hne (by rw [← (hu X hx).2,he,(hu Y hy).2])
    have hw := two_slopes h hl hs ht hn
    rwa [(hu X hx).2,(hu Y hy).2] at hw
  rw [← card]
  by_contra! hh
  obtain ⟨L,B,hb⟩ := rig A _ hh wit.compatible
  exact hb.not_ge (piece_bound wit sep L B)

end
end StrongSixShift
