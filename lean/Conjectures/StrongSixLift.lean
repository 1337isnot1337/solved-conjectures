import Conjectures.StrongSixShifts
import Conjectures.StrongSixParameters
import Conjectures.StrongSixThreshold

/-!
# A finite bipartite graph with bounded strongly connected subgraphs

Restrict the right indices to the chosen slopes, pad the left side
with isolated vertices and delete excess edges. A strong subgraph
remains strong when its active vertices are relabelled injectively.
-/

namespace StrongSixShift
open Finset Matrix Real
open scoped Classical
noncomputable section

/-- An n-vertex bipartite graph with exactly m edges. The bound applies
to all strong subgraphs, with arbitrary isolated vertices. -/
def Controlled (n m : ℕ) (θ : ℝ) : Prop :=
  ∃ X Y : Type, ∃ (_ : Fintype X) (_ : Fintype Y),
    Fintype.card X + Fintype.card Y = n ∧
    ∃ E : X → Y → Prop, edgeCount E = m ∧
      ∀ E' : X → Y → Prop, (∀ x y, E' x y → E x y) → Strong E' → (edgeCount E' : ℝ) ≤ θ

section Relabel
variable {X Y L R : Type} {E : X → Y → Prop} {l : X → L} {r : Y → R}

private def relabel (E : X → Y → Prop) (l : X → L) (r : Y → R) (u : L) (v : R) :=
  ∃ x y, E x y ∧ l x = u ∧ r y = v

variable (hl : ∀ x y a b, E x y → E a b → l x = l a → x = a) (hr : Function.Injective r)

include hl hr in
private theorem relabel_cycle {n : ℕ} [NeZero n] {x a : X} {y b : Y}
    (t : Together E n x y a b) :
    Together (relabel E l r) n (l x) (r y) (l a) (r b) := by
  obtain ⟨u,v,hu,hv,adj,⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := t
  have onRing (x y) (k : Fin n) (hk : u k = x ∨ u (k+1) = x) (hk' : v k = y) :
      OnRing (l ∘ u) (r ∘ v) (l x) (r y) :=
    ⟨k,hk.imp (congrArg l) (congrArg l),congrArg r hk'⟩
  exact ⟨l ∘ u,r ∘ v,fun i j he => hu (hl _ _ _ _ (adj i).1 (adj j).1 he),hr.comp hv,
    fun k => ⟨⟨_,_,(adj k).1,rfl,rfl⟩,⟨_,_,(adj k).2,rfl,rfl⟩⟩,
    onRing _ _ i hi hi',onRing _ _ j hj hj'⟩

include hl hr in
private theorem relabel_strong (h : Strong E) : Strong (relabel E l r) := by
  rintro _ _ _ _ ⟨x,y,hx,rfl,rfl⟩ ⟨a,b,ha,rfl,rfl⟩ hn
  have hn' : x ≠ a ∨ y ≠ b :=
    hn.imp (fun ne he => ne (congrArg l he)) (fun ne he => ne (congrArg r he))
  rcases h hx ha hn' with t|⟨hx',hy',t⟩
  · exact .inl (relabel_cycle hl hr t)
  exact .inr ⟨fun he => hx' (hl x y a b hx ha he),hr.ne hy',relabel_cycle hl hr t⟩

include hl hr in
private theorem relabel_edges [Fintype X] [Fintype Y] [Fintype L] [Fintype R] :
    edgeCount E ≤ edgeCount (relabel E l r) := by
  unfold edgeCount
  apply card_le_card_of_injOn (fun z => (l z.1,r z.2))
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,z.1,z.2,(mem_filter.mp hz).2,rfl,rfl⟩
  · intro z hz w hw he
    have he' : l z.1 = l w.1 ∧ r z.2 = r w.2 := Prod.mk.inj he
    exact Prod.ext (hl _ _ _ _ (mem_filter.mp hz).2 (mem_filter.mp hw).2 he'.1) (hr he'.2)

private theorem trim [Fintype X] [Fintype Y] {n m : ℕ} {θ : ℝ}
    (size : Fintype.card X + Fintype.card Y = n) (hm : m ≤ edgeCount E)
    (bound : ∀ E' : X → Y → Prop, (∀ x y, E' x y → E x y) → Strong E' →
      (edgeCount E' : ℝ) ≤ θ) : Controlled n m θ := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hm
  refine ⟨X,Y,‹Fintype X›,‹Fintype Y›,size,fun x y => (x,y) ∈ s,?_,?_⟩
  · unfold edgeCount
    refine Eq.trans (congrArg Finset.card ?_) hc
    ext z
    simp
  intro E' sub strong
  exact bound E' (fun x y h => (mem_filter.mp (hs (sub x y h))).2) strong

end Relabel

section Graph
variable {K I J F T : Type} [Field F] [Fintype I] [AddCommGroup T]

abbrev Restricted (K T : Type) (C : Finset (Matrix I J F)) :=
  ↥C × Matrix K J F × T

/-- The lift restricted to the chosen slopes, with `a` isolated vertices. -/
def liftGraph (C : Finset (Matrix I J F)) (ξ : Matrix K I F → Matrix I J F → T) (a : ℕ) :
    (Left K I J F T ⊕ Fin a) → Restricted K T C → Prop
  | .inl x, s => x.2.1 = x.1 * s.1.1 + s.2.1 ∧ x.2.2 = s.2.2 + ξ x.1 s.1.1
  | .inr _, _ => False

variable [Fintype K] [Fintype J] [Fintype F] [Fintype T] [DecidableEq K] [DecidableEq I]

theorem lift_count (C : Finset (Matrix I J F)) (ξ : Matrix K I F → Matrix I J F → T) (a : ℕ) :
    edgeCount (liftGraph C ξ a) = Fintype.card (Matrix K I F) * C.card *
      Fintype.card (Matrix K J F) * Fintype.card T := by
  let Z := Matrix K I F × Restricted K T C
  have hz : Fintype.card Z = Fintype.card (Matrix K I F) * C.card *
      Fintype.card (Matrix K J F) * Fintype.card T := by
    unfold Z Restricted
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
    ac_rfl
  rw [← hz,← card_univ]
  symm
  unfold edgeCount
  let x (z : Z) : Left K I J F T :=
    (z.1,z.1 * z.2.1.1 + z.2.2.1,z.2.2.2 + ξ z.1 z.2.1.1)
  apply card_bij (fun z _ => ((Sum.inl (x z) : Left K I J F T ⊕ Fin a),z.2))
  · exact fun z _ => mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩
  · intro z _ w _ he
    have he' := Prod.mk.inj he
    have hx : x z = x w := Sum.inl.inj he'.1
    have hfst := congrArg Prod.fst hx
    exact Prod.ext hfst he'.2
  · rintro ⟨u,s⟩ hs
    have h := (mem_filter.mp hs).2
    cases u with
    | inr _ => exact False.elim h
    | inl u =>
      exact ⟨(u.1,s),mem_univ _,Prod.ext (congrArg Sum.inl
        (Prod.ext rfl (Prod.ext h.1.symm h.2.symm))) rfl⟩

set_option maxHeartbeats 500000 in
theorem lift_controlled (C : Finset (Matrix I J F)) (ξ : Matrix K I F → Matrix I J F → T)
    {n m : ℕ} {θ : ℝ}
    (size : (Fintype.card (Matrix K I F)+C.card)*Fintype.card (Matrix K J F)*Fintype.card T ≤ n)
    (count : m ≤ Fintype.card (Matrix K I F)*C.card*Fintype.card (Matrix K J F)*Fintype.card T)
    (bound : ∀ E : Left K I J F T → Right K I J F T → Prop,
      Strong E → Lifted E (C : Set _) ξ → (edgeCount E : ℝ) ≤ θ) :
    Controlled n m θ := by
  let a := n - (Fintype.card (Matrix K I F)+C.card)*Fintype.card (Matrix K J F)*Fintype.card T
  refine trim (E := liftGraph C ξ a) ?_ (count.trans_eq (lift_count C ξ a).symm) ?_
  · unfold Left Restricted
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_prod,Fintype.card_coe]
    calc
      _ = (Fintype.card (Matrix K I F)+C.card)*Fintype.card (Matrix K J F)*Fintype.card T + a :=
        by ring
      _ = n := Nat.add_sub_of_le size
  intro E sub h
  let l : (Left K I J F T ⊕ Fin a) → Left K I J F T := Sum.elim id (fun _ => 0)
  let r : Restricted K T C → Right K I J F T := fun s => (s.1.1,s.2)
  have hl (x y u v) (hx : E x y) (hu : E u v) (he : l x = l u) : x = u := by
    cases x with
    | inr _ => exact False.elim (sub _ _ hx)
    | inl x =>
      cases u with
      | inr _ => exact False.elim (sub _ _ hu)
      | inl u => exact congrArg Sum.inl he
  have hr : Function.Injective r := by
    intro s t he
    have hh : s.1.1 = t.1.1 ∧ s.2 = t.2 := Prod.mk.inj he
    exact Prod.ext (Subtype.ext hh.1) hh.2
  refine (Nat.cast_le.mpr (relabel_edges hl hr)).trans (bound _ (relabel_strong hl hr h) ?_)
  rintro _ _ ⟨x,s,he,rfl,rfl⟩
  cases x with
  | inr _ => exact False.elim (sub _ _ he)
  | inl x => exact ⟨s.1.2,sub _ _ he⟩

end Graph

section Parameters
variable {K I J F T : Type} [Field F] [Fintype K] [Fintype I] [Fintype J]
    [Fintype F] [AddCommGroup T] [Fintype T] [DecidableEq K] [DecidableEq I]

private theorem same_count {X : Type} (u v : Fintype X) :
    @Fintype.card X u = @Fintype.card X v := by rw [Subsingleton.elim u v]

private theorem combine (C : Finset (Matrix I J F)) {N Q p t n m b : ℕ} {θ : ℝ}
    (hN' : matrixSize K I F = N) (hQ' : matrixSize K J F = Q)
    (ht : Fintype.card T = t)
    (hc : C.card ≤ N) (hc' : N ≤ 2*C.card)
    (sep : Separates K (C : Set (Matrix I J F))) (rig : Rigidity K I J F b)
    (inc : ∀ (f : Matrix K I F → Matrix K J F) (g : Matrix I J F → Matrix K J F)
      (A : Finset (Matrix K I F)), |(incidences f g A C : ℝ) - (A.card : ℝ)*C.card/Q| ≤
        (N:ℝ)^2 / (p*(Q:ℝ)))
    (size : 2*N*Q*t ≤ n) (count : 2*m ≤ N*N*Q*t)
    (small : 4*((b:ℝ)*N/Q + (N:ℝ)^2/(p*(Q:ℝ))) ≤ t*θ)
    (many : ((Q:ℝ)*t+1)^(2*N) ≤ exp (θ/2)) : Controlled n m θ := by
  have hN : Fintype.card (Matrix K I F) = N := by
    rw [← hN']
    unfold matrixSize
    exact same_count _ _
  have hQ : Fintype.card (Matrix K J F) = Q := by
    rw [← hQ']
    unfold matrixSize
    exact same_count _ _
  have potential (A : Finset (Matrix K I F)) (f : Matrix K I F → Matrix K J F)
      (g : Matrix I J F → Matrix K J F) (ha : A.card < b) :
      4*(incidences f g A C : ℝ) ≤ Fintype.card T * θ := by
    rw [ht]
    have h := (le_abs_self _).trans (inc f g A)
    have h' : (A.card:ℝ)*C.card/Q ≤ (b:ℝ)*N/Q := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.mul_le_mul ha.le hc
    linarith
  obtain ⟨ξ,hξ⟩ := choose_shifts (T:=T) C (hc.trans_eq hN.symm) sep rig potential
    (by rw [hQ,ht,hN]; exact many)
  refine lift_controlled C ξ ?_ ?_ hξ
  · rw [hN,hQ,ht]
    exact (Nat.mul_le_mul_right t (Nat.mul_le_mul_right Q (show N + C.card ≤ 2*N by omega))).trans size
  · rw [hN,hQ,ht]
    have h := Nat.mul_le_mul_right t (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left N hc'))
    rw [show N*(2*C.card)*Q*t = 2*(N*C.card*Q*t) by ring] at h
    omega

end Parameters

/-- The input and output dimensions used in §4. -/
def inputCols (k : ℕ) := k^6+k
def outputCols (k : ℕ) := (k+1)*(4*k)+((2*k-1)*k^4+k)

set_option maxHeartbeats 900000 in
/-- The finite construction at the dimensions of Lemma 2. The parameters
b and θ bound the number of active left indices and surviving edges.
All hypotheses after the dimensions are numerical inequalities. -/
theorem finite_graph (F T : Type) [Field F] [Fintype F] [AddCommGroup T] [Fintype T]
    {k p t n m b : ℕ} {θ : ℝ} [CharP F p] (hp : Fintype.card F = p)
    (ht : Fintype.card T = t) (hk : 32 ≤ k) (large : fieldBound k 2 ≤ p) :
    let d := k * inputCols k
    let e := 2*d*(2*inputCols k+3)
    let N := p^d
    let Q := p^(k*outputCols k)
    (2*d)^(2*d) * 32^e < p → N^e ≤ p*b^e →
    2*N*Q*t ≤ n → 2*m ≤ N*N*Q*t →
    4*((b:ℝ)*N/Q + (N:ℝ)^2/(p*(Q:ℝ))) ≤ t*θ →
    ((Q:ℝ)*t+1)^(2*N) ≤ exp (θ/2) → Controlled n m θ := by
  intro d e N Q field dense size count small many
  let H := Fin (k-1)
  let M := Fin (k^6)
  let U := Fin ((2*k-1)*k^4+k)
  let K := Option H
  let I := M ⊕ K
  let J := Blocks H (4*k) ⊕ U
  have hK : Fintype.card K = k := by
    rw [Fintype.card_option,Fintype.card_fin,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hI : Fintype.card I = inputCols k := by
    rw [Fintype.card_sum,Fintype.card_fin,hK,inputCols]
  have hJ : Fintype.card J = outputCols k := by
    rw [Fintype.card_sum,block_count,hK,Fintype.card_fin,outputCols]
  have hd : Fintype.card (K × I) = d := by rw [Fintype.card_prod,hK,hI]
  have hN : matrixSize K I F = N := by rw [matrixSize_eq,hp,hK,hI]
  have hQ : matrixSize K J F = Q := by rw [matrixSize_eq,hp,hK,hJ]
  let z : H := ⟨0,by omega⟩
  have rig : Rigidity K I J F b := by
    apply dense_rigidity (K:=K) none (some z) (by simp)
    · rw [hp,hd,hI]
      exact field
    rw [hp,hd,hI]
    exact dense
  obtain ⟨C,hsep,hc,hc',hinc⟩ := prime_family M H U F hp hk hK
    (Fintype.card_fin _) (Fintype.card_fin _) large
  rw [hN] at hc hc'
  refine combine C hN hQ ht hc (by omega) hsep rig ?_ size count small many
  intro f g A
  have h := hinc f g A C (Finset.Subset.refl _)
  rw [hN,hQ] at h
  exact h

end
end StrongSixShift
