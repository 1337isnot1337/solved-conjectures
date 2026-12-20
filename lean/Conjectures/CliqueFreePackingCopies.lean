import Conjectures.CliqueFreePackingCoupling

/-!
# Copies indexed by incidence labels

At a vertex u there is one copy for each possible label.
We keep an edge when the labels at both ends qualify. The
reverse row of the labeling kernel bounds the neighborhood
weight at every copy.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V I : Type} {G : SimpleGraph V} {q : V → ℝ} {l : ℝ}
    {Y : V → V → V} {Q : V → V → V → Prop} {K : V → V → V → ℝ}

def copies (G : SimpleGraph V) (Y : V → V → V) (Q : V → V → V → Prop) :
    SimpleGraph (V × V) where
  Adj i j := G.Adj i.1 j.1 ∧ i.2 = Y i.1 j.1 ∧ j.2 = Y j.1 i.1 ∧
    Q i.1 j.1 i.2 ∧ Q j.1 i.1 j.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem copies_map (G : SimpleGraph V) (Y : V → V → V) (Q : V → V → V → Prop) :
    EdgeMap (copies G Y Q) G Prod.fst where
  map _ _ e := e.1
  inj i j k u a b e f := by
    constructor
    · refine Prod.ext e ?_
      rw [a.2.1,b.2.1,e,f]
    refine Prod.ext f ?_
    rw [a.2.2.1,b.2.2.1,e,f]

def qualifies (K : V → V → V → ℝ) (q : V → ℝ) (l : ℝ) (i j y : V) :=
  q j ≤ exp (√l) * K i y j

variable [Fintype V]

structure Stochastic (K : V → V → V → ℝ) : Prop where
  nonneg : ∀ i j k, 0 ≤ K i j k
  unit : ∀ i j, ∑ k, K i j k = 1

theorem copies_load (rows : Stochastic K) (G : SimpleGraph V) (q : V → ℝ) (l : ℝ)
    (Y : V → V → V) (a : V × V) :
    load (neighbors (copies G Y (qualifies K q l))) (q ∘ Prod.fst) a ≤ exp (√l) := by
  let N := neighbors (copies G Y (qualifies K q l)) a
  have inj : Set.InjOn (Prod.fst : V × V → V) ↑N := by
    intro b hb c hc eq
    exact ((copies_map G Y _).inj a b a c (adjacent.mp hb) (adjacent.mp hc) rfl eq).2
  calc
    _ ≤ ∑ b ∈ N, exp (√l) * K a.1 a.2 b.1 := by
      exact sum_le_sum fun b hb => (adjacent.mp hb).2.2.2.1
    _ = ∑ j ∈ N.image Prod.fst, exp (√l) * K a.1 a.2 j := by rw [sum_image inj]
    _ ≤ ∑ j, exp (√l) * K a.1 a.2 j := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => mul_nonneg (exp_pos _).le (rows.nonneg _ _ j))
    _ = _ := by rw [← mul_sum,rows.unit,mul_one]

variable {H : SimpleGraph I} {w x y : I → ℝ} {t : ℤ}

namespace Split

variable (s : Split H w x y t)

def label (Y : s.V → s.V → s.V) (Q : s.V → s.V → s.V → Prop) : Split H w x y t where
  V := s.V × s.V
  fi := inferInstance
  G := copies s.G Y Q
  proj := s.proj ∘ Prod.fst
  edge := s.edge.comp (copies_map _ _ _)

theorem label_size {K : s.V → s.V → s.V → ℝ} (rows : Stochastic K)
    (Y : s.V → s.V → s.V) (l : ℝ) : (s.label Y (qualifies K s.q l)).size (√l) :=
  copies_load rows s.G s.q l Y

theorem label_mass (Y : s.V → s.V → s.V) (Q : s.V → s.V → s.V → Prop) :
    (s.label Y Q).mass = dyadic t*triangleTotal (copies s.G Y Q) (s.q ∘ Prod.fst) := rfl

end Split

def lifted (G : SimpleGraph V) (q : V → ℝ) (Y : V → V → V) (Q : V → V → V → Prop)
    (i j k : V) :=
  term (copies G Y Q) (q ∘ Prod.fst) (i,Y i j) (j,Y j k) (k,Y k i)

omit [Fintype V] in
theorem lifted_nonneg (hq : ∀ i, 0 < q i) (G : SimpleGraph V)
    (Y : V → V → V) (Q : V → V → V → Prop) (i j k : V) :
    0 ≤ lifted G q Y Q i j k :=
  term_nonneg (w:=q ∘ Prod.fst) (fun a => hq a.1) (copies G Y Q) (i,Y i j) (j,Y j k) (k,Y k i)

theorem lifted_sum (hq : ∀ i, 0 < q i) (G : SimpleGraph V)
    (Y : V → V → V) (Q : V → V → V → Prop) :
    ∑ i, ∑ j, ∑ k, lifted G q Y Q i j k ≤ triangleTotal (copies G Y Q) (q ∘ Prod.fst) := by
  let c := term (copies G Y Q) (q ∘ Prod.fst)
  have nn (a b d : V × V) : 0 ≤ c a b d := term_nonneg (w:=q ∘ Prod.fst) (fun a => hq a.1) _ _ _ _
  simp only [triangleTotal,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s:=(univ : Finset V)) (f:=fun u j =>
    ∑ v, ∑ k, ∑ z, c (i,u) (j,v) (k,z))]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (single_le_sum (f:=fun u => ∑ v, ∑ k, ∑ z, c (i,u) (j,v) (k,z))
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _)
    (mem_univ (Y i j)))
  rw [sum_comm (f:=fun v k => ∑ z, c (i,Y i j) (j,v) (k,z))]
  refine sum_le_sum fun k _ => ?_
  refine le_trans ?_ (single_le_sum (f:=fun v => ∑ z, c (i,Y i j) (j,v) (k,z))
    (fun _ _ => sum_nonneg fun _ _ => nn _ _ _) (mem_univ (Y j k)))
  exact single_le_sum (f:=fun z => c (i,Y i j) (j,Y j k) (k,z))
    (fun _ _ => nn _ _ _) (mem_univ (Y k i))

end Dual

end
end CliqueFreePacking.Drift
