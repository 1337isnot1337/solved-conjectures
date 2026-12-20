import Conjectures.CliqueFreePackingTriangleBound

/-!
# Edge accounting for a split level graph

A split graph projects to one dyadic level. Directed edges have
unique images, even if several vertices project to the same
vertex. Nonnegative edge charges therefore sum to at most their
total in the original graph.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I V : Type} [Fintype I] [Fintype V] {H : SimpleGraph I} {G : SimpleGraph V}
    {w x y : I → ℝ} {f : V → I} {t : ℤ}

def arcs (G : SimpleGraph V) (a : V → V → ℝ) :=
  ∑ u, ∑ v ∈ neighbors G u, a u v

theorem arcs_sum (G : SimpleGraph V) (a : V → V → ℝ) :
    arcs G a = ∑ e ∈ Sparse.ordered G univ univ, a e.1 e.2 := by
  rw [Sparse.ordered,sum_filter,sum_product]
  simp only [arcs,neighbors,sum_filter]

theorem arcs_flip (G : SimpleGraph V) (a : V → V → ℝ) :
    arcs G (fun i j => a j i) = arcs G a := by
  simp only [arcs,neighbors,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [SimpleGraph.adj_comm]

theorem arcs_le (p : EdgeMap G H f) (a : V → V → ℝ) (d : I → I → ℝ)
    (hd : ∀ i j, H.Adj i j → 0 ≤ d i j)
    (le : ∀ u v, G.Adj u v → a u v ≤ d (f u) (f v)) : arcs G a ≤ arcs H d := by
  let g : V × V → I × I := fun e => (f e.1,f e.2)
  have sub : (Sparse.ordered G univ univ).image g ⊆ Sparse.ordered H univ univ := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact Sparse.mem_ordered.mpr ⟨⟨mem_univ _,mem_univ _⟩,p.map _ _ (Sparse.mem_ordered.mp hv).2⟩
  have inj : Set.InjOn g ↑(Sparse.ordered G univ univ) := by
    intro e he v hv eq
    obtain ⟨a,b⟩ := p.inj _ _ _ _ (Sparse.mem_ordered.mp he).2 (Sparse.mem_ordered.mp hv).2
      (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    exact Prod.ext a b
  rw [arcs_sum,arcs_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun e he _ => hd _ _ (Sparse.mem_ordered.mp he).2))
  rw [sum_image inj]
  exact sum_le_sum fun e he => le _ _ (Sparse.mem_ordered.mp he).2

def gross (w x : I → ℝ) (i j : I) := (x i+x j)*w i*w j

omit [Fintype I] in
theorem gross_nonneg (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) (i j : I) :
    0 ≤ gross w x i j :=
  mul_nonneg (mul_nonneg (add_nonneg (hx i) (hx j)) (hw i).le) (hw j).le

theorem gross_sum (H : SimpleGraph I) (w x : I → ℝ) :
    arcs H (gross w x) = 2*edgeMass H w x := by
  let a (i j : I) := x i*w i*w j
  have e (i j : I) : gross w x i j = a i j + a j i := by unfold gross a; ring
  have d : arcs H a = edgeMass H w x := by
    simp only [arcs,edgeMass,load,mul_sum,a]
  have eq : arcs H (gross w x) = arcs H a + arcs H (fun i j => a j i) := by
    simp only [arcs,e,sum_add_distrib]
  rw [eq,arcs_flip H a,d,two_mul]

structure Split (H : SimpleGraph I) (w x y : I → ℝ) (t : ℤ) where
  V : Type
  fi : Fintype V
  G : SimpleGraph V
  proj : V → I
  edge : EdgeMap G (level H w x y (dyadic t)) proj

attribute [instance] Split.fi

namespace Split

def initial (H : SimpleGraph I) (w x y : I → ℝ) (t : ℤ) : Split H w x y t where
  V := I
  fi := inferInstance
  G := level H w x y (dyadic t)
  proj := id
  edge := ⟨fun _ _ e => e,fun _ _ _ _ _ _ a b => ⟨a,b⟩⟩

variable (s : Split H w x y t)

omit [Fintype I]


def q (u : s.V) := rescale w x (dyadic t) (s.proj u)

def degree (u : s.V) := load (neighbors s.G) s.q u

def size (l : ℝ) := ∀ u, s.degree u ≤ exp l

def mass := dyadic t * ∑ i, ∑ j, ∑ k, term s.G s.q i j k

def credit (P : I → Prop) :=
  dyadic t * ∑ i, if P (s.proj i) then s.q i*s.degree i else 0

theorem q_pos (hw : ∀ i, 0 < w i) (u : s.V) : 0 < s.q u :=
  (hw _).trans_le (rescale_ge (dyadic_pos _) (hw _) _)

theorem degree_nonneg (hw : ∀ i, 0 < w i) (u : s.V) : 0 ≤ s.degree u :=
  sum_nonneg fun v _ => (s.q_pos hw v).le

theorem mass_nonneg (hw : ∀ i, 0 < w i) : 0 ≤ s.mass :=
  mul_nonneg (dyadic_pos _).le (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => term_nonneg (s.q_pos hw) _ _ _ _)

theorem original : EdgeMap s.G H s.proj :=
  ⟨fun i j e => (s.edge.map i j e).1,s.edge.inj⟩

theorem arc_le (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) {u v : s.V} (e : s.G.Adj u v) :
    dyadic t*s.q u*s.q v ≤ gross w x (s.proj u) (s.proj v) := by
  have h := pair_lower (dyadic_pos t) hw hx (s.edge.map _ _ e).2.2.2
  rw [le_div_iff₀ (dyadic_pos t)] at h
  unfold gross q
  linarith only [h]

theorem credit_eq (P : I → Prop) :
    s.credit P = arcs s.G (fun i j =>
      if P (s.proj i) then dyadic t*s.q i*s.q j else 0) := by
  rw [credit,mul_sum,arcs]
  refine sum_congr rfl fun i _ => ?_
  by_cases p : P (s.proj i)
  · simp only [ite_eq_left p,degree,load,mul_sum,mul_assoc]
  simp [p]

variable [Fintype I]

theorem credit_le (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) (P : I → Prop) :
    s.credit P ≤ arcs H (fun i j => if P i then gross w x i j else 0) := by
  rw [s.credit_eq]
  apply arcs_le s.original
  · intro i j _
    split
    · exact gross_nonneg hw hx i j
    exact le_rfl
  intro u v e
  split
  · exact s.arc_le hw hx e
  exact le_rfl

end Split

abbrev Family (H : SimpleGraph I) (w x y : I → ℝ) := ∀ t, Split H w x y t

def Family.total (F : Family H w x y) := ∑ t ∈ levels w x y, (F t).mass

def Family.size (F : Family H w x y) (l : ℝ) := ∀ t ∈ levels w x y, (F t).size l

def Family.start (H : SimpleGraph I) (w x y : I → ℝ) : Family H w x y := Split.initial H w x y

theorem Family.initial_mass (H : SimpleGraph I) (w x y : I → ℝ) :
    (Family.start H w x y).total = levelMass H w x y := by
  unfold Family.total levelMass
  refine sum_congr rfl fun t _ => ?_
  simp only [Split.mass,mul_sum]
  rfl

theorem LevelData.initial_size {B : Type} [DecidableEq I] {part : I → B} {r : ℕ} {Λ : ℝ}
    (data : LevelData H part w x y r Λ) :
    (Family.start H w x y).size (log (8*Λ)) :=
  fun t _ => data.levelSize (dyadic_pos t)

theorem Family.total_nonneg (F : Family H w x y) (hw : ∀ i, 0 < w i) : 0 ≤ F.total :=
  sum_nonneg fun t _ => (F t).mass_nonneg hw

theorem Family.credits (F : Family H w x y) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (P : ℤ → I → Prop) {c : ℝ}
    (n : ∀ i, ((levels w x y).filter fun t => P t i).card ≤ c) :
    ∑ t ∈ levels w x y, (F t).credit (P t) ≤ c*(2*edgeMass H w x) := by
  refine le_trans (sum_le_sum fun t _ => (F t).credit_le hw hx (P t)) ?_
  rw [← gross_sum]
  unfold arcs
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (n i) (gross_nonneg hw hx i j)

end Dual

end
end CliqueFreePacking.Drift
