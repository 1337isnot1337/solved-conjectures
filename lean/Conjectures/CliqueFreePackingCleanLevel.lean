import Conjectures.CliqueFreePackingVertexLoss

/-!
# Charging triangles lost by deletion

A disappearing triangle is charged to a directed edge in
one of its six orderings. For the first deletion, take a middle
vertex as the tail and a low-priced vertex as the head.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I B V : Type} {H : SimpleGraph I} {G K : SimpleGraph V}
    {w x y : I → ℝ} {q : V → ℝ} {part : I → B}
    {Λ l : ℝ} {t : ℤ} {r : ℕ}

def Hit (P : V → V → Prop) (i j k : V) :=
  P i j ∨ P i k ∨ P j i ∨ P j k ∨ P k i ∨ P k j

def affected (G : SimpleGraph V) (q : V → ℝ) (P : V → V → Prop) (i j k : V) :=
  if P i j then term G q i j k else 0

def six (a : V → V → V → ℝ) (i j k : V) :=
  a i j k + a i k j + a j i k + a j k i + a k i j + a k j i

theorem six_sum [Fintype V] (a : V → V → V → ℝ) :
    (∑ i, ∑ j, ∑ k, six a i j k) = 6*∑ i, ∑ j, ∑ k, a i j k := by
  have e (b : V → V → V → ℝ) :
      (∑ i, ∑ j, ∑ k, b i k j) = ∑ i, ∑ j, ∑ k, b i j k :=
    sum_congr rfl fun _ _ => sum_comm
  have d (b : V → V → V → ℝ) :
      (∑ i, ∑ j, ∑ k, b j i k) = ∑ i, ∑ j, ∑ k, b i j k := sum_comm
  simp only [six,sum_add_distrib]
  have h₁ := d (fun i j k => a i k j)
  have h₂ := e (fun i j k => a j i k)
  have h₃ := d (fun i j k => a k i j)
  linarith only [e a,d a,h₁,h₂,h₃]

private theorem hit_pay {P : V → V → Prop} {i j k : V} (hq : ∀ u, 0 < q u) (G : SimpleGraph V)
    (h : Hit P i j k) : term G q i j k ≤ six (affected G q P) i j k := by
  have n (a b c : V) : 0 ≤ affected G q P a b c := by
    unfold affected
    split
    · exact term_nonneg hq _ _ _ _
    exact le_rfl
  have d (a b c : V) (e : P a b) : affected G q P a b c = term G q a b c := ite_eq_left e
  have h₁ := term_flip G q i j k
  have h₂ := term_swap G q i j k
  have h₃ := h₂.trans (term_flip G q j i k)
  have h₄ := h₁.trans (term_swap G q i k j)
  have h₅ := h₄.trans (term_flip G q k i j)
  have nn := n i j k
  have na := n i k j
  have nb := n j i k
  have nc := n j k i
  have nd := n k i j
  have ne := n k j i
  unfold six
  rcases h with h|h|h|h|h|h
  · linarith only [d i j k h,na,nb,nc,nd,ne]
  · linarith only [d i k j h,h₁,nn,nb,nc,nd,ne]
  · linarith only [d j i k h,h₂,nn,na,nc,nd,ne]
  · linarith only [d j k i h,h₃,nn,na,nb,nd,ne]
  · linarith only [d k i j h,h₄,nn,na,nb,nc,ne]
  linarith only [d k j i h,h₅,nn,na,nb,nc,nd]

theorem lost_mass [Fintype V] (G K : SimpleGraph V) (hq : ∀ u, 0 < q u)
    (P : V → V → Prop) (hit : ∀ i j k, Tri G i j k → ¬Tri K i j k → Hit P i j k) :
    ∑ i, ∑ j, ∑ k, term G q i j k ≤ (∑ i, ∑ j, ∑ k, term K q i j k) +
      6*∑ i, ∑ j, ∑ k, affected G q P i j k := by
  rw [← six_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have n (a b c : V) : 0 ≤ affected G q P a b c := by
    unfold affected
    split
    · exact term_nonneg hq _ _ _ _
    exact le_rfl
  have nn : 0 ≤ six (affected G q P) i j k :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (n _ _ _) (n _ _ _))
      (n _ _ _)) (n _ _ _)) (n _ _ _)) (n _ _ _)
  by_cases tg : Tri G i j k
  · by_cases tk : Tri K i j k
    · rw [term,ite_eq_left tg,term,ite_eq_left tk]
      exact le_add_of_nonneg_right nn
    exact (hit_pay hq G (hit i j k tg tk)).trans (le_add_of_nonneg_left (term_nonneg hq _ _ _ _))
  rw [term,ite_eq_right tg]
  exact add_nonneg (term_nonneg hq _ _ _ _) nn

theorem affected_sum [Fintype V] (G : SimpleGraph V) (q : V → ℝ)
    (A B : V → Prop) (i : V) :
    (∑ j, ∑ k, affected G q (fun u v => A u ∧ B v) i j k) =
      if A i then q i*Sparse.cross G q ((neighbors G i).filter B) (neighbors G i) else 0 := by
  by_cases hi : A i
  · simp only [affected,hi,true_and,ite_true,Sparse.cross,Sparse.row,neighbors,sum_filter]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : G.Adj i j
    · by_cases bj : B j
      · simp only [hj,bj,ite_true,mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [term,Tri,hj,true_and]
        by_cases e : G.Adj i k <;> by_cases f : G.Adj j k <;> simp [e,f,mul_assoc]
      simp [bj]
    simp [term,Tri,hj]
  simp [affected,hi]

namespace Split
variable (s : Split H w x y t)

def restrict {K : SimpleGraph s.V} (sub : K ≤ s.G) : Split H w x y t where
  V := s.V
  fi := s.fi
  G := K
  proj := s.proj
  edge := ⟨fun i j e => s.edge.map i j (sub e),
    fun i j k u e a => s.edge.inj i j k u (sub e) (sub a)⟩

theorem restrict_size (hw : ∀ i, 0 < w i) (cap : s.size l) {K : SimpleGraph s.V}
    (sub : K ≤ s.G) : (s.restrict sub).size l := by
  intro u
  change load (neighbors K) s.q u ≤ exp l
  have sub' : neighbors K u ⊆ neighbors s.G u :=
    fun _ h => adjacent.mpr (sub (adjacent.mp h))
  exact (sum_le_sum_of_subset_of_nonneg sub' (fun v _ _ => (s.q_pos hw v).le)).trans (cap u)

def cleanGraph (l : ℝ) : SimpleGraph s.V where
  Adj i j := s.G.Adj i j ∧ ¬s.smallPrice l i ∧ ¬s.smallPrice l j
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem clean_le (l : ℝ) : s.cleanGraph l ≤ s.G := fun _ _ e => e.1

def clean (l : ℝ) := s.restrict (s.clean_le l)

theorem middle_kept (hl : 32 ≤ l) {i : s.V} (m : middle x t (s.proj i)) :
    ¬s.smallPrice l i := by
  have hp : 0 < l := by linarith
  have he : 1/l^4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  unfold smallPrice
  exact not_lt_of_ge ((mul_le_of_le_one_left (dyadic_pos _).le he).trans m.1)

theorem clean_hit (hl : 32 ≤ l) (i j k : s.V) (tri : Tri s.G i j k)
    (lost : ¬Tri (s.cleanGraph l) i j k) :
    Hit (fun u v => middle x t (s.proj u) ∧ s.smallPrice l v) i j k := by
  have poor : s.smallPrice l i ∨ s.smallPrice l j ∨ s.smallPrice l k := by
    by_contra! h
    exact lost ⟨⟨tri.1,h.1,h.2.1⟩,⟨tri.2.1,h.1,h.2.2⟩,⟨tri.2.2,h.2.1,h.2.2⟩⟩
  have a := s.middle_kept hl (i:=i)
  have b := s.middle_kept hl (i:=j)
  have c := s.middle_kept hl (i:=k)
  have m := s.tri_middle tri
  unfold Hit
  tauto

theorem clean_loss [Fintype I] (data : LevelData H part w x y r Λ)
    (hl : 32 ≤ l) (hl' : l ≤ log (8*Λ)) (cap : s.size l) :
    s.mass ≤ (s.clean l).mass + 6*deletionFee r l*s.credit (middle x t) := by
  let P := fun u v => middle x t (s.proj u) ∧ s.smallPrice l v
  have hw := fun i => (data.weight i).1
  have h := lost_mass s.G (s.cleanGraph l) (s.q_pos hw) P (s.clean_hit hl)
  have le : (∑ i, ∑ j, ∑ k, affected s.G s.q P i j k) ≤
      deletionFee r l * ∑ i, if middle x t (s.proj i) then s.q i*s.degree i else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [affected_sum s.G s.q (fun u => middle x t (s.proj u)) (s.smallPrice l)]
    split
    · have a := mul_le_mul_of_nonneg_left (s.poor_cross data hl hl' cap i) (s.q_pos hw i).le
      unfold poor at a
      linarith only [a]
    rw [mul_zero]
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left le (by norm_num)) _)) (dyadic_pos t).le).trans ?_
  change _ ≤ dyadic t*(∑ i, ∑ j, ∑ k, term (s.cleanGraph l) s.q i j k) + _
  rw [credit]
  exact le_of_eq (by ring)

end Split
end Dual

end
end CliqueFreePacking.Drift
