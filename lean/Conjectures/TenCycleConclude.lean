import Conjectures.TenCycleWitness
import Conjectures.TenCycleGraph
import Conjectures.TenCycleCost

/-! From the sampled line system to a bipartite graph with prescribed
order and size. Both restrictions on the subgraph are treated. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

open Real

variable {r D k C n M Q c : ℕ} {α B : ℝ}

theorem enough (hn : 0 < n) (box : n ≤ 2^(2*k+2)*Q*D)
    (lines : Q*D ≤ 4*M) (edges : (2:ℝ)^(2*k+4)*(n:ℝ)^α ≤ D) :
    ⌈(n:ℝ)^(1+α)⌉₊ ≤ M*D := by
  have h : n ≤ 2^(2*k+4)*M := calc
    _ ≤ _ := box
    _ = 2^(2*k+2)*(Q*D) := by rw [mul_assoc]
    _ ≤ 2^(2*k+2)*(4*M) := Nat.mul_le_mul_left _ lines
    _ = _ := by rw [show 2*k+4=2*k+2+2 by omega,pow_add _ (2*k+2) 2]; ring
  apply Nat.ceil_le.mpr
  rw [rpow_add (by positivity : (0:ℝ)<n),rpow_one,Nat.cast_mul]
  calc
    _ ≤ (2^(2*k+4)*M:ℝ)*(n:ℝ)^α :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = (M:ℝ)*(2^(2*k+4)*(n:ℝ)^α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left edges (by positivity)

def Obstruction (n m : ℕ) (B : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
    G.edgeSet.ncard = m ∧ G.Colorable 2 ∧
    ∀ H ≤ G, ((Diam5 H ∧ TwoConn H) ∨ TenCycleProperty H) → (H.edgeSet.ncard:ℝ) ≤ B

theorem construct (hk : 16 ≤ k) (hr : 2*k ≤ r) (hc : 21 ≤ C)
    (hd : D = r^(k*(k-2)-21)) (large : cutoff C ≤ r) (limit : n ≤ r^(C-20))
    (fit : 2^(k+2) * (r*r^k)^k * D ≤ n) (edges : (2:ℝ)^(2*k+4)*(n:ℝ)^α ≤ D)
    (loss : (2*(C:ℝ)+2)*(D:ℝ)^2 ≤ B*r)
    (m : ℕ) (hm : m ≤ ⌈(n:ℝ)^(1+α)⌉₊) : Obstruction n m B := by
  have rp : 0 < r := by omega
  have dp : 0 < D := by rw [hd]; positivity
  have hn : 0 < n := (by positivity : 0 < 2^(k+2)*(r*r^k)^k*D).trans_le fit
  obtain ⟨T,ht,small,full⟩ := box (by omega) rp dp fit
  obtain ⟨I,U,i,u,e,f,c,cp,dc,g,num,low⟩ := witness hk hr hc hd large limit ht small
  have ed := hm.trans (enough hn full low edges)
  obtain ⟨G,hG,size,bip⟩ := thin g.toLineHyp c m (dc ▸ ed)
  refine ⟨_,inferInstance,G,?_,size,bip,?_⟩
  · simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using num
  intro H sub ok
  have deg := (degrees hk rp hd rfl).1
  refine (control g (by omega) cp deg (by omega) (sub.trans hG) ok).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<r)
  convert loss using 1
  rw [dc]
  push_cast
  ring

end
end DukeErdosRodlTenCycles.Sample
