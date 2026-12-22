import Conjectures.CageGraphSum

namespace MooreGap.Cage.Graph
open Finset Roots
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x : V → ℝ} {h ε : ℝ} {M : Fin 256 → ℝ}

def Mirrored (x : V → ℝ) : Prop :=
  ∀ i j : Fin 256, countAt x (alpha i) + countAt x (-alpha i) =
    countAt x (alpha j) + countAt x (-alpha j)

def Matches (x : V → ℝ) (h ε : ℝ) (M : Fin 256 → ℝ) : Prop :=
  ∀ i, |h * (block x ε i).card - Fintype.card V * M i| ≤ (Fintype.card V:ℝ)/1000000

theorem hit_bound (pos : 0 < h) (nn : 0 ≤ ε) (close : Matches x h ε M)
    (i : Fin 256) (small : M i ≤ 182/100000) :
    h * countAt x (alpha i) ≤ 1821/1000000 * Fintype.card V := by
  have sub : countAt x (alpha i) ≤ (block x ε i).card := by
    apply card_le_card
    intro v hv
    have eq := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [eq,sub_self,abs_zero]; exact nn⟩
  have a := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sub) pos.le
  have b := (abs_le.mp (close i)).2
  have l := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  linarith

theorem mirror_sum (x : V → ℝ) (mir : Mirrored x) :
    2 * ((hits x).card:ℝ) =
      256 * ((countAt x (alpha (0:Fin 256)):ℝ) + countAt x (alpha (Fin.rev (0:Fin 256)))) := by
  classical
  let f (i : Fin 256) := (countAt x (alpha i):ℝ)
  have neg (i : Fin 256) : -alpha i = alpha i.rev := by rw [alpha_rev i,neg_neg]
  have pair (i : Fin 256) : f i + f i.rev = f 0 + f (Fin.rev 0) := by
    have eq := mir i 0
    rw [neg i,neg 0] at eq
    unfold f
    exact_mod_cast eq
  have rev : ∑ i : Fin 256, f i.rev = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  rw [hits_card,Nat.cast_sum]
  change 2 * ∑ i, f i = 256 * (f 0 + f (Fin.rev 0))
  calc
    _ = ∑ i, (f i + f i.rev) := by rw [sum_add_distrib,rev,two_mul]
    _ = _ := by simp only [pair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem root_limit (pos : 0 < h) (nn : 0 ≤ ε) (mir : Mirrored x)
    (close : Matches x h ε M) (a : M 0 ≤ 182/100000) (b : M (Fin.rev 0) ≤ 182/100000) :
    h * (hits x).card ≤ 47/100 * Fintype.card V := by
  have limit := congrArg (fun y : ℝ => h * y) (mirror_sum x mir)
  linarith [hit_bound pos nn close 0 a,hit_bound pos nn close _ b,
    Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

end
end MooreGap.Cage.Graph
