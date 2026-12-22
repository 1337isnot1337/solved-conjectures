import Conjectures.PostageColumns
import Conjectures.PostageGuard
import Conjectures.PostageSlack

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

variable {W : Cols h T} {M : Moduli (Fin h)} {p D H : ℕ}

def weight (M : Moduli (Fin h)) (W : Cols h T) (v : T) :=
  M.pack (fun i => W i v)

omit [Fintype T] [DecidableEq T] in
theorem weight_sum (M : Moduli (Fin h)) (W : Cols h T) (u : Fin h ↪ T) (x : Fin h → ℤ) :
    (∑ i, weight M W (u i)*x i) = M.pack (act (minor W u) x) := by
  simp only [weight,Moduli.pack,act,minor,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype T] [DecidableEq T] in
theorem weight_eq (hw : Equal s W) (M : Moduli (Fin h)) :
    ∃ c : ℤ, ∀ a ∈ s, ∑ v ∈ a, weight M W v = c := by
  obtain ⟨c,hc⟩ := hw
  refine ⟨M.pack c,fun a ha => ?_⟩
  simp only [weight,Moduli.pack]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,hc i a ha]

omit [Fintype T] [DecidableEq T] in
theorem expand (M : Moduli (Fin h)) (W : Cols h T) (u : Fin h ↪ T)
    (x y : Fin h → ℤ) :
    (∑ i, weight M W (u i)*x i) - (∑ i, weight M W (u i)*y i) =
    M.pack (act (minor W u) x - act (minor W u) y) := by
  rw [weight_sum,weight_sum]
  simp only [Moduli.pack,Pi.sub_apply,mul_sub,sum_sub_distrib]

def linear (hs : Safe (minor W) D H) (hc : Cluster M p D)
    (hu : 0 < n) (hn : n+H ≤ p) (he : n^h ≤ M.volume) : Code h T (Fin n) where
  q := M.volume
  mark v k := weight M W v * k.val
  good := univ
  pos := by rwa [Fintype.card_fin]
  size := by rwa [Fintype.card_fin]
  recover := by
    intro a x y _ _ ht
    rw [expand] at ht
    have hh := hs.solve hc hn a (x:=fun i => (x i).val) (y:=fun i => (y i).val)
      (fun i => tight.nat (x i).isLt (y i).isLt) (M.unpack _ ht)
    exact funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun hh i))

omit [Fintype T] [DecidableEq T] in
theorem capacity (Q h C H D b : ℕ) (hD : 0 < D) :
    ∃ p > H, D ∣ p-1 ∧ b ≤ p-H ∧ Q*(p+C)^h ≤ (Q+1)*(p-H)^h := by
  obtain ⟨r,hr⟩ := Filter.eventually_atTop.1 (Lift.slack (H+C) h (Q-1))
  let p := (r+b+H)*D+1
  have ht : r+b+H < p := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hD)
  refine ⟨p,by omega,dvd_mul_left _ _,by omega,?_⟩
  by_cases hq : Q = 0
  · simp [hq]
  have hh := hr (p-H) (by omega)
  rwa [show Q-1+1 = Q by omega,show Q-1+2=Q+1 by omega,
    show p-H+(H+C) = p+C by omega] at hh

end
end Postage.Joint
