import Conjectures.CompoundTraceBinaryChain
import Conjectures.CompoundTraceBinaryReduce
import Conjectures.CompoundTraceBinarySamples
import Conjectures.CompoundTraceBinaryScores

/-! Compute any entry of a closed rational request from the original
matrix and the grid index. Return the canonical magnitude and denominator
in binary, as required by the integer packet construction. -/

namespace CompoundTrace.RandomTape.Binary
open Finset

private def attach (x : Fraction) (flag : Bool) : Calc :=
  let s := add x.top x.bot false
  ⟨⟨if flag then s.bits else x.top,x.bot⟩,s.work+1⟩

private theorem attach_spec {x : Fraction} {p : ℚ} {w b : ℕ}
    (h : Rep w b x p) (hw : b+1 ≤ w) (flag : Bool) :
    Rep w (b+1) (attach x flag).out (if flag then p+1 else p) ∧
    (attach x flag).work = 5*w+1 := by
  obtain ⟨_,a,d,hp,ha,hd,rfl,rfl⟩ := h
  obtain ⟨he,hs⟩ := add_word ha hd hw
  simp only [attach,words,he]
  refine ⟨?_,trivial⟩
  cases flag
  · exact ⟨hw,a,d,hp,ha.trans (Nat.le_succ _),hd.trans (Nat.le_succ _),rfl,rfl⟩
  refine ⟨hw,a+d,d,hp,hs,hd.trans (Nat.le_succ _),?_,rfl⟩
  simp only [ite_true,Nat.cast_add,add_div,div_self (by positivity : (d:ℚ) ≠ 0)]

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Fin (Fintype.card I))
  (Q : I → I → ℚ) {t w : ℕ}

private def labels := (List.finRange (Fintype.card I)).map e.symm

private theorem wire_eq (R : I → I → ℚ) (m : ℕ) (i j : (chain R m).V) :
    let D := chain R m
    closed D i j = if (closing R m i j (labels e)).yes then D.entry i j+1 else D.entry i j := by
  have hall (a : I) : a ∈ labels e := List.mem_map.mpr ⟨e a,by simp,e.symm_apply_apply a⟩
  have h := (closing_spec R m i j (labels e)).1
  simp only [hall,true_and] at h
  dsimp only [closed]
  split
  · rename_i hc
    obtain ⟨a,ha⟩ := h.mp hc
    rw [sum_eq_single a,ite_eq_left ha]
    · intro b _ hb
      exact ite_eq_right (fun he => hb ((chain R m).first.injective
        (congrArg Prod.fst (he.symm.trans ha))))
    simp
  rename_i hc
  have hn := mt h.mpr hc
  push Not at hn
  simp [hn]

def inputCalc (w : ℕ) (a : Tests I (digits Q) t) (x y : I) : Calc :=
  let r := ratioCalc w a
  let p := Q x y
  let z := times r.out (words w p.num.natAbs p.den)
  ⟨z.out,r.work+2*(w+1)+z.work⟩

def layerSize (n b t : ℕ) := scalarSize t (steps n b t)+b

def requestWord (n b t : ℕ) := layerSize n b t + 1 + (t+1)

def inputCost (w s : ℕ) := scalarCost w s+2*(w+1)+multCost w

omit [DecidableEq I] in
theorem input_spec (hQ : ∀ i j, 0 ≤ Q i j) (ht : 0 < t)
    (hw : requestWord (Fintype.card I) (digits Q) t ≤ w) (a : Tests I (digits Q) t) (x y : I) :
    Rep w (layerSize (Fintype.card I) (digits Q) t) (inputCalc Q w a x y).out
      (input Q (digits Q) t a x y) ∧
    (inputCalc Q w a x y).work ≤ inputCost w (steps (Fintype.card I) (digits Q) t) := by
  have hh : max (Q x y).num.natAbs.size (Q x y).den.size ≤ digits Q :=
    le_trans (le_sup (f:=fun j => max (Q x j).num.natAbs.size (Q x j).den.size) (mem_univ y))
      (le_sup (f:=fun i => univ.sup fun j => max (Q i j).num.natAbs.size (Q i j).den.size)
        (mem_univ x))
  unfold requestWord layerSize at hw
  have hv := of_rat (x:=Q x y) (max_le_iff.mp hh) (show digits Q ≤ w by omega)
  rw [abs_of_nonneg (hQ x y)] at hv
  obtain ⟨hr,hc⟩ := ratio_spec ht (show t+1 ≤ w by omega) (by omega) a
  obtain ⟨hz,he⟩ := hr.mul hv (by omega)
  exact ⟨hz,Nat.add_le_add (Nat.add_le_add_right hc _) he.le⟩

def entryCost (w s n m : ℕ) :=
  inputCost w s+2*(w+1)+4*m + 2*n + (1+n*(6*m+7)) + (5*w+1) + reduceCost w

def entryCalc (w : ℕ) (a : Tests I (digits Q) t) (i j : (query Q (digits Q) t a).V) : Calc :=
  let R := input Q (digits Q) t a
  let z := openEntry R w (inputCalc Q w a) (t-1) i j
  let p := closing R (t-1) i j (labels e)
  let v := attach z.out p.yes
  let r := reduce w v.out
  ⟨r.out,z.work+2*(Fintype.card I)+p.work+v.work+r.work⟩

theorem entry_spec (hQ : ∀ i j, 0 ≤ Q i j) (ht : 0 < t)
    (hw : requestWord (Fintype.card I) (digits Q) t ≤ w)
    (a : Tests I (digits Q) t) (i j : (query Q (digits Q) t a).V) :
    Canonical w (entryCalc e Q w a i j).out (closed (query Q (digits Q) t a) i j) ∧
    (entryCalc e Q w a i j).work ≤
      entryCost w (steps (Fintype.card I) (digits Q) t) (Fintype.card I) (t-1) := by
  let R := input Q (digits Q) t a
  have hb : 1 ≤ layerSize (Fintype.card I) (digits Q) t := by
    unfold layerSize scalarSize
    omega
  have hh : layerSize (Fintype.card I) (digits Q) t + 1 ≤ w := by
    unfold requestWord at hw
    omega
  obtain ⟨hz,hc⟩ := open_spec R hb (by omega : layerSize (Fintype.card I) (digits Q) t ≤ w)
    (input_spec Q hQ ht hw a) (t-1) i j
  obtain ⟨hv,hd⟩ := attach_spec hz hh (closing R (t-1) i j (labels e)).yes
  have he := wire_eq e R (t-1) i j
  dsimp only at he
  rw [← he] at hv
  obtain ⟨hr,hu⟩ := reduce_spec hv
  have hg := (closing_spec R (t-1) i j (labels e)).2
  rw [show (labels e).length = Fintype.card I by simp [labels]] at hg
  exact ⟨hr,Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hc _) hg) hd.le) hu⟩

end CompoundTrace.RandomTape.Binary
