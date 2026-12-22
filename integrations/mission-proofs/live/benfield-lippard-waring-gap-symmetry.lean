import Mathlib
import Definitions.Def_Prove2MeWaringGapSymmetry

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/WaringGapSymmetry{Core,Monoid,Residues,Injective,Lift,Bridge,,Uniform}.lean
(MIT, curated by OpenAI Codex and Cinna Davis), together with lean/Conjectures/WaringUpstream/D5/**
(Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0: the import closure of
BenfieldLippard.eventual_fixed_length from the-omega-institute/trureturing at revision 687878cf,
whose Hilbert–Waring proof adapts the Waring formalization authors' waring-lean4 at revision
cd0735c2; each such section keeps its original notice). The conjecture is Conjecture 10.1 of
Benfield and Lippard.
The solved-conjectures files (all but WaringUpstream) are Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: all modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`; the Apache-2.0 files are thereby modified), with the version
backports listed in the explanation; and the final theorem `solution`, which applies
`WaringGapSymmetryCore.source_symmetry_counterexample` (the platform's definitions are
definitionally the repository's).
-/

-- ===== from sc/lean/Conjectures/WaringGapSymmetryCore.lean =====
section
/-! Partial formalization of the exact Apéry reduction in the existing
Benfield–Lippard stable Waring-gap symmetry result. The residue-bijection,
genus formulas, and identification of the stable gaps remain to be proved. -/
namespace WaringGapSymmetryCore

def prefixSum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixSum w k + w k

theorem prefixSum_succ (w : Nat → Nat) (k : Nat) :
    prefixSum w (k+1) = prefixSum w k + w k := rfl

theorem reflect_sum_ge (w v : Nat → Nat) (F k : Nat)
    (hk : k ≤ F+1)
    (h : ∀ i, i ≤ F → v i ≤ w i + w (F-i)) :
    prefixSum v k + prefixSum w (F+1-k) ≤
      prefixSum w k + prefixSum w (F+1) := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    have hk' : k ≤ F+1 := by omega
    have hi := ih hk'
    have hp := h k (by omega)
    have he : F+1-k = (F-k)+1 := by omega
    rw [he, prefixSum_succ w (F-k)] at hi
    have he' : F+1-(k+1) = F-k := by omega
    rw [he', prefixSum_succ v k, prefixSum_succ w k]
    omega

theorem prefixSum_const (k : Nat) :
    prefixSum (fun _ => 1) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixSum_succ, ih]

theorem prefixSum_one_extra (t k : Nat) :
    prefixSum (fun i => if i=t then 2 else 1) k =
      k + (if t< k then 1 else 0) := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [prefixSum_succ, ih]
    by_cases h : k=t
    · simp [h]
    · by_cases h1 : t< k
      · have h2 : t< k+1 := by omega
        simp [h,h1,h2]
      · have h2 : ¬ t< k+1 := by omega
        simp [h,h1,h2]

def gapBit (s : Nat → Bool) (i : Nat) : Nat :=
  if s i then 0 else 1

theorem reflected_pair_has_gap (s : Nat → Bool) (F i : Nat)
    (hi : i≤ F) (hF : s F=false)
    (hadd : ∀ i j, s i=true → s j=true → s (i+j)=true) :
    1 ≤ gapBit s i + gapBit s (F-i) := by
  cases h : s i
  · simp [gapBit,h]
  · cases h' : s (F-i)
    · simp [gapBit,h,h']
    · have he : i+(F-i)=F := by omega
      have hn := hadd i (F-i) h h'
      rw [he,hF] at hn
      cases hn

theorem twice_genus_ge (s : Nat → Bool) (F : Nat)
    (hF : s F=false)
    (hadd : ∀ i j, s i=true → s j=true → s (i+j)=true) :
    F+1 ≤ 2*prefixSum (gapBit s) (F+1) := by
  have h := reflect_sum_ge (gapBit s) (fun _ => 1) F (F+1)
    (by omega) (fun i hi => reflected_pair_has_gap s F i hi hF hadd)
  rw [prefixSum_const] at h
  rw [Nat.sub_self] at h
  change F+1+0 ≤ prefixSum (gapBit s) (F+1) + prefixSum (gapBit s) (F+1) at h
  omega

theorem strict_defect_of_double_gap (s : Nat → Bool) (F t : Nat)
    (ht : t≤ F) (hF : s F=false)
    (hadd : ∀ i j, s i=true → s j=true → s (i+j)=true)
    (h1 : s t=false) (h2 : s (F-t)=false) :
    F+1 < 2*prefixSum (gapBit s) (F+1) := by
  have hh : ∀ i, i≤ F →
      (if i=t then 2 else 1) ≤ gapBit s i + gapBit s (F-i) := by
    intro i hi
    by_cases he : i=t
    · subst i
      simp [gapBit,h1,h2]
    · simp only [he, ite_false]
      exact reflected_pair_has_gap s F i hi hF hadd
  have h := reflect_sum_ge (gapBit s) (fun i => if i=t then 2 else 1)
    F (F+1) (by omega) hh
  rw [prefixSum_one_extra] at h
  have ht' : t< F+1 := by omega
  simp only [ht', ite_true, Nat.sub_self] at h
  change (F+1+1)+0 ≤ prefixSum (gapBit s) (F+1) + prefixSum (gapBit s) (F+1) at h
  omega

structure ReductionData where
  x : Nat
  y : Nat
  z : Nat
  L : Nat
  U : Nat
  V : Nat
  H : Nat
  k1 : Nat
  k2 : Nat
  x_pos : 0< x
  k1_pos : 0< k1
  k2_pos : 0< k2
  LV : V< L
  HU : U< H
  relation1 : L*y=U*z+x*k1
  relation2 : H*z=V*y+x*k2

def weight (d : ReductionData) (i j : Nat) := i*d.y+j*d.z

def Reduced (d : ReductionData) (i j : Nat) : Prop :=
  i< d.L ∧ j< d.H ∧ (i< d.L-d.V ∨ j< d.H-d.U)

theorem mul_split (i j y : Nat) (h : j≤ i) :
    i*y=(i-j)*y+j*y := by
  rw [← Nat.add_mul]
  have he : i-j+j=i := by omega
  rw [he]

theorem corner_relation (d : ReductionData) :
    (d.L-d.V)*d.y+(d.H-d.U)*d.z=d.x*(d.k1+d.k2) := by
  have h1 := mul_split d.L d.V d.y (Nat.le_of_lt d.LV)
  have h2 := mul_split d.H d.U d.z (Nat.le_of_lt d.HU)
  have h3 := d.relation1
  have h4 := d.relation2
  rw [Nat.mul_add]
  omega

theorem reduce_step (d : ReductionData) (i j : Nat) (h : ¬ Reduced d i j) :
    ∃ u v m, 0< m ∧ weight d i j=weight d u v+d.x*m := by
  by_cases hi : d.L≤ i
  · refine ⟨i-d.L,j+d.U,d.k1,d.k1_pos,?_⟩
    have h1 := mul_split i d.L d.y hi
    have h2 := d.relation1
    unfold weight
    rw [Nat.add_mul]
    omega
  · by_cases hj : d.H≤ j
    · refine ⟨i+d.V,j-d.H,d.k2,d.k2_pos,?_⟩
      have h1 := mul_split j d.H d.z hj
      have h2 := d.relation2
      unfold weight
      rw [Nat.add_mul]
      omega
    · have hcorner : d.L-d.V≤ i ∧ d.H-d.U≤ j := by
        by_cases h' : i< d.L-d.V
        · exfalso
          apply h
          exact ⟨by omega,by omega,Or.inl h'⟩
        · by_cases h'' : j< d.H-d.U
          · exfalso
            apply h
            exact ⟨by omega,by omega,Or.inr h''⟩
          · omega
      refine ⟨i-(d.L-d.V),j-(d.H-d.U),d.k1+d.k2,by have := d.k1_pos; omega,?_⟩
      have h1 := mul_split i (d.L-d.V) d.y hcorner.1
      have h2 := mul_split j (d.H-d.U) d.z hcorner.2
      have h3 := corner_relation d
      unfold weight
      omega

theorem reduce (d : ReductionData) (i j : Nat) :
    ∃ u v m, Reduced d u v ∧ weight d i j=weight d u v+d.x*m := by
  have aux : ∀ n : Nat, ∀ a b, weight d a b=n →
      ∃ u v m, Reduced d u v ∧ weight d a b=weight d u v+d.x*m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hw
      by_cases hr : Reduced d a b
      · exact ⟨a,b,0,hr,by simp⟩
      · obtain ⟨u,v,m,hm,he⟩ := reduce_step d a b hr
        have hp : 0< d.x*m := Nat.mul_pos d.x_pos hm
        have hlt : weight d u v< n := by omega
        obtain ⟨u',v',m',hr',he'⟩ := ih (weight d u v) hlt u v rfl
        refine ⟨u',v',m'+m,hr',?_⟩
        rw [Nat.mul_add]
        omega
  exact aux (weight d i j) i j rfl

def corner1 (d : ReductionData) := (d.L-1)*d.y+(d.H-d.U-1)*d.z
def corner2 (d : ReductionData) := (d.L-d.V-1)*d.y+(d.H-1)*d.z
def maxWeight (d : ReductionData) := max (corner1 d) (corner2 d)

theorem reduced_weight_le (d : ReductionData) (i j : Nat)
    (h : Reduced d i j) : weight d i j ≤ maxWeight d := by
  obtain ⟨hi,hj,hc⟩ := h
  cases hc with
  | inl h' =>
    have h1 := Nat.mul_le_mul_right d.y (show i≤ d.L-d.V-1 by omega)
    have h2 := Nat.mul_le_mul_right d.z (show j≤ d.H-1 by omega)
    have h3 : weight d i j≤ corner2 d := by
      unfold weight corner2
      omega
    exact Nat.le_trans h3 (Nat.le_max_right _ _)
  | inr h' =>
    have h1 := Nat.mul_le_mul_right d.y (show i≤ d.L-1 by omega)
    have h2 := Nat.mul_le_mul_right d.z (show j≤ d.H-d.U-1 by omega)
    have h3 : weight d i j≤ corner1 d := by
      unfold weight corner1
      omega
    exact Nat.le_trans h3 (Nat.le_max_left _ _)

theorem corners_reduced (d : ReductionData) :
    Reduced d (d.L-1) (d.H-d.U-1) ∧
    Reduced d (d.L-d.V-1) (d.H-1) := by
  have hl := d.LV
  have hh := d.HU
  unfold Reduced
  constructor
  · exact ⟨by omega,by omega,Or.inr (by omega)⟩
  · exact ⟨by omega,by omega,Or.inl (by omega)⟩

theorem bounded_reduction (d : ReductionData) (i j : Nat) :
    ∃ u v m, Reduced d u v ∧ weight d u v≤ maxWeight d ∧
      weight d i j=weight d u v+d.x*m := by
  obtain ⟨u,v,m,hr,he⟩ := reduce d i j
  exact ⟨u,v,m,hr,reduced_weight_le d u v hr,he⟩

def data64 : ReductionData where
  x := (2^64-1)/17
  y := (3^64-1)/17
  z := (5^64-1)/17
  L := 18766804522483320
  U := 55
  V := 743739614142711
  H := 60
  k1 := 1876955259190588010127036672
  k2 := 1624801557131671352222750464
  x_pos := by decide
  k1_pos := by decide
  k2_pos := by decide
  LV := by decide
  HU := by decide
  relation1 := by decide
  relation2 := by decide

theorem shape_count64 :
    data64.L*data64.H-data64.U*data64.V=data64.x := by decide

theorem truncation_arithmetic64 :
    let a := 2^64-1
    let b := 3^64-1
    let c := 5^64-1
    let D := 17^64-1
    let B := (a/85-1)*b+4*c
    Nat.gcd a b=85 ∧ Nat.gcd (Nat.gcd a b) c=17 ∧
      Nat.gcd 17 D=1 ∧ B<7^64-1 ∧ B+16*D<19^64-1 ∧ B<17*D := by decide

theorem numeric_defect64 :
    let W := maxWeight data64
    let A := data64.y*(data64.H*data64.L*(data64.L-1)-data64.U*data64.V*(2*data64.L-data64.V-1))/2 +
      data64.z*(data64.L*data64.H*(data64.H-1)-data64.V*data64.U*(2*data64.H-data64.U-1))/2
    let G := (A-data64.x*(data64.x-1)/2)/data64.x
    let F := W-data64.x
    2*G=F+1+6979829901167700205396291754551820692488960 ∧ 0<6979829901167700205396291754551820692488960 := by decide

def data128 : ReductionData where
  x := (2^128-1)/17
  y := (3^128-1)/17
  z := (5^128-1)/17
  L := 946318631155207323529554626079834
  U := 13945
  V := 364271084930610618508382933752617
  H := 26520
  k1 := 20745136499414189856135614816293061092178774050327194112
  k2 := 10281767609485541167108988157825722915151258513177098752
  x_pos := by decide
  k1_pos := by decide
  k2_pos := by decide
  LV := by decide
  HU := by decide
  relation1 := by decide
  relation2 := by decide

theorem shape_count128 :
    data128.L*data128.H-data128.U*data128.V=data128.x := by decide

theorem truncation_arithmetic128 :
    let a := 2^128-1
    let b := 3^128-1
    let c := 5^128-1
    let D := 17^128-1
    let B := (a/85-1)*b+4*c
    Nat.gcd a b=85 ∧ Nat.gcd (Nat.gcd a b) c=17 ∧
      Nat.gcd 17 D=1 ∧ B<7^128-1 ∧ B+16*D<19^128-1 ∧ B<17*D := by decide

theorem numeric_defect128 :
    let W := maxWeight data128
    let A := data128.y*(data128.H*data128.L*(data128.L-1)-data128.U*data128.V*(2*data128.L-data128.V-1))/2 +
      data128.z*(data128.L*data128.H*(data128.H-1)-data128.V*data128.U*(2*data128.H-data128.U-1))/2
    let G := (A-data128.x*(data128.x-1)/2)/data128.x
    let F := W-data128.x
    2*G=F+1+83453540242898960781830249238740566391992592992955918666946398675767492529298241537816250880 ∧ 0<83453540242898960781830249238740566391992592992955918666946398675767492529298241537816250880 := by decide

end WaringGapSymmetryCore
end

-- ===== from sc/lean/Conjectures/WaringGapSymmetryBridge.lean =====
section
namespace WaringGapSymmetryCore

def ThreeGen (d : ReductionData) (n : Nat) : Prop :=
  ∃ i j k, n=weight d i j+d.x*k

theorem three_zero (d : ReductionData) : ThreeGen d 0 :=
  ⟨0,0,0,by simp [weight]⟩

theorem three_add (d : ReductionData) {a b : Nat}
    (ha : ThreeGen d a) (hb : ThreeGen d b) : ThreeGen d (a+b) := by
  obtain ⟨i,j,k,h1⟩ := ha
  obtain ⟨u,v,m,h2⟩ := hb
  refine ⟨i+u,j+v,k+m,?_⟩
  simp only [weight,Nat.add_mul,Nat.mul_add] at *
  omega

theorem three_mul (d : ReductionData) {a : Nat} (ha : ThreeGen d a)
    (k : Nat) : ThreeGen d (k*a) := by
  induction k with
  | zero => simpa using three_zero d
  | succ k ih =>
    rw [Nat.succ_mul]
    exact three_add d ih ha

theorem three_reduced (d : ReductionData) {n : Nat} (hn : ThreeGen d n) :
    ∃ i j k, Reduced d i j ∧ n=weight d i j+d.x*k := by
  obtain ⟨i,j,k,he⟩ := hn
  obtain ⟨u,v,m,hr,hw⟩ := reduce d i j
  refine ⟨u,v,m+k,hr,?_⟩
  rw [Nat.mul_add]
  omega

theorem mod_add_multiple (n x k : Nat) : (n+x*k)%x=n%x := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp

theorem mod_scale (x a b c : Nat) (h : a%x=b%x) :
    (a*c)%x=(b*c)%x := by
  rw [Nat.mul_mod a c x, Nat.mul_mod b c x, h]

theorem coordinate_mod (x y z P Q h : Nat)
    (hy : (h*y)%x=P%x) (hz : (h*z)%x=Q%x)
    (i j u v : Nat) (he : (i*y+j*z)%x=(u*y+v*z)%x) :
    (P*i+Q*j)%x=(P*u+Q*v)%x := by
  have aux (a b : Nat) :
      (h*(a*y+b*z))%x=(P*a+Q*b)%x := by
    calc
      (h*(a*y+b*z))%x = ((h*y)*a+(h*z)*b)%x := by
        rw [Nat.mul_add]
        simp only [Nat.mul_left_comm,Nat.mul_comm]
      _ = (((h*y)*a)%x+((h*z)*b)%x)%x := Nat.add_mod _ _ _
      _ = ((P*a)%x+(Q*b)%x)%x := by
        rw [mod_scale x (h*y) P a hy, mod_scale x (h*z) Q b hz]
      _ = (P*a+Q*b)%x := (Nat.add_mod _ _ _).symm
  rw [← aux i j, ← aux u v]
  rw [Nat.mul_comm h (i*y+j*z), Nat.mul_comm h (u*y+v*z)]
  exact mod_scale x _ _ h he

theorem residue_trichotomy (a b x : Nat) (ha : a< x+x) (hb : b< x+x)
    (he : a%x=b%x) : a=b ∨ a=b+x ∨ b=a+x := by
  by_cases h1 : a< x
  · rw [Nat.mod_eq_of_lt h1] at he
    by_cases h2 : b< x
    · rw [Nat.mod_eq_of_lt h2] at he
      exact Or.inl he
    · have hh : x≤ b := by omega
      rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (show b-x< x by omega)] at he
      omega
  · have hh : x≤ a := by omega
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (show a-x< x by omega)] at he
    by_cases h2 : b< x
    · rw [Nat.mod_eq_of_lt h2] at he
      omega
    · have hh' : x≤ b := by omega
      rw [Nat.mod_eq_sub_mod hh', Nat.mod_eq_of_lt (show b-x< x by omega)] at he
      omega

def CoversResidues (d : ReductionData) : Prop :=
  ∀ n : Nat, ∃ i j, weight d i j % d.x = n%d.x

def UniqueReduced (d : ReductionData) : Prop :=
  ∀ i j u v : Nat, Reduced d i j → Reduced d u v →
    weight d i j % d.x = weight d u v % d.x → i=u ∧ j=v

theorem cover_of_certificate (d : ReductionData) (a b k : Nat)
    (he : a*d.y+b*d.z=1+d.x*k) : CoversResidues d := by
  intro n
  refine ⟨n*a,n*b,?_⟩
  have h : weight d (n*a) (n*b)=n+d.x*(n*k) := by
    calc
      weight d (n*a) (n*b) = n*(a*d.y+b*d.z) := by
        unfold weight
        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      _ = n*(1+d.x*k) := by rw [he]
      _ = n+d.x*(n*k) := by
        rw [Nat.mul_add, Nat.mul_one]
        simp only [Nat.mul_comm,Nat.mul_left_comm]
  rw [h,mod_add_multiple]

theorem same_mod_ge_multiple (a b x : Nat) (_hx : 0< x)
    (he : a%x=b%x) (hab : a≤ b) : ∃ k, b=a+x*k := by
  have h1 := Nat.mod_add_div a x
  have h2 := Nat.mod_add_div b x
  have hq : a/x≤ b/x := Nat.div_le_div_right hab
  have h3 := mul_split (b/x) (a/x) x hq
  rw [Nat.mul_comm (b/x) x, Nat.mul_comm (b/x-a/x) x,
      Nat.mul_comm (a/x) x] at h3
  exact ⟨b/x-a/x,by omega⟩

theorem above_bound (d : ReductionData) (cover : CoversResidues d)
    (n : Nat) (hn : maxWeight d-d.x< n) : ThreeGen d n := by
  obtain ⟨i,j,hi⟩ := cover n
  obtain ⟨u,v,m,hr,hw,he⟩ := bounded_reduction d i j
  rw [he,mod_add_multiple] at hi
  have hle : weight d u v≤ n := by
    by_cases h : weight d u v≤ n
    · exact h
    · obtain ⟨k,hk⟩ := same_mod_ge_multiple n (weight d u v) d.x
        d.x_pos hi.symm (by omega)
      have hk' : 0< k := by
        by_cases hz : k=0
        · rw [hz,Nat.mul_zero,Nat.add_zero] at hk
          omega
        · omega
      have hmul := Nat.mul_le_mul_left d.x (show 1≤ k by omega)
      rw [Nat.mul_one] at hmul
      omega
  obtain ⟨k,hk⟩ := same_mod_ge_multiple (weight d u v) n d.x d.x_pos hi hle
  exact ⟨u,v,k,hk⟩

theorem gap_below_reduced (d : ReductionData) (unique : UniqueReduced d)
    (i j : Nat) (hr : Reduced d i j) (hw : d.x≤ weight d i j) :
    ¬ ThreeGen d (weight d i j-d.x) := by
  intro h
  obtain ⟨u,v,k,hr',he⟩ := three_reduced d h
  have hmod : (weight d i j-d.x)%d.x=weight d i j%d.x := by
    have h : weight d i j=(weight d i j-d.x)+d.x*1 := by
      rw [Nat.mul_one]
      omega
    calc
      (weight d i j-d.x)%d.x =
          ((weight d i j-d.x)+d.x*1)%d.x := (mod_add_multiple _ _ _).symm
      _ = weight d i j%d.x := by rw [← h]
  have hh : weight d u v%d.x=weight d i j%d.x := by
    rw [he,mod_add_multiple] at hmod
    exact hmod
  obtain ⟨hu,hv⟩ := unique u v i j hr' hr hh
  subst u
  subst v
  have hp := d.x_pos
  omega

theorem pseudo_gap_add (d : ReductionData) (t n : Nat)
    (hx : ThreeGen d (t+d.x)) (hy : ThreeGen d (t+d.y))
    (hz : ThreeGen d (t+d.z)) (hn : ThreeGen d n) (hnpos : 0< n) :
    ThreeGen d (t+n) := by
  obtain ⟨i,j,k,he⟩ := hn
  by_cases hi : 0< i
  · have h : t+n=(t+d.y)+(weight d (i-1) j+d.x*k) := by
      have h' := mul_split i 1 d.y (by omega)
      rw [Nat.one_mul] at h'
      unfold weight at *
      omega
    rw [h]
    exact three_add d hy ⟨i-1,j,k,rfl⟩
  · by_cases hj : 0< j
    · have h : t+n=(t+d.z)+(weight d i (j-1)+d.x*k) := by
        have h' := mul_split j 1 d.z (by omega)
        rw [Nat.one_mul] at h'
        unfold weight at *
        omega
      rw [h]
      exact three_add d hz ⟨i,j-1,k,rfl⟩
    · have hk : 0< k := by
        by_cases hh : k=0
        · have hi' : i=0 := by omega
          have hj' : j=0 := by omega
          simp [hi',hj',hh,weight] at he
          omega
        · omega
      have h : t+n=(t+d.x)+(weight d i j+d.x*(k-1)) := by
        have h' := mul_split k 1 d.x (by omega)
        rw [Nat.one_mul,Nat.mul_comm k d.x,Nat.mul_comm (k-1) d.x] at h'
        omega
      rw [h]
      exact three_add d hx ⟨i,j,k-1,rfl⟩

end WaringGapSymmetryCore
end

-- ===== from sc/lean/Conjectures/WaringGapSymmetryInjective.lean =====
section
namespace WaringGapSymmetryCore

theorem coordinate_cancel (x L U V H i j u v al ar bl br : Nat)
    (hx : 0< x) (hdet : L*H=x+U*V)
    (ha : H*i+V*j+x*al=H*u+V*v+x*ar)
    (hb : U*i+L*j+x*bl=U*u+L*v+x*br) :
    i+L*al+V*br=u+L*ar+V*bl ∧
      j+H*bl+U*ar=v+H*br+U*al := by
  have h1 := congrArg (fun n : Nat => L*n) ha
  have h2 := congrArg (fun n : Nat => V*n) hb
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h1 h2
  rw [hdet] at h1
  simp only [Nat.add_mul] at h1
  rw [Nat.mul_comm V U,Nat.mul_comm V L] at h2
  have h3 : x*i+(L*x)*al+(V*x)*br=x*u+(L*x)*ar+(V*x)*bl := by omega
  have h4 : x*(i+L*al+V*br)=x*(u+L*ar+V*bl) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    rw [Nat.mul_comm x L,Nat.mul_comm x V]
    exact h3
  have h5 := congrArg (fun n : Nat => H*n) hb
  have h6 := congrArg (fun n : Nat => U*n) ha
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h5 h6
  rw [Nat.mul_comm H L,hdet] at h5
  simp only [Nat.add_mul] at h5
  rw [Nat.mul_comm H U] at h5
  have h7 : x*j+(H*x)*bl+(U*x)*ar=x*v+(H*x)*br+(U*x)*al := by omega
  have h8 : x*(j+H*bl+U*ar)=x*(v+H*br+U*al) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    rw [Nat.mul_comm x H,Nat.mul_comm x U]
    exact h7
  exact ⟨Nat.eq_of_mul_eq_mul_left hx h4,Nat.eq_of_mul_eq_mul_left hx h8⟩

theorem shifts_of_residue (a b x : Nat) (ha : a< x+x) (hb : b< x+x)
    (he : a%x=b%x) :
    ∃ l r, ((l=0 ∧ r=0) ∨ (l=0 ∧ r=1) ∨ (l=1 ∧ r=0)) ∧
      a+x*l=b+x*r := by
  rcases residue_trichotomy a b x ha hb he with h|h|h
  · exact ⟨0,0,Or.inl ⟨rfl,rfl⟩,by simpa using h⟩
  · exact ⟨0,1,Or.inr (Or.inl ⟨rfl,rfl⟩),by simpa using h⟩
  · exact ⟨1,0,Or.inr (Or.inr ⟨rfl,rfl⟩),by simpa using h.symm⟩

theorem unique_of_coordinate_certificate (d : ReductionData) (hA hB : Nat)
    (hdet : d.L*d.H=d.x+d.U*d.V)
    (boundA : d.H*d.L+d.V*d.H< d.x+d.x)
    (boundB : d.U*d.L+d.L*d.H< d.x+d.x)
    (ha1 : (hA*d.y)%d.x=d.H%d.x)
    (ha2 : (hA*d.z)%d.x=d.V%d.x)
    (hb1 : (hB*d.y)%d.x=d.U%d.x)
    (hb2 : (hB*d.z)%d.x=d.L%d.x) :
    UniqueReduced d := by
  intro i j u v hi hu he
  have hrA := coordinate_mod d.x d.y d.z d.H d.V hA ha1 ha2 i j u v he
  have hrB := coordinate_mod d.x d.y d.z d.U d.L hB hb1 hb2 i j u v he
  obtain ⟨hi1,hi2,hi3⟩ := hi
  obtain ⟨hu1,hu2,hu3⟩ := hu
  have hAi : d.H*i+d.V*j< d.x+d.x := by
    have h1 := Nat.mul_le_mul_left d.H (Nat.le_of_lt hi1)
    have h2 := Nat.mul_le_mul_left d.V (Nat.le_of_lt hi2)
    omega
  have hAu : d.H*u+d.V*v< d.x+d.x := by
    have h1 := Nat.mul_le_mul_left d.H (Nat.le_of_lt hu1)
    have h2 := Nat.mul_le_mul_left d.V (Nat.le_of_lt hu2)
    omega
  have hBi : d.U*i+d.L*j< d.x+d.x := by
    have h1 := Nat.mul_le_mul_left d.U (Nat.le_of_lt hi1)
    have h2 := Nat.mul_le_mul_left d.L (Nat.le_of_lt hi2)
    omega
  have hBu : d.U*u+d.L*v< d.x+d.x := by
    have h1 := Nat.mul_le_mul_left d.U (Nat.le_of_lt hu1)
    have h2 := Nat.mul_le_mul_left d.L (Nat.le_of_lt hu2)
    omega
  obtain ⟨al,ar,ha,hea⟩ := shifts_of_residue _ _ _ hAi hAu hrA
  obtain ⟨bl,br,hb,heb⟩ := shifts_of_residue _ _ _ hBi hBu hrB
  obtain ⟨h1,h2⟩ := coordinate_cancel d.x d.L d.U d.V d.H i j u v al ar bl br
    d.x_pos hdet hea heb
  have hLV := d.LV
  have hHU := d.HU
  clear he hrA hrB ha1 ha2 hb1 hb2 hea heb hAi hAu hBi hBu boundA boundB hdet
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at h1 h2 <;> omega

end WaringGapSymmetryCore
end

-- ===== from sc/lean/Conjectures/WaringGapSymmetryResidues.lean =====
section
namespace WaringGapSymmetryCore

theorem cover64 : CoversResidues data64 :=
  cover_of_certificate data64 605637028844486560 192541681802850798 5658291481426951400103288081989910395817489 (by decide)

theorem unique64 : UniqueReduced data64 :=
  unique_of_coordinate_certificate data64 406837268550925863 969740588752481260
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cover128 : CoversResidues data128 :=
  cover_of_certificate data128 673412091720402879668151559679273665 19634276914226491121056059135758415293 16956492488865960669554705388023488272231619306776691461787121451176554357669093407277073 (by decide)

theorem unique128 : UniqueReduced data128 :=
  unique_of_coordinate_certificate data128 7382481681128296803757218506390950806
    10733766628171766154518719926100529182
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end WaringGapSymmetryCore
end

-- ===== from sc/lean/Conjectures/WaringGapSymmetryLift.lean =====
section
namespace WaringGapSymmetryCore

structure DoubleGapWitness (S : Nat → Prop) where
  F : Nat
  t : Nat
  above : ∀ n, F< n → S n
  F_gap : ¬ S F
  t_lt : t< F
  t_gap : ¬ S t
  other_gap : ¬ S (F-t)

def FourGen (d : ReductionData) (D n : Nat) : Prop :=
  ∃ l t, ThreeGen d t ∧ n=l*D+17*t

theorem four_zero (d : ReductionData) (D : Nat) : FourGen d D 0 :=
  ⟨0,0,three_zero d,by simp⟩

theorem four_add (d : ReductionData) (D : Nat) {a b : Nat}
    (ha : FourGen d D a) (hb : FourGen d D b) : FourGen d D (a+b) := by
  obtain ⟨i,t,ht,ha⟩ := ha
  obtain ⟨j,u,hu,hb⟩ := hb
  refine ⟨i+j,t+u,three_add d ht hu,?_⟩
  rw [Nat.add_mul,Nat.mul_add]
  omega

theorem four_scaled (d : ReductionData) (D t : Nat)
    (ht : ThreeGen d t) : FourGen d D (17*t) :=
  ⟨0,t,ht,by simp⟩

theorem four_D (d : ReductionData) (D : Nat) : FourGen d D D :=
  ⟨1,0,three_zero d,by simp⟩

theorem four_normalize (d : ReductionData) (D : Nat) (hD : ThreeGen d D)
    {n : Nat} (hn : FourGen d D n) :
    ∃ j, j<17 ∧ ∃ t, ThreeGen d t ∧ n=j*D+17*t := by
  obtain ⟨l,t,ht,he⟩ := hn
  refine ⟨l%17,Nat.mod_lt _ (by decide),t+(l/17)*D,three_add d ht (three_mul d hD _),?_⟩
  have h : l*D=(l%17)*D+17*((l/17)*D) := by
    calc
      l*D=(l%17+17*(l/17))*D := by rw [Nat.mod_add_div]
      _ = _ := by rw [Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_add]
  omega

theorem residue17 (D j : Nat) (hD : D%17=16) (hj : j<17) :
    (j*D)%17=(17-j)%17 := by
  rw [Nat.mul_mod j D 17,hD,Nat.mod_eq_of_lt hj]
  omega

theorem residue17_unique (D j k : Nat) (hD : D%17=16)
    (hj : j<17) (hk : k<17) (he : (j*D)%17=(k*D)%17) : j=k := by
  rw [residue17 D j hD hj,residue17 D k hD hk] at he
  omega

theorem four_gap (d : ReductionData) (D j t : Nat) (hD : ThreeGen d D)
    (hDm : D%17=16) (hj : j<17) (ht : ¬ ThreeGen d t) :
    ¬ FourGen d D (j*D+17*t) := by
  intro hm
  obtain ⟨k,hk,u,hu,he⟩ := four_normalize d D hD hm
  have hmod := congrArg (fun n : Nat => n%17) he
  simp only [mod_add_multiple] at hmod
  have hjk := residue17_unique D j k hDm hj hk hmod
  subst k
  have he' : t=u := by omega
  subst u
  exact ht hu

theorem four_above (d : ReductionData) (D F n : Nat)
    (hDm : D%17=16) (hT : ∀ t, F< t → ThreeGen d t)
    (hn : 16*D+17*F< n) : FourGen d D n := by
  let j := (17-n%17)%17
  have hj : j<17 := Nat.mod_lt _ (by decide)
  have hr : (j*D)%17=n%17 := by
    rw [residue17 D j hDm hj]
    dsimp [j]
    have h := Nat.mod_lt n (by decide : 0<17)
    omega
  have hle : j*D≤16*D := Nat.mul_le_mul_right D (by omega)
  obtain ⟨t,he⟩ := same_mod_ge_multiple (j*D) n 17 (by decide) hr (by omega)
  exact ⟨j,t,hT t (by omega),he⟩

def lift_double_gap (d : ReductionData) (D : Nat)
    (w : DoubleGapWitness (ThreeGen d)) (hD : ThreeGen d D)
    (hDm : D%17=16) : DoubleGapWitness (FourGen d D) where
  F := 16*D+17*w.F
  t := 16*D+17*w.t
  above := fun n hn => four_above d D w.F n hDm w.above hn
  F_gap := four_gap d D 16 w.F hD hDm (by decide) w.F_gap
  t_lt := by have := w.t_lt; omega
  t_gap := four_gap d D 16 w.t hD hDm (by decide) w.t_gap
  other_gap := by
    have he : (16*D+17*w.F)-(16*D+17*w.t)=0*D+17*(w.F-w.t) := by
      have := w.t_lt
      simp only [Nat.zero_mul,Nat.zero_add]
      omega
    rw [he]
    exact four_gap d D 0 (w.F-w.t) hD hDm (by decide) w.other_gap

def F64 : Nat := maxWeight data64-data64.x
def t64 : Nat := corner1 data64-data64.x
def D64 : Nat := 17^64-1

theorem F_gap64 : ¬ ThreeGen data64 F64 := by
  have hr : Reduced data64 18023064908340608 59 := (corners_reduced data64).2
  have hg := gap_below_reduced data64 unique64 18023064908340608 59 hr (by decide)
  have he : F64=weight data64 18023064908340608 59-data64.x := by decide
  rw [he]
  exact hg

theorem t_gap64 : ¬ ThreeGen data64 t64 := by
  have hr : Reduced data64 18766804522483319 4 := (corners_reduced data64).1
  have hg := gap_below_reduced data64 unique64 18766804522483319 4 hr (by decide)
  have he : t64=weight data64 18766804522483319 4-data64.x := by decide
  rw [he]
  exact hg

theorem other_gap64 : ¬ ThreeGen data64 (F64-t64) := by
  intro h
  have hx : ThreeGen data64 (t64+data64.x) := ⟨18766804522483319,4,0,by decide⟩
  have hy : ThreeGen data64 (t64+data64.y) := ⟨0,59,1876955259190588010127036671,by decide⟩
  have hz : ThreeGen data64 (t64+data64.z) := ⟨743739614142710,0,3501756816322259362349787135,by decide⟩
  have hh := pseudo_gap_add data64 t64 (F64-t64) hx hy hz h (by decide)
  rw [show t64+(F64-t64)=F64 by decide] at hh
  exact F_gap64 hh

def threeWitness64 : DoubleGapWitness (ThreeGen data64) where
  F := F64
  t := t64
  above := fun n hn => above_bound data64 cover64 n hn
  F_gap := F_gap64
  t_lt := by decide
  t_gap := t_gap64
  other_gap := other_gap64

def fourWitness64 : DoubleGapWitness (FourGen data64 D64) :=
  lift_double_gap data64 D64 threeWitness64
    (above_bound data64 cover64 D64 (by decide)) (by decide)

def F128 : Nat := maxWeight data128-data128.x
def t128 : Nat := corner2 data128-data128.x
def D128 : Nat := 17^128-1

theorem F_gap128 : ¬ ThreeGen data128 F128 := by
  have hr : Reduced data128 946318631155207323529554626079833 12574 := (corners_reduced data128).1
  have hg := gap_below_reduced data128 unique128 946318631155207323529554626079833 12574 hr (by decide)
  have he : F128=weight data128 946318631155207323529554626079833 12574-data128.x := by decide
  rw [he]
  exact hg

theorem t_gap128 : ¬ ThreeGen data128 t128 := by
  have hr : Reduced data128 582047546224596705021171692327216 26519 := (corners_reduced data128).2
  have hg := gap_below_reduced data128 unique128 582047546224596705021171692327216 26519 hr (by decide)
  have he : t128=weight data128 582047546224596705021171692327216 26519-data128.x := by decide
  rw [he]
  exact hg

theorem other_gap128 : ¬ ThreeGen data128 (F128-t128) := by
  intro h
  have hx : ThreeGen data128 (t128+data128.x) := ⟨582047546224596705021171692327216,26519,0,by decide⟩
  have hy : ThreeGen data128 (t128+data128.y) := ⟨0,13944,31026904108899731023244602974118784007330032563504292863,by decide⟩
  have hz : ThreeGen data128 (t128+data128.z) := ⟨946318631155207323529554626079833,0,10281767609485541167108988157825722915151258513177098751,by decide⟩
  have hh := pseudo_gap_add data128 t128 (F128-t128) hx hy hz h (by decide)
  rw [show t128+(F128-t128)=F128 by decide] at hh
  exact F_gap128 hh

def threeWitness128 : DoubleGapWitness (ThreeGen data128) where
  F := F128
  t := t128
  above := fun n hn => above_bound data128 cover128 n hn
  F_gap := F_gap128
  t_lt := by decide
  t_gap := t_gap128
  other_gap := other_gap128

def fourWitness128 : DoubleGapWitness (FourGen data128 D128) :=
  lift_double_gap data128 D128 threeWitness128
    (above_bound data128 cover128 D128 (by decide)) (by decide)

end WaringGapSymmetryCore
end

-- ===== from sc/lean/Conjectures/WaringGapSymmetryMonoid.lean =====
section
namespace WaringGapSymmetryCore

/-- The additive submonoid generated by all positive-power offsets m^e-1.
The generator for m=1 is zero, so allowing it does not change the monoid. -/
inductive Generated (e : Nat) : Nat → Prop
  | zero : Generated e 0
  | step {n m : Nat} : Generated e n → 0< m → Generated e (n+(m^e-1))

theorem generated_add (e : Nat) {a b : Nat}
    (ha : Generated e a) (hb : Generated e b) : Generated e (a+b) := by
  induction hb with
  | zero => simpa using ha
  | step hn hm ih =>
    rw [← Nat.add_assoc]
    exact Generated.step ih hm

theorem generated_mul (e : Nat) {a : Nat} (ha : Generated e a)
    (k : Nat) : Generated e (k*a) := by
  induction k with
  | zero => simpa using Generated.zero (e:=e)
  | succ k ih =>
    rw [Nat.succ_mul]
    exact generated_add e ih ha

theorem generated_generator (e m : Nat) (hm : 0< m) :
    Generated e (m^e-1) := by
  have h := Generated.step (e:=e) (m:=m) Generated.zero hm
  simpa using h

theorem generated_iff_four (e : Nat) (d : ReductionData) (D : Nat)
    (hx : 17*d.x=2^e-1) (hy : 17*d.y=3^e-1)
    (hz : 17*d.z=5^e-1) (hD : D=17^e-1)
    (hgen : ∀ m, 0< m → FourGen d D (m^e-1)) (n : Nat) :
    Generated e n ↔ FourGen d D n := by
  constructor
  · intro h
    induction h with
    | zero => exact four_zero d D
    | step hn hm ih =>
      exact four_add d D ih (hgen _ hm)
  · intro h
    obtain ⟨l,t,⟨i,j,k,ht⟩,he⟩ := h
    have hgD : Generated e D := by
      rw [hD]
      exact generated_generator e 17 (by decide)
    have hgx : Generated e (17*d.x) := by
      rw [hx]
      exact generated_generator e 2 (by decide)
    have hgy : Generated e (17*d.y) := by
      rw [hy]
      exact generated_generator e 3 (by decide)
    have hgz : Generated e (17*d.z) := by
      rw [hz]
      exact generated_generator e 5 (by decide)
    have hn : n=l*D+(i*(17*d.y)+j*(17*d.z)+k*(17*d.x)) := by
      rw [he,ht]
      unfold weight
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm 17 i d.y,
        Nat.mul_left_comm 17 j d.z,Nat.mul_comm d.x k,Nat.mul_left_comm 17 k d.x]
    rw [hn]
    exact generated_add e (generated_mul e hgD l)
      (generated_add e (generated_add e (generated_mul e hgy i)
        (generated_mul e hgz j)) (generated_mul e hgx k))

theorem all_generators64 (m : Nat) (hm : 0< m) :
    FourGen data64 D64 (m^64-1) := by
  by_cases hbig : 19≤ m
  · have hp : 19^64≤ m^64 := Nat.pow_le_pow_left hbig 64
    have hc : fourWitness64.F<19^64-1 := by decide
    exact fourWitness64.above _ (Nat.lt_of_lt_of_le hc (Nat.sub_le_sub_right hp 1))
  · have hs : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact four_zero data64 D64
    · exact ⟨0,(2^64-1)/17,⟨0,0,1,by decide⟩,by decide⟩
    · exact ⟨0,(3^64-1)/17,⟨1,0,0,by decide⟩,by decide⟩
    · exact ⟨0,(4^64-1)/17,⟨0,0,18446744073709551617,by decide⟩,by decide⟩
    · exact ⟨0,(5^64-1)/17,⟨0,1,0,by decide⟩,by decide⟩
    · exact ⟨0,(6^64-1)/17,⟨18446744073709551616,0,1,by decide⟩,by decide⟩
    · exact ⟨0,(7^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(8^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(9^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(10^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(11^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(12^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(13^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(14^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(15^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact ⟨0,(16^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩
    · exact four_D data64 D64
    · exact ⟨0,(18^64-1)/17,above_bound data64 cover64 _ (by decide),by decide⟩

theorem exact_monoid64 (n : Nat) :
    Generated 64 n ↔ FourGen data64 D64 n :=
  generated_iff_four 64 data64 D64
    (by decide) (by decide) (by decide) rfl all_generators64 n

theorem all_generators128 (m : Nat) (hm : 0< m) :
    FourGen data128 D128 (m^128-1) := by
  by_cases hbig : 19≤ m
  · have hp : 19^128≤ m^128 := Nat.pow_le_pow_left hbig 128
    have hc : fourWitness128.F<19^128-1 := by decide
    exact fourWitness128.above _ (Nat.lt_of_lt_of_le hc (Nat.sub_le_sub_right hp 1))
  · have hs : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact four_zero data128 D128
    · exact ⟨0,(2^128-1)/17,⟨0,0,1,by decide⟩,by decide⟩
    · exact ⟨0,(3^128-1)/17,⟨1,0,0,by decide⟩,by decide⟩
    · exact ⟨0,(4^128-1)/17,⟨0,0,340282366920938463463374607431768211457,by decide⟩,by decide⟩
    · exact ⟨0,(5^128-1)/17,⟨0,1,0,by decide⟩,by decide⟩
    · exact ⟨0,(6^128-1)/17,⟨340282366920938463463374607431768211456,0,1,by decide⟩,by decide⟩
    · exact ⟨0,(7^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(8^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(9^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(10^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(11^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(12^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(13^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(14^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(15^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact ⟨0,(16^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩
    · exact four_D data128 D128
    · exact ⟨0,(18^128-1)/17,above_bound data128 cover128 _ (by decide),by decide⟩

theorem exact_monoid128 (n : Nat) :
    Generated 128 n ↔ FourGen data128 D128 n :=
  generated_iff_four 128 data128 D128
    (by decide) (by decide) (by decide) rfl all_generators128 n

def transfer_double_gap (S T : Nat → Prop) (he : ∀ n, S n ↔ T n)
    (w : DoubleGapWitness T) : DoubleGapWitness S where
  F := w.F
  t := w.t
  above := fun n hn => (he n).mpr (w.above n hn)
  F_gap := fun h => w.F_gap ((he w.F).mp h)
  t_lt := w.t_lt
  t_gap := fun h => w.t_gap ((he w.t).mp h)
  other_gap := fun h => w.other_gap ((he (w.F-w.t)).mp h)

def generatedWitness64 : DoubleGapWitness (Generated 64) :=
  transfer_double_gap _ _ exact_monoid64 fourWitness64

def generatedWitness128 : DoubleGapWitness (Generated 128) :=
  transfer_double_gap _ _ exact_monoid128 fourWitness128

end WaringGapSymmetryCore
end

-- ===== from sc/lean/Conjectures/WaringGapSymmetry.lean =====
section
/-! Exact eventual positive-power representation statement corresponding to
Benfield–Lippard, arXiv:2404.08193v2, §10.1, Conjecture 10.1, and the
intended finite-domain reflection version of 10.2. The proof follows the
existing repository result and its alternative Apéry certificate. Both
power-of-two counterexamples are proved for the full infinite offset set,
not a finite cutoff or an assumed semigroup. -/

namespace WaringGapSymmetryCore

/-- A sum of exactly j positive e-th powers is j+n. -/
def Represents (e j n : Nat) : Prop :=
  ∃ l : List Nat, l.length=j ∧ (∀ m ∈ l, 0< m) ∧
    (l.map (fun m => m^e)).sum=j+n

theorem offsets_sum (e : Nat) (l : List Nat) (hp : ∀ m ∈ l, 0< m) :
    (l.map (fun m => m^e)).sum=l.length+(l.map (fun m => m^e-1)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hp a (by simp)
    have hl : ∀ m ∈ l, 0< m := fun m hm => hp m (List.mem_cons_of_mem _ hm)
    have hpow : 0< a^e := Nat.pow_pos ha
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [ih hl]
    omega

theorem generated_of_offsets (e : Nat) (l : List Nat) (hp : ∀ m ∈ l, 0< m) :
    Generated e (l.map (fun m => m^e-1)).sum := by
  induction l with
  | nil => exact Generated.zero
  | cons a l ih =>
    have ha := hp a (by simp)
    have hl : ∀ m ∈ l, 0< m := fun m hm => hp m (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.add_comm]
    exact Generated.step (ih hl) ha

theorem offsets_of_generated (e n : Nat) (h : Generated e n) :
    ∃ l : List Nat, (∀ m ∈ l, 0< m) ∧ n=(l.map (fun m => m^e-1)).sum := by
  induction h with
  | zero => exact ⟨[],by simp,rfl⟩
  | @step n m hn hm ih =>
    obtain ⟨l,hp,he⟩ := ih
    refine ⟨m::l,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with h|h
      · rw [h]
        exact hm
      · exact hp a h
    · simp only [List.map_cons,List.sum_cons]
      omega

theorem generated_of_rep (e j n : Nat) (h : Represents e j n) :
    Generated e n := by
  obtain ⟨l,hlen,hp,hsum⟩ := h
  have he := offsets_sum e l hp
  have hn : n=(l.map (fun m => m^e-1)).sum := by omega
  rw [hn]
  exact generated_of_offsets e l hp

theorem rep_of_generated (e n : Nat) (h : Generated e n) :
    ∃ j, Represents e j n := by
  obtain ⟨l,hp,he⟩ := offsets_of_generated e n h
  refine ⟨l.length,l,rfl,hp,?_⟩
  have hs := offsets_sum e l hp
  omega

theorem rep_succ (e j n : Nat) (h : Represents e j n) :
    Represents e (j+1) n := by
  obtain ⟨l,hlen,hp,hsum⟩ := h
  refine ⟨1::l,?_,?_,?_⟩
  · simp [hlen]
  · intro a ha
    rcases List.mem_cons.mp ha with h|h
    · omega
    · exact hp a h
  · simp only [List.map_cons,List.sum_cons,Nat.one_pow]
    omega

theorem rep_pad (e j n : Nat) (h : Represents e j n) (k : Nat) :
    Represents e (j+k) n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.add_succ]
    exact rep_succ e (j+k) n ih

/-- A positive offset that is an exception for all sufficiently large
numbers of summands. This uses eventual nonrepresentability, not a
finite tested interval. -/
def StableException (e n : Nat) : Prop :=
  0< n ∧ ∃ J, ∀ j, J≤ j → ¬ Represents e j n

theorem stable_iff (e n : Nat) :
    StableException e n ↔ ¬ Generated e n := by
  constructor
  · intro h hg
    obtain ⟨_,J,hJ⟩ := h
    obtain ⟨j,hj⟩ := rep_of_generated e n hg
    exact hJ (j+J) (by omega) (rep_pad e j n hj J)
  · intro h
    have hn : 0< n := by
      by_cases hz : n=0
      · subst n
        exact False.elim (h Generated.zero)
      · omega
    exact ⟨hn,0,fun j _ hr => h (generated_of_rep e j n hr)⟩

def IsLargestStableException (e F : Nat) : Prop :=
  StableException e F ∧ ∀ n, StableException e n → n≤ F

noncomputable def memberBit (e n : Nat) : Bool :=
  @decide (Generated e n) (Classical.propDecidable _)

theorem memberBit_true (e n : Nat) :
    memberBit e n=true ↔ Generated e n := by
  simp [memberBit]

theorem memberBit_false (e n : Nat) :
    memberBit e n=false ↔ ¬ Generated e n := by
  simp [memberBit]

theorem gap_bit_correct (e n : Nat) :
    gapBit (memberBit e) n=1 ↔ StableException e n := by
  rw [stable_iff]
  cases h : memberBit e n
  · have hh := (memberBit_false e n).mp h
    simp [gapBit,h,hh]
  · have hh := (memberBit_true e n).mp h
    simp [gapBit,h,hh]

/-- Count of the exceptions in [0,F]. The count is the cardinality of the
entire stable exception set whenever F is its largest member. -/
noncomputable def stableCount (e F : Nat) : Nat :=
  prefixSum (gapBit (memberBit e)) (F+1)

theorem stable_symmetry_defect (e : Nat) (w : DoubleGapWitness (Generated e)) :
    IsLargestStableException e w.F ∧ w.t< w.F ∧
      StableException e w.t ∧ StableException e (w.F-w.t) ∧
      w.F+1<2*stableCount e w.F := by
  have hf := (stable_iff e w.F).mpr w.F_gap
  have ht := (stable_iff e w.t).mpr w.t_gap
  have ho := (stable_iff e (w.F-w.t)).mpr w.other_gap
  have hl : ∀ n, StableException e n → n≤ w.F := by
    intro n hn
    by_cases hh : n≤ w.F
    · exact hh
    · exact False.elim ((stable_iff e n).mp hn (w.above n (by omega)))
  have hadd : ∀ i j, memberBit e i=true → memberBit e j=true →
      memberBit e (i+j)=true := by
    intro i j hi hj
    exact (memberBit_true e (i+j)).mpr (generated_add e
      ((memberBit_true e i).mp hi) ((memberBit_true e j).mp hj))
  have hdef := strict_defect_of_double_gap (memberBit e) w.F w.t
    (Nat.le_of_lt w.t_lt) ((memberBit_false e w.F).mpr w.F_gap) hadd
    ((memberBit_false e w.t).mpr w.t_gap)
    ((memberBit_false e (w.F-w.t)).mpr w.other_gap)
  exact ⟨⟨hf,hl⟩,w.t_lt,ht,ho,hdef⟩

/-- The two counterexamples documented in the repository: strict defect,
and explicit failure of the reflection property for the full exception set. -/
theorem benfield_lippard_64 :
    ∃ F t, IsLargestStableException 64 F ∧ t< F ∧
      StableException 64 t ∧ StableException 64 (F-t) ∧
      F+1<2*stableCount 64 F :=
  ⟨generatedWitness64.F,generatedWitness64.t,
    stable_symmetry_defect 64 generatedWitness64⟩

theorem benfield_lippard_128 :
    ∃ F t, IsLargestStableException 128 F ∧ t< F ∧
      StableException 128 t ∧ StableException 128 (F-t) ∧
      F+1<2*stableCount 128 F :=
  ⟨generatedWitness128.F,generatedWitness128.t,
    stable_symmetry_defect 128 generatedWitness128⟩

def Conjecture10_1 : Prop :=
  ∀ k F : Nat, 0< k → IsLargestStableException (2^k) F →
    F=2*stableCount (2^k) F-1

theorem not_conjecture10_1 : ¬ Conjecture10_1 := by
  intro h
  obtain ⟨F,t,hF,ht,h1,h2,hdef⟩ := benfield_lippard_64
  have hc := h 6 F (by decide) hF
  change F=2*stableCount 64 F-1 at hc
  omega

/-- The authors' intended finite-domain version of Conjecture 10.2. -/
def ReflectionConjecture : Prop :=
  ∀ k F n : Nat, 0< k → IsLargestStableException (2^k) F →
    n≤ F → (StableException (2^k) n ↔ ¬ StableException (2^k) (F-n))

theorem not_reflection_conjecture : ¬ ReflectionConjecture := by
  intro h
  obtain ⟨F,t,hF,ht,h1,h2,_⟩ := benfield_lippard_64
  exact (h 6 F t (by decide) hF (Nat.le_of_lt ht)).mp h1 h2


/-- The paper's uniform set-stabilization convention. Its stabilized set,
if given as a predicate, agrees with the pointwise eventual definition. -/
def Stabilizes (e : Nat) (B : Nat → Prop) : Prop :=
  ∃ J, ∀ j, J≤ j → ∀ n, B n ↔ (0< n ∧ ¬ Represents e j n)

theorem stabilized_matches (e : Nat) (B : Nat → Prop)
    (h : Stabilizes e B) (n : Nat) : B n ↔ StableException e n := by
  obtain ⟨J,hJ⟩ := h
  constructor
  · intro hn
    exact ⟨((hJ J (Nat.le_refl J) n).mp hn).1,J,
      fun j hj => ((hJ j hj n).mp hn).2⟩
  · intro hn
    obtain ⟨hn,K,hK⟩ := hn
    exact (hJ (J+K) (by omega) n).mpr ⟨hn,hK (J+K) (by omega)⟩

/-- The cofinite fixed-length conclusion of Benfield–Lippard Theorem 1.1
  implies uniform stabilization. A common padding bound handles all
  representable offsets below the cofinite threshold. -/
theorem uniformly_stabilizes_of_cofinite (e : Nat)
    (hcofinite : ∃ j N, ∀ n, N ≤ n → Represents e j n) :
    Stabilizes e (StableException e) := by
  have padTo {j n J : Nat} (h : Represents e j n) (hj : j ≤ J) :
      Represents e J n := by
    simpa [Nat.add_sub_of_le hj] using rep_pad e j n h (J - j)
  have bounded (N : Nat) : ∃ j, ∀ n, n < N → Generated e n → Represents e j n := by
    induction N with
    | zero => exact ⟨0, fun _ hn => False.elim (Nat.not_lt_zero _ hn)⟩
    | succ N ih =>
      obtain ⟨j, hj⟩ := ih
      by_cases hN : Generated e N
      · obtain ⟨k, hk⟩ := rep_of_generated e N hN
        refine ⟨j+k, ?_⟩
        intro n hn hg
        by_cases heq : n = N
        · subst n
          exact padTo hk (by omega)
        · exact padTo (hj n (by omega) hg) (by omega)
      · exact ⟨j, fun n hn hg => hj n (by
          have hne : n ≠ N := fun heq => hN (heq ▸ hg)
          omega) hg⟩
  obtain ⟨j, N, hj⟩ := hcofinite
  obtain ⟨k, hk⟩ := bounded N
  refine ⟨j+k, ?_⟩
  intro J hJ n
  constructor
  · intro hs
    exact ⟨hs.1, fun hr => (stable_iff e n).mp hs (generated_of_rep e J n hr)⟩
  · rintro ⟨_, hn⟩
    apply (stable_iff e n).mpr
    intro hg
    by_cases hN : N ≤ n
    · exact hn (padTo (hj n hN) (by omega))
    · exact hn (padTo (hk n (by omega) hg) (by omega))

theorem count_filter_range (s : Nat → Bool) (N : Nat) :
    ((List.range N).filter (fun n => !(s n))).length=prefixSum (gapBit s) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,prefixSum_succ]
    cases h : s N <;> simp [h,gapBit]

/-- A duplicate-free enumeration of all stable exceptions below or at F. -/
noncomputable def stableList (e F : Nat) : List Nat :=
  (List.range (F+1)).filter (fun n => !(memberBit e n))

theorem stableList_length (e F : Nat) :
    (stableList e F).length=stableCount e F :=
  count_filter_range (memberBit e) (F+1)

theorem stableList_nodup (e F : Nat) : (stableList e F).Nodup := by
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

theorem stableList_mem (e F n : Nat) (hF : IsLargestStableException e F) :
    n∈stableList e F ↔ StableException e n := by
  unfold stableList
  rw [List.mem_filter,List.mem_range]
  cases h : memberBit e n
  · have hs := (stable_iff e n).mpr ((memberBit_false e n).mp h)
    have hn := hF.2 n hs
    simp [hs,show n< F+1 by omega]
  · have hs : ¬ StableException e n :=
      fun hs => (stable_iff e n).mp hs ((memberBit_true e n).mp h)
    simp [hs]

/-- Strict inequality for the cardinality of the pointwise eventual gap set. -/
theorem stable_list_counterexample64 :
    ∃ F : Nat, ∃ B : List Nat, IsLargestStableException 64 F ∧
      B.Nodup ∧ (∀ n, n∈B ↔ StableException 64 n) ∧
      F+1<2*B.length := by
  obtain ⟨F,t,hF,ht,h1,h2,hdef⟩ := benfield_lippard_64
  refine ⟨F,stableList 64 F,hF,stableList_nodup 64 F,
    fun n => stableList_mem 64 F n hF,?_⟩
  rw [stableList_length]
  exact hdef

theorem stable_list_counterexample128 :
    ∃ F : Nat, ∃ B : List Nat, IsLargestStableException 128 F ∧
      B.Nodup ∧ (∀ n, n∈B ↔ StableException 128 n) ∧
      F+1<2*B.length := by
  obtain ⟨F,t,hF,ht,h1,h2,hdef⟩ := benfield_lippard_128
  refine ⟨F,stableList 128 F,hF,stableList_nodup 128 F,
    fun n => stableList_mem 128 F n hF,?_⟩
  rw [stableList_length]
  exact hdef

/-- Both source conclusions for the paper's uniformly stabilized set.
  The only external input is the cofinite fixed-length conclusion at the
  chosen exponent. -/
theorem uniformly_stabilized_counterexample (e : Nat) (he : e = 64 ∨ e = 128)
    (hcofinite : ∃ j N, ∀ n, N ≤ n → Represents e j n) :
    ∃ (F t : Nat) (B : List Nat),
      Stabilizes e (fun n => n ∈ B) ∧ B.Nodup ∧
        F ∈ B ∧ (∀ n, n ∈ B → n ≤ F) ∧ t < F ∧ t ∈ B ∧ F-t ∈ B ∧
        F+1 < 2*B.length := by
  have hw : Nonempty (DoubleGapWitness (Generated e)) := by
    rcases he with rfl | rfl
    · exact ⟨generatedWitness64⟩
    · exact ⟨generatedWitness128⟩
  obtain ⟨w⟩ := hw
  obtain ⟨hF, ht, h1, h2, hdef⟩ := stable_symmetry_defect e w
  have hmem := fun n => stableList_mem e w.F n hF
  obtain ⟨J, hJ⟩ := uniformly_stabilizes_of_cofinite e hcofinite
  refine ⟨w.F, w.t, stableList e w.F, ⟨J, fun j hj n => (hmem n).trans (hJ j hj n)⟩,
    stableList_nodup e w.F, (hmem _).mpr hF.1, fun n hn => hF.2 n ((hmem _).mp hn),
    ht, (hmem _).mpr h1, (hmem _).mpr h2, ?_⟩
  rw [stableList_length]
  exact hdef

end WaringGapSymmetryCore
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringWeylInq.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringWeylInq
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringWeylInq
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringWeylInq.lean#L1-L363
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Finset intervalIntegral

namespace Waring

/- The exponential-sum definitions and identities are adapted from WaringExpSum.lean
   at the upstream revision above, under the same Apache-2.0 license. -/

/-- `e(x) = exp(2πi x)`。 -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- **正交性**：`∫₀¹ e(m·α) dα = 1`（`m = 0`）或 `0`（`m ≠ 0`）。 -/
theorem integral_e_mul_int (m : ℤ) :
    (∫ α in (0 : ℝ)..1, e ((m : ℝ) * α)) = if m = 0 then (1 : ℂ) else 0 := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h := congrFun (fourierCoeff_fourier (T := 1) m) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simp only [neg_zero, fourier_zero, one_smul, one_div, inv_one, zero_add] at h
  simp only [fourier_coe_apply] at h
  rw [show (fun α : ℝ => e ((m : ℝ) * α)) =
      (fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) by
    funext α
    simp only [e, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]]
  by_cases hm : m = 0
  · subst m
    simpa using h
  · simpa [Pi.single_eq_of_ne Ne.symm hm, hm] using h

/-- 乘性：`e(x+y) = e(x)·e(y)`。 -/
theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- 共轭：`e(−x) = conj (e x)`。 -/
theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `|e(x)| = 1`。 -/
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
      = (((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- 一般指数和 `expSum f N α = Σ_{n=0}^{N} e(α f(n))`。 -/
noncomputable def expSum (f : ℤ → ℤ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), e (((f (n : ℤ) : ℤ) : ℝ) * α)

/-- 共轭把 `f` 变成 `−f`。 -/
private theorem expSum_conj (f : ℤ → ℤ) (N : ℕ) (α : ℝ) :
    (starRingEnd ℂ) (expSum f N α) = expSum (fun n => -f n) N α := by
  unfold expSum
  rw [map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← e_neg]
  congr 1
  push_cast
  ring

/-- **`‖S‖²` 的双和展开**：`‖Σ_n e(α f(n))‖² = Σ_{n,m} e(α (f(m) − f(n)))`。
这是 Weyl 差分不等式的起点（下一步按差 `m − n` 分组）。 -/
private theorem normSq_expSum (f : ℤ → ℤ) (N : ℕ) (α : ℝ) :
    ((Complex.normSq (expSum f N α) : ℝ) : ℂ)
      = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          e (((f (m : ℤ) - f (n : ℤ) : ℤ) : ℝ) * α) := by
  rw [Complex.normSq_eq_conj_mul_self, expSum_conj]
  unfold expSum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
  rw [← e_add]
  congr 1
  push_cast
  ring


variable {M : Type*} [AddCommMonoid M]

/-- **区间平移**：`Σ_{m=0}^{N} F (m − n) = Σ_{h=−n}^{N−n} F h`。 -/
theorem sum_range_shift (F : ℤ → M) (n N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), F ((m : ℤ) - (n : ℤ)))
      = ∑ h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ)), F h := by
  refine Finset.sum_bij (fun m _ => (m : ℤ) - (n : ℤ)) ?_ ?_ ?_ ?_
  · -- 像落在 `Icc (−n) (N−n)` 中
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc]
    have hm' : (m : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp hm
    constructor <;> omega
  · -- 单射
    intro m _ m' _ heq
    have : (m : ℤ) = (m' : ℤ) := by linarith
    exact_mod_cast this
  · -- 满射
    intro h hh
    rw [Finset.mem_Icc] at hh
    refine ⟨((h + (n : ℤ)).toNat), ?_, ?_⟩
    · rw [Finset.mem_range]
      have h0 : (0 : ℤ) ≤ h + (n : ℤ) := by linarith [hh.1]
      have h1 : h + (n : ℤ) ≤ (N : ℤ) := by linarith [hh.2]
      have h2 : ((h + (n : ℤ)).toNat : ℤ) ≤ (N : ℤ) := by rwa [Int.toNat_of_nonneg h0]
      exact Nat.lt_succ_iff.mpr (by exact_mod_cast h2)
    · have h0 : (0 : ℤ) ≤ h + (n : ℤ) := by linarith [hh.1]
      have : ((h + (n : ℤ)).toNat : ℤ) = h + (n : ℤ) := Int.toNat_of_nonneg h0
      show ((h + (n : ℤ)).toNat : ℤ) - (n : ℤ) = h
      rw [this]
      ring
  · -- 求和项一致
    intro m _
    rfl

/-- **双和按差分组**：把 `Σ_{n,m} F (m−n) n` 重排成按 `h = m−n` 分组。 -/
theorem sum_diff_group (F : ℤ → ℕ → M) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), F ((m : ℤ) - (n : ℤ)) n)
      = ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ n ∈ (Finset.range (N + 1)).filter
            (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))), F h n := by
  -- 第一步：对每个 n 做区间平移
  have hstep1 : (∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), F ((m : ℤ) - (n : ℤ)) n)
      = ∑ n ∈ Finset.range (N + 1),
          ∑ h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ)), F h n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    exact sum_range_shift (fun h => F h n) n N
  rw [hstep1]
  -- 第二步：`(n,h)` 与 `(h,n)` 的双射
  rw [Finset.sum_sigma' (s := Finset.range (N + 1))
    (t := fun (n : ℕ) => Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ)))
    (f := fun (n : ℕ) (h : ℤ) => F h n)]
  rw [Finset.sum_sigma' (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    (t := fun (h : ℤ) => (Finset.range (N + 1)).filter
      (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))))
    (f := fun (h : ℤ) (n : ℕ) => F h n)]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · -- 像在右侧 sigma 中
    intro p hp
    obtain ⟨n, h⟩ := p
    rw [Finset.mem_sigma] at hp
    obtain ⟨hn, hh⟩ := hp
    simp only [Sigma.fst, Sigma.snd] at hn hh
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc] at hh
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · show h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      rw [Finset.mem_Icc]
      omega
    · show n ∈ (Finset.range (N + 1)).filter
          (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ)))
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hh.1, hh.2⟩⟩
  · -- 单射
    intro p _ q _ heq
    have hp : (⟨p.2, p.1⟩ : Sigma fun h : ℤ => ℕ) = ⟨q.2, q.1⟩ := heq
    have h1 : p.2 = q.2 := by
      simpa only [Sigma.fst] using congrArg Sigma.fst hp
    have h2 : p.1 = q.1 := by
      simpa only [Sigma.snd] using congrArg Sigma.snd hp
    obtain ⟨n1, x1⟩ := p
    obtain ⟨n2, x2⟩ := q
    simp only at h1 h2
    rw [h2, h1]
  · -- 满射
    intro q hq
    obtain ⟨h, n⟩ := q
    rw [Finset.mem_sigma] at hq
    obtain ⟨hh, hn⟩ := hq
    rw [Finset.mem_filter] at hn
    exact ⟨⟨n, h⟩, Finset.mem_sigma.mpr ⟨hn.1, hn.2⟩, rfl⟩
  · -- 求和项一致
    intro p _
    obtain ⟨n, h⟩ := p
    rfl

/-- `e(0) = 1`。 -/
theorem e_zero : e 0 = 1 := by
  unfold e
  simp

/-- **差分和** `b_h = Σ_{n : 0≤ n+h≤ N} e(α(f(n+h) − f(n)))`（Jameson 的 `b_h`）。 -/
noncomputable def T (f : ℤ → ℤ) (N : ℕ) (α : ℝ) (h : ℤ) : ℂ :=
  ∑ n ∈ (Finset.range (N + 1)).filter
      (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))),
    e (((f ((n : ℤ) + h) - f (n : ℤ) : ℤ) : ℝ) * α)

/-- `h = 0` 时差分和就是 `N + 1`（每项 `e(0) = 1`）。 -/
theorem T_zero (f : ℤ → ℤ) (N : ℕ) (α : ℝ) : T f N α 0 = ((N + 1 : ℕ) : ℂ) := by
  have hfilter : (Finset.range (N + 1)).filter
      (fun (n : ℕ) => (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ)))
      = Finset.range (N + 1) := by
    apply Finset.filter_true_of_mem
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    constructor <;> push_cast <;> omega
  have hone : ∀ n ∈ Finset.range (N + 1),
      e (((f ((n : ℤ) + 0) - f (n : ℤ) : ℤ) : ℝ) * α) = 1 := by
    intro n _
    have hz : ((f ((n : ℤ) + 0) - f (n : ℤ) : ℤ) : ℝ) = 0 := by
      simp
    rw [hz, zero_mul, e_zero]
  show (∑ n ∈ (Finset.range (N + 1)).filter
      (fun (n : ℕ) => (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))),
        e (((f ((n : ℤ) + 0) - f (n : ℤ) : ℤ) : ℝ) * α)) = ((N + 1 : ℕ) : ℂ)
  rw [hfilter, Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

/-- `‖b_0‖ = N + 1`。 -/
theorem norm_T_zero (f : ℤ → ℤ) (N : ℕ) (α : ℝ) : ‖T f N α 0‖ = (N + 1 : ℝ) := by
  rw [T_zero, Complex.norm_natCast]
  push_cast
  ring

/-- **Weyl 差分不等式**（分组形式）：
`‖Σ_n e(α f(n))‖² ≤ Σ_{|h|≤ N} ‖Σ_{n: 0≤ n+h≤ N} e(α(f(n+h) − f(n)))‖`。 -/
theorem normSq_expSum_le (f : ℤ → ℤ) (N : ℕ) (α : ℝ) :
    ‖expSum f N α‖ ^ 2
      ≤ ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖∑ n ∈ (Finset.range (N + 1)).filter
              (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))),
              e (((f ((n : ℤ) + h) - f (n : ℤ) : ℤ) : ℝ) * α)‖ := by
  -- 记号：差分项
  set G : ℤ → ℕ → ℂ := fun h n => e (((f ((n : ℤ) + h) - f (n : ℤ) : ℤ) : ℝ) * α) with hG
  -- 1) `‖S‖²` 展开成双和
  have hsq : ((‖expSum f N α‖ ^ 2 : ℝ) : ℂ)
      = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          e (((f (m : ℤ) - f (n : ℤ) : ℤ) : ℝ) * α) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact normSq_expSum f N α
  -- 2) 每个求和项写成 `G (m−n) n`
  have hF : ∀ n m : ℕ, e (((f (m : ℤ) - f (n : ℤ) : ℤ) : ℝ) * α) = G ((m : ℤ) - (n : ℤ)) n := by
    intro n m
    rw [hG]
    congr 1
    push_cast
    ring
  -- 3) 双和按差分组
  have hgroup : (∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        G ((m : ℤ) - (n : ℤ)) n)
      = ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ n ∈ (Finset.range (N + 1)).filter
            (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))), G h n :=
    sum_diff_group G N
  -- 4) 合并成复数等式
  have hEq : ((‖expSum f N α‖ ^ 2 : ℝ) : ℂ)
      = ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ n ∈ (Finset.range (N + 1)).filter
            (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))), G h n := by
    rw [hsq]
    rw [Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => hF n m))]
    exact hgroup
  -- 5) 取模并用三角不等式
  calc ‖expSum f N α‖ ^ 2
      = ‖((‖expSum f N α‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ = ‖∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ n ∈ (Finset.range (N + 1)).filter
            (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))), G h n‖ := by
          rw [hEq]
    _ ≤ ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖∑ n ∈ (Finset.range (N + 1)).filter
            (fun (n : ℕ) => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ))), G h n‖ :=
          norm_sum_le _ _

/-- `e(k) = 1` 对整数 `k`。 -/
theorem e_int (k : ℤ) : e ((k : ℝ)) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)
      = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- 差分和的指标集 `{n : 0 ≤ n ≤ N, 0 ≤ n+h ≤ N}`。 -/
noncomputable def TS (N : ℕ) (h : ℤ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun n => h ∈ Finset.Icc (-(n : ℤ)) ((N : ℤ) - (n : ℤ)))

/-- **Weyl 差分不等式**（把 `h = 0` 项分离出来，Jameson 的 (1) 的绝对值版本）：
`‖Σ_n e(α f(n))‖² ≤ (N+1) + Σ_{h≠0} ‖b_h‖`。 -/
theorem normSq_expSum_le_zero (f : ℤ → ℤ) (N : ℕ) (α : ℝ) :
    ‖expSum f N α‖ ^ 2
      ≤ (N + 1 : ℝ)
        + ∑ h ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, ‖T f N α h‖ := by
  have h := normSq_expSum_le f N α
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]
    constructor <;> simp
  have hsplit : (∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖T f N α h‖)
      = ‖T f N α 0‖ + ∑ h ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, ‖T f N α h‖ := by
    conv_lhs => rw [← Finset.insert_erase h0mem]
    rw [Finset.sum_insert (by simp)]
  have h' : ‖expSum f N α‖ ^ 2
      ≤ ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖T f N α h‖ := h
  rw [hsplit, norm_T_zero] at h'
  exact h'

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringCount.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringCount
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringCount.lean#L1-L732
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.unreachableTactic false

set_option linter.unusedTactic false

open Finset

namespace Waring

/-- `hᵢ` 的取值范围 `[−N, N]`。 -/
noncomputable def hBox (N : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- `mᵢ` 的取值范围 `[0, 2N]`。 -/
noncomputable def mBox (N : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (0 : ℤ) (2 * (N : ℤ)))

/-- `(p, q) ↦ (p − q, p + q)`。 -/
def toHM (N : ℕ) (pq : (Fin 4 → Fin (N + 1)) × (Fin 4 → Fin (N + 1))) :
    (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
  (fun i => (pq.1 i : ℤ) - (pq.2 i : ℤ), fun i => (pq.1 i : ℤ) + (pq.2 i : ℤ))

/-- `Fin 2 → ℤ` 的盒子 `[lo, hi]²`。 -/
noncomputable def box2 (lo hi : ℤ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 2 => Finset.Icc lo hi)

/-- 二元部分和：`h₁m₁ + h₂m₂ = n` 在 `[−H,H]² × [0,M]²` 中的解数。 -/
noncomputable def Q (H M : ℕ) (n : ℤ) : ℕ :=
  (((box2 (-(H : ℤ)) (H : ℤ)).product (box2 (0 : ℤ) (M : ℤ))).filter
    (fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => x.1 0 * x.2 0 + x.1 1 * x.2 1 = n)).card

/-- 取反 `h` 分量。 -/
def negFst : (Fin 2 → ℤ) × (Fin 2 → ℤ) → (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  fun x => (-x.1, x.2)

/-- 部分和的「和函数」。 -/
def Aval (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℤ := p.1 0 * p.2 0 + p.1 1 * p.2 1

/-- 把 `Fin 4 → ℤ` 拆成两半。 -/
def split4 (h : Fin 4 → ℤ) : (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  (fun i => h ⟨i.val, by omega⟩, fun i => h ⟨i.val + 2, by omega⟩)

/-- `split4` 是单射。 -/
theorem split4_injective : Function.Injective split4 := by
  intro h h' hh
  have h1 := congrFun (congrArg Prod.fst hh)
  have h2 := congrFun (congrArg Prod.snd hh)
  funext j
  rcases Nat.lt_or_ge j.val 2 with hj | hj
  · have hh1 := h1 ⟨j.val, hj⟩
    simp only [split4] at hh1
    convert hh1 using 2 <;> exact Fin.ext rfl
  · have hh2 := h2 ⟨j.val - 2, by omega⟩
    simp only [split4] at hh2
    convert hh2 using 2 <;> (exact Fin.ext (by simp; omega))

/-- `Fin 4` 上的求和展开成四个坐标之和。 -/
theorem sum_fin4 (f : Fin 4 → ℤ) :
    (∑ j : Fin 4, f j) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  ring

/-- 拆开后前两个坐标就是 `0, 1`。 -/
theorem split4_fst_val (h : Fin 4 → ℤ) :
    (split4 h).1 0 = h 0 ∧ (split4 h).1 1 = h 1 := by
  constructor <;> rfl

/-- 拆开后后两个坐标就是 `2, 3`。 -/
theorem split4_snd_val (h : Fin 4 → ℤ) :
    (split4 h).2 0 = h 2 ∧ (split4 h).2 1 = h 3 := by
  constructor <;> rfl

/-- `σ₋₁(n) = Σ_{d | n} 1/d`。 -/
noncomputable def sigmaMinusOne (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ)

/-- `Σ_{d=1}^{x} 1/d² ≤ 2 - 1/x`（归纳：`1/(x+1)² ≤ 1/x − 1/(x+1)`）。 -/
theorem sum_inv_sq_le (x : ℕ) (hx : 1 ≤ x) :
    (∑ d ∈ Finset.Icc 1 x, (1 : ℚ) / (d : ℚ) ^ 2) ≤ 2 - 1 / (x : ℚ) := by
  induction x with
  | zero => omega
  | succ x ih =>
    rcases Nat.eq_zero_or_pos x with hx0 | hxpos
    · subst hx0
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
      have hih := ih (by omega : 1 ≤ x)
      have hx' : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxpos
      have hkey : (1 : ℚ) / ((x : ℚ) + 1) ^ 2 ≤ 1 / (x : ℚ) - 1 / ((x : ℚ) + 1) := by
        have h1 : (x : ℚ) ≠ 0 := hx'.ne'
        have h2 : (x : ℚ) + 1 ≠ 0 := by positivity
        field_simp
        nlinarith
      have hcast : ((x + 1 : ℕ) : ℚ) = (x : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

/-- `σ₋₁(n)` 写成 `Icc 1 n` 上的 filter 求和。 -/
theorem sigmaMinusOne_eq_sum_Icc {n : ℕ} (hn : n ≠ 0) :
    sigmaMinusOne n = ∑ d ∈ Finset.Icc 1 n, (if d ∣ n then (1 : ℚ) / (d : ℚ) else 0) := by
  unfold sigmaMinusOne
  have hdiv : n.divisors = (Finset.Icc 1 n).filter (fun d => d ∣ n) := by
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, -⟩
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hnpos, Nat.le_of_dvd hnpos hdvd⟩, hdvd⟩
    · rintro ⟨⟨-, -⟩, hdvd⟩
      exact ⟨hdvd, hn⟩
  rw [hdiv, Finset.sum_filter]

/-- `Σ_{d=1}^{x} 1/d² ≤ 2`。 -/
theorem sum_inv_sq_le_two (x : ℕ) :
    (∑ d ∈ Finset.Icc 1 x, (1 : ℚ) / (d : ℚ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · simp [hx]
  · have h := sum_inv_sq_le x hx
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

/-- `[1,x]` 中 `d` 的倍数恰有 `x / d` 个。 -/
theorem card_multiples (x d : ℕ) :
    ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = x / d := by
  have hIcc : Finset.Icc 1 x = Finset.Ioc 0 x := Finset.Icc_succ_left_eq_Ioc 0 x
  rw [hIcc]
  exact Nat.Ioc_filter_dvd_card_eq_div x d

/-- **交换求和**：`Σ_{n≤ x} σ₋₁(n) = Σ_{d≤ x} (1/d)·#{n≤ x : d∣n}`。 -/
theorem sum_sigmaMinusOne_eq (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, sigmaMinusOne n)
      = ∑ d ∈ Finset.Icc 1 x, (1 : ℚ) / (d : ℚ)
          * (((Finset.Icc 1 x).filter (fun n => d ∣ n)).card : ℚ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 x, sigmaMinusOne n
      = ∑ d ∈ Finset.Icc 1 x, (if d ∣ n then (1 : ℚ) / (d : ℚ) else 0) := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    rw [sigmaMinusOne_eq_sum_Icc hn0]
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      rw [Finset.mem_Icc] at hd ⊢
      exact ⟨hd.1, le_trans hd.2 (Finset.mem_Icc.mp hn).2⟩
    · intro d hdx hdn
      rw [Finset.mem_Icc] at hdx
      have hnlt : n < d := by
        by_contra hle
        exact hdn (Finset.mem_Icc.mpr ⟨hdx.1, by omega⟩)
      rw [if_neg]
      intro hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  rw [Finset.sum_congr rfl (fun n hn => h1 n hn)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **`Σ_{n≤ x} σ₋₁(n) ≤ 2x`**（交叉项估计）。 -/
theorem sum_sigmaMinusOne_le (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, sigmaMinusOne n) ≤ 2 * (x : ℚ) := by
  classical
  rw [sum_sigmaMinusOne_eq]
  have h1 : ∀ d ∈ Finset.Icc 1 x,
      (1 : ℚ) / (d : ℚ) * (((Finset.Icc 1 x).filter (fun n => d ∣ n)).card : ℚ)
        ≤ (1 : ℚ) / (d : ℚ) * ((x : ℚ) / (d : ℚ)) := by
    intro d _
    rw [card_multiples x d]
    have hle : (((x / d : ℕ) : ℚ)) ≤ (x : ℚ) / (d : ℚ) := Nat.cast_div_le
    have hnonneg : (0 : ℚ) ≤ 1 / (d : ℚ) := by positivity
    exact mul_le_mul_of_nonneg_left hle hnonneg
  calc (∑ d ∈ Finset.Icc 1 x,
        (1 : ℚ) / (d : ℚ) * (((Finset.Icc 1 x).filter (fun n => d ∣ n)).card : ℚ))
      ≤ ∑ d ∈ Finset.Icc 1 x, (1 : ℚ) / (d : ℚ) * ((x : ℚ) / (d : ℚ)) :=
        Finset.sum_le_sum h1
    _ = (x : ℚ) * ∑ d ∈ Finset.Icc 1 x, (1 : ℚ) / (d : ℚ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro d _
        field_simp
    _ ≤ (x : ℚ) * 2 := by
        have h := sum_inv_sq_le_two x
        have hx : (0 : ℚ) ≤ (x : ℚ) := by positivity
        exact mul_le_mul_of_nonneg_left h hx
    _ = 2 * (x : ℚ) := by ring

/-- `σ₋₁(n)²` 展开成 `n.divisors` 上的双重和（Lemma 6 平方版的入口）。 -/
theorem sigmaMinusOne_sq_eq (n : ℕ) :
    sigmaMinusOne n ^ 2
      = ∑ a ∈ n.divisors, ∑ b ∈ n.divisors, (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
  unfold sigmaMinusOne
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  field_simp

/-- `[1,x]` 中同时被 `a` 与 `b` 整除的数恰有 `x / lcm(a,b)` 个。 -/
theorem card_multiples_two (x a b : ℕ) :
    ((Finset.Icc 1 x).filter (fun n => a ∣ n ∧ b ∣ n)).card = x / Nat.lcm a b := by
  have hcongr : (Finset.Icc 1 x).filter (fun n => a ∣ n ∧ b ∣ n)
      = (Finset.Icc 1 x).filter (fun n => Nat.lcm a b ∣ n) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨h1, h2⟩
      exact Nat.lcm_dvd h1 h2
    · intro h
      exact ⟨Nat.dvd_trans (Nat.dvd_lcm_left a b) h, Nat.dvd_trans (Nat.dvd_lcm_right a b) h⟩
  rw [hcongr]
  exact card_multiples x (Nat.lcm a b)

/-- `max a b ≤ lcm a b`（`a, b ≥ 1`）——用于把 `1/lcm` 换成 `1/max`。 -/
theorem max_le_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : max a b ≤ Nat.lcm a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_right a b)
  · rw [max_eq_left h]
    exact Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_left a b)

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringLemma6.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringLemma6
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringLemma6
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringLemma6.lean#L1-L348
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/


set_option linter.unusedVariables false

open Finset

namespace Waring

/-! ## Lemma 6（平方版）的零件：望远镜不等式 -/

/-- 单项望远镜：`1/b² ≤ 1/(b−1) − 1/b`（`b ≥ 2`）。 -/
theorem one_div_sq_le (b : ℕ) (hb : 2 ≤ b) :
    (1 : ℚ) / (b : ℚ) ^ 2 ≤ 1 / ((b : ℚ) - 1) - 1 / (b : ℚ) := by
  have hb1 : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hb0 : (0 : ℚ) < (b : ℚ) := by linarith
  have hb0' : (0 : ℚ) < (b : ℚ) - 1 := by linarith
  have h : (1 : ℚ) / ((b : ℚ) - 1) - 1 / (b : ℚ) = 1 / (((b : ℚ) - 1) * (b : ℚ)) := by
    field_simp
    ring
  rw [h]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- `Σ_{b=a+1}^{x} 1/b² ≤ 1/a − 1/x`（`a ≥ 1`，`x ≥ a+1`）。 -/
theorem sum_inv_sq_Icc_aux (a x : ℕ) (ha : 1 ≤ a) (hax : a + 1 ≤ x) :
    (∑ b ∈ Finset.Icc (a + 1) x, (1 : ℚ) / (b : ℚ) ^ 2) ≤ 1 / (a : ℚ) - 1 / (x : ℚ) := by
  induction x, hax using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have h := one_div_sq_le (a + 1) (by omega)
    push_cast at h ⊢
    simp only [add_sub_cancel_right] at h
    linarith
  | succ x hx ih =>
    rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ x + 1)]
    have hstep := one_div_sq_le (x + 1) (by omega)
    push_cast at hstep
    simp only [add_sub_cancel_right] at hstep
    push_cast at ih ⊢
    linarith

/-- `Σ_{b=a+1}^{x} 1/b² ≤ 1/a`。 -/
theorem sum_inv_sq_Icc_succ_le {a x : ℕ} (ha : 1 ≤ a) (hax : a + 1 ≤ x) :
    (∑ b ∈ Finset.Icc (a + 1) x, (1 : ℚ) / (b : ℚ) ^ 2) ≤ 1 / (a : ℚ) := by
  have h := sum_inv_sq_Icc_aux a x ha hax
  have hx : (0 : ℚ) < (x : ℚ) := by
    have : 0 < x := by omega
    exact_mod_cast this
  have : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
  linarith

/-- 把 `{a ∈ [1,x] : b < a}` 认成 `[b+1, x]`。 -/
theorem filter_Icc_lt {b x : ℕ} (hb : 1 ≤ b) :
    (Finset.Icc 1 x).filter (fun a => b < a) = Finset.Icc (b + 1) x := by
  ext a
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- `1/(ab) · 1/lcm(a,b) = gcd(a,b)/(ab)²`。 -/
theorem inv_mul_inv_lcm_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (1 : ℚ) / ((a : ℚ) * (b : ℚ)) * (1 / (Nat.lcm a b : ℚ))
      = (Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2 := by
  have hgl : (Nat.gcd a b : ℚ) * (Nat.lcm a b : ℚ) = (a : ℚ) * (b : ℚ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have h1 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have h2 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hl : (0 : ℚ) < (Nat.lcm a b : ℚ) := by exact_mod_cast Nat.lcm_pos ha hb
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul, ← hgl]
  ring

/-! ## `σ₋₁(n)²` 在 `Icc 1 x` 上的双重和形式 -/

/-- `σ₋₁(n)²` 写成 `Icc 1 x` 上的双重 filter 求和（`n ≤ x`，`n ≠ 0`）。 -/
theorem sigmaMinusOne_sq_eq_sum_Icc {n : ℕ} (hn : n ≠ 0) {x : ℕ} (hnx : n ≤ x) :
    sigmaMinusOne n ^ 2
      = ∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x,
          (if a ∣ n ∧ b ∣ n then (1 : ℚ) / ((a : ℚ) * (b : ℚ)) else 0) := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hndiv : n.divisors = (Finset.Icc 1 x).filter (fun a => a ∣ n) := by
    ext a
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hnpos,
        le_trans (Nat.le_of_dvd hnpos hdvd) hnx⟩, hdvd⟩
    · rintro ⟨-, hdvd⟩
      exact ⟨hdvd, hn⟩
  have hinner : ∀ a : ℕ, (∑ b ∈ n.divisors, (1 : ℚ) / ((a : ℚ) * (b : ℚ)))
      = ∑ b ∈ Finset.Icc 1 x, (if b ∣ n then (1 : ℚ) / ((a : ℚ) * (b : ℚ)) else 0) := by
    intro a
    rw [hndiv, Finset.sum_filter]
  rw [sigmaMinusOne_sq_eq n, Finset.sum_congr rfl (fun a _ => hinner a)]
  rw [hndiv, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : a ∣ n
  · simp only [ha, ite_true]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : b ∣ n <;> simp [hb]
  · rw [if_neg ha]
    rw [Finset.sum_eq_zero]
    intro b _
    rw [if_neg (fun h => ha h.1)]

/-- **交换求和**：`Σ_{n≤ x} σ₋₁(n)² = Σ_{a,b≤ x} (1/ab)·#{n≤ x : a∣n ∧ b∣n}`。 -/
theorem sum_sigmaMinusOne_sq_eq (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, sigmaMinusOne n ^ 2)
      = ∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x,
          (1 : ℚ) / ((a : ℚ) * (b : ℚ))
            * (((Finset.Icc 1 x).filter (fun n => a ∣ n ∧ b ∣ n)).card : ℚ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 x, sigmaMinusOne n ^ 2
      = ∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x,
          (if a ∣ n ∧ b ∣ n then (1 : ℚ) / ((a : ℚ) * (b : ℚ)) else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact sigmaMinusOne_sq_eq_sum_Icc (by omega) hn.2
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## 核：`Σ_{a,b≤ x} gcd(a,b)/(ab)² ≤ 6` -/

/-- `gcd(a,b)/(ab)² ≤ 1/(ab·max(a,b))`。 -/
theorem gcd_div_sq_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2
      ≤ 1 / ((a : ℚ) * (b : ℚ) * max (a : ℚ) (b : ℚ)) := by
  have h1 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have h2 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hmax : (0 : ℚ) < max (a : ℚ) (b : ℚ) := lt_max_of_lt_left h1
  have hgl : (Nat.gcd a b : ℚ) * (Nat.lcm a b : ℚ) = (a : ℚ) * (b : ℚ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hmaxle : max (a : ℚ) (b : ℚ) ≤ (Nat.lcm a b : ℚ) := by
    have h := max_le_lcm ha hb
    exact_mod_cast h
  have hkey : (Nat.gcd a b : ℚ) * max (a : ℚ) (b : ℚ) ≤ (a : ℚ) * (b : ℚ) := by
    calc (Nat.gcd a b : ℚ) * max (a : ℚ) (b : ℚ)
        ≤ (Nat.gcd a b : ℚ) * (Nat.lcm a b : ℚ) :=
          mul_le_mul_of_nonneg_left hmaxle (by positivity)
      _ = (a : ℚ) * (b : ℚ) := hgl
  have hden2 : (0 : ℚ) < ((a : ℚ) * (b : ℚ)) ^ 2 := by positivity
  have hden3 : (0 : ℚ) < (a : ℚ) * (b : ℚ) * max (a : ℚ) (b : ℚ) := by positivity
  have key : 1 / ((a : ℚ) * (b : ℚ) * max (a : ℚ) (b : ℚ))
        - (Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2
      = ((a : ℚ) * (b : ℚ) - (Nat.gcd a b : ℚ) * max (a : ℚ) (b : ℚ))
        / (((a : ℚ) * (b : ℚ)) ^ 2 * max (a : ℚ) (b : ℚ)) := by
    field_simp
  rw [← sub_nonneg, key]
  apply div_nonneg _ (by positivity)
  linarith

/-- 把 `1/(ab·max)` 拆成「b< a」「a< b」「a=b」三段。 -/
theorem inv_mul_max_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 / ((a : ℚ) * (b : ℚ) * max (a : ℚ) (b : ℚ))
      = (if b < a then 1 / ((a : ℚ) ^ 2 * (b : ℚ)) else 0)
        + (if a < b then 1 / ((a : ℚ) * (b : ℚ) ^ 2) else 0)
        + (if a = b then 1 / ((a : ℚ) ^ 3) else 0) := by
  rcases lt_trichotomy b a with h | h | h
  · have hba : (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast le_of_lt h
    rw [if_pos h, if_neg (by omega), if_neg (by omega), max_eq_left hba]
    ring
  · subst h
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, max_self]
    ring
  · have hab : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast le_of_lt h
    rw [if_neg (by omega), if_pos h, if_neg (by omega), max_eq_right hab]
    ring

/-- **Lemma 6 的核**：`Σ_{a,b≤ x} gcd(a,b)/(ab)² ≤ 6`。 -/
theorem sum_gcd_div_sq_le (x : ℕ) :
    (∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x,
        (Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2) ≤ 6 := by
  classical
  set S := Finset.Icc 1 x with hS
  have hpos : ∀ a ∈ S, (0 : ℚ) < (a : ℚ) := by
    intro a ha
    have h1 : 0 < a := (Finset.mem_Icc.mp ha).1
    exact_mod_cast h1
  -- 第一段：`b < a`
  have hA : (∑ a ∈ S, ∑ b ∈ S, (if b < a then (1 : ℚ) / ((a : ℚ) ^ 2 * (b : ℚ)) else 0))
      ≤ 2 := by
    rw [Finset.sum_comm]
    have hrow : ∀ b ∈ S, (∑ a ∈ S, (if b < a then (1 : ℚ) / ((a : ℚ) ^ 2 * (b : ℚ)) else 0))
        ≤ (1 / (b : ℚ)) * (1 / (b : ℚ)) := by
      intro b hb
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hbpos : (0 : ℚ) < (b : ℚ) := hpos b hb
      have he : (∑ a ∈ S, (if b < a then (1 : ℚ) / ((a : ℚ) ^ 2 * (b : ℚ)) else 0))
          = (1 / (b : ℚ)) * (∑ a ∈ S, (if b < a then (1 : ℚ) / ((a : ℚ) ^ 2) else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases h : b < a
        · rw [if_pos h, if_pos h, div_mul_div_comm, one_mul, mul_comm]
        · rw [if_neg h, if_neg h, mul_zero]
      have hle : (∑ a ∈ S, (if b < a then (1 : ℚ) / ((a : ℚ) ^ 2) else 0)) ≤ 1 / (b : ℚ) := by
        rw [← Finset.sum_filter]
        rcases Nat.lt_or_ge b x with hbx | hxb
        · have hset : S.filter (fun a => b < a) = Finset.Icc (b + 1) x := by
            rw [hS]
            exact filter_Icc_lt hb1
          rw [hset]
          exact sum_inv_sq_Icc_succ_le hb1 hbx
        · have hempty : S.filter (fun a => b < a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro a ha
            rw [hS, Finset.mem_Icc] at ha
            omega
          rw [hempty, Finset.sum_empty]
          positivity
      rw [he]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    refine le_trans (Finset.sum_le_sum hrow) ?_
    calc (∑ b ∈ S, (1 / (b : ℚ)) * (1 / (b : ℚ)))
        = ∑ b ∈ S, (1 : ℚ) / (b : ℚ) ^ 2 := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [div_mul_div_comm, one_mul, ← sq]
      _ ≤ 2 := by
          rw [hS]
          exact sum_inv_sq_le_two x
  -- 第二段：`a < b`
  have hC : (∑ a ∈ S, ∑ b ∈ S, (if a < b then (1 : ℚ) / ((a : ℚ) * (b : ℚ) ^ 2) else 0))
      ≤ 2 := by
    have hrow : ∀ a ∈ S, (∑ b ∈ S, (if a < b then (1 : ℚ) / ((a : ℚ) * (b : ℚ) ^ 2) else 0))
        ≤ (1 / (a : ℚ)) * (1 / (a : ℚ)) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hapos : (0 : ℚ) < (a : ℚ) := hpos a ha
      have he : (∑ b ∈ S, (if a < b then (1 : ℚ) / ((a : ℚ) * (b : ℚ) ^ 2) else 0))
          = (1 / (a : ℚ)) * (∑ b ∈ S, (if a < b then (1 : ℚ) / ((b : ℚ) ^ 2) else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases h : a < b
        · rw [if_pos h, if_pos h, div_mul_div_comm, one_mul, mul_comm]
        · rw [if_neg h, if_neg h, mul_zero]
      have hle : (∑ b ∈ S, (if a < b then (1 : ℚ) / ((b : ℚ) ^ 2) else 0)) ≤ 1 / (a : ℚ) := by
        rw [← Finset.sum_filter]
        rcases Nat.lt_or_ge a x with hax | hxa
        · have hset : S.filter (fun b => a < b) = Finset.Icc (a + 1) x := by
            rw [hS]
            exact filter_Icc_lt ha1
          rw [hset]
          exact sum_inv_sq_Icc_succ_le ha1 hax
        · have hempty : S.filter (fun b => a < b) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro b hb
            rw [hS, Finset.mem_Icc] at hb
            omega
          rw [hempty, Finset.sum_empty]
          positivity
      rw [he]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    refine le_trans (Finset.sum_le_sum hrow) ?_
    calc (∑ a ∈ S, (1 / (a : ℚ)) * (1 / (a : ℚ)))
        = ∑ a ∈ S, (1 : ℚ) / (a : ℚ) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [div_mul_div_comm, one_mul, ← sq]
      _ ≤ 2 := by
          rw [hS]
          exact sum_inv_sq_le_two x
  -- 第三段：`a = b`
  have hB : (∑ a ∈ S, ∑ b ∈ S, (if a = b then (1 : ℚ) / ((a : ℚ) ^ 3) else 0)) ≤ 2 := by
    have he : ∀ a ∈ S, (∑ b ∈ S, (if a = b then (1 : ℚ) / ((a : ℚ) ^ 3) else 0))
        = (1 : ℚ) / ((a : ℚ) ^ 3) := by
      intro a ha
      rw [Finset.sum_ite_eq]
      rw [if_pos ha]
    rw [Finset.sum_congr rfl he]
    calc (∑ a ∈ S, (1 : ℚ) / ((a : ℚ) ^ 3))
        ≤ ∑ a ∈ S, (1 : ℚ) / ((a : ℚ) ^ 2) := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have hapos : (0 : ℚ) < (a : ℚ) := hpos a ha
          apply one_div_le_one_div_of_le (by positivity)
          have h1 : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
          nlinarith
      _ ≤ 2 := by
          rw [hS]
          exact sum_inv_sq_le_two x
  -- 汇总
  have hstep : (∑ a ∈ S, ∑ b ∈ S, 1 / ((a : ℚ) * (b : ℚ) * max (a : ℚ) (b : ℚ)))
      = ((∑ a ∈ S, ∑ b ∈ S, (if b < a then (1 : ℚ) / ((a : ℚ) ^ 2 * (b : ℚ)) else 0))
          + (∑ a ∈ S, ∑ b ∈ S, (if a < b then (1 : ℚ) / ((a : ℚ) * (b : ℚ) ^ 2) else 0)))
          + (∑ a ∈ S, ∑ b ∈ S, (if a = b then (1 : ℚ) / ((a : ℚ) ^ 3) else 0)) := by
    have hpt : ∀ a ∈ S, ∀ b ∈ S,
        1 / ((a : ℚ) * (b : ℚ) * max (a : ℚ) (b : ℚ))
          = (if b < a then 1 / ((a : ℚ) ^ 2 * (b : ℚ)) else 0)
            + (if a < b then 1 / ((a : ℚ) * (b : ℚ) ^ 2) else 0)
            + (if a = b then 1 / ((a : ℚ) ^ 3) else 0) := by
      intro a ha b hb
      have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
      have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
      exact inv_mul_max_split ha0 hb0
    rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hpt a ha b hb))]
    simp only [Finset.sum_add_distrib]
  calc (∑ a ∈ S, ∑ b ∈ S, (Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2)
      ≤ ∑ a ∈ S, ∑ b ∈ S, 1 / ((a : ℚ) * (b : ℚ) * max (a : ℚ) (b : ℚ)) := by
        refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => ?_))
        have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
        have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
        exact gcd_div_sq_le ha0 hb0
    _ = _ := hstep
    _ ≤ (2 + 2) + 2 := by linarith [hA, hC, hB]
    _ = 6 := by norm_num

/-- **Lemma 6（平方版）**：`Σ_{n≤ x} σ₋₁(n)² ≤ 6x`。 -/
theorem sum_sigmaMinusOne_sq_le (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, sigmaMinusOne n ^ 2) ≤ 6 * (x : ℚ) := by
  classical
  rw [sum_sigmaMinusOne_sq_eq]
  have hterm : ∀ a ∈ Finset.Icc 1 x, ∀ b ∈ Finset.Icc 1 x,
      (1 : ℚ) / ((a : ℚ) * (b : ℚ))
          * (((Finset.Icc 1 x).filter (fun n => a ∣ n ∧ b ∣ n)).card : ℚ)
        ≤ (x : ℚ) * ((Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2) := by
    intro a ha b hb
    have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
    have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
    rw [card_multiples_two x a b]
    have h1 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha0
    have h2 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb0
    have hl : (0 : ℚ) < (Nat.lcm a b : ℚ) := by exact_mod_cast Nat.lcm_pos ha0 hb0
    calc (1 : ℚ) / ((a : ℚ) * (b : ℚ)) * ((x / Nat.lcm a b : ℕ) : ℚ)
        ≤ (1 : ℚ) / ((a : ℚ) * (b : ℚ)) * ((x : ℚ) / (Nat.lcm a b : ℚ)) := by
          have hx : (((x / Nat.lcm a b : ℕ)) : ℚ) ≤ (x : ℚ) / (Nat.lcm a b : ℚ) :=
            Nat.cast_div_le
          exact mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (1 : ℚ) / ((a : ℚ) * (b : ℚ)) * (1 / (Nat.lcm a b : ℚ)) * (x : ℚ) := by ring
      _ = ((Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2) * (x : ℚ) := by
          rw [inv_mul_inv_lcm_eq ha0 hb0]
      _ = (x : ℚ) * ((Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2) := by ring
  calc (∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x,
          (1 : ℚ) / ((a : ℚ) * (b : ℚ))
            * (((Finset.Icc 1 x).filter (fun n => a ∣ n ∧ b ∣ n)).card : ℚ))
      ≤ ∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x,
          (x : ℚ) * ((Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2) :=
        Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hterm a ha b hb))
    _ = (x : ℚ) * ∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x,
          (Nat.gcd a b : ℚ) / ((a : ℚ) * (b : ℚ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ (x : ℚ) * 6 :=
        mul_le_mul_of_nonneg_left (sum_gcd_div_sq_le x) (by positivity)
    _ = 6 * (x : ℚ) := by ring

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringLemma3.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringLemma3
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringLemma3
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringLemma3.lean#L1-L785
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/


set_option linter.unusedVariables false

open Finset

namespace Waring

/-- 同余类在 `[0,M]` 中的个数 ≤ `M/a + 1`。 -/
theorem card_diff_dvd_le {a M : ℕ} (ha : 0 < a) (c : ℤ) :
    ((Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun y => (a : ℤ) ∣ y - c)).card ≤ M / a + 1 := by
  classical
  set T : Finset ℤ := (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun y => (a : ℤ) ∣ y - c) with hT
  have hTmem : ∀ y, y ∈ T ↔ (0 : ℤ) ≤ y ∧ y ≤ (M : ℤ) ∧ (a : ℤ) ∣ y - c := by
    intro y
    rw [hT, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rcases T.eq_empty_or_nonempty with hempty | hne
  · rw [hempty]
    simp
  · set y₀ := T.min' hne with hy₀def
    have hy₀mem : y₀ ∈ T := Finset.min'_mem T hne
    obtain ⟨hy₀0, hy₀M, hy₀dvd⟩ := (hTmem y₀).mp hy₀mem
    have hge : ∀ y ∈ T, y₀ ≤ y := fun y hy => Finset.min'_le T y hy
    have hdvd : ∀ y ∈ T, (a : ℤ) ∣ y - y₀ := by
      intro y hy
      obtain ⟨-, -, hydvd⟩ := (hTmem y).mp hy
      have := dvd_sub hydvd hy₀dvd
      simpa using this
    have hdvdNat : ∀ y ∈ T, a ∣ (y - y₀).toNat := by
      intro y hy
      obtain ⟨k, hk⟩ := hdvd y hy
      have hnonneg : (0 : ℤ) ≤ y - y₀ := by linarith [hge y hy]
      have hk0 : 0 ≤ k := by
        have hdiv : (y - y₀) / (a : ℤ) = k := by
          rw [hk, mul_comm]
          exact Int.mul_ediv_cancel k (by exact_mod_cast ha.ne')
        rw [← hdiv]
        exact Int.ediv_nonneg hnonneg (by exact_mod_cast ha.le)
      refine ⟨k.toNat, ?_⟩
      rw [hk, Int.toNat_mul (by exact_mod_cast ha.le) hk0, Int.toNat_natCast]
    have hmaps : Set.MapsTo (fun y : ℤ => (y - y₀).toNat / a) (↑T : Set ℤ)
        (↑(Finset.Icc 0 (M / a)) : Set ℕ) := by
      intro y hy
      have hyT : y ∈ T := Finset.mem_coe.mp hy
      obtain ⟨hy0, hyM, -⟩ := (hTmem y).mp hyT
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hnonneg : (0 : ℤ) ≤ y - y₀ := by linarith [hge y hyT]
      have hlt : y - y₀ ≤ (M : ℤ) := by linarith
      have h1 : (y - y₀).toNat ≤ M := Int.toNat_le.mpr hlt
      exact ⟨Nat.zero_le _, Nat.div_le_div_right h1⟩
    have hinj : Set.InjOn (fun y : ℤ => (y - y₀).toNat / a) (↑T : Set ℤ) := by
      intro y hy y' hy' heq
      have hyT : y ∈ T := Finset.mem_coe.mp hy
      have hy'T : y' ∈ T := Finset.mem_coe.mp hy'
      have h1 := hdvdNat y hyT
      have h2 := hdvdNat y' hy'T
      have hnonneg : (0 : ℤ) ≤ y - y₀ := by linarith [hge y hyT]
      have hnonneg' : (0 : ℤ) ≤ y' - y₀ := by linarith [hge y' hy'T]
      have key : a * ((y - y₀).toNat / a) = a * ((y' - y₀).toNat / a) :=
        congrArg (fun t => a * t) heq
      rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2] at key
      have h3 : y - y₀ = y' - y₀ := by
        rw [← Int.toNat_of_nonneg hnonneg, ← Int.toNat_of_nonneg hnonneg', key]
      linarith
    have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
    calc T.card ≤ (Finset.Icc 0 (M / a)).card := hcard
      _ = M / a + 1 := by
          rw [Nat.card_Icc]
          simp

/-! ## 交换两个坐标 -/

/-- 交换 `Fin 2 → ℤ` 的两个坐标。 -/
def swap2 (m : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => m (if i = 0 then 1 else 0)

theorem swap2_zero (m : Fin 2 → ℤ) : swap2 m 0 = m 1 := by simp [swap2]

theorem swap2_one (m : Fin 2 → ℤ) : swap2 m 1 = m 0 := by simp [swap2]

theorem swap2_involutive : Function.Involutive swap2 := by
  intro m
  funext i
  fin_cases i <;> simp [swap2]

/-- 交换坐标把 `(a₁,a₂)` 的纤维变成 `(a₂,a₁)` 的纤维。 -/
theorem fiber_swap (a₁ a₂ : ℤ) (M : ℕ) (f : ℤ) :
    ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ => a₁ * m 0 + a₂ * m 1 = f)).card
      = ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ => a₂ * m 0 + a₁ * m 1 = f)).card := by
  classical
  refine Finset.card_bij (fun m _ => swap2 m) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨?_, ?_⟩
    · rw [box2, Fintype.mem_piFinset] at hm ⊢
      intro i
      fin_cases i
      · simpa [swap2] using hm.1 1
      · simpa [swap2] using hm.1 0
    · rw [swap2_zero, swap2_one]
      linarith [hm.2]
  · intro m hm m' hm' heq
    funext i
    fin_cases i
    · have h := congrFun heq 1
      rwa [swap2_one, swap2_one] at h
    · have h := congrFun heq 0
      rwa [swap2_zero, swap2_zero] at h
  · intro m hm
    refine ⟨swap2 m, ?_, ?_⟩
    · rw [Finset.mem_filter] at hm ⊢
      refine ⟨?_, ?_⟩
      · rw [box2, Fintype.mem_piFinset] at hm ⊢
        intro i
        fin_cases i
        · simpa [swap2] using hm.1 1
        · simpa [swap2] using hm.1 0
      · rw [swap2_zero, swap2_one]
        linarith [hm.2]
    · exact swap2_involutive m

/-! ## 纤维计数：线性方程在 `[0,M]²` 中的解数 -/

/-- 辅助：`a₁ ≠ 0` 时投影到第二坐标，得到 `M/|a₁| + 1`。 -/
theorem fiber_le_aux {a₁ a₂ : ℤ} (hcop : IsCoprime a₁ a₂) (ha₁ : a₁ ≠ 0) (M : ℕ) (f : ℤ) :
    ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ => a₁ * m 0 + a₂ * m 1 = f)).card
      ≤ M / a₁.natAbs + 1 := by
  classical
  set S : Finset (Fin 2 → ℤ) :=
    (box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ => a₁ * m 0 + a₂ * m 1 = f) with hS
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty]
    simp
  · obtain ⟨m₀, hm₀⟩ := hne
    have hSbox : ∀ m ∈ S, m ∈ box2 (0 : ℤ) (M : ℤ) := fun m hm => (Finset.mem_filter.mp hm).1
    have hSeq : ∀ m ∈ S, a₁ * m 0 + a₂ * m 1 = f := fun m hm => (Finset.mem_filter.mp hm).2
    have hinj : Set.InjOn (fun m : Fin 2 → ℤ => m 1) ↑S := by
      intro m hm m' hm' heq
      have h1 := hSeq m (Finset.mem_coe.mp hm)
      have h2 := hSeq m' (Finset.mem_coe.mp hm')
      funext i
      fin_cases i
      · have h3 : a₁ * m 0 = a₁ * m' 0 := by
          have h4 : a₂ * m 1 = a₂ * m' 1 := congrArg (fun t => a₂ * t) heq
          linarith
        exact mul_left_cancel₀ ha₁ h3
      · exact heq
    have himage : S.image (fun m => m 1)
        ⊆ (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun y => (a₁.natAbs : ℤ) ∣ y - m₀ 1) := by
      intro y hy
      obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.mp hy
      have hbox : m ∈ box2 (0 : ℤ) (M : ℤ) := hSbox m hmS
      rw [box2, Fintype.mem_piFinset] at hbox
      refine Finset.mem_filter.mpr ⟨hbox 1, ?_⟩
      have hdiff : a₁ * (m 0 - m₀ 0) + a₂ * (m 1 - m₀ 1) = 0 := by
        have h1 := hSeq m hmS
        have h2 := hSeq m₀ hm₀
        linarith
      have hdvd : a₁ ∣ a₂ * (m 1 - m₀ 1) := by
        refine ⟨-(m 0 - m₀ 0), ?_⟩
        linarith
      have hdvd' : a₁ ∣ (m 1 - m₀ 1) := hcop.dvd_of_dvd_mul_left hdvd
      rw [Int.natCast_dvd]
      exact Int.natAbs_dvd_natAbs.mpr hdvd'
    calc S.card = (S.image (fun m => m 1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun y => (a₁.natAbs : ℤ) ∣ y - m₀ 1)).card :=
          Finset.card_le_card himage
      _ ≤ M / a₁.natAbs + 1 := card_diff_dvd_le (Int.natAbs_pos.mpr ha₁) (m₀ 1)

/-- **纤维计数**：`a₁m₁ + a₂m₂ = f` 在 `[0,M]²` 中的解数 ≤ `M/max(|a₁|,|a₂|) + 1`。 -/
theorem fiber_le {a₁ a₂ : ℤ} (hcop : IsCoprime a₁ a₂) (M : ℕ) (f : ℤ) :
    ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ => a₁ * m 0 + a₂ * m 1 = f)).card
      ≤ M / max a₁.natAbs a₂.natAbs + 1 := by
  rcases le_or_gt a₂.natAbs a₁.natAbs with hle | hlt
  · have hmax : max a₁.natAbs a₂.natAbs = a₁.natAbs := max_eq_left hle
    rw [hmax]
    have ha₁ : a₁ ≠ 0 := by
      intro h
      rw [h] at hle
      have h2 : a₂.natAbs = 0 := le_antisymm hle (Nat.zero_le _)
      have h3 : a₂ = 0 := by
        have := Int.natAbs_eq_zero.mp h2
        exact this
      obtain ⟨x, y, hxy⟩ := hcop
      rw [h, h3] at hxy
      linarith
    exact fiber_le_aux hcop ha₁ M f
  · have hmax : max a₁.natAbs a₂.natAbs = a₂.natAbs := max_eq_right hlt.le
    rw [hmax]
    rw [fiber_swap a₁ a₂ M f]
    have ha₂ : a₂ ≠ 0 := by
      intro h
      rw [h] at hlt
      simp at hlt
    exact fiber_le_aux hcop.symm ha₂ M f

/-! ## 把 `Q` 拆成纤维卡片和 -/

/-- `Q` 按 `h` 拆成纤维的卡片和。 -/
theorem Q_eq_sum_fiber (H M : ℕ) (n : ℤ) :
    Q H M n = ∑ h ∈ box2 (-(H : ℤ)) (H : ℤ),
        ((box2 (0 : ℤ) (M : ℤ)).filter
          (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n)).card := by
  classical
  rw [Q, Finset.card_filter]
  rw [show (∑ i ∈ (box2 (-(H : ℤ)) (H : ℤ)).product (box2 (0 : ℤ) (M : ℤ)),
        (if i.1 0 * i.2 0 + i.1 1 * i.2 1 = n then (1 : ℕ) else 0))
      = ∑ h ∈ box2 (-(H : ℤ)) (H : ℤ), ∑ m ∈ box2 (0 : ℤ) (M : ℤ),
        (if h 0 * m 0 + h 1 * m 1 = n then (1 : ℕ) else 0) from
    Finset.sum_product (box2 (-(H : ℤ)) (H : ℤ)) (box2 (0 : ℤ) (M : ℤ))
      (fun i : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
        if i.1 0 * i.2 0 + i.1 1 * i.2 1 = n then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.card_filter]

/-- 盒子里非零元素的个数：`(2H+1)² − 1`。 -/
theorem card_box2_ne_zero (H : ℕ) :
    ((box2 (-(H : ℤ)) (H : ℤ)).filter (fun h : Fin 2 → ℤ => h ≠ 0)).card
      = (2 * H + 1) ^ 2 - 1 := by
  classical
  have hbox : (box2 (-(H : ℤ)) (H : ℤ)).card = (2 * H + 1) ^ 2 := by
    rw [box2, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    have h : (H : ℤ) + 1 - (-(H : ℤ)) = 2 * (H : ℤ) + 1 := by ring
    rw [h]
    omega
  have hzero : (0 : Fin 2 → ℤ) ∈ box2 (-(H : ℤ)) (H : ℤ) := by
    rw [box2, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    constructor <;> simp
  have hcompl : (box2 (-(H : ℤ)) (H : ℤ)).filter (fun h : Fin 2 → ℤ => h ≠ 0)
      = (box2 (-(H : ℤ)) (H : ℤ)).erase 0 := by
    ext h
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
  rw [hcompl, Finset.card_erase_of_mem hzero, hbox]

/-! ## 按 `gcd(h₀,h₁)` 归约到原语部分 -/

/-- `h` 除以 `gcd(h₀,h₁)` 后的原语部分。 -/
noncomputable def prim (h : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => h i / ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ)

/-- `gcd(h₀,h₁) > 0`（`h ≠ 0`）。 -/
theorem gcd_pos_of_ne_zero {h : Fin 2 → ℤ} (hh : h ≠ 0) :
    0 < Nat.gcd (h 0).natAbs (h 1).natAbs := by
  rcases eq_or_ne (h 0) 0 with h0 | h0
  · rcases eq_or_ne (h 1) 0 with h1 | h1
    · exact absurd (by funext i; fin_cases i <;> assumption) hh
    · rw [h0]
      have : 0 < (h 1).natAbs := Int.natAbs_pos.mpr h1
      exact Nat.gcd_pos_of_pos_right 0 this
  · have : 0 < (h 0).natAbs := Int.natAbs_pos.mpr h0
    exact Nat.gcd_pos_of_pos_left (h 1).natAbs this

/-- `h i = gcd · prim h i`。 -/
theorem h_eq_gcd_mul_prim (h : Fin 2 → ℤ) (i : Fin 2) :
    h i = ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) * prim h i := by
  have hdvd0 : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ h 0 := by
    have h := Int.gcd_dvd_left (h 0) (h 1)
    rw [Int.gcd_eq_natAbs] at h
    exact h
  have hdvd1 : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ h 1 := by
    have h := Int.gcd_dvd_right (h 0) (h 1)
    rw [Int.gcd_eq_natAbs] at h
    exact h
  fin_cases i
  · exact (Int.mul_ediv_cancel' hdvd0).symm
  · exact (Int.mul_ediv_cancel' hdvd1).symm

/-- 乘积形式，方便改写。 -/
theorem h_mul_eq (h : Fin 2 → ℤ) (i : Fin 2) (x : ℤ) :
    h i * x = ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) * (prim h i * x) := by
  rw [h_eq_gcd_mul_prim h i]
  ring

/-- 原语部分的互素性。 -/
theorem isCoprime_prim {h : Fin 2 → ℤ} (hh : h ≠ 0) : IsCoprime (prim h 0) (prim h 1) := by
  have hg := gcd_pos_of_ne_zero hh
  have h1 : (h 0).gcd (h 1) = Nat.gcd (h 0).natAbs (h 1).natAbs := Int.gcd_eq_natAbs
  have hg' : 0 < (h 0).gcd (h 1) := by
    rw [h1]
    exact hg
  have h2 := Int.gcd_div_gcd_div_gcd (i := h 0) (j := h 1) hg'
  have h3 : prim h 0 = h 0 / ↑((h 0).gcd (h 1)) := by
    simp only [prim]
    rw [h1]
  have h4 : prim h 1 = h 1 / ↑((h 0).gcd (h 1)) := by
    simp only [prim]
    rw [h1]
  rw [Int.isCoprime_iff_gcd_eq_one, h3, h4]
  exact h2

/-- **逐 `h` 的纤维界**：`h ≠ 0` 时，解数 ≤ `M/max(|prim h₀|,|prim h₁|) + 1`。 -/
theorem fiber_le_gcd {h : Fin 2 → ℤ} (hh : h ≠ 0) (M : ℕ) (n : ℤ) :
    ((box2 (0 : ℤ) (M : ℤ)).filter
        (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n)).card
      ≤ M / max (prim h 0).natAbs (prim h 1).natAbs + 1 := by
  classical
  have hg := gcd_pos_of_ne_zero hh
  have hgZ : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast hg.ne'
  have hsum : ∀ m : Fin 2 → ℤ, h 0 * m 0 + h 1 * m 1
      = ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) * (prim h 0 * m 0 + prim h 1 * m 1) := by
    intro m
    rw [h_mul_eq h 0 (m 0), h_mul_eq h 1 (m 1)]
    ring
  by_cases hdvd : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ n
  · have hfilter : (box2 (0 : ℤ) (M : ℤ)).filter
          (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n)
        = (box2 (0 : ℤ) (M : ℤ)).filter
          (fun m : Fin 2 → ℤ =>
            prim h 0 * m 0 + prim h 1 * m 1 = n / ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ)) := by
      apply Finset.filter_congr
      intro m _
      rw [hsum m]
      constructor
      · intro hm
        have hmul : n = (prim h 0 * m 0 + prim h 1 * m 1)
            * ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) := by
          rw [← hm, mul_comm]
        exact (Int.ediv_eq_of_eq_mul_left hgZ hmul).symm
      · intro hm
        rw [hm]
        exact Int.mul_ediv_cancel' hdvd
    rw [hfilter]
    exact fiber_le (isCoprime_prim hh) M (n / ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ))
  · have hempty : (box2 (0 : ℤ) (M : ℤ)).filter
        (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ hm
      apply hdvd
      refine ⟨prim h 0 * m 0 + prim h 1 * m 1, ?_⟩
      rw [← hm, hsum m]
    rw [hempty]
    exact Nat.zero_le _

/-! ## `Σ 1/max(|a₀|,|a₁|) ≤ 8X` -/

/-- `box2 (-X) X` 的基数。 -/
theorem card_box2 (X : ℕ) : (box2 (-(X : ℤ)) (X : ℤ)).card = (2 * X + 1) ^ 2 := by
  rw [box2, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  have h : (X : ℤ) + 1 - (-(X : ℤ)) = 2 * (X : ℤ) + 1 := by ring
  rw [h]
  omega

/-- `a ∈ box2 (-X) X` ⟹ `|a i| ≤ X`。 -/
theorem abs_le_of_mem_box2 {X : ℕ} {a : Fin 2 → ℤ} (ha : a ∈ box2 (-(X : ℤ)) (X : ℤ))
    (i : Fin 2) : |a i| ≤ (X : ℤ) := by
  rw [box2, Fintype.mem_piFinset] at ha
  rw [abs_le]
  exact Finset.mem_Icc.mp (ha i)

/-- 反方向：`|a i| ≤ X` 对每个 `i` ⟹ `a ∈ box2 (-X) X`。 -/
theorem mem_box2_of_abs_le {X : ℕ} {a : Fin 2 → ℤ} (h : ∀ i, |a i| ≤ (X : ℤ)) :
    a ∈ box2 (-(X : ℤ)) (X : ℤ) := by
  rw [box2, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  exact abs_le.mp (h i)

/-- **核**：`Σ_{a ∈ [-X,X]², a≠0} 1/max(|a₀|,|a₁|) ≤ 8X`。 -/
theorem sum_inv_max_le (X : ℕ) :
    (∑ a ∈ (box2 (-(X : ℤ)) (X : ℤ)).filter (fun a : Fin 2 → ℤ => a ≠ 0),
        (1 : ℚ) / max (a 0).natAbs (a 1).natAbs) ≤ 8 * (X : ℚ) := by
  classical
  induction X with
  | zero =>
    simp only [Nat.cast_zero]
    have hempty : (box2 (-(0 : ℤ)) (0 : ℤ)).filter (fun a : Fin 2 → ℤ => a ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hne
      apply hne
      funext i
      have h := abs_le_of_mem_box2 ha i
      simp only [Nat.cast_zero] at h
      rw [abs_nonpos_iff] at h
      exact h
    rw [hempty, Finset.sum_empty]
    simp
  | succ n ih =>
    set Bn : Finset (Fin 2 → ℤ) := box2 (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ)) with hBn
    set Bo : Finset (Fin 2 → ℤ) := box2 (-(n : ℤ)) (n : ℤ) with hBo
    have hsub : Bo ⊆ Bn := by
      intro a ha
      refine mem_box2_of_abs_le (fun i => ?_)
      have h1 := abs_le_of_mem_box2 ha i
      have h2 : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by push_cast; linarith
      linarith
    have hzero : (0 : Fin 2 → ℤ) ∈ Bo := by
      refine mem_box2_of_abs_le (fun i => ?_)
      simp
    -- shell 上 max = n+1
    have hshell : ∀ a ∈ Bn \ Bo, max (a 0).natAbs (a 1).natAbs = n + 1 := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      obtain ⟨haBn, haBo⟩ := ha
      have hle : ∀ i : Fin 2, (a i).natAbs ≤ n + 1 := by
        intro i
        have h1 := abs_le_of_mem_box2 haBn i
        have h2 : ((a i).natAbs : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs]
          exact h1
        exact_mod_cast h2
      have hex : ∃ i : Fin 2, (a i).natAbs = n + 1 := by
        by_contra hall
        apply haBo
        refine mem_box2_of_abs_le (fun i => ?_)
        have h1 : (a i).natAbs ≠ n + 1 := by
          intro hc
          exact hall ⟨i, hc⟩
        have hli := hle i
        have h2 : (a i).natAbs ≤ n := by omega
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h2
      obtain ⟨i, hi⟩ := hex
      have hmax1 : n + 1 ≤ max (a 0).natAbs (a 1).natAbs := by
        have h01 : i = 0 ∨ i = 1 := by
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h01 with h | h
        · rw [h] at hi
          rw [hi]
          exact le_max_left _ _
        · rw [h] at hi
          rw [hi]
          exact le_max_right _ _
      have hmax2 : max (a 0).natAbs (a 1).natAbs ≤ n + 1 := max_le (hle 0) (hle 1)
      omega
    -- 拆成旧盒子 + shell
    have hsubsetF : Bo.filter (fun a : Fin 2 → ℤ => a ≠ 0)
        ⊆ Bn.filter (fun a : Fin 2 → ℤ => a ≠ 0) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨hsub ha.1, ha.2⟩
    have hset : (Bn.filter (fun a : Fin 2 → ℤ => a ≠ 0))
          \ (Bo.filter (fun a : Fin 2 → ℤ => a ≠ 0)) = Bn \ Bo := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, hne⟩, h2⟩
        refine ⟨h1, ?_⟩
        intro hbo
        exact h2 ⟨hbo, hne⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, fun hc => h2 hc.1⟩
        intro h0
        apply h2
        rw [h0]
        exact hzero
    have hsplit : (∑ a ∈ Bn.filter (fun a : Fin 2 → ℤ => a ≠ 0),
          (1 : ℚ) / max (a 0).natAbs (a 1).natAbs)
        = (∑ a ∈ Bo.filter (fun a : Fin 2 → ℤ => a ≠ 0),
            (1 : ℚ) / max (a 0).natAbs (a 1).natAbs)
          + ∑ a ∈ Bn \ Bo, (1 : ℚ) / max (a 0).natAbs (a 1).natAbs := by
      have hs := Finset.sum_sdiff hsubsetF
        (f := fun a : Fin 2 → ℤ => (1 : ℚ) / max (a 0).natAbs (a 1).natAbs)
      rw [hset] at hs
      linarith [hs]
    rw [hsplit]
    -- shell 上和 = card · 1/(n+1)
    have hshellsum : (∑ a ∈ Bn \ Bo, (1 : ℚ) / max (a 0).natAbs (a 1).natAbs)
        = ((Bn \ Bo).card : ℚ) * (1 / ((n + 1 : ℕ) : ℚ)) := by
      have hconst : ∀ a ∈ Bn \ Bo, (1 : ℚ) / max (a 0).natAbs (a 1).natAbs
          = 1 / ((n + 1 : ℕ) : ℚ) := by
        intro a ha
        rw [hshell a ha]
      rw [Finset.sum_congr rfl hconst]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hshellsum]
    have hcardNat : (Bn \ Bo).card = (2 * (n + 1) + 1) ^ 2 - (2 * n + 1) ^ 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hBn, hBo, card_box2, card_box2]
    have hcard : ((Bn \ Bo).card : ℚ)
        = (2 * ((n + 1 : ℕ) : ℚ) + 1) ^ 2 - (2 * ((n : ℕ) : ℚ) + 1) ^ 2 := by
      rw [hcardNat]
      have hle : (2 * n + 1) ^ 2 ≤ (2 * (n + 1) + 1) ^ 2 := by
        apply Nat.pow_le_pow_left
        omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hcard]
    have hkey : ((2 * ((n + 1 : ℕ) : ℚ) + 1) ^ 2 - (2 * ((n : ℕ) : ℚ) + 1) ^ 2)
        * (1 / ((n + 1 : ℕ) : ℚ)) = 8 := by
      have h1 : ((2 * ((n + 1 : ℕ) : ℚ) + 1) ^ 2 - (2 * ((n : ℕ) : ℚ) + 1) ^ 2)
          = 8 * ((n + 1 : ℕ) : ℚ) := by
        push_cast
        ring
      rw [h1]
      have h2 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by
        have : (0 : ℕ) < n + 1 := Nat.succ_pos n
        exact_mod_cast this.ne'
      field_simp
    rw [hkey]
    have hcast2 : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [← hcast2]
    linarith

/-! ## 按 `gcd` 重索引 -/

/-- 除数条件：`gcd(h₀,h₁) ∣ n`。 -/
def gcond (n : ℤ) (h : Fin 2 → ℤ) : Prop :=
  ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ n

instance (n : ℤ) : DecidablePred (gcond n) := fun h => Int.decidableDvd _ _

/-- `gcd(h₀,h₁) ≤ H`（`h` 在盒子里且非零）。 -/
theorem gcd_le_of_mem_box2 {H : ℕ} {h : Fin 2 → ℤ}
    (hbox : h ∈ box2 (-(H : ℤ)) (H : ℤ)) (hne : h ≠ 0) :
    Nat.gcd (h 0).natAbs (h 1).natAbs ≤ H := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, h i ≠ 0 := by
    by_contra hall
    apply hne
    funext i
    by_contra hc
    exact hall ⟨i, hc⟩
  have hdvd0 : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ h 0 := by
    have h := Int.gcd_dvd_left (h 0) (h 1)
    rwa [Int.gcd_eq_natAbs] at h
  have hdvd1 : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ h 1 := by
    have h := Int.gcd_dvd_right (h 0) (h 1)
    rwa [Int.gcd_eq_natAbs] at h
  have hdvd : Nat.gcd (h 0).natAbs (h 1).natAbs ∣ (h i).natAbs := by
    fin_cases i
    · rw [← Int.natCast_dvd]
      exact hdvd0
    · rw [← Int.natCast_dvd]
      exact hdvd1
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hdvd
  have h2 := abs_le_of_mem_box2 hbox i
  rw [Int.abs_eq_natAbs] at h2
  have h3 : (h i).natAbs ≤ H := by exact_mod_cast h2
  linarith

/-- **gcd 重索引**：`Σ_{h≠0, gcd|n} 1/max(|prim h|) ≤ 8H·σ₋₁(|n|)`。 -/
theorem sum_inv_prim_le {n : ℤ} (hn : n ≠ 0) (H : ℕ) :
    (∑ h ∈ (box2 (-(H : ℤ)) (H : ℤ)).filter (fun h : Fin 2 → ℤ => h ≠ 0 ∧ gcond n h),
        (1 : ℚ) / max (prim h 0).natAbs (prim h 1).natAbs)
      ≤ 8 * (H : ℚ) * sigmaMinusOne n.natAbs := by
  classical
  set S := (box2 (-(H : ℤ)) (H : ℤ)).filter (fun h : Fin 2 → ℤ => h ≠ 0 ∧ gcond n h) with hS
  set 𝔽 : (Σ g : ℕ, Fin 2 → ℤ) → ℚ :=
    fun y => (1 : ℚ) / max (y.2 0).natAbs (y.2 1).natAbs with h𝔽
  set Φ : (Fin 2 → ℤ) → (Σ g : ℕ, Fin 2 → ℤ) :=
    fun h => ⟨Nat.gcd (h 0).natAbs (h 1).natAbs, prim h⟩ with hΦ
  set s : Finset ℕ := (Finset.Icc 1 H).filter (fun g => g ∣ n.natAbs) with hs
  set T : Finset (Σ g : ℕ, Fin 2 → ℤ) := s.sigma (fun g =>
      (box2 (-(((H / g : ℕ) : ℤ))) (((H / g : ℕ) : ℤ))).filter (fun a => a ≠ 0)) with hT
  -- 单射
  have hinj : ∀ h ∈ S, ∀ h' ∈ S, Φ h = Φ h' → h = h' := by
    intro h _ h' _ heq
    have hg : Nat.gcd (h 0).natAbs (h 1).natAbs = Nat.gcd (h' 0).natAbs (h' 1).natAbs :=
      congrArg Sigma.fst heq
    have hp : prim h = prim h' := congrArg Sigma.snd heq
    funext i
    calc h i = ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) * prim h i :=
          h_eq_gcd_mul_prim h i
      _ = ((Nat.gcd (h' 0).natAbs (h' 1).natAbs : ℕ) : ℤ) * prim h' i := by rw [hg, hp]
      _ = h' i := (h_eq_gcd_mul_prim h' i).symm
  -- 像落在 T 中
  have hmap : ∀ h ∈ S, Φ h ∈ T := by
    intro h hh
    rw [hS, Finset.mem_filter] at hh
    obtain ⟨hbox, hne, hcond⟩ := hh
    have hgpos := gcd_pos_of_ne_zero hne
    have hgnat : Nat.gcd (h 0).natAbs (h 1).natAbs ∣ n.natAbs := by
      rw [← Int.natCast_dvd]
      exact hcond
    rw [hT, Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [hs, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hgpos, gcd_le_of_mem_box2 hbox hne⟩, hgnat⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine mem_box2_of_abs_le (fun i => ?_)
        have hnat : (h i).natAbs = Nat.gcd (h 0).natAbs (h 1).natAbs * (prim h i).natAbs := by
          rw [h_eq_gcd_mul_prim h i, Int.natAbs_mul]
          simp
        have hleH : (h i).natAbs ≤ H := by
          have h1 := abs_le_of_mem_box2 hbox i
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
        have hdiv : (prim h i).natAbs ≤ H / Nat.gcd (h 0).natAbs (h 1).natAbs := by
          rw [Nat.le_div_iff_mul_le hgpos, mul_comm, ← hnat]
          exact hleH
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hdiv
      · intro hp0
        apply hne
        funext i
        have hpi : prim h i = 0 := congrFun hp0 i
        rw [h_eq_gcd_mul_prim h i, hpi]
        simp
  -- 求和
  have hsum1 : (∑ h ∈ S, 𝔽 (Φ h)) = ∑ y ∈ S.image Φ, 𝔽 y :=
    (Finset.sum_image (f := 𝔽) (g := Φ) hinj).symm
  have hsum2 : (∑ y ∈ S.image Φ, 𝔽 y) ≤ ∑ y ∈ T, 𝔽 y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => ?_)
    · intro y hy
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
      exact hmap h hh
    · positivity
  have hsum3 : (∑ y ∈ T, 𝔽 y)
      = ∑ g ∈ s, ∑ a ∈ (box2 (-(((H / g : ℕ) : ℤ))) (((H / g : ℕ) : ℤ))).filter
          (fun a : Fin 2 → ℤ => a ≠ 0), (1 : ℚ) / max (a 0).natAbs (a 1).natAbs := by
    rw [hT, Finset.sum_sigma]
  -- 逐 g 用 sum_inv_max_le
  have hstep : ∀ g ∈ s, (∑ a ∈ (box2 (-(((H / g : ℕ) : ℤ))) (((H / g : ℕ) : ℤ))).filter
        (fun a : Fin 2 → ℤ => a ≠ 0), (1 : ℚ) / max (a 0).natAbs (a 1).natAbs)
      ≤ 8 * ((H / g : ℕ) : ℚ) := by
    intro g _
    exact sum_inv_max_le (H / g)
  have htotal : (∑ g ∈ s, ∑ a ∈ (box2 (-(((H / g : ℕ) : ℤ))) (((H / g : ℕ) : ℤ))).filter
        (fun a : Fin 2 → ℤ => a ≠ 0), (1 : ℚ) / max (a 0).natAbs (a 1).natAbs)
      ≤ 8 * (H : ℚ) * (∑ g ∈ s, (1 : ℚ) / (g : ℚ)) := by
    calc (∑ g ∈ s, ∑ a ∈ (box2 (-(((H / g : ℕ) : ℤ))) (((H / g : ℕ) : ℤ))).filter
          (fun a : Fin 2 → ℤ => a ≠ 0), (1 : ℚ) / max (a 0).natAbs (a 1).natAbs)
        ≤ ∑ g ∈ s, 8 * ((H / g : ℕ) : ℚ) := Finset.sum_le_sum hstep
      _ ≤ ∑ g ∈ s, 8 * ((H : ℚ) / (g : ℚ)) := by
          refine Finset.sum_le_sum (fun g _ => ?_)
          have := Nat.cast_div_le (α := ℚ) (m := H) (n := g)
          nlinarith
      _ = 8 * (H : ℚ) * (∑ g ∈ s, (1 : ℚ) / (g : ℚ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [mul_one_div]
          ring
  -- σ₋₁ 对接
  have hnn : (n.natAbs : ℕ) ≠ 0 := by
    intro h
    exact hn (Int.natAbs_eq_zero.mp h)
  have hsigma : (∑ g ∈ s, (1 : ℚ) / (g : ℚ)) ≤ sigmaMinusOne n.natAbs := by
    unfold sigmaMinusOne
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => by positivity)
    intro g hg
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hg
    exact Nat.mem_divisors.mpr ⟨hg.2, hnn⟩
  calc (∑ h ∈ S, 𝔽 (Φ h)) = ∑ y ∈ S.image Φ, 𝔽 y := hsum1
    _ ≤ ∑ y ∈ T, 𝔽 y := hsum2
    _ = _ := hsum3
    _ ≤ 8 * (H : ℚ) * (∑ g ∈ s, (1 : ℚ) / (g : ℚ)) := htotal
    _ ≤ 8 * (H : ℚ) * sigmaMinusOne n.natAbs := by
        have hH : (0 : ℚ) ≤ 8 * (H : ℚ) := by positivity
        exact mul_le_mul_of_nonneg_left hsigma hH

/-! ## Lemma 3：`Q ≤ 4H(H+1) + 8HM·σ₋₁` -/

/-- `g ∤ n` 时纤维为空。 -/
theorem fiber_eq_zero_of_not_gcond {h : Fin 2 → ℤ} {n : ℤ} (_hne : h ≠ 0)
    (hc : ¬ gcond n h) (M : ℕ) :
    ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n)).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hm
  apply hc
  have hsum : ∀ m : Fin 2 → ℤ, h 0 * m 0 + h 1 * m 1
      = ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) * (prim h 0 * m 0 + prim h 1 * m 1) := by
    intro m
    rw [h_mul_eq h 0 (m 0), h_mul_eq h 1 (m 1)]
    ring
  refine ⟨prim h 0 * m 0 + prim h 1 * m 1, ?_⟩
  rw [← hm, hsum m]

/-- `h = 0` 时纤维为空（`n ≠ 0`）。 -/
theorem fiber_zero_eq_zero {n : ℤ} (hn : n ≠ 0) (M : ℕ) :
    ((box2 (0 : ℤ) (M : ℤ)).filter
        (fun m : Fin 2 → ℤ => (0 : Fin 2 → ℤ) 0 * m 0 + (0 : Fin 2 → ℤ) 1 * m 1 = n)).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hm
  apply hn
  simpa using hm.symm

/-- **Lemma 3（本项目的版本）**：`Q ≤ 4H(H+1) + 8HM·σ₋₁(|n|)`（`n ≠ 0`）。 -/
theorem Q_le_sigma (H M : ℕ) {n : ℤ} (hn : n ≠ 0) :
    (Q H M n : ℚ) ≤ 4 * (H : ℚ) * ((H : ℚ) + 1)
      + 8 * (H : ℚ) * (M : ℚ) * sigmaMinusOne n.natAbs := by
  classical
  set B : Finset (Fin 2 → ℤ) := box2 (-(H : ℤ)) (H : ℤ) with hB
  set D : Finset (Fin 2 → ℤ) := box2 (0 : ℤ) (M : ℤ) with hD
  set F : (Fin 2 → ℤ) → ℕ :=
    fun h => (D.filter (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n)).card with hF
  set Sf : Finset (Fin 2 → ℤ) := B.filter (fun h : Fin 2 → ℤ => h ≠ 0 ∧ gcond n h) with hSf
  have hQ : Q H M n = ∑ h ∈ B, F h := Q_eq_sum_fiber H M n
  -- 去掉 h = 0
  have h1 : (∑ h ∈ B, F h) = ∑ h ∈ B.filter (fun h : Fin 2 → ℤ => h ≠ 0), F h := by
    have hzero : F 0 = 0 := by
      rw [hF]
      exact fiber_zero_eq_zero hn M
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro h hB hnotmem
    by_cases h0 : h = 0
    · rw [h0]
      exact hzero
    · exact absurd (by rw [Finset.mem_filter]; exact ⟨hB, h0⟩) hnotmem
  -- 去掉 g ∤ n 的项
  have h2 : (∑ h ∈ B.filter (fun h : Fin 2 → ℤ => h ≠ 0), F h) = ∑ h ∈ Sf, F h := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨hh.1, hh.2.1⟩
    · intro h hh hnotmem
      rw [Finset.mem_filter] at hh
      obtain ⟨hB, hne⟩ := hh
      have hc : ¬ gcond n h := by
        intro hc'
        exact hnotmem (by rw [hSf, Finset.mem_filter]; exact ⟨hB, hne, hc'⟩)
      rw [hF]
      exact fiber_eq_zero_of_not_gcond hne hc M
  -- 逐项界
  have h3 : ((∑ h ∈ Sf, F h : ℕ) : ℚ) ≤ ∑ h ∈ Sf,
      ((M : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)) + 1) := by
    push_cast
    refine Finset.sum_le_sum (fun h hh => ?_)
    rw [hSf, Finset.mem_filter] at hh
    obtain ⟨-, hne, -⟩ := hh
    have hb := fiber_le_gcd hne M n
    rw [← hD] at hb
    rw [hF]
    have hcast : ((D.filter (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n)).card : ℚ) ≤
        ((M / max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ) + 1 := by
      exact_mod_cast hb
    refine le_trans hcast ?_
    have hdiv : (↑(M / max (prim h 0).natAbs (prim h 1).natAbs) : ℚ) ≤
        (M : ℚ) / max (↑(prim h 0).natAbs) (↑(prim h 1).natAbs) := by
      have h := Nat.cast_div_le (α := ℚ) (m := M)
        (n := max (prim h 0).natAbs (prim h 1).natAbs)
      rwa [Nat.cast_max] at h
    linarith [hcast, hdiv]
  -- 拆成 M·Σ1/max + Σ1
  have h4 : (∑ h ∈ Sf, ((M : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)) + 1))
      = (M : ℚ) * (∑ h ∈ Sf,
          (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
        + (∑ h ∈ Sf, (1 : ℚ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [mul_one_div]
  have h5 : (∑ h ∈ Sf, (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
      ≤ 8 * (H : ℚ) * sigmaMinusOne n.natAbs := by
    rw [hSf, hB]
    exact sum_inv_prim_le hn H
  have h6 : (∑ h ∈ Sf, (1 : ℚ)) ≤ 4 * (H : ℚ) * ((H : ℚ) + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : Sf.card ≤ 4 * H * (H + 1) := by
      have hsub : Sf ⊆ B.filter (fun h : Fin 2 → ℤ => h ≠ 0) := by
        intro h hh
        rw [hSf, Finset.mem_filter] at hh
        exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1⟩
      have hc1 : Sf.card ≤ (B.filter (fun h : Fin 2 → ℤ => h ≠ 0)).card :=
        Finset.card_le_card hsub
      rw [hB, card_box2_ne_zero H] at hc1
      refine le_trans hc1 ?_
      have hsq : (2 * H + 1) ^ 2 = 4 * H * (H + 1) + 1 := by ring
      rw [hsq, Nat.add_sub_cancel]
    exact_mod_cast hcard
  calc (Q H M n : ℚ) = ((∑ h ∈ Sf, F h : ℕ) : ℚ) := by rw [hQ, h1, h2]
    _ ≤ ∑ h ∈ Sf, ((M : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)) + 1) := h3
    _ = (M : ℚ) * (∑ h ∈ Sf,
          (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
        + (∑ h ∈ Sf, (1 : ℚ)) := h4
    _ ≤ (M : ℚ) * (8 * (H : ℚ) * sigmaMinusOne n.natAbs)
        + 4 * (H : ℚ) * ((H : ℚ) + 1) := by
        have hM : (0 : ℚ) ≤ (M : ℚ) := by positivity
        have hMA : (M : ℚ) * (∑ h ∈ Sf,
            (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
            ≤ (M : ℚ) * (8 * (H : ℚ) * sigmaMinusOne n.natAbs) :=
          mul_le_mul_of_nonneg_left h5 hM
        linarith [hMA, h6]
    _ = 4 * (H : ℚ) * ((H : ℚ) + 1)
        + 8 * (H : ℚ) * (M : ℚ) * sigmaMinusOne n.natAbs := by ring

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringLemma7.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringLemma7
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringLemma7
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringLemma7.lean#L1-L607
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/


/-!
# Lemma 7（Jameson）：`h₁,…,h₄` 全部非零的解数界

Weyl 归纳需要的是「`hᵢ ≠ 0`」版本的八次矩计数：

```text
N(H, M) = #{(h, m) : hᵢ ∈ [-H,H]\{0}, mᵢ ∈ [0,M], Σ hᵢmᵢ = 0} ≤ C·(HM)³
```

本文件把它化归为 `q₇` 的平方和（Fubini），再用 Lemma 3 + Lemma 6 逐项估计。
零点的项用「`h ≠ 0` 排除 `(0,0)`」单独算，不给 `(M+1)²`。
-/

open Finset

namespace Waring

/-- Reindex a sum on the positive integer interval by natural numbers. -/
private theorem sum_int_Icc_eq_sum_nat_Icc (K : ℕ) (f : ℕ → ℚ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), f n.natAbs) = ∑ m ∈ Finset.Icc 1 K, f m := by
  have hmap : (Finset.Icc 1 K).map (Nat.castEmbedding : ℕ ↪ ℤ) =
      Finset.Icc (1 : ℤ) (K : ℤ) := by
    rw [Finset.map_eq_image]
    exact Finset.coe_injective (by simpa using Nat.image_cast_int_Icc 1 K)
  rw [← hmap, Finset.sum_map]
  simp

/-! ## 非零 `h` 的二元盒子 -/

/-- `h ∈ [−H,H]² \ {0}`。 -/
noncomputable def box2nz (H : ℕ) : Finset (Fin 2 → ℤ) :=
  (box2 (-(H : ℤ)) (H : ℤ)).erase 0

/-- 原点属于 `box2 (−H) H`。 -/
theorem zero_mem_box2 (H : ℕ) : (0 : Fin 2 → ℤ) ∈ box2 (-(H : ℤ)) (H : ℤ) :=
  mem_box2_of_abs_le (fun _ => by simp)

/-- `box2nz H` 的基数：`(2H+1)² − 1 = 4H(H+1)`。 -/
theorem card_box2nz (H : ℕ) : (box2nz H).card = 4 * H * (H + 1) := by
  rw [box2nz, Finset.card_erase_of_mem (zero_mem_box2 H), card_box2]
  have hsq : (2 * H + 1) ^ 2 = 4 * H * (H + 1) + 1 := by ring
  rw [hsq, Nat.add_sub_cancel]

/-- `box2nz` 的成员刻画。 -/
theorem mem_box2nz {H : ℕ} {h : Fin 2 → ℤ} :
    h ∈ box2nz H ↔ h ≠ 0 ∧ ∀ i, |h i| ≤ (H : ℤ) := by
  rw [box2nz, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨hne, fun i => abs_le_of_mem_box2 hmem i⟩
  · rintro ⟨hne, hle⟩
    exact ⟨hne, mem_box2_of_abs_le hle⟩

/-- `h ↦ −h` 保持 `box2nz`。 -/
theorem neg_mem_box2nz {H : ℕ} {h : Fin 2 → ℤ} (hh : h ∈ box2nz H) : -h ∈ box2nz H := by
  rw [mem_box2nz] at hh ⊢
  refine ⟨neg_ne_zero.mpr hh.1, fun i => ?_⟩
  simpa using hh.2 i

/-! ## `q₇`：`h ≠ 0` 的二元部分和 -/

/-- `h ∈ [−H,H]²\{0}`、`m ∈ [0,M]²` 里 `h₀m₀ + h₁m₁ = n` 的解数。 -/
noncomputable def Q7 (H M : ℕ) (n : ℤ) : ℕ :=
  (((box2nz H).product (box2 (0 : ℤ) (M : ℤ))).filter
    (fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => x.1 0 * x.2 0 + x.1 1 * x.2 1 = n)).card

/-- **擦除只会减少计数**：`q₇(n) ≤ Q(n)`。 -/
theorem Q7_le_Q (H M : ℕ) (n : ℤ) : Q7 H M n ≤ Q H M n := by
  classical
  unfold Q7 Q box2nz
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_product.mpr
    ⟨Finset.mem_of_mem_erase (Finset.mem_product.mp hx.1).1, (Finset.mem_product.mp hx.1).2⟩, hx.2⟩

/-- **Lemma 3 的 `q₇` 版**：`q₇(n) ≤ 4H(H+1) + 8HM·σ₋₁(|n|)`（`n ≠ 0`）。 -/
theorem Q7_le_sigma (H M : ℕ) {n : ℤ} (hn : n ≠ 0) :
    (Q7 H M n : ℚ) ≤ 4 * (H : ℚ) * ((H : ℚ) + 1)
      + 8 * (H : ℚ) * (M : ℚ) * sigmaMinusOne n.natAbs := by
  refine le_trans ?_ (Q_le_sigma H M hn)
  have h := Q7_le_Q H M n
  have h' : ((Q7 H M n : ℕ) : ℚ) ≤ ((Q H M n : ℕ) : ℚ) := by exact_mod_cast h
  exact h'

/-- `q₇` 按 `h` 拆成纤维的卡片和。 -/
theorem Q7_eq_sum_fiber (H M : ℕ) (n : ℤ) :
    Q7 H M n = ∑ h ∈ box2nz H,
        ((box2 (0 : ℤ) (M : ℤ)).filter
          (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = n)).card := by
  classical
  rw [Q7, Finset.card_filter]
  rw [show (∑ i ∈ (box2nz H).product (box2 (0 : ℤ) (M : ℤ)),
        (if i.1 0 * i.2 0 + i.1 1 * i.2 1 = n then (1 : ℕ) else 0))
      = ∑ h ∈ box2nz H, ∑ m ∈ box2 (0 : ℤ) (M : ℤ),
        (if h 0 * m 0 + h 1 * m 1 = n then (1 : ℕ) else 0) from
    Finset.sum_product (box2nz H) (box2 (0 : ℤ) (M : ℤ))
      (fun i : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
        if i.1 0 * i.2 0 + i.1 1 * i.2 1 = n then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.card_filter]

/-- **零点的界**：`q₇(0) ≤ 4H(H+1)(M+1)`（`h ≠ 0` 时每个纤维 ≤ `M+1`）。 -/
theorem Q7_zero_le (H M : ℕ) : Q7 H M 0 ≤ 4 * H * (H + 1) * (M + 1) := by
  classical
  rw [Q7_eq_sum_fiber]
  have hterm : ∀ h ∈ box2nz H,
      ((box2 (0 : ℤ) (M : ℤ)).filter
        (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = 0)).card ≤ M + 1 := by
    intro h hh
    have hne : h ≠ 0 := (mem_box2nz.mp hh).1
    have hb := fiber_le_gcd hne M 0
    refine le_trans hb ?_
    have hle : M / max (prim h 0).natAbs (prim h 1).natAbs ≤ M := Nat.div_le_self M _
    omega
  calc (∑ h ∈ box2nz H,
        ((box2 (0 : ℤ) (M : ℤ)).filter
          (fun m : Fin 2 → ℤ => h 0 * m 0 + h 1 * m 1 = 0)).card)
      ≤ ∑ _h ∈ box2nz H, (M + 1) := Finset.sum_le_sum hterm
    _ = (box2nz H).card * (M + 1) := by
        rw [Finset.sum_const]
        simp
    _ = 4 * H * (H + 1) * (M + 1) := by rw [card_box2nz]

/-- **`q₇` 的对称性**：`q₇(−n) = q₇(n)`。 -/
theorem Q7_neg (H M : ℕ) (n : ℤ) : Q7 H M (-n) = Q7 H M n := by
  classical
  unfold Q7
  set B : Finset (Fin 2 → ℤ) := box2nz H with hB
  set C : Finset (Fin 2 → ℤ) := box2 (0 : ℤ) (M : ℤ) with hC
  have hBneg : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    rw [hB] at hx ⊢
    exact neg_mem_box2nz hx
  have hmap : ∀ x ∈ (B.product C).filter
      (fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => x.1 0 * x.2 0 + x.1 1 * x.2 1 = -n),
      negFst x ∈ (B.product C).filter
        (fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => x.1 0 * x.2 0 + x.1 1 * x.2 1 = n) := by
    intro x hx
    obtain ⟨x1, x2⟩ := x
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hxeq⟩ := hx
    have hx1 : x1 ∈ B := ((Finset.mem_product).mp hxS).1
    have hx2 : x2 ∈ C := ((Finset.mem_product).mp hxS).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hBneg x1 hx1, hx2⟩, ?_⟩
    simp only [negFst, Pi.neg_apply] at hxeq ⊢
    linarith
  refine Finset.card_bij (fun x _ => negFst x) hmap ?_ ?_
  · intro x _ y _ hxy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only [negFst, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have : x1 = y1 := by
      funext i
      have := congrFun h1 i
      simp only [Pi.neg_apply] at this
      omega
    rw [this, h2]
  · intro y hy
    obtain ⟨y1, y2⟩ := y
    rw [Finset.mem_filter] at hy
    obtain ⟨hyS, hyeq⟩ := hy
    have hy1 : y1 ∈ B := ((Finset.mem_product).mp hyS).1
    have hy2 : y2 ∈ C := ((Finset.mem_product).mp hyS).2
    refine ⟨(-y1, y2), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hBneg y1 hy1, hy2⟩, ?_⟩
      simp only [Pi.neg_apply] at hyeq ⊢
      linarith
    · simp [negFst]

/-! ## Fubini：`Σ_n q₇(n)²` 等于四元计数 -/

/-- `q₇` 的索引盒子。 -/
noncomputable def Pbox7 (H M : ℕ) : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  (box2nz H).product (box2 (0 : ℤ) (M : ℤ))

/-- `q₇` 是 `Pbox7` 的水平层。 -/
theorem Q7_eq_Pbox7 (H M : ℕ) (n : ℤ) :
    Q7 H M n = ((Pbox7 H M).filter (fun p => Aval p = n)).card := rfl

/-- `Pbox7` 里 `|Aval p| ≤ 2HM`。 -/
theorem Aval_bound7 {H M : ℕ} {p : (Fin 2 → ℤ) × (Fin 2 → ℤ)} (hp : p ∈ Pbox7 H M) :
    |Aval p| ≤ 2 * (H : ℤ) * (M : ℤ) := by
  have hp1 : p.1 ∈ box2nz H := (Finset.mem_product.mp hp).1
  have hp2 : p.2 ∈ box2 (0 : ℤ) (M : ℤ) := (Finset.mem_product.mp hp).2
  rw [mem_box2nz] at hp1
  rw [box2, Fintype.mem_piFinset] at hp2
  have hb1 : |p.1 0| ≤ (H : ℤ) := hp1.2 0
  have hb2 : |p.1 1| ≤ (H : ℤ) := hp1.2 1
  have hb3 : |p.2 0| ≤ (M : ℤ) := by
    have := Finset.mem_Icc.mp (hp2 0)
    rw [abs_of_nonneg this.1]; exact this.2
  have hb4 : |p.2 1| ≤ (M : ℤ) := by
    have := Finset.mem_Icc.mp (hp2 1)
    rw [abs_of_nonneg this.1]; exact this.2
  unfold Aval
  calc |p.1 0 * p.2 0 + p.1 1 * p.2 1|
      ≤ |p.1 0 * p.2 0| + |p.1 1 * p.2 1| := abs_add_le _ _
    _ = |p.1 0| * |p.2 0| + |p.1 1| * |p.2 1| := by rw [abs_mul, abs_mul]
    _ ≤ (H : ℤ) * (M : ℤ) + (H : ℤ) * (M : ℤ) := by
        have h1 := mul_le_mul hb1 hb3 (abs_nonneg _) (by positivity : (0:ℤ) ≤ H)
        have h2 := mul_le_mul hb2 hb4 (abs_nonneg _) (by positivity : (0:ℤ) ≤ H)
        linarith
    _ = 2 * (H : ℤ) * (M : ℤ) := by ring

/-- 两个 `Pbox7` 块的和为零的计数。 -/
noncomputable def count7 (H M : ℕ) : ℕ :=
  (((Pbox7 H M).product (Pbox7 H M)).filter (fun pq => Aval pq.1 + Aval pq.2 = 0)).card

/-- **Fubini 分解**：`count7 = Σ_n q₇(n)·q₇(−n)`。 -/
theorem count7_eq_sum (H M : ℕ) :
    count7 H M = ∑ n ∈ Finset.Icc (-(2 * (H : ℤ) * (M : ℤ))) (2 * (H : ℤ) * (M : ℤ)),
      Q7 H M n * Q7 H M (-n) := by
  classical
  have hstep1 : count7 H M = ∑ p ∈ Pbox7 H M, Q7 H M (-(Aval p)) := by
    rw [count7, Finset.card_filter]
    rw [show (∑ i ∈ (Pbox7 H M).product (Pbox7 H M),
        (if Aval i.1 + Aval i.2 = 0 then (1 : ℕ) else 0))
        = ∑ p ∈ Pbox7 H M, ∑ q ∈ Pbox7 H M,
            (if Aval p + Aval q = 0 then (1 : ℕ) else 0) from
      Finset.sum_product (Pbox7 H M) (Pbox7 H M)
        (fun i => if Aval i.1 + Aval i.2 = 0 then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl ?_
    intro p _
    have hc : (Pbox7 H M).filter (fun q => Aval p + Aval q = 0)
        = (Pbox7 H M).filter (fun q => Aval q = -(Aval p)) := by
      apply Finset.filter_congr
      intro q _
      constructor <;> intro h <;> linarith
    rw [← Finset.card_filter, hc, ← Q7_eq_Pbox7]
  rw [hstep1]
  have hpoint : ∀ p ∈ Pbox7 H M, Q7 H M (-(Aval p))
      = ∑ n ∈ Finset.Icc (-(2 * (H : ℤ) * (M : ℤ))) (2 * (H : ℤ) * (M : ℤ)),
          (if Aval p = n then Q7 H M (-n) else 0) := by
    intro p hp
    rw [Finset.sum_ite_eq]
    rw [if_pos]
    · rw [Finset.mem_Icc]
      have h := Aval_bound7 hp
      rw [abs_le] at h
      exact h
  rw [Finset.sum_congr rfl (fun p hp => hpoint p hp)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← Q7_eq_Pbox7]
  push_cast
  ring

/-- `count7 = Σ_n q₇(n)²`。 -/
theorem count7_eq_sum_sq (H M : ℕ) :
    count7 H M = ∑ n ∈ Finset.Icc (-(2 * (H : ℤ) * (M : ℤ))) (2 * (H : ℤ) * (M : ℤ)),
      Q7 H M n ^ 2 := by
  rw [count7_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Q7_neg]
  ring

/-! ## 四元盒子：`hᵢ ≠ 0` -/

/-- `hᵢ ∈ [−H,H]\{0}` 的四元盒子。 -/
noncomputable def hBox7 (H : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0)

/-- `mᵢ ∈ [0,M]` 的四元盒子。 -/
noncomputable def mBox7 (M : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (0 : ℤ) (M : ℤ))

/-- Lemma 7 的左端。 -/
noncomputable def hmCount7 (H M : ℕ) : ℕ :=
  (((hBox7 H).product (mBox7 M)).filter
    (fun hm => (∑ i : Fin 4, hm.1 i * hm.2 i) = 0)).card

/-- `hBox7` 的成员刻画。 -/
theorem mem_hBox7 {H : ℕ} {h : Fin 4 → ℤ} :
    h ∈ hBox7 H ↔ ∀ i, h i ≠ 0 ∧ -(H : ℤ) ≤ h i ∧ h i ≤ (H : ℤ) := by
  rw [hBox7, Fintype.mem_piFinset]
  constructor
  · intro hh i
    have hi := hh i
    rw [Finset.mem_erase, Finset.mem_Icc] at hi
    exact ⟨hi.1, hi.2.1, hi.2.2⟩
  · intro hh i
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨(hh i).1, (hh i).2.1, (hh i).2.2⟩

/-- `mBox7` 的成员刻画。 -/
theorem mem_mBox7 {M : ℕ} {m : Fin 4 → ℤ} :
    m ∈ mBox7 M ↔ ∀ i, (0 : ℤ) ≤ m i ∧ m i ≤ (M : ℤ) := by
  rw [mBox7, Fintype.mem_piFinset]
  constructor
  · intro hh i
    exact Finset.mem_Icc.mp (hh i)
  · intro hh i
    exact Finset.mem_Icc.mpr (hh i)

/-- `split4` 把 `hBox7` 的两半送回 `box2nz`。 -/
theorem split4_mem_box2nz {H : ℕ} {h : Fin 4 → ℤ} (hh : h ∈ hBox7 H) :
    (split4 h).1 ∈ box2nz H ∧ (split4 h).2 ∈ box2nz H := by
  have hh' := mem_hBox7.mp hh
  constructor
  · rw [mem_box2nz]
    refine ⟨?_, ?_⟩
    · intro h0
      have h00 : (split4 h).1 0 = 0 := by rw [h0]; rfl
      simp only [split4] at h00
      exact (hh' 0).1 h00
    · intro i
      have h1 : (split4 h).1 i = h ⟨i.val, by omega⟩ := rfl
      rw [h1, abs_le]
      exact ⟨(hh' _).2.1, (hh' _).2.2⟩
  · rw [mem_box2nz]
    refine ⟨?_, ?_⟩
    · intro h0
      have h20 : (split4 h).2 0 = 0 := by rw [h0]; rfl
      simp only [split4] at h20
      exact (hh' 2).1 h20
    · intro i
      have h1 : (split4 h).2 i = h ⟨i.val + 2, by omega⟩ := rfl
      rw [h1, abs_le]
      exact ⟨(hh' _).2.1, (hh' _).2.2⟩

/-- `split4` 把 `mBox7` 的两半送回 `box2`。 -/
theorem split4_mem_box2 {M : ℕ} {m : Fin 4 → ℤ} (hm : m ∈ mBox7 M) :
    (split4 m).1 ∈ box2 (0 : ℤ) (M : ℤ) ∧ (split4 m).2 ∈ box2 (0 : ℤ) (M : ℤ) := by
  have hm' := mem_mBox7.mp hm
  constructor
  · rw [box2, Fintype.mem_piFinset]
    intro i
    have h1 : (split4 m).1 i = m ⟨i.val, by omega⟩ := rfl
    rw [Finset.mem_Icc, h1]
    exact hm' _
  · rw [box2, Fintype.mem_piFinset]
    intro i
    have h1 : (split4 m).2 i = m ⟨i.val + 2, by omega⟩ := rfl
    rw [Finset.mem_Icc, h1]
    exact hm' _

/-- **对接**：`hmCount7 ≤ count7`。 -/
theorem hmCount7_le_count7 (H M : ℕ) : hmCount7 H M ≤ count7 H M := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun hm : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      (((split4 hm.1).1, (split4 hm.2).1), ((split4 hm.1).2, (split4 hm.2).2))) ?_ ?_
  · intro hm hhm
    rw [Finset.mem_coe, Finset.mem_filter] at hhm
    obtain ⟨hhmS, hhm0⟩ := hhm
    have hh : hm.1 ∈ hBox7 H := ((Finset.mem_product).mp hhmS).1
    have hm2 : hm.2 ∈ mBox7 M := ((Finset.mem_product).mp hhmS).2
    obtain ⟨hA, hB⟩ := split4_mem_box2nz hh
    obtain ⟨mA, mB⟩ := split4_mem_box2 hm2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hA, mA⟩,
      Finset.mem_product.mpr ⟨hB, mB⟩⟩, ?_⟩
    obtain ⟨e1, e2⟩ := split4_fst_val hm.1
    obtain ⟨e3, e4⟩ := split4_fst_val hm.2
    obtain ⟨e5, e6⟩ := split4_snd_val hm.1
    obtain ⟨e7, e8⟩ := split4_snd_val hm.2
    simp only [Aval, e1, e2, e3, e4, e5, e6, e7, e8]
    have hsum := hhm0
    rw [sum_fin4] at hsum
    linarith
  · intro x _ y _ hxy
    obtain ⟨h1, m1⟩ := x
    obtain ⟨h2, m2⟩ := y
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨hh1, hm1⟩, hh2, hm2⟩ := hxy
    have hsp1 : split4 h1 = split4 h2 := Prod.ext hh1 hh2
    have hsp2 : split4 m1 = split4 m2 := Prod.ext hm1 hm2
    rw [split4_injective hsp1, split4_injective hsp2]

/-! ## 常数账：正半边 `Σ_{1≤ n≤2HM} q₇(n)² ≤ 1408·(HM)³` -/

/-- `A = 4H(H+1) ≤ 8H²`（`H ≥ 1`）。 -/
theorem le_four_mul (H : ℕ) (hH : 1 ≤ H) :
    (4 : ℚ) * (H : ℚ) * ((H : ℚ) + 1) ≤ 8 * (H : ℚ) ^ 2 := by
  have h : (1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
  nlinarith

/-- **正半边的界**：`Σ_{n=1}^{2HM} q₇(n)² ≤ 1408·(HM)³`（`1 ≤ H ≤ M`）。 -/
theorem sum_Q7_sq_pos_le (H M : ℕ) (hH : 1 ≤ H) (hHM : H ≤ M) :
    (∑ n ∈ Finset.Icc (1 : ℤ) ((2 * H * M : ℕ) : ℤ), ((Q7 H M n : ℚ)) ^ 2)
      ≤ 1408 * ((H : ℚ) * (M : ℚ)) ^ 3 := by
  classical
  set K : ℕ := 2 * H * M with hK
  set A : ℚ := 4 * (H : ℚ) * ((H : ℚ) + 1) with hA
  set B : ℚ := 8 * (H : ℚ) * (M : ℚ) with hB
  have hA0 : (0 : ℚ) ≤ A := by rw [hA]; positivity
  have hB0 : (0 : ℚ) ≤ B := by rw [hB]; positivity
  have hHq : (1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
  have hHMq : (H : ℚ) ≤ (M : ℚ) := by exact_mod_cast hHM
  have hM0 : (0 : ℚ) ≤ (M : ℚ) := by positivity
  have hKQ : (K : ℚ) = 2 * (H : ℚ) * (M : ℚ) := by
    rw [hK]; push_cast; ring
  have hA_le : A ≤ 8 * (H : ℚ) ^ 2 := by rw [hA]; exact le_four_mul H hH
  have hA2 : A ^ 2 ≤ 64 * (H : ℚ) ^ 4 := by
    have h := pow_le_pow_left₀ hA0 hA_le 2
    calc A ^ 2 ≤ (8 * (H : ℚ) ^ 2) ^ 2 := h
      _ = 64 * (H : ℚ) ^ 4 := by ring
  -- 1) 逐项用 Lemma 3
  have hbound : (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), ((Q7 H M n : ℚ)) ^ 2)
      ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), (A + B * sigmaMinusOne n.natAbs) ^ 2 := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hq : (Q7 H M n : ℚ) ≤ A + B * sigmaMinusOne n.natAbs := by
      rw [hA, hB]
      exact Q7_le_sigma H M hn0
    exact pow_le_pow_left₀ (by positivity) hq 2
  -- 2) 展开
  have hexp : (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), (A + B * sigmaMinusOne n.natAbs) ^ 2)
      = (K : ℚ) * A ^ 2
        + 2 * A * B * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs)
        + B ^ 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs ^ 2) := by
    have hpt : ∀ n : ℤ, (A + B * sigmaMinusOne n.natAbs) ^ 2
        = A ^ 2 + 2 * A * B * sigmaMinusOne n.natAbs
          + B ^ 2 * sigmaMinusOne n.natAbs ^ 2 := fun n => by ring
    rw [Finset.sum_congr rfl (fun n _ => hpt n)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcardK : ((Finset.Icc (1 : ℤ) (K : ℤ)).card : ℚ) = (K : ℚ) := by
      rw [Int.card_Icc]
      simp
    have e1 : (∑ _n ∈ Finset.Icc (1 : ℤ) (K : ℤ), A ^ 2) = (K : ℚ) * A ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardK]
    have e2 : (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), 2 * A * B * sigmaMinusOne n.natAbs)
        = 2 * A * B * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs) := by
      rw [Finset.mul_sum]
    have e3 : (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), B ^ 2 * sigmaMinusOne n.natAbs ^ 2)
        = B ^ 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs ^ 2) := by
      rw [Finset.mul_sum]
    rw [e1, e2, e3]
  -- 3) Lemma 6 的两条界
  have hs1 : (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs) ≤ 2 * (K : ℚ) := by
    rw [sum_int_Icc_eq_sum_nat_Icc K (fun m => sigmaMinusOne m)]
    exact sum_sigmaMinusOne_le K
  have hs2 : (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs ^ 2) ≤ 6 * (K : ℚ) := by
    rw [sum_int_Icc_eq_sum_nat_Icc K (fun m => sigmaMinusOne m ^ 2)]
    exact sum_sigmaMinusOne_sq_le K
  -- 4) 代入
  have hm1 : 2 * A * B * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs)
      ≤ 2 * A * B * (2 * (K : ℚ)) :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hm2 : B ^ 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs ^ 2)
      ≤ B ^ 2 * (6 * (K : ℚ)) :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hK0 : (0 : ℚ) ≤ (K : ℚ) := by positivity
  -- 5) 常数账
  have hb1 : (K : ℚ) * A ^ 2 ≤ 128 * (H : ℚ) ^ 5 * (M : ℚ) := by
    have h1 : (K : ℚ) * A ^ 2 ≤ (K : ℚ) * (64 * (H : ℚ) ^ 4) :=
      mul_le_mul_of_nonneg_left hA2 hK0
    have h2 : (K : ℚ) * (64 * (H : ℚ) ^ 4) = 128 * (H : ℚ) ^ 5 * (M : ℚ) := by
      rw [hKQ]; ring
    linarith [h1, h2.le, h2.ge]
  have hmul1 : A * B ≤ (8 * (H : ℚ) ^ 2) * (8 * (H : ℚ) * (M : ℚ)) :=
    mul_le_mul hA_le le_rfl hB0 (by positivity)
  have hb2 : 2 * A * B * (2 * (K : ℚ)) ≤ 512 * (H : ℚ) ^ 4 * (M : ℚ) ^ 2 := by
    have h1 : A * B * (K : ℚ) ≤ (8 * (H : ℚ) ^ 2 * (8 * (H : ℚ) * (M : ℚ)))
        * (2 * (H : ℚ) * (M : ℚ)) := by
      rw [hKQ]
      exact mul_le_mul hmul1 le_rfl (by positivity) (by positivity)
    have h2 : (8 * (H : ℚ) ^ 2 * (8 * (H : ℚ) * (M : ℚ))) * (2 * (H : ℚ) * (M : ℚ))
        = 128 * (H : ℚ) ^ 4 * (M : ℚ) ^ 2 := by ring
    nlinarith [h1, h2]
  have hb3 : B ^ 2 * (6 * (K : ℚ)) = 768 * (H : ℚ) ^ 3 * (M : ℚ) ^ 3 := by
    rw [hB, hKQ]; ring
  have hsq : (H : ℚ) ^ 2 ≤ (M : ℚ) ^ 2 := by nlinarith
  have h5 : (H : ℚ) ^ 5 * (M : ℚ) ≤ (H : ℚ) ^ 3 * (M : ℚ) ^ 3 := by
    calc (H : ℚ) ^ 5 * (M : ℚ) = (H : ℚ) ^ 2 * ((H : ℚ) ^ 3 * (M : ℚ)) := by ring
      _ ≤ (M : ℚ) ^ 2 * ((H : ℚ) ^ 3 * (M : ℚ)) := by
          apply mul_le_mul_of_nonneg_right hsq
          positivity
      _ = (H : ℚ) ^ 3 * (M : ℚ) ^ 3 := by ring
  have h4 : (H : ℚ) ^ 4 * (M : ℚ) ^ 2 ≤ (H : ℚ) ^ 3 * (M : ℚ) ^ 3 := by
    calc (H : ℚ) ^ 4 * (M : ℚ) ^ 2 = (H : ℚ) * ((H : ℚ) ^ 3 * (M : ℚ) ^ 2) := by ring
      _ ≤ (M : ℚ) * ((H : ℚ) ^ 3 * (M : ℚ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right hHMq
          positivity
      _ = (H : ℚ) ^ 3 * (M : ℚ) ^ 3 := by ring
  have htarget : (K : ℚ) * A ^ 2 + 2 * A * B * (2 * (K : ℚ)) + B ^ 2 * (6 * (K : ℚ))
      ≤ 1408 * ((H : ℚ) * (M : ℚ)) ^ 3 := by
    have h1 : (128 : ℚ) * (H : ℚ) ^ 5 * (M : ℚ) ≤ 128 * ((H : ℚ) * (M : ℚ)) ^ 3 := by
      have := mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℚ) ≤ 128)
      calc 128 * (H : ℚ) ^ 5 * (M : ℚ) = 128 * ((H : ℚ) ^ 5 * (M : ℚ)) := by ring
        _ ≤ 128 * ((H : ℚ) ^ 3 * (M : ℚ) ^ 3) := this
        _ = 128 * ((H : ℚ) * (M : ℚ)) ^ 3 := by ring
    have h2 : (512 : ℚ) * (H : ℚ) ^ 4 * (M : ℚ) ^ 2 ≤ 512 * ((H : ℚ) * (M : ℚ)) ^ 3 := by
      have := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℚ) ≤ 512)
      calc 512 * (H : ℚ) ^ 4 * (M : ℚ) ^ 2 = 512 * ((H : ℚ) ^ 4 * (M : ℚ) ^ 2) := by ring
        _ ≤ 512 * ((H : ℚ) ^ 3 * (M : ℚ) ^ 3) := this
        _ = 512 * ((H : ℚ) * (M : ℚ)) ^ 3 := by ring
    have h3 : (768 : ℚ) * (H : ℚ) ^ 3 * (M : ℚ) ^ 3 = 768 * ((H : ℚ) * (M : ℚ)) ^ 3 := by ring
    linarith [hb1, hb2, hb3, h1, h2, h3]
  calc (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), ((Q7 H M n : ℚ)) ^ 2)
      ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), (A + B * sigmaMinusOne n.natAbs) ^ 2 := hbound
    _ = (K : ℚ) * A ^ 2
        + 2 * A * B * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs)
        + B ^ 2 * (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), sigmaMinusOne n.natAbs ^ 2) := hexp
    _ ≤ (K : ℚ) * A ^ 2 + 2 * A * B * (2 * (K : ℚ)) + B ^ 2 * (6 * (K : ℚ)) := by
        linarith [hm1, hm2]
    _ ≤ 1408 * ((H : ℚ) * (M : ℚ)) ^ 3 := htarget

/-! ## 主定理 -/

/-- **Lemma 7（Jameson，本项目版本）**：`1 ≤ H ≤ M` 时
`#{(h,m) : hᵢ ∈ [−H,H]\{0}, mᵢ ∈ [0,M], Σ hᵢmᵢ = 0} ≤ 5250·(HM)³`。 -/
theorem hmCount7_le (H M : ℕ) (hH : 1 ≤ H) (hHM : H ≤ M) :
    hmCount7 H M ≤ 5250 * (H * M) ^ 3 := by
  classical
  set K : ℕ := 2 * H * M with hK
  have hKZ : (K : ℤ) = 2 * (H : ℤ) * (M : ℤ) := by
    rw [hK]; push_cast; ring
  have hHq : (1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
  have hHMq : (H : ℚ) ≤ (M : ℚ) := by exact_mod_cast hHM
  have hM0 : (0 : ℚ) ≤ (M : ℚ) := by positivity
  -- 对称拆分
  have h1 : (count7 H M : ℚ)
      = ((Q7 H M 0 : ℚ)) ^ 2
        + 2 * ∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), ((Q7 H M n : ℚ)) ^ 2 := by
    rw [count7_eq_sum_sq, ← hKZ]
    push_cast
    have heven : Function.Even (fun n : ℤ => (Q7 H M n : ℚ) ^ 2) := fun n => by
      simp only [Q7_neg]
    rw [Finset.sum_Icc_of_even_eq_range heven K, Finset.sum_range_succ']
    have hpos : (∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), (Q7 H M n : ℚ) ^ 2) =
        ∑ n ∈ Finset.range K, (Q7 H M ((n + 1 : ℕ) : ℤ) : ℚ) ^ 2 := by
      rw [Int.Icc_eq_finset_map, Finset.sum_map]
      simp [Function.Embedding.trans, add_comm]
    rw [hpos]
    ring
  -- 零项
  have h0 : ((Q7 H M 0 : ℚ)) ^ 2 ≤ 256 * ((H : ℚ) * (M : ℚ)) ^ 3 := by
    have hz : (Q7 H M 0 : ℚ) ≤ 16 * (H : ℚ) ^ 2 * (M : ℚ) := by
      have h1 : (Q7 H M 0 : ℚ) ≤ ((4 * H * (H + 1) * (M + 1) : ℕ) : ℚ) := by
        exact_mod_cast Q7_zero_le H M
      refine le_trans h1 ?_
      push_cast
      have hH1 : (H : ℚ) + 1 ≤ 2 * (H : ℚ) := by linarith
      have hM1 : (M : ℚ) + 1 ≤ 2 * (M : ℚ) := by linarith [le_trans hHq hHMq]
      have hH0 : (0 : ℚ) ≤ (H : ℚ) := by linarith
      have hstep1 : (4 : ℚ) * (H : ℚ) * ((H : ℚ) + 1) ≤ 4 * (H : ℚ) * (2 * (H : ℚ)) := by
        have := mul_le_mul (le_refl ((4 : ℚ) * (H : ℚ))) hH1 (by linarith) (by linarith)
        simpa [mul_assoc] using this
      have hstep2 : (4 : ℚ) * (H : ℚ) * ((H : ℚ) + 1) * ((M : ℚ) + 1)
          ≤ (4 * (H : ℚ) * (2 * (H : ℚ))) * (2 * (M : ℚ)) :=
        mul_le_mul hstep1 hM1 (by linarith) (by positivity)
      calc (4 : ℚ) * (H : ℚ) * ((H : ℚ) + 1) * ((M : ℚ) + 1)
          ≤ (4 * (H : ℚ) * (2 * (H : ℚ))) * (2 * (M : ℚ)) := hstep2
        _ = 16 * (H : ℚ) ^ 2 * (M : ℚ) := by ring
    calc ((Q7 H M 0 : ℚ)) ^ 2 ≤ (16 * (H : ℚ) ^ 2 * (M : ℚ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hz 2
      _ = 256 * (H : ℚ) ^ 4 * (M : ℚ) ^ 2 := by ring
      _ ≤ 256 * ((H : ℚ) * (M : ℚ)) ^ 3 := by
          have h4 : (H : ℚ) ^ 4 * (M : ℚ) ^ 2 ≤ (H : ℚ) ^ 3 * (M : ℚ) ^ 3 := by
            calc (H : ℚ) ^ 4 * (M : ℚ) ^ 2
                = (H : ℚ) * ((H : ℚ) ^ 3 * (M : ℚ) ^ 2) := by ring
              _ ≤ (M : ℚ) * ((H : ℚ) ^ 3 * (M : ℚ) ^ 2) := by
                  apply mul_le_mul_of_nonneg_right hHMq
                  positivity
              _ = (H : ℚ) ^ 3 * (M : ℚ) ^ 3 := by ring
          have h := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℚ) ≤ 256)
          calc 256 * (H : ℚ) ^ 4 * (M : ℚ) ^ 2
              = 256 * ((H : ℚ) ^ 4 * (M : ℚ) ^ 2) := by ring
            _ ≤ 256 * ((H : ℚ) ^ 3 * (M : ℚ) ^ 3) := h
            _ = 256 * ((H : ℚ) * (M : ℚ)) ^ 3 := by ring
  -- 汇总
  have h3 := sum_Q7_sq_pos_le H M hH hHM
  have hfin : (count7 H M : ℚ) ≤ ((5250 * (H * M) ^ 3 : ℕ) : ℚ) := by
    push_cast
    calc (count7 H M : ℚ)
        = ((Q7 H M 0 : ℚ)) ^ 2
          + 2 * ∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ), ((Q7 H M n : ℚ)) ^ 2 := h1
      _ ≤ 256 * ((H : ℚ) * (M : ℚ)) ^ 3 + 2 * (1408 * ((H : ℚ) * (M : ℚ)) ^ 3) := by
          linarith [h0, h3]
      _ ≤ 5250 * ((H : ℚ) * (M : ℚ)) ^ 3 := by
          have hnn : (0 : ℚ) ≤ ((H : ℚ) * (M : ℚ)) ^ 3 := by positivity
          linarith
  have hmono : hmCount7 H M ≤ count7 H M := hmCount7_le_count7 H M
  have hfin' : (hmCount7 H M : ℚ) ≤ ((5250 * (H * M) ^ 3 : ℕ) : ℚ) := by
    have hc : (hmCount7 H M : ℚ) ≤ (count7 H M : ℚ) := by exact_mod_cast hmono
    linarith
  exact_mod_cast hfin'

/-- `H = 0` 的平凡情形：盒子为空。 -/
theorem hmCount7_zero_left (M : ℕ) : hmCount7 0 M = 0 := by
  classical
  have hbox : hBox7 0 = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨h, hh⟩
    have h0 := (mem_hBox7.mp hh) 0
    have hmem : h 0 ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ) := by
      rw [Finset.mem_Icc]
      exact ⟨h0.2.1, h0.2.2⟩
    rw [Finset.mem_Icc] at hmem
    exact h0.1 (by omega : h 0 = 0)
  rw [hmCount7, hbox]
  simp

/-- **Lemma 7（Jameson，本项目版本，`H ≤ M` 无下界）**：`H ≤ M` 时
`#{(h,m) : hᵢ ∈ [−H,H]\{0}, mᵢ ∈ [0,M], Σ hᵢmᵢ = 0} ≤ 5250·(HM)³`。 -/
theorem hmCount7_le' (H M : ℕ) (hHM : H ≤ M) :
    hmCount7 H M ≤ 5250 * (H * M) ^ 3 := by
  rcases Nat.eq_zero_or_pos H with hH0 | hHpos
  · subst hH0
    rw [hmCount7_zero_left]
    simp
  · exact hmCount7_le H M hHpos hHM

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringHolder.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringHolder
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringHolder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringHolder.lean#L1-L203
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/


/-!
# Hölder 步骤（Weyl 归纳）

Jameson Theorem 1 归纳步：由 `|S|² ≤ N+1 + Σ_{h≠0} b_h`（`WaringWeylInq`），
对 `|Σ_{h≠0} b_h|` 用 Hölder：

```text
|Σ_{h≠0} b_h|^m ≤ (Σ_{h≠0} |b_h|)^m ≤ (2N)^{m−1} Σ_{h≠0} |b_h|^m .
```

本文件给出：

* `sum_pow_le_card_pow_mul_sum_pow`：幂平均不等式
  `(Σ_{i∈s} x_i)^m ≤ #s^{m−1} · Σ x_i^m`（`x_i ≥ 0`）；
* `holder_step`：`‖Σ_{h≠0} b_h‖^m ≤ (2N)^{m−1} Σ_{h≠0} ‖b_h‖^m`。
-/

open Finset

namespace Waring

/-- **幂平均不等式**：`(Σ x_i)^m ≤ #s^{m−1} · Σ x_i^m`（`x_i ≥ 0`，`m ≥ 1`）。 -/
theorem sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ s, x i) ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, x i ^ m := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow s x (p := (m : ℝ)) (by exact_mod_cast hm)
  have h1 : (∑ i ∈ s, |x i|) = ∑ i ∈ s, x i :=
    Finset.sum_congr rfl (fun i hi => abs_of_nonneg (hx i hi))
  rw [h1] at h
  have h3 : (∑ i ∈ s, |x i| ^ (m : ℝ)) = ∑ i ∈ s, x i ^ m := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [abs_of_nonneg (hx i hi), Real.rpow_natCast]
  rw [h3] at h
  rw [Real.rpow_natCast] at h
  have hcast : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm]
    norm_num
  rw [hcast, Real.rpow_natCast] at h
  exact h

/-- **二元幂平均**：`(a+b)^m ≤ 2^{m−1}(a^m + b^m)`（`a, b ≥ 0`，`m ≥ 1`）。 -/
theorem add_pow_le_two_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) (hm : 1 ≤ m) :
    (a + b) ^ m ≤ 2 ^ (m - 1) * (a ^ m + b ^ m) := by
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      0 ≤ (fun i : Fin 2 => if i = 0 then a else b) i := by
    intro i _
    fin_cases i <;> simp [ha, hb]
  have h := sum_pow_le_card_pow_mul_sum_pow (Finset.univ : Finset (Fin 2))
    (fun i : Fin 2 => if i = 0 then a else b) hx m hm
  simpa [Fin.sum_univ_two] using h

/-- **Jameson (2) 的点态形式**（积分之前）：
`‖S‖^{2m} ≤ 2^{m−1}·((N+1)^m + (2N)^{m−1}·Σ_{h≠0}‖b_h‖^m)`。 -/
theorem normSq_pow_le (f : ℤ → ℤ) (N : ℕ) (α : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ‖expSum f N α‖ ^ (2 * m)
      ≤ 2 ^ (m - 1) * ((N + 1 : ℝ) ^ m
          + (2 * (N : ℝ)) ^ (m - 1)
            * ∑ h ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, ‖T f N α h‖ ^ m) := by
  set S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 with hS
  set B : ℝ := ∑ h ∈ S, ‖T f N α h‖ with hB
  -- 集合大小
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]
    constructor <;> simp
  have hcard : (S.card : ℝ) = 2 * (N : ℝ) := by
    rw [hS, Finset.card_erase_of_mem h0mem, Int.card_Icc]
    have hc : (N : ℤ) + 1 - (-(N : ℤ)) = 2 * (N : ℤ) + 1 := by ring
    rw [hc]
    have htoNat : (2 * (N : ℤ) + 1).toNat = 2 * N + 1 := by
      have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ 2 * (N : ℤ) + 1 by positivity)
      have h2 : ((2 * (N : ℤ) + 1).toNat : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by
        rw [h]
        push_cast
        ring
      exact_mod_cast h2
    rw [htoNat]
    have hsub : 2 * N + 1 - 1 = 2 * N := by omega
    rw [hsub]
    push_cast
    ring
  -- 1) `‖S‖² ≤ N+1 + B`
  have h1 : ‖expSum f N α‖ ^ 2 ≤ (N + 1 : ℝ) + B := by
    rw [hB, hS]
    exact normSq_expSum_le_zero f N α
  have h2 : ‖expSum f N α‖ ^ (2 * m) ≤ ((N + 1 : ℝ) + B) ^ m := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 m
  -- 2) 二元幂平均
  have h3 : ((N + 1 : ℝ) + B) ^ m
      ≤ 2 ^ (m - 1) * ((N + 1 : ℝ) ^ m + B ^ m) :=
    add_pow_le_two_pow _ _ (by positivity) (by positivity) m hm
  -- 3) `B^m ≤ (2N)^{m−1} Σ ‖b_h‖^m`
  have h4 : B ^ m ≤ (2 * (N : ℝ)) ^ (m - 1) * ∑ h ∈ S, ‖T f N α h‖ ^ m := by
    have hb := sum_pow_le_card_pow_mul_sum_pow S (fun h => ‖T f N α h‖)
      (fun h _ => norm_nonneg _) m hm
    rw [hB]
    refine le_trans hb ?_
    rw [hcard]
  calc ‖expSum f N α‖ ^ (2 * m)
      ≤ ((N + 1 : ℝ) + B) ^ m := h2
    _ ≤ 2 ^ (m - 1) * ((N + 1 : ℝ) ^ m + B ^ m) := h3
    _ ≤ 2 ^ (m - 1)
          * ((N + 1 : ℝ) ^ m + (2 * (N : ℝ)) ^ (m - 1) * ∑ h ∈ S, ‖T f N α h‖ ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [h4]
    _ = 2 ^ (m - 1) * ((N + 1 : ℝ) ^ m
          + (2 * (N : ℝ)) ^ (m - 1)
            * ∑ h ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, ‖T f N α h‖ ^ m) := by
          rw [hS]

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringCoeffBound.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringCoeffBound
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringCoeffBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringCoeffBound.lean#L1-L87
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/


/-!
# 差分多项式的系数界（Jameson Theorem 1 归纳步）

Jameson 的原话：

> `φ(n,h) = (1/h)(f(n+h) − f(n)) = Σ_{r=0}^{k−1} b_r n^r`，
> `b_r = Σ_{j=r+1}^{k} C(j,r) a_j h^{j−r−1}`，
> 由 `|a_j| ≤ c_j N^{k−j}` 得 `|b_r| ≪ N^{k−r−1}`。

本文件给出：

* `abs_diffCoeff_le`：`|b_r| ≤ Σ_{j>r} |a_j| C(j,r) |h|^{j−1−r}`（三角不等式）；
* `diffCoeff_bound`：在 `|a_j| ≤ C N^{k−j}`、`|h| ≤ N` 下，
  `|b_r| ≤ C · (Σ_{j>r} C(j,r)) · N^{k−1−r}`。
-/

open Finset

namespace Waring

/- Adapted from https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringWeylDiff.lean#L1-L164 -/

/-!
# Weyl 差分：步长 `h` 的差分把次数降一

Weyl 归纳（Jameson Theorem 1 的一般 `k`）的第一步是把指数和
`∑_{n≤ N} e(α f(n))` 的矩估计归约到差分多项式
`φ(n,h) = (f(n+h) − f(n))/h`，其次数比 `f` 低一。本文件给出这个
**纯代数**零件：

* `polyEval a d`: 整系数多项式 `∑_{j≤ d} a_j n^j` 的求值；
* `diffH h f = f(n+h) − f(n)`；
* `pow_diff`: 单项式的差分公式
  `(n+h)^j − n^j = h · ∑_{i< j} C(j,i) n^i h^{j−1−i}`；
* `diffCoeff a d h i = ∑_{i< j≤ d} a_j C(j,i) h^{j−1−i}`：差分多项式的系数；
* `diffH_polyEval`: `diffH h (polyEval a d) = h · polyEval (diffCoeff a d h) d`；
* `diffCoeff_eq_zero_of_le`: `i ≥ d` 时 `diffCoeff a d h i = 0`，即次数真的降一。

这一步不需要任何分析；Jameson 讲义里 `φ(n,h)` 的定义与"次数降一"正是
Theorem 1 归纳步的代数前提。
-/

/-- 整系数多项式 `∑_{j=0}^{d} a_j n^j` 的求值。 -/
def polyEval (a : ℕ → ℤ) (d : ℕ) (n : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1), a j * n ^ j

/-- 步长 `h` 的差分：`n ↦ f (n + h) − f n`。 -/
def diffH (h : ℤ) (f : ℤ → ℤ) : ℤ → ℤ := fun n => f (n + h) - f n

/-- **单项式差分公式**：`(n+h)^j − n^j = h · ∑_{i< j} C(j,i) n^i h^{j−1−i}`。 -/
theorem pow_diff (j : ℕ) (n h : ℤ) :
    (n + h) ^ j - n ^ j
      = h * ∑ i ∈ Finset.range j, (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i) := by
  cases j with
  | zero => simp
  | succ k =>
    rw [add_pow]
    rw [Finset.sum_range_succ]
    have hlast : n ^ (k + 1) * h ^ (k + 1 - (k + 1)) * (((k + 1).choose (k + 1) : ℕ) : ℤ)
        = n ^ (k + 1) := by
      simp
    rw [hlast]
    rw [add_sub_cancel_right]
    rw [show (k + 1) - 1 = k by omega]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have h1 : k + 1 - i = (k - i) + 1 := by omega
    rw [h1, pow_succ]
    ring

/-- 差分多项式的系数：`b_i = ∑_{i< j≤ d} a_j C(j,i) h^{j−1−i}`。 -/
def diffCoeff (a : ℕ → ℤ) (d : ℕ) (h : ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico (i + 1) (d + 1), a j * (j.choose i : ℤ) * h ^ (j - 1 - i)

/-- **差分把次数降一**（带显式系数）：`diffH h (polyEval a d) = h · polyEval b d`，
其中 `b = diffCoeff a d h`。 -/
theorem diffH_polyEval (a : ℕ → ℤ) (d : ℕ) (h : ℤ) :
    diffH h (polyEval a d) = fun n => h * polyEval (diffCoeff a d h) d n := by
  funext n
  -- 逐项用单项式公式
  have hpt : ∀ j ∈ Finset.range (d + 1),
      a j * (n + h) ^ j - a j * n ^ j
        = h * ∑ i ∈ Finset.range j, a j * (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i) := by
    intro j _
    have hpd := pow_diff j n h
    calc a j * (n + h) ^ j - a j * n ^ j
        = a j * ((n + h) ^ j - n ^ j) := by ring
      _ = a j * (h * ∑ i ∈ Finset.range j, (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i)) := by
            rw [hpd]
      _ = ∑ i ∈ Finset.range j,
            a j * (h * ((j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i ∈ Finset.range j,
            h * (a j * (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i)) := by
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = h * ∑ i ∈ Finset.range j, a j * (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i) := by
            rw [Finset.mul_sum]
  -- 三角形重排：把内层 `range j` 扩到 `range (d+1)`
  have hexp : ∀ j ∈ Finset.range (d + 1),
      (∑ i ∈ Finset.range j, a j * (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i))
        = ∑ i ∈ Finset.range (d + 1),
            (if i < j then a j * (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  unfold diffH polyEval diffCoeff
  rw [show (∑ j ∈ Finset.range (d + 1), a j * (n + h) ^ j)
        - (∑ j ∈ Finset.range (d + 1), a j * n ^ j)
      = ∑ j ∈ Finset.range (d + 1), (a j * (n + h) ^ j - a j * n ^ j) from
    (Finset.sum_sub_distrib (s := Finset.range (d + 1))
      (f := fun j => a j * (n + h) ^ j) (g := fun j => a j * n ^ j)).symm]
  rw [Finset.sum_congr rfl hpt]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [← Finset.sum_filter]
  have hset : (Finset.range (d + 1)).filter (fun j => i < j) = Finset.Ico (i + 1) (d + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [show (∑ j ∈ (Finset.range (d + 1)).filter (fun j => i < j),
        a j * (j.choose i : ℤ) * n ^ i * h ^ (j - 1 - i))
      = (∑ j ∈ (Finset.range (d + 1)).filter (fun j => i < j),
        a j * (j.choose i : ℤ) * h ^ (j - 1 - i)) * n ^ i from by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)]
  rw [hset]

/-- `i ≥ d` 时差分系数的次数确实降为 0。 -/
theorem diffCoeff_eq_zero_of_le {a : ℕ → ℤ} {d : ℕ} {h : ℤ} {i : ℕ} (hi : d ≤ i) :
    diffCoeff a d h i = 0 := by
  unfold diffCoeff
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ico] at hj
  omega

/-! ## 线性性与迭代接口 -/

/-- 差分系数的绝对值界（三角不等式）。 -/
theorem abs_diffCoeff_le (a : ℕ → ℤ) (d : ℕ) (h : ℤ) (r : ℕ) :
    |diffCoeff a d h r|
      ≤ ∑ j ∈ Finset.Ico (r + 1) (d + 1), |a j| * (j.choose r : ℤ) * |h| ^ (j - 1 - r) := by
  unfold diffCoeff
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (j.choose r : ℤ))]

/-- **系数界**：`|a_j| ≤ C·N^{d−j}` 且 `|h| ≤ N` ⟹
`|b_r| ≤ C·(Σ_{j>r} C(j,r))·N^{d−1−r}`。 -/
theorem diffCoeff_bound {a : ℕ → ℤ} {d : ℕ} {h : ℤ} {C N : ℕ}
    (ha : ∀ j, j ≤ d → |a j| ≤ (C : ℤ) * (N : ℤ) ^ (d - j))
    (hh : |h| ≤ (N : ℤ)) (r : ℕ) (hr : r < d) :
    |diffCoeff a d h r|
      ≤ (C : ℤ) * (∑ j ∈ Finset.Ico (r + 1) (d + 1), (j.choose r : ℤ))
        * (N : ℤ) ^ (d - 1 - r) := by
  refine le_trans (abs_diffCoeff_le a d h r) ?_
  -- 逐项：`|a_j| * C(j,r) * |h|^(j−1−r) ≤ C * C(j,r) * N^(d−1−r)`
  have hterm : ∀ j ∈ Finset.Ico (r + 1) (d + 1),
      |a j| * (j.choose r : ℤ) * |h| ^ (j - 1 - r)
        ≤ (C : ℤ) * (j.choose r : ℤ) * (N : ℤ) ^ (d - 1 - r) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hjd : j ≤ d := by omega
    have hjr : r < j := by omega
    have hNj : 0 ≤ (N : ℤ) := by positivity
    -- 三个因子分别控制
    have h1 : |a j| ≤ (C : ℤ) * (N : ℤ) ^ (d - j) := ha j hjd
    have h2 : (0 : ℤ) ≤ (j.choose r : ℤ) := by positivity
    have h3 : |h| ^ (j - 1 - r) ≤ (N : ℤ) ^ (j - 1 - r) :=
      pow_le_pow_left₀ (abs_nonneg h) hh _
    -- 合并
    have hstep : |a j| * (j.choose r : ℤ) * |h| ^ (j - 1 - r)
        ≤ ((C : ℤ) * (N : ℤ) ^ (d - j)) * (j.choose r : ℤ) * (N : ℤ) ^ (j - 1 - r) := by
      have h12 : |a j| * (j.choose r : ℤ)
          ≤ ((C : ℤ) * (N : ℤ) ^ (d - j)) * (j.choose r : ℤ) :=
        mul_le_mul_of_nonneg_right h1 h2
      calc |a j| * (j.choose r : ℤ) * |h| ^ (j - 1 - r)
          = (|a j| * (j.choose r : ℤ)) * |h| ^ (j - 1 - r) := by ring
        _ ≤ (((C : ℤ) * (N : ℤ) ^ (d - j)) * (j.choose r : ℤ)) * |h| ^ (j - 1 - r) :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
        _ ≤ (((C : ℤ) * (N : ℤ) ^ (d - j)) * (j.choose r : ℤ)) * (N : ℤ) ^ (j - 1 - r) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ((C : ℤ) * (N : ℤ) ^ (d - j)) * (j.choose r : ℤ) * (N : ℤ) ^ (j - 1 - r) := by ring
    refine le_trans hstep ?_
    -- `N^(d−j) * N^(j−1−r) = N^(d−1−r)`
    have hexp : (d - j) + (j - 1 - r) = d - 1 - r := by omega
    have heq2 : ((C : ℤ) * (N : ℤ) ^ (d - j)) * (j.choose r : ℤ) * (N : ℤ) ^ (j - 1 - r)
        = (C : ℤ) * (j.choose r : ℤ) * (N : ℤ) ^ (d - 1 - r) := by
      calc ((C : ℤ) * (N : ℤ) ^ (d - j)) * (j.choose r : ℤ) * (N : ℤ) ^ (j - 1 - r)
          = (C : ℤ) * (j.choose r : ℤ) * ((N : ℤ) ^ (d - j) * (N : ℤ) ^ (j - 1 - r)) := by ring
        _ = (C : ℤ) * (j.choose r : ℤ) * (N : ℤ) ^ ((d - j) + (j - 1 - r)) := by
              rw [pow_add]
        _ = (C : ℤ) * (j.choose r : ℤ) * (N : ℤ) ^ (d - 1 - r) := by rw [hexp]
    exact le_of_eq heq2
  have heq : (∑ j ∈ Finset.Ico (r + 1) (d + 1),
        (C : ℤ) * (j.choose r : ℤ) * (N : ℤ) ^ (d - 1 - r))
      = (C : ℤ) * (∑ j ∈ Finset.Ico (r + 1) (d + 1), (j.choose r : ℤ))
        * (N : ℤ) ^ (d - 1 - r) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  exact le_trans (Finset.sum_le_sum hterm) (le_of_eq heq)

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringIndStep.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringIndStep
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringIndStep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringIndStep.lean#L1-L585
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.unnecessarySimpa false

open Finset intervalIntegral

namespace Waring

/- Adapted from https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringBPow.lean#L1-L184 -/

/-!
# `|b_h|^{2s}` 的按频率展开（一般 `s`）

对任意自然数 `s`，差分和的偶次幂具有如下相位展开：

```text
|b_h|^{2s} = Σ_Q BCount(f,N,h,s,Q) · e(Q·α),
```

其中 `BCount` 是 `s` 元组的解数
`#{(u,v) : (Fin s → TS)²  |  Σ_i q(u i) − Σ_i q(v i) = Q}`，`q n = f(n+h) − f(n)`。

证明分三步：

* `T_pow_expand`：`b^s = Σ_{u : Fin s → TS} e(α · Qsum u)`（`Finset.sum_pow'` + 乘性 `e_sum_finset`）；
* `conjT_pow_expand`：`(conj b)^s = Σ_v e(−α · Qsum v)`；
* `sum_diff_fiber_pi`：把 `(Fin s → ℕ)` 上的双和按 `Qsum u − Qsum v` 的值分组
  （`Finset.sum_product` + `Finset.sum_fiberwise_of_maps_to'`）。

最后 `↑(normSq b) = conj b · b`，配合 `mul_pow` 组装。
-/

/-- `q n = f(n+h) − f(n)`（`b_h` 的相位差分）。 -/
noncomputable def dshift (f : ℤ → ℤ) (h : ℤ) (n : ℕ) : ℤ := f ((n : ℤ) + h) - f (n : ℤ)

/-- `Qsum u = Σ_{i : Fin s} q(u i)`，即 `s` 元组的相位和。 -/
noncomputable def Qsum (f : ℤ → ℤ) (h : ℤ) {s : ℕ} (u : Fin s → ℕ) : ℤ :=
  ∑ i : Fin s, dshift f h (u i)

/-- 指标集 `TS^{×s} = (Fin s → TS N h)`。 -/
noncomputable def PIdx (N : ℕ) (h : ℤ) (s : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset (fun _ => TS N h)

/-- **频率 `Q` 的计数**：`(u,v) : (Fin s → TS)²` 中使 `Qsum u − Qsum v = Q` 的对数。 -/
noncomputable def BCount (f : ℤ → ℤ) (N : ℕ) (h : ℤ) (s : ℕ) (Q : ℤ) : ℕ :=
  ((PIdx N h s).product (PIdx N h s)).filter
    (fun p : (Fin s → ℕ) × (Fin s → ℕ) => Qsum f h p.1 - Qsum f h p.2 = Q) |>.card

/-- 所有可能出现的频率集合（`image Qsum` 的两两差）。 -/
noncomputable def QSet (f : ℤ → ℤ) (N : ℕ) (h : ℤ) (s : ℕ) : Finset ℤ :=
  ((PIdx N h s).image (Qsum f h)).biUnion
    (fun a => ((PIdx N h s).image (Qsum f h)).image (fun b => b - a))

/-- **加法特征是可乘的**（`Finset` 版）：`e (Σ x_i) = Π e (x_i)`。

（与 `WaringQuadratic.e_sum` 的 `Fintype` 版分离命名。） -/
theorem e_sum_finset {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    e (∑ i ∈ s, x i) = ∏ i ∈ s, e (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, e_add, ih]

/-- `b_h` 写成 `TS` 上的和。 -/
theorem T_eq_TS (f : ℤ → ℤ) (N : ℕ) (h : ℤ) (α : ℝ) :
    T f N α h = ∑ n ∈ TS N h, e ((dshift f h n : ℝ) * α) := by
  rw [T, TS]
  rfl

/-- **`b_h^s` 的单层展开**：`b^s = Σ_{u : Fin s → TS} e(α · Qsum u)`。 -/
theorem T_pow_expand (f : ℤ → ℤ) (N : ℕ) (h : ℤ) (α : ℝ) (s : ℕ) :
    (T f N α h) ^ s = ∑ u ∈ PIdx N h s, e ((Qsum f h u : ℝ) * α) := by
  rw [T_eq_TS, PIdx, Finset.sum_pow']
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← e_sum_finset]
  congr 1
  have hQ : ((Qsum f h u : ℤ) : ℝ) = ∑ i : Fin s, ((dshift f h (u i) : ℤ) : ℝ) := by
    rw [Qsum]
    push_cast
    rfl
  rw [hQ, Finset.sum_mul]

/-- **`(conj b_h)^s` 的单层展开**：`(conj b)^s = Σ_{v : Fin s → TS} e(−α · Qsum v)`。 -/
theorem conjT_pow_expand (f : ℤ → ℤ) (N : ℕ) (h : ℤ) (α : ℝ) (s : ℕ) :
    ((starRingEnd ℂ) (T f N α h)) ^ s
      = ∑ v ∈ PIdx N h s, e (-((Qsum f h v : ℝ) * α)) := by
  have hconj : (starRingEnd ℂ) (T f N α h)
      = ∑ n ∈ TS N h, e (-((dshift f h n : ℝ) * α)) := by
    rw [T_eq_TS, map_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [← e_neg])
  rw [hconj, PIdx, Finset.sum_pow']
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← e_sum_finset]
  congr 1
  have hQ : ((Qsum f h v : ℤ) : ℝ) = ∑ i : Fin s, ((dshift f h (v i) : ℤ) : ℝ) := by
    rw [Qsum]
    push_cast
    rfl
  rw [hQ, Finset.sum_mul, ← Finset.sum_neg_distrib]

/-- **按 ℤ 值函数的值差分组（`Fin s → ℕ` 版本）**：
`Σ_{u,v} F (q u − q v) = Σ_Q (#{q u − q v = Q}) • F Q`。 -/
theorem sum_diff_fiber_pi {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : Finset ℕ) (q : (ι → ℕ) → ℤ) (F : ℤ → M) :
    (∑ u ∈ Fintype.piFinset (fun _ : ι => s),
        ∑ v ∈ Fintype.piFinset (fun _ : ι => s), F (q u - q v))
      = ∑ Q ∈ ((Fintype.piFinset (fun _ : ι => s)).image q).biUnion
            (fun a => ((Fintype.piFinset (fun _ : ι => s)).image q).image
              (fun b => b - a)),
          (((Fintype.piFinset (fun _ : ι => s)).product
            (Fintype.piFinset (fun _ : ι => s))).filter
            (fun p : (ι → ℕ) × (ι → ℕ) => q p.1 - q p.2 = Q)).card • F Q := by
  classical
  rw [show (∑ u ∈ Fintype.piFinset (fun _ : ι => s),
        ∑ v ∈ Fintype.piFinset (fun _ : ι => s), F (q u - q v))
      = ∑ p ∈ (Fintype.piFinset (fun _ : ι => s)).product
            (Fintype.piFinset (fun _ : ι => s)), F (q p.1 - q p.2) from
    (Finset.sum_product (Fintype.piFinset (fun _ : ι => s))
      (Fintype.piFinset (fun _ : ι => s))
      (fun p : (ι → ℕ) × (ι → ℕ) => F (q p.1 - q p.2))).symm]
  have hmaps : ∀ p ∈ (Fintype.piFinset (fun _ : ι => s)).product
      (Fintype.piFinset (fun _ : ι => s)),
      q p.1 - q p.2 ∈ ((Fintype.piFinset (fun _ : ι => s)).image q).biUnion
        (fun a => ((Fintype.piFinset (fun _ : ι => s)).image q).image (fun b => b - a)) := by
    intro p hp
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    refine Finset.mem_biUnion.mpr ⟨q v, Finset.mem_image_of_mem q hv, ?_⟩
    exact Finset.mem_image_of_mem (fun b => b - q v) (Finset.mem_image_of_mem q hu)
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps F]
  exact Finset.sum_congr rfl (fun Q _ => Finset.sum_const _)

/-- **`|b_h|^{2s}` 的按频率展开**（一般 `s`）：
`|b_h|^{2s} = Σ_Q BCount(Q) · e(Q·α)`。 -/
theorem normSq_pow_T_fiber (f : ℤ → ℤ) (N : ℕ) (h : ℤ) (α : ℝ) (s : ℕ) :
    ((Complex.normSq (T f N α h) : ℝ) : ℂ) ^ s
      = ∑ Q ∈ QSet f N h s, (BCount f N h s Q : ℂ) * e ((Q : ℝ) * α) := by
  -- 1) `↑(normSq b) = conj b · b`
  have hbase : ((Complex.normSq (T f N α h) : ℝ) : ℂ)
      = (starRingEnd ℂ) (T f N α h) * T f N α h := Complex.normSq_eq_conj_mul_self
  -- 2) 两边各自做 `s` 次幂的单层展开
  rw [hbase, mul_pow, conjT_pow_expand, T_pow_expand, Finset.sum_mul_sum]
  -- 3) 每项合并成 `e(α(Qsum u − Qsum v))`
  have hterm : ∀ v u : Fin s → ℕ,
      e (-((Qsum f h v : ℝ) * α)) * e ((Qsum f h u : ℝ) * α)
        = e (((Qsum f h u - Qsum f h v : ℤ) : ℝ) * α) := by
    intro v u
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => hterm v u))]
  -- 4) 交换求和顺序并按差分组
  rw [Finset.sum_comm]
  simp only [PIdx, QSet, BCount]
  rw [sum_diff_fiber_pi (TS N h) (Qsum f h) (fun Q : ℤ => e ((Q : ℝ) * α))]
  -- 5) `ℕ`-倍转成复数乘法
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [nsmul_eq_mul]

/- Adapted from https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringQuadSum.lean#L1-L239 -/

/-- **桥接**：多项式情形 `dshift` 分解出显式 `h` 因子（`diffH_polyEval`）。 -/
theorem dshift_polyEval (a : ℕ → ℤ) (d : ℕ) (h : ℤ) (n : ℕ) :
    dshift (polyEval a d) h n = h * polyEval (diffCoeff a d h) d (n : ℤ) := by
  have hh := congrFun (diffH_polyEval a d h) (n : ℤ)
  unfold diffH at hh
  simpa [dshift] using hh

/-- `α ↦ e(c·α)` 连续。 -/
theorem continuous_e_mul (c : ℝ) : Continuous fun α : ℝ => e (c * α) := by
  unfold e
  fun_prop

/-- 有限和与区间积分交换（连续版本）。 -/
theorem integral_finsetSum_cont {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Continuous (g i)) :
    (∫ α in (0:ℝ)..1, ∑ i ∈ s, g i α) = ∑ i ∈ s, ∫ α in (0:ℝ)..1, g i α := by
  rw [intervalIntegral.integral_finsetSum]
  intro i hi
  exact (h i hi).intervalIntegrable 0 1

/-- **归纳命题 `P(d)`**（Jameson Theorem 1 的精确形式）。 -/
def MeanValueBound (d : ℕ) : Prop :=
  ∃ R : ℕ → ℝ, (∀ c, 0 < R c) ∧
    ∀ (c : ℕ) (N : ℕ), 1 ≤ N → ∀ (a : ℕ → ℤ), a d ≠ 0 →
      (∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) →
      (∫ α in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval a d n) N α‖ ^ (8 ^ (d - 1)))
        ≤ R c * (N : ℝ) ^ (8 ^ (d - 1) - d)

/-- `h ≥ 0` 时 `TS N h = {0, …, N−h}`。 -/
theorem TS_eq_range {N : ℕ} {h : ℤ} (hh : 0 ≤ h) (hN : h.toNat ≤ N) :
    TS N h = Finset.range (N + 1 - h.toNat) := by
  ext n
  rw [TS, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_range]
  have hcast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg hh
  constructor
  · rintro ⟨hn, h1, h2⟩
    have h3 : (n : ℤ) + h ≤ (N : ℤ) := by linarith
    have h4 : ((n + h.toNat : ℕ) : ℤ) ≤ (N : ℤ) := by
      push_cast [hcast]
      exact h3
    have h5 : n + h.toNat ≤ N := by exact_mod_cast h4
    omega
  · intro hn
    have h4 : n + h.toNat ≤ N := by omega
    have h4' : ((n : ℤ)) + h ≤ (N : ℤ) := by
      have : ((n + h.toNat : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast h4
      push_cast [hcast] at this
      exact this
    refine ⟨by omega, by linarith, by linarith⟩

/-- 多项式情形 `T` 的相位分解：`T (polyEval a d) N α h = Σ_{n∈TS} e(αh·φ(n))`。 -/
theorem T_polyEval_eq (a : ℕ → ℤ) (d : ℕ) (N : ℕ) (h : ℤ) (α : ℝ) :
    T (polyEval a d) N α h
      = ∑ n ∈ TS N h,
          e ((α * (h : ℝ)) * ((polyEval (diffCoeff a d h) d (n : ℤ) : ℤ) : ℝ)) := by
  rw [T_eq_TS]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [dshift_polyEval]
  congr 1
  push_cast
  ring

/-- `h ≥ 0` 时 `TS N (−h) = {h, …, N}`。 -/
theorem TS_neg_eq_Icc {N : ℕ} {h : ℤ} (hh : 0 ≤ h) :
    TS N (-h) = Finset.Icc h.toNat N := by
  ext n
  simp only [TS, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  have hcast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg hh
  constructor
  · rintro ⟨hn, h1, h2⟩
    refine ⟨?_, by omega⟩
    have h3 : (h : ℤ) ≤ (n : ℤ) := by linarith
    have h4 : ((h.toNat : ℕ) : ℤ) ≤ (n : ℤ) := by rw [hcast]; exact h3
    exact_mod_cast h4
  · rintro ⟨h1, h2⟩
    have h1' : ((h.toNat : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
    rw [hcast] at h1'
    refine ⟨by omega, by linarith, by linarith⟩

/-- `b_{−h}` 是 `b_h` 的共轭（`h ≥ 0`）。 -/
theorem T_neg {f : ℤ → ℤ} {N : ℕ} {h : ℤ} (hh : 0 ≤ h) (hN : h.toNat ≤ N) (α : ℝ) :
    T f N α (-h) = (starRingEnd ℂ) (T f N α h) := by
  have hconj : (starRingEnd ℂ) (T f N α h)
      = ∑ n ∈ TS N h, e (-((dshift f h n : ℝ) * α)) := by
    rw [T_eq_TS, map_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [← e_neg])
  rw [hconj, T_eq_TS, TS_neg_eq_Icc hh, TS_eq_range hh hN]
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [dshift, Nat.cast_add, Int.toNat_of_nonneg hh]
  rw [show h + (n : ℤ) + -h = n by omega, add_comm h (n : ℤ)]
  congr 1
  push_cast
  ring

/-- `‖b_{−h}‖ = ‖b_h‖`（`h ≥ 0`）。 -/
theorem norm_T_neg {f : ℤ → ℤ} {N : ℕ} {h : ℤ} (hh : 0 ≤ h) (hN : h.toNat ≤ N) (α : ℝ) :
    ‖T f N α (-h)‖ = ‖T f N α h‖ := by
  rw [T_neg hh hN]
  simp

set_option maxHeartbeats 1000000 in
/-- **变量替换**（`h > 0`）：`b_h` 的 `m` 阶矩等于差分多项式 `φ` 的指数和的 `m` 阶矩，
其中 `φ = polyEval (diffCoeff a d h) d`（次数降一），求和长度从 `N+1` 变为 `N−h+1`。 -/
theorem integral_norm_T_pow_eq {a : ℕ → ℤ} {d : ℕ} {N : ℕ} {h : ℤ}
    (hh : 0 < h) (hN : h.toNat ≤ N) (m : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖T (polyEval a d) N α h‖ ^ m)
      = ∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d h) d n) (N - h.toNat) β‖ ^ m := by
  have hh0 : 0 ≤ h := le_of_lt hh
  have hhR : (h : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    exact ne_of_gt hpos
  set K : ℕ := N - h.toNat with hK
  have hrank : N + 1 - h.toNat = K + 1 := by rw [hK]; omega
  have hTS : TS N h = Finset.range (K + 1) := by rw [TS_eq_range hh0 hN, hrank]
  set φ : ℕ → ℝ := fun n => ((polyEval (diffCoeff a d h) d (n : ℤ) : ℤ) : ℝ) with hφ
  set G : ℝ → ℝ := fun β => ‖∑ n ∈ Finset.range (K + 1), e (β * φ n)‖ ^ m with hG
  -- (1) 被积函数 = `G (h·α)`
  have hstep1 : (∫ α in (0 : ℝ)..1, ‖T (polyEval a d) N α h‖ ^ m)
      = ∫ α in (0 : ℝ)..1, G ((h : ℝ) * α) := by
    apply intervalIntegral.integral_congr
    intro α _
    show ‖T (polyEval a d) N α h‖ ^ m = G ((h : ℝ) * α)
    have hTeq : T (polyEval a d) N α h
        = ∑ n ∈ Finset.range (K + 1), e ((α * (h : ℝ)) * φ n) := by
      rw [T_polyEval_eq, hTS]
    rw [hTeq, hG]
    apply congrArg (fun x : ℂ => ‖x‖ ^ m)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    apply congrArg e
    ring
  -- (2) `G` 周期 1
  have hper : Function.Periodic G 1 := by
    intro β
    have hsum : (∑ n ∈ Finset.range (K + 1), e ((β + 1) * φ n))
        = ∑ n ∈ Finset.range (K + 1), e (β * φ n) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hsp : (β + 1) * φ n = β * φ n + φ n := by ring
      rw [hsp, e_add]
      have hφn : φ n = ((polyEval (diffCoeff a d h) d (n : ℤ) : ℤ) : ℝ) := by rw [hφ]
      rw [hφn, e_int, mul_one]
    show ‖∑ n ∈ Finset.range (K + 1), e ((β + 1) * φ n)‖ ^ m
      = ‖∑ n ∈ Finset.range (K + 1), e (β * φ n)‖ ^ m
    rw [hsum]
  -- (3) 连续性 / 可积性
  have hcont : Continuous G := by
    rw [hG]
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro n _
    simpa only [mul_comm] using continuous_e_mul (φ n)
  have hint : ∀ t₁ t₂ : ℝ, IntervalIntegrable G MeasureTheory.volume t₁ t₂ :=
    fun t₁ t₂ => hcont.intervalIntegrable t₁ t₂
  -- (4) 缩放
  have hcomp : (∫ α in (0 : ℝ)..1, G ((h : ℝ) * α))
      = (h : ℝ)⁻¹ * ∫ β in (0 : ℝ)..(h : ℝ), G β := by
    have h := intervalIntegral.integral_comp_mul_left (f := G) (a := (0 : ℝ)) (b := 1)
      (c := (h : ℝ)) hhR
    simpa using h
  -- (5) 周期性 ⇒ 一个整周期
  have hzs : (∫ β in (0 : ℝ)..(h : ℝ), G β) = (h : ℝ) * ∫ β in (0 : ℝ)..1, G β := by
    have h := Function.Periodic.intervalIntegral_add_zsmul_eq hper h (0 : ℝ) hint
    simpa using h
  -- (6) `G` 就是 `‖expSum φ K‖^m`
  have hfinal : (∫ β in (0 : ℝ)..1, G β)
      = ∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d h) d n) K β‖ ^ m := by
    apply intervalIntegral.integral_congr
    intro β _
    show G β = ‖expSum (fun n => polyEval (diffCoeff a d h) d n) K β‖ ^ m
    rw [hG]
    unfold expSum
    apply congrArg (fun x : ℂ => ‖x‖ ^ m)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    apply congrArg e
    rw [hφ]
    exact mul_comm β _
  calc (∫ α in (0 : ℝ)..1, ‖T (polyEval a d) N α h‖ ^ m)
      = ∫ α in (0 : ℝ)..1, G ((h : ℝ) * α) := hstep1
    _ = (h : ℝ)⁻¹ * ∫ β in (0 : ℝ)..(h : ℝ), G β := hcomp
    _ = (h : ℝ)⁻¹ * ((h : ℝ) * ∫ β in (0 : ℝ)..1, G β) := by rw [hzs]
    _ = ∫ β in (0 : ℝ)..1, G β := inv_mul_cancel_left₀ hhR _
    _ = ∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d h) d n) K β‖ ^ m := hfinal
    _ = ∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d h) d n) (N - h.toNat) β‖ ^ m := by
        rw [hK]

/-- 末项系数为零时，`d` 次与 `d−1` 次多项式求值相同。 -/
theorem polyEval_eq_of_last_zero (b : ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d) (hb : b d = 0) (n : ℤ) :
    polyEval b d n = polyEval b (d - 1) n := by
  unfold polyEval
  rw [show d + 1 = (d - 1) + 1 + 1 by omega, Finset.sum_range_succ]
  have hlast : b ((d - 1) + 1) * n ^ ((d - 1) + 1) = 0 := by
    rw [show (d - 1) + 1 = d by omega, hb]
    ring
  rw [hlast, add_zero]

/-- **差分多项式最高次系数**：`diffCoeff a d h (d−1) = a_d · d`（`d ≥ 1`）。 -/
theorem diffCoeff_last {a : ℕ → ℤ} {d : ℕ} (hd : 1 ≤ d) (h : ℤ) :
    diffCoeff a d h (d - 1) = a d * (d : ℤ) := by
  unfold diffCoeff
  have hset : Finset.Ico (d - 1 + 1) (d + 1) = {d} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hset, Finset.sum_singleton]
  have hzero : d - 1 - (d - 1) = 0 := by omega
  rw [hzero, pow_zero, mul_one]
  have hch : d.choose (d - 1) = d := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simpa using Nat.choose_succ_self_right e
  rw [hch]

/-- 差分多项式系数的统一常数。 -/
def coeffConst (c d : ℕ) : ℕ :=
  c * ∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), Nat.choose j r

/-- **统一次数界的系数界**：`|diffCoeff a d h r| ≤ (coeffConst c d)·N^{d−1−r}`。 -/
theorem diffCoeff_bound' {a : ℕ → ℤ} {d : ℕ} {h : ℤ} {c N : ℕ}
    (ha : ∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j))
    (hh : |h| ≤ (N : ℤ)) (r : ℕ) (hr : r < d) :
    |diffCoeff a d h r| ≤ (coeffConst c d : ℤ) * (N : ℤ) ^ (d - 1 - r) := by
  have hbase := diffCoeff_bound (a := a) (d := d) (h := h) (C := c) (N := N) ha hh r hr
  have hsub : Finset.Ico (r + 1) (d + 1) ⊆ Finset.range (d + 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  have hSle : (∑ j ∈ Finset.Ico (r + 1) (d + 1), ((j.choose r : ℕ) : ℤ))
      ≤ (∑ r' ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), ((Nat.choose j r' : ℕ) : ℤ)) := by
    have h1 : (∑ j ∈ Finset.Ico (r + 1) (d + 1), ((j.choose r : ℕ) : ℤ))
        ≤ ∑ j ∈ Finset.range (d + 1), ((j.choose r : ℕ) : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    have h2 : (∑ j ∈ Finset.range (d + 1), ((j.choose r : ℕ) : ℤ))
        ≤ (∑ r' ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), ((Nat.choose j r' : ℕ) : ℤ)) := by
      refine Finset.single_le_sum (f := fun r' => ∑ j ∈ Finset.range (d + 1),
        ((Nat.choose j r' : ℕ) : ℤ)) (fun i _ => by positivity) ?_
      rw [Finset.mem_range]
      exact hr
    exact le_trans h1 h2
  have hN0 : (0 : ℤ) ≤ (N : ℤ) ^ (d - 1 - r) := by positivity
  have hkey : (c : ℤ) * (∑ j ∈ Finset.Ico (r + 1) (d + 1), ((j.choose r : ℕ) : ℤ))
      ≤ (coeffConst c d : ℤ) := by
    have hc0 : (0 : ℤ) ≤ (c : ℤ) := by positivity
    calc (c : ℤ) * (∑ j ∈ Finset.Ico (r + 1) (d + 1), ((j.choose r : ℕ) : ℤ))
        ≤ (c : ℤ) * (∑ r' ∈ Finset.range d,
            ∑ j ∈ Finset.range (d + 1), ((Nat.choose j r' : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hSle hc0
      _ = (coeffConst c d : ℤ) := by
          rw [coeffConst]
          push_cast
          ring
  calc |diffCoeff a d h r|
      ≤ (c : ℤ) * (∑ j ∈ Finset.Ico (r + 1) (d + 1), (j.choose r : ℤ))
        * (N : ℤ) ^ (d - 1 - r) := hbase
    _ ≤ (coeffConst c d : ℤ) * (N : ℤ) ^ (d - 1 - r) :=
        mul_le_mul_of_nonneg_right hkey hN0

/-

set_option maxHeartbeats 4000000 in
/-- **单个 `b_h` 的矩界**：`P(d−1) ⇒ ∫‖b_h‖^{8^{d−2}} ≤ R·N^{8^{d−2}−(d−1)}`，
对一切 `h ≠ 0`、`|h| ≤ N`。 -/
theorem integral_norm_T_pow_le {d : ℕ} (hd : 3 ≤ d) (hMV : MeanValueBound (d - 1)) :
    ∃ R : ℕ → ℝ, (∀ c, 0 < R c) ∧
      ∀ (c : ℕ) (N : ℕ), 1 ≤ N → ∀ (a : ℕ → ℤ), a d ≠ 0 →
      (∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) →
      ∀ h ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0,
        (∫ α in (0 : ℝ)..1, ‖T (polyEval a d) N α h‖ ^ (8 ^ (d - 2)))
          ≤ R c * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) := by
  obtain ⟨R₀, hR₀pos, hR₀b⟩ := hMV
  have hd1 : 1 ≤ d := by omega
  have hexp : (d - 1) - 1 = d - 2 := by omega
  refine ⟨fun c => max (R₀ (coeffConst c d)) 1, ?_, ?_⟩
  · intro c
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro c N hN a had ha h hS
  rw [Finset.mem_erase, Finset.mem_Icc] at hS
  obtain ⟨hne, hle1, hle2⟩ := hS
  -- 正步长 `g` 的情形
  have main : ∀ (g : ℤ), 0 < g → g.toNat ≤ N →
      (∫ α in (0 : ℝ)..1, ‖T (polyEval a d) N α g‖ ^ (8 ^ (d - 2)))
        ≤ max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) := by
    intro g hg hgN
    rw [integral_norm_T_pow_eq hg hgN (8 ^ (d - 2))]
    -- 次数从 `d` 降到 `d−1`
    have hstep : (∫ β in (0 : ℝ)..1,
        ‖expSum (fun n => polyEval (diffCoeff a d g) d n) (N - g.toNat) β‖ ^ (8 ^ (d - 2)))
        = ∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) (N - g.toNat) β‖ ^
            (8 ^ (d - 2)) := by
      apply intervalIntegral.integral_congr
      intro β _
      congr 2
      unfold expSum
      refine Finset.sum_congr rfl (fun n _ => ?_)
      congr 1
      rw [polyEval_eq_of_last_zero (diffCoeff a d g) hd1 (diffCoeff_eq_zero_of_le le_rfl)]
    rw [hstep]
    rcases Nat.eq_zero_or_pos (N - g.toNat) with h0 | h1pos
    · -- `N = g`：指数和只有一项
      rw [h0]
      have hpt : ∀ β : ℝ,
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2)) ≤ 1 := by
        intro β
        have hnorm : ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ = 1 := by
          unfold expSum
          rw [Finset.range_one, Finset.sum_singleton, norm_e]
        rw [hnorm, one_pow]
      have hcont : Continuous fun β : ℝ =>
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2)) := by
        unfold expSum e
        fun_prop
      have hbound : (∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2))) ≤ 1 := by
        calc (∫ β in (0 : ℝ)..1,
              ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2)))
            ≤ ∫ β in (0 : ℝ)..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
                intervalIntegrable_const hpt
          _ = 1 := by simp
      refine le_trans hbound ?_
      have h1 : (1 : ℝ) ≤ max (R₀ (coeffConst c d)) 1 := le_max_right _ _
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) :=
        one_le_pow₀ (by exact_mod_cast hN)
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) :=
            mul_le_mul h1 h2 (by norm_num) (by linarith)
    · -- 一般情形：用 `P(d−1)`
      have htoNatZ : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (le_of_lt hg)
      have habs : |g| ≤ (N : ℤ) := by
        have h2 : ((g.toNat : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hgN
        rw [htoNatZ] at h2
        rw [abs_of_pos hg]
        exact h2
      have hcoeff : ∀ j, j ≤ d - 1 →
          |diffCoeff a d g j| ≤ (coeffConst c d : ℤ) * (N : ℤ) ^ ((d - 1) - j) := by
        intro j hj
        exact diffCoeff_bound' (a := a) (d := d) (h := g) (c := c) (N := N) ha habs j (by omega)
      have hblast : diffCoeff a d g (d - 1) ≠ 0 := by
        rw [diffCoeff_last hd1 g]
        exact mul_ne_zero had (by exact_mod_cast (show d ≠ 0 by omega))
      have hres := hR₀b (coeffConst c d) (N - g.toNat) h1pos (diffCoeff a d g) hblast hcoeff
      rw [hexp] at hres
      refine le_trans hres ?_
      apply mul_le_mul_of_nonneg_right (le_max_left _ _)
      positivity
  -- 分 `h` 的符号
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- `h < 0`：换成 `−h > 0`
    have htoNat : (-h).toNat ≤ N := by
      have h1 : (((-h).toNat : ℕ) : ℤ) = -h := Int.toNat_of_nonneg (by omega)
      have h2 : (((-h).toNat : ℕ) : ℤ) ≤ (N : ℤ) := by rw [h1]; linarith
      exact_mod_cast h2
    have heq : (∫ α in (0 : ℝ)..1, ‖T (polyEval a d) N α h‖ ^ (8 ^ (d - 2)))
        = ∫ α in (0 : ℝ)..1, ‖T (polyEval a d) N α (-h)‖ ^ (8 ^ (d - 2)) := by
      apply intervalIntegral.integral_congr
      intro α _
      have hh := norm_T_neg (f := polyEval a d) (N := N) (h := -h) (by omega) htoNat α
      rw [show ‖T (polyEval a d) N α h‖ = ‖T (polyEval a d) N α (-h)‖ by
        simpa using hh]
    rw [heq]
    exact main (-h) (by omega) htoNat
  · -- `h > 0`
    have htoNatN : h.toNat ≤ N := by
      have h1 : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg (by omega)
      have h2 : ((h.toNat : ℕ) : ℤ) ≤ (N : ℤ) := by rw [h1]; exact hle2
      exact_mod_cast h2
    exact main h hpos htoNatN
-/

/-- 不出现在 `QSet` 中的频率对应的计数为 `0`。 -/
theorem BCount_eq_zero_of_not_mem {f : ℤ → ℤ} {N : ℕ} {h : ℤ} {s : ℕ} {Q : ℤ}
    (hQ : Q ∉ QSet f N h s) : BCount f N h s Q = 0 := by
  rw [BCount]
  by_contra hne
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [Finset.mem_filter] at hp
  obtain ⟨hpS, hpq⟩ := hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
  apply hQ
  rw [QSet]
  refine Finset.mem_biUnion.mpr ⟨Qsum f h p.2, Finset.mem_image_of_mem _ hp2, ?_⟩
  refine Finset.mem_image.mpr ⟨Qsum f h p.1, Finset.mem_image_of_mem _ hp1, ?_⟩
  rw [← hpq]

set_option maxHeartbeats 2000000 in
/-- **`BCount` 被 `L¹` 范数控制**：`BCount f N h s Q ≤ ∫₀¹‖b_h‖^{2s} dα`。 -/
theorem BCount_le_integral (f : ℤ → ℤ) (N : ℕ) (h : ℤ) (s : ℕ) (Q : ℤ) :
    (BCount f N h s Q : ℝ) ≤ ∫ α in (0 : ℝ)..1, ‖T f N α h‖ ^ (2 * s) := by
  classical
  rcases Classical.em (Q ∈ QSet f N h s) with hQmem | hQnot
  · -- (a) `BCount Q` 是 Fourier 系数
    have hmain : (∫ α in (0 : ℝ)..1,
        ((Complex.normSq (T f N α h) : ℝ) : ℂ) ^ s * e (-((Q : ℝ) * α)))
        = (BCount f N h s Q : ℂ) := by
      have hpt : ∀ α : ℝ, ((Complex.normSq (T f N α h) : ℝ) : ℂ) ^ s * e (-((Q : ℝ) * α))
          = ∑ Q' ∈ QSet f N h s,
              (BCount f N h s Q' : ℂ) * e (((Q' - Q : ℤ) : ℝ) * α) := by
        intro α
        rw [normSq_pow_T_fiber f N h α s, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun Q' _ => ?_)
        rw [mul_assoc, ← e_add]
        congr 1
        push_cast
        ring
      have hcont : ∀ Q' ∈ QSet f N h s, Continuous fun α : ℝ =>
          (BCount f N h s Q' : ℂ) * e (((Q' - Q : ℤ) : ℝ) * α) := by
        intro Q' _
        exact continuous_const.mul (continuous_e_mul _)
      simp_rw [hpt]
      rw [integral_finsetSum_cont _ _ hcont]
      have hterm : ∀ Q' ∈ QSet f N h s,
          (∫ α in (0 : ℝ)..1, (BCount f N h s Q' : ℂ) * e (((Q' - Q : ℤ) : ℝ) * α))
            = (BCount f N h s Q' : ℂ) * (if Q' = Q then 1 else 0) := by
        intro Q' _
        rw [intervalIntegral.integral_const_mul, integral_e_mul_int]
        by_cases hq : Q' - Q = 0
        · have hq' : Q' = Q := by omega
          rw [if_pos hq, if_pos hq', mul_one]
        · have hq' : Q' ≠ Q := by omega
          rw [if_neg hq, if_neg hq', mul_zero]
      rw [Finset.sum_congr rfl hterm]
      rw [show (∑ Q' ∈ QSet f N h s, (BCount f N h s Q' : ℂ) * (if Q' = Q then 1 else 0))
          = ∑ Q' ∈ QSet f N h s, (if Q' = Q then (BCount f N h s Q' : ℂ) else 0) from by
        refine Finset.sum_congr rfl (fun Q' _ => ?_)
        by_cases hq : Q' = Q <;> simp [hq]]
      rw [Finset.sum_ite_eq']
      simp [hQmem]
    -- (b) 取模
    have hnorm : ‖(BCount f N h s Q : ℂ)‖ ≤ ∫ α in (0 : ℝ)..1,
        ‖((Complex.normSq (T f N α h) : ℝ) : ℂ) ^ s * e (-((Q : ℝ) * α))‖ := by
      rw [← hmain]
      exact intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (by norm_num)
    rw [Complex.norm_natCast] at hnorm
    refine le_trans hnorm ?_
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro α _
    show ‖((Complex.normSq (T f N α h) : ℝ) : ℂ) ^ s * e (-((Q : ℝ) * α))‖
      = ‖T f N α h‖ ^ (2 * s)
    rw [norm_mul, norm_pow, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, ← pow_mul]
  · -- 不在 `QSet` 中：计数为零
    rw [BCount_eq_zero_of_not_mem hQnot]
    simp only [Nat.cast_zero]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro α _
    positivity

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringQuadraticFibers.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringQuadraticFibers
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringQuadraticFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringQuadratic.lean#L1-L639
   Modified for this repository. Local imports use their D5 module paths.
   This file contains one segment of a split upstream module.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.unusedVariables false

open Finset intervalIntegral

set_option maxHeartbeats 1000000

namespace Waring

/-- `e(Σ x) = ∏ e(x)`。 -/
theorem e_sum (ι : Type) [Fintype ι] (x : ι → ℝ) : e (∑ i, x i) = ∏ i, e (x i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- `e((Σ x)·α) = ∏ e(x·α)`。 -/
theorem e_sum_mul (ι : Type) [Fintype ι] (x : ι → ℝ) (α : ℝ) :
    e ((∑ i, x i) * α) = ∏ i, e (x i * α) := by
  rw [show (∑ i, x i) * α = ∑ i, x i * α from Finset.sum_mul ..]
  exact e_sum ι (fun i => x i * α)

/-- `α ↦ e(c·α)` 连续。 -/
theorem continuous_e_comp (c : ℝ) : Continuous fun α : ℝ => e (c * α) := by
  unfold e
  fun_prop

/-- 二次形式 `f(n) = a n² + b n`（整系数）。 -/
def qf (a b : ℤ) (n : ℤ) : ℤ := a * n ^ 2 + b * n

/-- 四元组的 `f`-和 `∑_{i<4} f(pᵢ)`。 -/
def qf4 (a b : ℤ) {N : ℕ} (p : Fin 4 → Fin (N + 1)) : ℤ :=
  ∑ i : Fin 4, qf a b ((p i : ℕ) : ℤ)

/-- 一般二次形式的指数和 `∑_{n≤ N} e(α f(n))`。 -/
noncomputable def qSum (a b : ℤ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n : Fin (N + 1), e ((qf a b (n : ℤ) : ℝ) * α)

/-- `qSum⁴` 展开成四重和。 -/
theorem qSum_pow_four (a b : ℤ) (N : ℕ) (α : ℝ) :
    qSum a b N α ^ 4 = ∑ p : Fin 4 → Fin (N + 1),
      e (((qf4 a b p) : ℝ) * α) := by
  unfold qSum
  rw [Finset.sum_pow']
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl ?_
  intro p _
  simp only [qf4, qf]
  push_cast
  rw [e_sum_mul]

/-- `conj (qSum)⁴` 展开成四重和。 -/
theorem conj_qSum_pow_four (a b : ℤ) (N : ℕ) (α : ℝ) :
    (starRingEnd ℂ) (qSum a b N α) ^ 4 = ∑ p : Fin 4 → Fin (N + 1),
      e (-(((qf4 a b p) : ℝ) * α)) := by
  unfold qSum
  rw [map_sum, Finset.sum_pow']
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl ?_
  intro p _
  have step1 : (∏ i : Fin 4,
      (starRingEnd ℂ) (e ((qf a b ((p i : ℕ) : ℤ) : ℝ) * α)))
      = ∏ i : Fin 4, e (((-(qf a b ((p i : ℕ) : ℤ)) : ℤ) : ℝ) * α) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← e_neg]
    congr 1
    push_cast
    ring
  rw [step1, ← e_sum_mul]
  congr 1
  rw [qf4]
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

/-- 八元组「`f`-和相等」的计数。 -/
noncomputable def qEqCount (a b : ℤ) (N : ℕ) : ℕ :=
  ((Finset.univ : Finset
      ((Fin 4 → Fin (N + 1)) × (Fin 4 → Fin (N + 1)))).filter
    (fun pq => qf4 a b pq.1 = qf4 a b pq.2)).card

/-- **矩 = 计数**（一般二次形式的八次矩）。 -/
theorem integral_normSq_pow_four_q (a b : ℤ) (N : ℕ) :
    (∫ α in (0 : ℝ)..1, (Complex.normSq (qSum a b N α)) ^ 4)
      = (qEqCount a b N : ℝ) := by
  have hfun : ∀ α : ℝ, (((Complex.normSq (qSum a b N α)) ^ 4 : ℝ) : ℂ)
      = ((starRingEnd ℂ) (qSum a b N α)) ^ 4 * (qSum a b N α) ^ 4 := by
    intro α
    rw [Complex.ofReal_pow, Complex.normSq_eq_conj_mul_self]
    ring
  have hcomb : ∀ (p q : Fin 4 → Fin (N + 1)) (α : ℝ),
      e (-(((qf4 a b p) : ℝ) * α)) * e (((qf4 a b q) : ℝ) * α)
      = e (((↑(qf4 a b q - qf4 a b p)) : ℝ) * α) := by
    intro p q α
    rw [← e_add]
    congr 1
    push_cast
    ring
  have hstep : ∀ pq : (Fin 4 → Fin (N + 1)) × (Fin 4 → Fin (N + 1)),
      (∫ α in (0 : ℝ)..1, e (((↑(qf4 a b pq.2 - qf4 a b pq.1)) : ℝ) * α))
        = (if qf4 a b pq.1 = qf4 a b pq.2 then 1 else 0) := by
    intro pq
    set m : ℤ := qf4 a b pq.2 - qf4 a b pq.1 with hm
    rw [show (((↑(qf4 a b pq.2 - qf4 a b pq.1)) : ℝ)) = (m : ℝ) from by rw [hm]]
    rw [integral_e_mul_int]
    by_cases h : qf4 a b pq.1 = qf4 a b pq.2
    · have hz : m = 0 := by rw [hm, h]; ring
      simp [h, hz]
    · have hz : m ≠ 0 := by
        rw [hm]
        intro hz
        exact h (by linarith)
      simp [h, hz]
  have hcont : ∀ p : Fin 4 → Fin (N + 1),
      Continuous fun α : ℝ => ∑ q : Fin 4 → Fin (N + 1),
        e (((↑(qf4 a b q - qf4 a b p)) : ℝ) * α) := by
    intro p
    exact continuous_finsetSum _ (fun q _ => continuous_e_comp _)
  have hswap : (∫ α in (0 : ℝ)..1, ∑ p : (Fin 4 → Fin (N + 1)),
      ∑ q : (Fin 4 → Fin (N + 1)), e (((↑(qf4 a b q - qf4 a b p)) : ℝ) * α))
      = ∑ p : (Fin 4 → Fin (N + 1)), ∑ q : (Fin 4 → Fin (N + 1)),
          ∫ α in (0 : ℝ)..1, e (((↑(qf4 a b q - qf4 a b p)) : ℝ) * α) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro p _
      rw [intervalIntegral.integral_finsetSum]
      intro q _
      exact Continuous.intervalIntegrable (continuous_e_comp _) 0 1
    · intro p _
      exact Continuous.intervalIntegrable (hcont p) 0 1
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hfun, conj_qSum_pow_four, qSum_pow_four]
  simp only [Finset.sum_mul_sum]
  simp_rw [hcomb]
  rw [hswap]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => hstep (p, q)))]
  rw [← Fintype.sum_prod_type
    (f := fun pq : (Fin 4 → Fin (N + 1)) × (Fin 4 → Fin (N + 1)) =>
      if qf4 a b pq.1 = qf4 a b pq.2 then (1 : ℂ) else 0)]
  rw [Finset.sum_boole]
  norm_cast

/-- `(h,m)` 形式的计数：`∑ᵢ hᵢ(a mᵢ + b) = 0`。 -/
noncomputable def qHMCount (a b : ℤ) (N : ℕ) : ℕ :=
  (((hBox N).product (mBox N)).filter
    (fun hm => (∑ i : Fin 4, hm.1 i * (a * hm.2 i + b)) = 0)).card

/-- `toHM` 的像落在 `hBox × mBox` 里。 -/
theorem toHM_mem_box (N : ℕ) (pq : (Fin 4 → Fin (N + 1)) × (Fin 4 → Fin (N + 1))) :
    toHM N pq ∈ (hBox N).product (mBox N) := by
  have h1 : (fun i => (pq.1 i : ℤ) - (pq.2 i : ℤ)) ∈ hBox N := by
    rw [hBox, Fintype.mem_piFinset]
    intro i
    have h1' : (0 : ℤ) ≤ (pq.1 i : ℤ) := Int.natCast_nonneg _
    have h2' : (pq.2 i : ℤ) ≤ (N : ℤ) := by
      have := (pq.2 i).isLt
      exact_mod_cast (Nat.lt_succ_iff.mp this)
    have h3' : (0 : ℤ) ≤ (pq.2 i : ℤ) := Int.natCast_nonneg _
    have h4' : (pq.1 i : ℤ) ≤ (N : ℤ) := by
      have := (pq.1 i).isLt
      exact_mod_cast (Nat.lt_succ_iff.mp this)
    rw [Finset.mem_Icc]
    constructor <;> linarith
  have h2 : (fun i => (pq.1 i : ℤ) + (pq.2 i : ℤ)) ∈ mBox N := by
    rw [mBox, Fintype.mem_piFinset]
    intro i
    have h1' : (0 : ℤ) ≤ (pq.1 i : ℤ) := Int.natCast_nonneg _
    have h2' : (pq.1 i : ℤ) ≤ (N : ℤ) := by
      have := (pq.1 i).isLt
      exact_mod_cast (Nat.lt_succ_iff.mp this)
    have h3' : (0 : ℤ) ≤ (pq.2 i : ℤ) := Int.natCast_nonneg _
    have h4' : (pq.2 i : ℤ) ≤ (N : ℤ) := by
      have := (pq.2 i).isLt
      exact_mod_cast (Nat.lt_succ_iff.mp this)
    rw [Finset.mem_Icc]
    constructor <;> linarith
  exact Finset.mem_product.mpr ⟨h1, h2⟩

/-- `toHM` 单射。 -/
theorem toHM_inj (N : ℕ) :
    ∀ pq : (Fin 4 → Fin (N + 1)) × (Fin 4 → Fin (N + 1)),
      ∀ pq' : (Fin 4 → Fin (N + 1)) × (Fin 4 → Fin (N + 1)),
      toHM N pq = toHM N pq' → pq = pq' := by
  intro pq pq' heq
  simp only [toHM, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hp : pq.1 = pq'.1 := by
    funext i
    have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    have h : (pq.1 i : ℤ) = (pq'.1 i : ℤ) := by linarith
    omega
  have hq : pq.2 = pq'.2 := by
    funext i
    have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    have h : (pq.2 i : ℤ) = (pq'.2 i : ℤ) := by linarith
    omega
  exact Prod.ext hp hq

/-- **换变量**：`f`-和相等的计数不超过 `(h,m)` 计数。 -/
theorem qEqCount_le_qHMCount (a b : ℤ) (N : ℕ) : qEqCount a b N ≤ qHMCount a b N := by
  classical
  refine Finset.card_le_card_of_injOn (toHM N) ?_ ?_
  · intro pq hpq
    rw [Finset.mem_coe, Finset.mem_filter] at hpq
    obtain ⟨-, hpq⟩ := hpq
    simp only [qf4] at hpq
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨toHM_mem_box N pq, ?_⟩
    have hsq : ∀ i : Fin 4,
        ((pq.1 i : ℤ) - (pq.2 i : ℤ)) * (a * ((pq.1 i : ℤ) + (pq.2 i : ℤ)) + b)
          = qf a b ((pq.1 i : ℕ) : ℤ) - qf a b ((pq.2 i : ℕ) : ℤ) := by
      intro i
      unfold qf
      ring
    show (∑ i : Fin 4, ((pq.1 i : ℤ) - (pq.2 i : ℤ))
      * (a * ((pq.1 i : ℤ) + (pq.2 i : ℤ)) + b)) = 0
    rw [Finset.sum_congr rfl (fun i _ => hsq i), Finset.sum_sub_distrib, hpq]
    ring
  · exact fun x _ y _ hxy => toHM_inj N x y hxy

/-- 二元部分和盒子 `[−H,H]² × [0,M]²`。 -/
noncomputable def qPbox2 (H M : ℕ) : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  (box2 (-(H : ℤ)) (H : ℤ)).product (box2 (0 : ℤ) (M : ℤ))

/-- 二元部分和 `h₀(a m₀ + b) + h₁(a m₁ + b)`。 -/
def qAval (a b : ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℤ :=
  a * (p.1 0 * p.2 0 + p.1 1 * p.2 1) + b * (p.1 0 + p.1 1)

/-- 二元部分和计数。 -/
noncomputable def qQ (a b : ℤ) (H M : ℕ) (n : ℤ) : ℕ :=
  ((qPbox2 H M).filter (fun p => qAval a b p = n)).card

/-- `box2 0 M` 的基数。 -/
theorem box2_zero_card (M : ℕ) : (box2 (0 : ℤ) (M : ℤ)).card = (M + 1) ^ 2 := by
  rw [box2, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  have h : (M : ℤ) + 1 - 0 = (M : ℤ) + 1 := by ring
  rw [h]
  omega

/-- **对接**：`qHMCount` 不超过 `(Pbox2 × Pbox2)` 中的 `A + A' = 0` 计数。 -/
theorem qHMCount_le_qHMCount2 (a b : ℤ) (N : ℕ) :
    qHMCount a b N ≤
      (((qPbox2 N (2 * N)).product (qPbox2 N (2 * N))).filter
        (fun pq => qAval a b pq.1 + qAval a b pq.2 = 0)).card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun hm : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      (((split4 hm.1).1, (split4 hm.2).1), ((split4 hm.1).2, (split4 hm.2).2))) ?_ ?_
  · intro hm hhm
    rw [Finset.mem_coe, Finset.mem_filter] at hhm
    obtain ⟨hhmS, hhm0⟩ := hhm
    have hh1 : hm.1 ∈ hBox N := ((Finset.mem_product).mp hhmS).1
    have hh2 : hm.2 ∈ mBox N := ((Finset.mem_product).mp hhmS).2
    rw [hBox, Fintype.mem_piFinset] at hh1
    rw [mBox, Fintype.mem_piFinset] at hh2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [box2, Fintype.mem_piFinset]
        intro i
        have := hh1 ⟨i.val, by omega⟩
        simpa [split4] using this
      · rw [box2, Fintype.mem_piFinset]
        intro i
        have := hh2 ⟨i.val, by omega⟩
        simpa [split4] using this
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [box2, Fintype.mem_piFinset]
        intro i
        have := hh1 ⟨i.val + 2, by omega⟩
        simpa [split4] using this
      · rw [box2, Fintype.mem_piFinset]
        intro i
        have := hh2 ⟨i.val + 2, by omega⟩
        simpa [split4] using this
    · have hsum := hhm0
      rw [sum_fin4] at hsum
      have hgoal : qAval a b ((split4 hm.1).1, (split4 hm.2).1)
          + qAval a b ((split4 hm.1).2, (split4 hm.2).2)
          = hm.1 0 * (a * hm.2 0 + b) + hm.1 1 * (a * hm.2 1 + b)
            + hm.1 2 * (a * hm.2 2 + b) + hm.1 3 * (a * hm.2 3 + b) := by
        obtain ⟨e1, e2⟩ := split4_fst_val hm.1
        obtain ⟨e3, e4⟩ := split4_fst_val hm.2
        obtain ⟨e5, e6⟩ := split4_snd_val hm.1
        obtain ⟨e7, e8⟩ := split4_snd_val hm.2
        simp only [qAval, e1, e2, e3, e4, e5, e6, e7, e8]
        ring
      rw [hgoal, hsum]
  · intro x _ y _ hxy
    obtain ⟨h1, m1⟩ := x
    obtain ⟨h2, m2⟩ := y
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨hh1, hm1⟩, hh2, hm2⟩ := hxy
    have hsp1 : split4 h1 = split4 h2 := Prod.ext hh1 hh2
    have hsp2 : split4 m1 = split4 m2 := Prod.ext hm1 hm2
    rw [split4_injective hsp1, split4_injective hsp2]

/-- **Fubini 展开**：`qHMCount` 不超过 `Σ_n qQ(n)·qQ(−n)`。 -/
theorem qHMCount_le_sum_qQ (a b : ℤ) (N : ℕ) (K : ℤ)
    (hK : ∀ p ∈ qPbox2 N (2 * N), |qAval a b p| ≤ K) :
    qHMCount a b N ≤
      ∑ n ∈ Finset.Icc (-K) K, qQ a b N (2 * N) n * qQ a b N (2 * N) (-n) := by
  classical
  set P : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) := qPbox2 N (2 * N) with hP
  -- 内层：每个 `p` 贡献 `qQ(−A p)`
  have hstep1 : (((P.product P).filter (fun pq => qAval a b pq.1 + qAval a b pq.2 = 0)).card)
      = ∑ p ∈ P, qQ a b N (2 * N) (-(qAval a b p)) := by
    rw [Finset.card_filter]
    rw [show (∑ i ∈ P.product P,
          (if qAval a b i.1 + qAval a b i.2 = 0 then (1 : ℕ) else 0))
        = ∑ p ∈ P, ∑ q ∈ P,
          (if qAval a b p + qAval a b q = 0 then (1 : ℕ) else 0) from
      Finset.sum_product P P (fun i => if qAval a b i.1 + qAval a b i.2 = 0 then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hc : (P.filter (fun q => qAval a b p + qAval a b q = 0))
        = (P.filter (fun q => qAval a b q = -(qAval a b p))) := by
      apply Finset.filter_congr
      intro q _
      constructor <;> intro h <;> linarith
    rw [← Finset.card_filter]
    rw [hc]
    rw [show (P.filter (fun q => qAval a b q = -(qAval a b p)))
        = ((qPbox2 N (2 * N)).filter (fun q => qAval a b q = -(qAval a b p))) from by rw [hP]]
    rw [← qQ]
  -- 外层：按 `n = A p` 展开
  refine le_trans (qHMCount_le_qHMCount2 a b N) ?_
  rw [show (((qPbox2 N (2 * N)).product (qPbox2 N (2 * N))).filter
        (fun pq => qAval a b pq.1 + qAval a b pq.2 = 0)).card
      = ∑ p ∈ P, qQ a b N (2 * N) (-(qAval a b p)) from hstep1]
  have hpoint : ∀ p ∈ P, qQ a b N (2 * N) (-(qAval a b p))
      = ∑ n ∈ Finset.Icc (-K) K,
          (if qAval a b p = n then qQ a b N (2 * N) (-n) else 0) := by
    intro p hp
    rw [Finset.sum_ite_eq]
    rw [if_pos (by
      rw [Finset.mem_Icc]
      have h := hK p hp
      rw [abs_le] at h
      exact h)]
  rw [Finset.sum_congr rfl (fun p hp => hpoint p hp)]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun n _ => ?_)
  rw [← Finset.sum_filter]
  have hcard : (P.filter (fun x => qAval a b x = n)).card = qQ a b N (2 * N) n := by
    rw [qQ, ← hP]
  rw [Finset.sum_const, hcard]
  simp

/-- `prim (a·h)` 与 `prim h` 的坐标绝对值相同。 -/
theorem prim_smul_natAbs (a : ℤ) (ha : a ≠ 0) {h : Fin 2 → ℤ} (hh : h ≠ 0) (i : Fin 2) :
    (prim (fun j => a * h j) i).natAbs = (prim h i).natAbs := by
  have hG : Nat.gcd ((a * h 0).natAbs) ((a * h 1).natAbs)
      = a.natAbs * Nat.gcd (h 0).natAbs (h 1).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
  have hdvd : ∀ j : Fin 2, ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ h j := by
    intro j
    have h1 := Int.gcd_dvd_left (h 0) (h 1)
    have h2 := Int.gcd_dvd_right (h 0) (h 1)
    rw [Int.gcd_eq_natAbs] at h1 h2
    fin_cases j
    · exact h1
    · exact h2
  have hdvdA : ∀ j : Fin 2,
      ((Nat.gcd ((a * h 0).natAbs) ((a * h 1).natAbs) : ℕ) : ℤ) ∣ a * h j := by
    intro j
    have hgoal : Nat.gcd ((a * h 0).natAbs) ((a * h 1).natAbs) ∣ (a * h j).natAbs := by
      rw [hG, Int.natAbs_mul]
      fin_cases j
      · exact mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_left _ _)
      · exact mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right _ _)
    rw [← Int.natAbs_dvd_natAbs]
    simpa using hgoal
  have hdvdA' : ((a.natAbs * Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ a * h i := by
    rw [← hG]
    exact hdvdA i
  have hprimA : prim (fun j => a * h j) i
      = a * h i / ((a.natAbs * Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) := by
    unfold prim
    rw [hG]
  have hprimB : prim h i = h i / ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) := rfl
  rw [hprimA, hprimB]
  rw [Int.natAbs_ediv_of_dvd hdvdA', Int.natAbs_ediv_of_dvd (hdvd i)]
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.mul_div_mul_left _ _ (Int.natAbs_pos.mpr ha)

/-- 纤维界：`h ≠ 0` 时，`a(h₀m₀+h₁m₁) + b(h₀+h₁) = n` 在 `[0,M]²` 中的
解数不超过 `M/max|prim h| + 1`。 -/
theorem qQ_fiber_le (a b : ℤ) (ha : a ≠ 0) (M : ℕ) (n : ℤ) {h : Fin 2 → ℤ}
    (hh : h ≠ 0) :
    ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ =>
      a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = n)).card
      ≤ M / max (prim h 0).natAbs (prim h 1).natAbs + 1 := by
  classical
  have hAne : (fun j => a * h j) ≠ 0 := by
    intro hzero
    apply hh
    funext i
    have hi := congrFun hzero i
    simp only [Pi.zero_apply] at hi
    exact mul_left_cancel₀ ha (by simpa using hi)
  have hfilter : (box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ =>
      a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = n)
      = (box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ =>
        (a * h 0) * m 0 + (a * h 1) * m 1 = n - b * (h 0 + h 1)) := by
    refine Finset.filter_congr (fun m _ => ?_)
    constructor
    · intro hm
      have hring : (a * h 0) * m 0 + (a * h 1) * m 1
          = a * (h 0 * m 0 + h 1 * m 1) := by ring
      linarith
    · intro hm
      have hring : a * (h 0 * m 0 + h 1 * m 1)
          = (a * h 0) * m 0 + (a * h 1) * m 1 := by ring
      linarith
  rw [hfilter]
  refine le_trans (fiber_le_gcd hAne M (n - b * (h 0 + h 1))) ?_
  rw [prim_smul_natAbs a ha hh 0, prim_smul_natAbs a ha hh 1]

/-- **纤维非空 ⟹ `gcd | n`**。 -/
theorem gcond_of_fiber (a b : ℤ) (M : ℕ) (n : ℤ) {h : Fin 2 → ℤ}
    {m : Fin 2 → ℤ} (hm : a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = n) :
    gcond n h := by
  unfold gcond
  have hdvd : ∀ j : Fin 2, ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ h j := by
    intro j
    have h1 := Int.gcd_dvd_left (h 0) (h 1)
    have h2 := Int.gcd_dvd_right (h 0) (h 1)
    rw [Int.gcd_eq_natAbs] at h1 h2
    fin_cases j
    · exact h1
    · exact h2
  have hdvdsum : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ) ∣ h 0 + h 1 :=
    dvd_add (hdvd 0) (hdvd 1)
  have hdvdprod : ((Nat.gcd (h 0).natAbs (h 1).natAbs : ℕ) : ℤ)
      ∣ h 0 * m 0 + h 1 * m 1 :=
    dvd_add (dvd_mul_of_dvd_left (hdvd 0) (m 0)) (dvd_mul_of_dvd_left (hdvd 1) (m 1))
  rw [← hm]
  exact dvd_add (dvd_mul_of_dvd_right hdvdprod a) (dvd_mul_of_dvd_right hdvdsum b)

/-- `qQ` 按 `h` 拆成纤维的卡片和。 -/
theorem qQ_eq_sum_fiber (a b : ℤ) (H M : ℕ) (n : ℤ) :
    qQ a b H M n = ∑ h ∈ box2 (-(H : ℤ)) (H : ℤ),
      ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ =>
        a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = n)).card := by
  classical
  rw [qQ, Finset.card_filter, qPbox2]
  rw [show (∑ i ∈ (box2 (-(H : ℤ)) (H : ℤ)).product (box2 (0 : ℤ) (M : ℤ)),
        (if qAval a b i = n then (1 : ℕ) else 0))
      = ∑ h ∈ box2 (-(H : ℤ)) (H : ℤ), ∑ m ∈ box2 (0 : ℤ) (M : ℤ),
        (if qAval a b (h, m) = n then (1 : ℕ) else 0) from
    Finset.sum_product _ _ _]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rfl

/-- **Lemma 3（一般二次形式版）**：`qQ(H,M;n) ≤ 4H(H+1) + 8HM·σ₋₁(|n|)`（`n ≠ 0`）。 -/
theorem qQ_le_sigma (a b : ℤ) (ha : a ≠ 0) (H M : ℕ) {n : ℤ} (hn : n ≠ 0) :
    (qQ a b H M n : ℚ) ≤ 4 * (H : ℚ) * ((H : ℚ) + 1)
      + 8 * (H : ℚ) * (M : ℚ) * sigmaMinusOne n.natAbs := by
  classical
  set B : Finset (Fin 2 → ℤ) := box2 (-(H : ℤ)) (H : ℤ) with hB
  set D : Finset (Fin 2 → ℤ) := box2 (0 : ℤ) (M : ℤ) with hD
  set F : (Fin 2 → ℤ) → ℕ := fun h => (D.filter (fun m : Fin 2 → ℤ =>
      a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = n)).card with hF
  set Sf : Finset (Fin 2 → ℤ) := B.filter (fun h : Fin 2 → ℤ => h ≠ 0 ∧ gcond n h) with hSf
  have hQ : qQ a b H M n = ∑ h ∈ B, F h := qQ_eq_sum_fiber a b H M n
  -- 去掉 h = 0
  have hzero : F 0 = 0 := by
    rw [hF]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _ hm
    apply hn
    have h' : a * (((0 : Fin 2 → ℤ) 0) * m 0 + ((0 : Fin 2 → ℤ) 1) * m 1)
        + b * ((0 : Fin 2 → ℤ) 0 + (0 : Fin 2 → ℤ) 1) = n := hm
    simpa using h'.symm
  have h1 : (∑ h ∈ B, F h) = ∑ h ∈ B.filter (fun h : Fin 2 → ℤ => h ≠ 0), F h := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro h hB hnotmem
    by_cases h0 : h = 0
    · rw [h0]
      exact hzero
    · exact absurd (by rw [Finset.mem_filter]; exact ⟨hB, h0⟩) hnotmem
  -- 去掉 gcd ∤ n 的 h
  have h2 : (∑ h ∈ B.filter (fun h : Fin 2 → ℤ => h ≠ 0), F h) = ∑ h ∈ Sf, F h := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro h hh
      rw [hSf, Finset.mem_filter] at hh
      rw [Finset.mem_filter]
      exact ⟨hh.1, hh.2.1⟩
    · intro h hh hnotmem
      rw [Finset.mem_filter] at hh
      obtain ⟨hB, hne⟩ := hh
      have hc : ¬ gcond n h := by
        intro hc'
        exact hnotmem (by rw [hSf, Finset.mem_filter]; exact ⟨hB, hne, hc'⟩)
      rw [hF]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ hm
      exact hc (gcond_of_fiber a b M n hm)
  -- 逐项界
  have h3 : ((∑ h ∈ Sf, F h : ℕ) : ℚ) ≤ ∑ h ∈ Sf,
      ((M : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)) + 1) := by
    push_cast
    refine Finset.sum_le_sum (fun h hh => ?_)
    rw [hSf, Finset.mem_filter] at hh
    obtain ⟨-, hne, -⟩ := hh
    have hb := qQ_fiber_le a b ha M n hne
    have hFF : F h = ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ =>
        a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = n)).card := by
      rw [hF, hD]
    rw [hFF]
    have hcast : (((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ =>
        a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = n)).card : ℚ) ≤
        ((M / max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ) + 1 := by
      exact_mod_cast hb
    have hdiv : ((M / max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ) ≤
        (M : ℚ) / ((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ) := Nat.cast_div_le
    have hdiv' : ((M / max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ) ≤
        (M : ℚ) / max ((prim h 0).natAbs : ℚ) ((prim h 1).natAbs : ℚ) := by
      rw [← Nat.cast_max]
      exact hdiv
    linarith [hcast, hdiv']
  -- 拆分求和
  have h4 : (∑ h ∈ Sf, ((M : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)) + 1))
      = (M : ℚ) * (∑ h ∈ Sf,
          (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
        + (∑ h ∈ Sf, (1 : ℚ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [mul_one_div]
  have h5 : (∑ h ∈ Sf, (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
      ≤ 8 * (H : ℚ) * sigmaMinusOne n.natAbs := by
    rw [hSf, hB]
    exact sum_inv_prim_le hn H
  have h6 : (∑ h ∈ Sf, (1 : ℚ)) ≤ 4 * (H : ℚ) * ((H : ℚ) + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : Sf.card ≤ 4 * H * (H + 1) := by
      have hsub : Sf ⊆ B.filter (fun h : Fin 2 → ℤ => h ≠ 0) := by
        intro h hh
        rw [hSf, Finset.mem_filter] at hh
        exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1⟩
      have hc1 : Sf.card ≤ (B.filter (fun h : Fin 2 → ℤ => h ≠ 0)).card :=
        Finset.card_le_card hsub
      rw [hB, card_box2_ne_zero H] at hc1
      refine le_trans hc1 ?_
      have hsq : (2 * H + 1) ^ 2 = 4 * H * (H + 1) + 1 := by ring
      rw [hsq, Nat.add_sub_cancel]
    exact_mod_cast hcard
  calc (qQ a b H M n : ℚ) = ((∑ h ∈ Sf, F h : ℕ) : ℚ) := by rw [hQ, h1, h2]
    _ ≤ ∑ h ∈ Sf, ((M : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)) + 1) := h3
    _ = (M : ℚ) * (∑ h ∈ Sf,
          (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
        + (∑ h ∈ Sf, (1 : ℚ)) := h4
    _ ≤ (M : ℚ) * (8 * (H : ℚ) * sigmaMinusOne n.natAbs)
        + 4 * (H : ℚ) * ((H : ℚ) + 1) := by
        have hM : (0 : ℚ) ≤ (M : ℚ) := by positivity
        have hMA : (M : ℚ) * (∑ h ∈ Sf,
            (1 : ℚ) / (((max (prim h 0).natAbs (prim h 1).natAbs : ℕ) : ℚ)))
            ≤ (M : ℚ) * (8 * (H : ℚ) * sigmaMinusOne n.natAbs) :=
          mul_le_mul_of_nonneg_left h5 hM
        linarith [hMA, h6]
    _ = 4 * (H : ℚ) * ((H : ℚ) + 1)
        + 8 * (H : ℚ) * (M : ℚ) * sigmaMinusOne n.natAbs := by ring

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringQuadratic.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringQuadratic
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringQuadratic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringQuadratic.lean#L640-L1084
   Modified for this repository. Local imports use their D5 module paths.
   This file contains one segment of a split upstream module.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

open Finset intervalIntegral

set_option maxHeartbeats 1000000

namespace Waring

/-- 部分和的界常数 `K = 4N²|a| + 2N|b|`。 -/
def qK (a b : ℤ) (N : ℕ) : ℤ :=
  4 * (N : ℤ) ^ 2 * (a.natAbs : ℤ) + 2 * (N : ℤ) * (b.natAbs : ℤ)

/-- `qK` 非负。 -/
theorem qK_nonneg (a b : ℤ) (N : ℕ) : 0 ≤ qK a b N := by
  unfold qK
  positivity

/-- **部分和的范围**：`|qAval p| ≤ qK a b N`。 -/
theorem qAval_bound (a b : ℤ) (N : ℕ) {p : (Fin 2 → ℤ) × (Fin 2 → ℤ)}
    (hp : p ∈ qPbox2 N (2 * N)) : |qAval a b p| ≤ qK a b N := by
  have hp1 : p.1 ∈ box2 (-(N : ℤ)) (N : ℤ) := ((Finset.mem_product).mp hp).1
  have hp2 : p.2 ∈ box2 (0 : ℤ) ((2 * N : ℕ) : ℤ) := ((Finset.mem_product).mp hp).2
  rw [box2, Fintype.mem_piFinset] at hp1 hp2
  have hb1 : |p.1 0| ≤ (N : ℤ) := by
    have := Finset.mem_Icc.mp (hp1 0); rw [abs_le]; exact this
  have hb2 : |p.1 1| ≤ (N : ℤ) := by
    have := Finset.mem_Icc.mp (hp1 1); rw [abs_le]; exact this
  have hb3 : |p.2 0| ≤ (2 * N : ℕ) := by
    have := Finset.mem_Icc.mp (hp2 0)
    rw [abs_of_nonneg this.1]; exact_mod_cast this.2
  have hb4 : |p.2 1| ≤ (2 * N : ℕ) := by
    have := Finset.mem_Icc.mp (hp2 1)
    rw [abs_of_nonneg this.1]; exact_mod_cast this.2
  have hb3' : |p.2 0| ≤ 2 * (N : ℤ) := by push_cast at hb3 ⊢; linarith
  have hb4' : |p.2 1| ≤ 2 * (N : ℤ) := by push_cast at hb4 ⊢; linarith
  have haa : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
  have hbb : |b| = (b.natAbs : ℤ) := Int.abs_eq_natAbs b
  unfold qAval qK
  calc |a * (p.1 0 * p.2 0 + p.1 1 * p.2 1) + b * (p.1 0 + p.1 1)|
      ≤ |a * (p.1 0 * p.2 0 + p.1 1 * p.2 1)| + |b * (p.1 0 + p.1 1)| := abs_add_le _ _
    _ = |a| * |p.1 0 * p.2 0 + p.1 1 * p.2 1| + |b| * |p.1 0 + p.1 1| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * (|p.1 0| * |p.2 0| + |p.1 1| * |p.2 1|) + |b| * (|p.1 0| + |p.1 1|) := by
        have e1 : |p.1 0 * p.2 0 + p.1 1 * p.2 1| ≤ |p.1 0| * |p.2 0| + |p.1 1| * |p.2 1| := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul]
        have e2 : |p.1 0 + p.1 1| ≤ |p.1 0| + |p.1 1| := abs_add_le _ _
        have h1 := mul_le_mul_of_nonneg_left e1 (abs_nonneg a)
        have h2 := mul_le_mul_of_nonneg_left e2 (abs_nonneg b)
        linarith
    _ ≤ |a| * ((N : ℤ) * (2 * (N : ℤ)) + (N : ℤ) * (2 * (N : ℤ)))
          + |b| * ((N : ℤ) + (N : ℤ)) := by
        have h1 : |p.1 0| * |p.2 0| + |p.1 1| * |p.2 1|
            ≤ (N : ℤ) * (2 * (N : ℤ)) + (N : ℤ) * (2 * (N : ℤ)) := by
          have e1 := mul_le_mul hb1 hb3' (abs_nonneg _) (by positivity : (0:ℤ) ≤ N)
          have e2 := mul_le_mul hb2 hb4' (abs_nonneg _) (by positivity : (0:ℤ) ≤ N)
          linarith
        have h2 : |p.1 0| + |p.1 1| ≤ (N : ℤ) + (N : ℤ) := by linarith
        have e1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
        have e2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg b)
        linarith
    _ = 4 * (N : ℤ) ^ 2 * (a.natAbs : ℤ) + 2 * (N : ℤ) * (b.natAbs : ℤ) := by
        rw [haa, hbb]
        ring

/-- **`qQ` 的对称性**：`qQ(−n) = qQ(n)`。 -/
theorem qQ_neg (a b : ℤ) (H M : ℕ) (n : ℤ) : qQ a b H M (-n) = qQ a b H M n := by
  classical
  unfold qQ
  have hboxmem : ∀ p ∈ qPbox2 H M, (-p.1, p.2) ∈ qPbox2 H M := by
    intro p hp
    refine Finset.mem_product.mpr ⟨?_, (Finset.mem_product.mp hp).2⟩
    have hp1 : ∀ i, p.1 i ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
      have h := (Finset.mem_product.mp hp).1
      rw [box2, Fintype.mem_piFinset] at h
      exact h
    rw [box2, Fintype.mem_piFinset]
    intro i
    have hi := hp1 i
    rw [Finset.mem_Icc] at hi ⊢
    simp only [Pi.neg_apply]
    constructor <;> linarith [hi.1, hi.2]
  have hneg : ∀ p : (Fin 2 → ℤ) × (Fin 2 → ℤ), qAval a b (-p.1, p.2) = -qAval a b p := by
    intro p
    unfold qAval
    simp only [Pi.neg_apply]
    ring
  refine Finset.card_bij (fun p _ => (-p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hboxmem p hp.1, by rw [hneg, hp.2]; ring⟩
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    exact Prod.ext (neg_inj.mp h1) h2
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(-q.1, q.2), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hboxmem q hq.1, by rw [hneg, hq.2]⟩
    · simp
/-- **零点的一致界**：`qQ(0) ≤ (M+1)² + 4H(H+1)(M+1)`。 -/
theorem qQ_zero_le (a b : ℤ) (ha : a ≠ 0) (H M : ℕ) :
    qQ a b H M 0 ≤ (M + 1) ^ 2 + 4 * H * (H + 1) * (M + 1) := by
  classical
  rw [qQ_eq_sum_fiber]
  set B : Finset (Fin 2 → ℤ) := box2 (-(H : ℤ)) (H : ℤ) with hB
  set F : (Fin 2 → ℤ) → ℕ := fun h => ((box2 (0 : ℤ) (M : ℤ)).filter
    (fun m : Fin 2 → ℤ => a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = 0)).card with hF
  have h0mem : (0 : Fin 2 → ℤ) ∈ B := by
    rw [hB]
    exact mem_box2_of_abs_le (fun i => by simp)
  have hF0 : F 0 ≤ (M + 1) ^ 2 := by
    have hsub : (box2 (0 : ℤ) (M : ℤ)).filter
        (fun m : Fin 2 → ℤ => a * ((0 : Fin 2 → ℤ) 0 * m 0 + (0 : Fin 2 → ℤ) 1 * m 1)
          + b * ((0 : Fin 2 → ℤ) 0 + (0 : Fin 2 → ℤ) 1) = 0)
        ⊆ box2 (0 : ℤ) (M : ℤ) := Finset.filter_subset _ _
    have h1 : F 0 ≤ (box2 (0 : ℤ) (M : ℤ)).card := by
      rw [hF]
      exact Finset.card_le_card hsub
    rw [box2_zero_card] at h1
    exact h1
  have hpos : ∀ h : Fin 2 → ℤ, h ≠ 0 →
      1 ≤ max (prim h 0).natAbs (prim h 1).natAbs := by
    intro h hh
    have hpne : prim h ≠ 0 := by
      intro hp0
      apply hh
      funext i
      rw [h_eq_gcd_mul_prim h i, congrFun hp0 i]
      simp
    obtain ⟨i, hi⟩ : ∃ i, prim h i ≠ 0 := by
      by_contra hall
      apply hpne
      funext i
      by_contra hc
      exact hall ⟨i, hc⟩
    have h1 : 1 ≤ (prim h i).natAbs := Int.natAbs_pos.mpr hi
    fin_cases i
    · exact le_trans h1 (le_max_left _ _)
    · exact le_trans h1 (le_max_right _ _)
  have hFne : ∀ h ∈ B.erase (0 : Fin 2 → ℤ), F h ≤ M + 1 := by
    intro h hh
    rw [Finset.mem_erase] at hh
    obtain ⟨hne, hB⟩ := hh
    have hb := qQ_fiber_le a b ha M 0 hne
    have hFF : F h = ((box2 (0 : ℤ) (M : ℤ)).filter (fun m : Fin 2 → ℤ =>
        a * (h 0 * m 0 + h 1 * m 1) + b * (h 0 + h 1) = 0)).card := by
      rw [hF]
    rw [hFF]
    refine le_trans hb ?_
    have hp := hpos h hne
    have hd : M / max (prim h 0).natAbs (prim h 1).natAbs ≤ M := Nat.div_le_self M _
    omega
  have hsplit : (∑ h ∈ B, F h) = F 0 + ∑ h ∈ B.erase (0 : Fin 2 → ℤ), F h := by
    rw [add_comm]
    exact (Finset.sum_erase_add B F h0mem).symm
  rw [hsplit]
  have hcard : (B.erase (0 : Fin 2 → ℤ)).card = 4 * H * (H + 1) := by
    rw [Finset.card_erase_of_mem h0mem, hB, card_box2]
    have hsq : (2 * H + 1) ^ 2 = 4 * H * (H + 1) + 1 := by ring
    rw [hsq, Nat.add_sub_cancel]
  have hsum : (∑ h ∈ B.erase (0 : Fin 2 → ℤ), F h) ≤ (B.erase (0 : Fin 2 → ℤ)).card * (M + 1) := by
    calc (∑ h ∈ B.erase (0 : Fin 2 → ℤ), F h) ≤ (B.erase (0 : Fin 2 → ℤ)).card • (M + 1) :=
          Finset.sum_le_card_nsmul _ _ _ hFne
      _ = (B.erase (0 : Fin 2 → ℤ)).card * (M + 1) := by simp
  rw [hcard] at hsum
  linarith

/-- Discard the zero term when reindexing a sum over `range (k + 1)`. -/
private theorem sum_range_succ_eq_sum_Icc_of_zero (f : ℕ → ℚ) (hf : f 0 = 0) (k : ℕ) :
    (∑ n ∈ Finset.range (k + 1), f n) = ∑ n ∈ Finset.Icc 1 k, f n := by
  have hrange : Finset.range (k + 1) = Finset.Icc 0 k := by
    ext n
    simp
  rw [hrange, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le k),
    Finset.sum_insert (by simp), hf, zero_add, Nat.zero_add]

/-- `σ₋₁(0) = 0`。 -/
theorem sigmaMinusOne_zero : sigmaMinusOne 0 = 0 := by
  unfold sigmaMinusOne
  simp

/-- `Σ_{|n|≤ K} σ₋₁(|n|) ≤ 4K`。 -/
theorem sum_sigmaMinusOne_Icc (K : ℤ) (hK : 0 ≤ K) :
    (∑ n ∈ Finset.Icc (-K) K, sigmaMinusOne n.natAbs) ≤ 4 * (K : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = (k : ℤ) := ⟨K.toNat, (Int.toNat_of_nonneg hK).symm⟩
  have heven : Function.Even (fun n : ℤ => sigmaMinusOne n.natAbs) := fun n => by
    simp only [Int.natAbs_neg]
  rw [Finset.sum_Icc_of_even_eq_range heven k]
  simp only [Int.natAbs_natCast, Int.natAbs_zero, sigmaMinusOne_zero, sub_zero, two_nsmul]
  rw [sum_range_succ_eq_sum_Icc_of_zero (fun n => sigmaMinusOne n)
    (by simp [sigmaMinusOne_zero])]
  have h := sum_sigmaMinusOne_le k
  push_cast
  linarith

/-- `Σ_{|n|≤ K} σ₋₁(|n|)² ≤ 12K`。 -/
theorem sum_sigmaMinusOne_sq_Icc (K : ℤ) (hK : 0 ≤ K) :
    (∑ n ∈ Finset.Icc (-K) K, sigmaMinusOne n.natAbs ^ 2) ≤ 12 * (K : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = (k : ℤ) := ⟨K.toNat, (Int.toNat_of_nonneg hK).symm⟩
  have heven : Function.Even (fun n : ℤ => sigmaMinusOne n.natAbs ^ 2) := fun n => by
    simp only [Int.natAbs_neg]
  rw [Finset.sum_Icc_of_even_eq_range heven k]
  simp only [Int.natAbs_natCast, Int.natAbs_zero, sigmaMinusOne_zero, sub_zero, two_nsmul, zero_pow (by decide : 2 ≠ 0)]
  rw [sum_range_succ_eq_sum_Icc_of_zero (fun n => sigmaMinusOne n ^ 2)
    (by simp [sigmaMinusOne_zero])]
  have h := sum_sigmaMinusOne_sq_le k
  push_cast
  linarith

/-- **主计数界**：`qHMCount ≤ Σ_n qQ(n)²`。 -/
theorem qHMCount_le_sum_sq (a b : ℤ) (N : ℕ) :
    qHMCount a b N ≤ ∑ n ∈ Finset.Icc (-(qK a b N)) (qK a b N),
      qQ a b N (2 * N) n ^ 2 := by
  refine le_trans (qHMCount_le_sum_qQ a b N (qK a b N) (fun p hp => qAval_bound a b N hp)) ?_
  refine Finset.sum_le_sum (fun n _ => ?_)
  rw [qQ_neg, sq]

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringLemma8Form.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringLemma8Form
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringLemma8Form
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringLemma8Form.lean#L1-L327
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

/-!
# Jameson Lemma 8（`k = 2`）：常数精细形式

`WaringQuadratic.sum_qQ_sq_le` 给出的界是

```text
Σ_{|n| ≤ K} qQ(n)² ≤ 10⁶ · (2|a| + |b| + 1) · N⁶,
```

其中 `K = qK a b N = 4N²|a| + 2N|b|`。当 `|b| ~ N` 时因子 `(2|a| + |b| + 1)`
本身就是 `N` 的量级，界退化为 `N⁷`，无法用于 Weyl 归纳（那里需要
`|a| ≤ c₂`、`|b| ≤ c₁N` 时界是 `C(c₁,c₂)·N⁶`，而 `C` 与 `N` 无关）。

本文件重新走一遍常数账，把界**只写成 `K` 的函数**：

```text
Σ_{|n| ≤ K} qQ(n)² ≤ 10000 · K · N⁴.
```

常数账（`A = 4N(N+1) ≤ 8N²`、`B = 16N²`、`K = qK a b N ≥ 4N²`）：

```text
(2K+1)·A²          ≤ 3K · 64N⁴      = 192  · K·N⁴
2AB·(4K)           ≤ 8·(128N⁴)·K    = 1024 · K·N⁴
B²·(12K)           ≤ 256N⁴·12K      = 3072 · K·N⁴
qQ(0)²             ≤ 1089N⁶ ≤ 273·K·N⁴
----------------------------------------------
总计                                 ≤ 4561 · K·N⁴ ≤ 10000 · K·N⁴.
```

代入 `K ≤ (4c₂ + 2c₁)·N²`（由 `|a| ≤ c₂`、`|b| ≤ c₁N`）即得

```text
qEqCount a b N ≤ C(c₁,c₂)·N⁶.
```
-/

open Finset intervalIntegral

set_option maxHeartbeats 2000000

namespace Waring

/-! ## 第一部分：`qK` 的下界与上界 -/

/-- **`qK` 的下界**：`a ≠ 0` 时 `4N² ≤ qK a b N`。 -/
theorem qK_ge (a b : ℤ) (ha : a ≠ 0) (N : ℕ) : 4 * (N : ℤ) ^ 2 ≤ qK a b N := by
  have ha1 : (1 : ℤ) ≤ (a.natAbs : ℤ) := by
    have h : 1 ≤ a.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr ha)
    exact_mod_cast h
  have h1 : 4 * (N : ℤ) ^ 2 * 1 ≤ 4 * (N : ℤ) ^ 2 * (a.natAbs : ℤ) :=
    mul_le_mul_of_nonneg_left ha1 (by positivity)
  have h2 : (0 : ℤ) ≤ 2 * (N : ℤ) * (b.natAbs : ℤ) := by positivity
  unfold qK
  linarith

/-! ## 第二部分：`Σ qQ² ≤ C·K·N⁴`（只依赖 `K` 本身） -/

/-- **常数精细的 `Σ qQ²` 界**：`Σ_{|n| ≤ K} qQ(n)² ≤ 10000 · K · N⁴`，
其中 `K = qK a b N`。 -/
theorem sum_qQ_sq_le_K (a b : ℤ) (ha : a ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ((∑ n ∈ Finset.Icc (-(qK a b N)) (qK a b N), qQ a b N (2 * N) n ^ 2 : ℕ) : ℚ)
      ≤ 10000 * (qK a b N : ℚ) * (N : ℚ) ^ 4 := by
  classical
  have hNq : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  set A : ℚ := 4 * (N : ℚ) * ((N : ℚ) + 1) with hA
  set B : ℚ := 16 * (N : ℚ) ^ 2 with hB
  set Kz : ℤ := qK a b N with hKz
  have hKz0 : 0 ≤ Kz := by rw [hKz]; exact qK_nonneg a b N
  have hKzq : (0 : ℚ) ≤ (Kz : ℚ) := by exact_mod_cast hKz0
  have hKz_ge : 4 * (N : ℚ) ^ 2 ≤ (Kz : ℚ) := by
    have h := qK_ge a b ha N
    rw [hKz]
    have h' : ((4 * (N : ℤ) ^ 2 : ℤ) : ℚ) ≤ ((qK a b N : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  have hAnn : (0 : ℚ) ≤ A := by rw [hA]; positivity
  have hBnn : (0 : ℚ) ≤ B := by rw [hB]; positivity
  -- 1) cast 与分拆
  have hcast : ((∑ n ∈ Finset.Icc (-Kz) Kz, qQ a b N (2 * N) n ^ 2 : ℕ) : ℚ)
      = ∑ n ∈ Finset.Icc (-Kz) Kz, (qQ a b N (2 * N) n : ℚ) ^ 2 := by
    push_cast
    ring
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-Kz) Kz := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hsplit : (∑ n ∈ Finset.Icc (-Kz) Kz, (qQ a b N (2 * N) n : ℚ) ^ 2)
      = (qQ a b N (2 * N) 0 : ℚ) ^ 2
        + ∑ n ∈ (Finset.Icc (-Kz) Kz).erase 0, (qQ a b N (2 * N) n : ℚ) ^ 2 := by
    rw [add_comm]
    exact (Finset.sum_erase_add _ _ h0mem).symm
  -- 2) n = 0 项
  have hQ0 : (qQ a b N (2 * N) 0 : ℚ) ^ 2 ≤ 1089 * (N : ℚ) ^ 6 := by
    have h1 : qQ a b N (2 * N) 0 ≤ (2 * N + 1) ^ 2 + 4 * N * (N + 1) * (2 * N + 1) :=
      qQ_zero_le a b ha N (2 * N)
    have h2 : (2 * N + 1) ^ 2 + 4 * N * (N + 1) * (2 * N + 1) ≤ 33 * N ^ 3 := by
      have h3 : (2 * (N : ℚ) + 1) ^ 2 + 4 * (N : ℚ) * ((N : ℚ) + 1) * (2 * (N : ℚ) + 1)
          ≤ 33 * (N : ℚ) ^ 3 := by
        nlinarith [hNq]
      exact_mod_cast h3
    have h4 : (qQ a b N (2 * N) 0 : ℚ) ≤ 33 * (N : ℚ) ^ 3 := by
      have h5 : qQ a b N (2 * N) 0 ≤ 33 * N ^ 3 := le_trans h1 h2
      exact_mod_cast h5
    calc (qQ a b N (2 * N) 0 : ℚ) ^ 2 ≤ (33 * (N : ℚ) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4 2
      _ = 1089 * (N : ℚ) ^ 6 := by ring
  -- 3) 其余项 ≤ Σ (A + Bσ)²
  have hrest : (∑ n ∈ (Finset.Icc (-Kz) Kz).erase 0, (qQ a b N (2 * N) n : ℚ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc (-Kz) Kz, (A + B * sigmaMinusOne n.natAbs) ^ 2 := by
    have h1 : (∑ n ∈ (Finset.Icc (-Kz) Kz).erase 0, (qQ a b N (2 * N) n : ℚ) ^ 2)
        ≤ ∑ n ∈ (Finset.Icc (-Kz) Kz).erase 0, (A + B * sigmaMinusOne n.natAbs) ^ 2 := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      rw [Finset.mem_erase] at hn
      obtain ⟨hn0, -⟩ := hn
      have hq := qQ_le_sigma a b ha N (2 * N) hn0
      have hAs : 4 * (N : ℚ) * ((N : ℚ) + 1) = A := by rw [hA]
      have hBs : 8 * (N : ℚ) * ((2 * N : ℕ) : ℚ) = B := by
        rw [hB]
        push_cast
        ring
      rw [hAs, hBs] at hq
      exact pow_le_pow_left₀ (by positivity) hq 2
    have h2 : (∑ n ∈ (Finset.Icc (-Kz) Kz).erase 0, (A + B * sigmaMinusOne n.natAbs) ^ 2)
        ≤ ∑ n ∈ Finset.Icc (-Kz) Kz, (A + B * sigmaMinusOne n.natAbs) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset (0 : ℤ) (Finset.Icc (-Kz) Kz)) (fun n _ _ => by positivity)
    linarith [h1, h2]
  -- 4) 展开 Σ (A + Bσ)²
  have hexp : (∑ n ∈ Finset.Icc (-Kz) Kz, (A + B * sigmaMinusOne n.natAbs) ^ 2)
      = ((2 * Kz + 1 : ℤ) : ℚ) * A ^ 2
        + 2 * A * B * (∑ n ∈ Finset.Icc (-Kz) Kz, sigmaMinusOne n.natAbs)
        + B ^ 2 * (∑ n ∈ Finset.Icc (-Kz) Kz, sigmaMinusOne n.natAbs ^ 2) := by
    have hpt : ∀ n : ℤ, (A + B * sigmaMinusOne n.natAbs) ^ 2
        = A ^ 2 + 2 * A * B * sigmaMinusOne n.natAbs
          + B ^ 2 * sigmaMinusOne n.natAbs ^ 2 := fun n => by ring
    rw [Finset.sum_congr rfl (fun n _ => hpt n)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcK : ((Finset.Icc (-Kz) Kz).card : ℚ) = ((2 * Kz + 1 : ℤ) : ℚ) := by
      rw [Int.card_Icc]
      have h1 : Kz + 1 - (-Kz) = 2 * Kz + 1 := by ring
      rw [h1]
      have h2 : ((2 * Kz + 1).toNat : ℤ) = 2 * Kz + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2
    have e1 : (∑ n ∈ Finset.Icc (-Kz) Kz, A ^ 2) = ((2 * Kz + 1 : ℤ) : ℚ) * A ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcK]
    have e2 : (∑ n ∈ Finset.Icc (-Kz) Kz, 2 * A * B * sigmaMinusOne n.natAbs)
        = 2 * A * B * ∑ n ∈ Finset.Icc (-Kz) Kz, sigmaMinusOne n.natAbs := by
      rw [Finset.mul_sum]
    have e3 : (∑ n ∈ Finset.Icc (-Kz) Kz, B ^ 2 * sigmaMinusOne n.natAbs ^ 2)
        = B ^ 2 * ∑ n ∈ Finset.Icc (-Kz) Kz, sigmaMinusOne n.natAbs ^ 2 := by
      rw [Finset.mul_sum]
    rw [e1, e2, e3]
  -- 5) 常数放缩（只用 Kz 本身，不引入 `2|a|+|b|+1`）
  have hK1 : ((2 * Kz + 1 : ℤ) : ℚ) ≤ 3 * (Kz : ℚ) := by
    have h1 : ((2 * Kz + 1 : ℤ) : ℚ) = 2 * (Kz : ℚ) + 1 := by push_cast; ring
    rw [h1]
    have hN2 : (1 : ℚ) ≤ (N : ℚ) ^ 2 := by nlinarith [hNq]
    have hKg : (1 : ℚ) ≤ (Kz : ℚ) := by nlinarith [hKz_ge, hN2]
    linarith
  have hA_ub : A ≤ 8 * (N : ℚ) ^ 2 := by
    rw [hA]
    nlinarith [hNq]
  have hA2 : A ^ 2 ≤ 64 * (N : ℚ) ^ 4 := by
    calc A ^ 2 ≤ (8 * (N : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ hAnn hA_ub 2
      _ = 64 * (N : ℚ) ^ 4 := by ring
  have hAB : A * B ≤ 128 * (N : ℚ) ^ 4 := by
    rw [hB]
    have h2 : A ≤ 8 * (N : ℚ) ^ 2 := hA_ub
    nlinarith [hAnn, hNq]
  have hB2 : B ^ 2 = 256 * (N : ℚ) ^ 4 := by
    rw [hB]
    ring
  -- 6) 主放缩：`(2K+1)A² + 8ABK + 12B²K ≤ 4288·K·N⁴ ≤ 5000·K·N⁴`
  have hmain : (∑ n ∈ Finset.Icc (-Kz) Kz, (A + B * sigmaMinusOne n.natAbs) ^ 2)
      ≤ 5000 * (Kz : ℚ) * (N : ℚ) ^ 4 := by
    rw [hexp]
    have hs1 := sum_sigmaMinusOne_Icc Kz hKz0
    have hs2 := sum_sigmaMinusOne_sq_Icc Kz hKz0
    have e1 : 2 * A * B * (∑ n ∈ Finset.Icc (-Kz) Kz, sigmaMinusOne n.natAbs)
        ≤ 2 * A * B * (4 * (Kz : ℚ)) := by
      apply mul_le_mul_of_nonneg_left hs1
      positivity
    have e2 : B ^ 2 * (∑ n ∈ Finset.Icc (-Kz) Kz, sigmaMinusOne n.natAbs ^ 2)
        ≤ B ^ 2 * (12 * (Kz : ℚ)) := by
      apply mul_le_mul_of_nonneg_left hs2
      positivity
    have hkey : ((2 * Kz + 1 : ℤ) : ℚ) * A ^ 2 + 2 * A * B * (4 * (Kz : ℚ))
        + B ^ 2 * (12 * (Kz : ℚ)) ≤ 5000 * (Kz : ℚ) * (N : ℚ) ^ 4 := by
      have h1 : ((2 * Kz + 1 : ℤ) : ℚ) * A ^ 2 ≤ (3 * (Kz : ℚ)) * (64 * (N : ℚ) ^ 4) :=
        mul_le_mul hK1 hA2 (by positivity) (by positivity)
      have h2 : 2 * A * B * (4 * (Kz : ℚ)) ≤ 8 * (128 * (N : ℚ) ^ 4) * (Kz : ℚ) := by
        have hAB' : 2 * A * B * 4 ≤ 8 * (128 * (N : ℚ) ^ 4) := by nlinarith [hAB]
        have h := mul_le_mul hAB' (le_refl (Kz : ℚ)) (by positivity) (by positivity)
        nlinarith [h]
      have h3 : B ^ 2 * (12 * (Kz : ℚ)) ≤ (256 * (N : ℚ) ^ 4) * (12 * (Kz : ℚ)) := by
        rw [hB2]
      nlinarith [h1, h2, h3, hKzq, hNq]
    linarith [e1, e2, hkey]
  -- 7) 汇总：`qQ(0)² + Σ_{n≠0} qQ(n)² ≤ (273 + 5000)·K·N⁴ ≤ 10000·K·N⁴`
  rw [hcast, hsplit]
  have hQ0' : (qQ a b N (2 * N) 0 : ℚ) ^ 2 ≤ 273 * (Kz : ℚ) * (N : ℚ) ^ 4 := by
    have hmul : 273 * (4 * (N : ℚ) ^ 2) * (N : ℚ) ^ 4 ≤ 273 * (Kz : ℚ) * (N : ℚ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_right hKz_ge
        (show (0 : ℚ) ≤ 273 * (N : ℚ) ^ 4 by positivity)
      nlinarith [h]
    have hN6 : (0 : ℚ) ≤ (N : ℚ) ^ 6 := by positivity
    nlinarith [hQ0, hmul, hN6]
  nlinarith [hQ0', hrest, hmain, hKzq]

/-! ## 第三部分：主定理 -/

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringIndStep2Estimates.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringIndStep2Estimates
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringIndStep2Estimates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringIndStep2.lean#L1-L493
   Modified for this repository. Local imports use their D5 module paths.
   This file contains one segment of a split upstream module.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.unusedVariables false

open Finset intervalIntegral

namespace Waring

/- Adapted from https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringQuadSum.lean#L1-L239 -/

/-!
# 归纳步第 8 步：四重和 + 正交性

本文件把 `‖b_h‖^{2s}` 的按频率展开（`normSq_pow_T_fiber`）提升到**四重和**：

```text
∫₀¹ (Σ_h ‖b_h‖^{2s})⁴ dα
  = Σ_{h₁..h₄ ∈ S} Σ_{Q₁ ∈ QSet h₁} ⋯ Σ_{Q₄ ∈ QSet h₄}
      [Q₁+Q₂+Q₃+Q₄ = 0] · BCount h₁ Q₁ ⋯ BCount h₄ Q₄
```

**相位约定**：`T f N α h = Σ_n e(α·(f(n+h) − f(n)))`，频率 `Q` 直接就是
`Σ_i (f(nᵢ+h) − f(nᵢ)) − Σ_i (f(mᵢ+h) − f(mᵢ))`，**不含 `h` 因子**。
因此正交性条件是 `Q₁+Q₂+Q₃+Q₄ = 0`（而不是 Jameson 的 `Σ hᵢ mᵢ = 0`）。

要把 Lemma 7（`hmCount7_le'`，条件 `Σ hᵢmᵢ = 0`）接上，需要把 `f` 特化为
多项式 `polyEval a d`，此时 `diffH_polyEval` 给出 `f(n+h) − f(n) = h · φ(n)`，
从而 `Q = h·M`、条件变成 `h₁M₁ + h₂M₂ + h₃M₃ + h₄M₄ = 0`。
-/

/-- **四重展开**：四个和之积展开成四层嵌套和（右结合形状）。 -/
theorem mul_four_finset (s1 s2 s3 s4 : Finset ℤ) (f1 f2 f3 f4 : ℤ → ℂ) :
    (∑ x ∈ s1, f1 x) * ((∑ x ∈ s2, f2 x) * ((∑ x ∈ s3, f3 x) * (∑ x ∈ s4, f4 x)))
      = ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x4 ∈ s4,
          f1 x1 * (f2 x2 * (f3 x3 * f4 x4)) := by
  have h34 : (∑ x ∈ s3, f3 x) * (∑ x ∈ s4, f4 x)
      = ∑ x3 ∈ s3, ∑ x4 ∈ s4, f3 x3 * f4 x4 := Finset.sum_mul_sum s3 s4 f3 f4
  rw [h34]
  have h234 : (∑ x ∈ s2, f2 x) * (∑ x3 ∈ s3, ∑ x4 ∈ s4, f3 x3 * f4 x4)
      = ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x4 ∈ s4, f2 x2 * (f3 x3 * f4 x4) := by
    rw [Finset.sum_mul_sum s2 s3 f2 (fun x3 => ∑ x4 ∈ s4, f3 x3 * f4 x4)]
    refine Finset.sum_congr rfl (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => ?_))
    rw [Finset.mul_sum]
  rw [h234]
  have h1234 : (∑ x ∈ s1, f1 x) *
      (∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x4 ∈ s4, f2 x2 * (f3 x3 * f4 x4))
      = ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x4 ∈ s4,
          f1 x1 * (f2 x2 * (f3 x3 * f4 x4)) := by
    rw [Finset.sum_mul_sum s1 s2 f1
      (fun x2 => ∑ x3 ∈ s3, ∑ x4 ∈ s4, f2 x2 * (f3 x3 * f4 x4))]
    refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x3 _ => ?_)
    rw [Finset.mul_sum]
  rw [h1234]

/-- 四重展开后的一项（`BCount` 系数乘指数特征）。 -/
noncomputable def TN (f : ℤ → ℤ) (N s : ℕ) (h1 h2 h3 h4 Q1 Q2 Q3 Q4 : ℤ) (α : ℝ) : ℂ :=
  ((BCount f N h1 s Q1 : ℂ) * e ((Q1 : ℝ) * α)) *
    (((BCount f N h2 s Q2 : ℂ) * e ((Q2 : ℝ) * α)) *
     (((BCount f N h3 s Q3 : ℂ) * e ((Q3 : ℝ) * α)) *
      ((BCount f N h4 s Q4 : ℂ) * e ((Q4 : ℝ) * α))))

/-- **单项打包**：`Π BCount · e(α·(Q₁+Q₂+Q₃+Q₄))`。 -/
theorem TN_pack (f : ℤ → ℤ) (N s : ℕ) (h1 h2 h3 h4 Q1 Q2 Q3 Q4 : ℤ) (α : ℝ) :
    TN f N s h1 h2 h3 h4 Q1 Q2 Q3 Q4 α
      = ((BCount f N h1 s Q1 * BCount f N h2 s Q2 * BCount f N h3 s Q3
            * BCount f N h4 s Q4 : ℕ) : ℂ)
        * e (((Q1 + Q2 + Q3 + Q4 : ℤ) : ℝ) * α) := by
  unfold TN
  have hPQ : ((BCount f N h1 s Q1 : ℂ) * e ((Q1 : ℝ) * α)) *
      (((BCount f N h2 s Q2 : ℂ) * e ((Q2 : ℝ) * α)) *
       (((BCount f N h3 s Q3 : ℂ) * e ((Q3 : ℝ) * α)) *
        ((BCount f N h4 s Q4 : ℂ) * e ((Q4 : ℝ) * α))))
      = ((BCount f N h1 s Q1 : ℂ) *
          ((BCount f N h2 s Q2 : ℂ) *
           ((BCount f N h3 s Q3 : ℂ) * (BCount f N h4 s Q4 : ℂ)))) *
        (e ((Q1 : ℝ) * α) *
          (e ((Q2 : ℝ) * α) * (e ((Q3 : ℝ) * α) * e ((Q4 : ℝ) * α)))) := by
    ring
  have hB : (BCount f N h1 s Q1 : ℂ) *
      ((BCount f N h2 s Q2 : ℂ) *
       ((BCount f N h3 s Q3 : ℂ) * (BCount f N h4 s Q4 : ℂ)))
      = ((BCount f N h1 s Q1 * BCount f N h2 s Q2 * BCount f N h3 s Q3
            * BCount f N h4 s Q4 : ℕ) : ℂ) := by
    push_cast
    ring
  have hE : e ((Q1 : ℝ) * α) *
      (e ((Q2 : ℝ) * α) * (e ((Q3 : ℝ) * α) * e ((Q4 : ℝ) * α)))
      = e (((Q1 + Q2 + Q3 + Q4 : ℤ) : ℝ) * α) := by
    rw [← e_add ((Q3 : ℝ) * α) ((Q4 : ℝ) * α),
      ← e_add ((Q2 : ℝ) * α) (((Q3 : ℝ) * α) + ((Q4 : ℝ) * α)),
      ← e_add ((Q1 : ℝ) * α)
        (((Q2 : ℝ) * α) + (((Q3 : ℝ) * α) + ((Q4 : ℝ) * α)))]
    congr 1
    push_cast
    ring
  rw [hPQ, hB, hE]

/-- 单项连续。 -/
theorem continuous_TN (f : ℤ → ℤ) (N s : ℕ) (h1 h2 h3 h4 Q1 Q2 Q3 Q4 : ℤ) :
    Continuous fun α : ℝ => TN f N s h1 h2 h3 h4 Q1 Q2 Q3 Q4 α := by
  unfold TN
  exact (continuous_const.mul (continuous_e_mul _)).mul
    ((continuous_const.mul (continuous_e_mul _)).mul
     ((continuous_const.mul (continuous_e_mul _)).mul
      (continuous_const.mul (continuous_e_mul _))))

attribute [fun_prop] continuous_TN

/-- **点态四重展开**：`↑((Σ_h ‖b_h‖^{2s})^4)` 展开成八重嵌套和。 -/
theorem pointwise_expand (f : ℤ → ℤ) (N s : ℕ) (S : Finset ℤ) (α : ℝ) :
    (((∑ h ∈ S, ‖T f N α h‖ ^ (2*s)) ^ 4 : ℝ) : ℂ)
      = ∑ h1 ∈ S, ∑ h2 ∈ S, ∑ h3 ∈ S, ∑ h4 ∈ S,
          ∑ Q1 ∈ QSet f N h1 s, ∑ Q2 ∈ QSet f N h2 s,
          ∑ Q3 ∈ QSet f N h3 s, ∑ Q4 ∈ QSet f N h4 s,
            TN f N s h1 h2 h3 h4 Q1 Q2 Q3 Q4 α := by
  rw [Complex.ofReal_pow, Complex.ofReal_sum]
  have hterm : ∀ h : ℤ, ((‖T f N α h‖ ^ (2*s) : ℝ) : ℂ)
      = ∑ Q ∈ QSet f N h s, (BCount f N h s Q : ℂ) * e ((Q : ℝ) * α) := by
    intro h
    have hp : ‖T f N α h‖ ^ (2*s) = (Complex.normSq (T f N α h)) ^ s := by
      rw [pow_mul, ← Complex.normSq_eq_norm_sq]
    rw [hp, Complex.ofReal_pow]
    exact normSq_pow_T_fiber f N h α s
  simp only [hterm]
  have hpow4 : ∀ x : ℂ, x ^ 4 = x * (x * (x * x)) := fun x => by ring
  rw [hpow4]
  rw [mul_four_finset S S S S
    (fun h => ∑ Q ∈ QSet f N h s, (BCount f N h s Q : ℂ) * e ((Q : ℝ) * α))
    (fun h => ∑ Q ∈ QSet f N h s, (BCount f N h s Q : ℂ) * e ((Q : ℝ) * α))
    (fun h => ∑ Q ∈ QSet f N h s, (BCount f N h s Q : ℂ) * e ((Q : ℝ) * α))
    (fun h => ∑ Q ∈ QSet f N h s, (BCount f N h s Q : ℂ) * e ((Q : ℝ) * α))]
  refine Finset.sum_congr rfl (fun h1 _ => Finset.sum_congr rfl (fun h2 _ =>
    Finset.sum_congr rfl (fun h3 _ => Finset.sum_congr rfl (fun h4 _ => ?_))))
  exact mul_four_finset (QSet f N h1 s) (QSet f N h2 s) (QSet f N h3 s) (QSet f N h4 s)
    (fun Q => (BCount f N h1 s Q : ℂ) * e ((Q : ℝ) * α))
    (fun Q => (BCount f N h2 s Q : ℂ) * e ((Q : ℝ) * α))
    (fun Q => (BCount f N h3 s Q : ℂ) * e ((Q : ℝ) * α))
    (fun Q => (BCount f N h4 s Q : ℂ) * e ((Q : ℝ) * α))

/-- **八重求和逐项积分**（正交性 `∫₀¹ e(mα) = [m=0]`）。 -/
theorem integral_compute (f : ℤ → ℤ) (N s : ℕ) (S : Finset ℤ) :
    (∫ α in (0:ℝ)..1, ∑ h1 ∈ S, ∑ h2 ∈ S, ∑ h3 ∈ S, ∑ h4 ∈ S,
        ∑ Q1 ∈ QSet f N h1 s, ∑ Q2 ∈ QSet f N h2 s,
        ∑ Q3 ∈ QSet f N h3 s, ∑ Q4 ∈ QSet f N h4 s,
          TN f N s h1 h2 h3 h4 Q1 Q2 Q3 Q4 α)
      = ∑ h1 ∈ S, ∑ h2 ∈ S, ∑ h3 ∈ S, ∑ h4 ∈ S,
          ∑ Q1 ∈ QSet f N h1 s, ∑ Q2 ∈ QSet f N h2 s,
          ∑ Q3 ∈ QSet f N h3 s, ∑ Q4 ∈ QSet f N h4 s,
            ((BCount f N h1 s Q1 * BCount f N h2 s Q2 * BCount f N h3 s Q3
              * BCount f N h4 s Q4 : ℕ) : ℂ)
              * (if Q1 + Q2 + Q3 + Q4 = 0 then 1 else 0) := by
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun h1 _ => ?_)
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun h2 _ => ?_)
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun h3 _ => ?_)
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun h4 _ => ?_)
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun Q1 _ => ?_)
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun Q2 _ => ?_)
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun Q3 _ => ?_)
  rw [integral_finsetSum_cont]
  refine Finset.sum_congr rfl (fun Q4 _ => ?_)
  rw [intervalIntegral.integral_congr
    (fun α _ => TN_pack f N s h1 h2 h3 h4 Q1 Q2 Q3 Q4 α)]
  rw [intervalIntegral.integral_const_mul]
  rw [integral_e_mul_int]
  all_goals fun_prop

/-- **四重和**：`∫₀¹ (Σ_{h} ‖b_h‖^{2s})^4 dα` 展开成正交性计数。

相位约定：`T f N α h = Σ_n e(α(f(n+h)−f(n)))`，频率 `Q` 不含 `h` 因子，
故正交性条件是 `Q₁+Q₂+Q₃+Q₄ = 0`。 -/
theorem integral_sum_pow_four (f : ℤ → ℤ) (N : ℕ) (s : ℕ) :
    (∫ α in (0:ℝ)..1,
      (∑ h ∈ (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0, ‖T f N α h‖ ^ (2*s)) ^ 4)
      = ∑ h1 ∈ (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0,
        ∑ h2 ∈ (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0,
        ∑ h3 ∈ (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0,
        ∑ h4 ∈ (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0,
        ∑ Q1 ∈ QSet f N h1 s, ∑ Q2 ∈ QSet f N h2 s,
        ∑ Q3 ∈ QSet f N h3 s, ∑ Q4 ∈ QSet f N h4 s,
          (if Q1 + Q2 + Q3 + Q4 = 0 then
            (BCount f N h1 s Q1 * BCount f N h2 s Q2 * BCount f N h3 s Q3
              * BCount f N h4 s Q4 : ℝ)
          else 0) := by
  classical
  set S : Finset ℤ := (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0 with hS
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [pointwise_expand f N s S]
  rw [integral_compute f N s S]
  have hconv : ∀ (c : ℕ) (m : ℤ), ((c : ℂ) * (if m = 0 then 1 else 0))
      = (((if m = 0 then (c : ℝ) else 0) : ℝ) : ℂ) := by
    intro c m
    by_cases h : m = 0
    · simp [h]
    · simp [h]
  simp only [hconv]
  simp only [Complex.ofReal_sum]
  push_cast
  rfl

/-- **加强版归纳命题**（`M ≤ N`）：求和长度 `M` 可以小于系数尺度的 `N`，
但界仍然用 `N`。 -/
def MeanValueBoundS (d : ℕ) : Prop :=
  ∃ R : ℕ → ℝ, (∀ c, 0 < R c) ∧
    ∀ (c N M : ℕ), 1 ≤ N → 1 ≤ M → M ≤ N → ∀ (a : ℕ → ℤ), a d ≠ 0 →
      (∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) →
      (∫ α in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval a d n) M α‖ ^ (8 ^ (d - 1)))
        ≤ R c * (N : ℝ) ^ (8 ^ (d - 1) - d)

/-- `B = Σ_{h≠0, |h|≤ M} ‖b_h‖^m`，其中 `m = 8^{d−2}`。 -/
noncomputable def SigTerm (a : ℕ → ℤ) (d M : ℕ) (α : ℝ) : ℝ :=
  ∑ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
    ‖T (fun n => polyEval a d n) M α h‖ ^ (8 ^ (d - 2))

/-- `(A+B)^4 ≤ 8(A^4 + B^4)`（`A, B ≥ 0`）。 -/
theorem pow_four_bound (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B) ^ 4 ≤ 8 * (A ^ 4 + B ^ 4) := by
  have h := add_pow_le_two_pow A B hA hB 4 (by norm_num)
  norm_num at h
  linarith

/-- 纯代数整理（第 2–4 步）：
`(2^{m−1}·((M+1)^m + (2M)^{m−1}·T))^4 ≤ 2^{4(m−1)}·8·((M+1)^{4m} + (2M)^{4(m−1)}·T^4)`。 -/
theorem pointwise_alg (M m : ℕ) (Tv : ℝ) (hTv : 0 ≤ Tv) :
    (2 ^ (m - 1) * ((M + 1 : ℝ) ^ m + (2 * (M : ℝ)) ^ (m - 1) * Tv)) ^ 4
      ≤ 2 ^ (4 * (m - 1)) * 8 * ((M + 1 : ℝ) ^ (4 * m)
          + (2 * (M : ℝ)) ^ (4 * (m - 1)) * Tv ^ 4) := by
  have h1 : (2 ^ (m - 1) * ((M + 1 : ℝ) ^ m + (2 * (M : ℝ)) ^ (m - 1) * Tv)) ^ 4
      = 2 ^ (4 * (m - 1))
        * (((M + 1 : ℝ) ^ m + (2 * (M : ℝ)) ^ (m - 1) * Tv) ^ 4) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm (m - 1) 4]
  rw [h1]
  have hA0 : (0 : ℝ) ≤ (M + 1 : ℝ) ^ m := by positivity
  have hB0 : (0 : ℝ) ≤ (2 * (M : ℝ)) ^ (m - 1) * Tv := by positivity
  have h2 := pow_four_bound _ _ hA0 hB0
  have h3 : (((M + 1 : ℝ) ^ m + (2 * (M : ℝ)) ^ (m - 1) * Tv) ^ 4)
      ≤ 8 * ((M + 1 : ℝ) ^ (4 * m)
          + (2 * (M : ℝ)) ^ (4 * (m - 1)) * Tv ^ 4) := by
    refine le_trans h2 (le_of_eq ?_)
    congr 2
    · rw [← pow_mul, Nat.mul_comm m 4]
    · rw [mul_pow, ← pow_mul, Nat.mul_comm (m - 1) 4]
  calc 2 ^ (4 * (m - 1))
        * (((M + 1 : ℝ) ^ m + (2 * (M : ℝ)) ^ (m - 1) * Tv) ^ 4)
      ≤ 2 ^ (4 * (m - 1)) * (8 * ((M + 1 : ℝ) ^ (4 * m)
          + (2 * (M : ℝ)) ^ (4 * (m - 1)) * Tv ^ 4)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 ^ (4 * (m - 1)) * 8 * ((M + 1 : ℝ) ^ (4 * m)
          + (2 * (M : ℝ)) ^ (4 * (m - 1)) * Tv ^ 4) := by ring

/-- **第 1–4 步（点态）**：`‖S‖^{8^{d−1}} ≤ 2^{4(m−1)}·8·((M+1)^{4m} + (2M)^{4(m−1)}·B^4)`。 -/
theorem pointwise_bound {d : ℕ} (hd : 3 ≤ d) (a : ℕ → ℤ) {M : ℕ} (hM1 : 1 ≤ M) (α : ℝ) :
    ‖expSum (fun n => polyEval a d n) M α‖ ^ (8 ^ (d - 1))
      ≤ 2 ^ (4 * (8 ^ (d - 2) - 1)) * 8 *
          ((M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))
            + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1)) * (SigTerm a d M α) ^ 4) := by
  have hm1 : 1 ≤ 8 ^ (d - 2) := by
    have h : (0 : ℕ) < 8 ^ (d - 2) := pow_pos (by norm_num) _
    omega
  have hpt := normSq_pow_le (fun n => polyEval a d n) M α (8 ^ (d - 2)) hm1
  have hTv : 0 ≤ SigTerm a d M α := by
    apply Finset.sum_nonneg
    intro h _
    positivity
  have hpow : 8 ^ (d - 1) = (2 * 8 ^ (d - 2)) * 4 := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    rw [h1, pow_succ]
    ring
  rw [hpow, pow_mul]
  exact le_trans (pow_le_pow_left₀ (by positivity) hpt 4)
    (pointwise_alg M (8 ^ (d - 2)) (SigTerm a d M α) hTv)

/-- **第 5 步（积分）**：
`∫‖S‖^{8m} ≤ 2^{4(m−1)}·8·((M+1)^{4m} + (2M)^{4(m−1)}·∫B^4)`。 -/
theorem integral_bound {d : ℕ} (hd : 3 ≤ d) (a : ℕ → ℤ) {M : ℕ} (hM1 : 1 ≤ M) :
    (∫ α in (0 : ℝ)..1, ‖expSum (fun n => polyEval a d n) M α‖ ^ (8 ^ (d - 1)))
      ≤ 2 ^ (4 * (8 ^ (d - 2) - 1)) * 8 *
          ((M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))
            + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1))
              * ∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4) := by
  set g : ℝ → ℝ := fun α => 2 ^ (4 * (8 ^ (d - 2) - 1)) * 8 *
      ((M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))
        + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1)) * (SigTerm a d M α) ^ 4) with hg
  have hcont1 : Continuous fun α : ℝ =>
      ‖expSum (fun n => polyEval a d n) M α‖ ^ (8 ^ (d - 1)) := by
    unfold expSum e
    fun_prop
  have hcont2 : Continuous fun α : ℝ => (SigTerm a d M α) ^ 4 := by
    unfold SigTerm T e
    fun_prop
  have hcontg : Continuous g := by
    rw [hg]
    simp only [mul_assoc]
    unfold SigTerm T e
    fun_prop
  have hmono : (∫ α in (0 : ℝ)..1, ‖expSum (fun n => polyEval a d n) M α‖ ^ (8 ^ (d - 1)))
      ≤ ∫ α in (0 : ℝ)..1, g α := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont1.intervalIntegrable 0 1) (hcontg.intervalIntegrable 0 1) ?_
    intro α _
    rw [hg]
    exact pointwise_bound hd a hM1 α
  have hsplit : (∫ x in (0 : ℝ)..1, ((M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))
        + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1)) * SigTerm a d M x ^ 4))
      = (M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))
        + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1))
          * (∫ x in (0 : ℝ)..1, SigTerm a d M x ^ 4) := by
    have step1 : (∫ x in (0 : ℝ)..1, ((M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))
          + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1)) * SigTerm a d M x ^ 4))
        = (∫ x in (0 : ℝ)..1, ((M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))))
          + (∫ x in (0 : ℝ)..1, ((2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1))
              * SigTerm a d M x ^ 4)) :=
      intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_const.mul hcont2).intervalIntegrable 0 1)
    rw [step1, intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    ring
  have hgi : (∫ α in (0 : ℝ)..1, g α)
      = 2 ^ (4 * (8 ^ (d - 2) - 1)) * 8 *
          ((M + 1 : ℝ) ^ (4 * 8 ^ (d - 2))
            + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1))
              * ∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4) := by
    rw [hg]
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsplit]
  exact le_trans hmono (le_of_eq hgi)

/-- 展开 `∫ (Σ_h ‖b_h‖^m)^4`（`m = 8^{d−2} = 2s`，`s = 4·8^{d−3}`）。 -/
theorem four_sum_eq {d : ℕ} (hd : 3 ≤ d) (a : ℕ → ℤ) (M : ℕ) :
    (∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4)
      = ∑ h1 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ h2 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ h3 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ h4 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ Q1 ∈ QSet (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)),
        ∑ Q2 ∈ QSet (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)),
        ∑ Q3 ∈ QSet (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)),
        ∑ Q4 ∈ QSet (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)),
          (if Q1 + Q2 + Q3 + Q4 = 0 then
            (BCount (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)) Q1
              * BCount (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)) Q2
              * BCount (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)) Q3
              * BCount (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)) Q4 : ℝ)
          else 0) := by
  have h2s : 2 * (4 * 8 ^ (d - 3)) = 8 ^ (d - 2) := by
    have h1 : d - 2 = (d - 3) + 1 := by omega
    rw [h1, pow_succ]
    ring
  have h := integral_sum_pow_four (fun n => polyEval a d n) M (4 * 8 ^ (d - 3))
  rw [h2s] at h
  exact h

/-- `P(k)` 的显式形式（`R` 固定）。 -/
def MVSBound (k : ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ (c N M : ℕ), 1 ≤ N → 1 ≤ M → M ≤ N → ∀ (a : ℕ → ℤ), a k ≠ 0 →
    (∀ j, j ≤ k → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (k - j)) →
    (∫ α in (0 : ℝ)..1, ‖expSum (fun n => polyEval a k n) M α‖ ^ (8 ^ (k - 1)))
      ≤ R c * (N : ℝ) ^ (8 ^ (k - 1) - k)

set_option maxHeartbeats 4000000 in
/-- **第 7 步**：`P(d−1) ⇒ ∫₀¹‖b_h‖^{8^{d−2}} ≤ max(R(C),1)·N^{8^{d−2}−(d−1)}`。 -/
theorem integral_norm_T_pow_le_R {d : ℕ} (hd : 3 ≤ d) {R₀ : ℕ → ℝ}
    (hMV : MVSBound (d - 1) R₀) :
    ∀ (c N M : ℕ), 1 ≤ N → 1 ≤ M → M ≤ N → ∀ (a : ℕ → ℤ), a d ≠ 0 →
    (∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) →
    ∀ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
      (∫ α in (0 : ℝ)..1, ‖T (fun n => polyEval a d n) M α h‖ ^ (8 ^ (d - 2)))
        ≤ max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) := by
  intro c N M hN hM1 hMN a had ha
  have hd1 : 1 ≤ d := by omega
  have hexp : (d - 1) - 1 = d - 2 := by omega
  intro h hS
  rw [Finset.mem_erase, Finset.mem_Icc] at hS
  obtain ⟨hne, hle1, hle2⟩ := hS
  have main : ∀ (g : ℤ), 0 < g → g.toNat ≤ M →
      (∫ α in (0 : ℝ)..1, ‖T (fun n => polyEval a d n) M α g‖ ^ (8 ^ (d - 2)))
        ≤ max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) := by
    intro g hg hgM
    rw [integral_norm_T_pow_eq (a := a) (d := d) (N := M) (h := g) hg hgM (8 ^ (d - 2))]
    -- 次数从 `d` 降到 `d−1`
    have hstep : (∫ β in (0 : ℝ)..1,
        ‖expSum (fun n => polyEval (diffCoeff a d g) d n) (M - g.toNat) β‖ ^ (8 ^ (d - 2)))
        = ∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) (M - g.toNat) β‖ ^
            (8 ^ (d - 2)) := by
      apply intervalIntegral.integral_congr
      intro β _
      have hfun : (fun n => polyEval (diffCoeff a d g) d n)
          = (fun n => polyEval (diffCoeff a d g) (d - 1) n) := by
        funext n
        exact polyEval_eq_of_last_zero (diffCoeff a d g) hd1 (diffCoeff_eq_zero_of_le le_rfl) n
      rw [hfun]
    rw [hstep]
    rcases Nat.eq_zero_or_pos (M - g.toNat) with h0 | h1pos
    · -- 长度为零：指数和只有一项
      rw [h0]
      have hpt : ∀ β : ℝ,
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2)) ≤ 1 := by
        intro β
        have hnorm : ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ = 1 := by
          unfold expSum
          rw [Finset.range_one, Finset.sum_singleton, norm_e]
        rw [hnorm, one_pow]
      have hcont : Continuous fun β : ℝ =>
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2)) := by
        unfold expSum e
        fun_prop
      have hbound : (∫ β in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2))) ≤ 1 := by
        calc (∫ β in (0 : ℝ)..1,
              ‖expSum (fun n => polyEval (diffCoeff a d g) (d - 1) n) 0 β‖ ^ (8 ^ (d - 2)))
            ≤ ∫ β in (0 : ℝ)..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
                intervalIntegrable_const (fun x _ => hpt x)
          _ = 1 := by simp
      refine le_trans hbound ?_
      have h1 : (1 : ℝ) ≤ max (R₀ (coeffConst c d)) 1 := le_max_right _ _
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) := one_le_pow₀ (by exact_mod_cast hN)
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) :=
            mul_le_mul h1 h2 (by norm_num) (by linarith)
    · -- 一般情形：用 `P(d−1)`
      have htoNatZ : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (le_of_lt hg)
      have habs : |g| ≤ (N : ℤ) := by
        have h2 : ((g.toNat : ℕ) : ℤ) ≤ (N : ℤ) := by
          have h3 : g.toNat ≤ N := le_trans hgM hMN
          exact_mod_cast h3
        rw [htoNatZ] at h2
        rw [abs_of_pos hg]
        exact h2
      have hcoeff : ∀ j, j ≤ d - 1 →
          |diffCoeff a d g j| ≤ (coeffConst c d : ℤ) * (N : ℤ) ^ ((d - 1) - j) := by
        intro j hj
        exact diffCoeff_bound' (a := a) (d := d) (h := g) (c := c) (N := N) ha habs j (by omega)
      have hblast : diffCoeff a d g (d - 1) ≠ 0 := by
        rw [diffCoeff_last hd1 g]
        exact mul_ne_zero had (by exact_mod_cast (show d ≠ 0 by omega))
      have hres := hMV (coeffConst c d) N (M - g.toNat) hN h1pos (by omega)
        (diffCoeff a d g) hblast hcoeff
      rw [hexp] at hres
      refine le_trans hres ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- `h < 0`：换成 `−h > 0`
    have htoNat : (-h).toNat ≤ M := by
      have h1 : (((-h).toNat : ℕ) : ℤ) = -h := Int.toNat_of_nonneg (by omega)
      have h2 : (((-h).toNat : ℕ) : ℤ) ≤ (M : ℤ) := by rw [h1]; linarith
      exact_mod_cast h2
    have heq : (∫ α in (0 : ℝ)..1, ‖T (fun n => polyEval a d n) M α h‖ ^ (8 ^ (d - 2)))
        = ∫ α in (0 : ℝ)..1, ‖T (fun n => polyEval a d n) M α (-h)‖ ^ (8 ^ (d - 2)) := by
      apply intervalIntegral.integral_congr
      intro α _
      have hh := norm_T_neg (f := fun n => polyEval a d n) (N := M) (h := -h) (by omega) htoNat α
      show ‖T (fun n => polyEval a d n) M α h‖ ^ (8 ^ (d - 2))
        = ‖T (fun n => polyEval a d n) M α (-h)‖ ^ (8 ^ (d - 2))
      rw [show ‖T (fun n => polyEval a d n) M α h‖ = ‖T (fun n => polyEval a d n) M α (-h)‖ by
        simpa using hh]
    rw [heq]
    exact main (-h) (by omega) htoNat
  · -- `h > 0`
    have htoNatM : h.toNat ≤ M := by
      have h1 : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg (by omega)
      have h2 : ((h.toNat : ℕ) : ℤ) ≤ (M : ℤ) := by rw [h1]; exact hle2
      exact_mod_cast h2
    exact main h hpos htoNatM

/-- `2·(4·8^{d−3}) = 8^{d−2}`（`d ≥ 3`）。 -/
theorem two_mul_s {d : ℕ} (hd : 3 ≤ d) : 2 * (4 * 8 ^ (d - 3)) = 8 ^ (d - 2) := by
  have h1 : d - 2 = (d - 3) + 1 := by omega
  rw [h1, pow_succ]
  ring

/-- `1 ≤ 4·8^{d−3}`。 -/
theorem one_le_s (d : ℕ) : 1 ≤ 4 * 8 ^ (d - 3) := by
  have h : 0 < 4 * 8 ^ (d - 3) := by positivity
  omega

/-- **每个 `BCount` 的上界**（第 6 步前半 + 第 7 步）。 -/
theorem BCount_le_Rtot {d : ℕ} (hd : 3 ≤ d) {R₀ : ℕ → ℝ}
    (hMV : MVSBound (d - 1) R₀) :
    ∀ (c N M : ℕ), 1 ≤ N → 1 ≤ M → M ≤ N → ∀ (a : ℕ → ℤ), a d ≠ 0 →
    (∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) →
    ∀ (h : ℤ), h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 → ∀ Q : ℤ,
      (BCount (fun n => polyEval a d n) M h (4 * 8 ^ (d - 3)) Q : ℝ)
        ≤ max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) := by
  intro c N M hN hM1 hMN a had ha h hS Q
  have h1 := BCount_le_integral (fun n => polyEval a d n) M h (4 * 8 ^ (d - 3)) Q
  rw [two_mul_s hd] at h1
  exact le_trans h1 (integral_norm_T_pow_le_R hd hMV c N M hN hM1 hMN a had ha h hS)

/-- **第 8 步**：四重和被 `Rtot^4` 乘「满足 `Q₁+…+Q₄ = 0` 的项数」控制。 -/
theorem four_sum_le_count {d : ℕ} (hd : 3 ≤ d) {R₀ : ℕ → ℝ}
    (hMV : MVSBound (d - 1) R₀) :
    ∀ (c N M : ℕ), 1 ≤ N → 1 ≤ M → M ≤ N → ∀ (a : ℕ → ℤ), a d ≠ 0 →
    (∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) →
    (∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4)
      ≤ (max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1))) ^ 4
        * (∑ h1 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
          ∑ h2 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
          ∑ h3 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
          ∑ h4 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
          ∑ Q1 ∈ QSet (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)),
          ∑ Q2 ∈ QSet (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)),
          ∑ Q3 ∈ QSet (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)),
          ∑ Q4 ∈ QSet (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)),
            (if Q1 + Q2 + Q3 + Q4 = 0 then (1 : ℝ) else 0)) := by
  intro c N M hN hM1 hMN a had ha
  rw [four_sum_eq hd a M]
  set Rt : ℝ := max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) with hRt
  have hRtpos : 0 < Rt := by
    rw [hRt]
    have h1 : (0 : ℝ) < max (R₀ (coeffConst c d)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h3 : (0 : ℝ) < (N : ℝ) ^ (8 ^ (d - 2) - (d - 1)) := by
      have : (0:ℝ) < N := by exact_mod_cast hN
      positivity
    exact mul_pos h1 h3
  have hRt0 : 0 ≤ Rt := le_of_lt hRtpos
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h1 h1S => Finset.sum_le_sum (fun h2 h2S =>
    Finset.sum_le_sum (fun h3 h3S => Finset.sum_le_sum (fun h4 h4S =>
    Finset.sum_le_sum (fun Q1 Q1S => Finset.sum_le_sum (fun Q2 Q2S =>
    Finset.sum_le_sum (fun Q3 Q3S => Finset.sum_le_sum (fun Q4 Q4S => ?_))))))))
  have hB1 : (BCount (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)) Q1 : ℝ) ≤ Rt := by
    rw [hRt]; exact BCount_le_Rtot hd hMV c N M hN hM1 hMN a had ha h1 h1S Q1
  have hB2 : (BCount (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)) Q2 : ℝ) ≤ Rt := by
    rw [hRt]; exact BCount_le_Rtot hd hMV c N M hN hM1 hMN a had ha h2 h2S Q2
  have hB3 : (BCount (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)) Q3 : ℝ) ≤ Rt := by
    rw [hRt]; exact BCount_le_Rtot hd hMV c N M hN hM1 hMN a had ha h3 h3S Q3
  have hB4 : (BCount (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)) Q4 : ℝ) ≤ Rt := by
    rw [hRt]; exact BCount_le_Rtot hd hMV c N M hN hM1 hMN a had ha h4 h4S Q4
  have hC1 : (0 : ℝ) ≤ (BCount (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)) Q1 : ℝ) := by
    positivity
  have hC2 : (0 : ℝ) ≤ (BCount (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)) Q2 : ℝ) := by
    positivity
  have hC3 : (0 : ℝ) ≤ (BCount (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)) Q3 : ℝ) := by
    positivity
  have hC4 : (0 : ℝ) ≤ (BCount (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)) Q4 : ℝ) := by
    positivity
  have hP : (BCount (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)) Q1 : ℝ)
      * (BCount (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)) Q2 : ℝ)
      * (BCount (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)) Q3 : ℝ)
      * (BCount (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)) Q4 : ℝ) ≤ Rt ^ 4 := by
    have h12 : (BCount (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)) Q1 : ℝ)
        * (BCount (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)) Q2 : ℝ) ≤ Rt * Rt :=
      mul_le_mul hB1 hB2 hC2 hRt0
    have h123 : (BCount (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)) Q1 : ℝ)
        * (BCount (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)) Q2 : ℝ)
        * (BCount (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)) Q3 : ℝ) ≤ Rt * Rt * Rt :=
      mul_le_mul h12 hB3 hC3 (by positivity)
    have h1234 := mul_le_mul h123 hB4 hC4 (by positivity)
    calc (BCount (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)) Q1 : ℝ)
          * (BCount (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)) Q2 : ℝ)
          * (BCount (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)) Q3 : ℝ)
          * (BCount (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)) Q4 : ℝ)
        ≤ Rt * Rt * Rt * Rt := h1234
      _ = Rt ^ 4 := by ring
  by_cases hc : Q1 + Q2 + Q3 + Q4 = 0
  · rw [if_pos hc, if_pos hc, mul_one]
    exact hP
  · rw [if_neg hc, if_neg hc, mul_zero]

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringIndStep2Counting.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringIndStep2Counting
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringIndStep2Counting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringIndStep2.lean#L494-L1003
   Modified for this repository. Local imports use their D5 module paths.
   This file contains one segment of a split upstream module.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.unusedSimpArgs false

open Finset intervalIntegral

namespace Waring

/- Adapted from https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringQuadSum.lean#L1-L239 -/

/-- **桥接**：多项式情形 `Qsum` 整体提出 `h` 因子。 -/
theorem Qsum_polyEval (a : ℕ → ℤ) (d : ℕ) (h : ℤ) {s : ℕ} (u : Fin s → ℕ) :
    Qsum (polyEval a d) h u = h * ∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ) := by
  unfold Qsum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => dshift_polyEval a d h (u i))

/-- `n ∈ TS M h ⇒ n ≤ M`。 -/
theorem mem_TS_le {M : ℕ} {h : ℤ} {n : ℕ} (hn : n ∈ TS M h) : n ≤ M := by
  rw [TS, Finset.mem_filter, Finset.mem_range] at hn
  omega

/-- `Q ∈ QSet` 可以写成两个 `Qsum` 之差。 -/
theorem QSet_exists {f : ℤ → ℤ} {M : ℕ} {h : ℤ} {s : ℕ} {Q : ℤ}
    (hQ : Q ∈ QSet f M h s) :
    ∃ u ∈ PIdx M h s, ∃ v ∈ PIdx M h s, Q = Qsum f h u - Qsum f h v := by
  classical
  rw [QSet] at hQ
  obtain ⟨a, ha, hQa⟩ := Finset.mem_biUnion.mp hQ
  rw [Finset.mem_image] at ha hQa
  obtain ⟨v, hv, hav⟩ := ha
  obtain ⟨b, hb, hQb⟩ := hQa
  rw [Finset.mem_image] at hb
  obtain ⟨u, hu, hbu⟩ := hb
  subst hav hbu
  exact ⟨u, hu, v, hv, hQb.symm⟩

/-- 多项式情形：`QSet` 中的每个频率都被 `h` 整除。 -/
theorem QSet_dvd {a : ℕ → ℤ} {d : ℕ} {M : ℕ} {h : ℤ} {s : ℕ} {Q : ℤ}
    (hQ : Q ∈ QSet (fun n => polyEval a d n) M h s) : h ∣ Q := by
  obtain ⟨u, hu, v, hv, hQeq⟩ := QSet_exists hQ
  rw [hQeq, Qsum_polyEval, Qsum_polyEval]
  exact ⟨(∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ))
      - (∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ)), by ring⟩

/-- `φ(n) = polyEval (diffCoeff a d h) d n` 在 `|n| ≤ N` 上的界。 -/
theorem polyEval_diffCoeff_abs_le {a : ℕ → ℤ} {d : ℕ} {h : ℤ} {c N : ℕ}
    (hd : 1 ≤ d) (ha : ∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j))
    (hh : |h| ≤ (N : ℤ)) {n : ℤ} (hn : |n| ≤ (N : ℤ)) :
    |polyEval (diffCoeff a d h) d n| ≤ (((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1) := by
  unfold polyEval
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ j ∈ Finset.range (d + 1),
      |diffCoeff a d h j * n ^ j| ≤ ((coeffConst c d : ℤ) * (N : ℤ) ^ (d - 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases lt_or_eq_of_le (show j ≤ d from by omega) with hjd | hjd
    · rw [abs_mul, abs_pow]
      have h1 := diffCoeff_bound' (a := a) (d := d) (h := h) (c := c) (N := N) ha hh j hjd
      have hnabs : |n| ^ j ≤ (N : ℤ) ^ j := pow_le_pow_left₀ (abs_nonneg n) hn j
      have hN0 : (0 : ℤ) ≤ (N : ℤ) := by positivity
      calc |diffCoeff a d h j| * |n| ^ j
          ≤ ((coeffConst c d : ℤ) * (N : ℤ) ^ (d - 1 - j)) * (N : ℤ) ^ j :=
            mul_le_mul h1 hnabs (by positivity) (by positivity)
        _ = (coeffConst c d : ℤ) * ((N : ℤ) ^ (d - 1 - j) * (N : ℤ) ^ j) := by ring
        _ = (coeffConst c d : ℤ) * (N : ℤ) ^ ((d - 1 - j) + j) := by rw [pow_add]
        _ = (coeffConst c d : ℤ) * (N : ℤ) ^ (d - 1) := by
            rw [show d - 1 - j + j = d - 1 by omega]
    · rw [hjd, diffCoeff_eq_zero_of_le le_rfl]
      simp only [zero_mul, abs_zero]
      positivity
  calc ∑ j ∈ Finset.range (d + 1), |diffCoeff a d h j * n ^ j|
      ≤ ∑ j ∈ Finset.range (d + 1), ((coeffConst c d : ℤ) * (N : ℤ) ^ (d - 1)) :=
        Finset.sum_le_sum hterm
    _ = ((d + 1 : ℕ) : ℤ) * ((coeffConst c d : ℤ) * (N : ℤ) ^ (d - 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1) := by
        push_cast
        ring

/-- **频率比的大小界**：`Q ∈ QSet`、`h ≠ 0` 时 `|Q/h| ≤ 2s·(d+1)·coeffConst·N^{d−1}`。 -/
theorem QSet_div_abs_le {a : ℕ → ℤ} {d : ℕ} {c N M : ℕ} {h : ℤ} {s : ℕ} {Q : ℤ}
    (hd : 1 ≤ d) (ha : ∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j))
    (hhN : |h| ≤ (N : ℤ)) (hNM : M ≤ N) (hh0 : h ≠ 0)
    (hQ : Q ∈ QSet (fun n => polyEval a d n) M h s) :
    |Q / h| ≤ ((2 * s * ((d + 1) * coeffConst c d) * N ^ (d - 1) : ℕ) : ℤ) := by
  obtain ⟨u, hu, v, hv, hQeq⟩ := QSet_exists hQ
  have hU : ∀ i, u i ∈ TS M h := fun i => Fintype.mem_piFinset.mp hu i
  have hV : ∀ i, v i ∈ TS M h := fun i => Fintype.mem_piFinset.mp hv i
  have hb : ∀ (w : Fin s → ℕ), (∀ i, w i ∈ TS M h) →
      |∑ i : Fin s, polyEval (diffCoeff a d h) d (w i : ℤ)|
        ≤ (s : ℤ) * ((((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1)) := by
    intro w hw
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i : Fin s, |polyEval (diffCoeff a d h) d (w i : ℤ)|
        ≤ (((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1) := by
      intro i
      have hi : w i ≤ M := mem_TS_le (hw i)
      have hn : |((w i : ℕ) : ℤ)| ≤ (N : ℤ) := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : ((w i : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hi
        have h2 : (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast hNM
        linarith
      exact polyEval_diffCoeff_abs_le hd ha hhN hn
    calc ∑ i : Fin s, |polyEval (diffCoeff a d h) d (w i : ℤ)|
        ≤ ∑ i : Fin s, (((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = (s : ℤ) * ((((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hQeq, Qsum_polyEval, Qsum_polyEval]
  have heq : (h * (∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ))
        - h * (∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ))) / h
      = (∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ))
        - (∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ)) := by
    rw [show h * (∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ))
          - h * (∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ))
        = h * ((∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ))
          - (∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ))) by ring]
    exact Int.mul_ediv_cancel_left _ hh0
  rw [heq]
  have h1 := hb u hU
  have h2 := hb v hV
  have h3 : |(∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ))
      - (∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ))|
      ≤ |∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ)|
        + |∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ)| := abs_sub _ _
  have h4 : |(∑ i : Fin s, polyEval (diffCoeff a d h) d (u i : ℤ))
      - (∑ i : Fin s, polyEval (diffCoeff a d h) d (v i : ℤ))|
      ≤ (s : ℤ) * ((((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1))
        + (s : ℤ) * ((((d + 1) * coeffConst c d : ℕ) : ℤ) * (N : ℤ) ^ (d - 1)) := by
    linarith
  refine le_trans h4 (le_of_eq ?_)
  push_cast
  ring

/-- `Fintype.piFinset` 在 `Fin 4` 上展开成 4 层求和。 -/
theorem sum_piFinset_fin4 {α : Type*} [DecidableEq α] (S : Finset α)
    (F : (Fin 4 → α) → ℝ) :
    (∑ f ∈ Fintype.piFinset (fun _ : Fin 4 => S), F f)
      = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          F (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d) := by
  classical
  let g : α × (α × (α × α)) → ℝ := fun y => F (fun i => if i = 0 then y.1
    else if i = 1 then y.2.1 else if i = 2 then y.2.2.1 else y.2.2.2)
  have hsplit : (∑ x ∈ S ×ˢ (S ×ˢ (S ×ˢ S)), g x)
      = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          F (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d) := by
    have h1 : (∑ x ∈ S ×ˢ (S ×ˢ (S ×ˢ S)), g x)
        = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, g (a, (b, (c, d))) := by
      simp only [Finset.sum_product]
    rw [h1]
  rw [← hsplit]
  refine Finset.sum_bij
    (fun (f : Fin 4 → α) (_ : f ∈ Fintype.piFinset (fun _ : Fin 4 => S)) =>
      (f 0, (f 1, (f 2, f 3)))) ?_ ?_ ?_ ?_
  · -- 像落入盒子
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
    exact ⟨hf 0, hf 1, hf 2, hf 3⟩
  · -- 单射
    intro f _ f' _ heq
    have h1 : f 0 = f' 0 := by simpa using congrArg (fun z => z.1) heq
    have h2 : f 1 = f' 1 := by simpa using congrArg (fun z => z.2.1) heq
    have h3 : f 2 = f' 2 := by simpa using congrArg (fun z => z.2.2.1) heq
    have h4 : f 3 = f' 3 := by simpa using congrArg (fun z => z.2.2.2) heq
    funext i
    fin_cases i <;> assumption
  · -- 满射
    intro x hx
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hx
    obtain ⟨ha, hb, hc, hd⟩ := hx
    obtain ⟨a, b, c, d⟩ := x
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d,
      ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      fin_cases i <;> simp [ha, hb, hc, hd]
    · simp
  · -- 被求和项一致
    intro f _
    show F f = g (f 0, (f 1, (f 2, f 3)))
    simp only [g]
    congr 1
    funext i
    fin_cases i <;> simp

/-- 第 9 步的 `K`：`|Q/h| ≤ K`（`Q ∈ QSet`，`h ≠ 0`）。 -/
def Kf (c d N : ℕ) : ℕ :=
  2 * (4 * 8 ^ (d - 3)) * ((d + 1) * coeffConst c d) * N ^ (d - 1)

/-- 符号函数（`z = 0` 时取 `1`）。 -/
def sgn (z : ℤ) : ℤ := if 0 ≤ z then 1 else -1

theorem sgn_mul_abs (z : ℤ) : sgn z * |z| = z := by
  rw [sgn]
  by_cases h : 0 ≤ z
  · rw [if_pos h, one_mul, abs_of_nonneg h]
  · rw [if_neg h, neg_one_mul, abs_of_neg (by omega)]
    ring

theorem sgn_ne_zero (z : ℤ) : sgn z ≠ 0 := by
  rw [sgn]; split <;> norm_num

theorem sgn_abs (z : ℤ) : |sgn z| = 1 := by
  rw [sgn]; split <;> norm_num

theorem sgn_mul_self (z : ℤ) : sgn z * sgn z = 1 := by
  rw [sgn]; split <;> norm_num

/-- 符号收缩映射 `(h, m) ↦ ((sgn(mᵢ)·hᵢ, |mᵢ|), sgn(mᵢ))`。 -/
noncomputable def sgnMap :
    (Fin 4 → ℤ) × (Fin 4 → ℤ) → ((Fin 4 → ℤ) × (Fin 4 → ℤ)) × (Fin 4 → ℤ) :=
  fun p => ((fun i => sgn (p.2 i) * p.1 i, fun i => |p.2 i|), fun i => sgn (p.2 i))

/-- 符号向量盒子 `{±1}⁴`。 -/
noncomputable def SymBox : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => ({1, -1} : Finset ℤ))

/-- **(9b) 符号收缩**：`|mᵢ| ≤ K` 的四元组计数不超过 `16·hmCount7 M K`。

映射 `sgnMap : (h, m) ↦ ((sgn(mᵢ)·hᵢ, |mᵢ|), sgn(mᵢ))` 把 `h` 的符号翻转与 `m` 一起，
故 `Σᵢ (sgn(mᵢ)hᵢ)·|mᵢ| = Σᵢ hᵢmᵢ`，方程保持不变；像落在 `hmCount7` 的盒子 `× SymBox`。 -/
theorem card_sym_shrink (M K : ℕ) :
    ((hBox7 M ×ˢ (Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) (K : ℤ)))).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => ∑ i, p.1 i * p.2 i = 0)).card
      ≤ 16 * hmCount7 M K := by
  classical
  set Msign : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) (K : ℤ)) with hMsign
  set A : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)) :=
    (hBox7 M ×ˢ Msign).filter (fun p => ∑ i, p.1 i * p.2 i = 0) with hA
  set B : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)) :=
    (hBox7 M ×ˢ mBox7 K).filter (fun p => ∑ i, p.1 i * p.2 i = 0) with hB
  have hBcard : B.card = hmCount7 M K := by
    rw [hB, hmCount7, show (hBox7 M).product (mBox7 K) = hBox7 M ×ˢ mBox7 K from rfl]
  have hmain : A.card ≤ (B ×ˢ SymBox).card := by
    refine Finset.card_le_card_of_injOn sgnMap ?_ ?_
    · -- 像落在 `B × SymBox`
      intro p hp
      rw [Finset.mem_coe, hA, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hp0⟩ := hp
      rw [hBox7, Fintype.mem_piFinset] at hp1
      rw [hMsign, Fintype.mem_piFinset] at hp2
      rw [Finset.mem_coe, Finset.mem_product, hB, Finset.mem_filter, Finset.mem_product]
      simp only [sgnMap]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · -- `sgn m * h ∈ hBox7 M`
        rw [hBox7, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_erase, Finset.mem_Icc]
        have h1 := hp1 i
        rw [Finset.mem_erase, Finset.mem_Icc] at h1
        have habs : |p.1 i| ≤ (M : ℤ) := abs_le.mpr h1.2
        have hmul : |sgn (p.2 i) * p.1 i| = |p.1 i| := by
          rw [abs_mul, sgn_abs, one_mul]
        have habs' : |sgn (p.2 i) * p.1 i| ≤ (M : ℤ) := by
          rw [hmul]; exact habs
        exact ⟨mul_ne_zero (sgn_ne_zero _) h1.1, (abs_le.mp habs').1, (abs_le.mp habs').2⟩
      · -- `|m| ∈ mBox7 K`
        rw [mBox7, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have h2 := hp2 i
        rw [Finset.mem_Icc] at h2
        have h2' : |p.2 i| ≤ (K : ℤ) := by
          rw [abs_le]; exact h2
        exact ⟨abs_nonneg _, h2'⟩
      · -- 和为零
        have hsum : (∑ i : Fin 4, (sgn (p.2 i) * p.1 i) * |p.2 i|)
            = ∑ i : Fin 4, p.1 i * p.2 i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          calc (sgn (p.2 i) * p.1 i) * |p.2 i| = p.1 i * (sgn (p.2 i) * |p.2 i|) := by ring
            _ = p.1 i * p.2 i := by rw [sgn_mul_abs]
        rw [hsum]
        exact hp0
      · -- `sgn m ∈ {±1}⁴`
        rw [SymBox, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases h : 0 ≤ p.2 i
        · rw [sgn, if_pos h]; exact Or.inl rfl
        · rw [sgn, if_neg h]; exact Or.inr rfl
    · -- 单射
      intro p hp q hq heq
      simp only [sgnMap, Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, h3⟩ := heq
      have hm : p.2 = q.2 := by
        funext i
        have e1 := congrFun h3 i
        have e2 := congrFun h2 i
        calc p.2 i = sgn (p.2 i) * |p.2 i| := (sgn_mul_abs _).symm
          _ = sgn (q.2 i) * |q.2 i| := by rw [e1, e2]
          _ = q.2 i := sgn_mul_abs _
      have hh : p.1 = q.1 := by
        funext i
        have e1 := congrFun h1 i
        have e3 := congrFun h3 i
        have hfin : sgn (p.2 i) * p.1 i = sgn (p.2 i) * q.1 i := by rw [e1, ← e3]
        calc p.1 i = sgn (p.2 i) * (sgn (p.2 i) * p.1 i) := by
              rw [← mul_assoc, sgn_mul_self, one_mul]
          _ = sgn (p.2 i) * (sgn (p.2 i) * q.1 i) := by rw [hfin]
          _ = q.1 i := by rw [← mul_assoc, sgn_mul_self, one_mul]
      exact Prod.ext hh hm
  rw [Finset.card_product, hBcard, SymBox, Fintype.card_piFinset] at hmain
  simp at hmain
  linarith

/-- `polyEval a 2` 与 `qf (a 2) (a 1)` 差一个常数项。 -/
theorem polyEval_two_eq (a : ℕ → ℤ) (n : ℤ) :
    polyEval a 2 n = qf (a 2) (a 1) n + a 0 := by
  unfold polyEval qf
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.sum_range_zero, Nat.reduceAdd]
  ring

/-- `expSum` 与 `qSum` 差一个模 1 的因子。 -/
theorem expSum_polyEval_two (a : ℕ → ℤ) (N : ℕ) (α : ℝ) :
    expSum (fun n => polyEval a 2 n) N α
      = e ((a 0 : ℝ) * α) * qSum (a 2) (a 1) N α := by
  unfold expSum qSum
  rw [Fin.sum_univ_eq_sum_range
    (f := fun m : ℕ => e (((qf (a 2) (a 1) (m : ℤ) : ℤ) : ℝ) * α))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hbeta : (fun n => polyEval a 2 n) (n : ℤ) = polyEval a 2 (n : ℤ) := rfl
  rw [hbeta, polyEval_two_eq]
  have hsplit : (((qf (a 2) (a 1) (n : ℤ) + a 0 : ℤ)) : ℝ) * α
      = ((qf (a 2) (a 1) (n : ℤ) : ℤ) : ℝ) * α + ((a 0 : ℤ) : ℝ) * α := by
    push_cast
    ring
  rw [hsplit, e_add]
  ring

/-- **加强版基例的计数界**（求和长度 `M ≤ N`、系数尺度 `N`）。 -/
theorem qEqCount_le_MN (a b : ℤ) (ha : a ≠ 0) (c₁ c₂ N M : ℕ)
    (hM1 : 1 ≤ M) (hM : M ≤ N) (ha2 : a.natAbs ≤ c₂) (hb1 : b.natAbs ≤ c₁ * N) :
    qEqCount a b M ≤ 10000 * (4 * c₂ + 2 * c₁) * N ^ 6 := by
  classical
  -- 链：`qEqCount ≤ qHMCount ≤ Σ qQ² ≤ 10000·qK·M⁴`
  have hstep : (qEqCount a b M : ℚ) ≤ 10000 * (qK a b M : ℚ) * (M : ℚ) ^ 4 := by
    have h1 : (qEqCount a b M : ℚ) ≤ (qHMCount a b M : ℚ) := by
      exact_mod_cast qEqCount_le_qHMCount a b M
    have h2 : (qHMCount a b M : ℚ)
        ≤ ((∑ n ∈ Finset.Icc (-(qK a b M)) (qK a b M), qQ a b M (2 * M) n ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast qHMCount_le_sum_sq a b M
    exact le_trans h1 (le_trans h2 (sum_qQ_sq_le_K a b ha M hM1))
  -- `qK ≤ (4c₂+2c₁)·N·M`
  have hKz : qK a b M ≤ ((4 * (c₂ : ℤ) + 2 * (c₁ : ℤ)) * (N : ℤ)) * (M : ℤ) := by
    have h1 : (a.natAbs : ℤ) ≤ (c₂ : ℤ) := by exact_mod_cast ha2
    have h2 : (b.natAbs : ℤ) ≤ (c₁ : ℤ) * (N : ℤ) := by
      have hcast : ((c₁ * N : ℕ) : ℤ) = (c₁ : ℤ) * (N : ℤ) := by push_cast; ring
      rw [← hcast]
      exact_mod_cast hb1
    have hM0 : (0 : ℤ) ≤ (M : ℤ) := by positivity
    have hMN : (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast hM
    have hsq : (M : ℤ) ^ 2 ≤ (N : ℤ) * (M : ℤ) := by nlinarith [hM0, hMN]
    have hA : 4 * (M : ℤ) ^ 2 * (a.natAbs : ℤ) ≤ 4 * (N : ℤ) * (M : ℤ) * (c₂ : ℤ) := by
      nlinarith [hsq, h1, hM0, hMN]
    have hB : 2 * (M : ℤ) * (b.natAbs : ℤ) ≤ 2 * (N : ℤ) * (M : ℤ) * (c₁ : ℤ) := by
      nlinarith [h2, hM0]
    unfold qK
    calc 4 * (M : ℤ) ^ 2 * (a.natAbs : ℤ) + 2 * (M : ℤ) * (b.natAbs : ℤ)
        ≤ 4 * (N : ℤ) * (M : ℤ) * (c₂ : ℤ) + 2 * (N : ℤ) * (M : ℤ) * (c₁ : ℤ) := by
          linarith [hA, hB]
      _ = ((4 * (c₂ : ℤ) + 2 * (c₁ : ℤ)) * (N : ℤ)) * (M : ℤ) := by ring
  -- 合并（ℚ）
  have hKq : (qK a b M : ℚ)
      ≤ ((4 * (c₂ : ℚ) + 2 * (c₁ : ℚ)) * (N : ℚ)) * (M : ℚ) := by
    exact_mod_cast hKz
  have hMq1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM1
  have hMNq : (M : ℚ) ≤ (N : ℚ) := by exact_mod_cast hM
  have hfinal : (qEqCount a b M : ℚ) ≤ 10000 * (4 * (c₂ : ℚ) + 2 * (c₁ : ℚ)) * (N : ℚ) ^ 6 := by
    refine le_trans hstep ?_
    have h4 : (0 : ℚ) ≤ (M : ℚ) ^ 4 := by positivity
    have h16 : (10000 : ℚ) * (qK a b M : ℚ) * (M : ℚ) ^ 4
        ≤ 10000 * (((4 * (c₂ : ℚ) + 2 * (c₁ : ℚ)) * (N : ℚ)) * (M : ℚ)) * (M : ℚ) ^ 4 := by
      nlinarith [hKq, h4, sq_nonneg (M : ℚ)]
    refine le_trans h16 ?_
    have hM5 : (M : ℚ) ^ 5 ≤ (N : ℚ) ^ 5 := pow_le_pow_left₀ (by positivity) hMNq 5
    nlinarith [hM5, hMNq, pow_pos (by positivity : (0 : ℚ) < (M : ℚ)) 5]
  exact_mod_cast hfinal

/-- **加强版基例 `P(2)`**（`M ≤ N`）：`≤ R(c)·N⁶`。 -/
theorem meanValueBoundS_two : MeanValueBoundS 2 := by
  refine ⟨fun c : ℕ => 100000 * (((4 * c + 2 * c + 1 : ℕ) : ℝ) ^ 4), ?_, ?_⟩
  · intro c
    positivity
  · intro c N M hN hM1 hM a ha2nz ha
    have h2 : (a 2).natAbs ≤ c := by
      have h := ha 2 (le_refl 2)
      rw [pow_zero, mul_one] at h
      rw [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    have h1 : (a 1).natAbs ≤ c * N := by
      have h := ha 1 (by norm_num)
      rw [pow_one] at h
      rw [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    have h2' : (a 2 : ℤ) ≠ 0 := ha2nz
    have hfun : ∀ α : ℝ, ‖expSum (fun n => polyEval a 2 n) M α‖ ^ (8 ^ (2 - 1))
        = (Complex.normSq (qSum (a 2) (a 1) M α)) ^ 4 := by
      intro α
      rw [expSum_polyEval_two, norm_mul, norm_e, one_mul]
      rw [Complex.normSq_eq_norm_sq]
      norm_num
      ring
    simp_rw [hfun]
    rw [integral_normSq_pow_four_q]
    -- `qEqCount a b M ≤ 10⁴(4c+2c)N⁶`
    have hcnt := qEqCount_le_MN (a 2) (a 1) h2' c c N M hM1 hM h2 h1
    have hc : (qEqCount (a 2) (a 1) M : ℝ) ≤ 10000 * ((4 * c + 2 * c : ℕ) : ℝ) * (N : ℝ) ^ 6 := by
      exact_mod_cast hcnt
    refine le_trans hc ?_
    have hR : (10000 : ℝ) * ((4 * c + 2 * c : ℕ) : ℝ) * (N : ℝ) ^ 6
        ≤ 100000 * (((4 * c + 2 * c + 1 : ℕ) : ℝ) ^ 4) * (N : ℝ) ^ (8 ^ (2 - 1) - 2) := by
      have hexp : (8 ^ (2 - 1) - 2 : ℕ) = 6 := by norm_num
      rw [hexp]
      have h1 : (1 : ℝ) ≤ ((4 * c + 2 * c + 1 : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ 4 * c + 2 * c + 1 := by omega
        exact_mod_cast this
      have h2 : ((4 * c + 2 * c : ℕ) : ℝ) ≤ ((4 * c + 2 * c + 1 : ℕ) : ℝ) ^ 4 := by
        have hle : ((4 * c + 2 * c : ℕ) : ℝ) ≤ ((4 * c + 2 * c + 1 : ℕ) : ℝ) := by
          push_cast
          linarith only [h1]
        calc ((4 * c + 2 * c : ℕ) : ℝ) ≤ ((4 * c + 2 * c + 1 : ℕ) : ℝ) := hle
          _ = ((4 * c + 2 * c + 1 : ℕ) : ℝ) ^ 1 := by ring
          _ ≤ ((4 * c + 2 * c + 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      have hkey : (10000 : ℝ) * ((4 * c + 2 * c : ℕ) : ℝ)
          ≤ 100000 * (((4 * c + 2 * c + 1 : ℕ) : ℝ) ^ 4) := by
        nlinarith [h2, pow_nonneg (by linarith only [h1] : (0:ℝ) ≤ ((4 * c + 2 * c + 1 : ℕ) : ℝ)) 4]
      exact mul_le_mul_of_nonneg_right hkey (by positivity)
    exact hR

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringIndStep2.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringIndStep2
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringIndStep2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringIndStep2.lean#L1004-L1776
   Modified for this repository. Local imports use their D5 module paths.
   This file contains one segment of a split upstream module.
   Inactive commented proof drafts are omitted.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

open Finset intervalIntegral

namespace Waring

/-- 由 `a d ≠ 0` 与系数界得 `1 ≤ c`。 -/
theorem one_le_c {a : ℕ → ℤ} {d c N : ℕ} (had : a d ≠ 0)
    (ha : ∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) : 1 ≤ c := by
  have h := ha d le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at h
  have h1 : (1 : ℤ) ≤ |a d| := abs_pos.mpr had
  have h2 : (1 : ℤ) ≤ (c : ℤ) := le_trans h1 h
  exact_mod_cast h2

/-- `1 ≤ coeffConst c d`（`c ≥ 1`，`d ≥ 1`）。 -/
theorem coeffConst_pos {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) : 1 ≤ coeffConst c d := by
  unfold coeffConst
  have h0 : (0 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have h00 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hinner : (1 : ℕ) ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose j 0 := by
    have hle : Nat.choose 0 0 ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose j 0 :=
      Finset.single_le_sum (f := fun j => Nat.choose j 0) (fun i _ => by positivity) h00
    simpa using hle
  have houter : (1 : ℕ) ≤ ∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), Nat.choose j r := by
    have hle : (∑ j ∈ Finset.range (d + 1), Nat.choose j 0)
        ≤ ∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), Nat.choose j r :=
      Finset.single_le_sum (f := fun r => ∑ j ∈ Finset.range (d + 1), Nat.choose j r)
        (fun i _ => by positivity) h0
    exact le_trans hinner hle
  calc (1 : ℕ) = 1 * 1 := by ring
    _ ≤ c * ∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), Nat.choose j r :=
        Nat.mul_le_mul hc houter

/-- `M ≤ Kf c d N`（`1 ≤ c`、`d ≥ 3`、`N ≥ 1`、`M ≤ N`）。 -/
theorem le_Kf {c d N M : ℕ} (hd : 3 ≤ d) (hc : 1 ≤ c) (hN : 1 ≤ N) (hM : M ≤ N) :
    M ≤ Kf c d N := by
  have hC : 1 ≤ coeffConst c d := coeffConst_pos hc (by omega)
  have hCc : 1 ≤ (d + 1) * coeffConst c d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNle : N ≤ N ^ (d - 1) := by
    have h1 : N ^ 1 ≤ N ^ (d - 1) := pow_le_pow_right₀ hN (by omega)
    simpa using h1
  have hcoef : 8 ≤ 2 * (4 * 8 ^ (d - 3)) * ((d + 1) * coeffConst c d) := by
    have h1 : 4 ≤ 4 * 8 ^ (d - 3) := by have := one_le_s d; omega
    nlinarith
  unfold Kf
  calc M ≤ N := hM
    _ ≤ N ^ (d - 1) := hNle
    _ ≤ 8 * N ^ (d - 1) := by omega
    _ ≤ (2 * (4 * 8 ^ (d - 3)) * ((d + 1) * coeffConst c d)) * N ^ (d - 1) :=
        Nat.mul_le_mul_right _ hcoef
    _ = 2 * (4 * 8 ^ (d - 3)) * ((d + 1) * coeffConst c d) * N ^ (d - 1) := by ring

/-- `QSf a d M h = QSet (polyEval a d) M h (4·8^{d−3})`（缩短记号，控制 `whnf` 开销）。 -/
noncomputable def QSf (a : ℕ → ℤ) (d M : ℕ) (h : ℤ) : Finset ℤ :=
  QSet (fun n => polyEval a d n) M h (4 * 8 ^ (d - 3))

set_option maxHeartbeats 800000 in
/-- 4 层 `QSet` 求和放大到 `K` 盒子（逐层 `Q ↦ Q/h`，**不展开 `QSet`/`Finset.pi`**）。 -/
theorem sum_four_Q_le_MBox {d : ℕ} (hd : 3 ≤ d) (c N M : ℕ) (hNM : M ≤ N)
    (a : ℕ → ℤ) (ha : ∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j))
    {h1 h2 h3 h4 : ℤ} (hb1 : |h1| ≤ (M : ℤ)) (hb2 : |h2| ≤ (M : ℤ))
    (hb3 : |h3| ≤ (M : ℤ)) (hb4 : |h4| ≤ (M : ℤ))
    (hn1 : h1 ≠ 0) (hn2 : h2 ≠ 0) (hn3 : h3 ≠ 0) (hn4 : h4 ≠ 0) :
    (∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if Q1 + Q2 + Q3 + Q4 = 0 then (1 : ℝ) else 0))
      ≤ ∑ m1 ∈ Finset.Icc (-((Kf c d N : ℕ) : ℤ)) ((Kf c d N : ℕ) : ℤ),
          ∑ m2 ∈ Finset.Icc (-((Kf c d N : ℕ) : ℤ)) ((Kf c d N : ℕ) : ℤ),
          ∑ m3 ∈ Finset.Icc (-((Kf c d N : ℕ) : ℤ)) ((Kf c d N : ℕ) : ℤ),
          ∑ m4 ∈ Finset.Icc (-((Kf c d N : ℕ) : ℤ)) ((Kf c d N : ℕ) : ℤ),
          (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * m4 = 0 then (1 : ℝ) else 0) := by
  classical
  have hd1 : 1 ≤ d := by omega
  set KB : Finset ℤ := Finset.Icc (-((Kf c d N : ℕ) : ℤ)) ((Kf c d N : ℕ) : ℤ) with hKB
  -- 除法还原：`h * (Q / h) = Q`（`Q ∈ QSet` 时 `h ∣ Q`）
  have hdiv : ∀ (h Q : ℤ), Q ∈ QSf a d M h → h * (Q / h) = Q := by
    intro h Q hQ
    have hd' := QSet_dvd hQ
    calc h * (Q / h) = Q / h * h := by ring
      _ = Q := Int.ediv_mul_cancel hd'
  -- `Q ↦ Q/h` 在 `QSet` 上单射
  have hinj : ∀ (h : ℤ), h ≠ 0 → Set.InjOn (fun Q : ℤ => Q / h) (↑(QSf a d M h) : Set ℤ) := by
    intro h _ Q hQ Q' hQ' heq
    simp only at heq
    calc Q = h * (Q / h) := (hdiv h Q hQ).symm
      _ = h * (Q' / h) := by rw [heq]
      _ = Q' := hdiv h Q' hQ'
  -- 像落在 `K` 盒子
  have hmem : ∀ (h : ℤ), h ≠ 0 → |h| ≤ (M : ℤ) → ∀ Q ∈ QSf a d M h, Q / h ∈ KB := by
    intro h hh0 hhb Q hQ
    rw [hKB, Finset.mem_Icc]
    have hNabs : |h| ≤ (N : ℤ) := le_trans hhb (by exact_mod_cast hNM)
    have hb := QSet_div_abs_le (a := a) (d := d) (c := c) (N := N) (M := M) (h := h)
      (s := 4 * 8 ^ (d - 3)) (Q := Q) hd1 ha hNabs hNM hh0 hQ
    rw [abs_le] at hb
    exact hb
  -- 单层：`∑_{Q ∈ QSet h} F (Q/h) ≤ ∑_{m ∈ KB} F m`
  have step : ∀ (h : ℤ), h ≠ 0 → |h| ≤ (M : ℤ) → ∀ (F : ℤ → ℝ), (∀ Q, 0 ≤ F Q) →
      (∑ Q ∈ QSf a d M h, F (Q / h)) ≤ ∑ m ∈ KB, F m := by
    intro h hh0 hhb F hF
    rw [← Finset.sum_image (f := F) (g := fun Q : ℤ => Q / h) (s := QSf a d M h) (hinj h hh0)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨Q, hQ, rfl⟩ := hm
      exact hmem h hh0 hhb Q hQ
    · intro m _ _; exact hF m
  calc (∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if Q1 + Q2 + Q3 + Q4 = 0 then (1 : ℝ) else 0))
      = (∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if h1 * (Q1 / h1) + Q2 + Q3 + Q4 = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl (fun Q1 hQ1 => Finset.sum_congr rfl (fun Q2 _ =>
          Finset.sum_congr rfl (fun Q3 _ => Finset.sum_congr rfl (fun Q4 _ => ?_))))
        rw [hdiv h1 Q1 hQ1]
    _ = (∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if h1 * (Q1 / h1) + h2 * (Q2 / h2) + Q3 + Q4 = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl (fun Q1 _ => Finset.sum_congr rfl (fun Q2 hQ2 =>
          Finset.sum_congr rfl (fun Q3 _ => Finset.sum_congr rfl (fun Q4 _ => ?_))))
        rw [hdiv h2 Q2 hQ2]
    _ = (∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if h1 * (Q1 / h1) + h2 * (Q2 / h2) + h3 * (Q3 / h3) + Q4 = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl (fun Q1 _ => Finset.sum_congr rfl (fun Q2 _ =>
          Finset.sum_congr rfl (fun Q3 hQ3 => Finset.sum_congr rfl (fun Q4 _ => ?_))))
        rw [hdiv h3 Q3 hQ3]
    _ = (∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if h1 * (Q1 / h1) + h2 * (Q2 / h2) + h3 * (Q3 / h3) + h4 * (Q4 / h4) = 0
          then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl (fun Q1 _ => Finset.sum_congr rfl (fun Q2 _ =>
          Finset.sum_congr rfl (fun Q3 _ => Finset.sum_congr rfl (fun Q4 hQ4 => ?_))))
        rw [hdiv h4 Q4 hQ4]
    _ ≤ (∑ m1 ∈ KB, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if h1 * m1 + h2 * (Q2 / h2) + h3 * (Q3 / h3) + h4 * (Q4 / h4) = 0
          then (1 : ℝ) else 0)) :=
        step h1 hn1 hb1 (fun m1 => ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3,
          ∑ Q4 ∈ QSf a d M h4,
          (if h1 * m1 + h2 * (Q2 / h2) + h3 * (Q3 / h3) + h4 * (Q4 / h4) = 0
            then (1 : ℝ) else 0)) (fun _ => by positivity)
    _ ≤ (∑ m1 ∈ KB, ∑ m2 ∈ KB, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if h1 * m1 + h2 * m2 + h3 * (Q3 / h3) + h4 * (Q4 / h4) = 0
          then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum (fun m1 _ => ?_)
        exact step h2 hn2 hb2 (fun m2 => ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
          (if h1 * m1 + h2 * m2 + h3 * (Q3 / h3) + h4 * (Q4 / h4) = 0
            then (1 : ℝ) else 0)) (fun _ => by positivity)
    _ ≤ (∑ m1 ∈ KB, ∑ m2 ∈ KB, ∑ m3 ∈ KB, ∑ Q4 ∈ QSf a d M h4,
        (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * (Q4 / h4) = 0
          then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum (fun m1 _ => Finset.sum_le_sum (fun m2 _ => ?_))
        exact step h3 hn3 hb3 (fun m3 => ∑ Q4 ∈ QSf a d M h4,
          (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * (Q4 / h4) = 0
            then (1 : ℝ) else 0)) (fun _ => by positivity)
    _ ≤ (∑ m1 ∈ KB, ∑ m2 ∈ KB, ∑ m3 ∈ KB, ∑ m4 ∈ KB,
        (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * m4 = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum (fun m1 _ => Finset.sum_le_sum (fun m2 _ =>
          Finset.sum_le_sum (fun m3 _ => ?_)))
        exact step h4 hn4 hb4 (fun m4 => (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * m4 = 0
          then (1 : ℝ) else 0)) (fun _ => by positivity)

set_option maxHeartbeats 1600000 in
/-- **(9c)**：满足 `Q₁+…+Q₄ = 0` 的 `(h,Q)` 四元组计数 ≤ `16·5250·(M·Kf)³`。 -/
theorem count_le {d : ℕ} (hd : 3 ≤ d) (c N M : ℕ) (hN : 1 ≤ N) (hM1 : 1 ≤ M) (hNM : M ≤ N)
    (a : ℕ → ℤ) (had : a d ≠ 0)
    (ha : ∀ j, j ≤ d → |a j| ≤ (c : ℤ) * (N : ℤ) ^ (d - j)) :
    (∑ h1 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
      ∑ h2 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
      ∑ h3 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
      ∑ h4 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
      ∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
        (if Q1 + Q2 + Q3 + Q4 = 0 then (1 : ℝ) else 0))
      ≤ (16 * (5250 * (M * Kf c d N) ^ 3 : ℕ) : ℝ) := by
  classical
  have hc : 1 ≤ c := one_le_c had ha
  have hMK : M ≤ Kf c d N := le_Kf hd hc hN hNM
  set S8 : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 with hS8
  set KB : Finset ℤ := Finset.Icc (-((Kf c d N : ℕ) : ℤ)) ((Kf c d N : ℕ) : ℤ) with hKB
  -- 第 1 步：4 层 `Q` → 4 层 `m`（逐层 `Q ↦ Q/h`，见 `sum_four_Q_le_MBox`）
  have hstep1 : (∑ h1 ∈ S8, ∑ h2 ∈ S8, ∑ h3 ∈ S8, ∑ h4 ∈ S8,
        ∑ Q1 ∈ QSf a d M h1, ∑ Q2 ∈ QSf a d M h2, ∑ Q3 ∈ QSf a d M h3, ∑ Q4 ∈ QSf a d M h4,
          (if Q1 + Q2 + Q3 + Q4 = 0 then (1 : ℝ) else 0))
      ≤ ∑ h1 ∈ S8, ∑ h2 ∈ S8, ∑ h3 ∈ S8, ∑ h4 ∈ S8,
          ∑ m1 ∈ KB, ∑ m2 ∈ KB, ∑ m3 ∈ KB, ∑ m4 ∈ KB,
          (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * m4 = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum (fun h1 hh1 => Finset.sum_le_sum (fun h2 hh2 =>
      Finset.sum_le_sum (fun h3 hh3 => Finset.sum_le_sum (fun h4 hh4 => ?_))))
    obtain ⟨hn1, hI1⟩ := Finset.mem_erase.mp hh1
    obtain ⟨hlo1, hhi1⟩ := Finset.mem_Icc.mp hI1
    obtain ⟨hn2, hI2⟩ := Finset.mem_erase.mp hh2
    obtain ⟨hlo2, hhi2⟩ := Finset.mem_Icc.mp hI2
    obtain ⟨hn3, hI3⟩ := Finset.mem_erase.mp hh3
    obtain ⟨hlo3, hhi3⟩ := Finset.mem_Icc.mp hI3
    obtain ⟨hn4, hI4⟩ := Finset.mem_erase.mp hh4
    obtain ⟨hlo4, hhi4⟩ := Finset.mem_Icc.mp hI4
    have hb1 : |h1| ≤ (M : ℤ) := abs_le.mpr ⟨hlo1, hhi1⟩
    have hb2 : |h2| ≤ (M : ℤ) := abs_le.mpr ⟨hlo2, hhi2⟩
    have hb3 : |h3| ≤ (M : ℤ) := abs_le.mpr ⟨hlo3, hhi3⟩
    have hb4 : |h4| ≤ (M : ℤ) := abs_le.mpr ⟨hlo4, hhi4⟩
    exact sum_four_Q_le_MBox hd c N M hNM a ha hb1 hb2 hb3 hb4 hn1 hn2 hn3 hn4
  refine le_trans hstep1 ?_
  -- 第 2 步：折叠成 `hBox7 M × (KB)⁴` 上的两层求和
  have hstep2 : (∑ h1 ∈ S8, ∑ h2 ∈ S8, ∑ h3 ∈ S8, ∑ h4 ∈ S8,
        ∑ m1 ∈ KB, ∑ m2 ∈ KB, ∑ m3 ∈ KB, ∑ m4 ∈ KB,
          (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * m4 = 0 then (1 : ℝ) else 0))
      = ∑ h ∈ hBox7 M, ∑ m ∈ Fintype.piFinset (fun _ : Fin 4 => KB),
          (if h 0 * m 0 + h 1 * m 1 + h 2 * m 2 + h 3 * m 3 = 0 then (1 : ℝ) else 0) := by
    rw [show (∑ h1 ∈ S8, ∑ h2 ∈ S8, ∑ h3 ∈ S8, ∑ h4 ∈ S8,
        ∑ m1 ∈ KB, ∑ m2 ∈ KB, ∑ m3 ∈ KB, ∑ m4 ∈ KB,
          (if h1 * m1 + h2 * m2 + h3 * m3 + h4 * m4 = 0 then (1 : ℝ) else 0))
        = ∑ h1 ∈ S8, ∑ h2 ∈ S8, ∑ h3 ∈ S8, ∑ h4 ∈ S8,
          ∑ m ∈ Fintype.piFinset (fun _ : Fin 4 => KB),
            (if h1 * (m 0) + h2 * (m 1) + h3 * (m 2) + h4 * (m 3) = 0 then (1 : ℝ) else 0) from by
      refine Finset.sum_congr rfl (fun h1 _ => Finset.sum_congr rfl (fun h2 _ =>
        Finset.sum_congr rfl (fun h3 _ => Finset.sum_congr rfl (fun h4 _ => ?_))))
      have key := sum_piFinset_fin4 (S := KB) (F := fun m : Fin 4 → ℤ =>
        (if h1 * (m 0) + h2 * (m 1) + h3 * (m 2) + h4 * (m 3) = 0 then (1 : ℝ) else 0))
      simp only [Fin.isValue, ↓reduceIte] at key
      exact key.symm]
    rw [show hBox7 M = Fintype.piFinset (fun _ : Fin 4 => S8) from rfl]
    have key2 := sum_piFinset_fin4 (S := S8) (F := fun h : Fin 4 → ℤ =>
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 4 => KB),
        (if h 0 * m 0 + h 1 * m 1 + h 2 * m 2 + h 3 * m 3 = 0 then (1 : ℝ) else 0))
    simp only [Fin.isValue, ↓reduceIte] at key2
    exact key2.symm
  rw [hstep2]
  -- 第 3 步：两层求和 → `card`（先在 `ℕ` 上做，再提升到 `ℝ`）
  have hstep3nat : (∑ h ∈ hBox7 M, ∑ m ∈ Fintype.piFinset (fun _ : Fin 4 => KB),
        (if h 0 * m 0 + h 1 * m 1 + h 2 * m 2 + h 3 * m 3 = 0 then (1 : ℕ) else 0))
      = ((hBox7 M ×ˢ Fintype.piFinset (fun _ : Fin 4 => KB)).filter
          (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => ∑ i : Fin 4, p.1 i * p.2 i = 0)).card := by
    rw [show (∑ h ∈ hBox7 M, ∑ m ∈ Fintype.piFinset (fun _ : Fin 4 => KB),
        (if h 0 * m 0 + h 1 * m 1 + h 2 * m 2 + h 3 * m 3 = 0 then (1 : ℕ) else 0))
        = ∑ h ∈ hBox7 M, ∑ m ∈ Fintype.piFinset (fun _ : Fin 4 => KB),
          (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
            (if p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 + p.1 3 * p.2 3 = 0
              then (1 : ℕ) else 0)) (h, m) from rfl]
    rw [← Finset.sum_product (s := hBox7 M) (t := Fintype.piFinset (fun _ : Fin 4 => KB))
      (f := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
        (if p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 + p.1 3 * p.2 3 = 0
          then (1 : ℕ) else 0))]
    have hcf := Finset.card_filter
      (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => ∑ i : Fin 4, p.1 i * p.2 i = 0)
      (hBox7 M ×ˢ Fintype.piFinset (fun _ : Fin 4 => KB))
    have h1 : (∑ x ∈ hBox7 M ×ˢ Fintype.piFinset (fun _ : Fin 4 => KB),
        (if x.1 0 * x.2 0 + x.1 1 * x.2 1 + x.1 2 * x.2 2 + x.1 3 * x.2 3 = 0
          then (1 : ℕ) else 0))
        = ∑ x ∈ hBox7 M ×ˢ Fintype.piFinset (fun _ : Fin 4 => KB),
          (if ∑ i : Fin 4, x.1 i * x.2 i = 0 then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      rw [Fin.sum_univ_four]
    rw [h1, ← hcf]
  have hstep3 : (∑ h ∈ hBox7 M, ∑ m ∈ Fintype.piFinset (fun _ : Fin 4 => KB),
        (if h 0 * m 0 + h 1 * m 1 + h 2 * m 2 + h 3 * m 3 = 0 then (1 : ℝ) else 0))
      = (((hBox7 M ×ˢ Fintype.piFinset (fun _ : Fin 4 => KB)).filter
          (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => ∑ i : Fin 4, p.1 i * p.2 i = 0)).card : ℝ) := by
    have h := hstep3nat
    exact_mod_cast h
  rw [hstep3]
  -- 第 4 步（9b）+ 第 5 步（Lemma 7）
  have hA : (((hBox7 M ×ˢ Fintype.piFinset (fun _ : Fin 4 => KB)).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => ∑ i : Fin 4, p.1 i * p.2 i = 0)).card : ℝ)
      ≤ 16 * (hmCount7 M (Kf c d N) : ℝ) := by
    rw [hKB]
    have h := card_sym_shrink M (Kf c d N)
    exact_mod_cast h
  have hB : (hmCount7 M (Kf c d N) : ℝ) ≤ ((5250 * (M * Kf c d N) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hmCount7_le' M (Kf c d N) hMK
  have hfin : (16 * (hmCount7 M (Kf c d N) : ℝ) : ℝ)
      ≤ (16 * (5250 * (M * Kf c d N) ^ 3 : ℕ) : ℝ) := by
    nlinarith
  exact le_trans hA hfin

/-- 归纳步的显式常数 `R_d(c)`（只依赖 `c`，不依赖 `N`/`M`）。 -/
noncomputable def Rd (d : ℕ) (R₀ : ℕ → ℝ) (c : ℕ) : ℝ :=
  let m := 8 ^ (d - 2)
  let Ck : ℝ := ((2 * (4 * 8 ^ (d - 3)) * ((d + 1) * coeffConst c d) : ℕ) : ℝ)
  let Rmax : ℝ := max (R₀ (coeffConst c d)) 1
  2 ^ (4 * (m - 1)) * 8 *
    (2 ^ (4 * m) + 2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)

set_option maxHeartbeats 2000000 in
/-- **加强版归纳步**：`MeanValueBoundS (d−1) → MeanValueBoundS d`（`d ≥ 3`）。 -/
theorem meanValueBoundS_succ {d : ℕ} (hd : 3 ≤ d) (h : MeanValueBoundS (d - 1)) :
    MeanValueBoundS d := by
  obtain ⟨R₀, hR₀pos, hR₀b⟩ := h
  have hMV : MVSBound (d - 1) R₀ := hR₀b
  refine ⟨fun c => Rd d R₀ c, ?hpos, ?hbound⟩
  · -- `R_d(c) > 0`
    intro c
    have h1 : (0 : ℝ) < max (R₀ (coeffConst c d)) 1 :=
      lt_of_lt_of_le (hR₀pos _) (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ ((2 * (4 * 8 ^ (d - 3)) * ((d + 1) * coeffConst c d) : ℕ) : ℝ) := by
      positivity
    show (0 : ℝ) < Rd d R₀ c
    simp only [Rd]
    apply mul_pos
    · exact mul_pos (by positivity) (by norm_num)
    · apply add_pos_of_pos_of_nonneg (by positivity)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (le_of_lt h1) 4)) (by norm_num)) (by norm_num)) (pow_nonneg h2 3)
  · -- 主不等式
    intro c N M hN hM1 hMN a had ha
    have hc : 1 ≤ c := one_le_c had ha
    have hMK : M ≤ Kf c d N := le_Kf hd hc hN hMN
    set m : ℕ := 8 ^ (d - 2) with hm
    set Ck : ℝ := ((2 * (4 * 8 ^ (d - 3)) * ((d + 1) * coeffConst c d) : ℕ) : ℝ) with hCk
    set Rmax : ℝ := max (R₀ (coeffConst c d)) 1 with hRmax
    have hRmax0 : 0 < Rmax := by
      rw [hRmax]; exact lt_of_lt_of_le (hR₀pos _) (le_max_left _ _)
    have hmax0 : (0 : ℝ) ≤ max (R₀ (coeffConst c d)) 1 := by
      rw [← hRmax]; exact le_of_lt hRmax0
    have hCk0 : 0 ≤ Ck := by rw [hCk]; positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hMN' : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ (by norm_num)
    -- `Kf = Ck · N^{d−1}`
    have hKf : ((Kf c d N : ℕ) : ℝ) = Ck * (N : ℝ) ^ (d - 1) := by
      rw [hCk]; simp only [Kf]; push_cast; ring
    -- 指数恒等式
    have hmge : d - 1 ≤ m := by
      have h1 : d - 1 < 2 ^ (d - 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (d - 1) ≤ 8 ^ (d - 2) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hm]; omega
    have hexp1 : 4 * (m - 1) + 4 * (m - (d - 1)) + 3 * d = 8 * m - d := by omega
    have h4md : 4 * m ≤ 8 * m - d := by omega
    -- 计数界（9c）
    have hcount := count_le hd c N M hN hM1 hMN a had ha
    have hcount' : (∑ h1 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ h2 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ h3 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ h4 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
        ∑ Q1 ∈ QSet (fun n => polyEval a d n) M h1 (4 * 8 ^ (d - 3)),
        ∑ Q2 ∈ QSet (fun n => polyEval a d n) M h2 (4 * 8 ^ (d - 3)),
        ∑ Q3 ∈ QSet (fun n => polyEval a d n) M h3 (4 * 8 ^ (d - 3)),
        ∑ Q4 ∈ QSet (fun n => polyEval a d n) M h4 (4 * 8 ^ (d - 3)),
          (if Q1 + Q2 + Q3 + Q4 = 0 then (1 : ℝ) else 0))
        ≤ (16 * (5250 * (M * Kf c d N) ^ 3 : ℕ) : ℝ) := by
      simpa only [QSf] using hcount
    have hfour := four_sum_le_count hd (R₀ := R₀) hMV c N M hN hM1 hMN a had ha
    -- `Count ≤ 16·5250·Ck³·N^{3d}`
    have hCnt : (16 * (5250 * (M * Kf c d N) ^ 3 : ℕ) : ℝ)
        ≤ 16 * 5250 * Ck ^ 3 * (N : ℝ) ^ (3 * d) := by
      have hM3 : (M : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hMN' 3
      have hKf3 : ((Kf c d N : ℕ) : ℝ) ^ 3 = Ck ^ 3 * (N : ℝ) ^ (3 * (d - 1)) := by
        rw [hKf, mul_pow, ← pow_mul, Nat.mul_comm]
      have hKeq : (3 : ℕ) * (d - 1) + 3 = 3 * d := by omega
      have hcast : ((5250 * (M * Kf c d N) ^ 3 : ℕ) : ℝ)
          = 5250 * ((M : ℝ) ^ 3 * ((Kf c d N : ℕ) : ℝ) ^ 3) := by push_cast; ring
      have hNexp : (N : ℝ) ^ (3 * (d - 1)) * (N : ℝ) ^ 3 = (N : ℝ) ^ (3 * d) := by
        rw [← pow_add, hKeq]
      have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ (3 * (d - 1)) := by positivity
      have hCk30 : (0 : ℝ) ≤ Ck ^ 3 := pow_nonneg hCk0 3
      have hprod : (M : ℝ) ^ 3 * (N : ℝ) ^ (3 * (d - 1))
          ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ (3 * (d - 1)) :=
        mul_le_mul_of_nonneg_right hM3 hN3
      rw [hcast, hKf3]
      have heq1 : 16 * (5250 * ((M : ℝ) ^ 3 * (Ck ^ 3 * (N : ℝ) ^ (3 * (d - 1)))))
          = 16 * 5250 * Ck ^ 3 * ((M : ℝ) ^ 3 * (N : ℝ) ^ (3 * (d - 1))) := by ring
      have heq2 : 16 * 5250 * Ck ^ 3 * (N : ℝ) ^ (3 * d)
          = 16 * 5250 * Ck ^ 3 * ((N : ℝ) ^ 3 * (N : ℝ) ^ (3 * (d - 1))) := by
        rw [show (N : ℝ) ^ (3 * d) = (N : ℝ) ^ (3 + 3 * (d - 1)) by congr 1; omega,
          pow_add]
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hprod (by nlinarith [hCk30])
    -- `∫ SigTerm^4` 的界
    have hint4 : (∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4)
        ≤ Rmax ^ 4 * (N : ℝ) ^ (4 * (m - (d - 1)))
          * (16 * 5250 * Ck ^ 3 * (N : ℝ) ^ (3 * d)) := by
      refine le_trans hfour ?_
      have hR4 : (0 : ℝ) ≤ (max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (m - (d - 1))) ^ 4 :=
        pow_nonneg (mul_nonneg hmax0 (by positivity)) 4
      refine le_trans (mul_le_mul_of_nonneg_left hcount' hR4) ?_
      have h1 : (max (R₀ (coeffConst c d)) 1 * (N : ℝ) ^ (m - (d - 1))) ^ 4
          = Rmax ^ 4 * (N : ℝ) ^ (4 * (m - (d - 1))) := by
        rw [← hRmax, mul_pow, ← pow_mul, Nat.mul_comm]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hCnt
        (mul_nonneg (pow_nonneg (le_of_lt hRmax0) 4) (by positivity))
    -- 合并到 `N^{8m−d}`
    have hNfin : (N : ℝ) ^ (4 * (m - 1)) * (N : ℝ) ^ (4 * (m - (d - 1)))
          * (N : ℝ) ^ (3 * d) = (N : ℝ) ^ (8 * m - d) := by
      rw [← pow_add, ← pow_add, hexp1]
    have hfit : ((M : ℝ) + 1) ^ (4 * m)
          + (2 * (M : ℝ)) ^ (4 * (m - 1)) * (∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4)
        ≤ (2 ^ (4 * m) + 2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)
          * (N : ℝ) ^ (8 * m - d) := by
      have hM1 : (M : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
      have hP1 : ((M : ℝ) + 1) ^ (4 * m) ≤ 2 ^ (4 * m) * (N : ℝ) ^ (8 * m - d) := by
        calc ((M : ℝ) + 1) ^ (4 * m) ≤ (2 * (N : ℝ)) ^ (4 * m) :=
              pow_le_pow_left₀ (by positivity) hM1 _
          _ = 2 ^ (4 * m) * (N : ℝ) ^ (4 * m) := by rw [mul_pow]
          _ ≤ 2 ^ (4 * m) * (N : ℝ) ^ (8 * m - d) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 h4md) (by positivity)
      have hP2 : (2 * (M : ℝ)) ^ (4 * (m - 1))
            * (∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4)
          ≤ (2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3) * (N : ℝ) ^ (8 * m - d) := by
        have hp : (2 * (M : ℝ)) ^ (4 * (m - 1))
            ≤ 2 ^ (4 * (m - 1)) * (N : ℝ) ^ (4 * (m - 1)) := by
          have h : 2 * (M : ℝ) ≤ 2 * (N : ℝ) := by linarith
          calc (2 * (M : ℝ)) ^ (4 * (m - 1)) ≤ (2 * (N : ℝ)) ^ (4 * (m - 1)) :=
                pow_le_pow_left₀ (by positivity) h _
            _ = 2 ^ (4 * (m - 1)) * (N : ℝ) ^ (4 * (m - 1)) := by rw [mul_pow]
        have hint0 : (0 : ℝ) ≤ ∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4 :=
          intervalIntegral.integral_nonneg (by norm_num) (fun x _ => by positivity)
        calc (2 * (M : ℝ)) ^ (4 * (m - 1))
              * (∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4)
            ≤ (2 ^ (4 * (m - 1)) * (N : ℝ) ^ (4 * (m - 1)))
              * (Rmax ^ 4 * (N : ℝ) ^ (4 * (m - (d - 1)))
                * (16 * 5250 * Ck ^ 3 * (N : ℝ) ^ (3 * d))) :=
                mul_le_mul hp hint4 hint0 (by positivity)
          _ = (2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)
                * ((N : ℝ) ^ (4 * (m - 1)) * (N : ℝ) ^ (4 * (m - (d - 1)))
                  * (N : ℝ) ^ (3 * d)) := by ring
          _ = (2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)
                * (N : ℝ) ^ (8 * m - d) := by rw [hNfin]
      have hexpand : (2 ^ (4 * m) + 2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)
            * (N : ℝ) ^ (8 * m - d)
          = 2 ^ (4 * m) * (N : ℝ) ^ (8 * m - d)
            + (2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)
              * (N : ℝ) ^ (8 * m - d) := by ring
      rw [hexpand]
      linarith
    -- 组装
    have hmain : (∫ α in (0 : ℝ)..1, ‖expSum (fun n => polyEval a d n) M α‖ ^ (8 ^ (d - 1)))
        ≤ 2 ^ (4 * (m - 1)) * 8 *
            ((2 ^ (4 * m) + 2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)
              * (N : ℝ) ^ (8 * m - d)) := by
      refine le_trans (integral_bound hd a hM1) ?_
      have hbase : ((M : ℝ) + 1) ^ (4 * 8 ^ (d - 2))
            + (2 * (M : ℝ)) ^ (4 * (8 ^ (d - 2) - 1))
              * (∫ α in (0 : ℝ)..1, (SigTerm a d M α) ^ 4)
          ≤ (2 ^ (4 * m) + 2 ^ (4 * (m - 1)) * Rmax ^ 4 * 16 * 5250 * Ck ^ 3)
            * (N : ℝ) ^ (8 * m - d) := by
        rw [← hm]
        exact hfit
      exact mul_le_mul_of_nonneg_left hbase (by positivity)
    refine le_trans hmain (le_of_eq ?_)
    have h8 : 8 ^ (d - 1) = 8 * m := by
      rw [hm, show d - 1 = (d - 2) + 1 by omega, pow_succ]
      ring
    rw [h8]
    simp only [Rd]
    rw [hm]
    ring

/-- 加强版蕴含原版（取 `M = N`）。 -/
theorem MeanValueBound.of_S {d : ℕ} (h : MeanValueBoundS d) : MeanValueBound d := by
  obtain ⟨R, hR, hb⟩ := h
  exact ⟨R, hR, fun c N hN a had ha => hb c N N hN hN le_rfl a had ha⟩

/-- **对一切 `d ≥ 2`，`P(d)` 成立**（基例 `P(2)` + 归纳步）。 -/
theorem meanValueBoundS_all (d : ℕ) (hd : 2 ≤ d) : MeanValueBoundS d := by
  induction d, hd using Nat.le_induction with
  | base => exact meanValueBoundS_two
  | succ m hm ih =>
      exact meanValueBoundS_succ (d := m + 1) (by omega) (by simpa using ih)

/-- **Jameson Theorem 1**（一般 `k`，均值估计）：对一切 `d ≥ 2`。 -/
theorem meanValueBound_all (d : ℕ) (hd : 2 ≤ d) : MeanValueBound d :=
  MeanValueBound.of_S (meanValueBoundS_all d hd)

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringDensity.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringDensity
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Density bounds and the finite additive basis of a positive-density set. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringDensity.lean#L1-L198
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringSchnirelmann.lean#L1-L435
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

set_option linter.unusedVariables false

/-!
# Shnirelman 密度：Schnirelmann 不等式

本文件证明 **Schnirelmann 不等式**

```text
δ(A + B) ≥ δ(A) + δ(B) − δ(A)δ(B)        （0 ∈ A ∩ B）
```

从而（迭代）`δ(hA) ≥ 1 − (1 − δ(A))^h`。结合 Mathlib 中密度之和至少为 1 时的和集覆盖定理，可知正密度集合是有限阶加法基。

## 证明思路

固定 `n`。把 `[1,n]` 按 `A` 的元素分段：`A ∩ [1,n]` 的点本身都在 `A+B` 里；
其余的点按「前一个 `A` 元素」`p = prevA z` 分组，第 `p` 组有 `d = z - p ∈ [1, g_p]`
其中 `g_p = gapLen A n p` 是从 `p` 出发、在 `[1,n]` 内的空隙长度。组内偏移 `d`
从 `1` 连续取到 `g_p`，所以至少有 `β·g_p` 个 `d` 落在 `B` 里，对应到 `A+B` 的点。
于是

```text
|A+B ∩ [1,n]| ≥ |A ∩ [1,n]| + β·Σ_p g_p = a + β(n − a) ≥ (α + β − αβ) n.
```
-/

open Finset
open scoped Pointwise

namespace Waring

/- Representation predicates from WaringStatement.lean and WaringBound.lean at the same
   revision, consolidated here. No change to their definitions.
   Copyright (c) 2026 The Waring formalization authors. All rights reserved.
   Released under Apache 2.0 license as described below.
   Authors: The Waring formalization authors -/

/-- `n` is a sum of `s` nonnegative `k`-th powers. -/
def IsSumOfKthPowers (k n s : ℕ) : Prop :=
  ∃ f : Fin s → ℕ, n = ∑ i, (f i) ^ k

/-- The full Waring theorem, with an explicit bound `g` depending on `k`. -/
def WaringTheorem : Prop :=
  ∀ k : ℕ, 0 < k → ∃ g : ℕ, ∀ n : ℕ, ∃ s ≤ g, IsSumOfKthPowers k n s

/-- `g` is a Waring bound for exponent `k`: every natural number is a sum of at
most `g` nonnegative `k`-th powers. -/
def IsWaringBound (k g : ℕ) : Prop :=
  ∀ n : ℕ, ∃ s ≤ g, IsSumOfKthPowers k n s

/-- The number of elements of `A` in `[1, n]`. -/
noncomputable def densityCount (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun m => m ∈ A)).card

/-- `A` has Schnirelmann density at least `δ`: every initial segment `[1,n]`
contains at least `δ n` elements of `A`. -/
def HasDensity (A : Set ℕ) (δ : ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → δ * (n : ℚ) ≤ (densityCount A n : ℚ)

private theorem HasDensity.schnirelmannDensity_ge {A : Set ℕ} {δ : ℚ}
    (h : HasDensity A δ) :
    letI := Classical.decPred (· ∈ A)
    (δ : ℝ) ≤ schnirelmannDensity A := by
  classical
  apply le_schnirelmannDensity_iff.mpr
  intro n hn
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  have hcount := h n (Nat.succ_le_of_lt hn)
  have hinterval : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hinterval]
  unfold densityCount at hcount
  exact_mod_cast hcount

private theorem HasDensity.le_one {A : Set ℕ} {δ : ℚ} (h : HasDensity A δ) : δ ≤ 1 := by
  classical
  have hle : (δ : ℝ) ≤ 1 := h.schnirelmannDensity_ge.trans schnirelmannDensity_le_one
  exact_mod_cast hle

/-- 两集合的和集。 -/
def sumset (A B : Set ℕ) : Set ℕ :=
  {z | ∃ a ∈ A, ∃ b ∈ B, a + b = z}

theorem mem_sumset {A B : Set ℕ} {z : ℕ} :
    z ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := Iff.rfl

/-! ## 前一个 `A` 元素 -/

/-- 不超过 `z-1` 的最大 `A` 中元素（`0 ∈ A` 且 `z ≥ 1` 时存在）。 -/
noncomputable def prevA (A : Set ℕ) (z : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun a => a ∈ A) (z - 1)

theorem prevA_mem {A : Set ℕ} (hA0 : 0 ∈ A) {z : ℕ} (hz : 1 ≤ z) : prevA A z ∈ A := by
  classical
  unfold prevA
  exact Nat.findGreatest_spec (by omega : (0 : ℕ) ≤ z - 1) hA0

theorem prevA_le (A : Set ℕ) (z : ℕ) : prevA A z ≤ z - 1 := by
  classical
  unfold prevA
  exact Nat.findGreatest_le (z - 1)

theorem le_prevA {A : Set ℕ} {z a : ℕ} (ha : a ∈ A) (haz : a ≤ z - 1) : a ≤ prevA A z := by
  classical
  unfold prevA
  exact Nat.le_findGreatest haz ha

/-- 若 `p ∈ A` 且 `p` 与 `z` 之间没有 `A` 的元素，则 `p = prevA z`。 -/
theorem prevA_eq {A : Set ℕ} (hA0 : 0 ∈ A) {z p : ℕ} (hz : 1 ≤ z) (hp : p ∈ A) (hpz : p ≤ z - 1)
    (hnone : ∀ e, p < e → e < z → e ∉ A) : prevA A z = p := by
  classical
  have h1 : p ≤ prevA A z := le_prevA hp hpz
  have h2 : prevA A z ≤ z - 1 := prevA_le A z
  have h3 : prevA A z ∈ A := prevA_mem hA0 hz
  by_contra hne
  have hlt : p < prevA A z := by omega
  exact hnone (prevA A z) hlt (by omega) h3

/-! ## 空隙长度 -/

/-- 从 `p` 出发、在 `[1,n]` 内的空隙长度：最大的 `d`，使 `p+d ≤ n`、`p+d ∉ A`，
并且 `p` 与 `p+d` 之间没有 `A` 的元素。 -/
noncomputable def gapLen (A : Set ℕ) (n p : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun d => 1 ≤ d ∧ p + d ≤ n ∧ p + d ∉ A ∧ ∀ e, p < e → e < p + d → e ∉ A) (n - p)

theorem gapLen_spec {A : Set ℕ} {n p : ℕ} (h : 1 ≤ gapLen A n p) :
    p + gapLen A n p ≤ n ∧ p + gapLen A n p ∉ A ∧
      ∀ e, p < e → e < p + gapLen A n p → e ∉ A := by
  classical
  have hpos : 0 < Nat.findGreatest
      (fun d => 1 ≤ d ∧ p + d ≤ n ∧ p + d ∉ A ∧ ∀ e, p < e → e < p + d → e ∉ A) (n - p) := by
    have h' : 0 < gapLen A n p := h
    simpa [gapLen] using h'
  obtain ⟨m, hm0, hmb, hmP⟩ := (Nat.findGreatest_pos (k := n - p)).mp hpos
  have hG := Nat.findGreatest_spec (P := fun d =>
      1 ≤ d ∧ p + d ≤ n ∧ p + d ∉ A ∧ ∀ e, p < e → e < p + d → e ∉ A) hmb hmP
  exact ⟨hG.2.1, hG.2.2.1, hG.2.2.2⟩

/-- 小于等于空隙长度的每个 `d` 都满足空隙性质。 -/
theorem gapLen_prop {A : Set ℕ} {n p d : ℕ} (hd1 : 1 ≤ d) (hdG : d ≤ gapLen A n p) :
    p + d ≤ n ∧ p + d ∉ A ∧ ∀ e, p < e → e < p + d → e ∉ A := by
  classical
  set G := gapLen A n p with hG
  have hG1 : 1 ≤ G := le_trans hd1 hdG
  have hPG : p + G ≤ n ∧ p + G ∉ A ∧ ∀ e, p < e → e < p + G → e ∉ A := gapLen_spec hG1
  -- 向下封闭一步
  have hstep : ∀ d', 2 ≤ d' → d' ≤ G → p + d' ∉ A →
      (∀ e, p < e → e < p + d' → e ∉ A) →
      p + (d' - 1) ∉ A ∧ ∀ e, p < e → e < p + (d' - 1) → e ∉ A := by
    intro d' hd' _ hnot hno
    refine ⟨?_, ?_⟩
    · by_contra hmem
      exact hno (p + (d' - 1)) (by omega) (by omega) hmem
    · intro e he1 he2
      exact hno e he1 (by omega)
  -- 从 `G` 向下归纳
  have key : ∀ k, k ≤ G - 1 →
      p + (G - k) ∉ A ∧ ∀ e, p < e → e < p + (G - k) → e ∉ A := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using ⟨hPG.2.1, hPG.2.2⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ G - 1 := by omega
      obtain ⟨hnot, hno⟩ := ih hk'
      have h2 : 2 ≤ G - k := by omega
      have hle : G - k ≤ G := by omega
      have := hstep (G - k) h2 hle hnot hno
      have heq : G - (k + 1) = G - k - 1 := by omega
      rwa [heq]
  have hk : G - d ≤ G - 1 := by omega
  obtain ⟨hnot, hno⟩ := key (G - d) hk
  have heq : G - (G - d) = d := by omega
  rw [heq] at hnot hno
  exact ⟨by omega, hnot, hno⟩

/-! ## 单射性 -/

/-- 不同的 `(p, d)` 给出不同的和。 -/
theorem pair_inj {A : Set ℕ} {n p d p' d' : ℕ} (hp : p ∈ A) (hd1 : 1 ≤ d)
    (hdG : d ≤ gapLen A n p) (hp' : p' ∈ A) (hd1' : 1 ≤ d')
    (hdG' : d' ≤ gapLen A n p') (h : p + d = p' + d') : p = p' ∧ d = d' := by
  classical
  have hpd : p + d ∉ A := (gapLen_prop hd1 hdG).2.1
  have hp'd' : p' + d' ∉ A := (gapLen_prop hd1' hdG').2.1
  have hno : ∀ e, p < e → e < p + d → e ∉ A := (gapLen_prop hd1 hdG).2.2
  have hno' : ∀ e, p' < e → e < p' + d' → e ∉ A := (gapLen_prop hd1' hdG').2.2
  rcases lt_trichotomy p p' with hlt | heq | hgt
  · -- p' = p + (d - d')，落在 (p, p+d) 内，与空隙矛盾
    have hd'd : d' < d := by omega
    have hp'eq : p' = p + (d - d') := by omega
    exact absurd (hp'eq ▸ hp') (hno (p + (d - d')) (by omega) (by omega))
  · subst heq
    exact ⟨rfl, by omega⟩
  · have hdd' : d < d' := by omega
    have hpeq : p = p' + (d' - d) := by omega
    exact absurd (hpeq ▸ hp) (hno' (p' + (d' - d)) (by omega) (by omega))

/-! ## Schnirelmann 不等式 -/

theorem add_density {A B : Set ℕ} {α β : ℚ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B) (hβ0 : 0 ≤ β)
    (hA : HasDensity A α) (hB : HasDensity B β) :
    HasDensity (sumset A B) (α + β - α * β) := by
  classical
  intro n hn
  -- 计数集合
  set p1 : Finset ℕ := (Finset.Icc 1 n).filter (fun z => z ∈ A) with hp1
  set p2 : Finset ℕ := (Finset.Icc 1 n).filter (fun z => z ∉ A ∧ (z - prevA A z) ∈ B) with hp2
  set gap : Finset ℕ := (Finset.Icc 1 n).filter (fun z => z ∉ A) with hgap
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hp1card : p1.card = densityCount A n := by
    rw [hp1]
    simp [densityCount]
  have hgapcard : gap.card = n - p1.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (p := fun z => z ∈ A)
    rw [← hp1, ← hgap, hcard] at h
    omega
  -- 两部分都落在和集里
  have hsub1 : p1 ⊆ (Finset.Icc 1 n).filter (fun z => z ∈ sumset A B) := by
    intro z hz
    rw [hp1, Finset.mem_filter, Finset.mem_Icc] at hz
    obtain ⟨⟨hz1, hzn⟩, hzA⟩ := hz
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hz1, hzn⟩, mem_sumset.mpr ⟨z, hzA, 0, hB0, by simp⟩⟩
  have hsub2 : p2 ⊆ (Finset.Icc 1 n).filter (fun z => z ∈ sumset A B) := by
    intro z hz
    rw [hp2, Finset.mem_filter, Finset.mem_Icc] at hz
    obtain ⟨⟨hz1, hzn⟩, hzA, hzB⟩ := hz
    have hpA : prevA A z ∈ A := prevA_mem hA0 hz1
    have hpz : prevA A z ≤ z - 1 := prevA_le A z
    have hzeq : prevA A z + (z - prevA A z) = z := by omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hz1, hzn⟩, mem_sumset.mpr ⟨prevA A z, hpA, z - prevA A z, hzB, hzeq⟩⟩
  have hdisj : Disjoint p1 p2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [hp1, Finset.mem_filter] at hz1
    rw [hp2, Finset.mem_filter] at hz2
    exact hz2.2.1 hz1.2
  have hmain : p1.card + p2.card ≤ densityCount (sumset A B) n := by
    have hd : densityCount (sumset A B) n
        = ((Finset.Icc 1 n).filter (fun z => z ∈ sumset A B)).card := by
      simp [densityCount]
    rw [hd, ← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_union] at hz
    rcases hz with h | h
    · exact hsub1 h
    · exact hsub2 h
  -- `p2` 由 `Σ_p |B ∩ [1, gapLen p]|` 从下方控制
  set T : Finset (Σ _ : ℕ, ℕ) :=
    ((Finset.Icc 0 n).filter (fun p => p ∈ A)).sigma
      (fun p => (Finset.Icc 1 (gapLen A n p)).filter (fun d => d ∈ B)) with hT
  have hT_le : T.card ≤ p2.card := by
    refine Finset.card_le_card_of_injOn (fun x : (Σ _ : ℕ, ℕ) => x.1 + x.2) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, hT, Finset.mem_sigma] at hx
      obtain ⟨hxp, hxd⟩ := hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hxp
      obtain ⟨⟨hx0, hxn⟩, hxA⟩ := hxp
      rw [Finset.mem_filter, Finset.mem_Icc] at hxd
      obtain ⟨⟨hxd1, hxdn⟩, hxB⟩ := hxd
      obtain ⟨hle, hnotA, hnoA⟩ := gapLen_prop hxd1 hxdn
      have hz1 : 1 ≤ x.1 + x.2 := le_trans hxd1 (Nat.le_add_left x.2 x.1)
      rw [Finset.mem_coe, hp2, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hz1, hle⟩, hnotA, ?_⟩
      have hprev : prevA A (x.1 + x.2) = x.1 := by
        refine prevA_eq hA0 hz1 hxA (by omega) ?_
        intro e he1 he2
        exact hnoA e he1 he2
      rw [hprev]
      rw [Nat.add_sub_cancel_left x.1 x.2]
      exact hxB
    · intro x hx y hy hxy
      rw [Finset.mem_coe, hT, Finset.mem_sigma] at hx hy
      obtain ⟨hxp, hxd⟩ := hx
      obtain ⟨hyp, hyd⟩ := hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hxp hyp
      rw [Finset.mem_filter, Finset.mem_Icc] at hxd hyd
      have hinj := pair_inj hxp.2 hxd.1.1 hxd.1.2 hyp.2 hyd.1.1 hyd.1.2 hxy
      obtain ⟨p, d⟩ := x
      obtain ⟨p', d'⟩ := y
      simp only at hinj hxy ⊢
      rw [hinj.1, hinj.2]
  -- `Σ_p gapLen p ≥ n - p1.card`：空隙点与 `(p,d)` 单射
  set T' : Finset (Σ _ : ℕ, ℕ) :=
    ((Finset.Icc 0 n).filter (fun p => p ∈ A)).sigma
      (fun p => Finset.Icc 1 (gapLen A n p)) with hT'
  have hT'_le : T'.card ≤ gap.card := by
    refine Finset.card_le_card_of_injOn (fun x : (Σ _ : ℕ, ℕ) => x.1 + x.2) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, hT', Finset.mem_sigma] at hx
      obtain ⟨hxp, hxd⟩ := hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hxp
      obtain ⟨⟨hx0, hxn⟩, hxA⟩ := hxp
      rw [Finset.mem_Icc] at hxd
      obtain ⟨hxd1, hxdn⟩ := hxd
      obtain ⟨hle, hnotA, -⟩ := gapLen_prop hxd1 hxdn
      have hz1 : 1 ≤ x.1 + x.2 := le_trans hxd1 (Nat.le_add_left x.2 x.1)
      rw [Finset.mem_coe, hgap, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hz1, hle⟩, hnotA⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, hT', Finset.mem_sigma] at hx hy
      obtain ⟨hxp, hxd⟩ := hx
      obtain ⟨hyp, hyd⟩ := hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hxp hyp
      rw [Finset.mem_Icc] at hxd hyd
      have hinj := pair_inj hxp.2 hxd.1 hxd.2 hyp.2 hyd.1 hyd.2 hxy
      obtain ⟨p, d⟩ := x
      obtain ⟨p', d'⟩ := y
      simp only at hinj hxy ⊢
      rw [hinj.1, hinj.2]
  have hT'_card : T'.card = ∑ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A), gapLen A n p := by
    rw [hT', Finset.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Nat.card_Icc]
    omega
  -- 反向单射：每个空隙点给出一个 `(p, d)`
  have hgap_le : gap.card ≤ T'.card := by
    refine Finset.card_le_card_of_injOn
      (fun z => (⟨prevA A z, z - prevA A z⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, hgap, Finset.mem_filter, Finset.mem_Icc] at hz
      obtain ⟨⟨hz1, hzn⟩, hzA⟩ := hz
      have hpA : prevA A z ∈ A := prevA_mem hA0 hz1
      have hpz : prevA A z ≤ z - 1 := prevA_le A z
      have hpz' : prevA A z ≤ z := by omega
      have hzeq : prevA A z + (z - prevA A z) = z := Nat.add_sub_of_le hpz'
      have hd1 : 1 ≤ z - prevA A z := by omega
      have hP : 1 ≤ z - prevA A z ∧ prevA A z + (z - prevA A z) ≤ n ∧
          prevA A z + (z - prevA A z) ∉ A ∧
          ∀ e, prevA A z < e → e < prevA A z + (z - prevA A z) → e ∉ A := by
        refine ⟨hd1, ?_, ?_, ?_⟩
        · rw [hzeq]; exact hzn
        · rw [hzeq]; exact hzA
        · intro e he1 he2 heA
          have hez : e < z := by rw [← hzeq]; exact he2
          have hle := le_prevA heA (z := z) (by omega)
          omega
      have hdG : z - prevA A z ≤ gapLen A n (prevA A z) :=
        Nat.le_findGreatest (Nat.sub_le_sub_right hzn (prevA A z)) hP
      rw [Finset.mem_coe, hT', Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Icc]
      exact ⟨⟨⟨Nat.zero_le _, le_trans hpz' hzn⟩, hpA⟩, hd1, hdG⟩
    · intro z hz z' hz' heq
      simp only [Sigma.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have h2' : z - prevA A z = z' - prevA A z' := eq_of_heq h2
      have hzp : prevA A z ≤ z := by
        have := prevA_le A z
        omega
      have hzp' : prevA A z' ≤ z' := by
        have := prevA_le A z'
        omega
      calc z = prevA A z + (z - prevA A z) := (Nat.add_sub_of_le hzp).symm
        _ = prevA A z' + (z' - prevA A z') := by rw [h2', h1]
        _ = z' := Nat.add_sub_of_le hzp'
  have hT'_eq : T'.card = gap.card := le_antisymm hT'_le hgap_le
  -- ℚ 上的两条界
  have hsum_bound : β * (∑ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A), (gapLen A n p : ℚ))
      ≤ (p2.card : ℚ) := by
    have h : (T.card : ℚ) ≤ (p2.card : ℚ) := by exact_mod_cast hT_le
    rw [hT, Finset.card_sigma] at h
    rw [Nat.cast_sum] at h
    -- 逐项用密度
    have hterm : ∀ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A),
        β * (gapLen A n p : ℚ)
          ≤ (((Finset.Icc 1 (gapLen A n p)).filter (fun d => d ∈ B)).card : ℚ) := by
      intro p _
      rcases Nat.eq_zero_or_pos (gapLen A n p) with h0 | hpos
      · simp [h0]
      · exact hB (gapLen A n p) hpos
    calc β * (∑ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A), (gapLen A n p : ℚ))
        = ∑ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A), β * (gapLen A n p : ℚ) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A),
            (((Finset.Icc 1 (gapLen A n p)).filter (fun d => d ∈ B)).card : ℚ) :=
          Finset.sum_le_sum hterm
      _ ≤ (p2.card : ℚ) := h
  have hgap_bound : (n : ℚ) - (p1.card : ℚ)
      ≤ ∑ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A), (gapLen A n p : ℚ) := by
    rw [← Nat.cast_sum]
    have hsumcast : ((∑ p ∈ (Finset.Icc 0 n).filter (fun p => p ∈ A), gapLen A n p : ℕ) : ℚ)
        = (gap.card : ℚ) := by
      exact_mod_cast (hT'_card.symm.trans hT'_eq)
    have hle : p1.card ≤ n := by
      have hsub := Finset.card_le_card (Finset.filter_subset (fun z => z ∈ A) (Finset.Icc 1 n))
      rw [← hp1] at hsub
      rw [hcard] at hsub
      exact hsub
    have hgapq : (gap.card : ℚ) = (n : ℚ) - (p1.card : ℚ) := by
      rw [hgapcard, Nat.cast_sub hle]
    rw [hsumcast, hgapq]
  -- 主不等式
  have hα : α * (n : ℚ) ≤ (p1.card : ℚ) := by
    have h := hA n hn
    rwa [← hp1card] at h
  have hβle : β ≤ 1 := hB.le_one
  have hfin : (α + β - α * β) * (n : ℚ) ≤ (p1.card : ℚ) + (p2.card : ℚ) := by
    nlinarith [hα, hβ0, hβle, hsum_bound, hgap_bound]
  have hmainq : ((p1.card : ℚ) + (p2.card : ℚ)) ≤ (densityCount (sumset A B) n : ℚ) := by
    exact_mod_cast hmain
  linarith

/-! ## 迭代：`δ(hA) ≥ 1 − (1 − δ(A))^h` -/

/-- `k` 重和集。 -/
def sumsetPow (A : Set ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | (k + 1) => sumset (sumsetPow A k) A

theorem zero_mem_sumsetPow {A : Set ℕ} (hA0 : 0 ∈ A) : ∀ k : ℕ, 0 ∈ sumsetPow A k
  | 0 => rfl
  | (k + 1) => mem_sumset.mpr ⟨0, zero_mem_sumsetPow hA0 k, 0, hA0, by simp⟩

/-- 叠加 `k` 次后密度至少是 `1 - (1 - δ(A))^k`。 -/
theorem density_pow {A : Set ℕ} {α : ℚ} (hA0 : 0 ∈ A) (hα0 : 0 ≤ α) (hA : HasDensity A α) :
    ∀ k : ℕ, HasDensity (sumsetPow A k) (1 - (1 - α) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro n _
    have h0 : (1 - (1 - α) ^ 0) = 0 := by simp
    rw [h0]
    simp
  | succ m ih =>
    have hmem : (0 : ℕ) ∈ sumsetPow A m := zero_mem_sumsetPow hA0 m
    have hres := add_density hmem hA0 hα0 ih hA
    have heq : 1 - (1 - α) ^ m + α - (1 - (1 - α) ^ m) * α = 1 - (1 - α) ^ (m + 1) := by
      ring
    rwa [heq] at hres

/-- **Shnirelman 定理**：正密度集合是有限阶加法基。 -/
theorem schnirelmann {A : Set ℕ} (hA0 : 0 ∈ A) {α : ℚ} (hα0 : 0 < α) (hA : HasDensity A α) :
    ∃ h : ℕ, ∀ n : ℕ, n ∈ sumsetPow A h := by
  have hαle : α ≤ 1 := hA.le_one
  -- 用 `α/2` 避开 `α = 1` 的边界
  set α' : ℚ := α / 2 with hα'def
  have hα'0 : 0 < α' := by rw [hα'def]; linarith
  have hα'lt : α' < 1 := by rw [hα'def]; linarith
  have hα'le : α' ≤ α := by rw [hα'def]; linarith
  have hpos : (0 : ℚ) < 1 - α' := by linarith
  have hA' : HasDensity A α' := by
    intro m hm
    have h := hA m hm
    have hle : α' * (m : ℚ) ≤ α * (m : ℚ) :=
      mul_le_mul_of_nonneg_right hα'le (by positivity)
    linarith
  have hy : 1 < (1 - α')⁻¹ := (one_lt_inv₀ hpos).mpr (by linarith)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (x := (α')⁻¹) (y := (1 - α')⁻¹) hy
  have hk' : (1 - α') ^ k < α' := by
    have hb : (0 : ℚ) < (1 - α') ^ k := pow_pos hpos k
    rw [inv_pow] at hk
    exact (inv_lt_inv₀ hα'0 hb).mp hk
  have hdens : HasDensity (sumsetPow A k) (1 - (1 - α') ^ k) :=
    density_pow hA0 (le_of_lt hα'0) hA' k
  have hσ : 1 - α' < 1 - (1 - α') ^ k := by linarith
  have hmem : (0 : ℕ) ∈ sumsetPow A k := zero_mem_sumsetPow hA0 k
  classical
  have hone : (1 : ℝ) ≤ ((1 - (1 - α') ^ k : ℚ) : ℝ) + (α' : ℝ) := by
    exact_mod_cast (show (1 : ℚ) ≤ (1 - (1 - α') ^ k) + α' by linarith)
  have hcover := add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity hmem hA0
    (hone.trans (add_le_add hdens.schnirelmannDensity_ge hA'.schnirelmannDensity_ge))
  refine ⟨k + 1, fun n => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (show n ∈ sumsetPow A k + A by rw [hcover]; trivial)
  exact mem_sumset.mpr ⟨a, ha, b, hb, hab⟩

end Waring

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Waring-Lean4 Authors

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringLinnik.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringLinnik
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringLinnik
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringLinnik.lean#L1-L100
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

/-!
# 从正密度到 Waring：Linnik 证明的最后一次接线

`WaringDensity.lean` 中的 `Waring.schnirelmann` 证明：含零的正 Schnirelmann 密度集合是有限阶加法基。
这里把它与 `IsSumOfKthPowers` 组合起来，得到

```lean
theorem isWaringBound_of_positive_density {k s : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (hdens : HasDensity {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers k n t} δ) :
    ∃ g : ℕ, IsWaringBound k g
```

即：**若「至多 `s` 个 `k` 次幂之和」的集合有正密度，则 Waring 对 `k` 成立。**
对 `k ≥ 2`，`WaringIndStep2.lean` 中的 `meanValueBound_all` 给出均值估计。
`WaringTheorem2.lean` 中的 `rCount_le_poly` 用该估计在 `s = 8^{k-1}` 时控制表示数，
`positiveDensity_k` 据此得到正密度。`positiveDensity` 汇合 `k = 1` 与 `k ≥ 2` 两种情形，
再由 `waringTheorem_of_positive_density` 得到 `Waring.waringTheorem`。

本文件不含任何分析；它只是把「`h` 重和集」展开成 `h×s` 个 `k` 次幂。
-/

open Finset

namespace Waring

/-- `sumsetPow S h` 的成员可以写成 `h` 个 `S` 中元素之和。 -/
theorem exists_sum_repr {S : Set ℕ} :
    ∀ (h n : ℕ), n ∈ sumsetPow S h → ∃ f : Fin h → ℕ, (∀ i, f i ∈ S) ∧ n = ∑ i, f i
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa [sumsetPow] using hn
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [hn0]⟩
  | h + 1, n, hn => by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sumset.mp hn
    obtain ⟨f, hf, hsum⟩ := exists_sum_repr h a ha
    refine ⟨Fin.snoc f b, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using hf j
      · simpa using hb
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hab, hsum]

/-- 逐项把表示拼起来：`∑ f i` 是 `∑ t i` 个 `k` 次幂之和。 -/
theorem IsSumOfKthPowers.sum_fin {k : ℕ} (h : ℕ) :
    ∀ (f t : Fin h → ℕ), (∀ i, IsSumOfKthPowers k (f i) (t i)) →
      IsSumOfKthPowers k (∑ i, f i) (∑ i, t i) := by
  induction h with
  | zero =>
    intro f t _
    have hf0 : (∑ i : Fin 0, f i) = 0 := by simp
    have ht0 : (∑ i : Fin 0, t i) = 0 := by simp
    rw [hf0, ht0]
    exact ⟨fun i => i.elim0, by simp⟩
  | succ h ih =>
    intro f t H
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    obtain ⟨g, hg⟩ := ih (fun i => f (Fin.castSucc i)) (fun i => t (Fin.castSucc i))
      (fun i => H (Fin.castSucc i))
    obtain ⟨a, ha⟩ := H (Fin.last h)
    refine ⟨Fin.append g a, ?_⟩
    rw [Fin.sum_univ_add, hg, ha]
    simp

/-- **密度 ⟹ Waring。** 若「至多 `s` 个 `k` 次幂之和」全体有正 Shnirelman 密度，
则存在 `g` 使每个自然数都是至多 `g` 个 `k` 次幂之和。 -/
theorem isWaringBound_of_positive_density {k s : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (hdens : HasDensity {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers k n t} δ) :
    ∃ g : ℕ, IsWaringBound k g := by
  classical
  set S : Set ℕ := {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers k n t} with hS
  have hdens' : HasDensity S δ := by rw [hS]; exact hdens
  have h0 : (0 : ℕ) ∈ S := by
    refine ⟨0, Nat.zero_le s, ?_⟩
    exact ⟨fun i => 0, by simp⟩
  obtain ⟨h, hh⟩ := schnirelmann h0 hδ hdens'
  refine ⟨h * s, fun n => ?_⟩
  obtain ⟨f, hf, hsum⟩ := exists_sum_repr h n (hh n)
  have hf' : ∀ i, ∃ t, t ≤ s ∧ IsSumOfKthPowers k (f i) t := fun i => hf i
  choose t ht hrep using hf'
  refine ⟨∑ i : Fin h, t i, ?_, ?_⟩
  · calc (∑ i : Fin h, t i) ≤ ∑ _i : Fin h, s := Finset.sum_le_sum (fun i _ => ht i)
      _ = h * s := by simp
  · rw [hsum]
    exact IsSumOfKthPowers.sum_fin h f t hrep

/-- Linnik 路线的最终接口：若对每个 `k` 都存在正密度的 `k` 次幂和集，
则 Waring 定理成立。 -/
theorem waringTheorem_of_positive_density
    (h : ∀ k : ℕ, 0 < k → ∃ s : ℕ, ∃ δ : ℚ, 0 < δ ∧
      HasDensity {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers k n t} δ) :
    WaringTheorem := by
  intro k hk
  obtain ⟨s, δ, hδ, hdens⟩ := h k hk
  exact isWaringBound_of_positive_density hδ hdens

end Waring
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/Waring/WaringTheorem2.lean =====
section
/- GID: D5/S3/Arith/Additive/Waring/WaringTheorem2
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/Waring/WaringTheorem2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Third-party formalization of the qualitative Hilbert–Waring theorem. -/

/- Source: https://github.com/yunyougu50-create/waring-lean4/blob/cd0735c253f3b640262fcc74a61306cb41e23765/WaringTheorem2.lean#L1-L489
   Modified for this repository. Local imports use their D5 module paths.
   Selected declaration closure and supporting source.
   Full Apache-2.0 license: D5/S3/Arith/Additive/Waring/WaringDensity.lean. -/

/-
Copyright (c) 2026 The Waring formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Waring formalization authors
-/

/-!
# Jameson Theorem 2：密度桥（Linnik 证明的最后一块）

设 `s = 8^{k-1}`、`r_s^{(k,M)}(n) = #{(n₁,…,n_s) : 0 ≤ nᵢ ≤ M, Σ nᵢ^k = n}`。
Jameson Theorem 2 断言

```text
#{n ≤ N : n 是至多 s 个 k 次幂之和} ≫ N.
```

本文件把它形式化，路线是标准的圆法三步：

1. **积分表示**（`rCount_eq_integral`）：
   `r(n) = ∫₀¹ S(α)^s e(-nα) dα`，`S(α) = Σ_{m≤ M} e(α m^k)`；
2. **绝对值 + Theorem 1**（`rCount_le_integral`、`rCount_le_poly`）：
   `r(n) ≤ ∫₀¹ ‖S‖^{s} dα ≤ C·M^{s−k}`；
3. **计数**（`sum_rCount_ge`）：若 `s·M^k ≤ N`，则 `(M+1)^s ≤ Σ_{n≤ N} r(n) + 1`。

由此 `densityCount ≥ (M+1)^s / (2 C M^{s−k}) ≫ N`，密度 `≫ 1`。

最后 `positiveDensity` 与 `waringTheorem_of_positive_density` 给出**完整的 Waring 定理**。
-/

open Finset intervalIntegral

namespace Waring

/-! ## 1. 表示数与指数和 -/

/-- `[0,M]` 中 `s` 个 `k` 次幂之和等于 `n` 的表示数。 -/
noncomputable def rCount (k s M n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin s → Fin (M + 1))).filter
    (fun f => ∑ i, (f i).val ^ k = n)).card

/-- 圆法中的指数和 `S(α) = Σ_{m ≤ M} e(α m^k)`。 -/
noncomputable def powSum (k M : ℕ) (α : ℝ) : ℂ :=
  ∑ m : Fin (M + 1), e (((m : ℕ) : ℝ) ^ k * α)

/-! ## 2. `S(α)^s` 的单层展开 -/

/-- `(S(α))^s` 展开成 `Fin s → Fin (M+1)` 上的单层和（`Fintype.sum_pow`）。 -/
theorem powSum_pow (k s M : ℕ) (α : ℝ) :
    powSum k M α ^ s
      = ∑ p : Fin s → Fin (M + 1), e (((∑ i, (p i).val ^ k : ℕ) : ℝ) * α) := by
  unfold powSum
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← e_sum_mul (Fin s) (fun i => ((p i).val : ℝ) ^ k) α]
  congr 1
  push_cast
  ring

/-! ## 3. 积分表示（正交性） -/

/-- **正交性积分表示**：`r(n) = ∫₀¹ S(α)^s e(-nα) dα`。 -/
theorem rCount_eq_integral (k s M n : ℕ) :
    (rCount k s M n : ℂ)
      = ∫ α in (0 : ℝ)..1, powSum k M α ^ s * e (-((n : ℝ) * α)) := by
  classical
  have hpt : ∀ α : ℝ, powSum k M α ^ s * e (-((n : ℝ) * α))
      = ∑ p : Fin s → Fin (M + 1),
          e ((((∑ i, ((p i).val : ℤ) ^ k) - (n : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [powSum_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← e_add]
    congr 1
    push_cast
    ring
  simp only [hpt]
  have hstep : ∀ p : Fin s → Fin (M + 1),
      (∫ α in (0 : ℝ)..1, e ((((∑ i, ((p i).val : ℤ) ^ k) - (n : ℤ) : ℤ) : ℝ) * α))
        = if (∑ i, (p i).val ^ k) = n then (1 : ℂ) else 0 := by
    intro p
    rw [integral_e_mul_int]
    have hcast : ((∑ i, (p i).val ^ k : ℕ) : ℤ) = ∑ i, ((p i).val : ℤ) ^ k := by
      push_cast
      ring
    by_cases h : (∑ i, (p i).val ^ k) = n
    · have hm0 : (∑ i, ((p i).val : ℤ) ^ k) - (n : ℤ) = 0 := by
        rw [← hcast, h]
        simp
      simp [h, hm0]
    · have hm0 : (∑ i, ((p i).val : ℤ) ^ k) - (n : ℤ) ≠ 0 := by
        rw [← hcast]
        intro hz
        apply h
        have h2 : ((∑ i, (p i).val ^ k : ℕ) : ℤ) = (n : ℤ) := by linarith
        exact_mod_cast h2
      simp [h, hm0]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_congr rfl (fun p _ => hstep p)]
    rw [Finset.sum_boole, rCount]
  · intro p _
    exact Continuous.intervalIntegrable (continuous_e_comp _) 0 1

/-- **绝对值不等式**：`r(n) ≤ ∫₀¹ ‖S(α)‖^s dα`。 -/
theorem rCount_le_integral (k s M n : ℕ) :
    (rCount k s M n : ℝ) ≤ ∫ α in (0 : ℝ)..1, ‖powSum k M α‖ ^ s := by
  have hC := rCount_eq_integral k s M n
  have h1 : (rCount k s M n : ℝ)
      = ‖∫ α in (0 : ℝ)..1, powSum k M α ^ s * e (-((n : ℝ) * α))‖ := by
    rw [← hC]
    simp
  rw [h1]
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm (show (0 : ℝ) ≤ 1 by norm_num)) ?_
  refine le_of_eq ?_
  apply intervalIntegral.integral_congr
  intro α _
  show ‖powSum k M α ^ s * e (-((n : ℝ) * α))‖ = ‖powSum k M α‖ ^ s
  rw [norm_mul, norm_pow, norm_e, mul_one]

/-! ## 4. 接到 Jameson Theorem 1 -/

/-- 系数向量：单项式 `n ↦ n^k`。 -/
def aPow (k : ℕ) : ℕ → ℤ := fun j => if j = k then (1 : ℤ) else 0

/-- `polyEval (aPow k) k n = n^k`。 -/
theorem polyEval_aPow (k : ℕ) (n : ℤ) : polyEval (aPow k) k n = n ^ k := by
  unfold polyEval aPow
  refine (Finset.sum_eq_single k ?_ ?_).trans ?_
  · intro j _ hj
    simp [hj]
  · intro hk
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  · simp

/-- `expSum` 与 `powSum` 是同一个和。 -/
theorem expSum_aPow_eq_powSum (k M : ℕ) (α : ℝ) :
    expSum (fun n => polyEval (aPow k) k n) M α = powSum k M α := by
  unfold expSum powSum
  rw [Fin.sum_univ_eq_sum_range (f := fun m : ℕ => e (((m : ℝ) ^ k) * α)) (n := M + 1)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hb : (fun n => polyEval (aPow k) k n) ((m : ℕ) : ℤ) = polyEval (aPow k) k ((m : ℕ) : ℤ) :=
    rfl
  rw [hb, polyEval_aPow]
  congr 1
  push_cast
  ring

/-- **表示数的上界**（`k ≥ 2`，`s = 8^{k−1}`）：`r(n) ≤ C·M^{s−k}`。 -/
theorem rCount_le_poly {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M n : ℕ), 1 ≤ M →
      (rCount k (8 ^ (k - 1)) M n : ℝ) ≤ C * (M : ℝ) ^ (8 ^ (k - 1) - k) := by
  classical
  obtain ⟨R, hRpos, hRb⟩ := meanValueBound_all k hk
  refine ⟨R 1, hRpos 1, ?_⟩
  intro M n hM
  have hcoeff : ∀ j, j ≤ k → |aPow k j| ≤ ((1 : ℕ) : ℤ) * (M : ℤ) ^ (k - j) := by
    intro j hj
    by_cases hjk : j = k
    · rw [hjk]
      simp [aPow]
    · have hz : aPow k j = 0 := by simp [aPow, hjk]
      rw [hz, abs_zero]
      positivity
  have had : aPow k k ≠ 0 := by simp [aPow]
  have hInt := hRb 1 M hM (aPow k) had hcoeff
  calc (rCount k (8 ^ (k - 1)) M n : ℝ)
      ≤ ∫ α in (0 : ℝ)..1, ‖powSum k M α‖ ^ (8 ^ (k - 1)) :=
        rCount_le_integral k (8 ^ (k - 1)) M n
    _ = ∫ α in (0 : ℝ)..1,
          ‖expSum (fun n => polyEval (aPow k) k n) M α‖ ^ (8 ^ (k - 1)) := by
        apply intervalIntegral.integral_congr
        intro α _
        show ‖powSum k M α‖ ^ (8 ^ (k - 1))
            = ‖expSum (fun n => polyEval (aPow k) k n) M α‖ ^ (8 ^ (k - 1))
        rw [expSum_aPow_eq_powSum]
    _ ≤ R 1 * (M : ℝ) ^ (8 ^ (k - 1) - k) := hInt

/-! ## 5. 计数的下界 -/

/-- `r(0) ≤ 1`：只有全零向量贡献。 -/
theorem rCount_zero_le_one (k s M : ℕ) (hk : 1 ≤ k) : rCount k s M 0 ≤ 1 := by
  classical
  have hsub : (Finset.univ : Finset (Fin s → Fin (M + 1))).filter
      (fun f => ∑ i, (f i).val ^ k = 0) ⊆ {(fun _ => (0 : Fin (M + 1)))} := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨_, hf0⟩ := hf
    rw [Finset.mem_singleton]
    funext i
    have hterm : (f i).val ^ k = 0 := by
      have hle : (f i).val ^ k ≤ ∑ j : Fin s, (f j).val ^ k :=
        Finset.single_le_sum (f := fun j => (f j).val ^ k) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    have hval : (f i).val = 0 := by
      have hk0 : k ≠ 0 := by omega
      exact (pow_eq_zero_iff hk0).mp hterm
    exact Fin.ext (by simpa using hval)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_singleton] at hc

/-- **计数下界**：若 `s·M^k ≤ N`，则 `(M+1)^s ≤ Σ_{1≤ n≤ N} r(n) + 1`。 -/
theorem sum_rCount_ge (k s M N : ℕ) (hk : 1 ≤ k) (hNM : s * M ^ k ≤ N) :
    (M + 1) ^ s ≤ (∑ n ∈ Finset.Icc 1 N, rCount k s M n) + 1 := by
  classical
  set U : Finset (Fin s → Fin (M + 1)) := Finset.univ with hU
  have hmaps : ∀ f : Fin s → Fin (M + 1), f ∈ U →
      (∑ i, (f i).val ^ k) ∈ Finset.range (N + 1) := by
    intro f _
    rw [Finset.mem_range]
    have h1 : ∀ i : Fin s, (f i).val ≤ M := fun i => by
      have := (f i).isLt
      omega
    have h3 : (∑ i : Fin s, (f i).val ^ k) ≤ ∑ _i : Fin s, M ^ k :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (Nat.zero_le _) (h1 i) k)
    have h4 : (∑ _i : Fin s, M ^ k) = s * M ^ k := by
      simp [Finset.sum_const, Finset.card_univ]
    omega
  have htotal : (∑ n ∈ Finset.range (N + 1), rCount k s M n) = (M + 1) ^ s := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.range (N + 1))
      (g := fun f : Fin s → Fin (M + 1) => ∑ i, (f i).val ^ k)
      (f := fun _ => (1 : ℕ)) hmaps
    have hterm : ∀ n ∈ Finset.range (N + 1),
        rCount k s M n = (∑ x ∈ U with (∑ i, (x i).val ^ k) = n, (1 : ℕ)) := by
      intro n _
      have h1 : rCount k s M n
          = ((Finset.univ : Finset (Fin s → Fin (M + 1))).filter
              (fun f => ∑ i, (f i).val ^ k = n)).card := rfl
      have h2 : (∑ x ∈ U with (∑ i, (x i).val ^ k) = n, (1 : ℕ))
          = (U.filter (fun x => (∑ i, (x i).val ^ k) = n)).card :=
        (Finset.card_eq_sum_ones _).symm
      rw [h1, h2, hU]
    rw [Finset.sum_congr rfl hterm, hfib]
    rw [hU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp
  have hmem0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  have herase : (Finset.range (N + 1)).erase 0 = Finset.Icc 1 N := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  have hsplit : (∑ n ∈ Finset.range (N + 1), rCount k s M n)
      = rCount k s M 0 + ∑ n ∈ Finset.Icc 1 N, rCount k s M n := by
    rw [← Finset.sum_erase_add (s := Finset.range (N + 1))
      (f := fun n => rCount k s M n) hmem0, herase, add_comm]
  have hz1 : rCount k s M 0 ≤ 1 := rCount_zero_le_one k s M hk
  omega

/-! ## 6. 密度桥（`k ≥ 2`） -/

/-- **Jameson Theorem 2（`k ≥ 2`）**：至多 `s = 8^{k−1}` 个 `k` 次幂之和的集合有正密度。 -/
theorem positiveDensity_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ s : ℕ, ∃ δ : ℚ, 0 < δ ∧
      HasDensity {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers k n t} δ := by
  classical
  obtain ⟨C, hCpos, hC⟩ := rCount_le_poly hk
  have hk1 : 1 ≤ k := by omega
  set s : ℕ := 8 ^ (k - 1) with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.one_le_pow _ _ (by norm_num)
  have hks : k ≤ s := by
    rw [hs]
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 8 ^ (k - 1) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans (le_of_lt h1) h2
  set K : ℕ := Nat.ceil C + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; omega
  have hKC : C ≤ (K : ℝ) := by
    have h1 : C ≤ ((Nat.ceil C : ℕ) : ℝ) := Nat.le_ceil C
    have h2 : ((Nat.ceil C : ℕ) : ℝ) ≤ (Nat.ceil C + 1 : ℕ) := by
      push_cast
      linarith
    rw [hK]
    linarith
  set A : Set ℕ := {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers k n t} with hA
  have hC' : ∀ (M n : ℕ), 1 ≤ M → (rCount k s M n : ℝ) ≤ C * (M : ℝ) ^ (s - k) := by
    intro M n hM
    rw [hs]
    exact hC M n hM
  have hDpos : 0 < 2 * (s * K) := by
    have h2 : 0 < s * K := Nat.mul_pos (by omega) hK1
    omega
  refine ⟨s, 1 / ((2 * (s * K) : ℕ) : ℚ), ?_, ?_⟩
  · have hq : (0 : ℚ) < ((2 * (s * K) : ℕ) : ℚ) := by exact_mod_cast hDpos
    exact div_pos one_pos hq
  · intro N hN
    by_cases hNs : N ≤ s
    · -- 小 `N`：`[1,N] ⊆ A`，故 `densityCount = N`
      have hsub : ∀ m ∈ Finset.Icc 1 N, m ∈ A := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        obtain ⟨hm1, hmN⟩ := hm
        rw [hA]
        exact ⟨m, le_trans hmN hNs, fun _ => 1, by simp⟩
      have hdc : densityCount A N = N := by
        unfold densityCount
        rw [Finset.filter_congr_decidable]
        have h2 : ((Finset.Icc 1 N).filter (fun m => m ∈ A)).card = (Finset.Icc 1 N).card := by
          congr 1
          exact Finset.filter_true_of_mem hsub
        have h3 : (Finset.Icc 1 N).card = N := by simp
        rw [h2, h3]
      rw [hdc]
      have hdle : (1 / ((2 * (s * K) : ℕ) : ℚ)) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hDpos)]
        have h2 : (1 : ℕ) ≤ 2 * (s * K) := by omega
        exact_mod_cast h2
      calc (1 / ((2 * (s * K) : ℕ) : ℚ)) * (N : ℚ) ≤ 1 * (N : ℚ) :=
            mul_le_mul_of_nonneg_right hdle (Nat.cast_nonneg N)
        _ = (N : ℚ) := by ring
    · -- 大 `N`：取最大的 `M` 使 `s·M^k ≤ N`
      simp only [not_le] at hNs
      set M : ℕ := Nat.findGreatest (fun m => s * m ^ k ≤ N) N with hMdef
      have hMs : s * M ^ k ≤ N := by
        have hp0 : s * 0 ^ k ≤ N := by
          rw [Nat.zero_pow (by omega : 0 < k), mul_zero]
          exact Nat.zero_le N
        have hspec := Nat.findGreatest_spec (P := fun m => s * m ^ k ≤ N) (m := 0) (n := N)
          (Nat.zero_le N) hp0
        simpa [hMdef] using hspec
      have hM1 : 1 ≤ M := by
        by_contra hcon
        have hlt : M < 1 := by omega
        have hnp := Nat.findGreatest_is_greatest (P := fun m => s * m ^ k ≤ N) (n := N)
          (k := 1) (hMdef ▸ hlt) (by omega : 1 ≤ N)
        exact hnp (by simpa using le_of_lt hNs)
      have hMltN : M < N := by
        rcases Nat.lt_or_ge M N with h | h
        · exact h
        · exfalso
          have hMle : M ≤ N := Nat.findGreatest_le N
          have hMeq : M = N := by omega
          rw [hMeq] at hMs
          have hN2 : 2 ≤ N := by omega
          have h1 : N < N ^ 2 := by
            have h2 : (1 : ℕ) < N := by omega
            calc N = N * 1 := (Nat.mul_one N).symm
              _ < N * N := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < N)
              _ = N ^ 2 := by ring
          have h2 : N ^ 2 ≤ N ^ k := pow_le_pow_right₀ (by omega : 1 ≤ N) hk
          have h3 : N ^ k ≤ s * N ^ k := by
            calc N ^ k = 1 * N ^ k := (one_mul _).symm
              _ ≤ s * N ^ k := Nat.mul_le_mul_right _ hs1
          omega
      have hMup : N < s * (M + 1) ^ k := by
        have hnp := Nat.findGreatest_is_greatest (P := fun m => s * m ^ k ≤ N) (n := N)
          (k := M + 1) (by omega) (by omega : M + 1 ≤ N)
        omega
      -- (i) 下界
      have hlow : ((M : ℝ) + 1) ^ s
          ≤ (∑ n ∈ Finset.Icc 1 N, (rCount k s M n : ℝ)) + 1 := by
        have h := sum_rCount_ge k s M N hk1 hMs
        exact_mod_cast h
      -- (ii) 上界
      have hup : (∑ n ∈ Finset.Icc 1 N, (rCount k s M n : ℝ))
          ≤ ((densityCount A N : ℕ) : ℝ) * (C * (M : ℝ) ^ (s - k)) := by
        have hterm : ∀ n ∈ Finset.Icc 1 N, (rCount k s M n : ℝ)
            ≤ if n ∈ A then C * (M : ℝ) ^ (s - k) else 0 := by
          intro n _
          by_cases hAn : n ∈ A
          · simp only [hAn, ite_true]
            exact hC' M n hM1
          · simp only [hAn, ite_false]
            have hz : rCount k s M n = 0 := by
              rw [rCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro f _ hf
              refine hAn ?_
              rw [hA]
              exact ⟨s, le_rfl, fun i => (f i).val, hf.symm⟩
            rw [hz]
            simp
        refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [show densityCount A N = ((Finset.Icc 1 N).filter (fun n => n ∈ A)).card from by
          unfold densityCount
          rw [Finset.filter_congr_decidable]]
      have hmain : ((M : ℝ) + 1) ^ s
          ≤ ((densityCount A N : ℕ) : ℝ) * (C * (M : ℝ) ^ (s - k)) + 1 := by
        linarith
      -- (iii) `(M+1)^s ≥ 4`
      have h4 : (4 : ℝ) ≤ ((M : ℝ) + 1) ^ s := by
        have hMp : (2 : ℝ) ≤ (M : ℝ) + 1 := by
          have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          linarith
        have hs2 : 2 ≤ s := by omega
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ ((M : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hMp 2
          _ ≤ ((M : ℝ) + 1) ^ s := pow_le_pow_right₀ (by linarith) hs2
      have hDC0 : (0 : ℝ) ≤ ((densityCount A N : ℕ) : ℝ) := by positivity
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hFpos : (0 : ℝ) < (M : ℝ) ^ (s - k) := pow_pos hMpos _
      -- (iv) `(M+1)^k ≤ 2·DC·C`
      have hkey : ((M : ℝ) + 1) ^ k ≤ 2 * (((densityCount A N : ℕ) : ℝ) * C) := by
        have hfac : ((M : ℝ) + 1) ^ s = ((M : ℝ) + 1) ^ k * ((M : ℝ) + 1) ^ (s - k) := by
          rw [← pow_add, Nat.add_sub_of_le hks]
        have hle1 : (M : ℝ) ^ (s - k) ≤ ((M : ℝ) + 1) ^ (s - k) :=
          pow_le_pow_left₀ (le_of_lt hMpos) (by linarith) _
        have hstep : ((M : ℝ) + 1) ^ k * (M : ℝ) ^ (s - k) ≤ ((M : ℝ) + 1) ^ s := by
          rw [hfac]
          exact mul_le_mul_of_nonneg_left hle1 (by positivity)
        have h2F : ((densityCount A N : ℕ) : ℝ) * (C * (M : ℝ) ^ (s - k)) + 1
            ≤ 2 * (((densityCount A N : ℕ) : ℝ) * (C * (M : ℝ) ^ (s - k))) := by
          linarith
        have h3 : ((M : ℝ) + 1) ^ k * (M : ℝ) ^ (s - k)
            ≤ 2 * (((densityCount A N : ℕ) : ℝ) * (C * (M : ℝ) ^ (s - k))) :=
          le_trans hstep (le_trans hmain h2F)
        refine le_of_mul_le_mul_right ?_ hFpos
        calc ((M : ℝ) + 1) ^ k * (M : ℝ) ^ (s - k)
            ≤ 2 * (((densityCount A N : ℕ) : ℝ) * (C * (M : ℝ) ^ (s - k))) := h3
          _ = (2 * (((densityCount A N : ℕ) : ℝ) * C)) * (M : ℝ) ^ (s - k) := by ring
      -- (v) `N ≤ 2·s·K·DC`
      have hNle : (N : ℝ) ≤ 2 * (s : ℝ) * (K : ℝ) * ((densityCount A N : ℕ) : ℝ) := by
        have h1 : (N : ℝ) < (s : ℝ) * ((M : ℝ) + 1) ^ k := by
          have h2 : ((s * (M + 1) ^ k : ℕ) : ℝ) = (s : ℝ) * ((M : ℝ) + 1) ^ k := by
            push_cast
            ring
          rw [← h2]
          exact_mod_cast hMup
        have h2 : (s : ℝ) * ((M : ℝ) + 1) ^ k
            ≤ (s : ℝ) * (2 * (((densityCount A N : ℕ) : ℝ) * C)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
        have h3 : (s : ℝ) * (2 * (((densityCount A N : ℕ) : ℝ) * C))
            ≤ 2 * (s : ℝ) * (K : ℝ) * ((densityCount A N : ℕ) : ℝ) := by
          have hs0 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          nlinarith [hKC, hDC0, hs0]
        linarith
      -- (vi) 转成 `ℚ`
      have hq : (N : ℚ) ≤ ((2 * (s * K) * densityCount A N : ℕ) : ℚ) := by
        have hR : (N : ℝ) ≤ ((2 * (s * K) * densityCount A N : ℕ) : ℝ) := by
          have hcast2 : ((2 * (s * K) * densityCount A N : ℕ) : ℝ)
              = 2 * (s : ℝ) * (K : ℝ) * ((densityCount A N : ℕ) : ℝ) := by
            push_cast
            ring
          linarith
        exact_mod_cast hR
      have hd : (0 : ℚ) < ((2 * (s * K) : ℕ) : ℚ) := by exact_mod_cast hDpos
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
      calc (N : ℚ) ≤ ((2 * (s * K) * densityCount A N : ℕ) : ℚ) := hq
        _ = (densityCount A N : ℚ) * ((2 * (s * K) : ℕ) : ℚ) := by push_cast; ring

/-! ## 7. `k = 1` 的基例 -/

/-- **`k = 1`**：每个自然数都是 `1 = 1^1` 个一次幂之和，密度为 `1`。 -/
theorem positiveDensity_one :
    ∃ s : ℕ, ∃ δ : ℚ, 0 < δ ∧
      HasDensity {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers 1 n t} δ := by
  classical
  set A : Set ℕ := {n : ℕ | ∃ t ≤ 1, IsSumOfKthPowers 1 n t} with hA
  refine ⟨1, 1 / 2, by norm_num, ?_⟩
  intro N hN
  have hsub : ∀ m ∈ Finset.Icc 1 N, m ∈ A := by
    intro m _
    rw [hA]
    exact ⟨1, le_rfl, fun _ => m, by simp⟩
  have hdc : densityCount A N = N := by
    unfold densityCount
    rw [Finset.filter_congr_decidable]
    have h2 : ((Finset.Icc 1 N).filter (fun m => m ∈ A)).card = (Finset.Icc 1 N).card := by
      congr 1
      exact Finset.filter_true_of_mem hsub
    have h3 : (Finset.Icc 1 N).card = N := by simp
    rw [h2, h3]
  rw [hdc]
  have h0 : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  nlinarith

/-! ## 8. 组装：Jameson Theorem 2 与完整的 Waring 定理 -/

/-- **Jameson Theorem 2（密度桥）**。 -/
theorem positiveDensity (k : ℕ) (hk : 0 < k) :
    ∃ s : ℕ, ∃ δ : ℚ, 0 < δ ∧
      HasDensity {n : ℕ | ∃ t ≤ s, IsSumOfKthPowers k n t} δ := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with h | h
  · rw [← h]
    exact positiveDensity_one
  · exact positiveDensity_k h

/-- **Waring 定理**（Hilbert 1909；此处走 Linnik 的密度路线）。 -/
theorem waringTheorem : WaringTheorem :=
  waringTheorem_of_positive_density positiveDensity

end Waring

/-! ## 交付检查 -/
end

-- ===== from sc/lean/Conjectures/WaringUpstream/D5/S3/Arith/Additive/BenfieldLippard/PositiveFixedLength.lean =====
section
/- GID: D5/S3/Arith/Additive/BenfieldLippard/PositiveFixedLength
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/BenfieldLippard/PositiveFixedLength
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed number of positive powers represents every sufficiently large integer. -/


open scoped BigOperators

namespace BenfieldLippard

/-- A representation by exactly j positive kth powers. -/
def PosRep (k j n : ℕ) : Prop :=
  ∃ f : Fin j → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, (f i) ^ k

private def powerSum (k : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map (· ^ k)).sum

private theorem powerSum_filter_pos {k : ℕ} (hk : 0 < k) (xs : List ℕ) :
    powerSum k (xs.filter (fun a => decide (0 < a))) = powerSum k xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : 0 < a
    · simpa [powerSum, ha] using congrArg ((a ^ k) + ·) ih
    · have he : a = 0 := Nat.eq_zero_of_not_pos ha
      simpa [powerSum, ha, he, zero_pow (Nat.ne_of_gt hk)] using ih

private theorem repeated_block (k t : ℕ) (xs : List ℕ)
    (hpos : ∀ a ∈ xs, 0 < a) :
    ∃ ys : List ℕ,
      ys.length = t * xs.length ∧ powerSum k ys = t * powerSum k xs ∧
        ∀ a ∈ ys, 0 < a := by
  induction t with
  | zero => exact ⟨[], by simp, by simp [powerSum], by simp⟩
  | succ t ih =>
    obtain ⟨ys, hlen, hsum, hy⟩ := ih
    refine ⟨ys ++ xs, ?_, ?_, ?_⟩
    · simp [hlen, Nat.succ_mul]
    · simp only [powerSum, List.map_append, List.sum_append]
      change powerSum k ys + powerSum k xs = (t + 1) * powerSum k xs
      rw [hsum, Nat.add_mul, one_mul]
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hy a h
      · exact hpos a h

/-- The two blocks have the same power sum and lengths that differ by one.
With a = 2^k - 1 and m = a^(k-1), the identity is m * 2^k = a^k + m. -/
private theorem reserve_blocks (k : ℕ) (hk : 2 ≤ k) :
    ∃ m R : ℕ, ∃ low high : List ℕ,
      low.length = m ∧ high.length = m + 1 ∧
      powerSum k low = R ∧ powerSum k high = R ∧
      (∀ a ∈ low, 0 < a) ∧ (∀ a ∈ high, 0 < a) := by
  let a : ℕ := 2 ^ k - 1
  let m : ℕ := a ^ (k - 1)
  have h2 : 2 ≤ (2 : ℕ) ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ k by omega)
  have ha : 0 < a := by dsimp [a]; omega
  have htwo : 2 ^ k = a + 1 := by dsimp [a]; omega
  have hpow : a ^ k = m * a := by
    calc
      a ^ k = a ^ (k - 1 + 1) := congrArg (a ^ ·) (by omega)
      _ = m * a := pow_succ a (k - 1)
  refine ⟨m, m * 2 ^ k, List.replicate m 2, a :: List.replicate m 1,
    by simp, by simp, ?_, ?_, ?_, ?_⟩
  · simp [powerSum, List.sum_replicate]
  · simp [powerSum, List.sum_replicate, hpow]
    rw [htwo, Nat.mul_add, Nat.mul_one]
  · intro x hx
    simp [List.eq_of_mem_replicate hx]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · simp [List.eq_of_mem_replicate hx]

/-- For each k ≥ 2 there is a fixed positive number of summands covering a tail. -/
theorem eventual_fixed_length :
    ∀ k : ℕ, 2 ≤ k → ∃ j : ℕ, 1 ≤ j ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → PosRep k j n := by
  intro k hk
  have hkpos : 0 < k := by omega
  obtain ⟨g, hg⟩ := Waring.waringTheorem k hkpos
  obtain ⟨m, R, low, high, hlow, hhigh, hlowSum, hhighSum, hlowPos, hhighPos⟩ :=
    reserve_blocks k hk
  refine ⟨g * (m + 1) + 1, by omega, g * R + 1, ?_⟩
  intro n hn
  obtain ⟨s, hs, f, hf⟩ := hg (n - (g * R + 1))
  let raw := List.ofFn f
  let positive := raw.filter (fun a => decide (0 < a))
  let i := positive.length
  have hi : i ≤ g := by
    calc
      i ≤ raw.length := List.length_filter_le _ _
      _ = s := List.length_ofFn
      _ ≤ g := hs
  have hpos : ∀ a ∈ positive, 0 < a := by
    intro a ha
    simpa using (List.mem_filter.mp ha).2
  have hsum : powerSum k positive = n - (g * R + 1) := by
    rw [powerSum_filter_pos hkpos raw, hf]
    change ((List.ofFn f).map (· ^ k)).sum = _
    rw [← List.ofFn_comp' f (· ^ k), List.sum_ofFn]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, g = i + q := ⟨g - i, by omega⟩
  obtain ⟨ls, hls, hlsSum, hlsPos⟩ := repeated_block k i low hlowPos
  obtain ⟨rs, hrs, hrsSum, hrsPos⟩ := repeated_block k q high hhighPos
  let xs := 1 :: (positive ++ ls ++ rs)
  have hlen : xs.length = g * (m + 1) + 1 := by
    simp only [xs, List.length_cons, List.length_append, hls, hrs, hlow, hhigh]
    rw [hq, Nat.add_mul, Nat.mul_add i m 1, Nat.mul_one]
    change i + i * m + q * (m + 1) + 1 = i * m + i + q * (m + 1) + 1
    ac_rfl
  have htotal : powerSum k xs = n := by
    have hres : i * R + q * R = g * R := by rw [hq, Nat.add_mul]
    simp only [xs, powerSum, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    change 1 ^ k + (powerSum k positive + powerSum k ls + powerSum k rs) = n
    rw [one_pow, hsum, hlsSum, hrsSum, hlowSum, hhighSum, add_assoc _ (i * R) (q * R), hres]
    omega
  have hall : ∀ a ∈ xs, 0 < a := by
    intro a ha
    simp only [xs, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | (h | h) | h
    · decide
    · exact hpos a h
    · exact hlsPos a h
    · exact hrsPos a h
  change PosRep k (g * (m + 1) + 1) n
  rw [← hlen]
  refine ⟨xs.get, fun t => hall _ (List.get_mem _ _), ?_⟩
  rw [← htotal]
  rw [← List.sum_ofFn, List.ofFn_comp' xs.get (· ^ k), List.ofFn_get]
  rfl

end BenfieldLippard
end

-- ===== from sc/lean/Conjectures/WaringGapSymmetryUniform.lean =====
section
namespace WaringGapSymmetryCore

/-- The cofinite representation theorem in the repository's offset convention. -/
theorem cofinite_representations (e : Nat) (he : 2 ≤ e) :
    ∃ j N, ∀ n, N ≤ n → Represents e j n := by
  obtain ⟨j, _, N, hN⟩ := BenfieldLippard.eventual_fixed_length e he
  refine ⟨j, N, fun n hn => ?_⟩
  obtain ⟨f, hpos, hsum⟩ := hN (j + n) (by omega)
  refine ⟨List.ofFn f, List.length_ofFn, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hpos i
  · rw [← List.ofFn_comp' f (fun m => m ^ e), List.sum_ofFn]
    exact hsum.symm

/-- For each witness exponent, a single cutoff works for the entire gap set. -/
theorem source_symmetry_counterexample (e : Nat) (he : e = 64 ∨ e = 128) :
    ∃ (F t : Nat) (B : List Nat),
      Stabilizes e (fun n => n ∈ B) ∧ B.Nodup ∧
        F ∈ B ∧ (∀ n, n ∈ B → n ≤ F) ∧ t < F ∧ t ∈ B ∧ F - t ∈ B ∧
        F + 1 < 2 * B.length := by
  have h : 2 ≤ e := by rcases he with rfl | rfl <;> decide
  exact uniformly_stabilized_counterexample e he (cofinite_representations e h)

end WaringGapSymmetryCore
end

open Prove2MeWaringGapSymmetry

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

theorem solution (e : ℕ) (_he : e = 64 ∨ e = 128) :
    ∃ (F t : ℕ) (B : List ℕ),
      Stabilizes e B ∧ B.Nodup ∧ F ∈ B ∧ (∀ n ∈ B, n ≤ F) ∧
        t < F ∧ t ∈ B ∧ F-t ∈ B ∧ F+1 < 2*B.length := by
  obtain ⟨F, t, B, hs, hnd, hF, hmax, htF, ht, hFt, hlen⟩ :=
    WaringGapSymmetryCore.source_symmetry_counterexample e _he
  exact ⟨F, t, B, hs, hnd, hF, hmax, htF, ht, hFt, hlen⟩
