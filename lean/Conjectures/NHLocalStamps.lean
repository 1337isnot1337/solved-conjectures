import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Signed three-stamp bases for h congruent to 59 modulo 60

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of StampCore.lean, StampExceptional.lean, StampSets.lean to Lean 4.35.
-/

namespace NHLocal

namespace Stamp

/-- Coverage using exactly h stamps from the ordered triple (-q,x-q,y-q). -/
def Covers (h q x y R : ℤ) : Prop :=
  ∀ n : ℤ, 0 ≤ n → n ≤ R → ∃ s t : ℤ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ h ∧ n = -h*q+s*x+t*y

private theorem width {h q x y R : ℤ} (hh : 0 ≤ h) (hR : h+1 ≤ R)
    (hc : Covers h q x y R) : y ≤ h+1 := by
  by_contra! hbig
  let I := Fin (h.toNat+2)
  have rep (i : I) := hc (i.val : ℤ) (by omega) (by have hi : i.val < h.toNat+2 := i.isLt; omega)
  choose s t hs ht htot he using rep
  let f : I → Fin (h.toNat+1) := fun i => ⟨(s i).toNat, by
    have := htot i
    have := ht i
    omega⟩
  have inj : Function.Injective f := by
    intro i j hij
    have eqf := congrArg Fin.val hij
    change (s i).toNat = (s j).toNat at eqf
    have eqs : s i = s j := by have := hs i; have := hs j; omega
    have eqn : (i.val : ℤ) - j.val = (t i - t j) * y := by
      have hi := he i
      have hj := he j
      rw [eqs] at hi
      linarith only [hi,hj, sub_mul (t i) (t j) y]
    have hi := i.isLt
    have hj := j.isLt
    change i.val < h.toNat+2 at hi
    change j.val < h.toNat+2 at hj
    have hy : 0 ≤ y := by omega
    rcases lt_trichotomy (t i) (t j) with h | h | h
    · have H := mul_le_mul_of_nonneg_right (show t i - t j ≤ -1 by omega) hy
      rw [neg_one_mul] at H
      omega
    · apply Fin.ext
      rw [h,sub_self,zero_mul] at eqn
      omega
    · have H := mul_le_mul_of_nonneg_right (show 1 ≤ t i - t j by omega) hy
      rw [one_mul] at H
      omega
  have H := Fintype.card_le_of_injective f inj
  simp [I] at H

private theorem large_coeff {x y s t v : ℤ} (hg : IsCoprime x y) (hs : 0 ≤ s)
    (hd : y ∣ v+x) (he : v = s*x+t*y) : y-1 ≤ s := by
  obtain ⟨k,hk⟩ := hd
  have : y ∣ (s+1)*x := ⟨k-t, by nlinarith only [he,hk]⟩
  have := hg.symm.dvd_of_dvd_mul_right this
  have := Int.le_of_dvd (show 0<s+1 by omega) this
  omega

theorem necessary {h q x y R : ℤ} (hh : 0 ≤ h) (hx : 0 < x) (hxy : x < y)
    (hR : h+1 ≤ R) (hc : Covers h q x y R) :
    IsCoprime x y ∧ (x-1)*(y-1) ≤ h*q ∧ R+h*q ≤ h*y-(y-x-1)*(y-1) := by
  have hy : 0<y := by omega
  obtain ⟨s0,t0,_,_,_,e0⟩ := hc 0 (by omega) (by omega)
  obtain ⟨s1,t1,_,_,_,e1⟩ := hc 1 (by omega) (by omega)
  have hg : IsCoprime x y := ⟨s1-s0,t1-t0,by nlinarith only [e0,e1]⟩
  have hw := width hh hR hc
  let a := (-h*q-x)%y
  have ha := Int.emod_nonneg (-h*q-x) (ne_of_gt hy)
  have ha' := Int.emod_lt_of_pos (-h*q-x) hy
  obtain ⟨s,t,hs,ht,_,he⟩ := hc a ha (by dsimp [a]; omega)
  have ad : y ∣ (a+h*q)+x := ⟨-((-h*q-x)/y),by
    dsimp [a]; nlinarith only [Int.emod_add_mul_ediv (-h*q-x) y]⟩
  have hsa := large_coeff hg hs ad (show a+h*q=s*x+t*y by linarith only [he])
  let b := (R+h*q+x)%y
  have hb := Int.emod_nonneg (R+h*q+x) (ne_of_gt hy)
  have hb' := Int.emod_lt_of_pos (R+h*q+x) hy
  obtain ⟨u,v,hu,hv,hsum,hrep⟩ := hc (R-b) (by dsimp [b]; omega) (by dsimp [b]; omega)
  have bd : y ∣ ((R-b)+h*q)+x := ⟨(R+h*q+x)/y,by
    dsimp [b]; nlinarith only [Int.emod_add_mul_ediv (R+h*q+x) y]⟩
  have hsb := large_coeff hg hu bd (show R-b+h*q=u*x+v*y by linarith only [hrep])
  refine ⟨hg,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_right hsa (le_of_lt hx)
    have H' := mul_nonneg ht (le_of_lt hy)
    change a < y at ha'
    nlinarith only [H,H',he,show a ≤ y-1 by omega]
  · have H := mul_le_mul_of_nonneg_right hsb (show 0 ≤ y-x by omega)
    have H' := mul_le_mul_of_nonneg_right hsum (le_of_lt hy)
    change b < y at hb'
    nlinarith only [H,H',hrep,show b ≤ y-1 by omega]

theorem sufficient {h q x y R : ℤ} (hx : 0 < x) (hxy : x < y) (hg : IsCoprime x y)
    (hl : (x-1)*(y-1) ≤ h*q) (hu : R+h*q ≤ h*y-(y-x-1)*(y-1)) :
    Covers h q x y R := by
  intro n hn hnR
  obtain ⟨a,b,hab⟩ := hg
  let z := n+h*q
  let s := (a*z)%y
  let t := b*z+((a*z)/y)*x
  have hy : 0<y := by omega
  have hs : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hy)
  have hs' : s < y := Int.emod_lt_of_pos _ hy
  have he : z=s*x+t*y := by
    have eq1 := congrArg (fun w : ℤ => w*z) hab
    have eq2 := congrArg (fun w : ℤ => w*x) (Int.emod_add_mul_ediv (a*z) y)
    dsimp [s,t]
    nlinarith only [eq1,eq2]
  refine ⟨s,t,hs,?_,?_,?_⟩
  · by_contra hneg
    have hA := mul_le_mul_of_nonneg_right (show t ≤ -1 by exact Int.le_sub_one_of_lt (lt_of_not_ge hneg)) (le_of_lt hy)
    have hB := mul_le_mul_of_nonneg_right (show s ≤ y-1 by omega) (le_of_lt hx)
    dsimp [z] at he
    nlinarith only [hA,hB,he,hl,hn]
  · by_contra hneg
    have hA := mul_le_mul_of_nonneg_right (show h+1 ≤ s+t by exact Int.add_one_le_of_lt (lt_of_not_ge hneg)) (le_of_lt hy)
    have hB := mul_le_mul_of_nonneg_right (show s ≤ y-1 by omega) (show 0 ≤ y-x by omega)
    dsimp [z] at he
    nlinarith only [hA,hB,he,hu,hnR]
  · dsimp [z] at he
    linarith only [he]

end Stamp

/-!
The exceptional congruence class for the negative three-element postage stamp problem.
All quantities are integers. For k ≥ 1 an order is h = 60k-1.
-/
namespace Stamp

def classicalRange (k : ℤ) : ℤ := 900*k^2 + 60*k - 1

def deficit (k : ℤ) : ℤ := if 7 ∣ k then 6 else 4

private lemma coprime_obstruction {x y : ℤ} (g : IsCoprime x y)
    (p : ℤ) (hp : ¬p ∣ 1) : ¬(p ∣ x ∧ p ∣ y) := by
  rintro ⟨hx,hy⟩
  obtain ⟨u,v,he⟩ := g
  apply hp
  rw [← he]
  exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)

private lemma near_zero {H A c : ℤ} (he : H*c = A) (hp : 0 < H)
    (lo : H*(-3) < A) (hi : A < H*3) : -2 ≤ c ∧ c ≤ 2 := by
  rw [← he] at lo hi
  have h1 := (mul_lt_mul_iff_right₀ hp).mp lo
  have h2 := (mul_lt_mul_iff_right₀ hp).mp hi
  omega

private lemma excluded_parameters {k x q y d δ c : ℤ}
    (hk : 1 ≤ k) (hx : 0 < x) (hy : x < y) (hq : 0 < q)
    (g : IsCoprime x y) (yd : y = 30*k+1+d)
    (slack : 0 ≤ δ) (small : δ+d^2 ≤ 5)
    (small' : 7 ∣ k ∨ δ+d^2 ≤ 3)
    (cc : c = 2*q-(x-1))
    (eqn : (60*k-1)*c = 2*δ+(2*d+1)*(x-1)) : False := by
  have p2 := coprime_obstruction g 2 (by decide)
  have p3 := coprime_obstruction g 3 (by decide)
  have p5 := coprime_obstruction g 5 (by decide)
  have p7 := coprime_obstruction g 7 (by decide)
  clear g
  have dl : -2 ≤ d := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ -d-3 by omega) (show 0 ≤ -d+3 by omega)]
  have du : d ≤ 2 := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ d-3 by omega) (show 0 ≤ d+3 by omega)]
  have hpos : 0 < 60*k-1 := by linarith only [hk]
  have δmax : δ ≤ 5 := by nlinarith only [small,sq_nonneg d]
  interval_cases d <;> norm_num at eqn small small' yd
  all_goals
    obtain ⟨cl,cu⟩ := near_zero eqn hpos (by linarith only [slack,δmax,yd,hy,hx,hk]) (by linarith only [slack,δmax,yd,hy,hx,hk])
    interval_cases c <;> norm_num at eqn cc <;> try omega
  all_goals interval_cases δ <;> omega

theorem optimal_upper_arithmetic {k q x y R : ℤ} (hk : 1 ≤ k) (hq : 0 < q)
    (hx : 0 < x) (hy : x < y) (g : IsCoprime x y)
    (hl : (x-1)*(y-1) ≤ (60*k-1)*q)
    (hu : R+(60*k-1)*q ≤ (60*k-1)*y-(y-x-1)*(y-1)) :
    R ≤ classicalRange k-deficit k := by
  by_contra! hn
  let d := y-(30*k+1)
  let δ := (60*k-1)*q-(x-1)*(y-1)
  let c := 2*q-(x-1)
  have upper : R+δ+d^2 ≤ classicalRange k := by
    dsimp [δ,d,classicalRange]
    linarith only [hu]
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith only [hl]
  have bound : δ+d^2 < deficit k := by omega
  have hsmall : δ+d^2 ≤ 5 := by
    unfold deficit at bound
    split at bound <;> omega
  have hsmall' : 7 ∣ k ∨ δ+d^2 ≤ 3 := by
    unfold deficit at bound
    split at bound <;> omega
  apply excluded_parameters hk hx hy hq g (d := d) (c := c) (δ := δ) (by dsimp [d]; ring) hδ hsmall hsmall' rfl
  dsimp [δ,d,c]
  ring

end Stamp

namespace Stamp

private lemma coprime_from_residue {u v j : ℤ} (he : u ∣ 1-j*v) : IsCoprime u v := by
  obtain ⟨i,hi⟩ := he
  exact ⟨i,j, by linarith only [hi]⟩

private lemma coprime_seven {k : ℤ} (h : ¬7 ∣ k) : IsCoprime (7:ℤ) (30*k) := by
  have lo := Int.emod_nonneg k (show (7:ℤ) ≠ 0 by decide)
  have hi := Int.emod_lt_of_pos k (show (0:ℤ) < 7 by decide)
  generalize he : k%7 = r at *
  interval_cases r <;> first
    | omega
    | exact coprime_from_residue (j := 1) (by omega)
    | exact coprime_from_residue (j := 2) (by omega)
    | exact coprime_from_residue (j := 3) (by omega)
    | exact coprime_from_residue (j := 4) (by omega)
    | exact coprime_from_residue (j := 5) (by omega)
    | exact coprime_from_residue (j := 6) (by omega)

private lemma coprime_eight (k : ℤ) : IsCoprime (8:ℤ) (30*k-1) := by
  have lo := Int.emod_nonneg k (show (4:ℤ) ≠ 0 by decide)
  have hi := Int.emod_lt_of_pos k (show (0:ℤ) < 4 by decide)
  generalize he : k%4 = r at *
  interval_cases r <;> first
    | exact coprime_from_residue (j := 1) (by omega)
    | exact coprime_from_residue (j := 3) (by omega)
    | exact coprime_from_residue (j := 5) (by omega)
    | exact coprime_from_residue (j := 7) (by omega)

private lemma coprime_second (k : ℤ) : IsCoprime (20*k+2) (30*k-1) := by
  obtain ⟨a,b,h⟩ := coprime_eight k
  exact ⟨3*a,b-2*a,by linarith only [h]⟩

/-- Constructive and sharp value for the entire exceptional progression. -/
theorem exceptional_exact (k : ℤ) (hk : 1 ≤ k) :
    IsGreatest {R : ℤ | ∃ q x y : ℤ, 0 < q ∧ 0 < x ∧ x < y ∧ Covers (60*k-1) q x y R}
      (classicalRange k - deficit k) := by
  constructor
  · by_cases h : 7 ∣ k
    · refine ⟨10*k,20*k+2,30*k-1,by omega,by omega,by omega,?_⟩
      apply sufficient (by omega) (by omega) (coprime_second k)
      · linarith only
      · simp only [classicalRange,deficit,ite_eq_left h]
        linarith only
    · refine ⟨3,7,30*k,by decide,by decide,by omega,?_⟩
      apply sufficient (by decide) (by omega) (coprime_seven h)
      · linarith only
      · simp only [classicalRange,deficit,ite_eq_right h]
        linarith only
  · rintro R ⟨q,x,y,hq,hx,hy,hc⟩
    by_cases hR : (60*k-1)+1 ≤ R
    · obtain ⟨g,hl,hu⟩ := necessary (by omega) hx hy hR hc
      exact optimal_upper_arithmetic hk hq hx hy g hl hu
    · have hD : deficit k ≤ 6 := by unfold deficit; split <;> decide
      unfold classicalRange
      nlinarith only [hk,hD, hR,sq_nonneg (k-1)]

end Stamp

namespace Stamp

/-- The complete list of normalized extremal triples. -/
def ExtremalShape (k q x y : ℤ) : Prop :=
  (¬7 ∣ k ∧ q=3 ∧ x=7 ∧ y=30*k) ∨
  (7 ∣ k ∧ ((q=10*k ∧ x=20*k+2 ∧ y=30*k-1) ∨
    (¬11 ∣ k ∧ q=5 ∧ x=11 ∧ y=30*k)))

set_option maxHeartbeats 2000000 in
private lemma catalog_parameters {k x q y d δ c : ℤ}
    (hk : 1 ≤ k) (hx : 0 < x) (hy : x < y) (hq : 0 < q)
    (g : IsCoprime x y) (yd : y = 30*k+1+d)
    (slack : 0 ≤ δ) (small : δ+d^2 ≤ 6)
    (small' : 7 ∣ k ∨ δ+d^2 ≤ 4)
    (cc : c = 2*q-(x-1))
    (eqn : (60*k-1)*c = 2*δ+(2*d+1)*(x-1)) : ExtremalShape k q x y := by
  have p2 := coprime_obstruction g 2 (by decide)
  have p3 := coprime_obstruction g 3 (by decide)
  have p5 := coprime_obstruction g 5 (by decide)
  have p7 := coprime_obstruction g 7 (by decide)
  have p11 := coprime_obstruction g 11 (by decide)
  clear g
  have dl : -2 ≤ d := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ -d-3 by omega) (show 0 ≤ -d+3 by omega)]
  have du : d ≤ 2 := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ d-3 by omega) (show 0 ≤ d+3 by omega)]
  have hpos : 0 < 60*k-1 := by linarith only [hk]
  have δmax : δ ≤ 6 := by nlinarith only [small,sq_nonneg d]
  unfold ExtremalShape
  interval_cases d <;> norm_num at eqn small small' yd
  all_goals
    obtain ⟨cl,cu⟩ := near_zero eqn hpos (by linarith only [slack,δmax,yd,hy,hx,hk]) (by linarith only [slack,δmax,yd,hy,hx,hk])
    interval_cases c <;> norm_num at eqn cc <;> try omega
  all_goals interval_cases δ <;> omega

private lemma coprime_eleven {k : ℤ} (h : ¬11 ∣ k) : IsCoprime (11:ℤ) (30*k) := by
  have lo := Int.emod_nonneg k (show (11:ℤ) ≠ 0 by decide)
  have hi := Int.emod_lt_of_pos k (show (0:ℤ) < 11 by decide)
  generalize he : k%11 = r at *
  interval_cases r <;> first
    | omega
    | exact coprime_from_residue (j := 1) (by omega)
    | exact coprime_from_residue (j := 2) (by omega)
    | exact coprime_from_residue (j := 3) (by omega)
    | exact coprime_from_residue (j := 4) (by omega)
    | exact coprime_from_residue (j := 5) (by omega)
    | exact coprime_from_residue (j := 6) (by omega)
    | exact coprime_from_residue (j := 7) (by omega)
    | exact coprime_from_residue (j := 8) (by omega)
    | exact coprime_from_residue (j := 9) (by omega)
    | exact coprime_from_residue (j := 10) (by omega)

/-- An ordered negative triple attains the greatest range exactly when
it belongs to the explicit catalog. -/
theorem extremizers_iff {k q x y : ℤ} (hk : 1 ≤ k) (hq : 0 < q) (hx : 0 < x) (hy : x < y) :
    Covers (60*k-1) q x y (classicalRange k-deficit k) ↔ ExtremalShape k q x y := by
  constructor
  · intro hc
    have hD : deficit k ≤ 6 := by unfold deficit; split <;> decide
    have hR : (60*k-1)+1 ≤ classicalRange k-deficit k := by
      unfold classicalRange
      nlinarith only [hk,hD,sq_nonneg (k-1)]
    obtain ⟨g,hl,hu⟩ := necessary (by omega) hx hy hR hc
    let d := y-(30*k+1)
    let δ := (60*k-1)*q-(x-1)*(y-1)
    let c := 2*q-(x-1)
    have hδ : 0 ≤ δ := by dsimp [δ]; linarith only [hl]
    have bound : δ+d^2 ≤ deficit k := by
      dsimp [classicalRange] at hu
      dsimp [δ,d]
      linarith only [hu]
    have hsmall' : 7 ∣ k ∨ δ+d^2 ≤ 4 := by
      unfold deficit at bound
      split at bound <;> omega
    apply catalog_parameters hk hx hy hq g (d := d) (c := c) (δ := δ) (by dsimp [d]; ring) hδ (by omega) hsmall' rfl
    dsimp [δ,d,c]
    ring
  · rintro (⟨h,rfl,rfl,rfl⟩|⟨h,(⟨rfl,rfl,rfl⟩|⟨h11,rfl,rfl,rfl⟩)⟩)
    · apply sufficient hx hy (coprime_seven h)
      · linarith only
      · simp only [classicalRange,deficit,ite_eq_right h]
        linarith only
    · apply sufficient hx hy (coprime_second k)
      · linarith only
      · simp only [classicalRange,deficit,ite_eq_left h]
        linarith only
    · apply sufficient hx hy (coprime_eleven h11)
      · linarith only
      · simp only [classicalRange,deficit,ite_eq_left h]
        linarith only

end Stamp

namespace Stamp

/-- Membership in the exact h-fold sumset, with repetitions allowed. -/
def ExactSum (A : Finset ℤ) (h n : ℤ) : Prop :=
  ∃ l : List ℤ, (l.length : ℤ) = h ∧ (∀ z ∈ l, z ∈ A) ∧ l.sum = n

/-- A set of three distinct integers with at least one negative element can pay
all values in [0,R] using exactly h stamps apiece. -/
def Achievable (h R : ℤ) : Prop :=
  ∃ A : Finset ℤ, A.card = 3 ∧ (∃ a ∈ A, a < 0) ∧
    ∀ n : ℤ, 0 ≤ n → n ≤ R → ExactSum A h n

private lemma sorted_triple {A : Finset ℤ} (hc : A.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ A = {a,b,c} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  rcases lt_or_gt_of_ne hab with h1|h1 <;>
    rcases lt_or_gt_of_ne hac with h2|h2 <;> rcases lt_or_gt_of_ne hbc with h3|h3
  all_goals
    first
      | omega
      | exact ⟨a,b,c,by omega,by omega,rfl⟩
      | exact ⟨a,c,b,by omega,by omega,by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | exact ⟨b,a,c,by omega,by omega,by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | exact ⟨b,c,a,by omega,by omega,by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | exact ⟨c,a,b,by omega,by omega,by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | exact ⟨c,b,a,by omega,by omega,by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

private lemma list_counts (a b c : ℤ) (l : List ℤ)
    (hm : ∀ z ∈ l, z ∈ ({a,b,c}:Finset ℤ)) :
    ∃ u v w : ℕ, l.length = u+v+w ∧ l.sum = (u:ℤ)*a+(v:ℤ)*b+(w:ℤ)*c := by
  induction l with
  | nil => exact ⟨0,0,0,by simp,by simp⟩
  | cons z l ih =>
    obtain ⟨u,v,w,hL,hS⟩ := ih (by intro i hi; exact hm i (by simp [hi]))
    have hz := hm z (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨u+1,v,w,by simp; omega,?_⟩
      simp [hS,add_mul]; ring
    · refine ⟨u,v+1,w,by simp; omega,?_⟩
      simp [hS,add_mul]; ring
    · refine ⟨u,v,w+1,by simp; omega,?_⟩
      simp [hS,add_mul]; ring

private lemma list_builds_sum (a b c : ℤ) (u v w : ℕ) :
    ExactSum {a,b,c} ((u:ℤ)+v+w) ((u:ℤ)*a+(v:ℤ)*b+(w:ℤ)*c) := by
  refine ⟨List.replicate u a ++ List.replicate v b ++ List.replicate w c,by simp [add_assoc],?_,?_⟩
  · intro z hz
    simp only [List.mem_append,List.mem_replicate] at hz
    rcases hz with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> simp
  · simp [List.sum_replicate,add_assoc]

private lemma triple_iff (h q x y R : ℤ) :
    (∀ n : ℤ, 0 ≤ n → n ≤ R → ExactSum {-q,x-q,y-q} h n) ↔ Covers h q x y R := by
  constructor
  · intro all n hn hR
    obtain ⟨l,len,mem,rfl⟩ := all n hn hR
    obtain ⟨u,v,w,hs,he⟩ := list_counts _ _ _ l mem
    have ht : h = (u:ℤ)+v+w := by rw [←len,hs]; push_cast; rfl
    refine ⟨v,w,by omega,by omega,by omega,?_⟩
    rw [ht,he]
    ring
  · intro all n hn hR
    obtain ⟨s,t,hs,ht,hlen,he⟩ := all n hn hR
    have he1 : ((h-s-t).toNat : ℤ) = h-s-t := by omega
    have he2 : (s.toNat : ℤ) = s := by omega
    have he3 : (t.toNat : ℤ) = t := by omega
    have H := list_builds_sum (-q) (x-q) (y-q) (h-s-t).toNat s.toNat t.toNat
    rw [he1,he2,he3, show h-s-t+s+t = h by ring] at H
    convert H using 1
    rw [he]; ring

theorem achievable_iff (h R : ℤ) : Achievable h R ↔
    ∃ q x y : ℤ, 0 < q ∧ 0 < x ∧ x < y ∧ Covers h q x y R := by
  constructor
  · rintro ⟨A,hcard,⟨z,hz,hzneg⟩,hc⟩
    obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_triple hcard
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    have ha : a < 0 := by rcases hz with rfl|rfl|rfl <;> omega
    refine ⟨-a,b-a,c-a,by omega,by omega,by omega,(triple_iff ..).mp ?_⟩
    simpa using hc
  · rintro ⟨q,x,y,hq,hx,hxy,hc⟩
    have h1 : -q ≠ x-q := by omega
    have h2 : -q ≠ y-q := by omega
    have h3 : x-q ≠ y-q := by omega
    exact ⟨{-q,x-q,y-q},Finset.card_eq_three.mpr ⟨_,_,_,h1,h2,h3,rfl⟩,
      ⟨-q,by simp,by omega⟩,(triple_iff ..).mpr hc⟩

/-- The largest range attainable by *any* three-element integer set containing
a negative number, expressed using exactly 60k-1 summands from that set. -/
theorem exceptional_exact_finset (k : ℤ) (hk : 1 ≤ k) :
    IsGreatest {R : ℤ | Achievable (60*k-1) R} (classicalRange k-deficit k) := by
  simp_rw [achievable_iff]
  exact exceptional_exact k hk


set_option maxHeartbeats 900000 in
/-- Full classification of maximizing sets, in the original set and list language. -/
theorem exceptional_extremal_sets {A : Finset ℤ} {k : ℤ} (hk : 1 ≤ k)
    (hcard : A.card=3) (hneg : ∃ a ∈ A, a < 0) :
    (∀ n : ℤ, 0 ≤ n → n ≤ classicalRange k - deficit k → ExactSum A (60*k-1) n) ↔
    (¬7 ∣ k ∧ A={-3,4,30*k-3}) ∨
    (7 ∣ k ∧ (A={-10*k,10*k+2,20*k-1} ∨ (¬11 ∣ k ∧ A={-5,6,30*k-5}))) := by
  constructor
  · intro hc
    obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_triple hcard
    obtain ⟨z,hz,hzneg⟩ := hneg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    have ha : 0 < -a := by rcases hz with rfl|rfl|rfl <;> omega
    have hb : 0 < b-a := by omega
    have hy : b-a < c-a := by omega
    have H := (extremizers_iff hk ha hb hy).mp ((triple_iff ..).mp (by simpa using hc))
    rcases H with ⟨h,h1,h2,h3⟩ | ⟨h,(⟨h1,h2,h3⟩|⟨h11,h1,h2,h3⟩)⟩
    · left
      exact ⟨h,by rw [show a = -3 by omega, show b=4 by omega, show c=30*k-3 by omega]⟩
    · right
      exact ⟨h,Or.inl (by rw [show a = -10*k by omega, show b=10*k+2 by omega, show c=20*k-1 by omega])⟩
    · right
      exact ⟨h,Or.inr ⟨h11,by rw [show a = -5 by omega, show b=6 by omega, show c=30*k-5 by omega]⟩⟩
  · rintro (⟨h,rfl⟩|⟨h,(rfl|⟨h11,rfl⟩)⟩)
    · have H := (extremizers_iff (q:=3) (x:=7) (y:=30*k) hk (by decide) (by decide) (by omega)).mpr
          (Or.inl ⟨h,rfl,rfl,rfl⟩)
      exact (triple_iff ..).mpr H
    · have H := (extremizers_iff (q:=10*k) (x:=20*k+2) (y:=30*k-1) hk (by omega) (by omega) (by omega)).mpr
          (Or.inr ⟨h,Or.inl ⟨rfl,rfl,rfl⟩⟩)
      have h1 : -(10*k) = -10*k := by ring
      have h2 : 20*k+2-10*k = 10*k+2 := by ring
      have h3 : 30*k-1-10*k = 20*k-1 := by ring
      simpa only [h1,h2,h3] using (triple_iff ..).mpr H
    · have H := (extremizers_iff (q:=5) (x:=11) (y:=30*k) hk (by decide) (by decide) (by omega)).mpr
          (Or.inr ⟨h,Or.inr ⟨h11,rfl,rfl,rfl⟩⟩)
      exact (triple_iff ..).mpr H


end Stamp

end NHLocal
