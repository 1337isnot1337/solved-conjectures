import HookSix
import HookSevenCases
import Mathlib.Data.List.Dedup

/-!
# BKS 8.1 with at most seven cells off a row or column

The exceptions at exactly seven are one rectangle, one transpose
of a member of the (L,2,2) family, and six sporadic shapes in their
applicable orientations.
-/

namespace HookAudit.Seven
open Sporadic Cells

def listed (L : ℕ) (t : Shape) :=
  (t = [7] ∧ L ∈ [7,9,11]) ∨
  (t = [5,2] ∧ L ∈ [5]) ∨
  (t = [5,1,1] ∧ L ∈ [5]) ∨
  (t = [3,2,2] ∧ L ∈ [3,5]) ∨
  (t = [3,1,1,1,1] ∧ L ∈ [3])

private theorem cases7 (t : Shape) (eq : t.sum = 7) (pos : ∀ i ∈ t, 0 < i)
    (shape : t.Pairwise (· ≥ ·)) :
    t = [7] ∨ t = [6,1] ∨ t = [5,2] ∨ t = [5,1,1] ∨
    t = [4,3] ∨ t = [4,2,1] ∨ t = [4,1,1,1] ∨ t = [3,3,1] ∨
    t = [3,2,2] ∨ t = [3,2,1,1] ∨ t = [3,1,1,1,1] ∨ t = [2,2,2,1] ∨
    t = [2,2,1,1,1] ∨ t = [2,1,1,1,1,1] ∨ t = [1,1,1,1,1,1,1] := by
  rcases t with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,_ | ⟨h,l⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at eq pos shape ⊢ <;> omega

private theorem exception (L : ℕ) (t : Shape) (h : listed L t) :
    ¬Unimodal (limit (L::t)) (distribution (diagram (L::t))) := by
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;>
    first
    | exact Cells.exceptions.2.2 _ (by decide +kernel)
    | rw [Formula.check (by decide) (Limits.Range.small (by decide))]; decide +kernel

/-- For steps from two through the midpoint, record the index and
the size of each fall. A fall of size zero is a tie. -/
def stalls : List (Shape × List (ℕ × ℕ)) :=
  [([7,7],[(3,0),(5,0),(7,0),(9,0),(11,0),(13,1),(15,0),(17,1),(19,2),(21,2)]),
   ([8,7],[(2,0)]), ([9,7],[(3,0),(27,1)]), ([11,7],[(35,3)]), ([15,7],[(49,0)]),
   ([5,5,2],[(17,1)]), ([7,5,2],[(25,0)]),
   ([5,5,1,1],[(17,1)]), ([7,5,1,1],[(25,0)]),
   ([4,4,3],[(15,0)]), ([4,4,1,1,1],[(15,0)]),
   ([3,3,3,1],[(11,0)]), ([5,3,3,1],[(19,0)]),
   ([3,3,2,2],[(3,0),(9,0),(11,1)]), ([5,3,2,2],[(19,1)]),
   ([3,3,1,1,1,1],[(9,0),(11,1)]), ([2,2,2,2,1],[(2,0),(5,0),(7,0),(8,0)]),
   ([2,2,2,1,1,1],[(4,0),(7,0)]), ([3,2,2,1,1,1],[(11,0)]),
   ([2,2,1,1,1,1,1],[(3,0),(5,0),(6,0)]), ([4,2,1,1,1,1,1],[(13,0)]),
   ([2,1,1,1,1,1,1,1],[(2,0),(3,0)]), ([3,1,1,1,1,1,1,1],[(3,0),(5,0),(7,0)]),
   ([4,1,1,1,1,1,1,1],[(10,0)]), ([5,1,1,1,1,1,1,1],[(13,0)]),
   ([7,1,1,1,1,1,1,1],[(21,0)]), ([11,1,1,1,1,1,1,1],[(35,0)])]

/-- With one or two distinct row lengths the first step drops or ties.
For later steps all non-increases occur below length sixteen. -/
def fall (L : ℕ) (t : Shape) (k : ℕ) : Option ℕ :=
  if k = 1 then
    let n := (L::t).dedup.length
    if n ≤ 2 then some (2-n) else none
  else if L < 16 then ((stalls.lookup (L::t)).getD []).lookup k else none

/-- An unlisted step rises. A listed step falls by exactly its entry. -/
def Step (v : Option ℕ) (x : ℤ) : Prop :=
  match v with
  | none => 0 < x
  | some j => x = -(j:ℤ)

instance (v : Option ℕ) (x : ℤ) : Decidable (Step v x) := by
  cases v <;> unfold Step <;> infer_instance

private def smallSteps (u : Case) : Prop :=
  ∀ l : Fin 16, u.least ≤ l.val →
    ∀ k : Fin (u.deg l.val / 2 + 1), 1 ≤ k.val →
      Step (fall l.val u.t k.val) (factors (u.num l.val) u.c.value k.val / u.c.scale)

private instance (u : Case) : Decidable (smallSteps u) := by
  unfold smallSteps
  infer_instance

private theorem exact7 : smallSteps p7 := by decide +kernel
private theorem exact61 : smallSteps p61 := by decide +kernel
private theorem exact52 : smallSteps p52 := by decide +kernel
private theorem exact511 : smallSteps p511 := by decide +kernel
private theorem exact43 : smallSteps p43 := by decide +kernel
private theorem exact421 : smallSteps p421 := by decide +kernel
private theorem exact4111 : smallSteps p4111 := by decide +kernel
private theorem exact331 : smallSteps p331 := by decide +kernel
private theorem exact322 : smallSteps p322 := by decide +kernel
private theorem exact3211 : smallSteps p3211 := by decide +kernel
private theorem exact31111 : smallSteps p31111 := by decide +kernel
private theorem exact2221 : smallSteps p2221 := by decide +kernel
private theorem exact22111 : smallSteps p22111 := by decide +kernel
private theorem exact211111 : smallSteps p211111 := by decide +kernel
private theorem exact1111111 : smallSteps p1111111 := by decide +kernel

private theorem certificate (L : ℕ) (t : Shape) (eq : t.sum = 7) (pos : ∀ i ∈ t, 0 < i)
    (p : (L::t).Pairwise (· ≥ ·)) :
    ∃ u, Ready u ∧ t = u.t ∧ u.least ≤ L ∧ smallSteps u ∧ (listed L t ↔ L ∈ u.exc) := by
  rcases cases7 t eq pos (List.pairwise_cons.mp p).2 with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ready7,rfl,by change 7 ≤ L; simp at p; omega,exact7,
      by simp [listed,p7]⟩
  · exact ⟨_,ready61,rfl,by change 6 ≤ L; simp at p; omega,exact61,
      by simp [listed,p61]⟩
  · exact ⟨_,ready52,rfl,by change 5 ≤ L; simp at p; omega,exact52,
      by simp [listed,p52]⟩
  · exact ⟨_,ready511,rfl,by change 5 ≤ L; simp at p; omega,exact511,
      by simp [listed,p511]⟩
  · exact ⟨_,ready43,rfl,by change 4 ≤ L; simp at p; omega,exact43,
      by simp [listed,p43]⟩
  · exact ⟨_,ready421,rfl,by change 4 ≤ L; simp at p; omega,exact421,
      by simp [listed,p421]⟩
  · exact ⟨_,ready4111,rfl,by change 4 ≤ L; simp at p; omega,exact4111,
      by simp [listed,p4111]⟩
  · exact ⟨_,ready331,rfl,by change 3 ≤ L; simp at p; omega,exact331,
      by simp [listed,p331]⟩
  · exact ⟨_,ready322,rfl,by change 3 ≤ L; simp at p; omega,exact322,
      by simp [listed,p322]⟩
  · exact ⟨_,ready3211,rfl,by change 3 ≤ L; simp at p; omega,exact3211,
      by simp [listed,p3211]⟩
  · exact ⟨_,ready31111,rfl,by change 3 ≤ L; simp at p; omega,exact31111,
      by simp [listed,p31111]⟩
  · exact ⟨_,ready2221,rfl,by change 2 ≤ L; simp at p; omega,exact2221,
      by simp [listed,p2221]⟩
  · exact ⟨_,ready22111,rfl,by change 2 ≤ L; simp at p; omega,exact22111,
      by simp [listed,p22111]⟩
  · exact ⟨_,ready211111,rfl,by change 2 ≤ L; simp at p; omega,exact211111,
      by simp [listed,p211111]⟩
  · exact ⟨_,ready1111111,rfl,by change 1 ≤ L; simp at p; omega,exact1111111,
      by simp [listed,p1111111]⟩

private theorem test (L : ℕ) (t : Shape) (eq : t.sum = 7) (pos : ∀ i ∈ t, 0 < i)
    (p : (L::t).Pairwise (· ≥ ·)) :
    Unimodal (limit (L::t)) (distribution (diagram (L::t))) ↔ ¬listed L t := by
  refine ⟨fun a b => exception L t b a,?_⟩
  intro h
  obtain ⟨u,ready,rfl,lo,_,e⟩ := certificate L t eq pos p
  exact up ready lo (fun m => h (e.mpr m))

def exceptional (L : ℕ) (t : Shape) : Prop :=
  ((Thin.listedTail L t ∨ Five.listed L t) ∨ Six.listed L t) ∨ listed L t

/-- For every size and either orientation, the distribution is
unimodal if and only if the shape is outside the stated list. -/
theorem classification (L : ℕ) (lo : 1 ≤ L) (t : Shape) (small : t.sum ≤ 7)
    (pos : ∀ i ∈ t, 0 < i) (shape : (L::t).Pairwise (· ≥ ·)) :
    (Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) ↔ ¬exceptional L t) ∧
    (Unimodal (limit (L :: t)) (distribution (transposed (diagram (L :: t)))) ↔
      ¬exceptional L t) := by
  rw [Thin.mirror _ shape,and_self]
  unfold exceptional
  by_cases few : t.sum ≤ 6
  · have h : ¬listed L t := by
      rintro (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;> simp at few
    rw [or_iff_left h]
    exact (Six.classification L lo t few pos shape).1
  have h : ¬((Thin.listedTail L t ∨ Five.listed L t) ∨ Six.listed L t) := by
    rintro (((⟨_,rfl⟩|⟨rfl,_⟩|⟨_,rfl|rfl|rfl⟩)|(⟨rfl,_⟩|⟨_,rfl|rfl⟩))|
      (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩)) <;> simp at few
  rw [or_iff_right h]
  exact test L t (by omega) pos shape

open Formula Rows

/-- The initial comparison, strict rise from step two, and symmetry. -/
def Strong (t : Shape) (D : ℕ) (f : Seq) : Prop :=
  f 0 = 1 ∧ f 0 ≤ f 1 ∧ (f 1 = f 0 ↔ flat t) ∧
    (∀ k, 2 ≤ k → k ≤ D/2 → f (k-1) < f k) ∧ ∀ k ≤ D, f k = f (D-k)

private theorem congruent {t : Shape} {D : ℕ} {f g : Seq} (two : 2 ≤ D)
    (h : Strong t D f) (eq : ∀ i ≤ D, g i = f i) : Strong t D g := by
  obtain ⟨a,b,c,d,s⟩ := h
  unfold Strong
  rw [eq 0 (by omega),eq 1 (by omega)]
  refine ⟨a,b,c,?_,?_⟩
  · intro k hk le
    rw [eq (k-1) (by omega),eq k (by omega)]
    exact d k hk le
  · intro k hk
    rw [eq k hk,eq (D-k) (by omega)]
    exact s k hk

private theorem symmetry {a : Shape} (p : a.Pairwise (· ≥ ·)) :
    ∀ i ≤ degreeOf a, shifted a (shift a) i = shifted a (shift a) (degreeOf a-i) := by
  apply Families.symmetric (normalized (decreasing p)).2 (hooks_pos _)
    (by simp [hooks_length,numbers]) (degree_exact (decreasing p)).1
  exact ⟨limit a,fun i hi => beyond a _ (by omega : limit a < i+shift a)⟩

private theorem sameAt {a : Shape} (p : a.Pairwise (· ≥ ·)) (i : ℕ) (hi : i ≤ degreeOf a) :
    columnCoefficients a (i+(limit a-(shift a+degreeOf a))) = shifted a (shift a) i := by
  have cap := (degree_exact (decreasing p)).2.2
  have index (N d b j : ℕ) (jle : j ≤ d) (ok : d+b ≤ N) :
      N-(d-j+b) = j+(N-(b+d)) := by omega
  have m := Rows.reflect a (degreeOf a-i+shift a)
    (le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _) cap)
  rw [index (limit a) (degreeOf a) (shift a) i hi cap] at m
  exact m.symm.trans (symmetry p i hi).symm

/-- For all seven-cell tails the sharp uniform threshold for strict
increase from the second comparison through the midpoint is L = 16.
The coefficient at the first step can tie exactly for the single
row and single column tails. -/
theorem strict (L : ℕ) (long : 16 ≤ L) (t : Shape) (size : t.sum = 7)
    (pos : ∀ i ∈ t, 0 < i) (p : (L::t).Pairwise (· ≥ ·)) :
    let a := L::t
    let s := shift a
    let D := degreeOf a
    Strong t D (fun i => distribution (diagram a) (i+s)) ∧
      Strong t D (fun i => distribution (transposed (diagram a)) (i+(limit a-(s+D)))) := by
  obtain ⟨u,ready,rfl,lo,_,_⟩ := certificate L t size pos p
  have good : L ∉ u.exc := fun m => (not_lt.mpr long) (ready.detail.2.1 L m)
  obtain ⟨degree,form⟩ := equation ready lo p
  let a := L::u.t
  let D := degreeOf a
  let s := shift a
  let f := shifted a s
  have two : 2 ≤ D := by
    have hi := ready.valid.bounds.2.1
    unfold Curve.s at hi
    change 2 ≤ degreeOf (L::u.t)
    rw [degree,Case.deg,List.sum_cons]
    omega
  have sym := symmetry p
  have strong : Strong u.t D f := by
    have f0 : f 0 = 1 := by
      change coefficients a (0+s) = 1
      rw [zero_add]
      exact unit_coeff p
    have d : D = u.deg L := degree
    have inc := (signs ready lo good f form 1 (by omega)).1
    rw [diff,ite_eq_left (by decide),Nat.sub_self] at inc
    have r := rise ready long f form
    exact ⟨f0,sub_nonneg.mp inc,r.1,fun k hk le => r.2 k hk (by omega),sym⟩
  dsimp only
  rw [original p,reflected p]
  refine ⟨strong,congruent two strong ?_⟩
  exact sameAt p

private def accum (f : Seq) : ℕ → ℤ
  | 0 => f 0
  | k+1 => accum f k + f (k+1)

private theorem count_scaled {u : Case} (ready : Ready u) (L : ℕ) (f : Seq)
    (form : factors (1::u.c.H) f = factors (u.num L) start) (k : ℕ) :
    accum (factors (u.num L) u.c.value) k = u.c.scale * f k := by
  induction k with
  | zero => rw [accum,← scaled ready f form]; simp [diff]
  | succ k ih =>
    rw [accum,ih,← scaled ready f form,diff,ite_eq_left (by omega),Nat.add_sub_cancel]
    ring

/-- At L=15 the two-row shape ties at the final comparison. -/
theorem sharp :
    degreeOf [15,7] = 98 ∧
    distribution (diagram [15,7]) (48+shift [15,7]) = 2721 ∧
    distribution (diagram [15,7]) (49+shift [15,7]) = 2721 := by
  obtain ⟨d,eq⟩ := equation (L := 15) ready7 (by decide) (by decide)
  refine ⟨d.trans (by decide +kernel),?_⟩
  rw [original (by decide : [15,7].Pairwise (· ≥ ·))]
  have h := scaled ready7 _ eq 49
  have z : factors (p7.num 15) p7.c.value 49 = 0 := by decide +kernel
  rw [z] at h
  have e := (mul_eq_zero.mp h).resolve_left (ne_of_gt ready7.valid.bounds.2.2.1)
  rw [diff,ite_eq_left (by decide)] at e
  have q := count_scaled ready7 15 _ eq 48
  have c : accum (factors (p7.num 15) p7.c.value) 48 = p7.c.scale * 2721 := by decide +kernel
  have a := mul_left_cancel₀ (ne_of_gt ready7.valid.bounds.2.2.1) (q.symm.trans c)
  exact ⟨a,(sub_eq_zero.mp e).trans a⟩

private theorem first {L : ℕ} (long : 16 ≤ L) (t : Shape) (size : t.sum = 7)
    (pos : ∀ i ∈ t, 0 < i) (ord : t.Pairwise (· ≥ ·)) :
    fall L t 1 = if flat t then some 0 else none := by
  have o := cases7 t size pos ord
  have h : L ∉ t := by
    rcases o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp <;> omega
  simp only [fall,ite_true,List.dedup_cons_of_notMem h,List.length_cons]
  rcases o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

/-- Exact location of all ties and decreases up to the midpoint,
including the size of each decrease, in either orientation. -/
theorem steps (L : ℕ) (t : Shape) (size : t.sum = 7) (pos : ∀ i ∈ t, 0 < i)
    (p : (L::t).Pairwise (· ≥ ·)) (k : ℕ) (hk : 1 ≤ k) (le : k ≤ degreeOf (L::t)/2) :
    let a := L::t
    let s := shift a
    let D := degreeOf a
    let f := fun i => distribution (diagram a) (i+s)
    let g := fun i => distribution (transposed (diagram a)) (i+(limit a-(s+D)))
    Step (fall L t k) (f k - f (k-1)) ∧ Step (fall L t k) (g k - g (k-1)) := by
  intro a s D f g
  have eq (i : ℕ) (hi : i ≤ degreeOf (L::t)) : g i = f i := by
    dsimp only [g,f,a]
    rw [original p,reflected p]
    exact sameAt p i hi
  rw [eq k (by omega),eq (k-1) (by omega),and_self]
  by_cases long : 16 ≤ L
  · have h : Strong t D f := (strict L long t size pos p).1
    by_cases e : k = 1
    · subst k
      rw [first long t size pos (List.pairwise_cons.mp p).2]
      by_cases z : flat t
      · rw [ite_eq_left z,Step,h.2.2.1.mpr z]
        simp
      rw [ite_eq_right z,Step]
      exact sub_pos.mpr (lt_of_le_of_ne h.2.1 fun e => z (h.2.2.1.mp e.symm))
    rw [fall,ite_eq_right e,ite_eq_right (not_lt.mpr long),Step]
    exact sub_pos.mpr (h.2.2.2.1 k (by omega) le)
  obtain ⟨u,ready,rfl,lo,short,_⟩ := certificate L t size pos p
  obtain ⟨degree,form⟩ := equation ready lo p
  rw [degree] at le
  have h := short ⟨L,by omega⟩ lo ⟨k,Nat.lt_succ_of_le le⟩ hk
  change Step (fall L u.t k) (factors (u.num L) u.c.value k / u.c.scale) at h
  rw [← scaled ready _ form, Int.mul_ediv_cancel_left _ (ne_of_gt ready.valid.bounds.2.2.1),
    diff,ite_eq_left hk] at h
  dsimp only [f,a]
  rw [original p]
  exact h

end HookAudit.Seven
