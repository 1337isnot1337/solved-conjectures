import Conjectures.Asides.Xkcd2529Join
import Mathlib.RingTheory.PowerSeries.Basic

/-! # A sum of footprints, with intersecting products set to zero -/

namespace MarbleWalk.Sweep
open Finset

def Tile := Multiset (Finset Point)
instance : AddCommMonoid Tile := inferInstanceAs (AddCommMonoid (Multiset (Finset Point)))

def mono (s : Finset Point) : Tile := ({s} : Multiset (Finset Point))
def raw (t : Tile) : Multiset (Finset Point) := t
instance : One Tile := ⟨mono ∅⟩
instance : Mul Tile := ⟨fun a b => (raw a).bind fun s =>
  (raw b).bind fun t => raw (if Disjoint s t then mono (s ∪ t) else 0)⟩

@[elab_as_elim] theorem tile_induct {P : Tile → Prop} (z : P 0)
    (h : ∀ s t, P t → P (mono s + t)) (t : Tile) : P t :=
  Multiset.induction z (fun a s e => by
    rw [← Multiset.singleton_add]
    exact h a s e) t

private theorem zeroLeft (t : Tile) : 0*t = 0 := by
  change (0 : Multiset (Finset Point)).bind _ = _
  simp
  rfl

private theorem zeroRight (t : Tile) : t*0 = 0 := by
  change (raw t).bind (fun _ => (0 : Multiset (Finset Point)).bind _) = _
  simp
  rfl

private theorem addLeft (a b c : Tile) : (a+b)*c = a*c + b*c := by
  change (raw a + raw b).bind _ = _
  rw [Multiset.add_bind]
  rfl

private theorem addRight (a b c : Tile) : a*(b+c) = a*b+a*c := by
  change (raw a).bind (fun _ => (raw b + raw c).bind _) = _
  simp only [Multiset.add_bind,Multiset.bind_add]
  rfl

theorem mono_mul (s t : Finset Point) :
    mono s * mono t = if Disjoint s t then mono (s ∪ t) else 0 := by
  change ({s} : Multiset (Finset Point)).bind (fun _ => ({t} : Multiset (Finset Point)).bind _) = _
  rw [Multiset.singleton_bind,Multiset.singleton_bind]
  rfl

private theorem comm (a b : Tile) : a*b=b*a := by
  induction a using tile_induct with
  | z => rw [zeroLeft,zeroRight]
  | h s a ih =>
    rw [addLeft,addRight,ih]
    congr 1
    clear ih
    induction b using tile_induct with
    | z => rw [zeroLeft,zeroRight]
    | h t b j =>
      rw [addLeft,addRight,j,mono_mul,mono_mul,union_comm]
      simp only [disjoint_comm (a := s)]

private theorem oneLeft (a : Tile) : 1*a=a := by
  induction a using tile_induct with
  | z => rw [zeroRight]
  | h s a ih =>
    rw [addRight,ih,show (1:Tile) = mono ∅ from rfl,mono_mul]
    simp

private theorem assocMono (s t u : Finset Point) :
    mono s * mono t * mono u = mono s * (mono t * mono u) := by
  rw [mono_mul s t,mono_mul t u]
  split_ifs <;> simp_all only [mono_mul,disjoint_union_left,disjoint_union_right,zeroLeft,zeroRight,
    true_and,and_true,false_and,and_false,ite_false,union_assoc]

private theorem assoc (a b c : Tile) : a*b*c = a*(b*c) := by
  induction a using tile_induct with
  | z => simp only [zeroLeft]
  | h s a ha =>
    rw [addLeft,addLeft,addLeft,ha]
    congr 1
    clear ha
    induction b using tile_induct with
    | z => rw [zeroRight,zeroLeft,zeroRight]
    | h t b hb =>
      rw [addRight,addLeft,addLeft,addRight,hb]
      congr 1
      clear hb
      induction c using tile_induct with
      | z => simp only [zeroRight]
      | h u c hc => rw [addRight,addRight (mono t),addRight,hc,assocMono]

instance : CommSemiring Tile where
  zero_mul := zeroLeft
  mul_zero := zeroRight
  mul_assoc := assoc
  one_mul := oneLeft
  mul_one a := (comm a _).trans (oneLeft a)
  left_distrib := addRight
  right_distrib := addLeft
  mul_comm := comm

end MarbleWalk.Sweep
