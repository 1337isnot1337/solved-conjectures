import Conjectures.Asides.Xkcd2529Motor

/-! # A coordinate for remembering earlier visits

Reflect and interchange coordinates so the direction has nonnegative
entries. The linear code has no aliases between a new piece and any
translate of a potential future piece. Their local coordinates lie in
the square of radius four. An alias would need a change of at least
nine in a coordinate which cannot decrease by more than eight.
-/

namespace MarbleWalk.Sweep
def alphabet : List Letter := [.here,.near,.tail,.one,.two,.three]
theorem in_alphabet (c : Letter) : c ∈ alphabet := by cases c <;> decide

def axes : List Axis := ([3,4] : List ℕ).attach.flatMap fun (n : {i : ℕ // i ∈ [3,4]}) =>
  (vectors n.val).attach.map fun (v : {p // p ∈ vectors n.val}) => ⟨n.val,v.val,n.property,v.property⟩
theorem in_axes (d : Axis) : d ∈ axes := by
  unfold axes
  refine List.mem_flatMap.mpr ⟨⟨_,d.gap⟩,List.mem_attach _ _,?_⟩
  exact List.mem_map.mpr ⟨⟨_,d.dir⟩,List.mem_attach _ _,rfl⟩

namespace Axis
variable (d : Axis)
def rot (p : Point) : Point :=
  let y := if d.v.2 < 0 then -p.2 else p.2
  if d.v.1 < d.v.2.natAbs then (y,p.1) else (p.1,y)

def inc := (10*(d.rot d.v).1 + 9*(d.rot d.v).2).toNat
def idx (p : Point) := (76+10*(d.rot p).1 + 9*(d.rot p).2).toNat
def localPt (p : Point) := (d.rot p).1.natAbs ≤ 4 ∧ (d.rot p).2.natAbs ≤ 4
instance (p : Point) : Decidable (d.localPt p) := by unfold localPt;infer_instance

theorem rot_pos : 0 ≤ (d.rot d.v).1 ∧ 0 ≤ (d.rot d.v).2 := by
  have h : ∀ a ∈ axes, 0 ≤ (a.rot a.v).1 ∧ 0 ≤ (a.rot a.v).2 := by decide +kernel
  exact h d (in_axes d)

theorem rot_add (p q : Point) : d.rot (p+q) = d.rot p + d.rot q := by
  unfold rot
  split_ifs <;> ext <;> simp <;> ring

theorem rot_inj : Function.Injective d.rot := by
  intro p q h
  unfold rot at h
  split_ifs at h <;> exact Prod.ext (by simp_all) (by simp_all)

theorem rot_along (i : ℕ) : d.rot (d.pos i) = along (d.rot d.v) i := by
  unfold rot pos along
  split_ifs <;> simp

theorem idx_spec {p : Point} (hp : d.localPt p) :
    (d.idx p : ℤ) = 76+10*(d.rot p).1 + 9*(d.rot p).2 := by
  unfold localPt at hp
  unfold idx
  omega

theorem digit {p q : Point} (hp : d.localPt p) (hq : d.localPt q) (a : ℕ) :
    d.pos a + q = p ↔ a*d.inc + d.idx q = d.idx p := by
  let u := (a:ℤ)*(d.rot d.v).1
  let v := (a:ℤ)*(d.rot d.v).2
  have hu : 0 ≤ u := mul_nonneg (by omega) d.rot_pos.1
  have hv : 0 ≤ v := mul_nonneg (by omega) d.rot_pos.2
  have hi : ((a*d.inc : ℕ) : ℤ) = 10*u+9*v := by
    rw [Nat.cast_mul,inc,Int.toNat_of_nonneg (by
      have := d.rot_pos
      omega)]
    unfold u v
    ring
  rw [← d.rot_inj.eq_iff,rot_add,rot_along,Prod.ext_iff,← Int.ofNat_inj,Nat.cast_add,hi,
    d.idx_spec hp,d.idx_spec hq]
  change u + (d.rot q).1 = (d.rot p).1 ∧ v + (d.rot q).2 = (d.rot p).2 ↔ _
  unfold localPt at hp hq
  constructor
  · rintro ⟨a,b⟩;omega
  intro e
  have h : (9:ℤ) ∣ (u + (d.rot q).1 - (d.rot p).1) :=
    ⟨(d.rot p).1-(d.rot q).1-u+(d.rot p).2-(d.rot q).2-v,by omega⟩
  omega

set_option maxHeartbeats 700000 in
theorem small_letter {c : Letter} {w : Path} (hw : w ∈ d.letters c) :
    w.Nodup ∧ ∀ p ∈ w, d.localPt p := by
  have h : ∀ a ∈ axes, ∀ t ∈ alphabet, ∀ u ∈ a.letters t,
      u.Nodup ∧ ∀ p ∈ u, a.localPt p := by decide +kernel
  exact h _ (in_axes d) _ (in_alphabet c) _ hw

end Axis
end MarbleWalk.Sweep
