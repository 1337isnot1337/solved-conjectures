import Conjectures.Asides.Xkcd2529Ranks

/-! # Counting walks translated to a specified rank of their final marble -/

namespace MarbleWalk.Sweep.Axis
open Finset Perfect.Short
noncomputable section

variable (d : Axis) (s : Finset ℕ) (k i : ℕ)

def fits (w : Path) := ∀ p ∈ beads d.N k w, ∃ j ∈ s, d.pos i - tip w + p = d.pos j
instance fitsDec (w : Path) : Decidable (d.fits s k i w) := by unfold fits;infer_instance

def placed := (space (d.N*k)).filter (d.fits s k i)
def recordAt (w : Path) := ink (shift (d.pos i - tip w) w)
def stamp := ∑ w ∈ d.placed s k i, d.recordAt i w
def extra := ∑ w ∈ space d.N, ink (shift (d.pos i - tip w) w.tail)
def bare (_ : ℕ) : Tile := 1

theorem mem_placed {w : Path} :
    w ∈ d.placed s k i ↔ SAW (d.N*k) w ∧ d.fits s k i w := by simp [placed,mem_space]

theorem last_bead (w : Path) : tip w ∈ beads d.N (k+1) w := by simp [beads,marks,tip]

theorem first_stamp (hi : i ∈ s) : d.stamp s 1 i = d.track.mark i * d.extra i := by
  have hp : d.placed s 1 i = space d.N := by
    ext w
    simp only [mem_placed,mem_space,mul_one,and_iff_left_iff_imp]
    intro _
    simp only [fits,beads,marks,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
      mem_singleton,forall_eq]
    exact ⟨i,hi,sub_add_cancel _ (tip w)⟩
  rw [stamp,hp,extra,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  cases w with
  | nil => have := (mem_space.mp hw).1; simp at this
  | cons p w =>
    change ink (((d.pos i - p + p) :: shift (d.pos i - p) w)) =
      ink [d.pos i] * ink (shift (d.pos i - p) w)
    rw [sub_add_cancel,ink_cons]

abbrev Record := Σ _ : ℕ, Path × Path
def pieces : Finset Record :=
  s.sigma fun j => fromTo d.N (d.pos j) (d.pos i) ×ˢ d.placed s (k+1) j
def put (x : Record) : Path := join x.2.2 x.2.1

theorem mem_pieces {j : ℕ} {a b : Path} :
    (⟨j,b,a⟩ : Record) ∈ d.pieces s k i ↔ j ∈ s ∧ SAW d.N b ∧ d.pos j + tip b = d.pos i ∧
    SAW (d.N*(k+1)) a ∧ d.fits s (k+1) j a := by
  simp [pieces,fromTo_mem,mem_placed,and_assoc]

theorem put_ok (hi : i ∈ s) (x : Record) (hx : x ∈ d.pieces s k i)
    (hw : SAW (d.N*(k+2)) (put x)) : put x ∈ d.placed s (k+2) i := by
  rcases x with ⟨j,b,a⟩
  obtain ⟨_,hb,he,ha,hf⟩ := (d.mem_pieces s k i).mp hx
  refine (d.mem_placed _ _ _).mpr ⟨hw,?_⟩
  intro p hp
  change p ∈ beads d.N _ (join a b) at hp
  rw [beads_step d.positive ha hb hw,mem_insert] at hp
  unfold put
  change ∃ u ∈ s, d.pos i - tip (join a b) + p = d.pos u
  rw [join_tip _ hb]
  rcases hp with rfl|hp
  · exact ⟨i,hi,sub_add_cancel _ _⟩
  rw [show d.pos i - (tip a+tip b) = d.pos j - tip a by rw [← he];abel]
  exact hf p hp

theorem put_inj (x : Record) (hx : x ∈ d.pieces s k i)
    (y : Record) (hy : y ∈ d.pieces s k i) (h : put x = put y) : x = y := by
  rcases x with ⟨j,b,a⟩
  rcases y with ⟨q,v,u⟩
  obtain ⟨_,hb,he,_⟩ := (d.mem_pieces s k i).mp hx
  obtain ⟨_,hv,hg,_⟩ := (d.mem_pieces s k i).mp hy
  obtain ⟨rfl,rfl⟩ := join_injective hb hv h
  rw [d.unique (add_right_cancel (he.trans hg.symm))]

theorem put_onto {w : Path} (hw : w ∈ d.placed s (k+2) i) :
    ∃ x ∈ d.pieces s k i, put x = w := by
  obtain ⟨hw,hf⟩ := (d.mem_placed s _ i).mp hw
  obtain ⟨a,b,ha,hb,rfl⟩ := cut (show SAW (d.N*(k+1)+d.N) w by rw [← Nat.mul_succ]; exact hw)
  unfold fits at hf
  rw [beads_step d.positive ha hb hw,join_tip a hb] at hf
  obtain ⟨j,hj,he⟩ := hf (tip a) (mem_insert_of_mem (d.last_bead k a))
  refine ⟨⟨j,b,a⟩,(d.mem_pieces s k i).mpr ⟨hj,hb,?_,ha,?_⟩,rfl⟩
  · rw [← he];abel
  intro p hp
  rw [← he,add_sub_cancel_right]
  exact hf p (mem_insert_of_mem hp)

theorem step_stamp (hi : i ∈ s) : d.stamp s (k+2) i =
    d.track.mark i * ∑ j ∈ s, d.track.edge i j * d.stamp s (k+1) j := by
  let t := d.pieces s k i
  let good := fun x => (put x).Nodup
  have ok (x : Record) (hx : x ∈ t) : good x ↔ SAW (d.N*(k+2)) (put x) := by
    rcases x with ⟨j,b,a⟩
    obtain ⟨_,hb,_,ha,_⟩ := (d.mem_pieces s k i).mp hx
    rw [Nat.mul_succ,SAW]
    exact ⟨fun hn => ⟨join_length ha hb,join_chain ha hb,hn⟩,fun h => h.2.2⟩
  let u := fun x => d.recordAt i (put x)
  calc
    _ = ∑ x ∈ t.filter good, u x := by
      symm
      apply sum_bij (fun x _ => put x)
      · intro x hx
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        exact d.put_ok s k i hi x hx ((ok _ hx).mp h)
      · intro x hx y hy he
        exact d.put_inj s k i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 he
      · intro w hw
        obtain ⟨x,hx,rfl⟩ := d.put_onto s k i hw
        exact ⟨x,mem_filter.mpr ⟨hx,(ok _ hx).mpr ((d.mem_placed _ _ _).mp hw).1⟩,rfl⟩
      · exact fun _ _ => rfl
    _ = ∑ x ∈ t, u x := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split
      · rfl
      next h => exact (ink_bad fun ht => h ((shift_nodup _ _).mp ht)).symm
    _ = _ := by
      unfold t pieces
      rw [sum_sigma,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Track.symm]
      change _ = ink [d.pos i] * (interiors d.N (d.pos j) (d.pos i) * d.stamp s (k+1) j)
      rw [sum_product,interiors,sum_mul,mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [stamp,mul_sum,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      obtain ⟨hb,he⟩ := fromTo_mem.mp hb
      exact ink_join (a := a) d.positive hb _ _ he

end
end MarbleWalk.Sweep.Axis
