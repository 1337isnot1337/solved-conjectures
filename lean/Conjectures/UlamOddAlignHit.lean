import Conjectures.UlamOddAlignLaw

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {q : ℕ}
    {R : System V} {S e : Finset V} {f : V → V}

def hit (R : System V) (S e : Finset V) (f : V → V) := S ∪ e.image f ∈ R

theorem hit.read (R : System V) (S e : Finset V) :
    Reads e (hit R S e) := by
  intro f g h
  unfold hit
  rw [image_congr h]

theorem hit.full (r : Uniform q R) (sz : S.card + e.card = q) (h : hit R S e f) :
    Disjoint S (e.image f) ∧ Set.InjOn f ↑e := by
  have a := r _ h
  have b := card_union_le S (e.image f)
  have c : (e.image f).card ≤ e.card := card_image_le
  exact ⟨card_union_eq_card_add_card.mp (by omega),card_image_iff.mp (by omega)⟩

theorem hit.necessary (r : Uniform q R) (sz : S.card + e.card = q) (h : hit R S e f)
    {x : V} (m : x ∈ e) :
    (S ∪ (e.erase x).image f).card = q-1 ∧ f x ∉ S ∪ (e.erase x).image f := by
  obtain ⟨dis,inj⟩ := hit.full r sz h
  have sub : e.erase x ⊆ e := erase_subset _ _
  constructor
  · rw [card_union_of_disjoint (dis.mono_right (image_mono f sub)),
      card_image_of_injOn (inj.mono (show (↑(e.erase x) : Set V) ⊆ ↑e from sub)),
      card_erase_of_mem m]
    have := card_pos.mpr ⟨x,m⟩
    omega
  intro a
  rcases mem_union.mp a with t|t
  · exact disjoint_left.mp dis t (mem_image_of_mem _ m)
  obtain ⟨y,hy,k⟩ := mem_image.mp t
  exact (mem_erase.mp hy).1 (inj (sub hy) m k)

variable [Fintype V] [Nonempty V]

theorem hit_low (r : Uniform q R) (sz : S.card + e.card = q) :
    (codegree R S:ℝ)/(Fintype.card V:ℝ)^e.card ≤ prob (hit R S e) := by
  let T := R.filter fun a => S ⊆ a
  have sub (f : V → V) (h : S ∪ e.image f ∈ T) : hit R S e f := (mem_filter.mp h).1
  refine le_trans ?_ (prob_mono sub)
  rw [fibers_prob]
  have one (a) (h : a ∈ T) :
      1/(Fintype.card V:ℝ)^e.card ≤ prob (fun f : V → V => S ∪ e.image f = a) := by
    obtain ⟨ha,sa⟩ := mem_filter.mp h
    have eq : e.card = (a \ S).card := by
      rw [card_sdiff_of_subset sa,r _ ha]
      omega
    refine (force_image eq).trans (prob_mono ?_)
    intro f hf
    rw [hf,union_sdiff_of_subset sa]
  refine le_trans (le_of_eq ?_) (sum_le_sum one)
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  rfl

end
end Ulam.Odd.Align
