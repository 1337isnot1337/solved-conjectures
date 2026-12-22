import Conjectures.Asides.Xkcd2529Classes
import Conjectures.Asides.Xkcd2529Fiber

/-! # Grouping the exact distribution by the set of marbles -/

namespace MarbleWalk.Grouping
open Finset Slots
open scoped Classical
noncomputable section

def sets (N k : ℕ) := (space (N*k)).image (beads N k)
def multiplicity (N k : ℕ) (s : Finset Point) :=
  ((space (N*k)).filter fun v => beads N k v = s).card

theorem histogram (N k h : ℕ) :
    count N k h = ∑ s ∈ sets N k with score s = h, multiplicity N k s := by
  unfold count sets multiplicity
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext w
  rw [mem_filter,mem_filter,mem_filter,maximum]
  exact and_congr_right fun hw => ⟨fun e => ⟨mem_image_of_mem _ hw,e⟩,fun h => h.2⟩

theorem displacement_bound {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (sets N k).card ≤ (N+1)^(2*k) := by
  induction k with
  | zero =>
    unfold sets
    exact card_image_le.trans_eq (by simp only [Nat.mul_zero,pow_zero,space_card];rfl)
  | succ k ih =>
    let F (z : Point × Finset Point) := insert z.1 (z.2.image (z.1+·))
    have hs : sets N (k+1) ⊆ (Perfect.classes N ×ˢ sets N k).image F := by
      intro s hs
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
      have he := mem_space.mp hw
      have h := he
      rw [Nat.mul_succ,Nat.add_comm] at h
      obtain ⟨a,b,ha,hb,rfl⟩ := cut h
      refine mem_image.mpr ⟨(tip a,beads N k b),mem_product.mpr
        ⟨Perfect.tip_class ha,mem_image_of_mem _ (mem_space.mpr hb)⟩,?_⟩
      rw [Nat.add_comm k] at he ⊢
      rw [beads_join hN (show SAW (N*1) a by simpa) hb he]
      simp [F,beads,marks,tip]
    apply (card_le_card hs).trans
    rw [Nat.mul_succ,pow_add,mul_comm]
    exact card_image_le.trans ((card_product _ _).trans_le (Nat.mul_le_mul (Perfect.classes_le N) ih))

theorem finite_bound {N : ℕ} (hN : 0 < N) (k r : ℕ) {b : ℝ} (hb : 18*r ≤ b) :
    ((sets N k).card:ℝ) ≤ (space (N*k)).card / (2:ℝ)^r +
      volume (N*k) (fun w => scan w (long N) 0 (N*k) < b) := by
  let n := N*k
  let s := space n
  let bad := s.filter fun w => scan w (long N) 0 n < b
  let good := (s \ bad).image (beads N k)
  have sub : sets N k ⊆ good ∪ bad.image (beads N k) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    by_cases h : w ∈ bad
    · exact mem_union_right _ (mem_image_of_mem _ h)
    exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hw,h⟩))
  have he : good.card * 2^r ≤ s.card := by
    calc
      _ = ∑ _ ∈ good, 2^r := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ x ∈ good, (s.filter fun w => beads N k w = x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        obtain ⟨hw,ne⟩ := mem_sdiff.mp hw
        have h : b ≤ scan w (long N) 0 n :=
          le_of_not_gt fun h => ne (mem_filter.mpr ⟨hw,h⟩)
        exact many hN (mem_space.mp hw) (hb.trans h)
      _ ≤ s.card := by rw [sum_card_fiberwise_eq_card_filter]; apply card_filter_le
  have hsub := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [volume_eq]
  have ho : ((sets N k).card:ℝ) ≤ good.card + (bad.card:ℝ) := by exact_mod_cast hsub
  apply ho.trans
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast he

end
end MarbleWalk.Grouping
