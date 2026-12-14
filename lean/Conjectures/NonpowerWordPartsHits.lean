import Conjectures.NonpowerWordPartsCuts

/-! A single size-biased hit on a finite multiset. Two residual lists of
equal total mass can be compared even when that mass is zero. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def hit (s : Parts) (f : ℝ → ℝ) := (s.map fun a => a * f a).sum

variable {s t : Parts} {f g : ℝ → ℝ} {c : ℝ}

theorem hit_cons (s : Parts) (a : ℝ) (f : ℝ → ℝ) :
    hit (a ::ₘ s) f = a * f a + hit s f := by simp [hit]

theorem hit_union (s t : Parts) (f : ℝ → ℝ) :
    hit (s+t) f = hit s f + hit t f := by simp [hit]

theorem hit_add (s : Parts) (f g : ℝ → ℝ) :
    hit s (fun a => f a + g a) = hit s f + hit s g := by
  simp only [hit,mul_add,Multiset.sum_map_add]

theorem hit_sub (s : Parts) (f g : ℝ → ℝ) :
    hit s (fun a => f a - g a) = hit s f - hit s g := by
  induction s using Multiset.induction_on with
  | empty => simp [hit]
  | @cons a s ih => rw [hit_cons,hit_cons,hit_cons,ih]; ring

theorem hit_scale (s : Parts) (c : ℝ) (f : ℝ → ℝ) :
    hit s (fun a => c * f a) = c * hit s f := by
  simp only [hit,mul_left_comm _ c,Multiset.sum_map_mul_left]

theorem hit_const (s : Parts) (c : ℝ) : hit s (fun _ => c) = s.sum * c := by
  induction s using Multiset.induction_on with
  | empty => simp [hit]
  | @cons a s ih => rw [hit_cons,ih,Multiset.sum_cons,add_mul]

theorem hit_congr (h : ∀ a ∈ s, f a = g a) : hit s f = hit s g := by
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => by rw [h a ha])

theorem hit_mono (hs : NonnegativeParts s) (h : ∀ a ∈ s, f a ≤ g a) : hit s f ≤ hit s g := by
  induction s using Multiset.induction_on with
  | empty => simp [hit]
  | @cons a s ih =>
    rw [hit_cons,hit_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (hs a (by simp)))
      (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
        (fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem hit_swap (s t : Parts) (f : ℝ → ℝ → ℝ) :
    hit s (fun a => hit t (f a)) = hit t (fun b => hit s (fun a => f a b)) := by
  induction s using Multiset.induction_on with
  | empty => simp [hit]
  | @cons a s ih => simp only [hit_cons,ih,hit_add,hit_scale]

theorem hit_pair_le (hs : NonnegativeParts s) (ht : NonnegativeParts t) (he : s.sum = t.sum)
    (h : ∀ a ∈ s, ∀ b ∈ t, f a - g b ≤ c) : hit s f - hit t g ≤ s.sum * c := by
  rcases hs.mass.eq_or_lt with h0|hp
  · have hz (x : Parts) (hx : NonnegativeParts x) (he' : x.sum = 0) (p : ℝ → ℝ) :
        hit x p = 0 := by
      have he'' : ∀ a ∈ x, a * p a = 0 := fun a ha => by
        rw [le_antisymm ((hx.bound ha).trans_eq he') (hx a ha),zero_mul]
      exact Multiset.sum_eq_zero (fun u hu => by
        obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hu
        exact he'' a ha)
    rw [hz s hs h0.symm,hz t ht (he.symm.trans h0.symm),← h0,zero_mul,sub_self]
  have hi (a : ℝ) (ha : a ∈ s) : s.sum * f a - hit t g ≤ s.sum * c := by
    have h' := hit_mono ht (f := fun b => f a - g b) (g := fun _ => c) (h a ha)
    rwa [hit_sub,hit_const,hit_const,← he] at h'
  have hu := hit_mono hs (f := fun a => s.sum * f a - hit t g) (g := fun _ => s.sum * c) hi
  rw [hit_sub,hit_scale,hit_const,hit_const,← mul_sub] at hu
  exact le_of_mul_le_mul_left hu hp


end
end FerayNonpower
