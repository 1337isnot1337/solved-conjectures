import Conjectures.JointWordBlocks

/-! A simultaneous color comparison for a vector of cuts. The error
budget is evaluated only in the independent model. In particular
collision estimates are never assumed for the dependent endpoints. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {X Y C : Type*} [Fintype X] [Fintype Y]
    {M D : ℝ} {p : X → C} {a : Y → X} {F cost : X → X → ℝ}

private theorem fiber_upper (hM : 0 ≤ M) (hf : ∀ x y, |F x y| ≤ M)
    (hc : ∀ x y u v, p x = p u → p y = p v → |F x y - F u v| ≤ cost x y)
    (he : ∀ H : C → C → ℝ, (∀ r s, |H r s| ≤ M) →
      |pairMean (fun u v => H (p (a u)) (p (a v))) -
        pairMean (fun x y => H (p x) (p y))| ≤ D) :
    pairMean (fun u v => F (a u) (a v)) - pairMean F ≤ pairMean cost + D := by
  have env (r s : C) : ∃ m : ℝ, |m| ≤ M ∧ ∀ x y, p x = r → p y = s →
      F x y ≤ m ∧ m ≤ F x y + cost x y := by
    let A := univ.filter fun z : X × X => p z.1 = r ∧ p z.2 = s
    by_cases ha : A.Nonempty
    · obtain ⟨⟨u,v⟩,hm,hmax⟩ := exists_max_image A (fun z => F z.1 z.2) ha
      obtain ⟨hu,hv⟩ := (mem_filter.mp hm).2
      refine ⟨F u v,hf u v,?_⟩
      rintro x y rfl rfl
      refine ⟨hmax (x,y) (mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩),?_⟩
      have h := (abs_sub_le_iff.mp (hc x y u v hu.symm hv.symm)).2
      linarith
    · refine ⟨0,by simpa using hM,?_⟩
      intro x y hx hy
      exact (ha ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hx,hy⟩⟩).elim
  choose H hH hx using env
  have ha := pairMean_mono fun u v => (hx _ _ (a u) (a v) rfl rfl).1
  have hb := pairMean_mono fun x y => (hx _ _ x y rfl rfl).2
  have hd := (abs_le.mp (he H hH)).2
  have hs : pairMean (fun x y => F x y + cost x y) = pairMean F + pairMean cost := by
    simp only [pairMean,mean_add]
  rw [hs] at hb
  linarith only [ha,hb,hd]

theorem fiber_transfer (hM : 0 ≤ M) (hf : ∀ x y, |F x y| ≤ M)
    (hc : ∀ x y u v, p x = p u → p y = p v → |F x y - F u v| ≤ cost x y)
    (he : ∀ H : C → C → ℝ, (∀ r s, |H r s| ≤ M) →
      |pairMean (fun u v => H (p (a u)) (p (a v))) -
        pairMean (fun x y => H (p x) (p y))| ≤ D) :
    |pairMean (fun u v => F (a u) (a v)) - pairMean F| ≤ pairMean cost + D := by
  refine abs_sub_le_iff.mpr ⟨fiber_upper hM hf hc he,?_⟩
  have hn (x y) : |-F x y| ≤ M := by rw [abs_neg]; exact hf _ _
  have hh := fiber_upper hM hn (fun x y u v hx hy => by
    rw [neg_sub_neg,abs_sub_comm]; exact hc x y u v hx hy) he
  rwa [pairMean_neg,pairMean_neg,neg_sub_neg] at hh


end
end FerayNonpower.Joint
