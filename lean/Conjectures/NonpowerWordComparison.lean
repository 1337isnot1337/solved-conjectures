import Conjectures.NonpowerWordCollisions

/-! Comparison of general bounded tests, directly through their maximum
on a color fiber. This gives an expectation bound without choosing a coupling
of the two random lists or assuming independence for any pulled-back marks. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {V C I : Type*}

/-- On a match with distinct colors the statistic changes by at most η. -/
def ColorStable (c : V → C) (F : (I → V) → (I → V) → ℝ) (η : ℝ) : Prop :=
  ∀ x y u v, c ∘ x = c ∘ u → c ∘ y = c ∘ v →
    Function.Injective (bothRows (c ∘ x) (c ∘ y)) → |F x y - F u v| ≤ η

variable [Fintype I] [Fintype V]

theorem color_envelope {c : V → C} {F : (I → V) → (I → V) → ℝ} {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hF : ∀ x y, |F x y| ≤ M) (h : ColorStable c F η) :
    ∃ H : (I → C) → (I → C) → ℝ, (∀ r s, |H r s| ≤ M) ∧
      (∀ x y, F x y ≤ H (c ∘ x) (c ∘ y)) ∧
      (∀ x y, H (c ∘ x) (c ∘ y) ≤ F x y + η +
        2 * M * (if ¬ Function.Injective (bothRows (c ∘ x) (c ∘ y)) then 1 else 0)) := by
  have point (r s : I → C) : ∃ m : ℝ, |m| ≤ M ∧
      ∀ x y, c ∘ x = r → c ∘ y = s → F x y ≤ m ∧
        m ≤ F x y + η + 2 * M * (if ¬ Function.Injective (bothRows r s) then 1 else 0) := by
    let A := univ.filter (fun p : (I → V) × (I → V) => c ∘ p.1 = r ∧ c ∘ p.2 = s)
    by_cases ha : A.Nonempty
    · obtain ⟨⟨u,v⟩,hm,hmax⟩ := exists_max_image A (fun p => F p.1 p.2) ha
      obtain ⟨hu,hv⟩ := (mem_filter.mp hm).2
      refine ⟨F u v,hF u v,?_⟩
      rintro x y rfl rfl
      refine ⟨hmax (x,y) (mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩),?_⟩
      split
      · have hi := (abs_le.mp (hF u v)).2
        have lo := (abs_le.mp (hF x y)).1
        linarith
      · next hinj =>
        have hi := (abs_sub_le_iff.mp (h x y u v hu.symm hv.symm (not_not.mp hinj))).2
        linarith
    · refine ⟨0, by simpa using hM, ?_⟩
      intro x y hx hy
      exact (ha ⟨(x,y), mem_filter.mpr ⟨mem_univ _,hx,hy⟩⟩).elim
  choose H hbound hpoint using point
  exact ⟨H,hbound,fun x y => (hpoint _ _ x y rfl rfl).1,
    fun x y => (hpoint _ _ x y rfl rfl).2⟩

def pairMean {X : Type*} [Fintype X] (F : X → X → ℝ) : ℝ :=
  uniformMean (fun x => uniformMean (F x))

theorem pairMean_mono {X : Type*} [Fintype X] {F G : X → X → ℝ}
    (h : ∀ x y, F x y ≤ G x y) : pairMean F ≤ pairMean G :=
  mean_mono fun x => mean_mono (h x)

theorem pairMean_add_cost {X : Type*} [Fintype X] [Nonempty X] (F G : X → X → ℝ) (a b : ℝ) :
    pairMean (fun x y => F x y + a + b * G x y) = pairMean F + a + b * pairMean G := by
  simp only [pairMean, mean_add, mean_const, mean_smul]

theorem pairMean_neg {X : Type*} [Fintype X] (F : X → X → ℝ) :
    pairMean (fun x y => -F x y) = -pairMean F := by
  simp only [pairMean, mean_neg]

variable {n : ℕ} [NeZero n] [Nonempty V] [Fintype C]

/-- Color fibers on the independent side alone pay for the exceptional event. -/
theorem one_sided_comparison (w : Fin n → Bool) (g : Bool → Equiv.Perm V)
    {c : V → C} {F : (Fin n → V) → (Fin n → V) → ℝ} {M η β : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hb : 0 ≤ β) (hc : Thin c β)
    (hF : ∀ x y, |F x y| ≤ M) (hs : ColorStable c F η) :
    pairMean (fun u v => F (cutRow w g u) (cutRow w g v)) - pairMean F ≤
      η + 2 * M * ((2 * (n : ℝ))^2 * β) + 4 * M * phaseDistance (empirical (phaseArray w g c)) 0 := by
  obtain ⟨H,hH,hlo,hhi⟩ := color_envelope hM hη hF hs
  let A := pairMean (fun u v => H (phaseArray w g c u) (phaseArray w g c v))
  let D := pairMean (fun x y : Fin n → V => H (c ∘ x) (c ∘ y))
  let T := fun x y : Fin n → V =>
    if ¬ Function.Injective (bothRows (c ∘ x) (c ∘ y)) then (1 : ℝ) else 0
  have h1 : pairMean (fun u v => F (cutRow w g u) (cutRow w g v)) ≤ A :=
    pairMean_mono fun u v => hlo (cutRow w g u) (cutRow w g v)
  have h2 : A - D ≤ 4 * M * phaseDistance (empirical (phaseArray w g c)) 0 :=
    (abs_le.mp (phase_pair_test w g c H hH)).2
  have h3 : D ≤ pairMean (fun x y => F x y + η + 2 * M * T x y) :=
    pairMean_mono hhi
  rw [pairMean_add_cost] at h3
  have h4 : pairMean T ≤ (2 * (n : ℝ))^2 * β := by
    simpa only [Fintype.card_fin, pairMean, T] using both_collisions (I := Fin n) hb hc
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)]

/-- Replace both rows of dependent marks by independent marks in a bounded
observable. The term with β is only a collision bound for the independent rows. -/
theorem cut_comparison (w : Fin n → Bool) (g : Bool → Equiv.Perm V)
    {c : V → C} {F : (Fin n → V) → (Fin n → V) → ℝ} {M η β : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hb : 0 ≤ β) (hc : Thin c β)
    (hF : ∀ x y, |F x y| ≤ M) (hs : ColorStable c F η) :
    |pairMean (fun u v => F (cutRow w g u) (cutRow w g v)) - pairMean F| ≤
      η + 2 * M * ((2 * (n : ℝ))^2 * β) + 4 * M * phaseDistance (empirical (phaseArray w g c)) 0 := by
  refine abs_sub_le_iff.mpr ⟨one_sided_comparison w g hM hη hb hc hF hs,?_⟩
  have hn (x y) : |-F x y| ≤ M := by rw [abs_neg]; exact hF x y
  have hs' : ColorStable c (fun x y => -F x y) η := by
    intro x y u v hx hy hi
    rw [neg_sub_neg, abs_sub_comm]
    exact hs x y u v hx hy hi
  have hm := one_sided_comparison w g hM hη hb hc hn hs'
  rwa [pairMean_neg, pairMean_neg, neg_sub_neg] at hm

end
end FerayNonpower
