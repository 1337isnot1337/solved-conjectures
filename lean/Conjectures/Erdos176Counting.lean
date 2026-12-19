import Conjectures.Erdos176Moments

/-!
# Counting sign assignments with local constraints

Instead of invoking a probabilistic local lemma we count all assignments
satisfying the constraints supported on a subset. Swapping the coordinates
of a pair of assignments on a fixed set proves the product rule used in
the induction.
-/
namespace E176.Local
noncomputable section
open Finset
open scoped Classical

variable {α ι : Type} [Fintype α]

def assignments (P : (α → Bool) → Prop) : ℝ :=
  ∑ σ, if P σ then (1:ℝ) else 0

theorem assignments_nonneg (P : (α → Bool) → Prop) : 0 ≤ assignments P :=
  sum_nonneg fun _ _ => by split <;> norm_num

def exchange (U : Finset α) (p : (α → Bool) × (α → Bool)) :
    (α → Bool) × (α → Bool) :=
  (fun x => if x ∈ U then p.2 x else p.1 x,
   fun x => if x ∈ U then p.1 x else p.2 x)

theorem product (U : Finset α) {P Q : (α → Bool) → Prop}
    (hp : ∀ σ τ, (∀ x ∈ U, σ x = τ x) → P σ → P τ)
    (hq : ∀ σ τ, (∀ x ∉ U, σ x = τ x) → Q σ → Q τ) :
    assignments (fun σ => P σ ∧ Q σ) * 2^Fintype.card α = assignments P * assignments Q := by
  let e : ((α → Bool) × (α → Bool)) ≃ ((α → Bool) × (α → Bool)) :=
    Function.Involutive.toPerm (exchange U) (by
      intro p
      apply Prod.ext <;> funext x <;> by_cases hx : x ∈ U <;> simp [exchange,hx])
  let f := fun p : (α → Bool) × (α → Bool) => if P p.2 ∧ Q p.1 then (1:ℝ) else 0
  calc
    _ = ∑ p : (α → Bool) × (α → Bool), f (e p) := by
      rw [Fintype.sum_prod_type]
      unfold assignments
      rw [sum_mul]
      apply sum_congr rfl
      intro σ _
      have he (τ : α → Bool) : f (e (σ,τ)) = if P σ ∧ Q σ then (1:ℝ) else 0 := by
        have h₁ : ∀ x ∈ U, (e (σ,τ)).2 x = σ x := by
          intro x hx
          change (if x ∈ U then σ x else τ x) = _
          exact ite_eq_left hx
        have h₂ : ∀ x ∉ U, (e (σ,τ)).1 x = σ x := by
          intro x hx
          change (if x ∈ U then τ x else σ x) = _
          exact ite_eq_right hx
        have p : P (e (σ,τ)).2 ↔ P σ :=
          ⟨hp _ _ h₁, hp _ _ (fun x h => (h₁ x h).symm)⟩
        have q : Q (e (σ,τ)).1 ↔ Q σ :=
          ⟨hq _ _ h₂, hq _ _ (fun x h => (h₂ x h).symm)⟩
        simp only [f,p,q]
      simp [he,mul_comm]
    _ = ∑ p, f p := e.sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type,mul_comm]
      unfold assignments
      rw [sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      by_cases hp' : P τ <;> by_cases hq' : Q σ <;> simp [f,hp',hq']

variable (S : ι → Finset α) (bad : ι → (α → Bool) → Prop)

def good (U : Finset α) (σ : α → Bool) : Prop := ∀ e, S e ⊆ U → ¬bad e σ
def count (U : Finset α) := assignments (good S bad U)

omit [Fintype α] in
lemma away (e : ι) (U : Finset α) (σ τ : α → Bool) (he : ∀ x ∉ S e, σ x = τ x)
    (dep : ∀ i σ τ, (∀ x ∈ S i, σ x = τ x) → bad i σ → bad i τ)
    (h : good S bad (U \ S e) σ) : good S bad (U \ S e) τ := by
  intro i hi hi'
  exact h i hi (dep i τ σ (fun x hx => (he x (mem_sdiff.mp (hi hx)).2).symm) hi')

variable [Fintype ι]

def incident (U : Finset α) (x : α) := univ.filter fun i => x ∈ S i ∧ S i ⊆ U

theorem charge (U : Finset α) (x : α) (p : ι → ℝ)
    (dep : ∀ i σ τ, (∀ a ∈ S i, σ a = τ a) → bad i σ → bad i τ)
    (bound : ∀ i, assignments (bad i) ≤ p i * 2^Fintype.card α) :
    count S bad (U.erase x) ≤ count S bad U +
      ∑ i ∈ incident S U x, p i * count S bad (U \ S i) := by
  let F := fun i σ => bad i σ ∧ good S bad (U \ S i) σ
  have hF (i) : assignments (F i) ≤ p i * count S bad (U \ S i) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^Fintype.card α by positivity)
    rw [show F i = (fun σ => bad i σ ∧ good S bad (U \ S i) σ) from rfl,
      product (S i) (dep i) (fun σ τ h => away S bad i U σ τ h dep)]
    unfold count
    rw [mul_right_comm (p i)]
    exact mul_le_mul_of_nonneg_right (bound i) (assignments_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum (fun i _ => hF i)))
  unfold count assignments
  rw [sum_comm (s:=incident S U x), ← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hn (i : ι) (_ : i ∈ incident S U x) : 0 ≤ @ite ℝ (F i σ) (Classical.propDecidable _) 1 0 :=
    by split <;> norm_num
  have hs := sum_nonneg hn
  by_cases h : good S bad (U.erase x) σ
  · rw [ite_eq_left h]
    by_cases hu : good S bad U σ
    · rw [ite_eq_left hu]
      exact le_add_of_nonneg_right hs
    rw [ite_eq_right hu,zero_add]
    unfold good at hu
    push Not at hu
    obtain ⟨i,hi,hb⟩ := hu
    have hi' : x ∈ S i := by
      by_contra hne
      exact h i (fun a ha => mem_erase.mpr ⟨by rintro rfl; exact hne ha,hi ha⟩) hb
    have hf : F i σ := by
      refine ⟨hb,fun j hj => h j (fun a ha => ?_)⟩
      obtain ⟨hm,hn'⟩ := mem_sdiff.mp (hj ha)
      exact mem_erase.mpr ⟨by rintro rfl; exact hn' hi',hm⟩
    have hmem : i ∈ incident S U x := mem_filter.mpr ⟨mem_univ _,hi',hi⟩
    exact (ite_eq_left hf : (@ite ℝ (F i σ) (Classical.propDecidable _) 1 0) = 1).symm.le.trans
      (single_le_sum hn hmem)
  rw [ite_eq_right h]
  exact add_nonneg (by split <;> norm_num) hs

end
end E176.Local
