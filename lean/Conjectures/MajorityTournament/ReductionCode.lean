module

public import Conjectures.MajorityTournament.ReductionPlan

/-!
# Encoding a local tournament and its old colors

The graph number lists the upper triangle one column at a time. Color
numbers use base three. An initial global renaming of the colors is harmless.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Reduction
open Finset
open scoped Classical
variable {α : Type*}

theorem pack_digits (b n : ℕ) (hb : 0 < b) (f : ℕ → ℕ)
    (bound : ∀ i < n, f i < b) :
    ∃ z : ℕ, z < b^n ∧ ∀ i < n, digit b z i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0,by simp,by omega⟩
  | succ n ih =>
    obtain ⟨z,hz,eq⟩ := ih (fun i => f (i+1)) (fun i hi => bound (i+1) (by omega))
    have h := bound 0 (by omega)
    refine ⟨f 0 + b*z,?_,?_⟩
    · have hp := Nat.mul_le_mul_left b (show z+1 ≤ b^n from hz)
      rw [Nat.mul_succ] at hp
      rw [Nat.pow_succ,Nat.mul_comm (b^n)]
      omega
    intro i hi
    cases i with
    | zero => rw [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ j =>
      rw [digit, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h, Nat.zero_add]
      exact eq j (by omega)

theorem tria_mono {j k : ℕ} (h : j ≤ k) : tria j ≤ tria k := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    simp [this]
  | succ k ih =>
    by_cases e : j = k+1
    · simp [e]
    have := ih (by omega)
    rw [show tria (k+1) = tria k + k by rfl]
    omega

theorem pos_bound {i j k : ℕ} (h : i < j) (h' : j < k) :
    tria j + i < tria k := by
  have q := tria_mono h'
  rw [show tria (j+1) = tria j + j by rfl] at q
  omega

theorem pos_inj {i j k l : ℕ} (h : i < j) (h' : k < l)
    (he : tria j + i = tria l + k) : i = k ∧ j = l := by
  by_cases e : j < l
  · have := pos_bound h e
    omega
  by_cases g : l < j
  · have := pos_bound h' g
    omega
  have eq : j = l := by omega
  subst l
  omega

theorem pack_arc {V : Finset α} {G : α → α → Prop} (ht : Tournament V G)
    {n : ℕ} {v : ℕ → α} (mem : ∀ i < n, v i ∈ V)
    (inj : ∀ i < n, ∀ j < n, v i = v j → i = j) :
    ∃ a : ℕ, a < 2 ^ tria n ∧ ∀ i < n, ∀ j < n, G (v i) (v j) ↔ arc a i j = true := by
  let p := fun k => ∃ i j, i < j ∧ j < n ∧ tria j + i = k ∧ G (v i) (v j)
  let f := fun k => if p k then 1 else 0
  have hf : ∀ k < tria n, f k < 2 := by
    intro k _
    unfold f
    split <;> decide
  obtain ⟨a,ha,he⟩ := pack_digits 2 (tria n) (by decide) f hf
  have upper : ∀ i j, i < j → j < n →
      (G (v i) (v j) ↔ digit 2 a (tria j + i) = 1) := by
    intro i j hij hj
    rw [he _ (pos_bound hij hj)]
    have hh : p (tria j + i) ↔ G (v i) (v j) := by
      constructor
      · rintro ⟨u,w,huw,_,hw,h⟩
        obtain ⟨rfl,rfl⟩ := pos_inj huw hij hw
        exact h
      · exact fun hg => ⟨i,j,hij,hj,rfl,hg⟩
    simp [f,hh]
  refine ⟨a,ha,?_⟩
  intro i hi j hj
  by_cases h : i < j
  · simp [arc,h,upper i j h hj]
  by_cases h' : j < i
  · have nd : v i ≠ v j := fun e => (ne_of_gt h') (inj i hi j hj e)
    rw [ht.pair _ (mem i hi) _ (mem j hj) nd, upper j i h' hi]
    simp [arc,h,h']
  have e : i = j := by omega
  subst j
  simp [arc_self, ht.loopless _ (mem i hi)]

theorem valid_permute {V : Finset α} {G : α → α → Prop} {c : α → Color}
    (hc : Valid V G c) (f : Equiv.Perm Color) : Valid V G (f ∘ c) := by
  intro v hv
  have h := hc v hv
  simpa only [ValidAt,hits,Function.comp_apply,f.injective.eq_iff] using h

theorem normalize_colors (i j : Color) :
    ∃ f : Equiv.Perm Color, f i = 0 ∧ (f j).val < 2 := by
  let p := Equiv.swap i (0 : Color)
  have hi : p i = 0 := Equiv.swap_apply_left i 0
  by_cases hj : p j = 0
  · exact ⟨p,hi,by rw [hj]; decide⟩
  let q := Equiv.swap (p j) (1 : Color)
  refine ⟨p.trans q,?_,?_⟩
  · change q (p i) = 0
    rw [hi]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (by decide)
  · change (q (p j)).val < 2
    rw [show q (p j) = 1 from Equiv.swap_apply_left (p j) 1]
    decide

theorem paint_normalized {h : ℕ} (hh : h ≤ 2) (c : ℕ → Color)
    (last : c (width h - 1) = 0) (prev : (c (width h - 2)).val < 2) :
    ∃ z : ℕ, z < paintCount h ∧ ∀ i < width h, paint z i = c i := by
  obtain ⟨z,hz,hc⟩ := pack_digits 3 (width h) (by decide) (fun i => (c i).val)
    (fun i _ => (c i).isLt)
  have e₁ := hc (width h - 1) (by unfold width; omega)
  rw [last] at e₁
  have e₂ : digit 3 z (width h - 2) < 2 := by
    rw [hc _ (by unfold width; omega)]
    exact prev
  refine ⟨z,?_,?_⟩
  · have cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases cases with e|e|e <;> subst h <;>
      simp [digit,width,paintCount] at hz e₁ e₂ ⊢ <;> omega
  intro i hi
  apply Fin.ext
  change digit 3 z i % 3 = (c i).val
  rw [hc i hi,Nat.mod_eq_of_lt (c i).isLt]

theorem pack_colors {V : Finset α} {G : α → α → Prop} {h : ℕ} (hh : h ≤ 2)
    (v : ℕ → α) {c : α → Color} (hc : Valid V G c) :
    ∃ f : Equiv.Perm Color, Valid V G (f ∘ c) ∧
    ∃ z : ℕ, z < paintCount h ∧ ∀ i < width h, paint z i = (f ∘ c) (v i) := by
  obtain ⟨f,hf,hg⟩ := normalize_colors (c (v (width h - 1))) (c (v (width h - 2)))
  exact ⟨f, valid_permute hc f, paint_normalized hh ((f ∘ c) ∘ v) hf hg⟩

end MajorityTournament.Reduction
