import Conjectures.PerturbedSquaresCounting

/-! A crossed count controls the energy of the weighted table. -/

namespace PerturbedSquares
open Finset
noncomputable section

abbrev Pair := ℕ × ℕ
def add (p : Pair) := p.1+p.2
def fiber (S : Finset ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  S.filter fun s => a s = i

def wt (S : Finset ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.sqrt (fiber S a i).card

def mass (S U : Finset ℕ) (a : ℕ → ℕ) : ℝ := ∑ i ∈ U, wt S a i

lemma wt_nn (S : Finset ℕ) (a : ℕ → ℕ) (i : ℕ) : 0 ≤ wt S a i :=
  Real.sqrt_nonneg _

lemma wt_sq (S : Finset ℕ) (a : ℕ → ℕ) (i : ℕ) :
    wt S a i ^ 2 = (fiber S a i).card :=
  Real.sq_sqrt (Nat.cast_nonneg _)

variable {S U V C : Finset ℕ} {D : ℕ} {a b : ℕ → ℕ}

lemma crossed_count (hD : Sparse S D) (hd : 1 ≤ D)
    (ha : ∀ s ∈ S, a s ∈ U) (hb : ∀ s ∈ S, b s ∈ V)
    (he : ∀ s ∈ S, a s + b s = s) (hc : ∀ i ∈ U, ∀ j ∈ V, i+j ∈ C) :
    (∑ p ∈ same (U ×ˢ V) add, (fiber S a p.1.1).card * (fiber S b p.2.2).card)
      ≤ 2*D*C.card^2 := by
  let T := same (U ×ˢ V) add
  let F (p : Pair × Pair) := fiber S a p.1.1 ×ˢ fiber S b p.2.2
  let G (p : Pair) := dif S p.1 p.2
  have hsub : S ⊆ C := fun s hs => he s hs ▸ hc _ (ha _ hs) _ (hb _ hs)
  have h1 : (T.sigma F).card ≤ ((C ×ˢ C).sigma G).card := by
    let f : (Σ _ : Pair × Pair, Pair) → (Σ _ : Pair, Pair) :=
      fun ⟨p, st⟩ => ⟨(p.2.1 + b st.1, a st.2 + p.1.2), st⟩
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨s,t⟩⟩ hp
      simp only [mem_coe, mem_sigma, T, same, mem_filter, mem_product, F, fiber, add] at hp
      obtain ⟨hm,⟨hs,hs'⟩,ht,ht'⟩ := hp
      obtain ⟨hp',hij⟩ := mem_filter.mp hm
      obtain ⟨hl,hr⟩ := mem_product.mp hp'
      have hj : j ∈ V := (mem_product.mp hl).2
      have hk : k ∈ U := (mem_product.mp hr).1
      change i+j = k+l at hij
      have es := he _ hs
      have et := he _ ht
      exact mem_sigma.mpr ⟨mem_product.mpr ⟨hc _ hk _ (hb _ hs),hc _ (ha _ ht) _ hj⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩, by
          change s+(a t+j) = t+(k+b s)
          omega⟩⟩
    · rintro ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨s,t⟩⟩ hx ⟨⟨⟨u,v⟩,⟨r,w⟩⟩,⟨s',t'⟩⟩ hy eq
      simp only [mem_coe, mem_sigma, F, mem_product, fiber, mem_filter] at hx hy
      have e : (s,t) = (s',t') := congrArg (fun z : Σ _ : Pair, Pair => z.2) eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have e' : (k+b s,a t+j) = (r+b s,a t+v) := congrArg Sigma.fst eq
      have ei := hx.2.1.2.symm.trans hy.2.1.2
      have el := hx.2.2.2.symm.trans hy.2.2.2
      obtain ⟨ek,ej⟩ := Prod.mk.inj e'
      obtain rfl := add_right_cancel ek
      obtain rfl := add_left_cancel ej
      subst u w
      rfl
  rw [card_sigma, card_sigma] at h1
  simp only [F, card_product] at h1
  exact h1.trans (sparse_total hD hsub hd)

lemma same_swap (P : Finset Pair) (w : Pair × Pair → ℝ) :
    (∑ p ∈ same P add, w p.swap) = ∑ p ∈ same P add, w p := by
  have hs : ∀ p ∈ same P add, p.swap ∈ same P add := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp hp).2,(mem_product.mp hp).1⟩,h.symm⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) hs hs
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma table_mass (hD : Sparse S D) (hd : 1 ≤ D)
    (ha : ∀ s ∈ S, a s ∈ U) (hb : ∀ s ∈ S, b s ∈ V)
    (he : ∀ s ∈ S, a s + b s = s) (hc : ∀ i ∈ U, ∀ j ∈ V, i+j ∈ C) :
    (mass S U a * mass S V b)^2 ≤ 2*(D : ℝ)*C.card^3 := by
  let P := U ×ˢ V
  let T := same P add
  let w (p : Pair) := wt S a p.1 * wt S b p.2
  let z (p : Pair × Pair) := (fiber S a p.1.1).card * ((fiber S b p.2.2).card : ℝ)
  have hz : (∑ p ∈ T, z p) ≤ 2*(D : ℝ)*C.card^2 := by
    unfold z T P
    exact_mod_cast crossed_count hD hd ha hb he hc
  have hw : (∑ p ∈ T, w p.1 * w p.2) ≤ ∑ p ∈ T, z p := by
    have hh : ∑ p ∈ T, 2 * (w p.1 * w p.2) ≤ ∑ p ∈ T, (z p + z p.swap) := by
      refine sum_le_sum fun ⟨⟨i,j⟩,⟨k,l⟩⟩ _ => ?_
      change 2*(wt S a i*wt S b j*(wt S a k*wt S b l)) ≤
        ((fiber S a i).card : ℝ)*(fiber S b l).card + (fiber S a k).card*(fiber S b j).card
      rw [← wt_sq, ← wt_sq, ← wt_sq, ← wt_sq]
      linarith only [sq_nonneg (wt S a i*wt S b l - wt S a k*wt S b j)]
    rw [← mul_sum, sum_add_distrib, same_swap P z] at hh
    linarith only [hh]
  have hp : ∀ p ∈ P, add p ∈ C := fun _ hp =>
    hc _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  have hw' : ∑ p ∈ P, w p = mass S U a * mass S V b := by
    unfold P w mass
    rw [sum_product, sum_mul_sum]
  rw [← hw']
  refine (same_bound P C add hp w).trans ?_
  calc
    _ ≤ (C.card : ℝ) * (2*D*C.card^2) :=
      mul_le_mul_of_nonneg_left (hw.trans hz) (by positivity)
    _ = _ := by ring

end
end PerturbedSquares
