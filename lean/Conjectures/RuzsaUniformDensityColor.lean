import Conjectures.RuzsaUniformDensityLabels
import Conjectures.RuzsaUniformColoringStatement

/-! A singleton on each pattern from the at-most-one-pair coloring. -/

namespace Conjectures.Ruzsa
open Finset RuzsaUniform
variable {I : Type*} [Fintype I] {H M K : ℕ}

private theorem singleton_of_unique_pair {F : Type*} (hI : 3 ≤ Fintype.card I)
    (a : I → ℤ) (hi : Function.Injective a) (f : I → F)
    (h : ∀ i j p q, a i < a j → a p < a q → f i = f j → f p = f q → i = p ∧ j = q) :
    ∃ i, ∀ j, j ≠ i → f j ≠ f i := by
  classical
  by_contra! bad
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have pair (p : I) : ∃ i j, a i < a j ∧ f i = f j ∧ (p = i ∨ p = j) := by
    obtain ⟨q,hq,he⟩ := bad p
    rcases (hi.ne hq).lt_or_gt with hl|hl
    · exact ⟨q,p,hl,he,Or.inr rfl⟩
    · exact ⟨p,q,hl,he.symm,Or.inl rfl⟩
  obtain ⟨i,j,hl,he,_⟩ := pair (Classical.arbitrary I)
  have hsub : (univ : Finset I) ⊆ {i,j} := by
    intro p _
    obtain ⟨r,t,hr,ht,hp⟩ := pair p
    obtain ⟨rfl,rfl⟩ := h i j r t hl hr he ht
    simpa using hp
  have hle := card_le_card hsub
  rw [card_univ] at hle
  have hb := card_insert_le i ({j} : Finset I)
  rw [card_singleton] at hb
  omega

theorem separates_of_coloring (hI : 3 ≤ Fintype.card I) (χ : ℤ → ℕ)
    (hb : ∀ x : ℤ, 1 ≤ x → x ≤ (M+1 : ℕ) → χ x < K)
    (hc : AtMostOneRepeatedPair H (M+1) χ) :
    ∃ f : ℤ → Fin K, ∀ a : I → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ H) →
      Function.Injective a → Separates a M f := by
  have hk : 0 < K := Nat.zero_lt_of_lt (hb 1 le_rfl (by omega))
  let f (x : ℤ) : Fin K := ⟨χ (x+1) % K, Nat.mod_lt _ hk⟩
  refine ⟨f, fun a ha hi u d hd hbound => ?_⟩
  let pos (i : I) := (a i).toNat
  let term (i : I) := u+1+(pos i : ℤ)*d
  have et (i : I) : term i = u+a i*d+1 := by
    unfold term pos
    rw [Int.toNat_of_nonneg (ha i).1]; ring
  have ht (i : I) : 1 ≤ term i ∧ term i ≤ (M+1 : ℕ) := by
    rw [et]; have := hbound i; omega
  have ec (i : I) : χ (term i) = (f (u+a i*d)).val := by
    have h := hb _ (ht i).1 (ht i).2
    rw [et] at h ⊢
    exact (Nat.mod_eq_of_lt h).symm
  apply singleton_of_unique_pair hI a hi (fun i => f (u+a i*d))
  intro i j p q hij hpq e e'
  have hpos (i : I) : (pos i : ℤ) = a i := Int.toNat_of_nonneg (ha i).1
  obtain ⟨h₁,h₂⟩ := hc (u+1) d hd (pos i) (pos j) (pos p) (pos q)
    (by have := hpos i; have := hpos j; omega) (by have := hpos j; have := ha j; omega)
    (by have := hpos p; have := hpos q; omega) (by have := hpos q; have := ha q; omega)
    (ht i) (ht j) (ht p) (ht q)
    (by rw [ec i, ec j, e]) (by rw [ec p, ec q, e'])
  exact ⟨hi (by rw [← hpos, ← hpos, h₁]), hi (by rw [← hpos, ← hpos, h₂])⟩

end Conjectures.Ruzsa
