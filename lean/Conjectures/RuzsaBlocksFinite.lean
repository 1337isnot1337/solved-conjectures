import Conjectures.RuzsaBlocksDigits
import Conjectures.RuzsaUniformColoringStatement

/-! Finite coloring from a selector. Only the indicated terms need lie in the interval. -/

noncomputable section
namespace RuzsaUniform.Blocks
open Coloring Finset

variable {H m n q t r d : ℕ} [NeZero q]

private theorem both_pairs (hH : 1 ≤ H) (hc : Nat.Coprime q H.factorial)
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c) (hne : ¬ (a = c ∧ b = e))
    (hb : b ≤ H) (he : e ≤ H) (U D : ℤ) (p : ℕ)
    (h : ∀ i ≤ p, dcolor H q (digit q i (U + a * D)) = dcolor H q (digit q i (U + b * D)) ∧
      dcolor H q (digit q i (U + c * D)) = dcolor H q (digit q i (U + e * D))) :
    ∃ u v : ℤ, digit q p (U + a * D) = u + a * v ∧ digit q p (U + b * D) = u + b * v ∧
      digit q p (U + c * D) = u + c * v ∧ digit q p (U + e * D) = u + e * v := by
  have hq := NeZero.pos q
  rcases hac.eq_or_lt with rfl|hac
  · rcases lt_or_gt_of_ne (show b ≠ e by omega) with hbe|heb
    · obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hab hbe he U D p (fun i hi =>
        ⟨(h i hi).1, (h i hi).1.symm.trans (h i hi).2⟩)
      exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
    · obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hce heb hb U D p (fun i hi =>
        ⟨(h i hi).2, (h i hi).2.symm.trans (h i hi).1⟩)
      exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
  by_cases hbc : b = c
  · subst b
    obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hac hce he U D p h
    exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
  by_cases hbe : b = e
  · subst b
    obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hac hce he U D p (fun i hi =>
      ⟨(h i hi).1.trans (h i hi).2.symm, (h i hi).2⟩)
    exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
  obtain ⟨u,v,hv⟩ := digits_affine_pairs hH hq hc hab hce hac hbc hbe hb he U D p h
  exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩

abbrev Colors (H m n q r t : ℕ) := (Fin (m*n) → Shade H) × Palette m n q r t

def color (H t : ℕ) (T : Finset (Fin m) → Finset (Fin m)) (f : Word m n q → Aux m n q r)
    (x : ℤ) : Colors H m n q r t :=
  (fun p => shade H q p x, paint T f t (word m n q x))

private theorem unique_ordered (hH : 1 ≤ H) (hc : Nat.Coprime q H.factorial)
    {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    (hr : (n*q^2+1)*d ≤ r)
    {f : Word m n q → Aux m n q r} (hf : ∀ x y, f x = f y → (diff x y).card ≤ r → x = y)
    (U D : ℤ) (hD : D ≠ 0)
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c)
    (hb : b ≤ H) (he : e ≤ H)
    (h₁ : 0 ≤ U + a*D ∧ U + a*D < (q:ℤ)^(m*n))
    (h₂ : 0 ≤ U + b*D ∧ U + b*D < (q:ℤ)^(m*n))
    (hxy : color H t T f (U+a*D) = color H t T f (U+b*D))
    (hzw : color H t T f (U+c*D) = color H t T f (U+e*D)) :
    a = c ∧ b = e := by
  by_contra hn
  have h := paint_unique hT hr hf hab hce hac hn (congrArg Prod.snd hxy)
    (congrArg Prod.snd hzw) (by
      intro i j
      simp only [word_val]
      apply both_pairs hH hc hab hce hac hn hb he
      intro p hp
      have hl := hp.trans_lt (place_lt i j)
      exact ⟨shades_equal (congrArg Prod.fst hxy) p hl, shades_equal (congrArg Prod.fst hzw) p hl⟩)
  have hx := word_inj h₁ h₂ h
  exact hab.ne (by exact_mod_cast mul_right_cancel₀ hD (add_left_cancel hx))

omit [NeZero q] in
theorem finiteColoring (hH : 1 ≤ H) (hq : 0 < q) (hc : Nat.Coprime q H.factorial)
    {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    (hr : (n*q^2+1)*d ≤ r) (N : ℕ) (hN : N ≤ q^(m*n)) :
    ∃ χ : ℤ → ℕ, (∀ x, χ x < Fintype.card (Colors H m n q r t)) ∧
      AtMostOneRepeatedPair H N χ := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,hf⟩ := hamming (D := Block n q) m r
  let emb := Fintype.equivFin (Colors H m n q r t)
  let χ (x : ℤ) := (emb (color H t T f (x-1))).val
  refine ⟨χ,fun x => (emb _).isLt,?_⟩
  intro U D hD a b c e hab hb hce he h₁ h₂ h₃ h₄ hxy hzw
  have hbnd (i : ℕ) (hi : 1 ≤ U+i*D ∧ U+i*D ≤ N) :
      0 ≤ (U-1)+i*D ∧ (U-1)+i*D < (q:ℤ)^(m*n) := by
    have hN' : (N : ℤ) ≤ (q:ℤ)^(m*n) := by exact_mod_cast hN
    omega
  have eq (i j : ℕ) (h : χ (U+i*D) = χ (U+j*D)) :
      color H t T f (U-1+i*D) = color H t T f (U-1+j*D) := by
    rw [show U-1+i*D = U+i*D-1 by ring, show U-1+j*D = U+j*D-1 by ring]
    exact emb.injective (Fin.ext h)
  rcases le_total a c with h|h
  · exact unique_ordered hH hc hT hr hf _ _ hD hab hce h hb he
      (hbnd _ h₁) (hbnd _ h₂) (eq _ _ hxy) (eq _ _ hzw)
  · obtain ⟨h₅,h₆⟩ := unique_ordered hH hc hT hr hf _ _ hD hce hab h he hb
      (hbnd _ h₃) (hbnd _ h₄) (eq _ _ hzw) (eq _ _ hxy)
    exact ⟨h₅.symm,h₆.symm⟩

theorem paletteCard (H m n q r t : ℕ) :
    Fintype.card (Colors H m n q r t) = (Fintype.card (Shade H))^(m*n) *
      ((2^m*(q^n)^r+1) * ((n*q^2+1)^m * ((q^n)^t)^(n*q^2+1))) := by
  simp [Colors, Palette, Aux, Level, Block]

end RuzsaUniform.Blocks
