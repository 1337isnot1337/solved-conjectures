import Conjectures.EventualComplementWindow

/-!
Vary both B entries of a single representation reaching into the interior
of the gap. The resulting rectangle of triples is larger than the total
number of places available in the reflected count.
-/

namespace EventualComplement
open Finset
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {m x y : ℕ} (d : Data A B m)

def Interior (A B : Set ℕ) (K : ℕ) : Prop :=
  ∀ x y, Gap B x y → ∀ a ∈ A, ∀ b ∈ B, b ≤ x →
    ∀ t ≥ K, x+t+K ≤ y → a+b ≠ y+t

include d

private theorem amplified {b t H L a : ℕ} (g : Gap B x y) (ha : a ∈ A)
    (hb : b ≤ x) (he : a+b = y+t) (hl : m+H+L ≤ t) (hu : x+(t+H) < y) :
    (window B b H H).card * (window B y 0 L).card ≤ count B (t+H+m) * (m*m) := by
  let S := window B b H H ×ˢ window B y 0 L
  let f := fun p : ℕ × ℕ => (a+p.1-p.2,p.2)
  have hs (p : ℕ × ℕ) (hp : p ∈ S) :
      Cross d x y (t+H) (f p) ∧ p.2 ≤ a+p.1 := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨hB, hhi, hlo⟩ := mem_window.mp h₁
    obtain ⟨hc, hc', hc''⟩ := mem_window.mp h₂
    have hm : m ≤ a + p.1 := by omega
    have hx := g.empty p.1 hB (by omega)
    have hrep := d.unique ha hB (d.am _ hm) (d.bm _ hm) hm (d.sum _ hm).symm
    have hle : d.b (a+p.1-p.2+p.2) ≤ x := by
      rw [Nat.sub_add_cancel (by omega), ← hrep.2]
      exact hx
    exact ⟨⟨⟨show m ≤ a+p.1-p.2 by omega, show a+p.1-p.2 ≤ t+H by omega⟩, hc,
      show y ≤ p.2 by omega, hle⟩, by omega⟩
  have hf : Set.InjOn f S := by
    intro p hp q hq e
    have hp' := (hs p hp).2
    have hq' := (hs q hq).2
    have h := Prod.mk.inj e
    change a+p.1-p.2 = a+q.1-q.2 ∧ p.2 = q.2 at h
    apply Prod.ext <;> omega
  have h := across d g hu (S.image f) (by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact (hs q hq).1)
  rwa [card_image_iff.mpr hf, card_product] at h

theorem interior (ha : A.Infinite) (hb : B.Infinite) : ∃ K, 0 < K ∧ Interior A B K := by
  let P := 32 * (m*m+1)
  obtain ⟨H, hH⟩ := neighbors d ha hb P
  obtain ⟨N, hN⟩ := clusters d ha
  let K := 4*(H+m+N+m*m+1)
  refine ⟨K, by unfold K; omega, ?_⟩
  intro x y g a ha' b hb' hbx t ht hg he
  let L := t / 3
  let R := t + H
  have hL : 0 < L := by unfold K at ht; unfold L; omega
  have hprod := amplified d (L := L) (H := H) g ha' hbx he
    (by unfold K at ht; unfold L; omega) (by unfold K at *; omega)
  have hy := hN L (by unfold K at ht; unfold L; omega) x y g (by unfold L; omega)
  have hbox : count A L * count B (R+m) ≤ 8*L :=
    (box d L (R+m)).trans (by unfold R L; unfold K at ht; omega)
  have hcontra : P * L ≤ 2 * (8*L) * (m*m) := by
    calc
      _ ≤ (window B b H H).card * (2 * (count A L * (window B y 0 L).card)) :=
        Nat.mul_le_mul (hH b hb') hy
      _ = 2 * count A L * ((window B b H H).card * (window B y 0 L).card) := by ring
      _ ≤ 2 * count A L * (count B (R+m) * (m*m)) := Nat.mul_le_mul_left _ hprod
      _ = 2 * (count A L * count B (R+m)) * (m*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbox)
  unfold P at hcontra
  nlinarith only [hcontra, hL, Nat.zero_le (m*m*L)]

end
end EventualComplement
