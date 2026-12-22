import Conjectures.EventualComplementGap
import Mathlib.Data.Finset.Max

/-!
Long gaps force clusters immediately to their right. Iterating to the
left gives arbitrarily many neighbors in a fixed window about every
element, uniformly even at elements of the initial exceptional segment.
-/

namespace EventualComplement
open Finset
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {m x y L : ℕ} (d : Data A B m)

def window (B : Set ℕ) (x l r : ℕ) := (seg B (x+r)).filter fun b => x ≤ b+l

@[simp] theorem mem_window {b l r : ℕ} :
    b ∈ window B x l r ↔ b ∈ B ∧ b ≤ x+r ∧ x ≤ b+l := by
  simp only [window, mem_filter, mem_seg, and_assoc]

include d

theorem sparseB (ha : A.Infinite) (q r : ℕ) :
    ∃ N, ∀ n ≥ N, q * count B (n+r) ≤ n := by
  obtain ⟨u, hu⟩ := many ha (2*q)
  refine ⟨u+r+1+m*m, ?_⟩
  intro n hn
  have h := (Nat.mul_le_mul_right (count B (n+r)) hu).trans (box d u (n+r))
  rw [Nat.mul_assoc] at h
  omega

theorem sparseA (hb : B.Infinite) (q : ℕ) :
    ∃ N, ∀ n ≥ N, q * count A n ≤ n := by
  obtain ⟨v, hv⟩ := many hb (2*q)
  refine ⟨v+1+m*m, ?_⟩
  intro n hn
  have h := (Nat.mul_le_mul_left (count A n) hv).trans (box d n v)
  rw [Nat.mul_comm (count A n), Nat.mul_assoc] at h
  omega

private theorem right_count (g : Gap B x y) (hl : x+L < y) :
    L+1 ≤ m + count B (L+m) * (m*m) + count A L * (window B y 0 L).card := by
  let P := fun s => d.b (s+y) ≤ x
  let T := (Icc m L).filter P
  have hb : T.card ≤ count B (L+m) * (m*m) := by
    let f := fun s : ℕ => (s, y)
    rw [← card_image_of_injective T (show Function.Injective f from
      fun _ _ e => (Prod.mk.inj e).1)]
    apply across d g hl
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    obtain ⟨hi, h⟩ := mem_filter.mp hs
    exact ⟨mem_Icc.mp hi, g.right, le_rfl, h⟩
  have hg : ((Icc m L).filter (fun s => ¬ P s)).card ≤
      (seg A L ×ˢ window B y 0 L).card := by
    apply card_le_card_of_injOn (fun s => (d.a (s+y), d.b (s+y)))
    · intro s hs
      obtain ⟨hi, hn⟩ := mem_filter.mp hs
      obtain ⟨h1, h2⟩ := mem_Icc.mp hi
      have he := d.sum (s+y) (by omega)
      have hf := d.bm (s+y) (by omega)
      have h3 : y ≤ d.b (s+y) := le_of_not_gt fun h => hn (g.empty _ hf h)
      exact mem_product.mpr
        ⟨mem_seg.mpr ⟨d.am (s+y) (by omega), (show d.a (s+y) ≤ L by omega)⟩,
          mem_window.mpr ⟨hf, (show d.b (s+y) ≤ y+L by omega), by simpa using h3⟩⟩
    intro s hs t ht h
    have h₁ := (mem_Icc.mp (mem_filter.mp hs).1).1
    have h₂ := (mem_Icc.mp (mem_filter.mp ht).1).1
    have he := d.sum (s+y) (by omega)
    have he' := d.sum (t+y) (by omega)
    obtain ⟨ha, hb'⟩ := Prod.mk.inj h
    omega
  have h := Nat.add_le_add hb hg
  change (T.card + _) ≤ _ at h
  unfold T at h
  rw [card_filter_add_card_filter_not, Nat.card_Icc, card_product] at h
  unfold count at *
  omega

theorem clusters (ha : A.Infinite) :
    ∃ N, ∀ L ≥ N, ∀ x y, Gap B x y → x+L < y →
      L ≤ 2 * (count A L * (window B y 0 L).card) := by
  obtain ⟨N, hN⟩ := sparseB d ha (4*(m*m)) m
  refine ⟨N+4*m, ?_⟩
  intro L hL x y g hl
  have hb := hN L (by omega)
  rw [Nat.mul_assoc, Nat.mul_comm (m*m)] at hb
  have hc := right_count d g hl
  omega

omit d in
theorem previous (h : y ∈ B) (hb : ∃ b ∈ B, b < y) : ∃ x, Gap B x y := by
  let T := (range y).filter (· ∈ B)
  obtain ⟨b, hB, hby⟩ := hb
  have hn : T.Nonempty := ⟨b, mem_filter.mpr ⟨mem_range.mpr hby, hB⟩⟩
  obtain ⟨hi, hm⟩ := mem_filter.mp (max'_mem T hn)
  exact ⟨T.max' hn, hm, h, mem_range.mp hi, fun a ha hlt =>
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr hlt, ha⟩)⟩

omit d in
private theorem backward {P : ℕ} (hB : P ≤ count B L)
    (hf : ∀ x y, Gap B x y → x+L < y → P ≤ (window B y 0 L).card) (k : ℕ) :
    ∀ b ∈ B, k+1 ≤ (window B b (k*L) 0).card ∨ P ≤ (window B b (k*L) L).card := by
  induction k with
  | zero =>
    intro b hb
    exact Or.inl (card_pos.mpr ⟨b, mem_window.mpr ⟨hb, by omega, by omega⟩⟩)
  | succ k ih =>
    intro b hb
    rw [Nat.succ_mul]
    by_cases h : ∃ a ∈ B, a < b
    · obtain ⟨a, g⟩ := previous hb h
      by_cases he : a+L < b
      · right
        refine (hf a b g he).trans (card_le_card ?_)
        intro t ht
        obtain ⟨hm, hu, hl⟩ := mem_window.mp ht
        exact mem_window.mpr ⟨hm, hu, by omega⟩
      have hab := g.lt
      rcases ih a g.left with hold | hnew
      · left
        have hs : window B a (k*L) 0 ⊂ window B b (k*L+L) 0 := by
          refine ⟨?_, ?_⟩
          · intro t ht
            obtain ⟨hm, hu, hl⟩ := mem_window.mp ht
            exact mem_window.mpr ⟨hm, by omega, by omega⟩
          intro sub
          have h' := (mem_window.mp (sub (mem_window.mpr ⟨hb, by omega, by omega⟩))).2.1
          omega
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hold (card_lt_card hs))
      right
      refine hnew.trans (card_le_card ?_)
      intro t ht
      obtain ⟨hm, hu, hl⟩ := mem_window.mp ht
      exact mem_window.mpr ⟨hm, by omega, by omega⟩
    right
    refine hB.trans (card_le_card ?_)
    intro t ht
    obtain ⟨hm, hu⟩ := mem_seg.mp ht
    have hl : b ≤ t := le_of_not_gt fun e => h ⟨t, hm, e⟩
    exact mem_window.mpr ⟨hm, by omega, by omega⟩

theorem neighbors (ha : A.Infinite) (hb : B.Infinite) (P : ℕ) :
    ∃ H, ∀ b ∈ B, P ≤ (window B b H H).card := by
  obtain ⟨N, hN⟩ := clusters d ha
  obtain ⟨R, hR⟩ := sparseA d hb (2*P)
  obtain ⟨S, hS⟩ := many hb P
  let L := N+R+S+1
  have hf : ∀ x y, Gap B x y → x+L < y → P ≤ (window B y 0 L).card := by
    intro x y g hl
    have hc := hN L (by unfold L; omega) x y g hl
    have ha' := hR L (by unfold L; omega)
    have hp : 0 < count A L := by
      by_contra! h
      rw [show count A L = 0 by omega, zero_mul] at hc
      unfold L at hc
      omega
    rw [Nat.mul_assoc, Nat.mul_comm P, ← Nat.mul_assoc] at ha'
    rw [← Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_left (ha'.trans hc) (by omega)
  have hs := hS.trans (mono B (show S ≤ L by unfold L; omega))
  refine ⟨P*L+L, ?_⟩
  intro b hb'
  rcases backward hs hf P b hb' with h | h
  · refine (Nat.le_succ _).trans (h.trans (card_le_card ?_))
    intro t ht
    obtain ⟨hm, hu, hl⟩ := mem_window.mp ht
    exact mem_window.mpr ⟨hm, by omega, by omega⟩
  refine h.trans (card_le_card ?_)
  intro t ht
  obtain ⟨hm, hu, hl⟩ := mem_window.mp ht
  exact mem_window.mpr ⟨hm, by omega, by omega⟩

end
end EventualComplement
