import Conjectures.EventualComplementInterior
import Mathlib.Data.Nat.Find

/-!
Choose a large member u of A. The first gap longer than u - 4K
must in fact be longer than u - K, since the last old point is
an allowable second summand. This gives the record jump directly.
The initial point of B can be arbitrary.
-/

namespace EventualComplement
open Finset
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {m K x y : ℕ}

theorem first (hb : B.Infinite) (a : ℕ) :
    ∃ b ∈ B, a ≤ b ∧ ∀ t ∈ B, a ≤ t → b ≤ t := by
  obtain ⟨b, h, he⟩ := hb.exists_gt a
  have h' : ∃ t ∈ B, a ≤ t := ⟨b, h, he.le⟩
  exact ⟨Nat.find h', (Nat.find_spec h').1, (Nat.find_spec h').2,
    fun _ ht he' => Nat.find_min' h' ⟨ht, he'⟩⟩

theorem long_gap (d : Data A B m) (ha : A.Infinite) (hb : B.Infinite) (L : ℕ) :
    ∃ y, ∃ x, Gap B x y ∧ x+L < y := by
  by_contra! h
  obtain ⟨b, hB⟩ := hb.nonempty
  obtain ⟨N, hN⟩ := sparseB d ha (L+1) (b+L)
  choose f hf hl hm using fun i => first hb (b+i)
  have hu (i : ℕ) : f i ≤ b+i+L := by
    by_cases he : f i ≤ b+i
    · omega
    obtain ⟨x, g⟩ := previous (hf i) ⟨b, hB, by omega⟩
    have hx : x < b+i := lt_of_not_ge fun hh => g.lt.not_ge (hm i x g.left hh)
    have hh := h (f i) x g
    omega
  have hc : (range (N+1)).card ≤ (seg B (N+(b+L)) ×ˢ range (L+1)).card := by
    apply card_le_card_of_injOn (fun i => (f i, f i - (b+i)))
    · intro i hi
      have h1 := mem_range.mp hi
      have h2 := hu i
      exact mem_product.mpr ⟨mem_seg.mpr ⟨hf i, show f i ≤ N+(b+L) by omega⟩,
        mem_range.mpr (show f i - (b+i) < L+1 by omega)⟩
    intro i _ j _ he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have := hl i
    have := hl j
    omega
  rw [card_product, card_range, card_range, Nat.mul_comm] at hc
  exact Nat.not_succ_le_self N (hc.trans (hN N le_rfl))

def RecordJump (B : Set ℕ) (K x y : ℕ) :=
  Gap B x y ∧ ∀ a b, Gap B a b → b ≤ x → x + (b-a) + 2*K < y

theorem records (d : Data A B m) (ha : A.Infinite) (hb : B.Infinite)
    (h : Interior A B K) (M : ℕ) : ∃ x y, M < y ∧ RecordJump B K x y := by
  obtain ⟨u, hu, hbig⟩ := ha.exists_gt (M + 9*K)
  have hex := long_gap d ha hb (u-4*K)
  let y := Nat.find hex
  obtain ⟨x, g, hl⟩ := Nat.find_spec hex
  change x+(u-4*K) < y at hl
  have hg : x+(u-K) < y := by
    by_contra! hn
    exact h x y g u hu x g.left le_rfl (u+x-y) (by omega) (by omega) (by omega)
  refine ⟨x, y, by omega, g, ?_⟩
  intro a b hgap hbx
  have hp : b ≤ a+(u-4*K) := by
    by_contra! h'
    have hh : y ≤ b := Nat.find_min' hex ⟨a, hgap, h'⟩
    omega
  omega

theorem old_sums (hb : B.Infinite) (h0 : ∃ b ∈ B, b < K)
    (h : Interior A B K) (hj : RecordJump B K x y)
    {a b : ℕ} (ha : a ∈ A) (hB : b ∈ B) (hay : a < y) (hby : b < y) :
    a+b < y+K := by
  by_contra! hbad
  obtain ⟨b₀, hb₀, hsmall⟩ := h0
  obtain ⟨c, hc, hmin, hleast⟩ := first hb (y+K-a)
  have hcb := hleast b hB (by omega)
  have hcx := hcb.trans (hj.1.empty b hB hby)
  obtain ⟨z, g⟩ := previous hc ⟨b₀, hb₀, by omega⟩
  have hz : z < y+K-a := lt_of_not_ge (fun he => g.lt.not_ge (hleast z g.left he))
  have hr := hj.2 z c g hcx
  exact h x y hj.1 a ha c hc hcx (a+c-y) (by omega) (by omega) (by omega)

/-- Uniform lower bound and a uniform upper bound on a cofinal sequence. -/
theorem bounded_excess (ha : A.Infinite) (hb : B.Infinite)
    (h : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1+p.2 = n) :
    (∀ n, n+1 ≤ count A n * count B n + m) ∧
    ∃ C, ∀ M : ℕ, ∃ n ≥ M, count A n * count B n ≤ n + C := by
  obtain ⟨d⟩ := data_of_unique h
  obtain ⟨K, _, hi⟩ := interior d ha hb
  obtain ⟨b₀, hb₀⟩ := hb.nonempty
  let L := K+b₀+1
  have hi' : Interior A B L := by
    intro x y g a ha b hb hbx t ht hxy
    exact hi x y g a ha b hb hbx t (by unfold L at ht; omega) (by unfold L at hxy; omega)
  refine ⟨coverage d, L+2+m*m, ?_⟩
  intro M
  obtain ⟨x, y, hy, hg⟩ := records d ha hb hi' M
  refine ⟨y-1, by omega, ?_⟩
  have hs : ∀ a ∈ seg A (y-1), ∀ b ∈ seg B (y-1), a+b ≤ y+L := by
    intro a ha b hb'
    obtain ⟨ha', h₁⟩ := mem_seg.mp ha
    obtain ⟨hb'', h₂⟩ := mem_seg.mp hb'
    exact (old_sums hb ⟨b₀, hb₀, by unfold L; omega⟩ hi' hg ha' hb''
      (by omega) (by omega)).le
  exact (rectangle d hs).trans (by omega)

end
end EventualComplement
