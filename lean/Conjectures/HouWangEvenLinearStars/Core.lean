import Conjectures.HouWangEvenLinearStars.Spread
import Conjectures.HouWangEvenLinearStars.AlmostRegular
import Conjectures.HouWangSharedNeighbors.Uniqueness

/-!
# The extremal configuration

The bound for a triple system whose support has `4l + 3` points, with the structure in the case of
equality, and an enumeration of that structure by the vertices of the core graph.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of triples in the extremal construction. -/
def bb (l : ℕ) : ℕ := 2 * l * ((2 * l + 1) * (2 * l + 1)) + 2 * l + 1

namespace Sys

variable {G : SimpleGraph V} {R : Finset V} {𝒯 : Finset (Finset V)} {l : ℕ} (Y : Sys G R 𝒯 l)
include Y

lemma areg (hR : R.card = 4 * l + 3) : ∃ z, AReg G R l z := by
  have h1 := Y.def_sum
  have h2 : ∑ c ∈ R, def' G l c = 1 := by
    have : (2 * l + 1) * (4 * l + 3) = 1 + 2 * ((2 * l + 1) * (2 * l + 1) + l) := by ring
    rw [hR, this] at h1; omega
  obtain ⟨z, hz, h3⟩ : ∃ z ∈ R, def' G l z ≠ 0 := by
    by_contra hcon; push Not at hcon
    rw [sum_eq_zero hcon] at h2; omega
  have h4 := sum_erase_add R (def' G l) hz
  have h5 : ∑ c ∈ R.erase z, def' G l c = 0 := by omega
  have h6 : def' G l z = 1 := by omega
  refine ⟨z, hR, hz, ?_, fun v hv hvz => ?_, fun x y h => (Y.sup x).mpr ⟨y, h⟩⟩
  · have := Y.deg z; unfold def' at h6; omega
  · have h7 := sum_eq_zero_iff.mp h5 v (mem_erase.mpr ⟨hvz, hv⟩)
    have := Y.deg v; unfold def' at h7; omega

/-- **The bound on `4l + 3` points.** -/
theorem small (hR : R.card = 4 * l + 3) : 𝒯.card ≤ bb l ∧ (𝒯.card = bb l →
    ∃ z P₁ P₀ Q₁ Q₀ c, Parts G R l z P₁ P₀ Q₁ Q₀ ∧ c ∈ Q₀ ∧ ∀ u ∈ P₀, {z, c, u} ∈ 𝒯) := by
  obtain ⟨z, A⟩ := Y.areg hR
  have hl := Y.pos
  let K : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ (lk G 𝒯 z).Adj u v
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have O : Off G K R z := by
    refine ⟨fun x y h => ⟨h.1, h.2.2.1.symm, h.2.2.2.2.1⟩, ?_⟩
    rintro ⟨f, g, h1, h2⟩
    have := Y.link z A.mem
    rw [A.degz, show 2 * l + 1 - 2 * l + 1 = 2 by omega] at this
    exact this ⟨f, g, fun i => (h1 i).2, h2⟩
  have hloose : (𝒯.filter fun P => ¬ Tr G P).card ≤ (prs K).card := by
    have key : ∀ P ∈ 𝒯.filter fun P => ¬ Tr G P, z ∈ P ∧ P.erase z ∈ prs K := by
      intro P hP
      obtain ⟨hP, hT⟩ := mem_filter.mp hP
      obtain ⟨h3, hPR⟩ := Y.triples P hP
      -- the isolated point must be `z`
      have hiso : ∀ c ∈ P, (∀ y ∈ P, ¬ G.Adj c y) → c = z := by
        intro c hc hiso
        by_contra hcz
        obtain ⟨u, v, huv, he⟩ := card_eq_two.mp (show (P.erase c).card = 2 by
          rw [card_erase_of_mem hc, h3])
        have hu : u ∈ P.erase c := by rw [he]; simp
        have hv : v ∈ P.erase c := by rw [he]; simp
        have := Y.link c (hPR hc)
        rw [A.deg c (hPR hc) hcz, Nat.sub_self, zero_add] at this
        refine this ⟨fun _ => u, fun _ => v, fun _ => ⟨huv, (ne_of_mem_erase hu).symm,
          (ne_of_mem_erase hv).symm, hiso u (mem_of_mem_erase hu), hiso v (mem_of_mem_erase hv), ?_⟩,
          fun i j h => absurd (Subsingleton.elim i j) h⟩
        rw [← he, insert_erase hc]; exact hP
      obtain ⟨c, hc, hci⟩ : ∃ c ∈ P, ∀ y ∈ P, ¬ G.Adj c y := by
        by_contra hcon; push Not at hcon
        exact hT ⟨card_pos.mp (by omega), hcon⟩
      obtain rfl := hiso c hc hci
      refine ⟨hc, ?_⟩
      obtain ⟨u, v, huv, he⟩ := card_eq_two.mp (show (P.erase c).card = 2 by
        rw [card_erase_of_mem hc, h3])
      have hu : u ∈ P.erase c := by rw [he]; simp
      have hv : v ∈ P.erase c := by rw [he]; simp
      have huvG : G.Adj u v := by
        by_contra h
        refine ne_of_mem_erase hu (hiso u (mem_of_mem_erase hu) fun y hy hy' => ?_)
        by_cases hyc : y = c
        · exact hci u (mem_of_mem_erase hu) (hyc ▸ hy'.symm)
        · have : y ∈ P.erase c := mem_erase.mpr ⟨hyc, hy⟩
          rw [he] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          exacts [hy'.ne rfl, h hy']
      rw [he]
      refine pair_mem_prs.mpr ⟨huvG, huv, (ne_of_mem_erase hu).symm, (ne_of_mem_erase hv).symm,
        hci u (mem_of_mem_erase hu), hci v (mem_of_mem_erase hv), ?_⟩
      rw [← he, insert_erase hc]; exact hP
    refine card_le_card_of_injOn (fun P => P.erase z) (fun P hP => (key P hP).2) ?_
    intro P hP Q hQ h
    rw [← insert_erase (key P hP).1, ← insert_erase (key Q hQ).1]
    exact congrArg (insert z) h
  have htight : (𝒯.filter fun P => Tr G P).card ≤ (tr3 G).card := card_le_card fun P hP => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨mem_univ _, (Y.triples P h1).1, h2⟩
  have hsum : ∑ v, (nb G v).card.choose 2 =
      2 * l * ((2 * l + 1) * (2 * l + 1)) + l * (2 * l - 1) := by
    rw [← sum_subset (subset_univ R) fun v _ hv => ?_]
    · rw [← sum_erase_add R _ A.mem, A.degz, sum_congr rfl fun v hv => by
        rw [A.deg v (mem_of_mem_erase hv) (ne_of_mem_erase hv)], sum_const, smul_eq_mul,
        card_erase_of_mem A.mem, hR, Nat.choose_two_right, Nat.choose_two_right,
        show (2 * l + 1) * (2 * l + 1 - 1) / 2 = (2 * l + 1) * l by
          rw [Nat.add_sub_cancel, show (2 * l + 1) * (2 * l) = (2 * l + 1) * l * 2 by ring,
            Nat.mul_div_cancel _ (by omega)],
        show 2 * l * (2 * l - 1) / 2 = l * (2 * l - 1) by
          rw [show 2 * l * (2 * l - 1) = l * (2 * l - 1) * 2 by ring,
            Nat.mul_div_cancel _ (by omega)], show 4 * l + 3 - 1 = 4 * l + 2 by omega]
      ring
    · have : (nb G v).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw =>
        hv ((Y.sup v).mpr ⟨w, mem_nb.mp hw⟩))
      rw [this]; rfl
  rw [sum_choose_deg] at hsum
  have hsplit := card_filter_add_card_filter_not (s := 𝒯) (fun P => Tr G P)
  obtain ⟨g1, -⟩ := A.star_le O hl
  have e1 : l * (2 * l - 1) = 2 * (l * (l - 1)) + l := by
    obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel, show 2 * (p + 1) - 1 = 2 * p + 1 by omega]; ring
  unfold bb
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨P₁, P₀, Q₁, Q₀, c, D, hc, hK⟩ := A.exists_parts O hl (by omega)
  exact ⟨z, P₁, P₀, Q₁, Q₀, c, D, hc, fun u hu => (hK u hu).2.2.2.2.2.2⟩

end Sys

/-- The core graph in the parameter `l`. -/
lemma core_iff {l i j : ℕ} : Core (2 * l + 2) false i j ↔ i ≠ j ∧
    ((i < 2 * l + 1 ∧ 2 * l + 1 ≤ j ∧ j < 4 * l + 2 ∧ ¬ (i < l ∧ j = 2 * l + 1 + i)) ∨
    (j < 2 * l + 1 ∧ 2 * l + 1 ≤ i ∧ i < 4 * l + 2 ∧ ¬ (j < l ∧ i = 2 * l + 1 + j)) ∨
    (i = 4 * l + 2 ∧ (j < l ∨ (2 * l + 1 ≤ j ∧ j < 3 * l + 1))) ∨
    (j = 4 * l + 2 ∧ (i < l ∨ (2 * l + 1 ≤ i ∧ i < 3 * l + 1)))) := by
  have h1 : 2 * l + 2 - 1 = 2 * l + 1 := by omega
  have h2 : (2 * l + 1) / 2 = l := by omega
  simp only [Core, h1, h2, Bool.false_eq_true, ite_false]
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩ <;> omega

/-- An enumeration of the extremal configuration matching the core graph. -/
theorem Parts.embed {G : SimpleGraph V} {S : Finset V} {l : ℕ} {z c : V} {P₁ P₀ Q₁ Q₀ : Finset V}
    (D : Parts G S l z P₁ P₀ Q₁ Q₀) (hc : c ∈ Q₀) :
    ∃ u : Fin (4 * l + 3) ↪ V, univ.image u = S ∧
      (∀ i j, G.Adj (u i) (u j) ↔ Core (2 * l + 2) false i.val j.val) ∧
      (∀ i, u i = z ↔ i.val = 4 * l + 2) ∧ (∀ i, u i = c ↔ i.val = 4 * l + 1) ∧
      (∀ i, u i ∈ P₀ ↔ l ≤ i.val ∧ i.val < 2 * l + 1) ∧
      ∀ i, u i ∈ Q₀ ↔ 3 * l + 1 ≤ i.val ∧ i.val < 4 * l + 2 := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨p, p1, p2, p3⟩ := exists_enum P₁
  obtain ⟨p', p1', p2', p3'⟩ := exists_enum P₀
  obtain ⟨q', q1', q2', q3'⟩ := exists_enum (Q₀.erase c)
  rw [D.cP₁] at p1 p2 p3
  rw [D.cP₀] at p1' p2' p3'
  rw [card_erase_of_mem hc, D.cQ₀, Nat.add_sub_cancel] at q1' q2' q3'
  have hm := D.misP
  choose! μ μ1 μ2 μ3 using hm
  have μi : ∀ x ∈ P₁, ∀ y ∈ P₁, μ x = μ y → x = y := by
    intro x hx y hy h
    obtain ⟨u, -, -, hu⟩ := D.misQ _ (μ1 x hx)
    exact (hu x hx (μ2 x hx)).trans (hu y hy (by rw [h]; exact μ2 y hy)).symm
  let f : Fin (4 * l + 3) → V := fun i =>
    if i.val < l then p i.val else if i.val < 2 * l + 1 then p' (i.val - l)
    else if i.val < 3 * l + 1 then μ (p (i.val - (2 * l + 1)))
    else if i.val < 4 * l + 1 then q' (i.val - (3 * l + 1)) else if i.val < 4 * l + 2 then c else z
  -- the values in the five ranges
  have f1 : ∀ i, i.val < l → f i = p i.val := fun i h => by simp only [f, h, ite_true]
  have f2 : ∀ i, l ≤ i.val → i.val < 2 * l + 1 → f i = p' (i.val - l) := fun i h h' => by
    simp only [f]; rw [ite_eq_right (by omega), ite_eq_left h']
  have f3 : ∀ i, 2 * l + 1 ≤ i.val → i.val < 3 * l + 1 → f i = μ (p (i.val - (2 * l + 1))) :=
    fun i h h' => by
      simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']
  have f4 : ∀ i, 3 * l + 1 ≤ i.val → i.val < 4 * l + 1 → f i = q' (i.val - (3 * l + 1)) :=
    fun i h h' => by
      simp only [f]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']
  have f5 : ∀ i, i.val = 4 * l + 1 → f i = c := fun i h => by
    simp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
  have f6 : ∀ i, i.val = 4 * l + 2 → f i = z := fun i h => by
    simp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  have g1 : ∀ i, i.val < l → f i ∈ P₁ := fun i h => by rw [f1 i h]; exact p1 _ h
  have g2 : ∀ i, l ≤ i.val → i.val < 2 * l + 1 → f i ∈ P₀ := fun i h h' => by
    rw [f2 i h h']; exact p1' _ (by omega)
  have g3 : ∀ i, 2 * l + 1 ≤ i.val → i.val < 3 * l + 1 → f i ∈ Q₁ := fun i h h' => by
    rw [f3 i h h']; exact μ1 _ (p1 _ (by omega))
  have g4 : ∀ i, 3 * l + 1 ≤ i.val → i.val < 4 * l + 2 → f i ∈ Q₀ := fun i h h' => by
    by_cases h2 : i.val < 4 * l + 1
    · rw [f4 i h h2]; exact mem_of_mem_erase (q1' _ (by omega))
    · rw [f5 i (by omega)]; exact hc
  have n1 : ∀ {x}, x ∈ P₁ → x ∉ P₀ := fun h h' => disjoint_left.mp D.dP h h'
  have n2 : ∀ {x}, x ∈ Q₁ → x ∉ Q₀ := fun h h' => disjoint_left.mp D.dQ h h'
  have n3 : ∀ {x}, x ∈ P₁ ∨ x ∈ P₀ → ¬ (x ∈ Q₁ ∨ x ∈ Q₀) := fun h h' =>
    disjoint_left.mp D.dPQ (mem_union.mpr h) (mem_union.mpr h')
  have n4 : ¬ (z ∈ P₁ ∨ z ∈ P₀) := fun h => D.zP (mem_union.mpr h)
  have n5 : ¬ (z ∈ Q₁ ∨ z ∈ Q₀) := fun h => D.zQ (mem_union.mpr h)
  have cases5 : ∀ i : Fin (4 * l + 3), i.val < l ∨ (l ≤ i.val ∧ i.val < 2 * l + 1) ∨
      (2 * l + 1 ≤ i.val ∧ i.val < 3 * l + 1) ∨ (3 * l + 1 ≤ i.val ∧ i.val < 4 * l + 2) ∨
      i.val = 4 * l + 2 := fun i => by omega
  have m1 : ∀ i, f i ∈ P₁ ↔ i.val < l := by
    intro i; refine ⟨fun h => ?_, g1 i⟩
    rcases cases5 i with h1 | h1 | h1 | h1 | h1
    · exact h1
    · exact absurd (g2 i h1.1 h1.2) (n1 h)
    · exact absurd (Or.inl (g3 i h1.1 h1.2)) (n3 (Or.inl h))
    · exact absurd (Or.inr (g4 i h1.1 h1.2)) (n3 (Or.inl h))
    · rw [f6 i h1] at h; exact absurd (Or.inl h) n4
  have m2 : ∀ i, f i ∈ P₀ ↔ l ≤ i.val ∧ i.val < 2 * l + 1 := by
    intro i; refine ⟨fun h => ?_, fun h => g2 i h.1 h.2⟩
    rcases cases5 i with h1 | h1 | h1 | h1 | h1
    · exact absurd h (n1 (g1 i h1))
    · exact h1
    · exact absurd (Or.inl (g3 i h1.1 h1.2)) (n3 (Or.inr h))
    · exact absurd (Or.inr (g4 i h1.1 h1.2)) (n3 (Or.inr h))
    · rw [f6 i h1] at h; exact absurd (Or.inr h) n4
  have m3 : ∀ i, f i ∈ Q₁ ↔ 2 * l + 1 ≤ i.val ∧ i.val < 3 * l + 1 := by
    intro i; refine ⟨fun h => ?_, fun h => g3 i h.1 h.2⟩
    rcases cases5 i with h1 | h1 | h1 | h1 | h1
    · exact absurd (Or.inl h) (n3 (Or.inl (g1 i h1)))
    · exact absurd (Or.inl h) (n3 (Or.inr (g2 i h1.1 h1.2)))
    · exact h1
    · exact absurd (g4 i h1.1 h1.2) (n2 h)
    · rw [f6 i h1] at h; exact absurd (Or.inl h) n5
  have m4 : ∀ i, f i ∈ Q₀ ↔ 3 * l + 1 ≤ i.val ∧ i.val < 4 * l + 2 := by
    intro i; refine ⟨fun h => ?_, fun h => g4 i h.1 h.2⟩
    rcases cases5 i with h1 | h1 | h1 | h1 | h1
    · exact absurd (Or.inr h) (n3 (Or.inl (g1 i h1)))
    · exact absurd (Or.inr h) (n3 (Or.inr (g2 i h1.1 h1.2)))
    · exact absurd h (n2 (g3 i h1.1 h1.2))
    · exact h1
    · rw [f6 i h1] at h; exact absurd (Or.inr h) n5
  have m5 : ∀ i, f i = z ↔ i.val = 4 * l + 2 := by
    intro i; refine ⟨fun h => ?_, f6 i⟩
    rcases cases5 i with h1 | h1 | h1 | h1 | h1
    · exact absurd (Or.inl (h ▸ g1 i h1)) n4
    · exact absurd (Or.inr (h ▸ g2 i h1.1 h1.2)) n4
    · exact absurd (Or.inl (h ▸ g3 i h1.1 h1.2)) n5
    · exact absurd (Or.inr (h ▸ g4 i h1.1 h1.2)) n5
    · exact h1
  have m6 : ∀ i, f i = c ↔ i.val = 4 * l + 1 := by
    intro i; refine ⟨fun h => ?_, f5 i⟩
    have h1 := (m4 i).mp (h ▸ hc)
    by_contra h2
    have := q1' (i.val - (3 * l + 1)) (by omega)
    rw [← f4 i h1.1 (by omega), h] at this
    exact ne_of_mem_erase this rfl
  have hinj : Function.Injective f := by
    intro i j h
    have e1 := m1 i; have e2 := m2 i; have e3 := m3 i; have e4 := m4 i; have e6 := m6 i
    rw [h] at e1 e2 e3 e4 e6
    have e1 := e1.symm.trans (m1 j); have e2 := e2.symm.trans (m2 j)
    have e3 := e3.symm.trans (m3 j); have e4 := e4.symm.trans (m4 j)
    have e6 := e6.symm.trans (m6 j)
    apply Fin.ext
    rcases cases5 i with h1 | h1 | h1 | h1 | h1
    · have h2 := e1.mp h1
      rw [f1 i h1, f1 j h2] at h; exact p2 _ h1 _ h2 h
    · have h2 := e2.mp h1
      rw [f2 i h1.1 h1.2, f2 j h2.1 h2.2] at h
      have := p2' _ (by omega) _ (by omega) h; omega
    · have h2 := e3.mp h1
      rw [f3 i h1.1 h1.2, f3 j h2.1 h2.2] at h
      have := p2 _ (by omega) _ (by omega) (μi _ (p1 _ (by omega)) _ (p1 _ (by omega)) h); omega
    · have h2 := e4.mp h1
      by_cases h3 : i.val = 4 * l + 1
      · rw [h3, e6.mp h3]
      · have h4 := fun h' => h3 (e6.mpr h')
        rw [f4 i h1.1 (by omega), f4 j h2.1 (by omega)] at h
        have := q2' _ (by omega) _ (by omega) h; omega
    · omega
  have madj : ∀ i j, G.Adj (f i) (f j) ↔ Core (2 * l + 2) false i.val j.val := by
    -- the matching of missing pairs
    have hmat : ∀ i j, i.val < l → 2 * l + 1 ≤ j.val → j.val < 3 * l + 1 →
        (G.Adj (f i) (f j) ↔ j.val ≠ 2 * l + 1 + i.val) := by
      intro i j hi hj hj'
      have hpi := p1 _ hi
      rw [f1 i hi, f3 j hj hj']
      constructor
      · intro h e
        rw [show j.val - (2 * l + 1) = i.val by omega] at h
        exact μ2 _ hpi h
      · intro h; by_contra h'
        have := μ3 _ hpi _ (μ1 _ (p1 (j.val - (2 * l + 1)) (by omega))) h'
        have := p2 _ (by omega) _ hi (μi _ (p1 _ (by omega)) _ hpi this)
        omega
    have key : ∀ i j, i.val < 2 * l + 1 → 2 * l + 1 ≤ j.val → j.val < 4 * l + 2 →
        (G.Adj (f i) (f j) ↔ Core (2 * l + 2) false i.val j.val) := by
      intro i j hi hj hj'
      rw [core_iff]
      by_cases h1 : i.val < l
      · by_cases h2 : j.val < 3 * l + 1
        · rw [hmat i j h1 hj h2]; omega
        · exact iff_of_true (D.comQ _ (mem_union_left _ (g1 i h1)) _ (g4 j (by omega) hj'))
            (by omega)
      · refine iff_of_true (D.comP _ (g2 i (by omega) hi) _ (mem_union.mpr ?_)) (by omega)
        by_cases h2 : j.val < 3 * l + 1
        exacts [Or.inl (g3 j hj h2), Or.inr (g4 j (by omega) hj')]
    have keyz : ∀ i j, i.val = 4 * l + 2 →
        (G.Adj (f i) (f j) ↔ Core (2 * l + 2) false i.val j.val) := by
      intro i j hi
      rw [f6 i hi, D.zadj, m1, m3, core_iff]; omega
    have csymm : ∀ i j : ℕ, Core (2 * l + 2) false i j ↔ Core (2 * l + 2) false j i := by
      intro i j; rw [core_iff, core_iff]; omega
    have inP : ∀ i, i.val < 2 * l + 1 → f i ∈ P₁ ∪ P₀ := fun i hi => mem_union.mpr (by
      by_cases h1 : i.val < l
      exacts [Or.inl (g1 i h1), Or.inr (g2 i (by omega) hi)])
    have inQ : ∀ i, 2 * l + 1 ≤ i.val → i.val < 4 * l + 2 → f i ∈ Q₁ ∪ Q₀ := fun i hi hi' =>
      mem_union.mpr (by
        by_cases h1 : i.val < 3 * l + 1
        exacts [Or.inl (g3 i hi h1), Or.inr (g4 i (by omega) hi')])
    intro i j
    by_cases hi : i.val = 4 * l + 2
    · exact keyz i j hi
    by_cases hj : j.val = 4 * l + 2
    · rw [G.adj_comm, csymm]; exact keyz j i hj
    by_cases hi' : i.val < 2 * l + 1 <;> by_cases hj' : j.val < 2 * l + 1
    · refine iff_of_false (D.indP _ (inP i hi') _ (inP j hj')) ?_
      rw [core_iff]; omega
    · exact key i j hi' (by omega) (by omega)
    · rw [G.adj_comm, csymm]; exact key j i hj' (by omega) (by omega)
    · refine iff_of_false (D.indQ _ (inQ i (by omega) (by omega)) _
        (inQ j (by omega) (by omega))) ?_
      rw [core_iff]; omega
  refine ⟨⟨f, hinj⟩, ?_, madj, m5, m6, m2, m4⟩
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    refine (D.cover (f i)).mpr ?_
    rw [m1, m2, m3, m4, m5]; omega
  · rw [card_image_of_injective _ (Function.Embedding.injective _), card_univ, Fintype.card_fin]
    have : S ⊆ insert z ((P₁ ∪ P₀) ∪ (Q₁ ∪ Q₀)) := fun v hv => by
      simp only [mem_insert, mem_union]; exact (D.cover v).mp hv
    refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
    have a1 := card_union_le (P₁ ∪ P₀) (Q₁ ∪ Q₀)
    have a2 := card_union_le P₁ P₀
    have a3 := card_union_le Q₁ Q₀
    rw [D.cP₁, D.cP₀] at a2
    rw [D.cQ₁, D.cQ₀] at a3
    omega

end

end HouWangEvenLinearStars
