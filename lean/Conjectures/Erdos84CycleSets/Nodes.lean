import Conjectures.Erdos84CycleSets.Cert
import Conjectures.Erdos84CycleSets.CutBound
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Links at the nodes of an interval decomposition

The median decomposition of a family of links, and the systems of lengths attached to the links
stored at one node.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-- **The median decomposition.** Fewer than `2 ^ d` links in an interval are distributed to nodes at
depths below `d`. A node `(lo, j, hi)` stores links in `[lo, hi]` across its cut `j`, the intervals
of the nodes at one depth are pairwise disjoint, and each of them contains a link. The interval of a
node at depth `i` contains its cut and fewer than `2 ^ (d - i)` links. -/
lemma exists_nodes (d : ℕ) : ∀ (F : Finset (ℕ × ℕ)) (lo hi : ℕ), #F < 2 ^ d →
    (∀ p ∈ F, lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi) → ∃ N : ℕ → Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ F, ∃ i < d, ∃ v ∈ N i, v.1 ≤ p.1 ∧ p.1 ≤ v.2.1 ∧ v.2.1 < p.2 ∧ p.2 ≤ v.2.2) ∧
      (∀ i, ∀ v ∈ N i, lo ≤ v.1 ∧ v.2.2 ≤ hi ∧ ∃ p ∈ F, v.1 ≤ p.1 ∧ p.2 ≤ v.2.2) ∧
      (∀ i, ∀ v ∈ N i, ∀ v' ∈ N i, v ≠ v' → v.2.2 < v'.1 ∨ v'.2.2 < v.1) ∧
      ∀ i, ∀ v ∈ N i, v.2.1 ≤ v.2.2 ∧ #{p ∈ F | v.1 ≤ p.1 ∧ p.2 ≤ v.2.2} * 2 ^ i < 2 ^ d := by
  classical
  induction d with
  | zero =>
    intro F lo hi hF _
    have : F = ∅ := by rw [pow_zero] at hF; exact card_eq_zero.1 (by omega)
    subst this
    exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
  | succ d ih =>
    intro F lo hi hF hr
    rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
    set Pr : ℕ → Prop := fun j => 2 * #{p ∈ F | p.2 ≤ j} ≤ #F with hPr
    set j := Nat.findGreatest Pr hi with hj
    have hFpos : 0 < #F := card_pos.2 ⟨p₀, hp₀⟩
    have hPlo : Pr lo := by
      have : ({p ∈ F | p.2 ≤ lo} : Finset _) = ∅ := by
        refine filter_eq_empty_iff.2 fun p hp => ?_
        have := hr p hp; omega
      simp only [hPr, this]; simp
    have hlohi : lo ≤ hi := by have := hr p₀ hp₀; omega
    have hPj : Pr j := Nat.findGreatest_spec hlohi hPlo
    have hloj : lo ≤ j := Nat.le_findGreatest hlohi hPlo
    have hjhi : j < hi := by
      refine lt_of_le_of_ne (Nat.findGreatest_le _) fun h => ?_
      rw [h] at hPj
      have : ({p ∈ F | p.2 ≤ hi} : Finset _) = F := filter_true_of_mem fun p hp => (hr p hp).2.2
      simp only [hPr, this] at hPj
      omega
    have hPj1 : ¬ Pr (j + 1) := fun h => by
      have := Nat.le_findGreatest (P := Pr) (n := hi) (by omega) h
      omega
    set A := F.filter fun p => p.2 ≤ j with hA
    set B := F.filter fun p => j < p.1 with hB
    have hAc : 2 * #A ≤ #F := hPj
    have hBc : 2 * #B ≤ #F := by
      have h1 : #B + #{p ∈ F | p.2 ≤ j + 1} ≤ #F := by
        rw [← card_union_of_disjoint]
        · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        · refine disjoint_left.2 fun p hp hp' => ?_
          rw [hB, mem_filter] at hp
          rw [mem_filter] at hp'
          have := hr p hp.1; omega
      simp only [hPr] at hPj1
      omega
    rw [pow_succ] at hF
    obtain ⟨NA, a1, a2, a3, a4⟩ := ih A lo j (by omega) fun p hp => by
      rw [hA, mem_filter] at hp
      have := hr p hp.1; omega
    obtain ⟨NB, b1, b2, b3, b4⟩ := ih B (j + 1) hi (by omega) fun p hp => by
      rw [hB, mem_filter] at hp
      have := hr p hp.1; omega
    refine ⟨fun i => match i with | 0 => {(lo, j, hi)} | i + 1 => NA i ∪ NB i, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have h1 := hr p hp
      rcases le_or_gt p.2 j with h2 | h2
      · obtain ⟨i, hi', v, hv, h3⟩ := a1 p (mem_filter.2 ⟨hp, h2⟩)
        exact ⟨i + 1, by omega, v, mem_union_left _ hv, h3⟩
      rcases lt_or_ge j p.1 with h3 | h3
      · obtain ⟨i, hi', v, hv, h3⟩ := b1 p (mem_filter.2 ⟨hp, h3⟩)
        exact ⟨i + 1, by omega, v, mem_union_right _ hv, h3⟩
      · exact ⟨0, by omega, _, mem_singleton_self _, h1.1, h3, h2, h1.2.2⟩
    · rintro (_ | i) v hv
      · simp only [mem_singleton] at hv
        subst hv
        have := hr p₀ hp₀
        exact ⟨le_rfl, le_rfl, p₀, hp₀, this.1, this.2.2⟩
      · simp only [mem_union] at hv
        rcases hv with hv | hv
        · obtain ⟨h1, h2, p, hp, h3⟩ := a2 i v hv
          exact ⟨h1, by omega, p, (mem_filter.1 hp).1, h3⟩
        · obtain ⟨h1, h2, p, hp, h3⟩ := b2 i v hv
          exact ⟨by omega, h2, p, (mem_filter.1 hp).1, h3⟩
    · rintro (_ | i) v hv v' hv' hne
      · simp only [mem_singleton] at hv hv'
        exact absurd (hv.trans hv'.symm) hne
      · simp only [mem_union] at hv hv'
        rcases hv with hv | hv <;> rcases hv' with hv' | hv'
        · exact a3 i v hv v' hv' hne
        · have := (a2 i v hv).2.1
          have := (b2 i v' hv').1
          omega
        · have := (a2 i v' hv').2.1
          have := (b2 i v hv).1
          omega
        · exact b3 i v hv v' hv' hne
    · rintro (_ | i) v hv
      · simp only [mem_singleton] at hv
        subst hv
        have h1 := card_filter_le F fun p => lo ≤ p.1 ∧ p.2 ≤ hi
        rw [pow_zero, mul_one, pow_succ]
        exact ⟨hjhi.le, h1.trans_lt hF⟩
      · simp only [mem_union] at hv
        rw [pow_succ, pow_succ, ← mul_assoc]
        rcases hv with hv | hv
        · refine ⟨(a4 i v hv).1, Nat.mul_lt_mul_of_pos_right ?_ two_pos⟩
          refine (Nat.mul_le_mul_right _ (card_le_card fun p hp => ?_)).trans_lt (a4 i v hv).2
          obtain ⟨h1, h2⟩ := mem_filter.1 hp
          have := (a2 i v hv).2.1
          exact mem_filter.2 ⟨mem_filter.2 ⟨h1, by omega⟩, h2⟩
        · refine ⟨(b4 i v hv).1, Nat.mul_lt_mul_of_pos_right ?_ two_pos⟩
          refine (Nat.mul_le_mul_right _ (card_le_card fun p hp => ?_)).trans_lt (b4 i v hv).2
          obtain ⟨h1, h2⟩ := mem_filter.1 hp
          have := (b2 i v hv).1
          exact mem_filter.2 ⟨mem_filter.2 ⟨h1, by omega⟩, h2⟩

/-! ### Coordinates of links -/

/-- The coordinates `x = a + b` and `y = b - a` of a link. -/
def coord (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ) + p.2, (p.2 : ℤ) - p.1)

lemma coord_injective : Function.Injective coord := fun p q h => by
  simp only [coord, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- The links of `F` with coordinates in `X`. -/
def pull (F : Finset (ℕ × ℕ)) (X : Finset (ℤ × ℤ)) : Finset (ℕ × ℕ) := F.filter fun p => coord p ∈ X

lemma pull_subset (F : Finset (ℕ × ℕ)) (X : Finset (ℤ × ℤ)) : pull F X ⊆ F := filter_subset _ _

lemma card_pull_le (F : Finset (ℕ × ℕ)) (X : Finset (ℤ × ℤ)) : #(pull F X) ≤ #X :=
  card_le_card_of_injOn coord (fun _ hp => (mem_filter.1 hp).2) coord_injective.injOn

lemma pull_mono (F : Finset (ℕ × ℕ)) {X Y : Finset (ℤ × ℤ)} (h : X ⊆ Y) : pull F X ⊆ pull F Y :=
  fun _ hp => mem_filter.2 ⟨(mem_filter.1 hp).1, h (mem_filter.1 hp).2⟩

lemma subset_pull {F X : Finset (ℕ × ℕ)} {Y : Finset (ℤ × ℤ)} (hX : X ⊆ F)
    (h : ∀ p ∈ X, coord p ∈ Y) : X ⊆ pull F Y := fun p hp => mem_filter.2 ⟨hX hp, h p hp⟩

section

variable {V : Type*} {G : SimpleGraph V} {c : ℕ → V} {h s : ℕ} {w : ℕ × ℕ → V}
  {F : Finset (ℕ × ℕ)} {lo hi j : ℕ}

/-- The forced path lengths at one cut. -/
lemma Links.path_forcing (hL : Links G c h s w F) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (hcut : ∀ p ∈ F, lo ≤ p.1 ∧ p.1 ≤ j ∧ j < p.2 ∧ p.2 ≤ hi) :
    Forcing (F.image coord) (fun X => (fun ℓ : ℕ => (ℓ : ℤ)) '' pathLens c h s w lo hi (pull F X))
      (hi - lo) s where
  three := by
    intro _ hp _ hq _ hr h1 h2 h3
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
    obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
    obtain ⟨r, hrF, rfl⟩ := mem_image.1 hr; replace hr := hrF
    simp only [coord, abs_lt] at h1 h2 h3
    have cp := hcut p hp
    have cq := hcut q hq
    obtain ⟨ℓ, h4, h5⟩ := hL.path_three hlo hhi hp hq hr cp.1 (by omega) (by omega) (by omega)
      (by omega) cq.2.2.2
    refine ⟨ℓ, pathLens_mono (subset_pull (by simp [insert_subset_iff, hp, hq, hr]) ?_) h4, ?_⟩
    · simp
    · simp only [coord]; omega
  four := by
    intro _ hp _ hq _ hr _ ht h1 h2 h3 h4
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
    obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
    obtain ⟨r, hrF, rfl⟩ := mem_image.1 hr; replace hr := hrF
    obtain ⟨t, htF, rfl⟩ := mem_image.1 ht; replace ht := htF
    simp only [coord, abs_lt] at h1 h2 h3 h4
    have cp := hcut p hp
    have cq := hcut q hq
    have ct := hcut t ht
    obtain ⟨ℓ, h5, h6⟩ := hL.path_four hlo hhi hp hq hr ht cp.1 (by omega) (by omega) (by omega)
      ct.2.1 cq.2.2.1 (by omega) (by omega) (by omega) ct.2.2.2
    refine ⟨ℓ, pathLens_mono (subset_pull (by simp [insert_subset_iff, hp, hq, hr, ht]) ?_) h5, ?_⟩
    · simp
    · simp only [coord]; omega

/-- The path system at one node. -/
lemma Links.pathSystem (hL : Links G c h s w F) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (hcut : ∀ p ∈ F, lo ≤ p.1 ∧ p.1 ≤ j ∧ j < p.2 ∧ p.2 ≤ hi) {P : ℕ}
    (hP : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ∃ X ⊆ F, #X ≤ 4 ∧ ℓ ∈ pathLens c h s w lo hi X) → #T ≤ P) :
    PathSystem (F.image coord)
      (fun X => (fun ℓ : ℕ => (ℓ : ℤ)) '' pathLens c h s w lo hi (pull F X)) (hi - lo) s P where
  forcing := hL.path_forcing hlo hhi hcut
  one := by
    intro _ hp
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
    have cp := hcut p hp
    obtain ⟨ℓ, h1, h2⟩ := hL.path_one hlo hhi hp cp.1 cp.2.2.2
    exact ⟨ℓ, pathLens_mono (subset_pull (by simpa) (by simp)) h1, by simp only [coord]; omega⟩
  cross := by
    intro _ hp _ hq h1
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
    obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
    simp only [coord, abs_lt] at h1
    have cp := hcut p hp
    have cq := hcut q hq
    obtain ⟨ℓ, h2, h3⟩ := hL.path_cross hlo hhi hp hq cp.1 (by omega) cq.2.1 cp.2.2.1 (by omega)
      cq.2.2.2
    refine ⟨ℓ, pathLens_mono (subset_pull (by simp [insert_subset_iff, hp, hq]) (by simp)) h2, ?_⟩
    simp only [coord]; omega
  few := by
    intro T hT
    have h1 : #(T.image Int.toNat) = #T := card_image_of_injOn fun l hl l' hl' h => by
      obtain ⟨_, _, _, ℓ, _, rfl⟩ := hT l hl
      obtain ⟨_, _, _, ℓ', _, rfl⟩ := hT l' hl'
      simp only at h ⊢; omega
    rw [← h1]
    refine hP _ fun ℓ hℓ => ?_
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hℓ
    obtain ⟨X, _, h2, ℓ, h3, rfl⟩ := hT l hl
    exact ⟨_, pull_subset F X, (card_pull_le F X).trans h2, by simpa using h3⟩

/-- The certificate system at one cut. -/
lemma Links.certSystem (hL : Links G c h s w F) (hcut : ∀ p ∈ F, p.1 ≤ j ∧ j < p.2) {q L : ℕ}
    (hC : ∀ X ⊆ F, #X * L ^ 2 ≤ q → ∀ T : Finset ℕ, (T : Set ℕ) ⊆ cycLens c h s w X → #T < q) :
    CertSystem (F.image coord)
      (fun X => (fun ℓ : ℕ => (ℓ : ℤ)) '' cycLens c h s w (pull F X)) h s q L := by
  have hcut' : ∀ p ∈ F, 1 ≤ p.1 ∧ p.1 ≤ j ∧ j < p.2 ∧ p.2 ≤ h := fun p hp =>
    ⟨hL.left p hp, (hcut p hp).1, (hcut p hp).2, hL.right p hp⟩
  have hs : (1 : ℤ) ≤ s := by rcases hL.kind with rfl | rfl <;> norm_num
  -- closing paths along the whole rim
  have hclose : ∀ X, ∀ l ∈ (fun ℓ : ℕ => (ℓ : ℤ)) '' pathLens c h s w 1 h (pull F X), 2 ≤ l →
      l + 1 ∈ (fun ℓ : ℕ => (ℓ : ℤ)) '' cycLens c h s w (pull F X) := by
    rintro X _ ⟨ℓ, hℓ, rfl⟩ h2
    exact ⟨ℓ + 1, hL.close hℓ (by simp only at h2; omega), by push_cast; ring⟩
  have hforce := hL.path_forcing (lo := 1) le_rfl le_rfl hcut'
  have hbd : ∀ p ∈ F, 1 ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 ≤ h := fun p hp => by
    have := hL.gap p hp
    have := hcut' p hp
    omega
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro X Y hXY _ ⟨ℓ, h1, rfl⟩
    exact ⟨ℓ, cycLens_mono (pull_mono F hXY) h1, rfl⟩
  · intro p hp q hq r hr h1 h2 h3
    have h4 := hforce.three p hp q hq r hr h1 h2 h3
    have h5 := hclose _ _ h4 ?_
    · convert h5 using 1; push_cast; ring
    · obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
      obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
      obtain ⟨r, hrF, rfl⟩ := mem_image.1 hr; replace hr := hrF
      have := hbd p hp
      have := hbd q hq
      have := hbd r hr
      simp only [coord, abs_lt] at h1 h2 h3 ⊢
      push_cast
      omega
  · intro p hp q hq r hr t ht h1 h2 h3 h3'
    have h4 := hforce.four p hp q hq r hr t ht h1 h2 h3 h3'
    have h5 := hclose _ _ h4 ?_
    · convert h5 using 1; push_cast; ring
    · obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
      obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
      obtain ⟨r, hrF, rfl⟩ := mem_image.1 hr; replace hr := hrF
      obtain ⟨t, htF, rfl⟩ := mem_image.1 ht; replace ht := htF
      have := hcut' p hp
      have := hcut' q hq
      have := hcut' r hr
      have := hcut' t ht
      simp only [coord, abs_lt] at h1 h2 h3 h3' ⊢
      push_cast
      omega
  · intro _ hp _ hq _ hr _ ht h1 h2 h3 h4 h5 h6
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
    obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
    obtain ⟨r, hrF, rfl⟩ := mem_image.1 hr; replace hr := hrF
    obtain ⟨t, htF, rfl⟩ := mem_image.1 ht; replace ht := htF
    have cp := hcut' p hp
    have cq := hcut' q hq
    have cr := hcut' r hr
    have ct := hcut' t ht
    have key : ∀ r t : ℕ × ℕ, r ∈ F → t ∈ F → r.1 < t.1 →
        |(coord p).2 - (coord r).2| < (coord p).1 - (coord r).1 →
        |(coord p).2 - (coord t).2| < (coord p).1 - (coord t).1 →
        |(coord q).2 - (coord r).2| < (coord q).1 - (coord r).1 →
        |(coord q).2 - (coord t).2| < (coord q).1 - (coord t).1 → r.2 ≠ t.2 →
        (h : ℤ) - ((coord p).2 - (coord q).2) - max |(coord t).1 - (coord r).1|
          |(coord t).2 - (coord r).2| + 4 * s ∈ (fun ℓ : ℕ => (ℓ : ℤ)) ''
            cycLens c h s w (pull F {coord p, coord q, coord r, coord t}) := by
      intro r t hr ht hrt h2 h3 h4 h5 hne
      have cr := hcut' r hr
      have ct := hcut' t ht
      have hsub : ({p, q, r, t} : Finset (ℕ × ℕ)) ⊆
          pull F {coord p, coord q, coord r, coord t} :=
        subset_pull (by simp [insert_subset_iff, hp, hq, hr, ht]) (by simp)
      simp only [coord, abs_lt] at h1 h2 h3 h4 h5
      rcases lt_or_gt_of_ne hne with h7 | h7
      · obtain ⟨ℓ, k1, k2⟩ := hL.path_four_left (lo := 1) (hi := h) le_rfl le_rfl hp hq hr ht cr.1
          hrt (by omega) (by omega) cq.2.1 cr.2.2.1 h7 (by omega) (by omega) cp.2.2.2
        refine ⟨ℓ + 1, hL.close (pathLens_mono hsub k1) (by omega), ?_⟩
        rw [max_eq_left]
        · rw [abs_of_nonneg (by simp only [coord]; omega)]
          simp only [coord]; push_cast; omega
        · rw [abs_of_nonneg (a := (coord t).1 - (coord r).1) (by simp only [coord]; omega), abs_le]
          simp only [coord]; omega
      · obtain ⟨ℓ, k1, k2⟩ := hL.path_four_nested (lo := 1) (hi := h) le_rfl le_rfl hp hq hr ht
          cr.1 hrt (by omega) (by omega) cq.2.1 ct.2.2.1 h7 (by omega) (by omega) cp.2.2.2
        refine ⟨ℓ + 1, hL.close (pathLens_mono hsub k1) (by omega), ?_⟩
        rw [max_eq_right]
        · rw [abs_of_nonpos (by simp only [coord]; omega)]
          simp only [coord]; push_cast; omega
        · rw [abs_of_nonpos (a := (coord t).2 - (coord r).2) (by simp only [coord]; omega), abs_le]
          simp only [coord]; omega
    have hne1 : r.1 ≠ t.1 ∧ r.2 ≠ t.2 := by
      constructor <;> intro h7 <;> apply h6 <;> simp only [coord, h7]
      · congr 1; ring
      · rw [← abs_neg]; congr 1; ring
    rcases lt_or_gt_of_ne hne1.1 with h7 | h7
    · exact key r t hr ht h7 h2 h3 h4 h5 hne1.2
    · have h8 := key t r ht hr h7 h3 h2 h5 h4 hne1.2.symm
      rw [abs_sub_comm (coord r).1, abs_sub_comm (coord r).2] at h8
      rwa [show ({coord p, coord q, coord r, coord t} : Finset (ℤ × ℤ)) =
        {coord p, coord q, coord t, coord r} by ext x; simp only [mem_insert, mem_singleton]; tauto]
  · intro _ hp _ hq hne
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
    obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
    have cp := hcut' p hp
    have cq := hcut' q hq
    obtain ⟨t, h1, h2, ℓ, h3, h4⟩ := hL.pair hp hq (fun h => hne (by rw [h])) cp.2.1 cp.2.2.1
      cq.2.1 cq.2.2.1
    refine ⟨t, by omega, fun h5 => ?_, ℓ, cycLens_mono (subset_pull
      (by simp [insert_subset_iff, hp, hq]) (by simp)) h3, ?_⟩
    · have := h2 (fun h6 => h5 ?_) (fun h6 => h5 ?_)
      · omega
      · simp only [coord, h6]; congr 1; ring
      · simp only [coord, h6]; rw [← abs_neg]; congr 1; ring
    · simp only
      rw [h4]
      congr 1
      simp only [coord]
      rcases abs_cases ((p.1 : ℤ) - q.1) with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
      rcases abs_cases ((p.2 : ℤ) - q.2) with ⟨k3, k4⟩ | ⟨k3, k4⟩ <;>
      rcases abs_cases ((p.1 : ℤ) + p.2 - (q.1 + q.2)) with ⟨k5, k6⟩ | ⟨k5, k6⟩ <;>
      rcases abs_cases ((p.2 : ℤ) - p.1 - (q.2 - q.1)) with ⟨k7, k8⟩ | ⟨k7, k8⟩ <;>
      rw [k1, k3, k5, k7] <;> omega
  · intro X _ hX T hT
    have h1 : #(T.image Int.toNat) = #T := card_image_of_injOn fun l hl l' hl' h => by
      obtain ⟨ℓ, _, rfl⟩ := hT l hl
      obtain ⟨ℓ', _, rfl⟩ := hT l' hl'
      simp only at h ⊢; omega
    rw [← h1]
    refine hC _ (pull_subset F X) ((Nat.mul_le_mul_right _ (card_pull_le F X)).trans hX) _ ?_
    intro ℓ hℓ
    obtain ⟨l, hl, rfl⟩ := mem_image.1 (mem_coe.1 hℓ)
    obtain ⟨ℓ, h3, rfl⟩ := hT l hl
    simpa using h3

/-! ### The bounds at one cut in real form -/

private lemma base_size {y : ℝ} (hy : 1 ≤ y) {P : ℕ} (hP : y ^ 3 = P) :
    ∃ b : ℕ, 2 ≤ b ∧ (b : ℝ) ≤ 3 * y ^ 2 ∧ ∀ k : ℕ, ((k * P / b : ℕ) : ℝ) ≤ k * y := by
  refine ⟨⌈y ^ 2⌉₊ + 1, ?_, ?_, fun k => ?_⟩
  · have : 0 < ⌈y ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega
  · have := Nat.ceil_lt_add_one (show 0 ≤ y ^ 2 by positivity)
    push_cast; nlinarith
  · have h1 : y ^ 2 ≤ ((⌈y ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (y ^ 2)]
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast at h1 ⊢
    rw [← hP]
    calc (k : ℝ) * y ^ 3 = k * y * y ^ 2 := by ring
      _ ≤ _ := by gcongr

private lemma coord_bounds (hL : Links G c h s w F) {L : ℕ} (hhL : h ≤ 2 ^ L) :
    (∀ p ∈ F.image coord, ∀ q ∈ F.image coord, p.1 - q.1 < 2 ^ (L + 1)) ∧
      ∀ p ∈ F.image coord, ∀ q ∈ F.image coord, p.2 - q.2 < 2 ^ (L + 1) := by
  have h0 : (h : ℤ) ≤ 2 ^ L := by exact_mod_cast hhL
  constructor <;>
  · intro _ hp _ hq
    obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp; replace hp := hpF
    obtain ⟨q, hqF, rfl⟩ := mem_image.1 hq; replace hq := hqF
    have h1 := hL.left p hp
    have h2 := hL.right p hp
    have h3 := hL.gap p hp
    have h4 := hL.left q hq
    have h5 := hL.right q hq
    have h6 := hL.gap q hq
    rw [pow_succ]
    simp only [coord]
    omega

private lemma coord_injOn (hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ))) :
    Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) (F.image coord : Finset (ℤ × ℤ)) := by
  intro _ hp _ hq h1
  obtain ⟨p, hpF, rfl⟩ := mem_image.1 (mem_coe.1 hp)
  obtain ⟨q, hqF, rfl⟩ := mem_image.1 (mem_coe.1 hq)
  simp only [coord] at h1
  rw [hinj hpF hqF (by omega)]

/-- The path bound at a node, where `y` is the cube root of the number `P` of path lengths. -/
lemma Links.node_path_bound (hL : Links G c h s w F)
    (hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ))) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (hcut : ∀ p ∈ F, lo ≤ p.1 ∧ p.1 ≤ j ∧ j < p.2 ∧ p.2 ≤ hi) {P L : ℕ} (hL1 : 1 ≤ L)
    (hhL : h ≤ 2 ^ L)
    (hP : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ∃ X ⊆ F, #X ≤ 4 ∧ ℓ ∈ pathLens c h s w lo hi X) → #T ≤ P)
    {y : ℝ} (hy : 1 ≤ y) (hyP : y ^ 3 = P) : (#F : ℝ) ≤ 2 * 10 ^ 6 * L * y ^ 5 := by
  obtain ⟨b, hb, hb2, hb3⟩ := base_size hy hyP
  obtain ⟨m, hm, hm'⟩ := path_bound (hL.pathSystem hlo hhi hcut hP) (coord_injOn hinj)
    (Λ := L + 1) (b := b) (by omega) hb (coord_bounds hL hhL).1 (coord_bounds hL hhL).2
  rw [card_image_of_injective _ coord_injective] at hm
  have hm1 : (#F : ℝ) ≤ 16 * b * P + m := by exact_mod_cast hm
  have hm2 : (m : ℝ) ^ 2 ≤ 2592 * ((L + 1) * ((4 * P / b : ℕ) + 2)) *
      (P * (20 * P) * (16000 * (L + 1) * (41 * P))) := by exact_mod_cast hm'
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hd := hb3 4
  rw [← hyP] at hm1 hm2
  have h1 : (m : ℝ) ^ 2 ≤ (10 ^ 6 * L * y ^ 5) ^ 2 := by
    refine hm2.trans ?_
    calc 2592 * (((L : ℝ) + 1) * ((4 * P / b : ℕ) + 2)) *
          (y ^ 3 * (20 * y ^ 3) * (16000 * (L + 1) * (41 * y ^ 3)))
        ≤ 2592 * ((2 * L) * (6 * y)) *
          (y ^ 3 * (20 * y ^ 3) * (16000 * (2 * L) * (41 * y ^ 3))) := by
          gcongr
          · linarith
          · push_cast at hd ⊢; linarith
          · linarith
      _ = 816168960000 * (L ^ 2 * y ^ 10) := by ring
      _ ≤ 10 ^ 12 * (L ^ 2 * y ^ 10) := by gcongr; norm_num
      _ = _ := by ring
  have h2 : (m : ℝ) ≤ 10 ^ 6 * L * y ^ 5 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have h3 : (16 : ℝ) * b * y ^ 3 ≤ 48 * (L * y ^ 5) := by
    calc (16 : ℝ) * b * y ^ 3 ≤ 16 * (3 * y ^ 2) * y ^ 3 := by gcongr
      _ = 48 * (1 * y ^ 5) := by ring
      _ ≤ _ := by gcongr
  have h4 : 0 ≤ (L : ℝ) * y ^ 5 := by positivity
  nlinarith

/-- The certificate bound at a cut, where `x` is the cube root of `q`. -/
lemma Links.node_cert_bound (hL : Links G c h s w F)
    (hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ))) (hcut : ∀ p ∈ F, p.1 ≤ j ∧ j < p.2) {q L : ℕ}
    (hL1 : 1 ≤ L) (hhL : h ≤ 2 ^ L)
    (hC : ∀ X ⊆ F, #X * L ^ 2 ≤ q → ∀ T : Finset ℕ, (T : Set ℕ) ⊆ cycLens c h s w X → #T < q)
    {x : ℝ} (hx : 1 ≤ x) (hxq : x ^ 3 = q) (hlarge : 45 * (L : ℝ) ^ 2 ≤ x) :
    (#F : ℝ) ≤ 3 * 10 ^ 9 * L ^ 3 * x ^ 5 := by
  obtain ⟨b, hb, hb2, hb3⟩ := base_size hx hxq
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hbq : (b + 40 * q / b + 2) * L ^ 2 ≤ q := by
    have h1 : (((b + 40 * q / b + 2) * L ^ 2 : ℕ) : ℝ) ≤ q := by
      have h40 := hb3 40
      push_cast at h40 ⊢
      calc ((b : ℝ) + (40 * q / b : ℕ) + 2) * L ^ 2 ≤ (3 * x ^ 2 + 40 * x + 2) * L ^ 2 := by
            gcongr
        _ ≤ (45 * x ^ 2) * L ^ 2 := by gcongr; nlinarith
        _ = x ^ 2 * (45 * L ^ 2) := by ring
        _ ≤ x ^ 2 * x := by gcongr
        _ = q := by rw [← hxq]; ring
    exact_mod_cast h1
  obtain ⟨m, hm, hm'⟩ := cert_bound (hL.certSystem hcut hC) (coord_injOn hinj)
    (Λ := L + 1) (b := b) (by omega) hb hL1 hbq (coord_bounds hL hhL).1 (coord_bounds hL hhL).2
  rw [card_image_of_injective _ coord_injective] at hm
  have hm1 : (#F : ℝ) ≤ 2 * (16 * b * (32 * q) + m) := by exact_mod_cast hm
  have hm2 : (m : ℝ) ^ 2 ≤ 2592 * ((L + 1) * ((4 * q / b : ℕ) + 2)) *
      (32 * q * (40 * q) * (16000 * (L + 1) * (81 * 80 ^ 2 * L ^ 4 * q + 80 * q))) := by
    exact_mod_cast hm'
  have hd := hb3 4
  rw [← hxq] at hm1 hm2
  have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL1'
  have h1 : (m : ℝ) ^ 2 ≤ (10 ^ 9 * L ^ 3 * x ^ 5) ^ 2 := by
    refine hm2.trans ?_
    calc 2592 * (((L : ℝ) + 1) * ((4 * q / b : ℕ) + 2)) * (32 * x ^ 3 * (40 * x ^ 3) *
          (16000 * (L + 1) * (81 * 80 ^ 2 * L ^ 4 * x ^ 3 + 80 * x ^ 3)))
        ≤ 2592 * ((2 * L) * (6 * x)) * (32 * x ^ 3 * (40 * x ^ 3) *
          (16000 * (2 * L) * (81 * 80 ^ 2 * L ^ 4 * x ^ 3 + 80 * L ^ 4 * x ^ 3))) := by
          gcongr
          · linarith
          · push_cast at hd ⊢; linarith
          · linarith
          · linarith
      _ = 660553806643200000 * (L ^ 6 * x ^ 10) := by ring
      _ ≤ 10 ^ 18 * (L ^ 6 * x ^ 10) := by gcongr; norm_num
      _ = _ := by ring
  have h2 : (m : ℝ) ≤ 10 ^ 9 * L ^ 3 * x ^ 5 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1'
  have h3 : (16 : ℝ) * b * (32 * x ^ 3) ≤ 1536 * (L ^ 3 * x ^ 5) := by
    calc (16 : ℝ) * b * (32 * x ^ 3) ≤ 16 * (3 * x ^ 2) * (32 * x ^ 3) := by gcongr
      _ = 1536 * (1 * x ^ 5) := by ring
      _ ≤ _ := by gcongr
  have h4 : 0 ≤ (L : ℝ) ^ 3 * x ^ 5 := by positivity
  nlinarith

end

end Erdos84CycleSets
