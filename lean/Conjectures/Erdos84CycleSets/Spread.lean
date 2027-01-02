import Conjectures.Erdos84CycleSets.Nested
import Conjectures.Erdos84CycleSets.Savings
import Mathlib.Data.Nat.Log

/-!
# A connected region that meets a rim often makes its length rich

Sections 2 and 4 of `THINNING.md`.
-/

set_option linter.style.header false

open Finset SimpleGraph

namespace Erdos84CycleSets

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : ℕ → V} {h : ℕ} {Off : Set V}

/-- There is a link of length at most `m` between two rim positions that avoids `W`. -/
def Joined (G : SimpleGraph V) (c : ℕ → V) (Off : Set V) (W : Finset V) (m a b : ℕ) : Prop :=
  c a ∉ W ∧ c b ∉ W ∧ ∃ ℓ ≤ m, Link G (Off \ W) (c a) (c b) ℓ

omit [DecidableEq V] in
lemma Joined.symm {W : Finset V} {m a b : ℕ} (hj : Joined G c Off W m a b) :
    Joined G c Off W m b a := by
  obtain ⟨h1, h2, ℓ, h3, h4⟩ := hj
  exact ⟨h2, h1, ℓ, h3, h4.symm⟩

omit [DecidableEq V] in
lemma Joined.mono {W W' : Finset V} {m a b : ℕ} (hj : Joined G c Off W m a b) (hW : W' ⊆ W) :
    Joined G c Off W' m a b := by
  obtain ⟨h1, h2, ℓ, h3, h4, h5⟩ := hj
  refine ⟨fun h => h1 (hW h), fun h => h2 (hW h), ℓ, h3, h4, h5.mono ?_⟩
  exact Set.insert_subset_insert (Set.insert_subset_insert
    (Set.sdiff_subset_sdiff_right (by exact_mod_cast hW)))

/-- Either `j` disjoint detours with positive savings exist, or after the deletion of few vertices
every detour with a positive saving passes one of `j` cut positions. -/
lemma detours_or_cuts (hr : Rim G c h) (hOff : Disjoint Off (seg c 1 h)) (m : ℕ) :
    ∀ (j : ℕ) (W₀ : Finset V) (lo : ℕ), 1 ≤ lo → lo ≤ h →
      (∃ D : Multiset ℕ, D.card = j ∧ (∀ d ∈ D, 0 < d) ∧ ∃ W ⊆ Off \ W₀, Savings G c lo h W D) ∨
      ∃ (Q : Finset ℕ) (W₁ : Finset V), #Q ≤ j ∧ W₀ ⊆ W₁ ∧ #W₁ ≤ #W₀ + j * (m + 1) ∧
        ∀ a b, lo ≤ a → a + m < b → b ≤ h → Joined G c Off W₁ m a b → ∃ q ∈ Q, a < q ∧ q < b := by
  classical
  intro j
  induction j with
  | zero =>
    intro W₀ lo h1 h2
    exact .inl ⟨0, rfl, by simp, ∅, Set.empty_subset _, hr.savings_zero h1 h2 le_rfl⟩
  | succ j ih =>
    intro W₀ lo h1 h2
    by_cases hex : ∃ b, ∃ a, lo ≤ a ∧ a + m < b ∧ b ≤ h ∧ Joined G c Off W₀ m a b
    swap
    · push Not at hex
      exact .inr ⟨∅, W₀, by simp, subset_rfl, by omega, fun a b h3 h4 h5 h6 =>
        absurd h6 (hex b a h3 h4 h5)⟩
    obtain ⟨a, h3, h4, h5, ha, hb, ℓ, h6, h7⟩ := Nat.find_spec hex
    have hmin : ∀ b', b' < Nat.find hex → _ := fun b' => Nat.find_min hex (m := b')
    set b := Nat.find hex with hbdef
    obtain ⟨Wp, p1, p2, p3, -⟩ := h7.exists_interior
    set W₀' := W₀ ∪ (Wp ∪ {c a, c b}) with hW₀'
    have hc : #W₀' ≤ #W₀ + (m + 1) := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      have := card_union_le Wp {c a, c b}
      have := card_le_two (a := c a) (b := c b)
      omega
    have hWpOff : (Wp : Set V) ⊆ Off := p1.trans Set.sdiff_subset
    rcases ih W₀' b (by omega) h5 with ⟨D, hD, hDp, W, hW, s⟩ | ⟨Q, W₁, hQ, hW, hWc, hQ2⟩
    · left
      have hWOff : W ⊆ Off := hW.trans Set.sdiff_subset
      have s1 := ((hr.savings_zero h1 h3 (by omega)).append hr h1 h3 (by omega) h5
        (p3.savings hr (by omega) h5 (by omega)) (Set.empty_disjoint _)
        (hOff.mono_left hWpOff) (Set.empty_disjoint _)).append hr h1 (by omega) h5 le_rfl s
        (by rw [Set.empty_union]; exact hOff.mono_left hWpOff) (hOff.mono_left hWOff) (by
          rw [Set.empty_union, Set.disjoint_left]
          intro x hx hx'
          exact (hW hx').2 (by
            rw [hW₀']; push_cast; exact .inr (.inl hx)))
      refine ⟨_, ?_, ?_, _, ?_, s1⟩
      · simp [hD, add_comm]
      · intro d hd
        simp only [zero_add, Multiset.mem_add, Multiset.mem_singleton] at hd
        rcases hd with rfl | hd
        · omega
        · exact hDp d hd
      · rintro x ((hx | hx) | hx)
        · exact absurd hx (Set.notMem_empty _)
        · exact p1 hx
        · refine ⟨(hW hx).1, fun h8 => (hW hx).2 ?_⟩
          rw [hW₀']; push_cast; exact .inl h8
    · right
      refine ⟨insert b Q, W₁, (card_insert_le _ _).trans (by omega),
        subset_union_left.trans hW, by rw [Nat.succ_mul]; omega, fun a' b' g1 g2 g3 g4 => ?_⟩
      have hbW : c b ∈ W₁ := hW (by simp [hW₀'])
      have hne : ∀ x, c x ∉ W₁ → x ≠ b := fun x hx he => hx (he ▸ hbW)
      have := hne a' g4.1
      have := hne b' g4.2.1
      have hbb : b ≤ b' := by
        by_contra! hlt
        exact hmin b' hlt ⟨a', g1, g2, g3, g4.mono (subset_union_left.trans hW)⟩
      by_cases hab : b ≤ a'
      · obtain ⟨q, hq, hq2⟩ := hQ2 a' b' hab g2 g3 g4
        exact ⟨q, mem_insert_of_mem hq, hq2⟩
      · exact ⟨b, mem_insert_self _ _, by omega, by omega⟩

/-- **Sections 2 and 4 of `THINNING.md`.** Let `X` be a set of vertices that stays connected with
short paths after the deletion of any `B` vertices. If a rim of length `h` has at least `B` vertices
in `X`, then `h` is rich. -/
theorem rich_of_region (hr : Rim G c h) {X : Finset V} {B d r L : ℕ} (hr2 : 2 ≤ r)
    (hXL : #X ≤ 2 ^ L)
    (hconn : ∀ Z : Finset V, #Z ≤ B → ∀ x ∈ X, x ∉ Z → ∀ y ∈ X, y ∉ Z →
      NearIn G {v | v ∈ X ∧ v ∉ Z} x y d)
    (hT : B ≤ #((Icc 1 h).filter fun i => c i ∈ X))
    (hB : 8 * d + 4 * (r + 1) ^ 2 * (4 * d + 1) ^ 2 * (2 + 8 * r * L) + 3 + r * (2 * d + 1) ≤ B) :
    Rich (cycleLengths G) r h := by
  classical
  set Off : Set V := {v | v ∈ X ∧ v ∉ seg c 1 h} with hOffdef
  have hOff : Disjoint Off (seg c 1 h) := Set.disjoint_left.2 fun x hx => hx.2
  have h3 := hr.three_le
  set Θ := 4 * d + 2 * (r + 1) ^ 2 * (4 * d + 1) ^ 2 * (2 + 8 * r * L) with hΘ
  have hB2 : 2 * Θ + 3 + r * (2 * d + 1) ≤ B := by
    refine le_trans (le_of_eq ?_) hB
    rw [hΘ]; ring
  clear_value Θ
  rcases detours_or_cuts hr hOff (2 * d) r ∅ 1 le_rfl (by omega) with
    ⟨D, hD, hDp, W, -, s⟩ | ⟨Q, W₁, hQ, -, hWc, hcut⟩
  · subst hD; exact s.rich hr hr2 hDp
  rw [card_empty, zero_add] at hWc
  set T := (Icc 1 h).filter fun i => c i ∈ X with hTdef
  set T' := T.filter fun i => c i ∉ W₁ with hT'
  have hmT : ∀ {i}, i ∈ T' → 1 ≤ i ∧ i ≤ h ∧ c i ∈ X ∧ c i ∉ W₁ := fun hi => by
    obtain ⟨h4, h5⟩ := mem_filter.1 hi
    obtain ⟨h6, h7⟩ := mem_filter.1 h4
    rw [mem_Icc] at h6
    exact ⟨h6.1, h6.2, h7, h5⟩
  have hinj : Set.InjOn c (Icc 1 h : Finset ℕ) := by
    have := hr.inj
    rwa [coe_Icc]
  have hT'c : #T ≤ #T' + #W₁ := by
    have h4 : #(T.filter fun i => ¬ c i ∉ W₁) ≤ #W₁ := by
      refine card_le_card_of_injOn c (fun i hi => ?_) (hinj.mono ?_)
      · exact not_not.1 (mem_filter.1 hi).2
      · exact coe_subset.2 ((filter_subset _ _).trans (filter_subset _ _))
    have h5 : #T' + #(T.filter fun i => ¬ c i ∉ W₁) = #T := by
      rw [hT']
      convert card_filter_add_card_filter_not (s := T) fun i => c i ∉ W₁
    omega
  let J : ℕ → ℕ → Prop := Joined G c Off W₁ d
  have hJsymm : ∀ a b, J a b → J b a := fun a b h => h.symm
  have hJne : ∀ a b, J a b → a ≠ b := by
    rintro a b ⟨-, -, ℓ, -, h4, -⟩ rfl
    exact h4 rfl
  -- minimum degree
  have hdeg : ∀ a ∈ T', 2 * Θ + 1 ≤ #(T'.filter (J a)) := by
    intro a ha
    by_contra! hlt
    set N := T'.filter (J a) with hN
    obtain ⟨a1, a2, a3, a4⟩ := hmT ha
    obtain ⟨b, hb, hbn⟩ : ∃ b ∈ T', b ∉ insert a N := by
      by_contra! hc
      have := card_le_card (show T' ⊆ insert a N from hc)
      have := card_insert_le a N
      omega
    obtain ⟨b1, b2, b3, b4⟩ := hmT hb
    rw [mem_insert, not_or] at hbn
    set Z := W₁ ∪ N.image c with hZ
    have hZc : #Z ≤ B := by
      have : #Z ≤ #W₁ + #(N.image c) := card_union_le W₁ (N.image c)
      have := card_image_le (s := N) (f := c)
      omega
    have hnZ : ∀ i ∈ T', i ∉ N → c i ∉ Z := by
      intro i hi hiN hiZ
      rcases mem_union.1 hiZ with h5 | h5
      · exact (hmT hi).2.2.2 h5
      · obtain ⟨i', hi', he⟩ := mem_image.1 h5
        have h6 := hmT (mem_filter.1 hi').1
        have h7 := hmT hi
        have := hinj (mem_coe.2 (mem_Icc.2 ⟨h6.1, h6.2.1⟩)) (mem_coe.2 (mem_Icc.2 ⟨h7.1, h7.2.1⟩)) he
        exact hiN (this ▸ hi')
    have haN : a ∉ N := fun h5 => hJne a a (mem_filter.1 h5).2 rfl
    have hne : c a ≠ c b := fun he => hbn.1 (hinj (mem_coe.2 (mem_Icc.2 ⟨b1, b2⟩))
      (mem_coe.2 (mem_Icc.2 ⟨a1, a2⟩)) he.symm)
    obtain ⟨ℓ, h5, h6⟩ := (hconn Z hZc (c a) a3 (hnZ a ha haN) (c b) b3
      (hnZ b hb hbn.2)).exists_path
    obtain ⟨x, hx1, hx2, ℓ', h7, h8⟩ := exists_first_hit (C := seg c 1 h) hne
      ⟨b, ⟨b1, b2⟩, rfl⟩ h6
    obtain ⟨i, hi, rfl⟩ := hx1
    have hxW : c i ∉ W₁ := fun h9 => hx2.2 (mem_union_left _ h9)
    have hiT : i ∈ T' := mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 hi, hx2.1⟩, hxW⟩
    have hJi : J a i := ⟨a4, hxW, ℓ', h7.trans h5, h8.1, h8.2.mono (Set.insert_subset_insert
      (Set.insert_subset_insert fun y hy => ⟨⟨hy.1.1, hy.2⟩, fun h9 => hy.1.2
        (mem_union_left _ h9)⟩))⟩
    exact hx2.2 (mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hiT, hJi⟩)))
  -- the edges
  set P := (T' ×ˢ T').filter fun p => p.1 < p.2 ∧ J p.1 p.2 with hP
  have hlow : #T' * (2 * Θ + 1) ≤ 2 * #P := by
    have h4 : ∑ a ∈ T', #(T'.filter (J a)) = #((T' ×ˢ T').filter fun p => J p.1 p.2) := by
      rw [card_filter, sum_product]
      simp_rw [card_filter]
    have h5 : #((T' ×ˢ T').filter fun p => J p.1 p.2) ≤ #P + #(P.image Prod.swap) := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      obtain ⟨h6, h7⟩ := mem_filter.1 hp
      obtain ⟨h8, h9⟩ := mem_product.1 h6
      rcases lt_or_gt_of_ne (hJne _ _ h7) with h10 | h10
      · exact mem_union_left _ (mem_filter.2 ⟨h6, h10, h7⟩)
      · exact mem_union_right _ (mem_image.2 ⟨(p.2, p.1),
          mem_filter.2 ⟨mem_product.2 ⟨h9, h8⟩, h10, hJsymm _ _ h7⟩, rfl⟩)
    have h6 := card_image_le (s := P) (f := Prod.swap)
    have h7 : #T' * (2 * Θ + 1) ≤ ∑ a ∈ T', #(T'.filter (J a)) := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hdeg
    omega
  -- ranks
  let ρ : ℕ → ℕ := fun a => #(T'.filter fun x => x < a)
  have hρ : ∀ a ∈ T', ∀ b, a < b → ρ a < ρ b := fun a ha b hab =>
    card_lt_card ⟨fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, by
      have := (mem_filter.1 hx).2; omega⟩,
      fun h4 => by have := (mem_filter.1 (h4 (mem_filter.2 ⟨ha, hab⟩))).2; omega⟩
  have hρi : ∀ a ∈ T', ∀ b ∈ T', ρ a < ρ b → a < b := fun a ha b hb hab => by
    rcases lt_trichotomy a b with h4 | h4 | h4
    · exact h4
    · subst h4; omega
    · have := hρ b hb a h4; omega
  set K := Nat.clog 2 #T' with hK
  have hKT : #T' ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
  have hρK : ∀ a ∈ T', ρ a < 2 ^ K := fun a ha => lt_of_lt_of_le
    (card_lt_card ⟨filter_subset _ _, fun h4 => by
      have := (mem_filter.1 (h4 ha)).2; omega⟩) hKT
  have hT'pos : 2 ≤ #T' := by omega
  have hK2 : 2 ^ K ≤ 2 * #T' := by
    have h4 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < #T' by omega)
    have h5 : 1 ≤ K := Nat.clog_pos (by norm_num) hT'pos
    have h6 : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    rw [← hK, Nat.pred_eq_sub_one] at h4
    omega
  have hKL : K ≤ L := by
    refine Nat.clog_le_of_le_pow ?_
    refine le_trans ?_ hXL
    exact card_le_card_of_injOn c (fun i hi => (hmT hi).2.2.1)
      (hinj.mono (coe_subset.2 ((filter_subset _ _).trans (filter_subset _ _))))
  -- colours
  let γ : ℕ → ℕ := fun a => #(Q.filter fun q => q < a)
  have hγr : ∀ a, γ a < r + 1 := fun a =>
    Nat.lt_succ_of_le ((card_le_card (filter_subset _ _)).trans hQ)
  have hγm : ∀ a b, a ≤ b → γ a ≤ γ b := fun a b hab => card_le_card fun q hq =>
    mem_filter.2 ⟨(mem_filter.1 hq).1, by have := (mem_filter.1 hq).2; omega⟩
  have hγc : ∀ a b, a + 2 * d < b → 1 ≤ a → b ≤ h → Joined G c Off W₁ (2 * d) a b →
      γ a < γ b := by
    intro a b hab h4 h5 h6
    obtain ⟨q, hq, h7, h8⟩ := hcut a b h4 hab h5 h6
    exact card_lt_card ⟨fun q hq => mem_filter.2 ⟨(mem_filter.1 hq).1, by
      have := (mem_filter.1 hq).2; omega⟩, fun h9 => by
      have := (mem_filter.1 (h9 (mem_filter.2 ⟨hq, h8⟩))).2; omega⟩
  let col : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p =>
    ((γ p.1, γ p.2), (p.1 % (4 * d + 1), p.2 % (4 * d + 1)))
  by_contra hnot
  have hclass : ∀ κ, #((P.filter fun p => p.1 + 4 * d < p.2).filter fun p => col p = κ) ≤
      (2 + 8 * r * L) * (2 * #T') := by
    intro κ
    set C := (P.filter fun p => p.1 + 4 * d < p.2).filter fun p => col p = κ with hC
    have hCm : ∀ p ∈ C, p.1 ∈ T' ∧ p.2 ∈ T' ∧ p.1 + 4 * d < p.2 ∧ J p.1 p.2 ∧ col p = κ := by
      intro p hp
      obtain ⟨h4, h5⟩ := mem_filter.1 hp
      obtain ⟨h6, h7⟩ := mem_filter.1 h4
      obtain ⟨h8, h9⟩ := mem_filter.1 h6
      obtain ⟨h10, h11⟩ := mem_product.1 h8
      exact ⟨h10, h11, h7, h9.2, h5⟩
    have hγ12 : ∀ p ∈ C, γ p.1 < γ p.2 := by
      intro p hp
      obtain ⟨h4, h5, h6, h7, -⟩ := hCm p hp
      refine hγc _ _ (by omega) (hmT h4).1 (hmT h5).2.1 ?_
      obtain ⟨g1, g2, ℓ, g3, g4⟩ := h7
      exact ⟨g1, g2, ℓ, by omega, g4⟩
    by_contra! hbig
    have hinjC : Set.InjOn (fun p : ℕ × ℕ => (ρ p.1, ρ p.2)) (C : Set (ℕ × ℕ)) := by
      intro p hp p' hp' he
      have h4 := hCm p hp
      have h5 := hCm p' hp'
      simp only [Prod.mk.injEq] at he
      have h6 : ∀ a ∈ T', ∀ b ∈ T', ρ a = ρ b → a = b := fun a ha b hb hab => by
        rcases lt_trichotomy a b with h7 | h7 | h7
        · have := hρ a ha b h7; omega
        · exact h7
        · have := hρ b hb a h7; omega
      exact Prod.ext (h6 _ h4.1 _ h5.1 he.1) (h6 _ h4.2.1 _ h5.2.1 he.2)
    obtain ⟨I, hI, f, g, hfg, hch⟩ := nested_rectangles (K := K) (r := r)
      (E := C.image fun p => (ρ p.1, ρ p.2)) (fun p hp => by
        obtain ⟨p, hp0, rfl⟩ := mem_image.1 hp
        exact ⟨hρK _ (hCm p hp0).1, hρK _ (hCm p hp0).2.1⟩) (by
        rw [card_image_of_injOn hinjC]
        refine lt_of_le_of_lt ?_ hbig
        gcongr)
    have hpre : ∀ i, ∃ p p' : ℕ × ℕ, i ∈ I → p ∈ C ∧ p' ∈ C ∧ (ρ p.1, ρ p.2) = f i ∧
        (ρ p'.1, ρ p'.2) = g i := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨p, hp, h4⟩ := mem_image.1 (hfg i hi).1
        obtain ⟨p', hp', h5⟩ := mem_image.1 (hfg i hi).2.1
        exact ⟨p, p', fun _ => ⟨hp, hp', h4, h5⟩⟩
      · exact ⟨0, 0, fun h => absurd h hi⟩
    choose p p' hp using hpre
    have hlink : ∀ x : ℕ × ℕ, ∃ (ℓ : ℕ) (U : Finset V), x ∈ C → ℓ ≤ d ∧ (U : Set V) ⊆ Off \ W₁ ∧
        Link G U (c x.1) (c x.2) ℓ ∧ ∀ y ∈ U, NearIn G (insert (c x.1) (Off \ W₁)) (c x.1) y ℓ := by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨-, -, ℓ, h4, h5⟩ := (hCm x hx).2.2.2.1
        obtain ⟨U, h6, -, h7, h8⟩ := h5.exists_interior
        exact ⟨ℓ, U, fun _ => ⟨h4, h6, h7, h8⟩⟩
      · exact ⟨0, ∅, fun h => absurd h hx⟩
    choose len U hU using hlink
    have hdis : ∀ x ∈ C, ∀ y ∈ C, x.1 < y.1 → Disjoint (U x : Set V) (U y) := by
      intro x hx y hy hxy
      refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨x1, -, -, x4⟩ := hU x hx
      obtain ⟨y1, -, -, y4⟩ := hU y hy
      obtain ⟨k1, k2, k3, k4, k5⟩ := hCm x hx
      obtain ⟨l1, l2, l3, l4, l5⟩ := hCm y hy
      have hne : c x.1 ≠ c y.1 := fun he => by
        have := hinj (mem_coe.2 (mem_Icc.2 ⟨(hmT k1).1, (hmT k1).2.1⟩))
          (mem_coe.2 (mem_Icc.2 ⟨(hmT l1).1, (hmT l1).2.1⟩)) he
        omega
      obtain ⟨ℓ, h4, h5⟩ := Link.of_near hne (x4 z hz) (y4 z hz')
      have h6 := k5.trans l5.symm
      simp only [col, Prod.mk.injEq] at h6
      have h7 : x.1 + 4 * d < y.1 := by
        have e1 := Nat.div_add_mod x.1 (4 * d + 1)
        have e2 := Nat.div_add_mod y.1 (4 * d + 1)
        rw [h6.2.1] at e1
        have h8 : x.1 / (4 * d + 1) < y.1 / (4 * d + 1) := by
          by_contra! h9
          have := Nat.mul_le_mul_left (4 * d + 1) h9
          omega
        have := Nat.mul_le_mul_left (4 * d + 1) (Nat.succ_le_of_lt h8)
        rw [Nat.succ_eq_add_one, Nat.mul_add] at this
        omega
      have := hγc x.1 y.1 (by omega) (hmT k1).1 (hmT l1).2.1
        ⟨(hmT k1).2.2.2, (hmT l1).2.2.2, ℓ, by omega, h5⟩
      omega
    have hres : ∀ x ∈ C, ∀ y ∈ C, x.1 < y.1 → x.1 + 4 * d < y.1 := by
      intro x hx y hy hxy
      have h6 := (hCm x hx).2.2.2.2.trans (hCm y hy).2.2.2.2.symm
      simp only [col, Prod.mk.injEq] at h6
      have e1 := Nat.div_add_mod x.1 (4 * d + 1)
      have e2 := Nat.div_add_mod y.1 (4 * d + 1)
      rw [h6.2.1] at e1
      have h8 : x.1 / (4 * d + 1) < y.1 / (4 * d + 1) := by
        by_contra! h9
        have := Nat.mul_le_mul_left (4 * d + 1) h9
        omega
      have := Nat.mul_le_mul_left (4 * d + 1) (Nat.succ_le_of_lt h8)
      rw [Nat.succ_eq_add_one, Nat.mul_add] at this
      omega
    have hord : ∀ i ∈ I, (p i).1 < (p' i).1 ∧ (p i).2 < (p' i).2 ∧ (p' i).1 < (p i).2 := by
      intro i hi
      obtain ⟨q1, q2, q3, q4⟩ := hp i hi
      obtain ⟨-, -, s1, s2⟩ := hfg i hi
      rw [← q3, ← q4] at s1 s2
      refine ⟨hρi _ (hCm _ q1).1 _ (hCm _ q2).1 s1, hρi _ (hCm _ q1).2.1 _ (hCm _ q2).2.1 s2, ?_⟩
      by_contra! hle
      have h4 := hγm _ _ hle
      have h5 := hγ12 _ q1
      have h6 := (hCm _ q1).2.2.2.2.trans (hCm _ q2).2.2.2.2.symm
      simp only [col, Prod.mk.injEq] at h6
      omega
    have hnest : ∀ i ∈ I, ∀ j ∈ I, i < j → (p' i).1 < (p j).1 ∧ (p' j).2 < (p i).2 := by
      intro i hi j hj hij
      obtain ⟨q1, q2, q3, q4⟩ := hp i hi
      obtain ⟨t1, t2, t3, t4⟩ := hp j hj
      have s := hch i hi j hj hij
      rw [← q3, ← q4, ← t3, ← t4] at s
      exact ⟨hρi _ (hCm _ q2).1 _ (hCm _ t1).1 s.1, hρi _ (hCm _ t2).2.1 _ (hCm _ q1).2.1 s.2⟩
    have hUrim : ∀ x ∈ C, Disjoint (U x : Set V) (seg c 1 h) := fun x hx =>
      hOff.mono_left ((hU x hx).2.1.trans Set.sdiff_subset)
    obtain ⟨D, hD, hDp, W, -, s⟩ := exists_savings_of_nested hr (a := fun i => (p i).1)
      (b := fun i => (p' i).1) (e := fun i => (p i).2) (f := fun i => (p' i).2)
      (ℓ₁ := fun i => len (p i)) (ℓ₂ := fun i => len (p' i)) (U₁ := fun i => U (p i))
      (U₂ := fun i => U (p' i)) I (fun i hi => (hU _ (hp i hi).1).2.2.1)
      (fun i hi => (hU _ (hp i hi).2.1).2.2.1) (fun i hi => hUrim _ (hp i hi).1)
      (fun i hi => hUrim _ (hp i hi).2.1)
      (fun i hi => hdis _ (hp i hi).1 _ (hp i hi).2.1 (hord i hi).1)
      (fun i hi j hj hij => by
        have a1 := hord i hi
        have a2 := hord j hj
        have a3 := (hnest i hi j hj hij).1
        have b1 := hp i hi
        have b2 := hp j hj
        simp only [Set.disjoint_union_left, Set.disjoint_union_right]
        exact ⟨⟨hdis _ b1.1 _ b2.1 (by omega), hdis _ b1.2.1 _ b2.1 (by omega)⟩,
          hdis _ b1.1 _ b2.2.1 (by omega), hdis _ b1.2.1 _ b2.2.1 (by omega)⟩)
      (fun i hi => ⟨(hord i hi).1, (hord i hi).2.2.le, (hord i hi).2.1⟩)
      (fun i hi => by
        have a1 := hres _ (hp i hi).1 _ (hp i hi).2.1 (hord i hi).1
        have a2 := (hord i hi).2.1
        have a3 := (hU _ (hp i hi).1).1
        have a4 := (hU _ (hp i hi).2.1).1
        omega) hnest 1 h le_rfl (by omega) le_rfl (fun i hi =>
          ⟨(hmT (hCm _ (hp i hi).1).1).1, (hmT (hCm _ (hp i hi).2.1).2.1).2.1⟩)
    rw [hI] at hD
    subst hD
    exact hnot (s.rich hr hr2 hDp)
  have hnear : #(P.filter fun p => ¬ p.1 + 4 * d < p.2) ≤ #T' * (4 * d) := by
    have h4 : ∀ p ∈ P.filter fun p => ¬ p.1 + 4 * d < p.2, p.1 ∈ T' := fun p hp =>
      (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1
    rw [card_eq_sum_card_fiberwise (fun p hp => h4 p hp)]
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a _ => ?_
    have h5 : #((P.filter fun p => ¬ p.1 + 4 * d < p.2).filter fun p => p.1 = a) ≤
        #(Icc (a + 1) (a + 4 * d)) := by
      refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp p' hp' he => ?_
      · obtain ⟨h6, h7⟩ := mem_filter.1 hp
        obtain ⟨h8, h9⟩ := mem_filter.1 h6
        have h10 := (mem_filter.1 h8).2.1
        rw [coe_Icc, Set.mem_Icc]; omega
      · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) he
    simpa using h5
  have hfar : #(P.filter fun p => p.1 + 4 * d < p.2) ≤
      (r + 1) ^ 2 * (4 * d + 1) ^ 2 * ((2 + 8 * r * L) * (2 * #T')) := by
    have h4 : ∀ p ∈ P.filter fun p => p.1 + 4 * d < p.2, col p ∈
        (range (r + 1) ×ˢ range (r + 1)) ×ˢ (range (4 * d + 1) ×ˢ range (4 * d + 1)) := by
      intro p _
      simp only [col, mem_product, mem_range]
      exact ⟨⟨hγr _, hγr _⟩, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    rw [card_eq_sum_card_fiberwise (fun p hp => h4 p hp)]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => hclass κ).trans (le_of_eq ?_)
    simp only [card_product, card_range, smul_eq_mul]
    ring
  have h4 := card_filter_add_card_filter_not (s := P) fun p => p.1 + 4 * d < p.2
  have h5 : #P ≤ #T' * Θ := by
    rw [← h4, hΘ]
    calc _ ≤ (r + 1) ^ 2 * (4 * d + 1) ^ 2 * ((2 + 8 * r * L) * (2 * #T')) + #T' * (4 * d) :=
          Nat.add_le_add hfar hnear
      _ = _ := by ring
  have h6 : #T' * (2 * Θ + 1) = 2 * (#T' * Θ) + #T' := by ring
  omega

end Erdos84CycleSets
