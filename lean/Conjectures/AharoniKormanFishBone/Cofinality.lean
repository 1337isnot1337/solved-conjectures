import Conjectures.AharoniKormanFishBone.Good
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Cardinals of uncountable cofinality

Lemmas 20, 21 and 22 and Proposition 23 of the written proof.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

/-- The statement `(M_ν)`: sets with at most `ν` elements in posets of finite width have spines. -/
def SpineUpTo (ν : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [PartialOrder P] [ChainCover P] (Q : Set P), #Q ≤ ν → HasSpine Q

/-- The statement `(S_ν)`. -/
def TowerSplit (ν : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [PartialOrder P] [ChainCover P] (δ : Cardinal.{u}), ℵ₀ ≤ δ → δ < ν →
    ∀ V h : Set P, Tower ν V h → ∃ (b : Bool) (l : Set P), Good V b l ∧ δ ≤ sig V b l ∧
      sig V b l < ν ∧ ∃ φ, SpinePartition V φ ∧ Room V b l V φ

variable {P : Type u} [PartialOrder P] {κ ν δ σ : Cardinal.{u}}
variable {b : Bool} {V e T : Set P}

lemma iUnion_nat_le (hσ : ℵ₀ ≤ σ) {A : ℕ → Set P} (h : ∀ n, #(A n) ≤ σ) :
    #(⋃ n, A n : Set P) ≤ σ := by
  have h1 := mk_iUnion_le (fun n : ULift.{u} ℕ => A n.down)
  have h2 : (⋃ n : ULift.{u} ℕ, A n.down) = ⋃ n, A n := by
    ext x; simp
  rw [h2] at h1
  exact h1.trans (mul_le_of_le hσ (by simpa using hσ) (ciSup_le' fun n => h _))

/-- An up-end `h` whose down-closure contains the large set `X` has a term above many elements
of `X`. -/
lemma exists_large_initial (hδ : ℵ₀ ≤ δ) {h X : Set P} (hh : ∀ x ∈ h, ∀ y ∈ h, x ≤ y ∨ y ≤ x)
    (hX : X ⊆ Dn h) (hδX : δ < #X) : ∃ s ∈ h, δ ≤ #(X ∩ Iic s : Set P) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Y, hYX, hY⟩ := le_mk_iff_exists_subset.1 hδX.le
  choose! g hg hg' using fun x (hx : x ∈ X) => hX hx
  have h1 : X ⊆ ⋃ y : Y, X ∩ Iic (g y) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Y, g x ≤ g y := by
      by_contra h2
      push Not at h2
      have h3 : Y ⊆ X ∩ Iic (g x) := fun y hy => ⟨hYX hy, (hg' y (hYX hy)).trans
        ((hh _ (hg x hx) _ (hg y (hYX hy))).resolve_left (h2 y hy))⟩
      exact absurd (hcon _ (hg x hx)) (not_lt.2 (hY ▸ mono_card h3))
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hx, (hg' x hx).trans hxy⟩
  have h2 := (mono_card h1).trans (mk_iUnion_le _)
  rw [hY] at h2
  exact absurd (h2.trans (mul_le_of_le hδ le_rfl (ciSup_le' fun y =>
    (hcon _ (hg _ (hYX y.2))).le))) (not_le.2 hδX)

/-- **Lemma 20.** -/
theorem lemma_20 {h : Set P} (hV : Tower ν V h) {t : P} (ht : t ∈ h) {m : Cardinal.{u}}
    (hm : ℵ₀ ≤ m) (hmν : m < ν) : ∃ t' ∈ h, t < t' ∧ m ≤ #{v ∈ V | t ≤ v ∧ v ≤ t'} := by
  have hν := hm.trans hmν.le
  have h1 : m < #{v ∈ V | t ≤ v} := by
    refine hmν.trans_le ?_
    by_contra hlt
    have h2 : V ⊆ {v ∈ V | t ≤ v} ∪ {v ∈ V | ¬ t ≤ v} := fun x hx => by
      by_cases h : t ≤ x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    exact absurd (hV.card.ge.trans (mono_card h2))
      (not_le.2 (union_lt hν (not_le.1 hlt) (hV.small t ht)))
  obtain ⟨s, hs, hs'⟩ := exists_large_initial hm hV.end_.2.1 (fun x hx => hV.dom hx.1) h1
  obtain ⟨r, hr, hr1, hr2⟩ := BEnd.common (b := true) hV.end_ ht hs
  obtain ⟨q, hq, hrq⟩ := DEnd.exists_lt (P := Pᵒᵈ) le_rfl (dEnd_dual.2 hV.end_) hr
  replace hrq : r < q := hrq
  exact ⟨q, hq, lt_of_le_of_lt hr1.2 hrq, hs'.trans (mono_card fun x hx =>
    ⟨hx.1.1, hx.1.2, (le_trans hx.2 hr2.2).trans hrq.le⟩)⟩

/-- The conclusion of Lemma 21 for `B = B₁ ∩ B₂`. -/
structure Cut (V : Set P) (σ : Cardinal.{u}) (B₁ B₂ : Set P) : Prop where
  sub₁ : B₁ ⊆ V
  sub₂ : B₂ ⊆ V
  up : ∀ x ∈ B₁, ∀ y ∈ V, x ≤ y → y ∈ B₁
  dn : ∀ x ∈ B₂, ∀ y ∈ V, y ≤ x → y ∈ B₂
  card : #(B₁ ∩ B₂ : Set P) = σ
  below : B₁ ≠ V → ∀ k ∈ B₁ ∩ B₂, σ ≤ #(B₁ ∩ B₂ ∩ Iio k : Set P)
  above : B₂ ≠ V → ∀ k ∈ B₁ ∩ B₂, σ ≤ #(B₁ ∩ B₂ ∩ Ioi k : Set P)
  inc : #{u ∈ V | ∃ k ∈ B₁ ∩ B₂, u ∈ I k} ≤ σ

/-- A sequence of cardinals below `ν` has a supremum below `ν` if the cofinality of `ν` is
uncountable. -/
lemma iSup_nat_lt (hν : ℵ₀ < ν.ord.cof) {m : ℕ → Cardinal.{u}} (hm : ∀ n, m n < ν) :
    ⨆ n, m n < ν :=
  Cardinal.lift_iSup_lt_of_lt_cof_ord (by simpa using hν) hm

/-- **Lemma 21** in case (1). -/
theorem lemma_21_1 (hcof : ℵ₀ < ν.ord.cof) (hδ : ℵ₀ ≤ δ) (hδν : δ < ν) {h : Set P}
    (hV : Tower ν V h) : ∃ (σ : Cardinal.{u}) (B : Set P), δ ≤ σ ∧ σ < ν ∧ Cut V σ V B := by
  let d : P → Cardinal.{u} := fun t => #{v ∈ V | ¬ t ≤ v}
  have hstep : ∀ t : h, ∃ t' : h, t.1 < t'.1 ∧
      max (d t.1) δ ≤ #{v ∈ V | t.1 ≤ v ∧ v ≤ t'.1} := fun t => by
    obtain ⟨t', ht', h1, h2⟩ := lemma_20 hV t.2 (hδ.trans (le_max_right (d t.1) δ))
      (max_lt (hV.small t t.2) hδν)
    exact ⟨⟨t', ht'⟩, h1, h2⟩
  choose nxt h1 h2 using hstep
  let t : ℕ → h := fun n => Nat.rec ⟨_, hV.end_.1.some_mem⟩ (fun _ t => nxt t) n
  have hlt : ∀ n, (t n).1 < (t (n + 1)).1 := fun n => h1 (t n)
  have hmono : Monotone fun n => (t n).1 := monotone_nat_of_le_succ fun n => (hlt n).le
  let m : ℕ → Cardinal.{u} := fun n => max (d (t n).1) δ
  have hmmono : Monotone m := fun i j hij => max_le_max_right δ
    (mono_card fun x hx => ⟨hx.1, fun h => hx.2 ((hmono hij).trans h)⟩)
  have hmle : ∀ n, m n ≤ ⨆ n, m n := fun n => le_ciSup Cardinal.bddAbove_of_small n
  have hδσ : δ ≤ ⨆ n, m n := (le_max_right _ _).trans (hmle 0)
  have hσ := hδ.trans hδσ
  let B : Set P := {v ∈ V | ∃ n, v ≤ (t n).1}
  have hBeq : V ∩ B = B := inter_eq_right.2 fun _ hx => hx.1
  have habove : ∀ k ∈ B, ⨆ n, m n ≤ #(B ∩ Ioi k : Set P) := by
    rintro k ⟨hk, n, hkn⟩
    refine ciSup_le' fun r => (hmmono (le_max_left r (n + 1))).trans ((h2 (t _)).trans
      (mono_card fun x hx => ⟨⟨hx.1, max r (n + 1) + 1, hx.2.2⟩, ?_⟩))
    exact ((hkn.trans_lt (hlt n)).trans_le (hmono (le_max_right r (n + 1)))).trans_le hx.2.1
  have hBcard : #B ≤ ⨆ n, m n := by
    refine (mono_card (B := ⋃ n, {v ∈ V | ¬ (t (n + 1)).1 ≤ v}) ?_).trans
      (iUnion_nat_le hσ fun n => (le_max_left _ δ).trans (hmle (n + 1)))
    rintro x ⟨hx, n, hxn⟩
    exact mem_iUnion.2 ⟨n, hx, fun h => not_lt_of_ge (h.trans hxn) (hlt n)⟩
  refine ⟨⨆ n, m n, B, hδσ, iSup_nat_lt hcof fun n => max_lt (hV.small _ (t n).2) hδν,
    ⟨le_rfl, fun _ hx => hx.1, fun _ _ _ hy _ => hy, fun x hx y hy hyx =>
      ⟨hy, hx.2.imp fun n hn => hyx.trans hn⟩, ?_, fun h => absurd rfl h, fun _ k hk => ?_, ?_⟩⟩
  · rw [hBeq]
    refine hBcard.antisymm ((habove (t 0).1 ⟨hV.sub (t 0).2, 0, le_rfl⟩).trans
      (mono_card inter_subset_left))
  · rw [hBeq] at hk ⊢; exact habove k hk
  · refine (mono_card (B := ⋃ n, {v ∈ V | ¬ (t n).1 ≤ v}) ?_).trans
      (iUnion_nat_le hσ fun n => (le_max_left _ δ).trans (hmle n))
    rintro u ⟨hu, k, ⟨-, -, n, hkn⟩, huk⟩
    exact mem_iUnion.2 ⟨n, hu, fun h => huk.1 (hkn.trans h)⟩

/-- **Lemma 21** in case (2). -/
theorem lemma_21_2 (hcof : ℵ₀ < ν.ord.cof) (hδ : ℵ₀ ≤ δ) (hδν : δ < ν) {p : P} (hp : p ∈ V)
    {h h' : Set P} (hV : Tower ν {v ∈ V | ¬ v < p} h)
    (hV' : @Tower Pᵒᵈ _ ν {v ∈ V | ¬ p < v} h') :
    ∃ (σ : Cardinal.{u}) (B₁ B₂ : Set P), δ ≤ σ ∧ σ < ν ∧ Cut V σ B₁ B₂ := by
  have hν : ℵ₀ ≤ ν := hδ.trans hδν.le
  let N : P × P → Cardinal.{u} := fun q => #{v ∈ V | ¬ q.1 ≤ v ∧ ¬ v ≤ q.2}
  have hN : ∀ t ∈ h, ∀ s ∈ h', N (t, s) < ν := fun t ht s hs => by
    refine (mono_card (B := {v ∈ {v ∈ V | ¬ v < p} | ¬ t ≤ v} ∪
      {v ∈ {v ∈ V | ¬ p < v} | ¬ v ≤ s}) ?_).trans_lt
        (union_lt hν (hV.small t ht) (hV'.small s hs))
    rintro x ⟨hx, h1, h2⟩
    by_cases h3 : x < p
    · exact Or.inr ⟨⟨hx, h3.asymm⟩, h2⟩
    · exact Or.inl ⟨⟨hx, h3⟩, h1⟩
  let A : Type u := {q : P × P // q.1 ∈ h ∧ q.2 ∈ h' ∧ p < q.1 ∧ q.2 < p}
  have hstep : ∀ q : A, ∃ q' : A, q.1.1 < q'.1.1 ∧ q'.1.2 < q.1.2 ∧
      max (N q.1) δ ≤ #{v ∈ V | q.1.1 ≤ v ∧ v ≤ q'.1.1} ∧
      max (N q.1) δ ≤ #{v ∈ V | q'.1.2 ≤ v ∧ v ≤ q.1.2} := by
    rintro ⟨⟨t, s⟩, ht, hs, hpt, hsp⟩
    have hm : ℵ₀ ≤ max (N (t, s)) δ := hδ.trans (le_max_right _ δ)
    have hm' : max (N (t, s)) δ < ν := max_lt (hN t ht s hs) hδν
    obtain ⟨t', ht', h1, h2⟩ := lemma_20 hV ht hm hm'
    obtain ⟨s', hs', h3, h4⟩ := lemma_20 (P := Pᵒᵈ) hV' hs hm hm'
    have h3' : @LT.lt P _ s' s := h3
    refine ⟨⟨(t', s'), ht', hs', hpt.trans h1, h3'.trans hsp⟩, h1, h3',
      h2.trans (mono_card fun x hx => ⟨hx.1.1, hx.2⟩), h4.trans (mono_card ?_)⟩
    exact fun x hx => ⟨hx.1.1, hx.2.2, hx.2.1⟩
  obtain ⟨t₀, ht₀, hpt₀⟩ : ∃ t ∈ h, p < t := by
    obtain ⟨t, ht, h1⟩ := hV.dom (⟨hp, lt_irrefl p⟩ : p ∈ {v ∈ V | ¬ v < p})
    obtain ⟨s, hs, h2⟩ := DEnd.exists_lt (P := Pᵒᵈ) le_rfl (dEnd_dual.2 hV.end_) ht
    exact ⟨s, hs, lt_of_le_of_lt h1 h2⟩
  obtain ⟨s₀, hs₀, hsp₀⟩ : ∃ s ∈ h', s < p := by
    obtain ⟨t, ht, h1⟩ := hV'.dom (⟨hp, lt_irrefl p⟩ : p ∈ {v ∈ V | ¬ p < v})
    obtain ⟨s, hs, h2⟩ := DEnd.exists_lt le_rfl ((uEnd_dual (P := P)).1 hV'.end_) ht
    exact ⟨s, hs, lt_of_lt_of_le h2 h1⟩
  choose nxt h1 h2 h3 h4 using hstep
  let q : ℕ → A := fun n => Nat.rec ⟨(t₀, s₀), ht₀, hs₀, hpt₀, hsp₀⟩ (fun _ t => nxt t) n
  let t : ℕ → P := fun n => (q n).1.1
  let s : ℕ → P := fun n => (q n).1.2
  have hpt : ∀ n, p < t n := fun n => (q n).2.2.2.1
  have hsp : ∀ n, s n < p := fun n => (q n).2.2.2.2
  have ht : ∀ n, t n < t (n + 1) := fun n => h1 (q n)
  have hs : ∀ n, s (n + 1) < s n := fun n => h2 (q n)
  have htm : Monotone t := monotone_nat_of_le_succ fun n => (ht n).le
  have hsm : Antitone s := antitone_nat_of_succ_le fun n => (hs n).le
  let m : ℕ → Cardinal.{u} := fun n => max (N (t n, s n)) δ
  have hmmono : Monotone m := fun i j hij => max_le_max_right δ
    (mono_card fun x hx => ⟨hx.1, fun h => hx.2.1 ((htm hij).trans h),
      fun h => hx.2.2 (h.trans (hsm hij))⟩)
  have hmle : ∀ n, m n ≤ ⨆ n, m n := fun n => le_ciSup Cardinal.bddAbove_of_small n
  have hδσ : δ ≤ ⨆ n, m n := (le_max_right _ _).trans (hmle 0)
  have hσ := hδ.trans hδσ
  let B₁ : Set P := {v ∈ V | ∃ n, s n ≤ v}
  let B₂ : Set P := {v ∈ V | ∃ n, v ≤ t n}
  have hB : ∀ k ∈ B₁ ∩ B₂, ∃ n, s n ≤ k ∧ k ≤ t n := by
    rintro k ⟨⟨-, i, hi⟩, -, j, hj⟩
    exact ⟨max i j, (hsm (le_max_left i j)).trans hi, hj.trans (htm (le_max_right i j))⟩
  have habove : ∀ k ∈ B₁ ∩ B₂, ⨆ n, m n ≤ #(B₁ ∩ B₂ ∩ Ioi k : Set P) := by
    intro k hk
    obtain ⟨n, -, hkn⟩ := hB k hk
    refine ciSup_le' fun r => (hmmono (le_max_left r (n + 1))).trans ((h3 (q _)).trans
      (mono_card fun x hx => ⟨⟨⟨hx.1, 0, ?_⟩, hx.1, max r (n + 1) + 1, hx.2.2⟩, ?_⟩))
    · exact ((hsp 0).trans (hpt _)).le.trans hx.2.1
    · exact ((hkn.trans_lt (ht n)).trans_le (htm (le_max_right r (n + 1)))).trans_le hx.2.1
  have hbelow : ∀ k ∈ B₁ ∩ B₂, ⨆ n, m n ≤ #(B₁ ∩ B₂ ∩ Iio k : Set P) := by
    intro k hk
    obtain ⟨n, hkn, -⟩ := hB k hk
    refine ciSup_le' fun r => (hmmono (le_max_left r (n + 1))).trans ((h4 (q _)).trans
      (mono_card fun x hx => ⟨⟨⟨hx.1, max r (n + 1) + 1, hx.2.1⟩, hx.1, 0, ?_⟩, ?_⟩))
    · exact hx.2.2.trans ((hsp _).trans (hpt 0)).le
    · exact hx.2.2.trans_lt (((hsm (le_max_right r (n + 1))).trans_lt (hs n)).trans_le hkn)
  have hcard : #(B₁ ∩ B₂ : Set P) ≤ ⨆ n, m n := by
    refine (mono_card (B := ⋃ n, {v ∈ V | ¬ t (n + 1) ≤ v ∧ ¬ v ≤ s (n + 1)}) ?_).trans
      (iUnion_nat_le hσ fun n => (le_max_left _ δ).trans (hmle (n + 1)))
    intro x hx
    obtain ⟨n, h5, h6⟩ := hB x hx
    exact mem_iUnion.2 ⟨n, hx.1.1, fun h => not_lt_of_ge (h.trans h6) (ht n),
      fun h => not_lt_of_ge (h5.trans h) (hs n)⟩
  have hpB : p ∈ B₁ ∩ B₂ := ⟨⟨hp, 0, (hsp 0).le⟩, hp, 0, (hpt 0).le⟩
  refine ⟨⨆ n, m n, B₁, B₂, hδσ,
    iSup_nat_lt hcof fun n => max_lt (hN _ (q n).2.1 _ (q n).2.2.1) hδν,
    ⟨fun _ hx => hx.1, fun _ hx => hx.1, fun x hx y hy hxy => ⟨hy, hx.2.imp fun n hn =>
      hn.trans hxy⟩, fun x hx y hy hyx => ⟨hy, hx.2.imp fun n hn => hyx.trans hn⟩,
      hcard.antisymm ((habove p hpB).trans (mono_card inter_subset_left)),
      fun _ => hbelow, fun _ => habove, ?_⟩⟩
  refine (mono_card (B := ⋃ n, {v ∈ V | ¬ t n ≤ v ∧ ¬ v ≤ s n}) ?_).trans
      (iUnion_nat_le hσ fun n => (le_max_left _ δ).trans (hmle n))
  rintro u ⟨hu, k, hk, huk⟩
  obtain ⟨n, h5, h6⟩ := hB k hk
  exact mem_iUnion.2 ⟨n, hu, fun h => huk.1 (h6.trans h), fun h => huk.2 (h.trans h5)⟩

/-- **Lemma 22.** `Y` is the set of all elements of `V \ T` that are incomparable to some element
of `T`. -/
theorem lemma_22 [ChainCover P] (hσ : ℵ₀ ≤ σ) {B₁ B₂ : Set P} (hB : Cut V σ B₁ B₂)
    (hM : SpineUpTo σ) (hT : Stable σ (B₁ ∩ B₂) T) {Y : Set P}
    (hY : Y = {u ∈ V | u ∉ T ∧ ∃ k ∈ T, u ∈ I k}) :
    T.Nonempty ∧ (∃ φ, SpinePartition T φ) ∧ #Y ≤ σ ∧ ∀ φ, SpinePartition T φ →
      ∀ 𝓗 : Set (Set P), #𝓗 ≤ σ → (∀ K ∈ 𝓗, K ⊆ Idx T φ ∧ σ ≤ #K) →
        ∃ φ', SpinePartition (T ∪ Y) φ' ∧ EqOn φ' φ T ∧ (∀ q ∈ Y, φ' q ∈ Idx T φ) ∧
          ∀ K ∈ 𝓗, σ ≤ #{c ∈ K | cls (T ∪ Y) φ' c = cls T φ c} := by
  have h4 := lemma_4 hσ hB.sub₁ hB.up hB.dn hB.below hB.above hT
  have hne : (B₁ ∩ B₂).Nonempty := by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff, hB.card]
    exact (aleph0_pos.trans_le hσ).ne'
  have hYσ : #Y ≤ σ := by
    rw [hY]
    refine (mono_card ?_).trans hB.inc
    exact fun x hx => ⟨hx.1, hx.2.2.imp fun k hk => ⟨hT.subset hk.1, hk.2⟩⟩
  refine ⟨(h4.2 hne).1, hM P T ((mono_card hT.subset).trans hB.card.le), hYσ,
    fun φ hφ 𝓗 h𝓗 h𝓗' => ?_⟩
  refine extend_attacked hφ hσ (fun t ht => hT.lt ht) ?_ hYσ (fun q hq => ?_) 𝓗 h𝓗 h𝓗'
  · rw [hY]; exact disjoint_left.2 fun x hx hx' => hx.2.1 hx'
  · rw [hY] at hq
    by_cases h5 : q ∈ B₁ ∩ B₂
    · exact hT.le h5 hq.2.1
    · exact h4.1 q ⟨hq.1, h5⟩ hq.2.2

/-! ### Proposition 23 -/

/-- Smaller sets have spines if `(M_ν)` holds for all infinite `ν < κ`. -/
lemma hasSpine_of_lt [ChainCover P] (hκ : ℵ₀ < κ) (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν) {Z : Set P}
    (hZ : #Z < κ) : HasSpine Z :=
  hM (max #Z ℵ₀) (max_lt hZ hκ) (le_max_right _ _) P Z (le_max_left _ _)

lemma HasSpine.hasWave {Z : Set P} (h : HasSpine Z) (hne : Z.Nonempty) : HasWave Z := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨Z, φ, le_rfl, hne, hφ, fun x hx _ => hx⟩

lemma HasWave.of_comp {Q : Set P} {x : P} (hx : x ∈ Q) (h : HasWave (comp Q x)) : HasWave Q := by
  obtain ⟨D, φ, h1, h2, h3, h4⟩ := h
  refine ⟨D, φ, h1.trans (comp_subset_self hx), h2, h3, fun y hy ⟨c, hc, hyc⟩ => ?_⟩
  exact h4 y (comp_closed (h1 hc.1) hy hyc) ⟨c, hc, hyc⟩

lemma hasWave_dual {Q : Set P} (h : @HasWave Pᵒᵈ _ Q) : HasWave Q := by
  obtain ⟨D, φ, h1, h2, h3, h4⟩ := h
  exact ⟨D, φ, h1, h2, SpinePartition.dual (P := Pᵒᵈ) h3, fun x hx ⟨c, hc, hxc⟩ =>
    h4 x hx ⟨c, hc, and_comm.1 hxc⟩⟩

/-- A cut gives a wave. -/
lemma Cut.hasWave [ChainCover P] (hσ : ℵ₀ ≤ σ) {B₁ B₂ : Set P} (hB : Cut V σ B₁ B₂)
    (hM : SpineUpTo σ) : HasWave V := by
  obtain ⟨T, hT⟩ := theorem_2 hσ (B₁ ∩ B₂)
  obtain ⟨hne, ⟨φ, hφ⟩, -, h1⟩ := lemma_22 hσ hB hM hT rfl
  obtain ⟨φ', h2, h3, h4, -⟩ := h1 φ hφ ∅ (by simp) (by simp)
  have hTV : T ⊆ V := hT.subset.trans (inter_subset_left.trans hB.sub₁)
  refine ⟨_, φ', union_subset hTV fun x hx => hx.1, hne.mono subset_union_left, h2, ?_⟩
  rintro x hx ⟨c, ⟨hc, hc'⟩, hxc⟩
  have hcT : c ∈ T := by
    rcases hc with hc | hc
    · exact hc
    · exact hc' ▸ (h4 c hc).1
  by_cases hxT : x ∈ T
  · exact Or.inl hxT
  · exact Or.inr ⟨hx, hxT, c, hcT, hxc⟩

/-- The components of a subset of a `κ`-stable set satisfy the hypotheses of Lemma 19. -/
lemma light_comp {Q T Z : Set P} (hT : Stable κ Q T) (hZ : Z ⊆ T) {x : P} (hx : x ∈ Z) :
    Light κ (comp Z x) where
  light := fun _ hy => (mono_card (inter_subset_inter_right _
    ((comp_subset_self hx).trans hZ))).trans_lt (hT.lt (hZ (comp_subset_self hx hy)))
  conn := comp_conn

/-- **Proposition 23(1).** -/
theorem proposition_23_1 (hcof : ℵ₀ < κ.ord.cof) (hκ : ℵ₀ < κ)
    (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν) : SpineUpTo κ := by
  intro P _ _ Q hQ
  obtain ⟨T, hT⟩ := theorem_2 hκ.le Q
  refine hasSpine_of_stable hκ.le hQ hT (hasSpine_of_waves fun Q' hQ' ⟨x, hx⟩ => ?_)
  refine HasWave.of_comp hx ?_
  have hZT := (comp_subset_self hx).trans hQ'
  rcases ((mono_card (hZT.trans hT.subset)).trans hQ).lt_or_eq with hlt | heq
  · exact (hasSpine_of_lt hκ hM hlt).hasWave ⟨x, mem_comp_self _ _⟩
  rcases lemma_19 hκ.le (light_comp hT hQ' hx) heq with ⟨h, hh⟩ | ⟨h, hh⟩ | h1
  · obtain ⟨σ, B, h1, h2, h3⟩ := lemma_21_1 hcof le_rfl hκ hh
    exact h3.hasWave h1 (hM σ h2 h1)
  · obtain ⟨σ, B, h1, h2, h3⟩ := lemma_21_1 (P := Pᵒᵈ) hcof le_rfl hκ hh
    exact hasWave_dual (Cut.hasWave (P := Pᵒᵈ) h1 h3 (hM σ h2 h1))
  · obtain ⟨⟨h, hh⟩, h', hh'⟩ := h1 x (mem_comp_self _ _)
    obtain ⟨σ, B₁, B₂, h1, h2, h3⟩ := lemma_21_2 hcof le_rfl hκ (mem_comp_self _ _) hh hh'
    exact h3.hasWave h1 (hM σ h2 h1)

/-- Classes with an index in the first set do not change when two spine partitions are glued. -/
lemma cls_glue {D E : Set P} {f g h : P → P} (hg : SpinePartition E g) (hDE : Disjoint D E)
    (h1 : EqOn h f D) (h2 : EqOn h g E) {c : P} (hc : c ∈ D) :
    cls (D ∪ E) h c = cls D f c := by
  ext x
  constructor
  · rintro ⟨hx | hx, hxc⟩
    · exact ⟨hx, (h1 hx).symm.trans hxc⟩
    · rw [h2 hx] at hxc
      exact absurd (hxc ▸ hg.maps x hx) (disjoint_left.1 hDE hc)
  · rintro ⟨hx, hxc⟩
    exact ⟨Or.inl hx, (h1 hx).trans hxc⟩

/-- **Proposition 23(2).** -/
theorem proposition_23_2 (hcof : ℵ₀ < κ.ord.cof) (hκ : ℵ₀ < κ)
    (hM : ∀ ν < κ, ℵ₀ ≤ ν → SpineUpTo ν) : TowerSplit κ := by
  intro P _ _ δ hδ hδκ V h hV
  obtain ⟨σ, B, hδσ, hσκ, hB⟩ := lemma_21_1 hcof hδ hδκ hV
  have hσ := hδ.trans hδσ
  have hBeq : V ∩ B = B := inter_eq_right.2 hB.sub₂
  obtain ⟨T, hT⟩ := theorem_2 hσ (V ∩ B)
  have hT' := hT
  rw [hBeq] at hT'
  have hBσ : #B = σ := by rw [← hBeq]; exact hB.card
  obtain ⟨b, l, hlT, hl, hsig, hroom⟩ := lemma_18 hσ ⟨hB.sub₂, hB.dn⟩ hBσ hT'
  obtain ⟨-, ⟨φ, hφ⟩, -, h1⟩ := lemma_22 hσ hB (hM σ hσκ hσ) hT rfl
  set Y : Set P := {u ∈ V | u ∉ T ∧ ∃ k ∈ T, u ∈ I k}
  have hTV : T ⊆ V := hT'.subset.trans hB.sub₂
  have hYV : Y ⊆ V := fun x hx => hx.1
  obtain ⟨φ', h2, h3, h4, h5⟩ := h1 φ hφ ((fun t => Ins T φ (Rg V b l t)) '' l)
    (mk_image_le.trans ((mono_card (hlT.trans hT'.subset)).trans hBσ.le)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨fun x hx => hx.1, hsig ▸ hroom φ hφ t ht⟩)
  have hroom' : Room V b l (T ∪ Y) φ' := Room.extend fun t ht => by
    rw [hsig]; exact h5 _ ⟨t, ht, rfl⟩
  -- the remaining elements are above `T`
  have hX : ∀ x ∈ V \ (T ∪ Y), ∀ y ∈ T, y ≤ x := by
    rintro x ⟨hx, hx'⟩ y hy
    have hxT : x ∉ T := fun h => hx' (Or.inl h)
    have h6 : y ≤ x ∨ x ≤ y := by
      by_contra hcon
      push Not at hcon
      exact hx' (Or.inr ⟨hx, hxT, y, hy, hcon⟩)
    refine h6.resolve_right fun h7 => ?_
    have hxB : x ∈ B := hB.dn y (hT'.subset hy) x hx h7
    obtain ⟨z, hz⟩ : (I x ∩ T).Nonempty := by
      rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
      exact ((aleph0_pos.trans_le hσ).trans_le (hT'.le hxB hxT)).ne'
    exact hx' (Or.inr ⟨hx, hxT, z, hz.2, I_symm hz.1⟩)
  obtain ⟨ψ, hψ⟩ := proposition_23_1 hcof hκ hM P (V \ (T ∪ Y))
    ((mono_card sdiff_subset).trans hV.card.le)
  have hdisj : Disjoint (T ∪ Y) (V \ (T ∪ Y)) := disjoint_sdiff_right
  obtain ⟨χ, h6, h7, h8⟩ := h2.glue hψ hdisj fun c hc d hd => Or.inl (hX d hd.1 c (by
    rcases hc.1 with hcT | hcY
    · exact hcT
    · exact hc.2 ▸ (h4 c hcY).1))
  have hV' : T ∪ Y ∪ V \ (T ∪ Y) = V := union_sdiff_cancel (union_subset hTV hYV)
  refine ⟨b, l, hl, hsig ▸ hδσ, hsig ▸ hσκ, χ, hV' ▸ h6, fun t ht => (hroom' t ht).trans
    (mono_card fun c hc => ?_)⟩
  have := cls_glue hψ hdisj h7 h8 hc.1.1
  rw [hV'] at this
  exact Ins_of_cls_eq hc this

end AharoniKormanFishBone
