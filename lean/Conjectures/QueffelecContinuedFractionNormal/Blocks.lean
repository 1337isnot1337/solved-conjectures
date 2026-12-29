import Conjectures.QueffelecContinuedFractionNormal.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Exact counts of blocks near a group of four ones

The positions of the ones after position `m` are `f`, `f + a`, `f + a + h`, `f + 2 a + h` and then
positions from `f₂` on which are at least `n` apart. The number of blocks of length `n` lies
between the explicit value in display (14) without the term `m` and the same value with it.
-/

namespace QueffelecContinuedFractionNormal

open Finset

/-- The block of length `n` starting at `i`. -/
def blk {α : Type*} (g : ℕ → α) (n i : ℕ) : Fin n → α := fun j => g (i + j.val)

/-- The number of distinct blocks of length `n` of a sequence. -/
noncomputable def bc {α : Type*} (g : ℕ → α) (n : ℕ) : ℕ := (Set.range (blk g n)).ncard

theorem complexity_eq (b : ℕ) (x : ℝ) (n : ℕ) : complexity b x n = bc (digit b x) n := rfl

theorem finite_blocks {α : Type*} {g : ℕ → α} {T : Set α} (hT : T.Finite) (hg : ∀ i, g i ∈ T)
    (n : ℕ) : (Set.range (blk g n)).Finite := by
  refine (Set.Finite.pi' fun _ : Fin n => hT).subset ?_
  rintro _ ⟨i, rfl⟩ j
  exact hg _

theorem finite_blk {g : ℕ → ℕ} {B : ℕ} (hg : ∀ i, g i ≤ B) (n : ℕ) :
    (Set.range (blk g n)).Finite :=
  finite_blocks (T := Set.Iic B) (Set.finite_Iic B) hg n

/-- Finitely many different blocks give a lower bound for the count. -/
theorem le_bc {α β : Type*} {g : ℕ → α} {n : ℕ} (hf : (Set.range (blk g n)).Finite) {I : Finset β}
    (start : β → ℕ) (h : Set.InjOn (fun p => blk g n (start p)) (I : Set β)) : #I ≤ bc g n := by
  classical
  calc #I = #(I.image fun p => blk g n (start p)) := (card_image_of_injOn h).symm
    _ = ((I.image fun p => blk g n (start p) : Finset _) : Set (Fin n → α)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ bc g n := Set.ncard_le_ncard (by
        intro B hB
        obtain ⟨p, _, rfl⟩ := mem_image.1 (mem_coe.1 hB)
        exact ⟨_, rfl⟩) hf

/-- The hypotheses on the ones near the group. -/
structure Group (g : ℕ → ℕ) (m f a h f₂ n : ℕ) : Prop where
  bin : ∀ i, g i ≤ 1
  mf : m ≤ f
  ha : 0 < a
  hh : 0 < h
  hah : a ≠ h
  ones : ∀ i, m ≤ i → i < f₂ → (g i = 1 ↔ i = f ∨ i = f + a ∨ i = f + a + h ∨ i = f + 2 * a + h)
  far : f + 2 * a + h + n ≤ f₂
  gaps : ∀ i j, f₂ ≤ i → i < j → g i = 1 → g j = 1 → i + n ≤ j

/-- The initial offsets of an isolated pair at distance `a`. -/
def pairOff (a h n : ℕ) : Finset ℕ := (range (n - a)).filter fun u => u < h ∨ n - a - h ≤ u

theorem card_pairOff (a h n : ℕ) : #(pairOff a h n) = min (n - a) (2 * h) := by
  rcases le_or_gt (n - a) (2 * h) with hle | hlt
  · rw [min_eq_left hle, pairOff, filter_true_of_mem, card_range]
    intro u hu; have := mem_range.1 hu; omega
  · rw [min_eq_right hlt.le]
    have : pairOff a h n = range h ∪ Ico (n - a - h) (n - a) := by
      ext u; simp only [pairOff, mem_filter, mem_range, mem_union, mem_Ico]; omega
    rw [this, card_union_of_disjoint, card_range, Nat.card_Ico]
    · omega
    · rw [disjoint_left]; intro u hu; rw [mem_range] at hu; rw [mem_Ico]; omega

variable {g : ℕ → ℕ} {m f a h f₂ n : ℕ}

theorem eq_of_ones {u v : Fin n → ℕ} (hu : ∀ k, u k ≤ 1) (hv : ∀ k, v k ≤ 1)
    (he : ∀ k, u k = 1 ↔ v k = 1) : u = v := by
  funext k
  have := hu k; have := hv k; have := he k; omega

theorem Group.upper (H : Group g m f a h f₂ n) :
    bc g n ≤ n + 1 + m + (n - h) + min (n - a) (2 * h) := by
  classical
  set single : ℕ → Fin n → ℕ := fun u k => if k.val = u then 1 else 0 with hs
  set pair : ℕ → Fin n → ℕ := fun u k => if k.val = u ∨ k.val = u + a then 1 else 0 with hp
  set S : Finset (Fin n → ℕ) := (range m).image (blk g n) ∪ ({fun _ => 0} ∪ (range n).image single ∪
    (range (n - h)).image (fun u => blk g n (f + a - u)) ∪ (pairOff a h n).image pair) with hS
  have hsub : Set.range (blk g n) ⊆ S := by
    rintro _ ⟨i, rfl⟩
    rw [hS, mem_coe, mem_union]
    by_cases hi : i < m
    · exact Or.inl (mem_image_of_mem _ (mem_range.2 hi))
    right
    simp only [mem_union, mem_singleton]
    have hfar := H.far
    have hah := H.hah
    have ha := H.ha
    have hh := H.hh
    have b1 : ∀ k, blk g n i k ≤ 1 := fun k => H.bin _
    have s1 : ∀ u k, single u k ≤ 1 := fun u k => by simp only [hs]; split_ifs <;> omega
    have p1 : ∀ u k, pair u k ≤ 1 := fun u k => by simp only [hp]; split_ifs <;> omega
    have s2 : ∀ u k, single u k = 1 ↔ k.val = u := fun u k => by simp only [hs]; split_ifs <;> simp_all
    have p2 : ∀ u k, pair u k = 1 ↔ k.val = u ∨ k.val = u + a := fun u k => by
      simp only [hp]; split_ifs <;> simp_all
    have near : i + n ≤ f₂ → ∀ k : Fin n, blk g n i k = 1 ↔ (i + k.val = f ∨ i + k.val = f + a ∨
        i + k.val = f + a + h ∨ i + k.val = f + 2 * a + h) := fun hin k =>
      H.ones _ (by omega) (by omega)
    by_cases hmid : i ≤ f + a ∧ f + a + h < i + n
    · refine Or.inl (Or.inr (mem_image.2 ⟨f + a - i, mem_range.2 (by omega), ?_⟩))
      congr 1; omega
    by_cases hleft : i ≤ f ∧ f + a < i + n
    · refine Or.inr (mem_image.2 ⟨f - i, ?_, ?_⟩)
      · rw [pairOff, mem_filter, mem_range]; omega
      · refine eq_of_ones (p1 _) b1 fun k => ?_
        rw [p2, near (by omega)]; omega
    by_cases hright : i ≤ f + a + h ∧ f + 2 * a + h < i + n
    · refine Or.inr (mem_image.2 ⟨f + a + h - i, ?_, ?_⟩)
      · rw [pairOff, mem_filter, mem_range]; omega
      · refine eq_of_ones (p1 _) b1 fun k => ?_
        rw [p2, near (by omega)]; omega
    refine Or.inl (Or.inl ?_)
    by_cases hz : ∃ k : Fin n, blk g n i k = 1
    · obtain ⟨k, hk⟩ := hz
      refine Or.inr (mem_image.2 ⟨k.val, mem_range.2 k.isLt, eq_of_ones (s1 _) b1 fun k' => ?_⟩)
      rw [s2]
      constructor
      · intro h'; rw [show k' = k from Fin.ext h']; exact hk
      · intro hk'
        by_contra hne
        have e1 : g (i + k.val) = 1 := hk
        have e2 : g (i + k'.val) = 1 := hk'
        have l1 := k.isLt
        have l2 := k'.isLt
        rcases lt_or_ge (i + k.val) f₂ with c1 | c1 <;> rcases lt_or_ge (i + k'.val) f₂ with c2 | c2
        · have o1 := (H.ones _ (by omega) c1).1 e1
          have o2 := (H.ones _ (by omega) c2).1 e2
          omega
        · have o1 := (H.ones _ (by omega) c1).1 e1
          omega
        · have o2 := (H.ones _ (by omega) c2).1 e2
          omega
        · rcases lt_or_gt_of_ne hne with c | c
          · have := H.gaps _ _ c2 (by omega : i + k'.val < i + k.val) e2 e1; omega
          · have := H.gaps _ _ c1 (by omega : i + k.val < i + k'.val) e1 e2; omega
    · refine Or.inl ?_
      push Not at hz
      funext k
      have := b1 k
      have := hz k
      show blk g n i k = 0
      omega
  have h1 : bc g n ≤ #S := by
    rw [bc, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub S.finite_toSet
  refine h1.trans ?_
  have c1 : #((range m).image (blk g n)) ≤ m := card_image_le.trans (card_range m).le
  have c2 : #((range n).image single) ≤ n := card_image_le.trans (card_range n).le
  have c3 : #((range (n - h)).image fun u => blk g n (f + a - u)) ≤ n - h :=
    card_image_le.trans (card_range _).le
  have c4 : #((pairOff a h n).image pair) ≤ min (n - a) (2 * h) :=
    card_image_le.trans (card_pairOff a h n).le
  have c5 : #({fun _ => 0} : Finset (Fin n → ℕ)) = 1 := card_singleton _
  have d1 := card_union_le ((range m).image (blk g n)) ({fun _ => 0} ∪ (range n).image single ∪
    (range (n - h)).image (fun u => blk g n (f + a - u)) ∪ (pairOff a h n).image pair)
  have d2 := card_union_le ({fun _ => 0} ∪ (range n).image single ∪
    (range (n - h)).image (fun u => blk g n (f + a - u))) ((pairOff a h n).image pair)
  have d3 := card_union_le ({fun _ => 0} ∪ (range n).image single)
    ((range (n - h)).image (fun u => blk g n (f + a - u)))
  have d4 := card_union_le ({fun _ => 0} : Finset (Fin n → ℕ)) ((range n).image single)
  rw [hS]
  omega

/-- The positions of the ones in the four kinds of blocks used for the lower count. -/
def Pat (a h t u k : ℕ) : Prop :=
  (t = 1 ∧ k = u) ∨ (t = 2 ∧ (k = u ∨ k = u + h ∨ k + a = u ∨ k = u + h + a)) ∨
    (t = 3 ∧ (k = u ∨ k = u + a))

theorem pat_inj {n t u t' u' : ℕ} (hah : a ≠ h) (ha : 0 < a) (hh : 0 < h)
    (h0 : t = 0 ∧ u = 0 ∨ t = 1 ∧ u < n ∨ t = 2 ∧ u + h < n ∨ t = 3 ∧ u + a < n)
    (h0' : t' = 0 ∧ u' = 0 ∨ t' = 1 ∧ u' < n ∨ t' = 2 ∧ u' + h < n ∨ t' = 3 ∧ u' + a < n)
    (H : ∀ k < n, Pat a h t u k ↔ Pat a h t' u' k) : t = t' ∧ u = u' := by
  have e1 := H u
  have e2 := H u'
  have e3 := H (u + h)
  have e4 := H (u' + h)
  have e5 := H (u + a)
  have e6 := H (u' + a)
  unfold Pat at e1 e2 e3 e4 e5 e6
  rcases h0 with ⟨rfl, c⟩ | ⟨rfl, c⟩ | ⟨rfl, c⟩ | ⟨rfl, c⟩ <;>
  rcases h0' with ⟨rfl, c'⟩ | ⟨rfl, c'⟩ | ⟨rfl, c'⟩ | ⟨rfl, c'⟩ <;>
  simp at e1 e2 e3 e4 e5 e6 ⊢ <;> omega

/-- The lower count. It needs room for a zero block before the group, a following one at `f₂`, and
no term from the earlier blocks. -/
theorem Group.lower (H : Group g m f a h f₂ n) (hroom : m + n ≤ f) (h₂ : g f₂ = 1) :
    n + 1 + (n - h) + min (n - a) (2 * h) ≤ bc g n := by
  classical
  have hah := H.hah
  have ha := H.ha
  have hh := H.hh
  have hfar := H.far
  set I : Finset (ℕ × ℕ) := {(0, 0)} ∪ (range n).image (fun u => (1, u)) ∪
    (range (n - h)).image (fun u => (2, u)) ∪ (pairOff a h n).image (fun u => (3, u)) with hI
  have hIc : #I = n + 1 + (n - h) + min (n - a) (2 * h) := by
    rw [hI, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
      card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),
      card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),
      card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2), card_pairOff, card_range,
      card_range, card_singleton]
    · omega
    all_goals
      rw [disjoint_left]
      rintro ⟨t, u⟩ h1 h2
      simp only [mem_union, mem_singleton, mem_image, Prod.mk.injEq] at h1 h2
      omega
  set start : ℕ × ℕ → ℕ := fun p => if p.1 = 0 then f - n else if p.1 = 1 then f₂ - p.2 else
    if p.1 = 2 then f + a - p.2 else if p.2 < h then f + a + h - p.2 else f - p.2 with hst
  have hmem : ∀ {t u}, (t, u) ∈ I → t = 0 ∧ u = 0 ∨ t = 1 ∧ u < n ∨ t = 2 ∧ u + h < n ∨
      t = 3 ∧ u + a < n ∧ (u < h ∨ n - a - h ≤ u) := by
    intro t u hp
    simp only [hI, mem_union, mem_singleton, mem_image, Prod.mk.injEq, mem_range, pairOff,
      mem_filter] at hp
    rcases hp with ((⟨rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩) | ⟨v, hv, rfl, rfl⟩) | ⟨v, hv, rfl, rfl⟩ <;> omega
  have key : ∀ {t u}, (t, u) ∈ I → ∀ k < n, g (start (t, u) + k) = 1 ↔ Pat a h t u k := by
    intro t u hp k hk
    rcases hmem hp with ⟨rfl, c⟩ | ⟨rfl, c⟩ | ⟨rfl, c⟩ | ⟨rfl, c⟩
    · have e : start (0, u) = f - n := by simp [hst]
      rw [e, H.ones _ (by omega) (by omega), Pat]; omega
    · have e : start (1, u) = f₂ - u := by simp [hst]
      rw [e, Pat]
      constructor
      · intro hg
        rcases lt_trichotomy (f₂ - u + k) f₂ with c1 | c1 | c1
        · have := (H.ones _ (by omega) c1).1 hg; omega
        · omega
        · have := H.gaps _ _ le_rfl c1 h₂ hg; omega
      · intro hg
        rw [show f₂ - u + k = f₂ by omega]; exact h₂
    · have e : start (2, u) = f + a - u := by simp [hst]
      rw [e, H.ones _ (by omega) (by omega), Pat]; omega
    · by_cases hu : u < h
      · have e : start (3, u) = f + a + h - u := by simp [hst, hu]
        rw [e, H.ones _ (by omega) (by omega), Pat]; omega
      · have e : start (3, u) = f - u := by simp [hst, hu]
        rw [e, H.ones _ (by omega) (by omega), Pat]; omega
  rw [← hIc]
  have hinj : Set.InjOn (fun p => blk g n (start p)) (I : Set (ℕ × ℕ)) := by
    rintro ⟨t, u⟩ hp ⟨t', u'⟩ hp' he
    have hp := mem_coe.1 hp
    have hp' := mem_coe.1 hp'
    have := pat_inj (n := n) (t := t) (u := u) (t' := t') (u' := u') hah ha hh
      (by have := hmem hp; omega) (by have := hmem hp'; omega) fun k hk => by
        rw [← key hp k hk, ← key hp' k hk]
        have := congrFun he ⟨k, hk⟩
        simp only [blk] at this
        rw [this]
    rw [this.1, this.2]
  exact le_bc (finite_blk H.bin n) start hinj

end QueffelecContinuedFractionNormal
