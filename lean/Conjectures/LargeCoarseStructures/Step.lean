import Conjectures.LargeCoarseStructures.Scale
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Order.Zorn

/-!
# One step of the recursion

Let `N` be a monoid of germs with the tree property. The module constructs a new level `S`: a
maximal set of pairwise incompatible germs with `n * S ⊆ S` for `n ∈ N`, in which every member that
is compatible with `n ∈ N` is in `n * S`. This is Section 5 of the written proof, where the sets on
branches are the germs that are `Decided`.
-/

open Set Cardinal

namespace LargeCoarseStructures

variable {N : Submonoid Germ} {t r : Germ} {D : Set Germ}

/-- Of two compatible members of `N` one is a multiple of the other one by a member of `N`. -/
def IsTree (N : Submonoid Germ) : Prop :=
  ∀ a ∈ N, ∀ b ∈ N, Compat a b → (∃ m ∈ N, b = a * m) ∨ ∃ m ∈ N, a = b * m

/-- `S` is a maximal set of incompatible germs, it is closed under multiplication by members of `N`
from the left, and its members that are compatible with `n ∈ N` are in `n * S`. -/
structure IsLevel (N : Submonoid Germ) (S : Set Germ) : Prop where
  anti : ∀ g ∈ S, ∀ h ∈ S, Compat g h → g = h
  pred : ∀ t, ∃ g ∈ S, Compat g t
  left : ∀ n ∈ N, ∀ g ∈ S, n * g ∈ S
  div : ∀ n ∈ N, ∀ g ∈ S, Compat n g → ∃ m ∈ S, g = n * m

/-- Every member of `N` that is compatible with `t` divides `t`. -/
def Decided (N : Submonoid Germ) (t : Germ) : Prop := ∀ n ∈ N, Compat n t → n ∣ t

lemma Decided.of_mul {n a : Germ} (h : Decided N (n * a)) (hn : n ∈ N) : Decided N a := by
  intro m hm hma
  obtain ⟨b, hb⟩ := h (n * m) (N.mul_mem hn hm) (hma.mul_left n)
  exact ⟨b, germ_cancel (a := n) (by rw [hb, mul_assoc])⟩

lemma Decided.dvd_iff {n : Germ} (h : Decided N t) (hn : n ∈ N) (u : Germ) :
    n ∣ t * u ↔ n ∣ t :=
  ⟨fun h' => h n hn (compat_of_dvd h' (Dvd.intro u rfl)), fun h' => h'.trans (Dvd.intro u rfl)⟩

lemma Decided.mul (h : Decided N t) (u : Germ) : Decided N (t * u) := fun n hn hc =>
  (h n hn (hc.of_dvd dvd_rfl (Dvd.intro u rfl))).trans (Dvd.intro u rfl)

/-- Compatible decided germs have the same divisors in `N`. -/
lemma Decided.dvd_iff_of_compat {n : Germ} (h : Decided N t) (h' : Decided N r)
    (hc : Compat t r) (hn : n ∈ N) : n ∣ t ↔ n ∣ r :=
  ⟨fun hd => h' n hn (hc.of_dvd hd dvd_rfl), fun hd => h n hn (hc.symm.of_dvd hd dvd_rfl)⟩

/-- The branches of `t` and `r` have a common tail. -/
def Related (N : Submonoid Germ) (t r : Germ) : Prop :=
  ∃ n ∈ N, ∃ n' ∈ N, ∃ a a', t = n * a ∧ r = n' * a' ∧ ∀ m ∈ N, (m ∣ a ↔ m ∣ a')

lemma Related.symm (h : Related N t r) : Related N r t := by
  obtain ⟨n, hn, n', hn', a, a', h1, h2, h3⟩ := h
  exact ⟨n', hn', n, hn, a', a, h2, h1, fun m hm => (h3 m hm).symm⟩

lemma Related.of_mul {u : Germ} (h : Related N (t * u) r) (ht : Decided N t) : Related N t r := by
  obtain ⟨n, hn, n', hn', a, a', h1, h2, h3⟩ := h
  obtain ⟨b, rfl⟩ := (ht.dvd_iff hn u).1 ⟨a, h1⟩
  obtain rfl : b * u = a := germ_cancel (a := n) (by rw [← h1, mul_assoc])
  exact ⟨n, hn, n', hn', b, a', rfl, h2, fun m hm =>
    ((ht.of_mul hn).dvd_iff hm u).symm.trans (h3 m hm)⟩

lemma related_of_compat {n n' a : Germ} (ht : Decided N (n * a)) (hr : Decided N r) (hn : n ∈ N)
    (hn' : n' ∈ N) (h : Compat (n' * a) r) : Related N (n * a) r := by
  obtain ⟨a', rfl⟩ := hr n' hn' (h.of_dvd (Dvd.intro a rfl) dvd_rfl)
  exact ⟨n, hn, n', hn', a, a', rfl, rfl, fun m hm =>
    (ht.of_mul hn).dvd_iff_of_compat (hr.of_mul hn') h.cancel hm⟩

/-- The germs in the family `𝒲` of the written proof. -/
structure IsFine (N : Submonoid Germ) (D : Set Germ) (t : Germ) : Prop where
  decided : Decided N t
  self : ∀ n ∈ N, ∀ n' ∈ N, ∀ a, t = n * a → Compat (n' * a) t → n = n'
  mem : ∀ n ∈ N, ∀ a, t = n * a → a ∈ D

/-- (5.1): every germ has a fine multiple. -/
lemma exists_isFine {W : Type} [LinearOrder W] [WellFoundedLT W] {O : W → Set Germ}
    (hs : IsScale W O) (hN : IsTree N) (hD : DenseIdeal D) (hdec : ∀ t, ∃ u, Decided N (t * u))
    (hsmall : ∀ t, #{n | n ∈ N ∧ n ∣ t} < #W) (t : Germ) : ∃ u, IsFine N D (t * u) := by
  obtain ⟨u, hu⟩ := hdec t
  generalize ht : t * u = s at hu
  suffices ∃ v, IsFine N D (s * v) by
    obtain ⟨v, hv⟩ := this
    exact ⟨u * v, by rwa [← mul_assoc, ht]⟩
  let B : Set Germ := {n | n ∈ N ∧ n ∣ s}
  have h1 : DenseIdeal (⋂ n : B, {v | ∀ a, s = n * a → a * v ∈ D}) := by
    refine hs.inter _ (hsmall s) _ fun ⟨n, hn, a, ha⟩ => ⟨?_, fun v => ?_⟩
    · intro v hv w b hb
      rw [← mul_assoc]
      exact hD.mul_mem _ (hv b hb) w
    · obtain ⟨w, hw⟩ := hD.dense (a * v)
      refine ⟨w, fun b hb => ?_⟩
      obtain rfl : a = b := germ_cancel (a := n) (by rw [← ha, ← hb])
      rwa [← mul_assoc]
  have h2 : DenseIdeal (⋂ q : B × B, {v | q.1 ≠ q.2 → ∀ a, s = q.1 * a →
      ¬ Compat (q.2 * (a * v)) (s * v)}) := by
    refine hs.inter _ ?_ _ fun ⟨⟨n, hn, a, ha⟩, ⟨n', hn', a', ha'⟩⟩ => ⟨?_, fun v => ?_⟩
    · rw [mk_prod, lift_id]
      exact mul_lt_of_lt hs.aleph0_lt.le (hsmall s) (hsmall s)
    · intro v hv w hne b hb hc
      refine hv hne b hb ?_
      simp only [← mul_assoc] at hc ⊢
      exact hc.of_mul
    · by_cases hne : n = n'
      · exact ⟨1, fun h => (h (Subtype.ext hne)).elim⟩
      have hb : ∀ b, s = n * b → a = b := fun b hb =>
        germ_cancel (a := n) (by rw [← ha, ← hb])
      have hcomp : Compat n n' := ⟨a, a', by rw [← ha, ← ha']⟩
      rcases hN n hn n' hn' hcomp with ⟨m, -, rfl⟩ | ⟨m, -, rfl⟩
      · obtain ⟨w, hw⟩ := exists_displaced (m := m) (by rintro rfl; simp at hne) (a * v)
        refine ⟨w, fun _ b hb' hc => hw ?_⟩
        obtain rfl := hb b hb'
        have hc' : Compat (n * m * (a * (v * w))) (n * a * (v * w)) := by rw [← ha]; exact hc
        simp only [mul_assoc] at hc' ⊢
        exact hc'.cancel
      · obtain ⟨w, hw⟩ := exists_displaced (m := m) (by rintro rfl; simp at hne) (a * v)
        refine ⟨w, fun _ b hb' hc => hw ?_⟩
        obtain rfl := hb b hb'
        have hc' : Compat (n' * (a * (v * w))) (n' * m * a * (v * w)) := by rw [← ha]; exact hc
        simp only [mul_assoc] at hc' ⊢
        exact hc'.cancel.symm
  obtain ⟨v, hv⟩ := h1.dense 1
  obtain ⟨w, hw⟩ := h2.dense v
  have hv' : v * w ∈ ⋂ n : B, {v | ∀ a, s = n * a → a * v ∈ D} := by
    have := h1.mul_mem _ hv w
    rwa [one_mul] at this
  refine ⟨v * w, hu.mul _, fun n hn n' hn' a ha hc => ?_, fun n hn a ha => ?_⟩
  · have hns : n ∣ s := (hu.dvd_iff hn _).1 ⟨a, ha⟩
    have hns' : n' ∣ s := hu n' hn' (hc.of_dvd (Dvd.intro a rfl) (Dvd.intro (v * w) rfl))
    by_contra hne
    obtain ⟨b, hb⟩ := hns
    refine mem_iInter.1 hw (⟨n, hn, b, hb⟩, ⟨n', hn', hns'⟩)
      (fun h => hne (congrArg Subtype.val h)) b hb ?_
    obtain rfl : b * (v * w) = a := germ_cancel (a := n) (by rw [← ha, ← mul_assoc, ← hb])
    exact hc
  · obtain ⟨b, hb⟩ := (hu.dvd_iff hn _).1 ⟨a, ha⟩
    obtain rfl : b * (v * w) = a := germ_cancel (a := n) (by rw [← ha, ← mul_assoc, ← hb])
    exact mem_iInter.1 hv' ⟨n, hn, b, hb⟩ b hb

/-- There is a family of decided multiples of `x`, indexed by all functions `ℕ → Bool`, in which at
most `μ` indices belong to germs that are related to a given decided germ. -/
def HasMany (N : Submonoid Germ) (μ : Cardinal.{0}) (x : Germ) : Prop :=
  ∃ t : (ℕ → Bool) → Germ, (∀ i, Decided N (t i) ∧ x ∣ t i) ∧
    ∀ r, Decided N r → #{i | Related N (t i) r} ≤ μ

/-- A choice of candidates for at most continuum many tasks such that no two of them are related. -/
lemma exists_choice {α β : Type} [Nonempty β] (hα : #α ≤ 𝔠) (C : α → Set β) (R : β → β → Prop)
    (h : ∀ a, ∀ B : Set β, #B < 𝔠 → (∀ b ∈ B, ∃ a, b ∈ C a) → ∃ c ∈ C a, ∀ b ∈ B, ¬ R c b) :
    ∃ P : α → β, (∀ a, P a ∈ C a) ∧ ∀ a a', a ≠ a' → ¬ R (P a) (P a') ∨ ¬ R (P a') (P a) := by
  classical
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt α
  let P : α → β := WellFoundedLT.fix fun a (ih : ∀ b, b < a → β) =>
    if h : ∃ c ∈ C a, ∀ b, ∀ hb : b < a, ¬ R c (ih b hb) then h.choose else Classical.arbitrary β
  have hP : ∀ a, P a = if h : ∃ c ∈ C a, ∀ b, ∀ _ : b < a, ¬ R c (P b) then h.choose
      else Classical.arbitrary β := fun a => WellFoundedLT.fix_eq _ a
  have key : ∀ a, P a ∈ C a ∧ ∀ b < a, ¬ R (P a) (P b) := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      have h1 : ∃ c ∈ C a, ∀ b, ∀ _ : b < a, ¬ R c (P b) := by
        obtain ⟨c, hc, hc'⟩ := h a (P '' Iio a)
          (mk_image_le.trans_lt ((mk_Iio_lt a hord).trans_le hα))
          (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, (ih b hb).1⟩)
        exact ⟨c, hc, fun b hb => hc' _ ⟨b, hb, rfl⟩⟩
      rw [hP a, dite_eq_left h1]
      exact ⟨h1.choose_spec.1, h1.choose_spec.2⟩
  refine ⟨P, fun a => (key a).1, fun a a' hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr ((key a').2 a h)
  · exact Or.inl ((key a).2 a' h)

/-- The property that defines the family `𝒮` of the written proof. -/
def Independent (N : Submonoid Germ) (T : Set Germ) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, ∀ n ∈ N, ∀ n' ∈ N, ∀ a, t = n * a → Compat (n' * a) t' → t = t' ∧ n = n'

/-- Lemma 5.3: the next level. -/
theorem exists_level {W : Type} [LinearOrder W] [WellFoundedLT W] {O : W → Set Germ}
    (hs : IsScale W O) (hN : IsTree N) (hD : DenseIdeal D) (hdec : ∀ t, ∃ u, Decided N (t * u))
    {μ : Cardinal.{0}} (hμ : μ < #W) (hsmall : ∀ t, #{n | n ∈ N ∧ n ∣ t} ≤ μ) :
    ∃ S, IsLevel N S ∧ (∀ e ∈ S, ∃ k ∈ N, k ∣ e ∧ ∀ m ∈ N, ∀ w, e = k * m * w → w ∈ D) ∧
      ∀ x, HasMany N μ x → ∃ g ∈ S, x ∣ g := by
  have hfine := exists_isFine hs hN hD hdec fun t => (hsmall t).trans_lt hμ
  have : Nonempty Germ := ⟨1⟩
  -- fine multiples of the germs with many branches
  obtain ⟨P, hP, hP'⟩ := exists_choice (α := {x // HasMany N μ x})
    ((mk_subtype_le _).trans mk_germ_le) (fun x => {y | x.1 ∣ y ∧ IsFine N D y}) (Related N) (by
      rintro ⟨x, t, ht, htμ⟩ B hB hBC
      have h1 : #(⋃ b : B, {i | Related N (t i) b}) < #(ℕ → Bool) := by
        refine (mk_iUnion_le _).trans_lt ?_
        have h2 : (⨆ b : B, #{i | Related N (t i) b}) ≤ μ := ciSup_le' fun b => by
          obtain ⟨a, -, ha⟩ := hBC b b.2
          exact htμ b ha.decided
        rw [show #(ℕ → Bool) = 𝔠 by simp]
        exact (mul_le_mul_right h2 _).trans_lt
          (mul_lt_of_lt aleph0_le_continuum hB (hμ.trans_le hs.le_continuum))
      obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ b : B, {i | Related N (t i) b} := by
        by_contra! hall
        rw [eq_univ_of_forall hall, mk_univ] at h1
        exact lt_irrefl _ h1
      obtain ⟨u, hu⟩ := hfine (t i)
      exact ⟨t i * u, ⟨(ht i).2.trans (Dvd.intro u rfl), hu⟩, fun b hb hR =>
        hi (mem_iUnion.2 ⟨⟨b, hb⟩, hR.of_mul (ht i).1⟩)⟩)
  have hR : ∀ a a', a ≠ a' → ¬ Related N (P a) (P a') := fun a a' hne h =>
    (hP' a a' hne).elim (fun h' => h' h) fun h' => h' h.symm
  have hind : Independent N (range P) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ n hn n' hn' a ha hc
    by_cases hxy : x = y
    · subst hxy
      exact ⟨rfl, (hP x).2.self n hn n' hn' a ha hc⟩
    · refine (hR x y hxy ?_).elim
      have h1 := (hP x).2.decided
      rw [ha] at h1 ⊢
      exact related_of_compat h1 (hP y).2.decided hn hn' hc
  -- a maximal independent family of fine germs
  obtain ⟨T, hPT, hT⟩ := zorn_subset_nonempty {T | Independent N T ∧ ∀ t ∈ T, IsFine N D t} (by
    refine fun c hc hchain hne => ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro t ⟨s, hs, ht⟩ t' ⟨s', hs', ht'⟩
      rcases hchain.total hs hs' with h | h
      · exact (hc hs').1 t (h ht) t' ht'
      · exact (hc hs).1 t ht t' (h ht')
    · rintro t ⟨s, hs, ht⟩
      exact (hc hs).2 t ht) (range P) ⟨hind, by rintro _ ⟨x, rfl⟩; exact (hP x).2⟩
  have hTi := hT.prop.1
  have hTf := hT.prop.2
  let S : Set Germ := {g | ∃ n ∈ N, ∃ n' ∈ N, ∃ a, g = n' * a ∧ n * a ∈ T}
  have hTS : T ⊆ S := fun t ht => ⟨1, N.one_mem, 1, N.one_mem, t, (one_mul t).symm,
    by rwa [one_mul]⟩
  have hanti : ∀ n₁ ∈ N, ∀ n₁' ∈ N, ∀ a₁, n₁ * a₁ ∈ T → ∀ n₂ ∈ N, ∀ m ∈ N, ∀ a₂, n₂ * a₂ ∈ T →
      Compat (n₁' * a₁) (n₁' * m * a₂) → n₁' * a₁ = n₁' * m * a₂ := by
    intro n₁ hn₁ n₁' hn₁' a₁ h₁ n₂ hn₂ m hm a₂ h₂ hc
    rw [mul_assoc] at hc ⊢
    have hc := hc.cancel
    obtain ⟨b, rfl⟩ := ((hTf _ h₁).decided.of_mul hn₁) m hm
      (hc.symm.of_dvd (Dvd.intro a₂ rfl) dvd_rfl)
    have h3 := hTi _ h₁ _ h₂ (n₁ * m) (N.mul_mem hn₁ hm) n₂ hn₂ b (by rw [mul_assoc])
      (hc.cancel.mul_left n₂)
    obtain rfl : b = a₂ := germ_cancel (a := n₂) (by rw [← h3.1, ← h3.2, mul_assoc])
    rfl
  refine ⟨S, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨n₁, hn₁, n₁', hn₁', a₁, rfl, h₁⟩ _ ⟨n₂, hn₂, n₂', hn₂', a₂, rfl, h₂⟩ hc
    rcases hN n₁' hn₁' n₂' hn₂' hc.of_mul with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact hanti n₁ hn₁ n₁' hn₁' a₁ h₁ n₂ hn₂ m hm a₂ h₂ hc
    · exact (hanti n₂ hn₂ n₂' hn₂' a₂ h₂ n₁ hn₁ m hm a₁ h₁ hc.symm).symm
  · intro x
    by_contra! hx
    obtain ⟨v, hv⟩ := hfine x
    have hxv : ∀ g ∈ S, ¬ Compat g (x * v) := fun g hg hc =>
      hx g hg (hc.of_dvd dvd_rfl (Dvd.intro v rfl))
    have hmem : x * v ∈ T := by
      refine hT.le_of_ge (y := insert (x * v) T) ⟨?_, ?_⟩ (subset_insert _ _) (mem_insert _ _)
      · rintro t (rfl | ht) t' (rfl | ht') n hn n' hn' a ha hc
        · exact ⟨rfl, hv.self n hn n' hn' a ha hc⟩
        · obtain ⟨a', rfl⟩ := (hTf _ ht').decided n' hn' (hc.of_dvd (Dvd.intro a rfl) dvd_rfl)
          refine (hxv (n * a') ⟨n', hn', n, hn, a', rfl, ht'⟩ ?_).elim
          rw [ha]
          exact hc.cancel.symm.mul_left n
        · rw [ha] at ht
          exact (hxv (n' * a) ⟨n, hn, n', hn', a, rfl, ht⟩ hc).elim
        · exact hTi t ht t' ht' n hn n' hn' a ha hc
      · rintro t (rfl | ht)
        · exact hv
        · exact hTf t ht
    exact hxv _ (hTS hmem) (Compat.refl _)
  · rintro n hn _ ⟨n₁, hn₁, n', hn', a, rfl, h⟩
    exact ⟨n₁, hn₁, n * n', N.mul_mem hn hn', a, by rw [mul_assoc], h⟩
  · rintro n hn _ ⟨n₁, hn₁, n', hn', a, rfl, h⟩ hc
    rcases hN n hn n' hn' (hc.of_dvd dvd_rfl (Dvd.intro a rfl)) with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact ⟨m * a, ⟨n₁, hn₁, m, hm, a, rfl, h⟩, by rw [mul_assoc]⟩
    · have hc := hc.cancel
      obtain ⟨b, rfl⟩ := ((hTf _ h).decided.of_mul hn₁) m hm hc
      refine ⟨b, ⟨n₁ * m, N.mul_mem hn₁ hm, 1, N.one_mem, b, (one_mul b).symm, ?_⟩, ?_⟩
      · rwa [mul_assoc]
      · rw [mul_assoc]
  · rintro _ ⟨n, hn, n', hn', a, rfl, h⟩
    refine ⟨n', hn', Dvd.intro a rfl, fun m hm w hw => ?_⟩
    obtain rfl : a = m * w := germ_cancel (a := n') (by rw [hw, mul_assoc])
    exact (hTf _ h).mem (n * m) (N.mul_mem hn hm) w (by rw [mul_assoc])
  · intro x hx
    exact ⟨P ⟨x, hx⟩, hTS (hPT ⟨_, rfl⟩), (hP ⟨x, hx⟩).1⟩

end LargeCoarseStructures
