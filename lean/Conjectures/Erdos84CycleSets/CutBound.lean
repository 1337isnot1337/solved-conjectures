import Conjectures.Erdos84CycleSets.Grouping

/-!
# The two bounds for one cut

Links crossing one cut are stored by `x = a + b` and `y = b - a`. `PathSystem` and `CertSystem`
record the lengths which links force in the two settings of `ENDPOINTS.md`, and `path_bound` and
`cert_bound` are the two bounds of its first section.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-- Split a set of at most `Q` elements into `Q / g + 1` classes of at most `g` elements. -/
lemma exists_split {α : Type*} [DecidableEq α] (A : Finset α) {Q g : ℕ} (hg : 1 ≤ g) (hA : #A ≤ Q) :
    ∃ φ : α → ℕ, (∀ a, φ a ∈ range (Q / g + 1)) ∧ ∀ i, #{a ∈ A | φ a = i} ≤ g := by
  classical
  refine ⟨fun a => if h : a ∈ A then (A.equivFin ⟨a, h⟩ : ℕ) / g else 0, fun a => ?_, fun i => ?_⟩
  · simp only [mem_range]
    split_ifs with h
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right ((A.equivFin ⟨a, h⟩).2.le.trans hA))
    · exact Nat.succ_pos _
  · have h0 : #(Ico (i * g) (i * g + g)) = g := by simp
    refine le_trans ?_ h0.le
    refine card_le_card_of_injOn (fun a => if h : a ∈ A then (A.equivFin ⟨a, h⟩ : ℕ) else 0)
      (fun a ha => ?_) fun a ha a' ha' h => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 ha
      simp only [dite_eq_left h1] at h2 ⊢
      rw [coe_Ico, Set.mem_Ico, ← h2]
      exact ⟨Nat.div_mul_le_self _ _, by
        have := Nat.lt_div_mul_add (a := (A.equivFin ⟨a, h1⟩ : ℕ)) (b := g) hg; omega⟩
    · have h1 := (mem_filter.1 ha).1
      have h2 := (mem_filter.1 ha').1
      simp only [dite_eq_left h1, dite_eq_left h2] at h
      have := A.equivFin.injective (Fin.ext h)
      exact congrArg Subtype.val this

section Systems

variable {F : Finset (ℤ × ℤ)} {Len : Finset (ℤ × ℤ) → Set ℤ} {K s : ℤ} {P q L : ℕ}

/-- The path setting: at most `P` lengths come from at most four links. -/
structure PathSystem (F : Finset (ℤ × ℤ)) (Len : Finset (ℤ × ℤ) → Set ℤ) (K s : ℤ) (P : ℕ) :
    Prop where
  forcing : Forcing F Len K s
  one : ∀ p ∈ F, K - p.2 + s ∈ Len {p}
  cross : ∀ p ∈ F, ∀ q ∈ F, |q.2 - p.2| < q.1 - p.1 → K - (q.1 - p.1) + 2 * s ∈ Len {p, q}
  few : ∀ T : Finset ℤ, (∀ l ∈ T, ∃ X ⊆ F, #X ≤ 4 ∧ l ∈ Len X) → #T ≤ P

/-- The certificate setting: fewer than `q` lengths come from any `q / L ^ 2` links. -/
structure CertSystem (F : Finset (ℤ × ℤ)) (Len : Finset (ℤ × ℤ) → Set ℤ) (K s : ℤ) (q L : ℕ) :
    Prop where
  mono : ∀ X Y, X ⊆ Y → Len X ⊆ Len Y
  forcing : Forcing F Len K s
  left : ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, ∀ t ∈ F, |q.1 - p.1| < p.2 - q.2 → |p.2 - r.2| < p.1 - r.1 →
    |p.2 - t.2| < p.1 - t.1 → |q.2 - r.2| < q.1 - r.1 → |q.2 - t.2| < q.1 - t.1 →
    |t.2 - r.2| ≠ |t.1 - r.1| →
    K - (p.2 - q.2) - max |t.1 - r.1| |t.2 - r.2| + 4 * s ∈ Len {p, q, r, t}
  pair : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∃ t : ℤ, (t = 2 ∨ t = 4) ∧
    (|p.1 - q.1| ≠ |p.2 - q.2| → t = 2 * s) ∧ max |p.1 - q.1| |p.2 - q.2| + t ∈ Len {p, q}
  few : ∀ X ⊆ F, #X * L ^ 2 ≤ q → ∀ T : Finset ℤ, (∀ l ∈ T, l ∈ Len X) → #T < q

lemma PathSystem.subset {F' : Finset (ℤ × ℤ)} (h : PathSystem F Len K s P) (hF : F' ⊆ F) :
    PathSystem F' Len K s P where
  forcing := ⟨fun p hp q hq r hr => h.forcing.three p (hF hp) q (hF hq) r (hF hr),
    fun p hp q hq r hr t ht => h.forcing.four p (hF hp) q (hF hq) r (hF hr) t (hF ht)⟩
  one p hp := h.one p (hF hp)
  cross p hp q hq := h.cross p (hF hp) q (hF hq)
  few T hT := h.few T fun l hl => by
    obtain ⟨X, h1, h2⟩ := hT l hl
    exact ⟨X, h1.trans hF, h2⟩

lemma CertSystem.subset {F' : Finset (ℤ × ℤ)} (h : CertSystem F Len K s q L) (hF : F' ⊆ F) :
    CertSystem F' Len K s q L where
  mono := h.mono
  forcing := ⟨fun p hp q hq r hr => h.forcing.three p (hF hp) q (hF hq) r (hF hr),
    fun p hp q hq r hr t ht => h.forcing.four p (hF hp) q (hF hq) r (hF hr) t (hF ht)⟩
  left p hp q hq r hr t ht := h.left p (hF hp) q (hF hq) r (hF hr) t (hF ht)
  pair p hp q hq := h.pair p (hF hp) q (hF hq)
  few X hX := h.few X (hX.trans hF)

lemma PathSystem.fewLengths (h : PathSystem F Len K s P) (Q : ℕ) : FewLengths F Len Q P := by
  intro A B g g' e _ _ he heF hg hg' T hT
  refine h.few T fun l hl => ?_
  obtain ⟨i, hi, j, hj, h1⟩ := hT l hl
  refine ⟨_, union_subset (union_subset (hg i hi).2 (hg' j hj).2) heF, ?_, h1⟩
  have h2 := card_union_le (g i ∪ g' j) e
  have h3 := card_union_le (g i) (g' j)
  have h4 := (hg i hi).1
  have h5 := (hg' j hj).1
  omega

/-- Estimate (4) of `ENDPOINTS.md` in the certificate setting. -/
lemma CertSystem.fewLengths (h : CertSystem F Len K s q L) {C : ℕ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hq : 4 * L ^ 2 ≤ q) : FewLengths F Len (C * q) (81 * C ^ 2 * L ^ 4 * q) := by
  classical
  intro A B g g' e hA hB he heF hg hg' T hT
  set u := q / (4 * L ^ 2) with hu
  have hL2 : 0 < L ^ 2 := by positivity
  have hu1 : 1 ≤ u := (Nat.one_le_div_iff (by positivity)).2 hq
  have hu2 : u * (4 * L ^ 2) ≤ q := Nat.div_mul_le_self _ _
  have hu3 : q < u * (4 * L ^ 2) + 4 * L ^ 2 := Nat.lt_div_mul_add (by positivity)
  obtain ⟨φ, hφ1, hφ2⟩ := exists_split A hu1 hA
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_split B hu1 hB
  have hI : C * q / u + 1 ≤ 9 * C * L ^ 2 := by
    have h1 : C * q / u ≤ 8 * C * L ^ 2 := by
      refine Nat.div_le_of_le_mul ?_
      have h2 : q ≤ u * (8 * L ^ 2) := by nlinarith
      calc C * q ≤ C * (u * (8 * L ^ 2)) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    have h3 : 1 ≤ C * L ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h4 : 9 * C * L ^ 2 = 8 * C * L ^ 2 + C * L ^ 2 := by ring
    omega
  choose! α hα β hβ hl using hT
  set J := range (C * q / u + 1) ×ˢ range (C * q / u + 1)
  have hcov : #T = ∑ j ∈ J, #{l ∈ T | (φ (α l), ψ (β l)) = j} :=
    card_eq_sum_card_fiberwise fun l _ => mem_product.2 ⟨hφ1 _, hψ1 _⟩
  have hj : ∀ j ∈ J, #{l ∈ T | (φ (α l), ψ (β l)) = j} ≤ q := by
    intro j _
    set X := ({a ∈ A | φ a = j.1}.biUnion g ∪ {b ∈ B | ψ b = j.2}.biUnion g') ∪ e with hX
    refine (h.few X ?_ ?_ _ fun l hl' => ?_).le
    · refine union_subset (union_subset ?_ ?_) heF
      · exact biUnion_subset.2 fun a ha => (hg a (mem_filter.1 ha).1).2
      · exact biUnion_subset.2 fun b hb => (hg' b (mem_filter.1 hb).1).2
    · have h1 : #({a ∈ A | φ a = j.1}.biUnion g) ≤ u * 2 :=
        (card_biUnion_le_card_mul _ _ 2 fun a ha => (hg a (mem_filter.1 ha).1).1).trans
          (Nat.mul_le_mul_right _ (hφ2 _))
      have h2 : #({b ∈ B | ψ b = j.2}.biUnion g') ≤ u * 1 :=
        (card_biUnion_le_card_mul _ _ 1 fun b hb => (hg' b (mem_filter.1 hb).1).1).trans
          (Nat.mul_le_mul_right _ (hψ2 _))
      have h3 := card_union_le ({a ∈ A | φ a = j.1}.biUnion g ∪ {b ∈ B | ψ b = j.2}.biUnion g') e
      have h4 := card_union_le ({a ∈ A | φ a = j.1}.biUnion g) ({b ∈ B | ψ b = j.2}.biUnion g')
      have h5 : #X ≤ 4 * u := by rw [hX]; omega
      calc #X * L ^ 2 ≤ 4 * u * L ^ 2 := Nat.mul_le_mul_right _ h5
        _ = u * (4 * L ^ 2) := by ring
        _ ≤ q := hu2
    · obtain ⟨hlT, rfl⟩ := mem_filter.1 hl'
      refine h.mono _ _ ?_ (hl l hlT)
      refine union_subset_union (union_subset_union ?_ ?_) subset_rfl
      · exact subset_biUnion_of_mem g (mem_filter.2 ⟨hα l hlT, rfl⟩)
      · exact subset_biUnion_of_mem g' (mem_filter.2 ⟨hβ l hlT, rfl⟩)
  calc #T ≤ ∑ _j ∈ J, q := hcov ▸ sum_le_sum hj
    _ = (C * q / u + 1) * (C * q / u + 1) * q := by simp [J]
    _ ≤ (9 * C * L ^ 2) * (9 * C * L ^ 2) * q := by gcongr
    _ = _ := by ring

/-! ### The dominated configuration -/

/-- Lengths from a dominated configuration with constant `y` in each row. -/
lemma dominated_y (hF : Forcing F Len K s) {b k : ℕ} (h : Dominated (F.image Prod.swap) b k) :
    ∃ X ⊆ F, #X ≤ b + k + 1 ∧ ∃ T : Finset ℤ, #T = (b - 1) * (k + 1) ∧
      ∀ l ∈ T, ∃ Y ⊆ X, #Y ≤ 4 ∧ l ∈ Len Y := by
  classical
  obtain ⟨T, z₀, A, P, r, hT, hA, hAF, hAd, hPF, hP, hdom, hinj, hsep, -⟩ := h
  have hsw : ∀ p : ℤ × ℤ, p ∈ F.image Prod.swap ↔ (p.2, p.1) ∈ F := fun p => by
    constructor
    · intro h; obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact hq
    · intro h; exact mem_image.2 ⟨_, h, rfl⟩
  have hX : A.image (fun a => (a, z₀)) ∪ P.image Prod.swap ⊆ F := by
    refine union_subset (image_subset_iff.2 fun a ha => (hsw _).1 (hAF a ha)) ?_
    exact image_subset_iff.2 fun p hp => (hsw _).1 (hPF hp)
  refine ⟨_, hX, ?_, ?_⟩
  · refine (card_union_le _ _).trans ?_
    have := card_image_le (s := A) (f := fun a : ℤ => (a, z₀))
    have := card_image_le (s := P) (f := Prod.swap)
    omega
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp at hA; subst hA; simp, by simp⟩
  have hm := A.min'_mem hne
  set m := A.min' hne with hmd
  refine ⟨((A.erase m) ×ˢ P).image fun t => K - t.2.1 - (t.1 - m) + 3 * s, ?_, ?_⟩
  · rw [card_image_of_injOn, card_product, card_erase_of_mem hm, hA, hP]
    rintro ⟨a, p⟩ h1 ⟨a', p'⟩ h2 he
    rw [coe_product, Set.mem_prod] at h1 h2
    simp only at h1 h2 he
    have a1 := mem_of_mem_erase h1.1
    have a2 := mem_of_mem_erase h2.1
    have a3 := A.min'_le a a1
    have a4 := A.min'_le a' a2
    have a5 := hAd a a1 m hm
    have a6 := hAd a' a2 m hm
    have hpp : p = p' := by
      refine hinj h1.2 h2.2 ?_
      rcases lt_trichotomy p.1 p'.1 with h3 | h3 | h3
      · have := (hsep p h1.2 p' h2.2 h3).1; omega
      · exact h3
      · have := (hsep p' h2.2 p h1.2 h3).1; omega
    subst hpp
    exact Prod.ext (by simp only; omega) rfl
  · intro l hl
    obtain ⟨⟨a, p⟩, h1, rfl⟩ := mem_image.1 hl
    obtain ⟨h2, h3⟩ := mem_product.1 h1
    simp only at h2 h3 ⊢
    obtain ⟨h4, h5⟩ := mem_erase.1 h2
    have h6 := lt_of_le_of_ne (A.min'_le a h5) (Ne.symm h4)
    have hY : ({(m, z₀), (a, z₀), (p.2, p.1)} : Finset (ℤ × ℤ)) ⊆
        A.image (fun a => (a, z₀)) ∪ P.image Prod.swap := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_union_left _ (mem_image_of_mem _ hm)
      · exact mem_union_left _ (mem_image_of_mem _ h5)
      · exact mem_union_right _ (mem_image.2 ⟨p, h3, rfl⟩)
    refine ⟨_, hY, card_le_three.trans (by norm_num), ?_⟩
    exact hF.three (m, z₀) (hX (hY (by simp))) (a, z₀) (hX (hY (by simp))) (p.2, p.1)
      (hX (hY (by simp))) (by simp; omega) (hdom p h3 m hm) (hdom p h3 a h5)

/-- Lengths from a dominated configuration with constant `x` in each row. -/
lemma dominated_x (hF : CertSystem F Len K s q L) {b k : ℕ} (h : Dominated F b k) :
    ∃ X ⊆ F, #X ≤ b + k + 1 ∧ ∃ T : Finset ℤ, #T = (b - 1) * k ∧ ∀ l ∈ T, l ∈ Len X := by
  classical
  obtain ⟨T, z₀, A, P, r, hT, hA, hAF, hAd, hPF, hP, hdom, hinj, hsep, hr, hrmax, hrne⟩ := h
  have hX : A.image (fun a => (z₀, a)) ∪ P ⊆ F :=
    union_subset (image_subset_iff.2 fun a ha => hAF a ha) hPF
  refine ⟨_, hX, ?_, ?_⟩
  · refine (card_union_le _ _).trans ?_
    have := card_image_le (s := A) (f := fun a : ℤ => (z₀, a))
    omega
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp at hA; subst hA; simp, by simp⟩
  have hm := A.min'_mem hne
  set m := A.min' hne with hmd
  have hlt : ∀ p ∈ P.erase r, p.1 < r.1 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hp
    exact lt_of_le_of_ne (hrmax p h2) fun h3 => h1 (hinj h2 hr h3)
  have hH : ∀ p ∈ P.erase r, r.1 - p.1 ≤ max |r.1 - p.1| |r.2 - p.2| ∧
      max |r.1 - p.1| |r.2 - p.2| ≤ r.1 - p.1 + 4 * T := fun p hp => by
    have h1 := hlt p hp
    have h2 := (hsep p (mem_of_mem_erase hp) r hr h1).2
    exact ⟨(le_abs_self _).trans (le_max_left _ _), max_le (by
      rw [abs_of_nonneg (by omega)]; omega) h2⟩
  refine ⟨((A.erase m) ×ˢ (P.erase r)).image fun t =>
    K - (t.1 - m) - max |r.1 - t.2.1| |r.2 - t.2.2| + 4 * s, ?_, ?_⟩
  · rw [card_image_of_injOn, card_product, card_erase_of_mem hm, card_erase_of_mem hr, hA, hP]
    · rfl
    rintro ⟨a, p⟩ h1 ⟨a', p'⟩ h2 he
    rw [coe_product, Set.mem_prod] at h1 h2
    simp only at h1 h2 he
    have a1 := mem_of_mem_erase h1.1
    have a2 := mem_of_mem_erase h2.1
    have a3 := A.min'_le a a1
    have a4 := A.min'_le a' a2
    have a5 := hAd a a1 m hm
    have a6 := hAd a' a2 m hm
    have b1 := hH p h1.2
    have b2 := hH p' h2.2
    have hpp : p = p' := by
      have c1 := mem_of_mem_erase h1.2
      have c2 := mem_of_mem_erase h2.2
      refine hinj c1 c2 ?_
      rcases lt_trichotomy p.1 p'.1 with h3 | h3 | h3
      · have := (hsep p c1 p' c2 h3).1; omega
      · exact h3
      · have := (hsep p' c2 p c1 h3).1; omega
    subst hpp
    exact Prod.ext (by simp only; omega) rfl
  · intro l hl
    obtain ⟨⟨a, p⟩, h1, rfl⟩ := mem_image.1 hl
    obtain ⟨h2, h3⟩ := mem_product.1 h1
    simp only at h2 h3 ⊢
    obtain ⟨h4, h5⟩ := mem_erase.1 h2
    have h6 := lt_of_le_of_ne (A.min'_le a h5) (Ne.symm h4)
    have hp := mem_of_mem_erase h3
    have h7 := hlt p h3
    have hY : ({(z₀, a), (z₀, m), p, r} : Finset (ℤ × ℤ)) ⊆ A.image (fun a => (z₀, a)) ∪ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_image_of_mem _ h5)
      · exact mem_union_left _ (mem_image_of_mem _ hm)
      · exact mem_union_right _ hp
      · exact mem_union_right _ hr
    refine hF.mono _ _ hY ?_
    refine hF.left (z₀, a) (hX (hY (by simp))) (z₀, m) (hX (hY (by simp))) p (hX (hY (by simp)))
      r (hX (hY (by simp))) (by simp; omega) ?_ ?_ ?_ ?_ ?_
    · rw [abs_sub_comm]; exact hdom p hp a h5
    · rw [abs_sub_comm]; exact hdom r hr a h5
    · rw [abs_sub_comm]; exact hdom p hp m hm
    · rw [abs_sub_comm]; exact hdom r hr m hm
    · rw [abs_of_nonneg (show 0 ≤ r.1 - p.1 by omega)]
      exact hrne p hp (ne_of_mem_erase h3)

/-! ### The path bound -/

lemma card_image_abs (X : Finset ℤ) (a : ℤ) : #X ≤ 2 * #(X.image fun x => |x - a|) := by
  refine card_le_mul_card_image _ 2 fun l _ => ?_
  refine le_trans (card_le_card (t := {a + l, a - l}) fun x hx => ?_) card_le_two
  have h1 := (mem_filter.1 hx).2
  simp only [mem_insert, mem_singleton]
  rcases abs_cases (x - a) with h2 | h2 <;> omega

/-- **The path bound** of `ENDPOINTS.md`, Section 1, with explicit constants. The base size `b` is
free. -/
theorem path_bound (h : PathSystem F Len K s P)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) F) {Λ b : ℕ} (hΛ1 : 1 ≤ Λ) (hb : 2 ≤ b)
    (hx : ∀ p ∈ F, ∀ q ∈ F, p.1 - q.1 < 2 ^ Λ) (hy : ∀ p ∈ F, ∀ q ∈ F, p.2 - q.2 < 2 ^ Λ) :
    ∃ m, #F ≤ 16 * b * P + m ∧
      m ^ 2 ≤ 2592 * (Λ * (4 * P / b + 2)) * (P * (20 * P) * (16000 * Λ * (41 * P))) := by
  classical
  have hsw : ∀ p : ℤ × ℤ, p ∈ F.image Prod.swap ↔ (p.2, p.1) ∈ F := fun p => by
    constructor
    · intro h; obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact hq
    · intro h; exact mem_image.2 ⟨_, h, rfl⟩
  have hrows : #(F.image Prod.snd) ≤ P := by
    have h1 : #(F.image Prod.snd) = #((F.image Prod.snd).image fun y => K - y + s) :=
      (card_image_of_injective _ fun y y' h => by omega).symm
    rw [h1]
    refine h.few _ fun l hl => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hl
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact ⟨{p}, by simpa, by simp, h.one p hp⟩
  have hlist : ∀ z, ∀ A ⊆ colOf (F.image Prod.swap) z, b ≤ #A →
      #(farList (F.image Prod.swap) z A) ≤ 20 * P := by
    intro z A hA hbA
    set U := farList (F.image Prod.swap) z A with hU
    have hrep : ∀ u ∈ U, ∃ y, (u, y) ∈ F ∧ #A ≤ 10 * #{a ∈ A | |z - y| < |u - a|} := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact ⟨p.1, (hsw p).1 h1, h2⟩
    choose! y hy1 hy2 using hrep
    have h1 : #U * #A ≤ 10 * #{t ∈ A ×ˢ U | |z - y t.2| < |t.2 - t.1|} := by
      rw [card_filter, sum_product_right, mul_sum, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      rw [← card_filter]; exact hy2 u hu
    have h2 : #{t ∈ A ×ˢ U | |z - y t.2| < |t.2 - t.1|} ≤ #A * (2 * P) := by
      rw [card_filter, sum_product, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun a ha => ?_
      rw [← card_filter]
      refine (card_image_abs _ a).trans (Nat.mul_le_mul_left _ ?_)
      have h3 := card_image_of_injective ((U.filter fun u => |z - y u| < |u - a|).image
        fun x => |x - a|) (f := fun l => K - l + 2 * s) fun l l' h => by simp only at h; omega
      rw [← h3]
      refine h.few _ fun l hl => ?_
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hl'
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      have haF : (a, z) ∈ F := (hsw (z, a)).1 (mem_colOf.1 (hA ha))
      have huF := hy1 u hu1
      rcases abs_cases (u - a) with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · refine ⟨{(a, z), (u, y u)}, by simp [insert_subset_iff, haF, huF],
          card_le_two.trans (by norm_num), ?_⟩
        rw [h4]
        exact h.cross _ haF _ huF (by rw [abs_sub_comm]; simp only; omega)
      · refine ⟨{(u, y u), (a, z)}, by simp [insert_subset_iff, haF, huF],
          card_le_two.trans (by norm_num), ?_⟩
        rw [h4, neg_sub]
        exact h.cross _ huF _ haF (by simp only; omega)
    have h3 : #A * #U ≤ #A * (20 * P) := by
      calc #A * #U = #U * #A := mul_comm _ _
        _ ≤ 10 * (#A * (2 * P)) := h1.trans (Nat.mul_le_mul_left _ h2)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hmain := grouping (F := F.image Prod.swap) (b := b) (K := 4 * P / b + 1) (Q₁ := P)
    (Q₂ := 20 * P) (E := 16000 * Λ * (41 * P)) (Λ := Λ) (by omega)
    (by rw [image_image]; exact hrows) hlist ?_ ?_ ?_
  · rwa [card_image_of_injective _ Prod.swap_injective] at hmain
  · intro F' hF' hu
    have hF'' : F'.image Prod.swap ⊆ F := image_subset_iff.2 fun p hp => (hsw p).1 (hF' hp)
    have h1 := incidence_bound (h.subset hF'').forcing ((h.subset hF'').fewLengths (40 * P))
      (hinj.mono (coe_subset.2 hF''))
      (by rw [image_image]; exact hu.trans (by omega))
      (((card_le_card (image_subset_image hF'')).trans hrows).trans (by omega)) hΛ1
      fun p hp q hq => hy p (hF'' hp) q (hF'' hq)
    rw [card_image_of_injective _ Prod.swap_injective, image_image, image_image] at h1
    refine h1.trans (le_of_eq ?_)
    change 16000 * Λ * (#(F'.image Prod.snd) * #(F'.image Prod.fst)) * (P + 40 * P) = _
    ring
  · intro hd
    obtain ⟨X, hX, -, T, hT, hT2⟩ := dominated_y h.forcing hd
    have h1 := h.few T fun l hl => by
      obtain ⟨Y, h1, h2, h3⟩ := hT2 l hl
      exact ⟨Y, h1.trans hX, h2, h3⟩
    rw [hT] at h1
    have h2 := Nat.lt_div_mul_add (a := 4 * P) (b := b) (by omega)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    have h3 : 1 ≤ b' := by omega
    set v := 4 * P / (b' + 1)
    nlinarith
  · intro p hp q hq
    exact hx _ ((hsw p).1 hp) _ ((hsw q).1 hq)

/-! ### The certificate bound -/

/-- Lists in the certificate setting, for either orientation. -/
lemma cert_list {F' : Finset (ℤ × ℤ)} {e : ℤ × ℤ → ℤ × ℤ} (h : CertSystem F Len K s q L)
    (heF : ∀ p ∈ F', e p ∈ F)
    (hpair : ∀ p ∈ F', ∀ p' ∈ F', |p.1 - p'.1| < |p.2 - p'.2| →
      |p.2 - p'.2| + 2 * s ∈ Len {e p, e p'}) {b : ℕ}
    (hb : 1 ≤ b) (hbq : (b + 40 * q / b + 2) * L ^ 2 ≤ q) (z : ℤ) {A : Finset ℤ}
    (hA : A ⊆ colOf F' z) (hbA : b ≤ #A) : #(farList F' z A) ≤ 40 * q := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨V, hV, hVc⟩ := exists_subset_card_eq hcon.le
  have hrep : ∀ u ∈ V, ∃ y, (y, u) ∈ F' ∧ #A ≤ 10 * #{a ∈ A | |z - y| < |u - a|} := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (hV hu)
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact ⟨p.1, h1, h2⟩
  choose! y hy1 hy2 using hrep
  have h1 : #A * #V ≤ 10 * #{t ∈ A ×ˢ V | |z - y t.2| < |t.2 - t.1|} := by
    rw [card_filter, sum_product_right, mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    rw [← card_filter]; exact hy2 u hu
  have hmult : ∀ (X : Finset ℤ) (a l : ℤ), #{x ∈ X | |x - a| + 2 * s = l} ≤ 2 := fun X a l => by
    refine le_trans (card_le_card (t := {a + (l - 2 * s), a - (l - 2 * s)}) fun x hx => ?_)
      card_le_two
    have h1 := (mem_filter.1 hx).2
    simp only [mem_insert, mem_singleton]
    rcases abs_cases (x - a) with h2 | h2 <;> omega
  obtain ⟨U₀, hU, hUc, V₀, hV₀, hVc₀, hlab⟩ := exists_small_subarray A V
    (fun a u => |z - y u| < |u - a|) (fun a u => |u - a| + 2 * s) (D := 2) (k := 10) (r := b) h1
    (fun a _ l => le_trans (card_le_card fun u hu => by
      rw [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.2⟩) (hmult V a l))
    (fun u _ l => le_trans (card_le_card fun a ha => by
      rw [mem_filter] at ha ⊢; rw [abs_sub_comm a]; exact ⟨ha.1, ha.2.2⟩) (hmult A u l))
    hb hbA
  rw [hVc] at hlab hVc₀
  set X := U₀.image (fun a => e (z, a)) ∪ V₀.image fun u => e (y u, u) with hX
  refine absurd (h.few X (union_subset
    (image_subset_iff.2 fun a ha => heF _ (mem_colOf.1 (hA (hU ha))))
    (image_subset_iff.2 fun u hu => heF _ (hy1 u (hV₀ hu)))) ?_
    (labels (fun a u => |z - y u| < |u - a|) (fun a u => |u - a| + 2 * s) U₀ V₀) fun l hl => ?_)
    (not_lt.2 (by omega))
  · refine le_trans (Nat.mul_le_mul_right _ ?_) hbq
    have h2 := card_union_le (U₀.image fun a => e (z, a)) (V₀.image fun u => e (y u, u))
    have h3 := card_image_le (s := U₀) (f := fun a => e (z, a))
    have h4 := card_image_le (s := V₀) (f := fun u => e (y u, u))
    rw [hX]; omega
  · obtain ⟨⟨a, u⟩, h2, rfl⟩ := mem_image.1 hl
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    obtain ⟨h5, h6⟩ := mem_product.1 h3
    simp only at h4 h5 h6 ⊢
    refine h.mono _ _ ?_ (hpair (y u, u) (hy1 u (hV₀ h6)) (z, a) (mem_colOf.1 (hA (hU h5)))
      (by rw [abs_sub_comm (y u)]; exact h4))
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_union_right _ (mem_image_of_mem _ h6)
    · exact mem_union_left _ (mem_image_of_mem _ h5)

/-- A set of links with distinct `x` and distinct `y` is small. -/
lemma cert_matching (h : CertSystem F Len K s q L) {b : ℕ} (hb : 1 ≤ b)
    (hbq : (b + 40 * q / b + 2) * L ^ 2 ≤ q) (hL : 1 ≤ L) {M : Finset (ℤ × ℤ)} (hM : M ⊆ F)
    (h1 : Set.InjOn Prod.fst (M : Set (ℤ × ℤ))) (h2 : Set.InjOn Prod.snd (M : Set (ℤ × ℤ))) :
    #M ≤ 32 * q := by
  classical
  by_contra hcon
  push Not at hcon
  have hbq' : b ≤ q := by
    have h3 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
    have h4 := (Nat.mul_le_mul_left (b + 40 * q / b + 2) h3).trans hbq
    generalize 40 * q / b = v at h4
    omega
  obtain ⟨V, hV, hVc⟩ := exists_subset_card_eq hcon.le
  have hex : ∀ p p' : ℤ × ℤ, ∃ l : ℤ, p ∈ F → p' ∈ F → p ≠ p' →
      l ∈ Len {p, p'} ∧ ∃ t : ℤ, (t = 2 ∨ t = 4) ∧ l = max |p.1 - p'.1| |p.2 - p'.2| + t := by
    intro p p'
    by_cases hc : p ∈ F ∧ p' ∈ F ∧ p ≠ p'
    · obtain ⟨t, h3, -, h4⟩ := h.pair p hc.1 p' hc.2.1 hc.2.2
      exact ⟨_, fun _ _ _ => ⟨h4, t, h3, rfl⟩⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ hc⟩
  choose f hf using hex
  -- at most eight links at a given label from a given link
  have hmult : ∀ p ∈ V, ∀ l, #{p' ∈ V | p ≠ p' ∧ ∃ t : ℤ, (t = 2 ∨ t = 4) ∧
      l = max |p.1 - p'.1| |p.2 - p'.2| + t} ≤ 8 := by
    intro p _ l
    have k1 : ∀ (g : ℤ × ℤ → ℤ), Set.InjOn g (V : Set (ℤ × ℤ)) →
        #{p' ∈ V | g p' ∈ ({g p + (l - 2), g p - (l - 2), g p + (l - 4), g p - (l - 4)} :
          Finset ℤ)} ≤ 4 := fun g hg => by
      refine le_trans (card_le_card_of_injOn g (fun p' hp' => (mem_filter.1 hp').2)
        (hg.mono (coe_subset.2 (filter_subset _ _)))) ?_
      exact card_le_four
    have k2 := k1 Prod.fst (h1.mono (coe_subset.2 hV))
    have k3 := k1 Prod.snd (h2.mono (coe_subset.2 hV))
    refine le_trans (card_le_card (fun p' hp' => ?_)) ((card_union_le _ _).trans (add_le_add k2 k3))
    obtain ⟨k4, -, t, k5, k6⟩ := mem_filter.1 hp'
    rw [mem_union, mem_filter, mem_filter]
    simp only [k4, true_and, mem_insert, mem_singleton]
    rcases max_cases |p.1 - p'.1| |p.2 - p'.2| with ⟨k7, -⟩ | ⟨k7, -⟩
    · left
      rcases abs_cases (p.1 - p'.1) with k8 | k8 <;> omega
    · right
      rcases abs_cases (p.2 - p'.2) with k8 | k8 <;> omega
  have hVF : V ⊆ F := hV.trans hM
  have hdens : #V * #V ≤ 2 * #{t ∈ V ×ˢ V | t.1 ≠ t.2} := by
    have k1 : ({t ∈ V ×ˢ V | t.1 ≠ t.2} : Finset _) = V.offDiag := by
      ext t; simp only [mem_filter, mem_product, mem_offDiag, and_assoc]
    rw [k1, offDiag_card, hVc]
    have k2 : 32 * q * 2 ≤ 32 * q * (32 * q) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨U₀, hU, hUc, V₀, hV₀, hVc₀, hlab⟩ := exists_small_subarray V V
    (fun p p' => p ≠ p') f (D := 8) (k := 2) (r := b) hdens
    (fun p hp l => le_trans (card_le_card fun p' hp' => by
      obtain ⟨k1, k2, k3⟩ := mem_filter.1 hp'
      obtain ⟨-, t, k4, k5⟩ := hf p p' (hVF hp) (hVF k1) k2
      exact mem_filter.2 ⟨k1, k2, t, k4, k3 ▸ k5⟩) (hmult p hp l))
    (fun p' hp' l => le_trans (card_le_card fun p hp => by
      obtain ⟨k1, k2, k3⟩ := mem_filter.1 hp
      obtain ⟨-, t, k4, k5⟩ := hf p p' (hVF k1) (hVF hp') k2
      refine mem_filter.2 ⟨k1, k2.symm, t, k4, ?_⟩
      rw [abs_sub_comm p'.1, abs_sub_comm p'.2]
      exact k3 ▸ k5) (hmult p' hp' l))
    hb (by omega)
  rw [hVc] at hlab hVc₀
  refine absurd (h.few (U₀ ∪ V₀) (union_subset (hU.trans hVF) (hV₀.trans hVF)) ?_
    (labels (fun p p' => p ≠ p') f U₀ V₀) fun l hl => ?_) (not_lt.2 (by omega))
  · refine le_trans (Nat.mul_le_mul_right _ ?_) hbq
    have k2 := card_union_le U₀ V₀
    have k3 : 32 * q / b ≤ 40 * q / b := Nat.div_le_div_right (by omega)
    omega
  · obtain ⟨⟨p, p'⟩, k2, rfl⟩ := mem_image.1 hl
    obtain ⟨k3, k4⟩ := mem_filter.1 k2
    obtain ⟨k5, k6⟩ := mem_product.1 k3
    refine h.mono _ _ ?_ (hf p p' (hVF (hU k5)) (hVF (hV₀ k6)) k4).1
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_union_left _ k5, mem_union_right _ k6⟩

lemma CertSystem.pair_snd (h : CertSystem F Len K s q L) : ∀ p ∈ F, ∀ p' ∈ F,
    |p.1 - p'.1| < |p.2 - p'.2| → |p.2 - p'.2| + 2 * s ∈ Len {p, p'} := by
  intro p hp p' hp' hlt
  have hne : p ≠ p' := fun h1 => by simp [h1] at hlt
  obtain ⟨t, -, h1, h2⟩ := h.pair p hp p' hp' hne
  rwa [max_eq_right hlt.le, h1 hlt.ne] at h2

lemma CertSystem.pair_fst (h : CertSystem F Len K s q L) : ∀ p ∈ F, ∀ p' ∈ F,
    |p.2 - p'.2| < |p.1 - p'.1| → |p.1 - p'.1| + 2 * s ∈ Len {p, p'} := by
  intro p hp p' hp' hlt
  have hne : p ≠ p' := fun h1 => by simp [h1] at hlt
  obtain ⟨t, -, h1, h2⟩ := h.pair p hp p' hp' hne
  rwa [max_eq_left hlt.le, h1 hlt.ne'] at h2

/-- The configuration `Dominated` would force too many lengths. -/
lemma CertSystem.dominated_few (h : CertSystem F Len K s q L) {b : ℕ} (hb : 2 ≤ b)
    (hbq : (b + 40 * q / b + 2) * L ^ 2 ≤ q) : ∀ X ⊆ F, #X ≤ b + (4 * q / b + 1) + 1 →
      ∀ T : Finset ℤ, (∀ l ∈ T, l ∈ Len X) → #T < (b - 1) * (4 * q / b + 1) := by
  intro X hX hXc T hT
  have h1 := h.few X hX (le_trans (Nat.mul_le_mul_right _ (by
    have : 4 * q / b ≤ 40 * q / b := Nat.div_le_div_right (by omega)
    omega)) hbq) T hT
  have h2 := Nat.lt_div_mul_add (a := 4 * q) (b := b) (by omega)
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h3 : 1 ≤ b' := by omega
  set v := 4 * q / (b' + 1)
  nlinarith

/-- All links lie in few rows or in few columns. -/
lemma CertSystem.split (h : CertSystem F Len K s q L) {b : ℕ} (hb : 1 ≤ b)
    (hbq : (b + 40 * q / b + 2) * L ^ 2 ≤ q) (hL : 1 ≤ L) :
    ∃ Fx Fy : Finset (ℤ × ℤ), Fx ⊆ F ∧ Fy ⊆ F ∧ F ⊆ Fx ∪ Fy ∧ #(Fx.image Prod.fst) ≤ 32 * q ∧
      #(Fy.image Prod.snd) ≤ 32 * q := by
  classical
  -- a maximal matching between the two coordinates
  obtain ⟨M, hM, hMmax⟩ := exists_max_image (F.powerset.filter fun M : Finset (ℤ × ℤ) =>
    Set.InjOn Prod.fst (M : Set (ℤ × ℤ)) ∧ Set.InjOn Prod.snd (M : Set (ℤ × ℤ))) card
    ⟨∅, by simp⟩
  obtain ⟨hMF, hM1, hM2⟩ := mem_filter.1 hM
  rw [mem_powerset] at hMF
  have hMc := cert_matching h hb hbq hL hMF hM1 hM2
  set Fx := F.filter fun p => p.1 ∈ M.image Prod.fst with hFx
  set Fy := F.filter fun p => p.2 ∈ M.image Prod.snd with hFy
  have hcov : F ⊆ Fx ∪ Fy := by
    intro p hp
    by_contra hc
    rw [mem_union, mem_filter, mem_filter] at hc
    push Not at hc
    have h1 := hc.1 hp
    have h2 := hc.2 hp
    have hpM : p ∉ M := fun h3 => h1 (mem_image_of_mem _ h3)
    have := hMmax (insert p M) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hp hMF), ?_, ?_⟩)
    · rw [card_insert_of_notMem hpM] at this; omega
    · rw [coe_insert, Set.injOn_insert (by simpa using hpM)]
      exact ⟨hM1, by rwa [← coe_image, mem_coe]⟩
    · rw [coe_insert, Set.injOn_insert (by simpa using hpM)]
      exact ⟨hM2, by rwa [← coe_image, mem_coe]⟩
  have hrx : #(Fx.image Prod.fst) ≤ 32 * q := (card_le_card (image_subset_iff.2 fun p hp =>
    (mem_filter.1 hp).2)).trans (card_image_le.trans hMc)
  have hry : #(Fy.image Prod.snd) ≤ 32 * q := (card_le_card (image_subset_iff.2 fun p hp =>
    (mem_filter.1 hp).2)).trans (card_image_le.trans hMc)
  exact ⟨Fx, Fy, filter_subset _ _, filter_subset _ _, hcov, hrx, hry⟩

/-- **The certificate bound** of `ENDPOINTS.md`, Section 1, with explicit constants. -/
theorem cert_bound (h : CertSystem F Len K s q L)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) F) {Λ b : ℕ} (hΛ1 : 1 ≤ Λ) (hb : 2 ≤ b)
    (hL : 1 ≤ L) (hbq : (b + 40 * q / b + 2) * L ^ 2 ≤ q)
    (hx : ∀ p ∈ F, ∀ q ∈ F, p.1 - q.1 < 2 ^ Λ) (hy : ∀ p ∈ F, ∀ q ∈ F, p.2 - q.2 < 2 ^ Λ) :
    ∃ m, #F ≤ 2 * (16 * b * (32 * q) + m) ∧ m ^ 2 ≤ 2592 * (Λ * (4 * q / b + 2)) *
      (32 * q * (40 * q) * (16000 * Λ * (81 * 80 ^ 2 * L ^ 4 * q + 80 * q))) := by
  classical
  have hq4 : 4 * L ^ 2 ≤ q := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hbq
    generalize 40 * q / b = v
    omega
  have hEgen : ∀ F' ⊆ F, #(F'.image Prod.fst) ≤ 80 * q → #(F'.image Prod.snd) ≤ 80 * q →
      #F' ^ 2 ≤ 16000 * Λ * (81 * 80 ^ 2 * L ^ 4 * q + 80 * q) *
        (#(F'.image Prod.fst) * #(F'.image Prod.snd)) := by
    intro F' hF' h1 h2
    refine (incidence_bound (h.subset hF').forcing
      ((h.subset hF').fewLengths (C := 80) (by norm_num) hL hq4)
      (hinj.mono (coe_subset.2 hF')) h1 h2 hΛ1 fun p hp q hq => hy p (hF' hp) q (hF' hq)).trans
      (le_of_eq (by ring))
  obtain ⟨Fx, Fy, hFxF, hFyF, hcov, hrx, hry⟩ := h.split (by omega) hbq hL
  have hsplit := (card_le_card hcov).trans (card_union_le _ _)
  have hsw : ∀ p : ℤ × ℤ, p ∈ Fy.image Prod.swap ↔ (p.2, p.1) ∈ Fy := fun p => by
    constructor
    · intro h; obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact hq
    · intro h; exact mem_image.2 ⟨_, h, rfl⟩
  obtain ⟨m₁, hm₁, hm₁'⟩ := grouping (F := Fx) (b := b) (K := 4 * q / b + 1) (Q₁ := 32 * q)
    (Q₂ := 40 * q) (E := 16000 * Λ * (81 * 80 ^ 2 * L ^ 4 * q + 80 * q)) (Λ := Λ) (by omega) hrx
    (fun z A hA hbA => cert_list (e := id) h (fun p hp => hFxF hp)
      (fun p hp p' hp' => h.pair_snd p (hFxF hp) p' (hFxF hp')) (by omega) hbq z hA hbA)
    (fun F' hF' hu => (hEgen F' (hF'.trans hFxF)
      (((card_le_card (image_subset_image hF')).trans hrx).trans (by omega))
      (hu.trans (by omega))).trans (le_of_eq (by ring)))
    (fun hd => by
      obtain ⟨X, hX, hXc, T, hT, hT2⟩ := dominated_x (h.subset hFxF) hd
      have := h.dominated_few hb hbq X (hX.trans hFxF) hXc T hT2
      omega)
    fun p hp q hq => hy p (hFxF hp) q (hFxF hq)
  obtain ⟨m₂, hm₂, hm₂'⟩ := grouping (F := Fy.image Prod.swap) (b := b) (K := 4 * q / b + 1)
    (Q₁ := 32 * q) (Q₂ := 40 * q) (E := 16000 * Λ * (81 * 80 ^ 2 * L ^ 4 * q + 80 * q)) (Λ := Λ)
    (by omega) (by rw [image_image]; exact hry)
    (fun z A hA hbA => cert_list (e := Prod.swap) h (fun p hp => hFyF ((hsw p).1 hp))
      (fun p hp p' hp' hlt => h.pair_fst (p.2, p.1) (hFyF ((hsw p).1 hp)) (p'.2, p'.1)
        (hFyF ((hsw p').1 hp')) hlt) (by omega) hbq z hA hbA)
    (fun F' hF' hu => by
      have hF'' : F'.image Prod.swap ⊆ Fy := image_subset_iff.2 fun p hp => (hsw p).1 (hF' hp)
      have h1 := hEgen (F'.image Prod.swap) (hF''.trans hFyF)
        (by rw [image_image]; exact hu.trans (by omega))
        (((card_le_card (image_subset_image hF'')).trans hry).trans (by omega))
      rw [card_image_of_injective _ Prod.swap_injective, image_image, image_image] at h1
      exact h1)
    (fun hd => by
      obtain ⟨X, hX, hXc, T, hT, hT2⟩ := dominated_y (h.subset hFyF).forcing hd
      have := h.dominated_few hb hbq X (hX.trans hFyF) hXc T fun l hl => by
        obtain ⟨Y, h1, -, h3⟩ := hT2 l hl
        exact h.mono _ _ h1 h3
      have h4 : (b - 1) * (4 * q / b + 1) ≤ (b - 1) * (4 * q / b + 1 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega)
    fun p hp q hq => hx _ (hFyF ((hsw p).1 hp)) _ (hFyF ((hsw q).1 hq))
  rw [card_image_of_injective _ Prod.swap_injective] at hm₂
  refine ⟨max m₁ m₂, ?_, ?_⟩
  · have := le_max_left m₁ m₂
    have := le_max_right m₁ m₂
    omega
  · rcases max_cases m₁ m₂ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact hm₁'
    · exact hm₂'

end Systems

end Erdos84CycleSets
