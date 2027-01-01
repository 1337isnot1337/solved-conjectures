import Conjectures.CommonDecompositions.Pairs
import Mathlib.Combinatorics.Hall.Basic

import Mathlib.Tactic.FieldSimp

/-!
# The estimates (3) and (4), and the restart of Section 4

`sparse_bound` is (3) and (4), with explicit error terms, for two graphs with `m ≤ 4n` edges.
`matched_star` replaces that decomposition when one graph has a vertex of very large degree.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-! ### The estimates (3) and (4) -/

/-- The estimates (3) and (4), together with the two facts that Section 4 uses about the graph
`X` carrying the reserved edges and the other graph `Y`. -/
theorem sparse_bound [Nonempty V] {A B : Finset (Sym2 V)} (hA : Loopless A) (hB : Loopless B)
    {m : ℕ} (hAm : A.card = m) (hBm : B.card = m) (hm : m ≤ 4 * Fintype.card V) {r : ℕ}
    (hr : r = (Fintype.card V).sqrt.sqrt) :
    ∃ X Y : Finset (Sym2 V), (X = A ∧ Y = B ∨ X = B ∧ Y = A) ∧ ∃ D M k : ℕ,
      Matched A B k ∧ D ≤ M ∧ M ≤ m ∧ D * m ≤ Fintype.card V * M + m ∧
      (∃ v, D ≤ deg X v) ∧
      k * (2 * M + Fintype.card V) ≤
        2 * Fintype.card V * D + 100 * (r + 1) ^ 3 * (2 * M + Fintype.card V) ∧
      k * (2 * m + Fintype.card V) ≤ 2 * Fintype.card V * min m (Fintype.card V) +
        (100 * (r + 1) ^ 3 + 2) * (2 * m + Fintype.card V) ∧
      ∀ v, deg Y v ≤ m - M + (r + 1) ^ 2 := by
  classical
  set n := Fintype.card V with hn
  have hn0 : 0 < n := Fintype.card_pos
  -- the second estimate follows from the first and (3)
  have second : ∀ D M k : ℕ, D ≤ M → M ≤ m → D ≤ n → D * m ≤ n * M + m →
      k * (2 * M + n) ≤ 2 * n * D + 100 * (r + 1) ^ 3 * (2 * M + n) →
      k * (2 * m + n) ≤ 2 * n * min m n + (100 * (r + 1) ^ 3 + 2) * (2 * m + n) := by
    intro D M k hDM hMm hDn hDm hk
    set E := 100 * (r + 1) ^ 3 with hE
    have h1 : D * (2 * m + n) ≤ min m n * (2 * M + n) + (2 * m + n) := by
      rcases le_total m n with h | h
      · rw [min_eq_left h]
        have h2 := Nat.mul_le_mul_right (2 * m + n) hDM
        have h3 := Nat.mul_le_mul_left M (le_refl n)
        have h4 := Nat.mul_le_mul_right n hMm
        have e1 : M * (2 * m + n) = 2 * (m * M) + M * n := by ring
        have e2 : m * (2 * M + n) = 2 * (m * M) + m * n := by ring
        omega
      · rw [min_eq_right h]
        have h2 := Nat.mul_le_mul_right n hDn
        have e1 : D * (2 * m + n) = 2 * (D * m) + D * n := by ring
        have e2 : n * (2 * M + n) = 2 * (n * M) + n * n := by ring
        omega
    have hpos : 0 < 2 * M + n := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have h2 := Nat.mul_le_mul_right (2 * m + n) hk
    have h3 := Nat.mul_le_mul_left (2 * n) h1
    have h4 := Nat.mul_le_mul_right (2 * m + n) (show 2 * n ≤ 2 * (2 * M + n) by omega)
    calc k * (2 * m + n) * (2 * M + n) = k * (2 * M + n) * (2 * m + n) := by ring
      _ ≤ (2 * n * D + E * (2 * M + n)) * (2 * m + n) := h2
      _ = 2 * n * (D * (2 * m + n)) + E * (2 * M + n) * (2 * m + n) := by ring
      _ ≤ 2 * n * (min m n * (2 * M + n) + (2 * m + n)) + E * (2 * M + n) * (2 * m + n) :=
          Nat.add_le_add_right h3 _
      _ = 2 * n * min m n * (2 * M + n) + 2 * n * (2 * m + n)
            + E * (2 * M + n) * (2 * m + n) := by ring
      _ ≤ 2 * n * min m n * (2 * M + n) + 2 * (2 * M + n) * (2 * m + n)
            + E * (2 * M + n) * (2 * m + n) :=
          Nat.add_le_add_right (Nat.add_le_add_left h4 _) _
      _ = (2 * n * min m n + (E + 2) * (2 * m + n)) * (2 * M + n) := by ring
  -- apply Section 3 with the graph having more high edges first
  have main : ∀ X Y : Finset (Sym2 V), Loopless X → Loopless Y → X.card = m → Y.card = m →
      (Y.filter fun e => ∃ v ∈ e, v ∈ univ.filter fun v => (r + 1) ^ 2 < deg Y v).card ≤
        (X.filter fun e => ∃ v ∈ e, v ∈ univ.filter fun v => (r + 1) ^ 2 < deg X v).card →
      ∃ D M k : ℕ, Matched X Y k ∧ D ≤ M ∧ M ≤ m ∧ D * m ≤ n * M + m ∧ (∃ v, D ≤ deg X v) ∧
        k * (2 * M + n) ≤ 2 * n * D + 100 * (r + 1) ^ 3 * (2 * M + n) ∧
        k * (2 * m + n) ≤ 2 * n * min m n + (100 * (r + 1) ^ 3 + 2) * (2 * m + n) ∧
        ∀ v, deg Y v ≤ m - M + (r + 1) ^ 2 := by
    intro X Y hX hY hXm hYm hle
    obtain ⟨D, k, hM, hD, hDm, hv, hk, hdeg⟩ := sparse_aux hX hY (hXm.trans hYm.symm)
      (hXm ▸ hm) hr _ _ rfl rfl _ _ rfl rfl hle
    set b := (Y.filter fun e => ∃ v ∈ e, v ∈ univ.filter fun v => (r + 1) ^ 2 < deg Y v).card
      with hb
    have hbm : b ≤ m := hYm ▸ card_filter_le _ _
    rw [hYm] at hD hk
    rw [hYm, hXm] at hDm
    rw [← hn] at hDm hk
    have hDn : D ≤ n := by
      obtain ⟨v, hv⟩ := hv
      exact hv.trans ((deg_le_pred hX v).trans (Nat.sub_le _ _))
    refine ⟨D, m - b, k, hM, hD, Nat.sub_le _ _, hDm, hv, hk,
      second D (m - b) k hD (Nat.sub_le _ _) hDn hDm hk, fun v => ?_⟩
    rw [Nat.sub_sub_self hbm]
    exact hdeg v
  rcases le_total
      (B.filter fun e => ∃ v ∈ e, v ∈ univ.filter fun v => (r + 1) ^ 2 < deg B v).card
      (A.filter fun e => ∃ v ∈ e, v ∈ univ.filter fun v => (r + 1) ^ 2 < deg A v).card with h | h
  · exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, main A B hA hB hAm hBm h⟩
  · obtain ⟨D, M, k, hM, rest⟩ := main B A hB hA hBm hAm h
    exact ⟨B, A, Or.inr ⟨rfl, rfl⟩, D, M, k, hM.symm, rest⟩

/-! ### Restarting from a vertex of very large degree -/

/-- One graph has a vertex `v` of very large degree and the other has small maximum degree. -/
lemma matched_star {X Y : Finset (Sym2 V)} (hX : Loopless X) (hY : Loopless Y)
    (h : X.card = Y.card) (v : V) {Δ T : ℕ} (hΔ : ∀ w, deg Y w ≤ Δ)
    (hT : 2 * Fintype.card V ≤ 3 * T + 3) (hsmall : 2 * (X.card - deg X v) + 2 * Δ + 2 ≤ T + 1) :
    Matched X Y T := by
  classical
  have hn0 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  set n := Fintype.card V with hn
  set d := deg X v with hd
  set s := X.card - d with hs
  set Av := X.filter (v ∈ ·) with hAv
  have hAvc : Av.card = d := rfl
  have hdX : d ≤ X.card := card_filter_le _ _
  have hdn : d ≤ n - 1 := deg_le_pred hX v
  obtain ⟨F, hFY, hFc⟩ := exists_subset_card_eq (show d ≤ Y.card by omega)
  have hFl : Loopless F := hY.mono hFY
  obtain ⟨C, hCcov, -, hCc⟩ := exists_cover hFl
  rw [← hn, hFc] at hCc
  have hCT : C.card ≤ T := by
    have h1 : 3 * C.card < 2 * n := by
      by_contra hcon
      have h2 := Nat.mul_le_mul_right (2 * d + n) (not_lt.1 hcon)
      have h3 := Nat.mul_le_mul_left (2 * n) (show d + 1 ≤ n by omega)
      have e1 : 3 * C.card * (2 * d + n) = 3 * (C.card * (2 * d + n)) := by ring
      have e2 : 2 * n * (2 * d + n) = 4 * (n * d) + 2 * n * n := by ring
      have e3 : 2 * n * d = 2 * (n * d) := by ring
      have e4 : 2 * n * (d + 1) = 2 * (n * d) + 2 * n := by ring
      have e5 : 2 * n * n = 2 * (n * n) := by ring
      omega
    omega
  have : Nonempty V := ⟨v⟩
  have : Nonempty (Sym2 V) := ⟨s(v, v)⟩
  have hcen : ∀ e : Sym2 V, ∃ c : V, e ∈ F → c ∈ C ∧ c ∈ e := by
    intro e
    by_cases he : e ∈ F
    · obtain ⟨c, hc, hce⟩ := hCcov e he
      exact ⟨c, fun _ => ⟨hc, hce⟩⟩
    · exact ⟨v, fun h => absurd h he⟩
  choose cen hcen using hcen
  set I := F.image cen with hI
  set p := I.card with hp
  have hpT : p ≤ T := by
    refine (card_le_card fun c hc => ?_).trans hCT
    obtain ⟨e, he, rfl⟩ := mem_image.1 hc
    exact (hcen e he).1
  obtain ⟨φ, hφ, hφi⟩ := exists_injOn_image_eq (s := F) (t := Av) (hFc.trans hAvc.symm)
  set Q : V → Finset (Sym2 V) := fun c => F.filter (cen · = c) with hQ
  set P : V → Finset (Sym2 V) := fun c => (Q c).image φ with hP
  have hQF : ∀ c, Q c ⊆ F := fun c => filter_subset _ _
  have hPA : ∀ c, P c ⊆ Av := fun c => (image_subset_image (hQF c)).trans hφ.le
  have hQstar : ∀ c, ∀ e ∈ Q c, c ∈ e := by
    intro c e he
    rw [hQ, mem_filter] at he
    exact he.2 ▸ (hcen e he.1).2
  have hPstar : ∀ c, ∀ e ∈ P c, v ∈ e := fun c e he => (mem_filter.1 (hPA c he)).2
  have hiso : ∀ c, Iso (P c) (Q c) := fun c =>
    star_iso (hPstar c) (hX.mono ((hPA c).trans (filter_subset _ _))) (hQstar c)
      (hFl.mono (hQF c)) (card_image_of_injOn (hφi.mono (coe_subset.2 (hQF c))))
  have hQQ : ∀ c c' e, e ∈ Q c → e ∈ Q c' → c = c' := by
    intro c c' e h1 h2
    rw [hQ, mem_filter] at h1 h2
    exact h1.2.symm.trans h2.2
  have hPP : ∀ c c' e, e ∈ P c → e ∈ P c' → c = c' := by
    intro c c' e h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, hxy⟩ := mem_image.1 h2
    have := hφi (hQF c' hy) (hQF c hx) hxy
    exact hQQ c c' x hx (this ▸ hy)
  have hQall : ∀ e, e ∈ F ↔ ∃ c : I, e ∈ Q c.1 := by
    intro e
    constructor
    · intro he
      exact ⟨⟨cen e, mem_image_of_mem _ he⟩, mem_filter.2 ⟨he, rfl⟩⟩
    · rintro ⟨c, hc⟩
      exact hQF _ hc
  have hPall : ∀ e, e ∈ Av ↔ ∃ c : I, e ∈ P c.1 := by
    intro e
    constructor
    · intro he
      rw [← hφ] at he
      obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      obtain ⟨c, hc⟩ := (hQall x).1 hx
      exact ⟨c, mem_image_of_mem _ hc⟩
    · rintro ⟨c, hc⟩
      exact hPA _ hc
  have hPs : Splits Av fun c : I => P c.1 :=
    ⟨fun a b hab => disjoint_left.2 fun e h1 h2 => hab (Subtype.ext (hPP _ _ e h1 h2)), hPall⟩
  have hQs : Splits F fun c : I => Q c.1 :=
    ⟨fun a b hab => disjoint_left.2 fun e h1 h2 => hab (Subtype.ext (hQQ _ _ e h1 h2)), hQall⟩
  set A2 := X \ Av with hA2
  set E0 := Y \ F with hE0
  have hAX : Av ⊆ X := filter_subset _ _
  have hA2c : A2.card = s := by rw [hA2, card_sdiff_of_subset hAX, hAvc]
  have hE0c : E0.card = s := by rw [hE0, card_sdiff_of_subset hFY, hFc, ← h]
  have hA2l : Loopless A2 := hX.mono sdiff_subset
  have hE0l : Loopless E0 := hY.mono sdiff_subset
  have hXsplit : Av ∪ A2 = X := union_sdiff_of_subset hAX
  have hYsplit : F ∪ E0 = Y := union_sdiff_of_subset hFY
  by_cases hps : p + s ≤ T
  · have h1 : Matched Av F p :=
      Matched.of_fintype (ι := I) _ _ hPs hQs (fun c => hiso c.1) (by simp [hp])
    have h2 : Matched A2 E0 s :=
      Matched.singles hA2l hE0l (hA2c.trans hE0c.symm) hA2c.le
    have := h1.add h2 (show Disjoint Av A2 from disjoint_sdiff)
      (show Disjoint F E0 from disjoint_sdiff)
    rw [hXsplit, hYsplit] at this
    exact this.mono hps
  -- insert each remaining pair of edges into a different star
  obtain ⟨g, hg, hgi⟩ := exists_injOn_image_eq (s := E0) (t := A2) (hE0c.trans hA2c.symm)
  have hgm : ∀ e ∈ E0, g e ∈ A2 := fun e he => hg ▸ mem_image_of_mem _ he
  set bad : Sym2 V → Finset V := fun e =>
    I.filter fun c => ¬ VDisj (Q c) {e} ∨ ¬ VDisj (P c) {g e} with hbad
  have hbadc : ∀ e ∈ E0, (bad e).card ≤ 2 * Δ + 2 := by
    intro e he
    -- stars of `Y` meeting `e`
    have hY' : ∀ u, (I.filter fun c => ∃ f ∈ Q c, u ∈ f).card ≤ Δ := by
      intro u
      have : (I.filter fun c => ∃ f ∈ Q c, u ∈ f) ⊆ (F.filter (u ∈ ·)).image cen := by
        intro c hc
        obtain ⟨-, f, hf, huf⟩ := mem_filter.1 hc
        rw [hQ, mem_filter] at hf
        exact mem_image.2 ⟨f, mem_filter.2 ⟨hf.1, huf⟩, hf.2⟩
      exact ((card_le_card this).trans card_image_le).trans ((deg_mono hFY u).trans (hΔ u))
    -- at most one star of `X` uses a given vertex other than `v`
    have hX' : ∀ u, u ≠ v → (I.filter fun c => ∃ f ∈ P c, u ∈ f).card ≤ 1 := by
      intro u hu
      refine card_le_one.2 fun c hc c' hc' => ?_
      have key : ∀ c ∈ I.filter (fun c => ∃ f ∈ P c, u ∈ f), s(v, u) ∈ P c := by
        intro c hc
        obtain ⟨-, f, hf, huf⟩ := mem_filter.1 hc
        rwa [(Sym2.mem_and_mem_iff (Ne.symm hu)).1 ⟨hPstar c f hf, huf⟩] at hf
      exact hPP c c' _ (key c hc) (key c' hc')
    have hge := hgm e he
    rw [hA2, mem_sdiff] at hge
    have hvg : v ∉ g e := fun hv => hge.2 (mem_filter.2 ⟨hge.1, hv⟩)
    obtain ⟨a, b, hab⟩ : ∃ a b, e = s(a, b) := by
      induction e with
      | _ a b => exact ⟨a, b, rfl⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, g e = s(x, y) := by
      induction g e with
      | _ x y => exact ⟨x, y, rfl⟩
    have hxv : x ≠ v := fun hx => hvg (by rw [hxy, hx]; exact Sym2.mem_mk_left _ _)
    have hyv : y ≠ v := fun hy => hvg (by rw [hxy, hy]; exact Sym2.mem_mk_right _ _)
    have hsub : bad e ⊆ ((I.filter fun c => ∃ f ∈ Q c, a ∈ f) ∪
        (I.filter fun c => ∃ f ∈ Q c, b ∈ f)) ∪
        ((I.filter fun c => ∃ f ∈ P c, x ∈ f) ∪ (I.filter fun c => ∃ f ∈ P c, y ∈ f)) := by
      intro c hc
      obtain ⟨hcI, hc⟩ := mem_filter.1 hc
      simp only [mem_union, mem_filter, hcI, true_and]
      rcases hc with hc | hc
      · simp only [VDisj, mem_singleton, forall_eq, not_forall, not_not, exists_prop] at hc
        obtain ⟨f, hf, u, huf, hue⟩ := hc
        rw [hab, Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        exacts [Or.inl (Or.inl ⟨f, hf, huf⟩), Or.inl (Or.inr ⟨f, hf, huf⟩)]
      · simp only [VDisj, mem_singleton, forall_eq, not_forall, not_not, exists_prop] at hc
        obtain ⟨f, hf, u, huf, hue⟩ := hc
        rw [hxy, Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        exacts [Or.inr (Or.inl ⟨f, hf, huf⟩), Or.inr (Or.inr ⟨f, hf, huf⟩)]
    have h1 := card_le_card hsub
    have h2 := card_union_le ((I.filter fun c => ∃ f ∈ Q c, a ∈ f) ∪
        (I.filter fun c => ∃ f ∈ Q c, b ∈ f))
        ((I.filter fun c => ∃ f ∈ P c, x ∈ f) ∪ (I.filter fun c => ∃ f ∈ P c, y ∈ f))
    have h3 := card_union_le (I.filter fun c => ∃ f ∈ Q c, a ∈ f)
        (I.filter fun c => ∃ f ∈ Q c, b ∈ f)
    have h4 := card_union_le (I.filter fun c => ∃ f ∈ P c, x ∈ f)
        (I.filter fun c => ∃ f ∈ P c, y ∈ f)
    have h5 := hY' a
    have h6 := hY' b
    have h7 := hX' x hxv
    have h8 := hX' y hyv
    omega
  obtain ⟨f, hfinj, hf⟩ : ∃ f : E0 → V, Function.Injective f ∧ ∀ e : E0, f e ∈ I \ bad e.1 := by
    refine (all_card_le_biUnion_card_iff_exists_injective fun e : E0 => I \ bad e.1).1
      fun S => ?_
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    have h1 : S.card ≤ s := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_coe, hE0c]
    have h2 : s ≤ (I \ bad e.1).card := by
      have h3 := hbadc e.1 e.2
      have h4 := le_card_sdiff (bad e.1) I
      omega
    exact (h1.trans h2).trans (card_le_card (subset_biUnion_of_mem (fun e : E0 => I \ bad e.1) he))
  have hfI : ∀ e, f e ∈ I := fun e => (mem_sdiff.1 (hf e)).1
  have hfQ : ∀ e : E0, VDisj (Q (f e)) {e.1} ∧ VDisj (P (f e)) {g e.1} := by
    intro e
    have h1 := hf e
    rw [mem_sdiff, hbad, mem_filter, not_and, not_or, not_not, not_not] at h1
    exact h1.2 h1.1
  set extra : V → Finset (Sym2 V) := fun c => (univ.filter fun e : E0 => f e = c).image
    Subtype.val with hextra
  have hex : ∀ c, extra c = ∅ ∨ ∃ e : E0, f e = c ∧ extra c = {e.1} := by
    intro c
    by_cases hc : ∃ e, f e = c
    · obtain ⟨e, he⟩ := hc
      refine Or.inr ⟨e, he, ?_⟩
      have : (univ.filter fun e' : E0 => f e' = c) = {e} := by
        ext e'
        rw [mem_filter, mem_singleton]
        exact ⟨fun h => hfinj (h.2.trans he.symm), fun h => ⟨mem_univ _, h ▸ he⟩⟩
      simp only [hextra, this, image_singleton]
    · refine Or.inl ?_
      simp only [hextra, image_eq_empty, filter_eq_empty_iff]
      exact fun e _ h => hc ⟨e, h⟩
  have hexE : ∀ c, extra c ⊆ E0 := by
    intro c e he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact x.2
  have hexA : ∀ c, (extra c).image g ⊆ A2 := fun c =>
    (image_subset_image (hexE c)).trans hg.le
  have hexall : ∀ e, e ∈ E0 ↔ ∃ c : I, e ∈ extra c.1 := by
    intro e
    constructor
    · intro he
      exact ⟨⟨f ⟨e, he⟩, hfI _⟩, mem_image.2 ⟨⟨e, he⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩⟩
    · rintro ⟨c, hc⟩
      exact hexE _ hc
  have hexx : ∀ c c' e, e ∈ extra c → e ∈ extra c' → c = c' := by
    intro c c' e h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, hxy⟩ := mem_image.1 h2
    rw [mem_filter] at hx hy
    rw [← hx.2, ← hy.2, Subtype.ext hxy]
  have hexg : ∀ c c' e, e ∈ (extra c).image g → e ∈ (extra c').image g → c = c' := by
    intro c c' e h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, hxy⟩ := mem_image.1 h2
    have := hgi (hexE c' hy) (hexE c hx) hxy
    exact hexx c c' x hx (this ▸ hy)
  have hgs : Splits A2 fun c : I => (extra c.1).image g := by
    refine ⟨fun a b hab => disjoint_left.2 fun e h1 h2 =>
      hab (Subtype.ext (hexg _ _ e h1 h2)), fun e => ?_⟩
    constructor
    · intro he
      rw [← hg] at he
      obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      obtain ⟨c, hc⟩ := (hexall x).1 hx
      exact ⟨c, mem_image_of_mem _ hc⟩
    · rintro ⟨c, hc⟩
      exact hexA _ hc
  have hes : Splits E0 fun c : I => extra c.1 :=
    ⟨fun a b hab => disjoint_left.2 fun e h1 h2 => hab (Subtype.ext (hexx _ _ e h1 h2)), hexall⟩
  -- the union of two splittings with the same index
  have hsum : ∀ (G G' : Finset (Sym2 V)) (R R' : I → Finset (Sym2 V)), Splits G R →
      Splits G' R' → Disjoint G G' → Splits (G ∪ G') fun c => R c ∪ R' c := by
    intro G G' R R' hR hR' hG
    have h1 : ∀ c, R c ⊆ G := fun c e he => (hR.2 e).2 ⟨c, he⟩
    have h2 : ∀ c, R' c ⊆ G' := fun c e he => (hR'.2 e).2 ⟨c, he⟩
    refine ⟨fun a b hab => ?_, fun e => ?_⟩
    · rw [Function.onFun, disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hR.1 hab, disjoint_of_subset_left (h1 _) (disjoint_of_subset_right (h2 _) hG)⟩,
        (disjoint_of_subset_left (h1 _) (disjoint_of_subset_right (h2 _) hG)).symm, hR'.1 hab⟩
    · simp only [mem_union, hR.2, hR'.2, exists_or]
  have h1 := hsum _ _ _ _ hPs hgs (show Disjoint Av A2 from disjoint_sdiff)
  have h2 := hsum _ _ _ _ hQs hes (show Disjoint F E0 from disjoint_sdiff)
  rw [hXsplit] at h1
  rw [hYsplit] at h2
  refine Matched.of_fintype (ι := I) _ _ h1 h2 (fun c => ?_) (by simpa [← hp] using hpT)
  rcases hex c.1 with h0 | ⟨e, he, h0⟩
  · rw [h0, image_empty, union_empty, union_empty]
    exact hiso _
  rw [h0, image_singleton]
  obtain ⟨hq, hp'⟩ := hfQ e
  rw [he] at hq hp'
  refine Iso.union (hiso _) ?_ hp' hq
  have hge := hA2l _ (hgm e.1 e.2)
  have hel := hE0l _ e.2
  have hsingle : ∀ z : Sym2 V, ¬ z.IsDiag → IsMatching {z} := by
    intro z hz
    refine ⟨fun y hy => ?_, fun a ha b hb _ _ _ => ?_⟩
    · rw [mem_singleton] at hy
      exact hy ▸ hz
    · rw [mem_singleton] at ha hb
      rw [ha, hb]
  exact matching_iso (hsingle _ hge) (hsingle _ hel) (by simp)

end CommonDecompositions
