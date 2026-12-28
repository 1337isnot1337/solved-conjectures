import Conjectures.RamaniPortCost.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Balanced extension of an equitable array by one column

Rows are the edges of a bipartite multigraph whose two sides are the symbols of two given columns.
A new column separating the rows together with each of them is a proper edge coloring.  We prove
König's bound for such colorings and balance the color classes by swaps on two-colored components.
A counting bound on the edges of a component replaces the discussion of alternating paths.
-/

namespace RamaniPortCost

open Finset

variable {ρ α β κ : Type*}

/-- `c` is a proper coloring of the rows in `R`: rows with the same color differ in both `x`
and `y`. -/
def ProperOn (x : ρ → α) (y : ρ → β) (R : Set ρ) (c : ρ → κ) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, r ≠ s → c r = c s → x r ≠ x s ∧ y r ≠ y s

/-- Rows of `R` with colors `p` and `q` are joined when they agree in `x` or in `y`. -/
def swapGraph (x : ρ → α) (y : ρ → β) (R : Set ρ) (c : ρ → κ) (p q : κ) : SimpleGraph ρ where
  Adj r s := r ≠ s ∧ r ∈ R ∧ s ∈ R ∧ ((c r = p ∧ c s = q) ∨ (c r = q ∧ c s = p)) ∧
    (x r = x s ∨ y r = y s)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1.symm.imp And.symm And.symm,
    h.2.2.2.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- Interchange the colors `p` and `q` on a component of the swap graph. -/
noncomputable def swapColor {x : ρ → α} {y : ρ → β} {R : Set ρ} {c : ρ → κ} {p q : κ}
    (K : (swapGraph x y R c p q).ConnectedComponent) (r : ρ) : κ :=
  if (swapGraph x y R c p q).connectedComponentMk r = K then Equiv.swap p q (c r) else c r

theorem swapColor_of_mem {x : ρ → α} {y : ρ → β} {R : Set ρ} {c : ρ → κ} {p q : κ}
    {K : (swapGraph x y R c p q).ConnectedComponent} [DecidableEq κ] {r : ρ}
    (h : (swapGraph x y R c p q).connectedComponentMk r = K) :
    swapColor K r = Equiv.swap p q (c r) := by
  rw [swapColor, ite_eq_left h]; congr!

theorem swapColor_of_not_mem {x : ρ → α} {y : ρ → β} {R : Set ρ} {c : ρ → κ} {p q : κ}
    {K : (swapGraph x y R c p q).ConnectedComponent} {r : ρ}
    (h : (swapGraph x y R c p q).connectedComponentMk r ≠ K) :
    swapColor K r = c r := by
  rw [swapColor, ite_eq_right h]

theorem ProperOn.swapColor {x : ρ → α} {y : ρ → β} {R : Set ρ} {c : ρ → κ} {p q : κ}
    (hc : ProperOn x y R c) (K : (swapGraph x y R c p q).ConnectedComponent) :
    ProperOn x y R (swapColor K) := by
  classical
  have key : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → (swapGraph x y R c p q).connectedComponentMk r = K →
      (swapGraph x y R c p q).connectedComponentMk s ≠ K → Equiv.swap p q (c r) = c s →
      x r ≠ x s ∧ y r ≠ y s := by
    intro r hr s hs hrs hK hK' h
    by_cases hp : c r = p
    · rw [hp, Equiv.swap_apply_left] at h
      by_contra hxy
      apply hK'
      rw [← hK]
      refine (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (⟨hrs, hr, hs, .inl ⟨hp, h.symm⟩, ?_⟩ : (swapGraph x y R c p q).Adj r s)).symm
      tauto
    by_cases hq : c r = q
    · rw [hq, Equiv.swap_apply_right] at h
      by_contra hxy
      apply hK'
      rw [← hK]
      refine (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (⟨hrs, hr, hs, .inr ⟨hq, h.symm⟩, ?_⟩ : (swapGraph x y R c p q).Adj r s)).symm
      tauto
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq] at h
      exact hc r hr s hs hrs h
  intro r hr s hs hrs h
  unfold RamaniPortCost.swapColor at h
  split_ifs at h with h1 h2 h2
  · exact hc r hr s hs hrs ((Equiv.swap p q).injective h)
  · exact key r hr s hs hrs h1 h2 h
  · have := key s hs r hr hrs.symm h2 h1 h.symm
    exact ⟨this.1.symm, this.2.symm⟩
  · exact hc r hr s hs hrs h

variable [Fintype ρ]

open Classical in
/-- The rows of color `k` in a component. -/
noncomputable def compClass {x : ρ → α} {y : ρ → β} {R : Set ρ} {c : ρ → κ} {p q : κ}
    (K : (swapGraph x y R c p q).ConnectedComponent) (k : κ) : Finset ρ :=
  univ.filter fun r => (swapGraph x y R c p q).connectedComponentMk r = K ∧ c r = k

open Classical in
/-- A component has at most one more vertex than its number of `x`-edges plus `y`-edges. -/
theorem comp_card_le {x : ρ → α} {y : ρ → β} {R : Set ρ} {c : ρ → κ} {p q : κ} (hpq : p ≠ q)
    (K : (swapGraph x y R c p q).ConnectedComponent) :
    (compClass K p).card + (compClass K q).card ≤
      ((compClass K p ×ˢ compClass K q).filter
        fun e => e.1 ∈ R ∧ e.2 ∈ R ∧ x e.1 = x e.2).card +
      ((compClass K p ×ˢ compClass K q).filter
        fun e => e.1 ∈ R ∧ e.2 ∈ R ∧ y e.1 = y e.2).card + 1 := by
  set X := (compClass K p ×ˢ compClass K q).filter fun e => e.1 ∈ R ∧ e.2 ∈ R ∧ x e.1 = x e.2
  set Y := (compClass K p ×ˢ compClass K q).filter fun e => e.1 ∈ R ∧ e.2 ∈ R ∧ y e.1 = y e.2
  have h1 := K.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have h2 : (compClass K p).card + (compClass K q).card ≤ Nat.card K := by
    rw [← card_union_of_disjoint]
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine card_le_card fun r hr => ?_
      simp only [compClass, mem_union, mem_filter, mem_univ, true_and] at hr ⊢
      rcases hr with hr | hr <;> exact hr.1
    · rw [Finset.disjoint_left]
      intro r hr hr'
      exact hpq ((mem_filter.1 hr).2.2.symm.trans (mem_filter.1 hr').2.2)
  have h3 : Nat.card K.toSimpleGraph.edgeSet ≤ (X ∪ Y).card := by
    have hinj : Function.Injective
        (fun e : K.toSimpleGraph.edgeSet => Sym2.map (Subtype.val : K → ρ) e.1) := by
      intro e f h
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective h)
    have hsub : Set.range (fun e : K.toSimpleGraph.edgeSet =>
        Sym2.map (Subtype.val : K → ρ) e.1) ⊆
        (((X ∪ Y).image fun e => s(e.1, e.2) : Finset (Sym2 ρ)) : Set (Sym2 ρ)) := by
      rintro _ ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with
      | _ r s =>
        obtain ⟨r, hr⟩ := r
        obtain ⟨s, hs⟩ := s
        have hadj : (swapGraph x y R c p q).Adj r s := he
        have hr' : (swapGraph x y R c p q).connectedComponentMk r = K := hr
        have hs' : (swapGraph x y R c p q).connectedComponentMk s = K := hs
        obtain ⟨-, hrR, hsR, hcol, hxy⟩ := hadj
        simp only [Sym2.map_mk, coe_image, Set.mem_image, mem_coe]
        rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨(r, s), ?_, rfl⟩
          simp only [X, Y, compClass, mem_union, mem_filter, mem_product, mem_univ, true_and]
          tauto
        · refine ⟨(s, r), ?_, Sym2.eq_swap⟩
          simp only [X, Y, compClass, mem_union, mem_filter, mem_product, mem_univ, true_and]
          have := hxy.imp Eq.symm Eq.symm
          tauto
    rw [← Set.ncard_range_of_injective hinj]
    refine (Set.ncard_le_ncard hsub (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact card_image_le
  have h4 := card_union_le X Y
  omega

section Bounds

variable {x : ρ → α} {y : ρ → β} {R : Set ρ} {c : ρ → κ} {p q : κ}

theorem mem_compClass {K : (swapGraph x y R c p q).ConnectedComponent} {k : κ} {r : ρ} :
    r ∈ compClass K k ↔ (swapGraph x y R c p q).connectedComponentMk r = K ∧ c r = k := by
  simp [compClass]

open Classical in
/-- Edges agreeing in `f` are determined by their second end. -/
theorem card_edges_le_right {γ : Type*} (f : ρ → γ)
    (K : (swapGraph x y R c p q).ConnectedComponent)
    (hf : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → c r = c s → f r ≠ f s) (B : Finset ρ)
    (hB : ∀ r s, r ∈ R → s ∈ R → c r = p → s ∈ compClass K q → f r = f s → s ∈ B) :
    ((compClass K p ×ˢ compClass K q).filter
      fun e => e.1 ∈ R ∧ e.2 ∈ R ∧ f e.1 = f e.2).card ≤ B.card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro e he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at he
    exact hB e.1 e.2 he.2.1 he.2.2.1 (mem_compClass.1 he.1.1).2 he.1.2 he.2.2.2
  · rintro ⟨r, s⟩ he ⟨r', s'⟩ he' h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at he he' h
    subst h
    by_contra hne
    exact hf r he.2.1 r' he'.2.1 (fun h => hne (by rw [h]))
      ((mem_compClass.1 he.1.1).2.trans (mem_compClass.1 he'.1.1).2.symm)
      (he.2.2.2.trans he'.2.2.2.symm)

open Classical in
/-- Edges agreeing in `f` are determined by their first end. -/
theorem card_edges_le_left {γ : Type*} (f : ρ → γ)
    (K : (swapGraph x y R c p q).ConnectedComponent)
    (hf : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → c r = c s → f r ≠ f s) (B : Finset ρ)
    (hB : ∀ r s, r ∈ R → s ∈ R → r ∈ compClass K p → c s = q → f r = f s → r ∈ B) :
    ((compClass K p ×ˢ compClass K q).filter
      fun e => e.1 ∈ R ∧ e.2 ∈ R ∧ f e.1 = f e.2).card ≤ B.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro e he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at he
    exact hB e.1 e.2 he.2.1 he.2.2.1 he.1.1 (mem_compClass.1 he.1.2).2 he.2.2.2
  · rintro ⟨r, s⟩ he ⟨r', s'⟩ he' h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at he he' h
    subst h
    by_contra hne
    exact hf s he.2.2.1 s' he'.2.2.1 (fun h => hne (by rw [h]))
      ((mem_compClass.1 he.1.2).2.trans (mem_compClass.1 he'.1.2).2.symm)
      (he.2.2.2.symm.trans he'.2.2.2)

theorem comp_card_diff (hpq : p ≠ q) (hc : ProperOn x y R c)
    (K : (swapGraph x y R c p q).ConnectedComponent) :
    (compClass K p).card ≤ (compClass K q).card + 1 := by
  classical
  have h := comp_card_le hpq K
  have h1 := card_edges_le_right x K (fun r hr s hs hrs h => (hc r hr s hs hrs h).1)
    (compClass K q) fun _ _ _ _ _ h _ => h
  have h2 := card_edges_le_right y K (fun r hr s hs hrs h => (hc r hr s hs hrs h).2)
    (compClass K q) fun _ _ _ _ _ h _ => h
  omega

/-- If color `p` is missing at `x r₂` and color `q` is missing at `y r₁`, then the row `r₁` of
color `p` and the row `r₂` of color `q` lie in different components. -/
theorem separate_components (hpq : p ≠ q) (hc : ProperOn x y R c) {r₁ r₂ : ρ}
    (h₁ : c r₁ = p) (h₂ : c r₂ = q)
    (hp : ∀ r ∈ R, x r = x r₂ → c r ≠ p) (hq : ∀ r ∈ R, y r = y r₁ → c r ≠ q) :
    (swapGraph x y R c p q).connectedComponentMk r₂ ≠
      (swapGraph x y R c p q).connectedComponentMk r₁ := by
  classical
  intro hK
  set K := (swapGraph x y R c p q).connectedComponentMk r₁ with hKdef
  have h := comp_card_le hpq K
  have m1 : r₁ ∈ compClass K p := mem_compClass.2 ⟨rfl, h₁⟩
  have m2 : r₂ ∈ compClass K q := mem_compClass.2 ⟨hK, h₂⟩
  have e1 := card_edges_le_right x K (fun r hr s hs hrs h => (hc r hr s hs hrs h).1)
    ((compClass K q).erase r₂) fun r s hr _ hcr hs hrs => mem_erase.2
      ⟨fun h => hp r hr (h ▸ hrs) hcr, hs⟩
  have e2 := card_edges_le_left y K (fun r hr s hs hrs h => (hc r hr s hs hrs h).2)
    ((compClass K p).erase r₁) fun r s _ hs hr hcs hrs => mem_erase.2
      ⟨fun h => hq s hs (h ▸ hrs.symm) hcs, hr⟩
  rw [card_erase_of_mem m2] at e1
  rw [card_erase_of_mem m1] at e2
  have := card_pos.2 ⟨_, m1⟩
  have := card_pos.2 ⟨_, m2⟩
  omega

end Bounds

/-- A new row sees a free color at each end. -/
theorem exists_free_color {γ : Type*} {a : ℕ} (f : ρ → γ)
    (hf : ∀ r, Nat.card {s // f s = f r} ≤ a) (R : Finset ρ) (r : ρ) (hr : r ∉ R)
    (c : ρ → Fin a) : ∃ p, ∀ s ∈ R, f s = f r → c s ≠ p := by
  classical
  by_contra hno
  push Not at hno
  choose g hg using hno
  have hinj : Set.InjOn g (univ : Finset (Fin a)) := fun p _ q _ h => by
    rw [← (hg p).2.2, h, (hg q).2.2]
  have h1 : (insert r (univ.image g)).card ≤ a := by
    refine le_trans ?_ (hf r)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card fun s hs => ?_
    rcases mem_insert.1 hs with rfl | hs
    · simp
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hs
      simpa using (hg p).2.1
  rw [card_insert_of_notMem (fun h => by
    obtain ⟨p, -, hp⟩ := mem_image.1 h
    exact hr (by rw [← hp]; exact (hg p).1)), card_image_of_injOn hinj] at h1
  simp at h1

/-- **König's bound.**  If every fiber of `x` and of `y` has at most `a` rows then the rows have a
proper coloring with `a` colors. -/
theorem exists_proper {a : ℕ} (ha : 1 ≤ a) (x : ρ → α) (y : ρ → β)
    (hx : ∀ r, Nat.card {s // x s = x r} ≤ a) (hy : ∀ r, Nat.card {s // y s = y r} ≤ a) :
    ∃ c : ρ → Fin a, ProperOn x y Set.univ c := by
  classical
  suffices h : ∀ R : Finset ρ, ∃ c : ρ → Fin a, ProperOn x y R c by
    obtain ⟨c, hc⟩ := h univ
    exact ⟨c, by simpa using hc⟩
  -- coloring the new row with a color free at both ends
  have extend : ∀ (R : Finset ρ) (r : ρ), r ∉ R → ∀ (c : ρ → Fin a) (p : Fin a),
      ProperOn x y R c → (∀ s ∈ R, x s = x r → c s ≠ p) → (∀ s ∈ R, y s = y r → c s ≠ p) →
      ∃ c : ρ → Fin a, ProperOn x y (insert r R : Finset ρ) c := by
    intro R r hr c p hc h1 h2
    refine ⟨Function.update c r p, ?_⟩
    have key : ∀ s ∈ R, Function.update c r p s = c s := fun s hs =>
      Function.update_of_ne (fun h : s = r => hr (h ▸ hs)) _ _
    intro s hs u hu hsu h
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hs hu
    rcases hs with rfl | hs <;> rcases hu with rfl | hu
    · exact absurd rfl hsu
    · rw [Function.update_self, key u hu] at h
      exact ⟨fun e => h1 u hu e.symm h.symm, fun e => h2 u hu e.symm h.symm⟩
    · rw [Function.update_self, key s hs] at h
      exact ⟨fun e => h1 s hs e h, fun e => h2 s hs e h⟩
    · rw [key s hs, key u hu] at h
      exact hc s hs u hu hsu h
  intro R
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, ha⟩, fun r hr => by simp at hr⟩
  | insert r R hr ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨p, hp⟩ := exists_free_color x hx R r hr c
    obtain ⟨q, hq⟩ := exists_free_color y hy R r hr c
    by_cases h1 : ∀ s ∈ R, y s = y r → c s ≠ p
    · exact extend R r hr c p hc hp h1
    push Not at h1
    obtain ⟨r₁, hr₁, hy₁, hc₁⟩ := h1
    have hpq : p ≠ q := fun h => hq r₁ hr₁ hy₁ (h ▸ hc₁)
    set K := (swapGraph x y (R : Set ρ) c p q).connectedComponentMk r₁ with hK
    refine extend R r hr (swapColor K) p (hc.swapColor K) (fun s hs hxs h => ?_)
      fun s hs hys h => ?_
    · by_cases hsK : (swapGraph x y (R : Set ρ) c p q).connectedComponentMk s = K
      · rw [swapColor_of_mem hsK] at h
        have hsq : c s = q := by
          have := congrArg (Equiv.swap p q) h
          rwa [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
        exact separate_components hpq hc hc₁ hsq
          (fun u hu hxu => hp u hu (hxu.trans hxs))
          (fun u hu hyu => hq u hu (hyu.trans hy₁)) hsK
      · exact hp s hs hxs (swapColor_of_not_mem hsK ▸ h)
    · by_cases hsK : (swapGraph x y (R : Set ρ) c p q).connectedComponentMk s = K
      · rw [swapColor_of_mem hsK] at h
        have hsq : c s = q := by
          have := congrArg (Equiv.swap p q) h
          rwa [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
        exact hq s hs hys hsq
      · rw [swapColor_of_not_mem hsK] at h
        by_cases hs1 : s = r₁
        · exact hsK (by rw [hs1])
        · exact (hc s hs r₁ hr₁ hs1 (h.trans hc₁.symm)).2 (hys.trans hy₁.symm)

/-- A proper coloring can be chosen with class sizes differing by at most one. -/
theorem exists_balanced {a : ℕ} (x : ρ → α) (y : ρ → β)
    (h : ∃ c : ρ → Fin a, ProperOn x y Set.univ c) :
    ∃ c : ρ → Fin a, ProperOn x y Set.univ c ∧
      ∀ p q, Nat.card {r // c r = p} ≤ Nat.card {r // c r = q} + 1 := by
  classical
  let sq : (ρ → Fin a) → ℕ := fun c => ∑ k, (Nat.card {r // c r = k}) ^ 2
  obtain ⟨c, hc, hmin⟩ := exists_min_image (univ.filter fun c : ρ → Fin a =>
    ProperOn x y Set.univ c) sq (by obtain ⟨c, hc⟩ := h; exact ⟨c, by simpa using hc⟩)
  simp only [mem_filter, mem_univ, true_and] at hc hmin
  refine ⟨c, hc, fun p q => ?_⟩
  by_contra hlt
  have hpq : p ≠ q := by rintro rfl; omega
  have : Fintype (swapGraph x y Set.univ c p q).ConnectedComponent := Fintype.ofFinite _
  have cls : ∀ k, Nat.card {r // c r = k} =
      ∑ K : (swapGraph x y Set.univ c p q).ConnectedComponent, (compClass K k).card := by
    intro k
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (f := (swapGraph x y Set.univ c p q).connectedComponentMk)
        (t := univ) (by simp)]
    refine sum_congr rfl fun K _ => congrArg card ?_
    ext r; simp [compClass, and_comm]
  obtain ⟨K, hK⟩ : ∃ K : (swapGraph x y Set.univ c p q).ConnectedComponent,
      (compClass K q).card < (compClass K p).card := by
    by_contra hno
    push Not at hno
    have := sum_le_sum fun K (_ : K ∈ univ) => hno K
    rw [← cls, ← cls] at this
    omega
  have hK1 := comp_card_diff hpq hc K
  have new : ∀ k, Nat.card {r // swapColor K r = k} + (compClass K k).card =
      Nat.card {r // c r = k} + (compClass K (Equiv.swap p q k)).card := by
    intro k
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have e1 := card_filter_add_card_filter_not (s := univ.filter fun r => swapColor K r = k)
      (fun r => (swapGraph x y Set.univ c p q).connectedComponentMk r = K)
    have e2 := card_filter_add_card_filter_not (s := univ.filter fun r => c r = k)
      (fun r => (swapGraph x y Set.univ c p q).connectedComponentMk r = K)
    have e3 : ((univ.filter fun r => swapColor K r = k).filter fun r =>
        (swapGraph x y Set.univ c p q).connectedComponentMk r = K) =
        compClass K (Equiv.swap p q k) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_compClass]
      constructor
      · rintro ⟨h1, h2⟩
        rw [swapColor_of_mem h2] at h1
        exact ⟨h2, by rw [← h1, Equiv.swap_apply_self]⟩
      · rintro ⟨h1, h2⟩
        rw [swapColor_of_mem h1]
        exact ⟨by rw [h2, Equiv.swap_apply_self], h1⟩
    have e4 : ((univ.filter fun r => swapColor K r = k).filter fun r =>
        ¬(swapGraph x y Set.univ c p q).connectedComponentMk r = K) =
        (univ.filter fun r => c r = k).filter fun r =>
        ¬(swapGraph x y Set.univ c p q).connectedComponentMk r = K := by
      ext r
      simp only [mem_filter, mem_univ, true_and]
      refine and_congr_left fun h => ?_
      rw [swapColor_of_not_mem h]
    have e5 : ((univ.filter fun r => c r = k).filter fun r =>
        (swapGraph x y Set.univ c p q).connectedComponentMk r = K) =
        compClass K k := by
      ext r; simp [mem_compClass, and_comm]
    rw [e3, e4] at e1
    rw [e5] at e2
    omega
  have hle := hmin _ (hc.swapColor K)
  have np := new p
  have nq := new q
  rw [Equiv.swap_apply_left] at np
  rw [Equiv.swap_apply_right] at nq
  have hsplit : ∀ g : Fin a → ℕ, ∑ k, g k = g p + g q + ∑ k ∈ (univ.erase p).erase q, g k := by
    intro g
    rw [← add_sum_erase univ g (mem_univ p),
      ← add_sum_erase _ g (mem_erase.2 ⟨hpq.symm, mem_univ q⟩), add_assoc]
  have hrest : ∑ k ∈ (univ.erase p).erase q, (Nat.card {r // swapColor K r = k}) ^ 2 =
      ∑ k ∈ (univ.erase p).erase q, (Nat.card {r // c r = k}) ^ 2 := by
    refine sum_congr rfl fun k hk => ?_
    have h1 : k ≠ q := (mem_erase.1 hk).1
    have h2 : k ≠ p := (mem_erase.1 (mem_erase.1 hk).2).1
    have := new k
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1] at this
    rw [Nat.add_right_cancel this]
  simp only [sq] at hle
  rw [hsplit, hsplit fun k => (Nat.card {r // swapColor K r = k}) ^ 2, hrest] at hle
  generalize Nat.card {r // swapColor K r = p} = P' at *
  generalize Nat.card {r // swapColor K r = q} = Q' at *
  generalize Nat.card {r // c r = p} = P at *
  generalize Nat.card {r // c r = q} = Q at *
  obtain rfl : P = P' + 1 := by omega
  obtain rfl : Q' = Q + 1 := by omega
  nlinarith

/-- The balanced extension: two equitable columns whose alphabet sizes multiply with `a` to at
least `N` have a common equitable extension with `a` symbols. -/
theorem exists_equitable_extension {N a m₁ m₂ : ℕ} (ha : 1 ≤ a) {c₁ : Fin N → Fin m₁}
    {c₂ : Fin N → Fin m₂} (h₁ : EquitableColumn c₁) (h₂ : EquitableColumn c₂)
    (hN₁ : N ≤ m₁ * a) (hN₂ : N ≤ m₂ * a) :
    ∃ c : Fin N → Fin a, EquitableColumn c ∧ (Function.Injective fun r => (c₁ r, c r)) ∧
      Function.Injective fun r => (c₂ r, c r) := by
  classical
  have e : ∀ {m : ℕ} (c : Fin N → Fin m) (k : Fin m), Nat.card {r // c r = k} = fiberCard c k := by
    intro m c k
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, fiberCard]
  obtain ⟨c, hc, hb⟩ := exists_balanced c₁ c₂ (exists_proper ha c₁ c₂
    (fun r => by rw [e]; exact h₁.fiberCard_le hN₁ _)
    (fun r => by rw [e]; exact h₂.fiberCard_le hN₂ _))
  refine ⟨c, fun p q => ?_, fun r s hrs => ?_, fun r s hrs => ?_⟩
  · rw [← e, ← e]; exact hb p q
  · by_contra hne
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hrs
    exact (hc r trivial s trivial hne h2).1 h1
  · by_contra hne
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hrs
    exact (hc r trivial s trivial hne h2).2 h1

end RamaniPortCost
