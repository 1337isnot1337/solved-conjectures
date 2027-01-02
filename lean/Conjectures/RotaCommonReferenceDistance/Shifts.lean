import Conjectures.RotaCommonReferenceDistance.PermLLL
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.ZMod.Basic

/-!
# Row shifts of a cyclic Latin square without directed cycles in a column

Cells are pairs `(i, x)` of a row `i` and a label `x : ZMod n`.  With row shifts `σ` the cell
`(i, x)` lies in column `x + σ i`.  `exists_shifts` finds injective shifts for which no column
contains a directed cycle of a given sparse digraph on special cells, and which avoid a sparse set
of forbidden values.
-/

open Finset

namespace RotaCommonReferenceDistance

section Cycles

variable {β : Type*} [DecidableEq β]

/-- `T` is the vertex set of a directed cycle: a map `f` follows arcs inside `T`, and every orbit
of `f` runs through `T` in `T.card` steps. -/
def IsCycleSet (arc : β → β → Prop) (T : Finset β) : Prop :=
  ∃ f : β → β, (∀ c ∈ T, f c ∈ T ∧ arc c (f c)) ∧
    ∀ c ∈ T, T = (range T.card).image fun j => f^[j] c

lemma exists_isCycleSet (arc : β → β → Prop) (S : Finset β) (hS : S.Nonempty)
    (h : ∀ c ∈ S, ∃ c' ∈ S, arc c c') : ∃ T ⊆ S, T.Nonempty ∧ IsCycleSet arc T := by
  choose! f hf using h
  obtain ⟨x, hx⟩ := hS
  have hmem : ∀ j, ∀ y ∈ S, f^[j] y ∈ S := by
    intro j
    induction j with
    | zero => intro y hy; exact hy
    | succ j ih => intro y hy; rw [Function.iterate_succ_apply]; exact ih _ (hf y hy).1
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ f^[i] x = f^[j] x := by
    by_contra hh
    push Not at hh
    have hinj : Set.InjOn (fun j => f^[j] x) (range (S.card + 1) : Finset ℕ) := by
      intro a _ b _ hab
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h1
      · exact hh a b h1 hab
      · exact hh b a h1 hab.symm
    have h1 := card_le_card_of_injOn (fun j => f^[j] x) (fun j _ => hmem j x hx) hinj
    simp at h1
  obtain ⟨y, hy⟩ : ∃ y, y = f^[i] x := ⟨_, rfl⟩
  have hyS : y ∈ S := hy ▸ hmem i x hx
  have hper : y ∈ Function.periodicPts f := by
    refine Function.mk_mem_periodicPts (n := j - i) (by omega) ?_
    change f^[j - i] y = y
    rw [hy, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, he]
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have orbit : ∀ l, (range (Function.minimalPeriod f y)).image (fun j => f^[j] (f^[l] y)) =
      (range (Function.minimalPeriod f y)).image (fun j => f^[j] y) := by
    intro l
    have hl := Function.minimalPeriod_apply_iterate hper l
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j, _, rfl⟩ := mem_image.1 hz
      refine mem_image.2 ⟨(j + l) % Function.minimalPeriod f y,
        mem_range.2 (Nat.mod_lt _ hp), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_add_apply]
    · rw [card_image_of_injOn, card_image_of_injOn]
      · intro a ha b hb hab
        rw [← hl] at ha hb
        exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab
      · intro a ha b hb hab
        exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab
  have hcard : ((range (Function.minimalPeriod f y)).image (fun j => f^[j] y)).card =
      Function.minimalPeriod f y := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab
  refine ⟨(range (Function.minimalPeriod f y)).image (fun j => f^[j] y), ?_, ?_, f, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.1 hz
    exact hmem j y hyS
  · exact ⟨y, mem_image.2 ⟨0, by simpa using hp, rfl⟩⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.1 hz
    refine ⟨?_, (hf _ (hmem j y hyS)).2⟩
    rw [← orbit 1]
    exact mem_image.2 ⟨j, by assumption, by
      rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply' f]⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.1 hz
    rw [hcard]
    exact (orbit j).symm

/-- The vertex sets of walks with `k` steps from `c`. -/
def walks (out : β → Finset β) : ℕ → β → Finset (Finset β)
  | 0, c => {{c}}
  | k + 1, c => (out c).biUnion fun c' => (walks out k c').image (insert c)

lemma card_walks_le {out : β → Finset β} {D : ℕ} (h : ∀ c, (out c).card ≤ D) (k : ℕ) :
    ∀ c, (walks out k c).card ≤ D ^ k := by
  induction k with
  | zero => intro c; simp [walks]
  | succ k ih =>
    intro c
    calc (walks out (k + 1) c).card ≤ (out c).card * D ^ k :=
          card_biUnion_le_card_mul _ _ _ fun c' _ => card_image_le.trans (ih c')
      _ ≤ D * D ^ k := by gcongr; exact h c
      _ = D ^ (k + 1) := by ring

lemma image_iterate_mem_walks {out : β → Finset β} {f : β → β} (k : ℕ) :
    ∀ c, (∀ j < k, f^[j + 1] c ∈ out (f^[j] c)) →
      ((range (k + 1)).image fun j => f^[j] c) ∈ walks out k c := by
  induction k with
  | zero => intro c _; simp [walks]
  | succ k ih =>
    intro c h
    refine mem_biUnion.2 ⟨f c, h 0 (by omega), mem_image.2 ⟨_, ih (f c) fun j hj => ?_, ?_⟩⟩
    · have := h (j + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using this
    · ext z
      simp only [mem_insert, mem_image, mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨j + 1, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases j with _ | j
        · exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, rfl⟩

end Cycles

lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

section Shifts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

omit [Fintype ι] [NeZero n] in
/-- The total weight of the directed cycles through a row, at most `m D ^ k` of them having
`k + 1` cells. -/
lemma sum_cycles_row_le (sp : Finset (ι × ZMod n)) (arc : ι × ZMod n → ι × ZMod n → Prop)
    [DecidableRel arc] (𝒞 : Finset (Finset (ι × ZMod n)))
    (h𝒞 : ∀ T ∈ 𝒞, T ⊆ sp ∧ IsCycleSet arc T) {m D : ℕ}
    (harc : ∀ c c', arc c c' → c'∈ sp ∧ c.1 ≠ c'.1)
    (hm : ∀ i, (sp.filter fun c => c.1 = i).card ≤ m) (hD : ∀ c, (sp.filter (arc c)).card ≤ D)
    {w : ℝ} (hw : 0 ≤ w) (hw1 : D * w < 1) (i : ι) :
    ∑ T ∈ 𝒞 with i ∈ T.image Prod.fst, w ^ T.card ≤ m * (w * (D * w / (1 - D * w))) := by
  classical
  have hsub : (𝒞.filter fun T => i ∈ T.image Prod.fst) ⊆
      (sp.filter fun c => c.1 = i).biUnion fun c => (Ico 1 (sp.card + 1)).biUnion fun k =>
        (walks (fun c => sp.filter (arc c)) k c).filter fun T => T.card = k + 1 := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
    obtain ⟨c, hc, hci⟩ := mem_image.1 hT2
    obtain ⟨hTsp, f, hf1, hf2⟩ := h𝒞 T hT1
    have h2 : 1 < T.card := one_lt_card.2 ⟨c, hc, f c, (hf1 c hc).1, fun h =>
      (harc _ _ (hf1 c hc).2).2 (by rw [← h])⟩
    have h3 := card_le_card hTsp
    have hit : ∀ j, f^[j] c ∈ T := by
      intro j
      induction j with
      | zero => exact hc
      | succ j ih => rw [Function.iterate_succ_apply']; exact (hf1 _ ih).1
    refine mem_biUnion.2 ⟨c, mem_filter.2 ⟨hTsp hc, hci⟩, mem_biUnion.2 ⟨T.card - 1,
      mem_Ico.2 (by omega), mem_filter.2 ⟨?_, by omega⟩⟩⟩
    have := image_iterate_mem_walks (out := fun c => sp.filter (arc c)) (f := f) (T.card - 1) c
      (fun j _ => by
        rw [Function.iterate_succ_apply']
        exact mem_filter.2 ⟨hTsp (hf1 _ (hit j)).1, (hf1 _ (hit j)).2⟩)
    rw [Nat.sub_add_cancel h2.le] at this
    rwa [← hf2 c hc] at this
  refine (sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => by positivity).trans ?_
  refine (sum_biUnion_le_sum _ _ _ fun T => by positivity).trans ?_
  have hc : ∀ c ∈ sp.filter (fun c => c.1 = i), ∑ T ∈ (Ico 1 (sp.card + 1)).biUnion (fun k =>
      (walks (fun c => sp.filter (arc c)) k c).filter fun T => T.card = k + 1), w ^ T.card ≤
        w * (D * w / (1 - D * w)) := by
    intro c _
    refine (sum_biUnion_le_sum _ _ _ fun T => by positivity).trans ?_
    calc _ ≤ ∑ k ∈ Ico 1 (sp.card + 1), w * (D * w) ^ k := by
          refine sum_le_sum fun k _ => ?_
          rw [sum_congr rfl (g := fun _ => w ^ (k + 1)) fun T hT => by rw [(mem_filter.1 hT).2],
            sum_const, nsmul_eq_mul]
          have h1 : (((walks (fun c => sp.filter (arc c)) k c).filter
              fun T => T.card = k + 1).card : ℝ) ≤ (D : ℝ) ^ k := by
            exact_mod_cast (card_filter_le _ _).trans (card_walks_le hD k c)
          calc _ ≤ (D : ℝ) ^ k * w ^ (k + 1) := by gcongr
            _ = _ := by rw [mul_pow]; ring
      _ = w * ∑ k ∈ Ico 1 (sp.card + 1), (D * w) ^ k := by rw [mul_sum]
      _ ≤ w * ((D * w) ^ 1 / (1 - D * w)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by positivity) hw1
      _ = _ := by rw [pow_one]
  refine (sum_le_sum hc).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h0 : 0 ≤ w * (D * w / (1 - D * w)) := by
    have : 0 < 1 - D * w := by linarith
    positivity
  gcongr
  exact hm i

/-- **Shifts without directed cycles in a column.**  `K` is the set of available shifts.  Every row
has at most `m` special cells, every cell has at most `D` arcs, and every row and every value has
at most `U` forbidden pairs. -/
theorem exists_shifts (K : Finset (ZMod n)) (hK : K.card = Fintype.card ι)
    (sp : Finset (ι × ZMod n)) (arc : ι × ZMod n → ι × ZMod n → Prop)
    (forb : Finset (ι × ZMod n)) {m D U : ℕ}
    (harc : ∀ c c', arc c c' → c' ∈ sp ∧ c.1 ≠ c'.1)
    (hm : ∀ i, {c ∈ (sp : Set (ι × ZMod n)) | c.1 = i}.ncard ≤ m)
    (hD : ∀ c, {c' | arc c c'}.ncard ≤ D)
    (hUr : ∀ i, (forb.filter fun p => p.1 = i).card ≤ U)
    (hUc : ∀ d, (forb.filter fun p => p.2 = d).card ≤ U)
    (h4 : D * (4 / (Fintype.card ι : ℝ)) < 1)
    (hQ : U * (4 / (Fintype.card ι : ℝ)) + n * (m * (4 / (Fintype.card ι : ℝ) *
      (D * (4 / (Fintype.card ι : ℝ)) / (1 - D * (4 / (Fintype.card ι : ℝ)))))) ≤ 1 / 16) :
    ∃ σ : ι → ZMod n, Function.Injective σ ∧ (∀ i, σ i ∈ K) ∧ (∀ i, (i, σ i) ∉ forb) ∧
      ∀ a, ∀ S ⊆ sp, S.Nonempty → (∀ c ∈ S, c.2 + σ c.1 = a) → ∃ c ∈ S, ∀ c' ∈ S, ¬ arc c c' := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 4 / (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hNn : Fintype.card ι ≤ n := by
    rw [← hK]; simpa [ZMod.card] using card_le_univ K
  have hm' : ∀ i, (sp.filter fun c => c.1 = i).card ≤ m := by
    intro i
    rw [← Set.ncard_coe_finset]
    convert hm i using 2
    ext; simp
  have hD' : ∀ c, (sp.filter (arc c)).card ≤ D := by
    intro c
    rw [← Set.ncard_coe_finset]
    convert hD c using 2
    ext c'
    simpa using fun h => (harc c c' h).1
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞 : Finset (Finset (ι × ZMod n)), ∀ T, T ∈ 𝒞 ↔ T ⊆ sp ∧ T.Nonempty ∧
      IsCycleSet arc T ∧ Set.InjOn Prod.fst (T : Set (ι × ZMod n)) :=
    ⟨sp.powerset.filter fun T => T.Nonempty ∧ IsCycleSet arc T ∧
      Set.InjOn Prod.fst (T : Set (ι × ZMod n)), fun T => by simp⟩
  let ev : Finset (ι × ZMod n) × ZMod n → Finset (ι × ZMod n) := fun e =>
    e.1.image fun c => (c.1, e.2 - c.2)
  let g : ι × ZMod n → Finset (ι × ZMod n) × ZMod n := fun p => ({(p.1, 0)}, p.2)
  have hg : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [g, Prod.mk.injEq, singleton_inj] at h
    ext <;> simp [h]
  have hcard : ∀ e, (ev e).card = e.1.card := by
    intro e
    refine card_image_of_injective _ fun c c' h => ?_
    simp only [Prod.mk.injEq, sub_right_inj] at h
    exact Prod.ext h.1 h.2
  have hfst : ∀ e, (ev e).image Prod.fst = e.1.image Prod.fst := by
    intro e; rw [image_image]; rfl
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = m * (w * (D * w / (1 - D * w))) := ⟨_, rfl⟩
  rw [← hw] at h4 hQ
  rw [← hR] at hQ
  have hrow : ∀ i, ∑ T ∈ 𝒞 with i ∈ T.image Prod.fst, w ^ T.card ≤ R := fun i =>
    hR ▸ sum_cycles_row_le sp arc 𝒞 (fun T hT => by
      obtain ⟨h1, _, h2, _⟩ := (h𝒞 T).1 hT
      exact ⟨h1, h2⟩) harc hm' hD' hw0 h4 i
  have hsplit : ∀ (q : Finset (ι × ZMod n) × ZMod n → Prop) [DecidablePred q],
      ∑ e ∈ (𝒞 ×ˢ univ) ∪ forb.image g with q e, w ^ (ev e).card ≤
        ∑ e ∈ 𝒞 ×ˢ univ with q e, w ^ e.1.card + ∑ p ∈ forb with q (g p), w := by
    intro q _
    rw [filter_union]
    have h1 := sum_union_inter (s₁ := (𝒞 ×ˢ (univ : Finset (ZMod n))).filter q)
      (s₂ := (forb.image g).filter q) (f := fun e => w ^ (ev e).card)
    have h2 : 0 ≤ ∑ e ∈ (𝒞 ×ˢ (univ : Finset (ZMod n))).filter q ∩ (forb.image g).filter q,
      w ^ (ev e).card := sum_nonneg fun e _ => by positivity
    have h3 : ∑ e ∈ (forb.image g).filter q, w ^ (ev e).card = ∑ p ∈ forb with q (g p), w := by
      rw [filter_image, sum_image hg.injOn]
      refine sum_congr rfl fun p _ => ?_
      rw [hcard]; simp [g]
    have h4 : ∑ e ∈ (𝒞 ×ˢ (univ : Finset (ZMod n))).filter q, w ^ (ev e).card =
        ∑ e ∈ 𝒞 ×ˢ univ with q e, w ^ e.1.card := sum_congr rfl fun e _ => by rw [hcard]
    linarith
  have hQ' : (n : ℝ) * R + U * w ≤ 1 / 16 := by linarith
  have hrowE : ∀ i, ∑ e ∈ (𝒞 ×ˢ univ) ∪ forb.image g with i ∈ (ev e).image Prod.fst,
      w ^ (ev e).card ≤ 1 / 16 := by
    intro i
    refine (hsplit (fun e => i ∈ (ev e).image Prod.fst)).trans (le_trans (b := (n : ℝ) * R + U * w)
      (add_le_add ?_ ?_) hQ')
    · have : ∑ e ∈ 𝒞 ×ˢ (univ : Finset (ZMod n)) with i ∈ (ev e).image Prod.fst, w ^ e.1.card =
          ∑ a : ZMod n, ∑ T ∈ 𝒞 with i ∈ T.image Prod.fst, w ^ T.card := by
        rw [sum_filter, sum_product_right]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun T _ => ?_
        simp only [hfst]
      rw [this]
      refine (sum_le_sum fun a _ => hrow i).trans ?_
      simp [ZMod.card]
    · rw [sum_const, nsmul_eq_mul]
      gcongr
      refine le_trans (card_le_card ?_) (hUr i)
      intro p hp
      simpa [ev, g, eq_comm] using hp
  have hcolE : ∀ z, ∑ e ∈ (𝒞 ×ˢ univ) ∪ forb.image g with z ∈ (ev e).image Prod.snd,
      w ^ (ev e).card ≤ 1 / 16 := by
    intro z
    refine (hsplit (fun e => z ∈ (ev e).image Prod.snd)).trans (le_trans (b := (n : ℝ) * R + U * w)
      (add_le_add ?_ ?_) hQ')
    · have h1 : ∑ e ∈ 𝒞 ×ˢ (univ : Finset (ZMod n)) with z ∈ (ev e).image Prod.snd, w ^ e.1.card ≤
          ∑ T ∈ 𝒞, ∑ i : ι, if i ∈ T.image Prod.fst then w ^ T.card else 0 := by
        rw [sum_filter, sum_product]
        refine sum_le_sum fun T hT => ?_
        obtain ⟨_, _, _, hinj⟩ := (h𝒞 T).1 hT
        rw [← sum_filter, ← sum_filter]
        change ∑ a with z ∈ (ev (T, a)).image Prod.snd, w ^ T.card ≤ _
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        gcongr ?_ * _
        have h2 : (univ.filter fun i => i ∈ T.image Prod.fst).card = T.card := by
          rw [show (univ.filter fun i => i ∈ T.image Prod.fst) = T.image Prod.fst by ext; simp,
            card_image_of_injOn hinj]
        rw [h2]
        have h3 : (univ.filter fun a => z ∈ (ev (T, a)).image Prod.snd).card ≤ T.card := by
          refine (card_le_card (t := T.image fun c => z + c.2) ?_).trans card_image_le
          intro a ha
          simp only [ev, mem_filter, mem_image, mem_univ, true_and] at ha
          obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := ha
          exact mem_image.2 ⟨c, hc, by rw [← h]; simp⟩
        exact_mod_cast h3
      refine h1.trans ?_
      rw [sum_comm]
      have h2 : ∀ i ∈ (univ : Finset ι),
          ∑ T ∈ 𝒞, (if i ∈ T.image Prod.fst then w ^ T.card else 0) ≤ R := by
        intro i _; rw [← sum_filter]; exact hrow i
      refine (sum_le_sum h2).trans ?_
      rw [sum_const, nsmul_eq_mul, card_univ]
      have hR0 : 0 ≤ R := by
        have : 0 < 1 - D * w := by linarith
        rw [hR]; positivity
      gcongr
    · rw [sum_const, nsmul_eq_mul]
      gcongr
      refine le_trans (card_le_card ?_) (hUc z)
      intro p hp
      simpa [ev, g, eq_comm] using hp
  obtain ⟨σ, hσ⟩ := exists_bijection_avoiding (κ := {d // d ∈ K}) (v := Subtype.val)
    Subtype.val_injective (by rw [Fintype.card_coe, hK]) ((𝒞 ×ˢ univ) ∪ forb.image g) ev
    (by
      intro e he
      rcases mem_union.1 he with h | h
      · exact ((h𝒞 _).1 (mem_product.1 h).1).2.1.image _
      · obtain ⟨p, _, rfl⟩ := mem_image.1 h
        simp [ev, g])
    (hw ▸ hrowE) (hw ▸ hcolE)
  refine ⟨fun i => (σ i).1, fun i j h => σ.injective (Subtype.ext h), fun i => (σ i).2, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, hp, hne⟩ := hσ (g (i, (σ i).1)) (mem_union_right _ (mem_image_of_mem _ hi))
    simp only [ev, g, image_singleton, sub_zero, mem_singleton] at hp
    subst hp
    exact hne rfl
  · intro a S hS hne hcol
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hTS, hT0, hT⟩ := exists_isCycleSet arc S hne hcon
    have hTC : T ∈ 𝒞 := (h𝒞 T).2 ⟨hTS.trans hS, hT0, hT, by
      intro c hc c' hc' h
      have h1 := hcol c (hTS hc)
      have h2 := hcol c' (hTS hc')
      rw [← h2, h] at h1
      exact Prod.ext h (add_right_cancel h1)⟩
    obtain ⟨p, hp, hne'⟩ := hσ (T, a) (mem_union_left _ (mem_product.2 ⟨hTC, mem_univ _⟩))
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
    apply hne'
    have := hcol c (hTS hc)
    dsimp only at this ⊢
    rw [← this]; ring

end Shifts

end RotaCommonReferenceDistance
