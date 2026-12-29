import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# A finite metric with distances two, three and four and no terminal set

The written proof closes a finite list of small configurations under a finite extension theorem for
partial automorphisms. That theorem is not needed. We first write down an explicit partial
colouring `base` in which every prescribed colouring of a complete set with at most seventeen points
is realized by a further point. A second explicit finite structure `lift` over it destroys all
complete sets that are not good, and keeps the additional points of the admissible ones.
-/

namespace WeltonKhudairiTuiteTerminalSet

open Finset

/-- A symmetric partial colouring of the pairs by the distances `2,3,4`. The value `0` means that
the pair has no colour. -/
structure IsColouring {B : Type*} (c : B → B → ℕ) : Prop where
  self : ∀ x, c x x = 0
  symm : ∀ x y, c x y = c y x
  vals : ∀ x y, c x y = 0 ∨ c x y = 2 ∨ c x y = 3 ∨ c x y = 4

section Small

variable {B : Type*} (c : B → B → ℕ)

/-- Every pair of distinct points has a colour. -/
def Complete (S : Finset B) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ 0

/-- General position for the distances `2,3,4`: no triangle with sides `2,2,4`. -/
def Flat (S : Finset B) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (c x y = 2 ∧ c y z = 2 ∧ c x z = 4)

/-- The red neighbours of `x` in `S`. -/
def red (S : Finset B) (x : B) : Finset B := S.filter fun y => c x y = 2

/-- Admissible sets. The third condition, that every nonempty subset with `k` points has at most
`k - 1` red pairs, says that the red graph is a forest. -/
structure Admissible (S : Finset B) : Prop where
  card : #S ≤ 17
  flat : Flat c S
  forest : ∀ T ⊆ S, T.Nonempty → ∑ x ∈ T, #(red c T x) + 2 ≤ 2 * #T
  small : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, c x y ≠ 4) → #T ≤ 8

/-- Every subset in general position is admissible. -/
def Good (S : Finset B) : Prop := ∀ T ⊆ S, Flat c T → Admissible c T

variable {c}

lemma Flat.mono {S T : Finset B} (h : Flat c S) (hT : T ⊆ S) : Flat c T :=
  fun x hx y hy z hz => h x (hT hx) y (hT hy) z (hT hz)

lemma Admissible.mono {S T : Finset B} (h : Admissible c S) (hT : T ⊆ S) : Admissible c T :=
  ⟨(card_le_card hT).trans h.card, h.flat.mono hT, fun U hU => h.forest U (hU.trans hT),
    fun U hU => h.small U (hU.trans hT)⟩

lemma Good.mono {S T : Finset B} (h : Good c S) (hT : T ⊆ S) : Good c T :=
  fun U hU => h U (hU.trans hT)

lemma good_of_card_le_one (hc : IsColouring c) {S : Finset B} (h : #S ≤ 1) : Good c S := by
  intro T hT hf
  have hT1 : #T ≤ 1 := (card_le_card hT).trans h
  refine ⟨by omega, hf, fun U hU hn => ?_, fun U hU _ => ?_⟩
  · have hU1 : #U ≤ 1 := (card_le_card hU).trans hT1
    have : ∑ x ∈ U, #(red c U x) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [card_eq_zero, red, filter_eq_empty_iff]
      intro y hy
      rw [card_le_one.mp hU1 y hy x hx, hc.self]; omega
    have := hn.card_pos
    omega
  · have := (card_le_card hU).trans hT1
    omega

variable [DecidableEq B]

/-- Adding a point of red degree at most one keeps the forest condition. -/
lemma forest_insert (hc : IsColouring c) {S U : Finset B} {z : B}
    (hS : ∀ T ⊆ S, T.Nonempty → ∑ x ∈ T, #(red c T x) + 2 ≤ 2 * #T)
    (hU : U ⊆ insert z S) (hz : z ∈ U) (hdeg : #(red c U z) ≤ 1) :
    ∑ x ∈ U, #(red c U x) + 2 ≤ 2 * #U := by
  have hsub : U.erase z ⊆ S := fun x hx => by
    have := hU (mem_of_mem_erase hx)
    exact (mem_insert.mp this).resolve_left (ne_of_mem_erase hx)
  have hz2 : c z z ≠ 2 := by rw [hc.self]; omega
  have hrz : red c U z = red c (U.erase z) z := by
    ext y; simp only [red, mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => hz2 (h ▸ h2), h1⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.2, h2⟩
  have hrx : ∀ x ∈ U.erase z, #(red c U x) = #(red c (U.erase z) x) + if c x z = 2 then 1 else 0 := by
    intro x _
    rw [red, ← insert_erase hz, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), erase_insert (by simp)]; rfl
    · rw [erase_insert (by simp)]; rfl
  have hsum : ∑ x ∈ U, #(red c U x) = ∑ x ∈ U.erase z, #(red c (U.erase z) x) + 2 * #(red c U z) := by
    rw [← add_sum_erase U _ hz, sum_congr rfl hrx, sum_add_distrib]
    have : ∑ x ∈ U.erase z, (if c x z = 2 then 1 else 0) = #(red c U z) := by
      rw [hrz, red, card_filter]
      exact sum_congr rfl fun x _ => by rw [hc.symm]
    omega
  have hcard := card_erase_add_one hz
  rcases (U.erase z).eq_empty_or_nonempty with h0 | hne
  · have : red c U z = ∅ := by rw [hrz, h0]; rfl
    rw [hsum, h0, this]
    have := card_pos.mpr ⟨z, hz⟩
    rw [sum_empty, card_empty]; omega
  · have := hS _ hsub hne
    omega

/-- **The small configurations.** Every admissible set has a colouring to one further
point which that set does not witness, such that every subset in general position of the enlarged
configuration is admissible. -/
lemma exists_pattern (hc : IsColouring c) {S : Finset B} (hS : Admissible c S) :
    ∃ f : B → ℕ, (∀ s, f s = 2 ∨ f s = 3 ∨ f s = 4) ∧
      ∀ z ∉ S, (∀ s ∈ S, c z s = f s) →
        Good c (insert z S) ∧ ∀ y ∈ S, ∀ v ∈ S, ¬ (c z y = 2 ∧ c y v = 2 ∧ c z v = 4) := by
  -- a flat subset avoiding the new point is a subset of `S`
  have old : ∀ {z : B} {T : Finset B}, T ⊆ insert z S → z ∉ T → Admissible c T :=
    fun hT hz => hS.mono fun x hx => (mem_insert.mp (hT hx)).resolve_left fun h => hz (h ▸ hx)
  rcases hS.card.lt_or_eq with hlt | h17
  · refine ⟨fun _ => 4, fun _ => by simp, fun z hzS hz => ⟨fun T hT hf => ?_, fun y hy v hv h => ?_⟩⟩
    · by_cases hzT : z ∈ T
      swap
      · exact old hT hzT
      refine ⟨(card_le_card hT).trans ((card_insert_le _ _).trans hlt), hf, fun U hU hn => ?_,
        fun U hU h4 => ?_⟩
      · by_cases hzU : z ∈ U
        · refine forest_insert hc hS.forest (hU.trans hT) hzU ?_
          have : red c U z = ∅ := by
            rw [red, filter_eq_empty_iff]
            intro y hy
            rcases mem_insert.mp (hT (hU hy)) with rfl | hyS
            · rw [hc.self]; omega
            · exact (hz y hyS).trans_ne (show 4 ≠ 2 by decide)
          simp [this]
        · exact (old (hU.trans hT) hzU).forest U Subset.rfl hn
      · by_cases hzU : z ∈ U
        · have : #U ≤ 1 := card_le_one.mpr fun a ha b hb => by
            have key : ∀ a ∈ U, a = z := fun a ha => by
              rcases mem_insert.mp (hT (hU ha)) with h | h
              · exact h
              · exact absurd (hz a h) (h4 z hzU a ha)
            rw [key a ha, key b hb]
          omega
        · exact (old (hU.trans hT) hzU).small U Subset.rfl h4
    · exact absurd ((hz y hy).symm.trans h.1) (show 4 ≠ 2 by decide)
  · -- the low points
    have hsum := hS.forest S Subset.rfl (card_pos.mp (by omega))
    have hlow : 9 ≤ #(S.filter fun x => #(red c S x) ≤ 3) := by
      have h1 : 4 * #(S.filter fun x => ¬ #(red c S x) ≤ 3) ≤ ∑ x ∈ S, #(red c S x) := by
        calc _ = ∑ x ∈ S.filter fun x => ¬ #(red c S x) ≤ 3, 4 := by simp [mul_comm]
          _ ≤ ∑ x ∈ S.filter fun x => ¬ #(red c S x) ≤ 3, #(red c S x) :=
            sum_le_sum fun x hx => by have := (mem_filter.mp hx).2; omega
          _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
      have h2 := card_filter_add_card_filter_not (s := S) (fun x => #(red c S x) ≤ 3)
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ S.filter fun x => #(red c S x) ≤ 3,
        ∃ y ∈ S.filter fun x => #(red c S x) ≤ 3, c x y = 4 := by
      by_contra! h
      have := hS.small _ (filter_subset _ _) h
      omega
    obtain ⟨hxS, hxd⟩ := mem_filter.mp hx
    obtain ⟨hyS, hyd⟩ := mem_filter.mp hy
    have hyx : c y x = 4 := by rw [hc.symm]; exact hxy
    have hne : x ≠ y := by rintro rfl; rw [hc.self] at hxy; omega
    let f : B → ℕ := fun v => if v = x ∨ v = y then 2 else if c x v = 2 ∨ c y v = 2 then 3 else 4
    have f2 : ∀ v, f v = 2 ↔ v = x ∨ v = y := fun v => by
      simp only [f]; split_ifs <;> simp_all
    have f3 : ∀ v, f v ≠ 4 → v = x ∨ v = y ∨ c x v = 2 ∨ c y v = 2 := fun v => by
      simp only [f]; split_ifs <;> tauto
    have f4 : ∀ v, c x v = 2 ∨ c y v = 2 → f v ≠ 4 := fun v h => by
      simp only [f]; split_ifs <;> simp_all
    refine ⟨f, fun s => by simp only [f]; split_ifs <;> simp, fun z hzS hz => ⟨?_, ?_⟩⟩
    swap
    · rintro u hu v hv ⟨h1, h2, h3⟩
      rw [hz u hu, f2] at h1
      rw [hz v hv] at h3
      rcases h1 with rfl | rfl
      · exact f4 v (.inl h2) h3
      · exact f4 v (.inr h2) h3
    intro T hT hf
    by_cases hzT : z ∈ T
    swap
    · exact old hT hzT
    -- the two red neighbours of the new point do not both occur
    have hnot : ¬ (x ∈ T ∧ y ∈ T) := fun h => by
      refine hf x h.1 z hzT y h.2 ⟨?_, ?_, hxy⟩
      · rw [hc.symm, hz x hxS]; exact (f2 x).mpr (.inl rfl)
      · rw [hz y hyS]; exact (f2 y).mpr (.inr rfl)
    refine ⟨?_, hf, fun U hU hn => ?_, fun U hU h4 => ?_⟩
    · have : T ⊂ insert z S := by
        refine hT.ssubset_of_ne ?_
        rintro rfl
        exact hnot ⟨mem_insert_of_mem hxS, mem_insert_of_mem hyS⟩
      have h1 := card_lt_card this
      rw [card_insert_of_notMem hzS] at h1
      omega
    · by_cases hzU : z ∈ U
      · refine forest_insert hc hS.forest (hU.trans hT) hzU ?_
        refine card_le_one.mpr fun a ha b hb => ?_
        have key : ∀ a ∈ red c U z, a ∈ T ∧ (a = x ∨ a = y) := fun a ha => by
          obtain ⟨haU, h2⟩ := mem_filter.mp ha
          refine ⟨hU haU, ?_⟩
          rcases mem_insert.mp (hT (hU haU)) with rfl | h
          · rw [hc.self] at h2; omega
          · rwa [hz a h, f2] at h2
        obtain ⟨ha1, ha2⟩ := key a ha
        obtain ⟨hb1, hb2⟩ := key b hb
        rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
        · rfl
        · exact absurd ⟨ha1, hb1⟩ hnot
        · exact absurd ⟨hb1, ha1⟩ hnot
        · rfl
      · exact (old (hU.trans hT) hzU).forest U Subset.rfl hn
    · by_cases hzU : z ∈ U
      swap
      · exact (old (hU.trans hT) hzU).small U Subset.rfl h4
      -- one of the two centres is missing
      obtain ⟨w, hw⟩ : ∃ w, U ⊆ insert z (insert w (red c S x ∪ red c S y)) := by
        have key : ∀ v ∈ U, v = z ∨ v = x ∨ v = y ∨ v ∈ red c S x ∪ red c S y := fun v hv => by
          rcases mem_insert.mp (hT (hU hv)) with h | h
          · exact .inl h
          · have h5 := h4 z hzU v hv
            rw [hz v h] at h5
            rcases f3 v h5 with h6 | h6 | h6 | h6
            · exact .inr (.inl h6)
            · exact .inr (.inr (.inl h6))
            · exact .inr (.inr (.inr (mem_union_left _ (mem_filter.mpr ⟨h, h6⟩))))
            · exact .inr (.inr (.inr (mem_union_right _ (mem_filter.mpr ⟨h, h6⟩))))
        by_cases hxT : x ∈ T
        · refine ⟨x, fun v hv => ?_⟩
          have hvy : v ≠ y := by rintro rfl; exact hnot ⟨hxT, hU hv⟩
          have := key v hv
          rw [mem_insert, mem_insert]; tauto
        · refine ⟨y, fun v hv => ?_⟩
          have hvx : v ≠ x := by rintro rfl; exact hxT (hU hv)
          have := key v hv
          rw [mem_insert, mem_insert]; tauto
      have h1 := card_le_card hw
      have h2 := card_insert_le z (insert w (red c S x ∪ red c S y))
      have h3 := card_insert_le w (red c S x ∪ red c S y)
      have h5 := card_union_le (red c S x) (red c S y)
      omega

end Small

/-! ### The base structure -/

/-- A point has an index among eighteen and a residue modulo three for every index. -/
abbrev Base := Fin 18 × (Fin 18 → ZMod 3)

/-- Points with the same index have no colour. Otherwise the colour is read off from the sum of the
two residues at the index of the other point. -/
def base (x y : Base) : ℕ := if x.1 = y.1 then 0 else (x.2 y.1 + y.2 x.1).val + 2

lemma base_isColouring : IsColouring base where
  self x := by simp [base]
  symm x y := by simp only [base, eq_comm, add_comm]
  vals x y := by
    unfold base
    split_ifs
    · simp
    · have := ZMod.val_lt (x.2 y.1 + y.2 x.1)
      omega

/-- Every colouring of a complete set with at most seventeen points occurs at a further point. -/
lemma base_extend {S : Finset Base} (hS : Complete base S) (hcard : #S ≤ 17) (f : Base → ℕ)
    (hf : ∀ s, f s = 2 ∨ f s = 3 ∨ f s = 4) : ∃ z ∉ S, ∀ s ∈ S, base z s = f s := by
  classical
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin 18)), i ∉ S.image Prod.fst :=
    exists_mem_notMem_of_card_lt_card (by
      have := card_image_le (s := S) (f := Prod.fst)
      rw [card_univ, Fintype.card_fin]; omega)
  have hi' : ∀ s ∈ S, s.1 ≠ i := fun s hs h => hi (mem_image.mpr ⟨s, hs, h⟩)
  have inj : ∀ s ∈ S, ∀ t ∈ S, s.1 = t.1 → s = t := fun s hs t ht h => by
    by_contra hne; exact hS s hs t ht hne (by simp [base, h])
  let g : Fin 18 → ZMod 3 := fun j =>
    if h : ∃ s ∈ S, s.1 = j then ((f h.choose - 2 : ℕ) : ZMod 3) - h.choose.2 i else 0
  refine ⟨(i, g), fun h => hi' _ h rfl, fun s hs => ?_⟩
  have h : ∃ t ∈ S, t.1 = s.1 := ⟨s, hs, rfl⟩
  have hch : h.choose = s := inj _ h.choose_spec.1 _ hs h.choose_spec.2
  have hg : g s.1 = ((f s - 2 : ℕ) : ZMod 3) - s.2 i := by
    simp only [g]; rw [dite_eq_left h, hch]
  simp only [base, ite_eq_right (hi' s hs).symm, hg, sub_add_cancel]
  rw [ZMod.val_natCast_of_lt (by rcases hf s with h | h | h <;> omega)]
  rcases hf s with h | h | h <;> omega

/-! ### Destroying the complete sets that are not good -/

/-- A point over the base with a number from `0` to `#I - 2` for every finite set `I`. -/
abbrev Lift := Base × ((I : Finset Base) → Fin (#I - 2 + 1))

open Classical in
/-- Two points lose their colour when they have the same number at a set containing both base points
that is not good. -/
noncomputable def lift (x y : Lift) : ℕ :=
  if ∃ I, ¬ Good base I ∧ x.1 ∈ I ∧ y.1 ∈ I ∧ x.2 I = y.2 I then 0 else base x.1 y.1

open Classical in
lemma lift_isColouring : IsColouring lift where
  self x := by simp [lift, base_isColouring.self]
  symm x y := by
    unfold lift
    refine if_congr (exists_congr fun I => ?_) rfl (base_isColouring.symm _ _)
    rw [@eq_comm _ (x.2 I)]; tauto
  vals x y := by
    unfold lift
    split_ifs
    · simp
    · exact base_isColouring.vals _ _

lemma lift_eq {x y : Lift} (h : lift x y ≠ 0) :
    lift x y = base x.1 y.1 ∧
      ∀ I, ¬ Good base I → x.1 ∈ I → y.1 ∈ I → x.2 I ≠ y.2 I := by
  unfold lift at h ⊢
  split_ifs at h ⊢ with h1
  · exact absurd rfl h
  · exact ⟨rfl, fun I hI hx hy he => h1 ⟨I, hI, hx, hy, he⟩⟩

/-- In `lift`, every complete set in general position has a further point with colours to all of
its members which it does not witness. -/
theorem lift_unwitnessed {S : Finset Lift} (hS : Complete lift S) (hf : Flat lift S) :
    ∃ z, (∀ s ∈ S, lift z s ≠ 0) ∧
      ∀ y ∈ S, ∀ v ∈ S, ¬ (lift z y = 2 ∧ lift y v = 2 ∧ lift z v = 4) := by
  classical
  have hval : ∀ x ∈ S, ∀ y ∈ S, lift x y = base x.1 y.1 := fun x hx y hy => by
    by_cases h : x = y
    · rw [h, lift_isColouring.self, base_isColouring.self]
    · exact (lift_eq (hS x hx y hy h)).1
  have inj : Set.InjOn Prod.fst (S : Set Lift) := fun x hx y hy h => by
    by_contra hne
    apply hS x hx y hy hne
    rw [hval x hx y hy, h, base_isColouring.self]
  set P : Finset Base := S.image Prod.fst with hP
  have hPc : #P = #S := card_image_of_injOn inj
  have hcomp : Complete base P := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [← hval x hx y hy]
    exact hS x hx y hy fun h => hab (h ▸ rfl)
  have hflat : Flat base P := by
    intro a ha b hb d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    rw [← hval x hx y hy, ← hval y hy w hw, ← hval x hx w hw]
    exact hf x hx y hy w hw
  have hgood : Good base P := by
    by_contra hbad
    have h2 : 2 ≤ #P := by
      by_contra h; exact hbad (good_of_card_le_one base_isColouring (by omega))
    obtain ⟨x, hx, y, hy, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := S) (t := (univ : Finset (Fin (#P - 2 + 1)))) (f := fun x => x.2 P)
      (by rw [card_univ, Fintype.card_fin]; omega) (fun _ _ => mem_univ _)
    exact (lift_eq (hS x hx y hy hne)).2 P hbad (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he
  obtain ⟨f, hf1, hf2⟩ := exists_pattern base_isColouring (hgood P Subset.rfl hflat)
  have hadm := hgood P Subset.rfl hflat
  obtain ⟨z, hzP, hz⟩ := base_extend hcomp hadm.card f hf1
  obtain ⟨hins, hwit⟩ := hf2 z hzP hz
  have choice : ∀ I : Finset Base, ∃ k : Fin (#I - 2 + 1),
      ¬ Good base I → z ∈ I → ∀ s ∈ S, s.1 ∈ I → k ≠ s.2 I := by
    intro I
    by_cases hI : ¬ Good base I ∧ z ∈ I
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hI⟩
    obtain ⟨u, huI, hu⟩ : ∃ u ∈ I, u ∉ insert z P := by
      by_contra! h; exact hI.1 (hins.mono h)
    have h1 : #((S.filter fun s => s.1 ∈ I).image fun s => s.2 I) ≤ #((I.erase z).erase u) := by
      refine card_image_le.trans (card_le_card_of_injOn Prod.fst (fun s hs => ?_)
        (inj.mono fun s hs => (mem_filter.mp hs).1))
      obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
      have hsP : s.1 ∈ P := mem_image_of_mem _ hs1
      refine mem_erase.mpr ⟨fun h => hu (h ▸ mem_insert_of_mem hsP), mem_erase.mpr ⟨fun h => ?_, hs2⟩⟩
      exact hzP (h ▸ hsP)
    have huz : u ≠ z := fun h => hu (h ▸ mem_insert_self _ _)
    rw [card_erase_of_mem (mem_erase.mpr ⟨huz, huI⟩), card_erase_of_mem hI.2] at h1
    obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card
      (s := (S.filter fun s => s.1 ∈ I).image fun s => s.2 I) (t := univ)
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨k, fun _ _ s hs hsI he => hk (mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, hsI⟩, he.symm⟩)⟩
  choose χ hχ using choice
  have hzs : ∀ s ∈ S, lift (z, χ) s = base z s.1 := fun s hs => by
    unfold lift
    rw [ite_eq_right]
    rintro ⟨I, h1, h2, h3, h4⟩
    exact hχ I h1 h2 s hs h3 h4
  refine ⟨(z, χ), fun s hs => ?_, fun y hy v hv => ?_⟩
  · rw [hzs s hs, hz _ (mem_image_of_mem _ hs)]
    rcases hf1 s.1 with h | h | h <;> omega
  · rw [hzs y hy, hzs v hv, hval y hy v hv]
    exact hwit _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hv)

/-! ### Closing the uncoloured pairs -/

section Closing

variable {B : Type} (c : B → B → ℕ)

/-- The points of the metric: those of the colouring `c` and one additional point for every ordered pair of
distinct points without a colour. -/
abbrev Pt := B ⊕ {p : B × B // p.1 ≠ p.2 ∧ c p.1 p.2 = 0}

open Classical in
/-- The distances. An uncoloured pair gets distance four, and its additional point has distance two
from both ends and three from everything else. -/
noncomputable def dst : Pt c → Pt c → ℕ
  | .inl u, .inl v => if u = v then 0 else if c u v = 0 then 4 else c u v
  | .inl u, .inr p => if u = p.1.1 ∨ u = p.1.2 then 2 else 3
  | .inr p, .inl u => if u = p.1.1 ∨ u = p.1.2 then 2 else 3
  | .inr p, .inr q => if p = q then 0 else 3

variable {c}

lemma dst_self (x : Pt c) : dst c x x = 0 := by
  rcases x with u | p <;> simp [dst]

open Classical in
lemma dst_comm (hc : IsColouring c) (x y : Pt c) : dst c x y = dst c y x := by
  rcases x with u | p <;> rcases y with v | q <;> simp only [dst]
  · rw [hc.symm u v]
    exact if_congr eq_comm rfl rfl
  · exact if_congr eq_comm rfl rfl

lemma dst_vals (hc : IsColouring c) {x y : Pt c} (h : x ≠ y) : dst c x y = 2 ∨ dst c x y = 3 ∨ dst c x y = 4 := by
  rcases x with u | p <;> rcases y with v | q <;> simp only [dst]
  · rw [ite_eq_right fun h1 => h (congrArg _ h1)]
    split_ifs with h1
    · simp
    · exact (hc.vals u v).resolve_left h1
  · split_ifs <;> simp
  · split_ifs <;> simp
  · rw [ite_eq_right fun h1 => h (congrArg _ h1)]; simp

/-- There is no set without a `2,2,4` triangle such that every other point starts such a
triangle. -/
theorem dst_no_terminal [Fintype B] (hc : IsColouring c)
    (hext : ∀ S : Finset B, Complete c S → Flat c S → ∃ z, (∀ s ∈ S, c z s ≠ 0) ∧
      ∀ y ∈ S, ∀ v ∈ S, ¬ (c z y = 2 ∧ c y v = 2 ∧ c z v = 4)) (S : Set (Pt c))
    (hgp : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (dst c x y = 2 ∧ dst c y z = 2 ∧ dst c x z = 4)) :
    ∃ x ∉ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (dst c x y = 2 ∧ dst c y z = 2 ∧ dst c x z = 4) := by
  classical
  by_contra! hter
  have hadd : ∀ p, Sum.inr p ∈ S := fun p => by
    by_contra hp
    obtain ⟨y, -, z, -, -, -, h⟩ := hter _ hp
    rcases z with z | z <;> simp only [dst] at h <;> split_ifs at h <;> omega
  let T : Finset B := univ.filter fun u => Sum.inl u ∈ S
  have hT : ∀ u, u ∈ T ↔ Sum.inl u ∈ S := fun u => by simp [T]
  have hcomp : Complete c T := fun u hu v hv hne h0 => by
    refine hgp _ ((hT u).mp hu) _ (hadd ⟨(u, v), hne, h0⟩) _ ((hT v).mp hv) ⟨?_, ?_, ?_⟩
    · simp [dst]
    · simp [dst]
    · simp [dst, hne, h0]
  have hd : ∀ u v, u ≠ v → c u v ≠ 0 → dst c (.inl u) (.inl v) = c u v := fun u v h1 h2 => by
    simp [dst, h1, h2]
  have hflat : Flat c T := by
    rintro u hu v hv w hw ⟨h1, h2, h3⟩
    have n1 : u ≠ v := by rintro rfl; rw [hc.self] at h1; omega
    have n2 : v ≠ w := by rintro rfl; rw [hc.self] at h2; omega
    have n3 : u ≠ w := by rintro rfl; rw [hc.self] at h3; omega
    refine hgp _ ((hT u).mp hu) _ ((hT v).mp hv) _ ((hT w).mp hw) ⟨?_, ?_, ?_⟩
    · rw [hd _ _ n1 (by omega), h1]
    · rw [hd _ _ n2 (by omega), h2]
    · rw [hd _ _ n3 (by omega), h3]
  obtain ⟨z, hz0, hz⟩ := hext T hcomp hflat
  have hzT : z ∉ T := fun h => hz0 z h (hc.self z)
  have hne : ∀ u ∈ T, z ≠ u := fun u hu h => hzT (h ▸ hu)
  obtain ⟨y, hy, w, hw, h1, h2, h3⟩ := hter (.inl z) fun h => hzT ((hT z).mpr h)
  rcases w with w | w
  swap
  · simp only [dst] at h3; split_ifs at h3 <;> omega
  have hwT := (hT w).mpr hw
  rcases y with y | p
  · have hyT := (hT y).mpr hy
    have hyw : y ≠ w := by rintro rfl; rw [dst_self] at h2; omega
    rw [hd _ _ (hne y hyT) (hz0 y hyT)] at h1
    rw [hd _ _ hyw (hcomp y hyT w hwT hyw)] at h2
    rw [hd _ _ (hne w hwT) (hz0 w hwT)] at h3
    exact hz y hyT w hwT ⟨h1, h2, h3⟩
  · have e1 : z = p.1.1 ∨ z = p.1.2 := by
      by_contra h; simp only [dst, ite_eq_right h] at h1; omega
    have e2 : w = p.1.1 ∨ w = p.1.2 := by
      by_contra h; simp only [dst, ite_eq_right h] at h2; omega
    have h0 := hz0 w hwT
    have hp := p.2.2
    have hzw := hne w hwT
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact hzw (e1.trans e2.symm)
    · rw [e1, e2] at h0; exact h0 hp
    · rw [e1, e2, hc.symm] at h0; exact h0 hp
    · exact hzw (e1.trans e2.symm)

end Closing

end WeltonKhudairiTuiteTerminalSet
