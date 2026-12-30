import Conjectures.OrderedStarCliques.Deficit
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The structure of a typical infinite array

An infinite array of palettes that has the probability-one properties of a random sample from a
near-extremal system (`Typical`) consists of finitely many classes. Pairs inside a class all have
one palette `P` and pairs between classes are full; the number of classes is `q - |P|`.
-/

namespace OrderedStarCliques

open Finset

variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- The properties used of an infinite sample when the number of colors is `q`. -/
structure Typical (q : ℕ) (C : ℕ → ℕ → Finset κ) : Prop where
  card : Fintype.card κ = q
  symm : ∀ x y, C x y = C y x
  diag : ∀ x, C x x = ∅
  free : PatFree q C
  recur : ∀ F S T : Finset ℕ, Disjoint F S → ∃ g : ℕ → ℕ, Function.Injective g ∧
    (∀ x ∈ F, g x = x) ∧ (∀ x ∈ S, g x ∉ T) ∧
    ∀ x ∈ F ∪ S, ∀ y ∈ F ∪ S, C (g x) (g y) = C x y
  ge : ∀ S : Finset ℕ, (∀ x ∉ S, S.card ≤ ∑ v ∈ S, dfc C x v) →
    ∀ x ∉ S, ∑ v ∈ S, dfc C x v = S.card
  le : ∀ y, (∀ x, x ≠ y → dfc C x y ≤ 1) → ∀ x, x ≠ y → dfc C x y = 1

variable {q : ℕ} {C : ℕ → ℕ → Finset κ}

theorem dfc_eq_zero {x y : ℕ} : dfc C x y = 0 ↔ C x y = univ := by
  simp [dfc, card_eq_zero, compl_eq_empty_iff]

theorem dfc_add_card (x y : ℕ) : dfc C x y + (C x y).card = Fintype.card κ :=
  card_compl_add_card _

/-- A color can be found outside a small set. -/
theorem exists_color {B : Finset κ} (h : B.card < Fintype.card κ) : ∃ c, c ∉ B := by
  by_contra! hc
  have := card_le_card (fun c _ => hc c : (univ : Finset κ) ⊆ B)
  rw [card_univ] at this; omega

omit [Fintype κ] in
theorem Flex.map {S : Finset ℕ} (hS : Flex q C S) {g : ℕ → ℕ} (hg : Function.Injective g)
    (h : ∀ x ∈ S, ∀ y ∈ S, C (g x) (g y) = C x y) : Flex q C (S.image g) := by
  intro B hB
  rw [card_image_of_injective _ hg] at hB
  obtain ⟨Γ, h1, h2⟩ := hS B hB
  exact ⟨Γ, h1, h2.map hg.injOn fun x hx y hy _ => (h x hx y hy).ge⟩

namespace Typical

variable (hC : Typical q C)
include hC

theorem dcomm (x y : ℕ) : dfc C x y = dfc C y x := dfc_comm hC.symm x y

/-- **Disjointness rule.** -/
theorem disj {S : Finset ℕ} (hc : S.card ≤ q + 1) (hS : Flex q C S) {x u v : ℕ}
    (hx : x ∉ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) : Disjoint (C x u)ᶜ (C x v)ᶜ := by
  obtain ⟨n, hn⟩ : ∃ n, S.card + n = q + 1 := ⟨q + 1 - S.card, by omega⟩
  induction n generalizing S with
  | zero => exact absurd hn (hC.free.card_ne hS)
  | succ n ih =>
    by_cases hex : ∃ y ∉ S, q < (common C y S).card + S.card
    · obtain ⟨y, hy, hyS⟩ := hex
      obtain ⟨g, hg, hF, hT, hgC⟩ := hC.recur S {y} {x} (by simpa using hy)
      have hgy : g y ≠ x := by simpa using hT y (by simp)
      have hgyS : g y ∉ S := fun h => hy (hg (hF _ h) ▸ h)
      have h1 : Flex q C (insert (g y) S) := by
        have := (hS.insert hy hyS).map hg (fun a ha b hb => hgC a (by
          rw [union_comm]; simpa using ha) b (by rw [union_comm]; simpa using hb))
        rw [image_insert, image_congr (g := id) (fun a ha => hF a ha), image_id] at this
        exact this
      have h2 : (insert (g y) S).card = S.card + 1 := card_insert_of_notMem hgyS
      exact ih (by omega) h1 (by simp [hx, hgy.symm]) (mem_insert_of_mem hu)
        (mem_insert_of_mem hv) (by omega)
    · push Not at hex
      have h1 := hC.ge S (fun y hy => by
        have := card_le_common_add (C := C) y S
        have := hex y hy
        rw [hC.card] at *; omega) x hx
      have h2 := hex x hx
      have h3 : S.card ≤ (S.biUnion fun v => (C x v)ᶜ).card := by
        rw [← common_compl, card_compl, hC.card]; omega
      rw [disjoint_left]
      intro c hcu hcv
      have h4 : (S.biUnion fun v => (C x v)ᶜ) ⊆
          (C x u)ᶜ ∪ (S.erase u).biUnion fun w => (C x w)ᶜ \ (if w = v then {c} else ∅) := by
        intro d hd
        obtain ⟨w, hw, hdw⟩ := mem_biUnion.1 hd
        rw [mem_union, mem_biUnion]
        by_cases hdu : d ∈ (C x u)ᶜ
        · exact Or.inl hdu
        · refine Or.inr ⟨w, mem_erase.2 ⟨?_, hw⟩, mem_sdiff.2 ⟨hdw, ?_⟩⟩
          · rintro rfl; exact hdu hdw
          · split_ifs
            · rw [mem_singleton]; rintro rfl; exact hdu hcu
            · simp
      have h5 : (S.biUnion fun v => (C x v)ᶜ).card <
          (C x u)ᶜ.card + ∑ w ∈ S.erase u, (C x w)ᶜ.card := by
        refine (card_le_card h4).trans_lt ((card_union_le _ _).trans_lt
          (Nat.add_lt_add_left (card_biUnion_le.trans_lt (sum_lt_sum
            (fun w _ => card_le_card sdiff_subset) ⟨v, mem_erase.2 ⟨huv.symm, hv⟩, ?_⟩)) _))
        refine card_lt_card (sdiff_ssubset ?_ ?_)
        · simpa using hcv
        · simp
      have h6 := add_sum_erase S (fun w => (C x w)ᶜ.card) hu
      unfold dfc at h1
      omega

/-- Two members of a flexible set cannot have equal, nonfull palettes to a further vertex. -/
theorem no_flex {S : Finset ℕ} (hc : S.card ≤ q + 1) (hS : Flex q C S) {t u v : ℕ}
    (ht : t ∉ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (he : C t u = C t v)
    (hd : 1 ≤ dfc C t u) : False := by
  have := hC.disj hc hS ht hu hv huv
  rw [← he, disjoint_self] at this
  have h0 : dfc C t u = 0 := by rw [dfc, show (C t u)ᶜ = ∅ from this]; simp
  omega

end Typical

/-! ### Good lists -/

/-- Total deficit from `x` to a list. -/
def sumd (C : ℕ → ℕ → Finset κ) (x : ℕ) (l : List ℕ) : ℕ := (l.map (dfc C x)).sum

/-- Lists satisfying the condition (4) of the written proof; the head is the last vertex. -/
def Good (C : ℕ → ℕ → Finset κ) : List ℕ → Prop
  | [] => True
  | x :: l => x ∉ l ∧ (l ≠ [] → sumd C x l + 1 ≤ l.length) ∧ Good C l

theorem Good.nodup : ∀ {l : List ℕ}, Good C l → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => List.nodup_cons.2 ⟨h.1, h.2.2.nodup⟩

theorem sumd_eq {l : List ℕ} (h : l.Nodup) (x : ℕ) : sumd C x l = ∑ v ∈ l.toFinset, dfc C x v :=
  (List.sum_toFinset _ h).symm

theorem sumd_congr {l : List ℕ} {x y : ℕ} (h : ∀ b ∈ l, dfc C x b = dfc C y b) :
    sumd C x l = sumd C y l := by
  unfold sumd; rw [List.map_congr_left h]

theorem Good.map {l : List ℕ} (h : Good C l) {g : ℕ → ℕ} (hg : Set.InjOn g {x | x ∈ l})
    (hd : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → dfc C (g x) (g y) = dfc C x y) : Good C (l.map g) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ⟨?_, ?_, ih h.2.2 (hg.mono fun a ha => List.mem_cons_of_mem _ ha)
      fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    · intro hm
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hm
      have := hg (show y ∈ x :: l by simp [hy]) (show x ∈ x :: l by simp) hxy
      exact h.1 (this ▸ hy)
    · intro hl
      have h1 := h.2.1 (by simpa using hl)
      have h2 : sumd C (g x) (l.map g) = sumd C x l := by
        unfold sumd
        rw [List.map_map]
        refine congrArg _ (List.map_congr_left fun b hb => ?_)
        exact hd x (by simp) b (by simp [hb]) (by rintro rfl; exact h.1 hb)
      rw [h2, List.length_map]; exact h1

theorem card_toFinset {l : List ℕ} (h : Good C l) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup h.nodup

namespace Typical

variable (hC : Typical q C)
include hC

theorem good_flex : ∀ {l : List ℕ}, Good C l → l ≠ [] → Flex q C l.toFinset
  | [], _, h => absurd rfl h
  | [x], _, _ => by simpa using flex_singleton q x
  | x :: y :: l, h, _ => by
    have h1 := good_flex h.2.2 (by simp)
    have h2 := h.2.1 (by simp)
    rw [List.toFinset_cons]
    refine h1.insert (by simpa using h.1) ?_
    have h3 := card_le_common_add (C := C) x (y :: l).toFinset
    rw [← sumd_eq h.2.2.nodup, hC.card] at h3
    rw [card_toFinset h.2.2]; omega

theorem good_length {l : List ℕ} (h : Good C l) : l.length ≤ q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := ih h.2.2
    have h2 := hC.free.card_ne (hC.good_flex h (by simp))
    rw [card_toFinset h] at h2
    simp only [List.length_cons] at h2 ⊢; omega

omit hC in
/-- A longest good list. -/
def _root_.OrderedStarCliques.IsMax (C : ℕ → ℕ → Finset κ) (h : ℕ) (l : List ℕ) : Prop :=
  Good C l ∧ l.length = h ∧ ∀ l', Good C l' → l'.length ≤ h

theorem exists_isMax : ∃ h l, 1 ≤ h ∧ h ≤ q ∧ IsMax C h l := by
  classical
  have h0 : ∃ l, Good C l ∧ l.length = 1 := ⟨[0], ⟨by simp, by simp, trivial⟩, rfl⟩
  have hq1 : 1 ≤ q := by
    obtain ⟨l, hl, hl'⟩ := h0
    exact hl' ▸ hC.good_length hl
  let P : ℕ → Prop := fun k => ∃ l, Good C l ∧ l.length = k
  obtain ⟨l, hl, hl'⟩ : P (Nat.findGreatest P q) := Nat.findGreatest_spec hq1 h0
  exact ⟨_, l, Nat.le_findGreatest hq1 h0, Nat.findGreatest_le _, hl, hl',
    fun l' h' => Nat.le_findGreatest (hC.good_length h') ⟨l', h', rfl⟩⟩

variable {h : ℕ}

theorem max_sum {l : List ℕ} (hl : IsMax C h l) {x : ℕ} (hx : x ∉ l) :
    sumd C x l = h := by
  have key := hC.ge l.toFinset (fun y hy => by
    rw [card_toFinset hl.1, hl.2.1, ← sumd_eq hl.1.nodup]
    by_contra! hlt
    have := hl.2.2 (y :: l) ⟨by simpa using hy, fun _ => by rw [hl.2.1]; omega, hl.1⟩
    simp only [List.length_cons, hl.2.1] at this; omega) x (by simpa using hx)
  rw [← sumd_eq hl.1.nodup, card_toFinset hl.1, hl.2.1] at key
  exact key

omit hC in
theorem _root_.OrderedStarCliques.sumd_cons (x y : ℕ) (p : List ℕ) :
    sumd C x (y :: p) = dfc C x y + sumd C x p := by simp [sumd]

/-- (5): a vertex with deficit at least two to the last vertex has the same deficits. -/
theorem twin {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) {x z : ℕ}
    (hxy : x ≠ y) (hd : 2 ≤ dfc C x y) (hzx : z ≠ x) (hzy : z ≠ y) : dfc C x z = dfc C y z := by
  obtain ⟨g, hg, hF, hT, hgC⟩ := hC.recur {y} p.toFinset {x, z} (by simpa using hl.1.1)
  have hgy : g y = y := hF y (by simp)
  have hlen : (y :: p).length = h := hl.2.1
  have hm : ∀ a ∈ y :: p, ∀ b ∈ y :: p, C (g a) (g b) = C a b := fun a ha b hb =>
    hgC a (by simpa using ha) b (by simpa using hb)
  have hgood : Good C (y :: p.map g) := by
    have := hl.1.map (g := g) hg.injOn (fun a ha b hb _ => by unfold dfc; rw [hm a ha b hb])
    rwa [List.map_cons, hgy] at this
  have hmax : IsMax C h (y :: p.map g) := ⟨hgood, by simpa using hlen, hl.2.2⟩
  have hxp : x ∉ p.map g := by
    intro hx
    obtain ⟨a, ha, hax⟩ := List.mem_map.1 hx
    exact hT a (by simpa using ha) (by simp [hax])
  have hzp : z ∉ p.map g := by
    intro hx
    obtain ⟨a, ha, hax⟩ := List.mem_map.1 hx
    exact hT a (by simpa using ha) (by simp [hax])
  have e1 := hC.max_sum hmax (x := x) (by simp [hxy, hxp])
  rw [sumd_cons] at e1
  have hplen : (p.map g).length + 1 = h := by simpa using hlen
  have hmax' : IsMax C h (x :: p.map g) :=
    ⟨⟨hxp, fun _ => by omega, hgood.2.2⟩, by simpa using hlen, hl.2.2⟩
  have e2 := hC.max_sum hmax (x := z) (by simp [hzy, hzp])
  have e3 := hC.max_sum hmax' (x := z) (by simp [hzx, hzp])
  rw [sumd_cons] at e2 e3
  rw [hC.dcomm x z, hC.dcomm y z]; omega

theorem exists_far {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) (hh : 2 ≤ h) (T : Finset ℕ) :
    ∃ x ∉ T, x ≠ y ∧ 2 ≤ dfc C x y := by
  obtain ⟨x, hxy, hx⟩ : ∃ x, x ≠ y ∧ 2 ≤ dfc C x y := by
    by_contra! hno
    have h1 := hC.le y (fun x hx => by have := hno x hx; omega)
    have hlen : p.length + 1 = h := by simpa using hl.2.1
    have h2 := hl.1.2.1 (by rintro rfl; simp at hlen; omega)
    have h3 : sumd C y p = p.length := by
      unfold sumd
      rw [List.map_congr_left (g := fun _ => 1) (fun b hb => by
        rw [hC.dcomm]; exact h1 b (by rintro rfl; exact hl.1.1 hb))]
      simp
    omega
  obtain ⟨g, hg, hF, hT, hgC⟩ := hC.recur {y} {x} T (by simpa using hxy.symm)
  have hgy : g y = y := hF y (by simp)
  refine ⟨g x, hT x (by simp), fun h => hxy (hg (h.trans hgy.symm)), ?_⟩
  have := hgC x (by simp) y (by simp)
  rw [hgy] at this
  unfold dfc; rw [this]; exact hx

/-- Two vertices far from `y`, outside `T`, that agree under a finite coloring. -/
theorem exists_pair {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) (hh : 2 ≤ h) (T : Finset ℕ)
    {τ : Type*} [Finite τ] (f : ℕ → τ) :
    ∃ u v, u ∉ T ∧ v ∉ T ∧ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ 2 ≤ dfc C u y ∧ 2 ≤ dfc C v y ∧ f u = f v := by
  have hinf : {x | x ∉ T ∧ x ≠ y ∧ 2 ≤ dfc C x y}.Infinite := by
    intro hfin
    obtain ⟨x, hx, hxy⟩ := hC.exists_far hl hh (T ∪ hfin.toFinset)
    simp only [mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_and] at hx
    exact hx.2 hx.1 hxy.1 hxy.2
  obtain ⟨u, hu, v, hv, huv, he⟩ := hinf.exists_ne_map_eq_of_mapsTo (t := Set.univ) (f := f)
    (fun _ _ => Set.mem_univ _) Set.finite_univ
  exact ⟨u, v, hu.1, hv.1, huv, hu.2.1, hv.2.1, hu.2.2, hv.2.2, he⟩

/-- All deficits inside the class of the last vertex agree. -/
theorem far_const {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) {u v : ℕ}
    (huy : u ≠ y) (hvy : v ≠ y) (hu : 2 ≤ dfc C u y) (hv : 2 ≤ dfc C v y) (huv : u ≠ v) :
    dfc C u v = dfc C u y ∧ dfc C v y = dfc C u y := by
  have h1 := hC.twin hl huy hu huv.symm hvy
  have h2 := hC.twin hl hvy hv huv huy
  have := hC.dcomm u v
  have := hC.dcomm y u
  have := hC.dcomm y v
  omega

/-- Two class members and a third one with equal palettes to it, all new. -/
theorem exists_triple {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) (hh : 2 ≤ h) (T : Finset ℕ)
    {τ : Type*} [Finite τ] (f : ℕ → τ) :
    ∃ t u v, t ∉ T ∧ u ∉ T ∧ v ∉ T ∧ u ≠ v ∧ t ≠ u ∧ t ≠ v ∧ t ≠ y ∧ u ≠ y ∧ v ≠ y ∧
      2 ≤ dfc C t y ∧ 2 ≤ dfc C u y ∧ 2 ≤ dfc C v y ∧ f u = f v ∧ C t u = C t v := by
  obtain ⟨t, htT, hty, ht⟩ := hC.exists_far hl hh T
  obtain ⟨u, v, hu, hv, huv, huy, hvy, hu2, hv2, he⟩ :=
    hC.exists_pair hl hh (insert t T) (fun x => (f x, C t x))
  simp only [mem_insert, not_or] at hu hv
  simp only [Prod.mk.injEq] at he
  exact ⟨t, u, v, htT, hu.2, hv.2, huv, Ne.symm hu.1, Ne.symm hv.1, hty, huy, hvy, ht, hu2, hv2,
    he.1, he.2⟩

/-- No earlier list vertex lies in the class of the last one. -/
theorem prefix_near {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) (hh : 2 ≤ h) {w : ℕ}
    (hw : w ∈ p) : dfc C w y ≤ 1 := by
  by_contra! hd
  have hwy : w ≠ y := by rintro rfl; exact hl.1.1 hw
  obtain ⟨t, u, v, htT, huT, hvT, huv, htu, htv, hty, huy, hvy, ht, hu, hv, -, he⟩ :=
    hC.exists_triple hl hh (y :: p).toFinset (fun _ => ())
  simp only [List.mem_toFinset] at htT huT hvT
  let g : ℕ → ℕ := fun a => if a = w then u else if a = y then v else a
  have gw : g w = u := by simp [g]
  have gy : g y = v := by simp [g, hwy.symm]
  have go : ∀ a, a ≠ w → a ≠ y → g a = a := fun a h1 h2 => by simp [g, h1, h2]
  have hne : ∀ a ∈ y :: p, a ≠ u ∧ a ≠ v := fun a ha =>
    ⟨by rintro rfl; exact huT ha, by rintro rfl; exact hvT ha⟩
  have huw : u ≠ w := ((hne w (by simp [hw])).1).symm
  have hdvu : dfc C v u = dfc C y w := by
    have a1 := (hC.far_const hl huy hvy hu hv huv).1
    have a2 := (hC.far_const hl huy hwy hu hd huw).2
    have := hC.dcomm v u; have := hC.dcomm y w; omega
  have hub : ∀ b ∈ y :: p, b ≠ w → b ≠ y → dfc C u b = dfc C w b := fun b hb h1 h2 => by
    rw [hC.twin hl huy hu (hne b hb).1 h2, hC.twin hl hwy hd h1 h2]
  have hvb : ∀ b ∈ y :: p, b ≠ y → dfc C v b = dfc C y b := fun b hb h2 =>
    hC.twin hl hvy hv (hne b hb).2 h2
  have hgood : Good C ((y :: p).map g) := by
    refine hl.1.map ?_ ?_
    · intro a ha b hb hab
      have ha' := hne a ha
      have hb' := hne b hb
      simp only [g] at hab
      split_ifs at hab <;> simp_all
    · have key : ∀ a ∈ y :: p, ∀ b ∈ y :: p, a ≠ b → (a = y ∨ (a = w ∧ b ≠ y) ∨
          (a ≠ y ∧ a ≠ w ∧ b ≠ y ∧ b ≠ w)) → dfc C (g a) (g b) = dfc C a b := by
        rintro a ha b hb hab (rfl | ⟨rfl, h1⟩ | ⟨h1, h2, h3, h4⟩)
        · by_cases hbw : b = w
          · rw [hbw, gy, gw, hdvu]
          · rw [gy, go b hbw hab.symm, hvb b hb hab.symm]
        · rw [gw, go b hab.symm h1, hub b hb hab.symm h1]
        · rw [go a h2 h1, go b h4 h3]
      intro a ha b hb hab
      by_cases h1 : a = y ∨ (a = w ∧ b ≠ y) ∨ (a ≠ y ∧ a ≠ w ∧ b ≠ y ∧ b ≠ w)
      · exact key a ha b hb hab h1
      · rw [hC.dcomm, hC.dcomm a b]
        exact key b hb a ha hab.symm (by tauto)
  have hfl := hC.good_flex hgood (by simp)
  have hcard : ((y :: p).map g).toFinset.card ≤ q + 1 := by
    rw [card_toFinset hgood]; have := hC.good_length hgood; omega
  refine hC.no_flex hcard hfl (t := t) ?_ (u := u) (v := v) ?_ ?_ huv he ?_
  · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
    intro a ha hga
    simp only [g] at hga
    split_ifs at hga with h1 h2
    · exact htu hga.symm
    · exact htv hga.symm
    · exact htT (hga ▸ ha)
  · rw [List.mem_toFinset, List.mem_map]; exact ⟨w, by simp [hw], gw⟩
  · rw [List.mem_toFinset, List.mem_map]; exact ⟨y, by simp, gy⟩
  · have a1 := hC.far_const hl hty huy ht hu htu; omega

omit hC in
/-- A prefix and two class members with equal palettes to it carry ordered stars. -/
theorem _root_.OrderedStarCliques.realize_prefix (hκ : Fintype.card κ = q) {u v : ℕ} {c₀ : κ}
    (huv : u ≠ v) (hc₀ : c₀ ∈ C u v) :
    ∀ (l : List ℕ) (hne : l ≠ []) (B : Finset κ), Good C l → u ∉ l → v ∉ l →
      (∀ b ∈ l, C b u = C b v ∧ dfc C b u ≤ 1) → c₀ ∉ B → B.card + 1 + l.length ≤ q →
      (C (l.getLast hne) u)ᶜ ⊆ insert c₀ B →
      ∃ Γ, Disjoint Γ B ∧ Realize C (l.toFinset ∪ {u, v}) Γ
  | [], hne, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [b], _, B, _, hu, hv, hb, hcB, hcard, hlast => by
    obtain ⟨c, hc⟩ := exists_color (B := insert c₀ B) (by
      rw [card_insert_of_notMem hcB, hκ]; simp at hcard; omega)
    have hcb : c ∈ C b u := by
      by_contra hno
      exact hc (hlast (by simpa using hno))
    simp only [mem_insert, not_or] at hc
    refine ⟨{c, c₀}, ?_, ?_⟩
    · simp [hc.2, hcB]
    · have h1 : Realize C {u, v} {c₀} := by
        simpa using Realize.cons (C := C) (x := u) (c := c₀) (S := {v}) (Γ := ∅)
          (by simpa using huv) (by simp) (by simpa using hc₀) (.single v)
      simp only [List.mem_singleton] at hu hv
      refine Realize.cons (x := b) ?_ (by simpa using hc.1) ?_ h1
      · simp [Ne.symm hu, Ne.symm hv]
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact hcb
        · rw [mem_singleton.1 hw, ← (hb b (by simp)).1]; exact hcb
  | x :: b :: l, _, B, hg, hu, hv, hb, hcB, hcard, hlast => by
    have h1 := hg.2.1 (by simp)
    set p := b :: l with hp
    have hlen : (x :: p).length = p.length + 1 := rfl
    let M := p.toFinset.biUnion (fun w => (C x w)ᶜ) ∪ (C x u)ᶜ
    have hM : M.card ≤ p.length := by
      have h2 : M.card ≤ sumd C x p + dfc C x u := by
        rw [sumd_eq hg.2.2.nodup]
        exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
      have := (hb x (by simp)).2
      omega
    obtain ⟨c, hc⟩ := exists_color (B := M ∪ insert c₀ B) (by
      have := card_union_le M (insert c₀ B)
      rw [card_insert_of_notMem hcB] at this
      rw [hκ]; omega)
    simp only [M, mem_union, mem_biUnion, List.mem_toFinset, mem_compl, mem_insert, not_or,
      not_exists, not_and, not_not] at hc
    obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := hc
    obtain ⟨Γ, hΓ, hR⟩ := realize_prefix hκ huv hc₀ p (by simp [hp]) (insert c B) hg.2.2
      (fun h => hu (List.mem_cons_of_mem _ h)) (fun h => hv (List.mem_cons_of_mem _ h))
      (fun w hw => hb w (List.mem_cons_of_mem _ hw)) (by simp [hcB, Ne.symm hc3])
      (by rw [card_insert_of_notMem hc4]; omega)
      (by
        have h3 : (x :: p).getLast (by simp) = p.getLast (by simp [hp]) :=
          List.getLast_cons (by simp [hp])
        rw [h3] at hlast
        exact hlast.trans (insert_subset_insert _ (subset_insert _ _)))
    rw [disjoint_insert_right] at hΓ
    refine ⟨insert c Γ, disjoint_insert_left.2 ⟨hc4, hΓ.2⟩, ?_⟩
    rw [List.toFinset_cons, insert_union]
    refine .cons ?_ hΓ.1 ?_ hR
    · simp only [List.mem_cons, not_or] at hu hv
      have := hg.1
      simp only [mem_union, List.mem_toFinset, mem_insert, mem_singleton, not_or]
      exact ⟨this, Ne.symm hu.1, Ne.symm hv.1⟩
    · intro w hw
      rcases mem_union.1 hw with hw | hw
      · exact hc1 w (by simpa using hw)
      · rcases mem_insert.1 hw with rfl | hw
        · exact hc2
        · rw [mem_singleton.1 hw, ← (hb x (by simp)).1]; exact hc2

/-- The class of the last vertex has internal deficit `h`, and that vertex is full to the
prefix. -/
theorem last_full {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) (hh : 2 ≤ h) :
    (∀ x, x ≠ y → 2 ≤ dfc C x y → dfc C x y = h) ∧ sumd C y p = 0 := by
  have hlen : p.length + 1 = h := by simpa using hl.2.1
  have hpne : p ≠ [] := by rintro rfl; simp at hlen; omega
  have hsum : ∀ x, x ≠ y → 2 ≤ dfc C x y → dfc C x y + sumd C y p = h := by
    intro x hxy hx
    have hxp : x ∉ p := fun h => by have := hC.prefix_near hl hh h; omega
    have := hC.max_sum hl (x := x) (by simp [hxy, hxp])
    rw [sumd_cons, sumd_congr (y := y)] at this
    · exact this
    · intro b hb
      exact hC.twin hl hxy hx (by rintro rfl; exact hxp hb) (by rintro rfl; exact hl.1.1 hb)
  obtain ⟨t, u, v, htT, huT, hvT, huv, htu, htv, hty, huy, hvy, ht, hu, hv, hf, he⟩ :=
    hC.exists_triple hl hh (y :: p).toFinset (fun x => fun b : p.toFinset => C b x)
  simp only [List.mem_toFinset, List.mem_cons, not_or] at htT huT hvT
  have hfb : ∀ b ∈ p, C b u = C b v := fun b hb => congrFun hf ⟨b, by simpa using hb⟩
  have hbu : ∀ b ∈ p, dfc C b u = dfc C y b := fun b hb => by
    rw [hC.dcomm]
    exact hC.twin hl huy hu (by rintro rfl; exact huT.2 hb) (by rintro rfl; exact hl.1.1 hb)
  have hduv := (hC.far_const hl huy hvy hu hv huv).1
  have hsu := hsum u huy hu
  have hzero : dfc C u y = h := by
    by_contra hne
    have hΔ : dfc C u y + 1 ≤ h := by omega
    have hugood : Good C (u :: p) :=
      ⟨huT.2, fun _ => by
        rw [sumd_congr (y := y) (fun b hb => by rw [← hbu b hb, hC.dcomm])]
        exact hl.1.2.1 hpne, hl.1.2.2⟩
    have hhq := hC.good_length hl.1
    rw [hl.2.1] at hhq
    have hcard : (p.toFinset ∪ {u, v}).card = h + 1 := by
      rw [card_union_of_disjoint, card_toFinset hl.1.2.2, card_pair huv]
      · omega
      · simp [huT.2, hvT.2]
    have hflex : Flex q C (p.toFinset ∪ {u, v}) := by
      intro B hB
      rw [hcard] at hB
      have hb1 : dfc C (p.getLast hpne) u ≤ 1 := by
        rw [hbu _ (List.getLast_mem _), hC.dcomm]; exact hC.prefix_near hl hh (List.getLast_mem _)
      obtain ⟨c₀, hc₀, hcB, hlast⟩ : ∃ c₀ ∈ C u v, c₀ ∉ B ∧
          (C (p.getLast hpne) u)ᶜ ⊆ insert c₀ B := by
        by_cases hsub : (C (p.getLast hpne) u)ᶜ ⊆ B
        · obtain ⟨c₀, hc₀⟩ := exists_color (B := (C u v)ᶜ ∪ B) (by
            have := card_union_le (C u v)ᶜ B
            have h3 : (C u v)ᶜ.card = dfc C u v := rfl
            rw [hC.card]; omega)
          simp only [mem_union, mem_compl, not_or, not_not] at hc₀
          exact ⟨c₀, hc₀.1, hc₀.2, hsub.trans (subset_insert _ _)⟩
        · obtain ⟨c₀, h1, h2⟩ := not_subset.1 hsub
          have h3 : (C (p.getLast hpne) u)ᶜ = {c₀} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.2 h1) (by simpa [dfc] using hb1)).symm
          refine ⟨c₀, ?_, h2, by rw [h3]; simp⟩
          have hfl := hC.good_flex hugood (by simp)
          have h4 := hC.disj (by rw [card_toFinset hugood]; simp; omega) hfl (x := v)
            (u := p.getLast hpne) (v := u) (by simp [hvT.2, huv.symm])
            (by simp) (by simp) (by
              intro h; exact huT.2 (h ▸ List.getLast_mem hpne))
          rw [hC.symm v, ← hfb _ (List.getLast_mem _), h3, disjoint_singleton_left, mem_compl,
            not_not, hC.symm] at h4
          exact h4
      exact realize_prefix hC.card huv hc₀ p hpne B hl.1.2.2 huT.2 hvT.2
        (fun b hb => ⟨hfb b hb, by rw [hbu b hb, hC.dcomm]; exact hC.prefix_near hl hh hb⟩)
        hcB (by omega) hlast
    refine hC.no_flex (by omega) hflex (t := t) ?_ (u := u) (v := v) (by simp) (by simp) huv he ?_
    · simp [htT.2, htu, htv]
    · have := hC.far_const hl hty huy ht hu htu; omega
  have hz : sumd C y p = 0 := by omega
  exact ⟨fun x hx hd => by have := hsum x hx hd; omega, hz⟩

omit hC in
theorem _root_.OrderedStarCliques.sumd_eq_zero {x : ℕ} {l : List ℕ} (h : sumd C x l = 0) :
    ∀ b ∈ l, dfc C x b = 0 := by
  intro b hb
  have := List.sum_eq_zero_iff.1 h (dfc C x b) (List.mem_map_of_mem hb)
  exact this

/-- Moving the last vertex to the front keeps the condition. -/
theorem rotate {y : ℕ} {p : List ℕ} (hl : IsMax C h (y :: p)) (hh : 2 ≤ h) :
    IsMax C h (p ++ [y]) := by
  have hz := sumd_eq_zero (hC.last_full hl hh).2
  have key : ∀ r : List ℕ, Good C r → (∀ b ∈ r, dfc C y b = 0) → y ∉ r → Good C (r ++ [y]) := by
    intro r
    induction r with
    | nil => intro _ _ _; exact ⟨by simp, by simp, trivial⟩
    | cons b r ih =>
      intro hr hb hy
      simp only [List.mem_cons, not_or] at hy
      refine ⟨by simp [hr.1, Ne.symm hy.1], fun _ => ?_,
        ih hr.2.2 (fun a ha => hb a (by simp [ha])) hy.2⟩
      have h1 : sumd C b (r ++ [y]) = sumd C b r := by
        have := hb b (by simp)
        rw [hC.dcomm] at this
        simp [sumd, this]
      change sumd C b (r ++ [y]) + 1 ≤ (r ++ [y]).length
      rw [h1, List.length_append, List.length_singleton]
      rcases eq_or_ne r [] with rfl | hr'
      · simp [sumd]
      · have := hr.2.1 hr'; omega
  exact ⟨key p hl.1.2.2 hz hl.1.1, by simpa using hl.2.1, hl.2.2⟩

theorem list_full (hh : 2 ≤ h) : ∀ (l₁ l₂ : List ℕ), IsMax C h (l₁ ++ l₂) →
    ∀ x ∈ l₁, ∀ z ∈ l₁ ++ l₂, z ≠ x → C x z = univ := by
  intro l₁
  induction l₁ with
  | nil => simp
  | cons y l₁ ih =>
    intro l₂ hl x hx z hz hzx
    rw [List.cons_append] at hl
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.cons_append] at hz
      exact dfc_eq_zero.1 (sumd_eq_zero (hC.last_full hl hh).2 z
        ((List.mem_cons.1 hz).resolve_left hzx))
    · have h1 := hC.rotate hl hh
      rw [List.append_assoc] at h1
      refine ih _ h1 x hx z ?_ hzx
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢
      tauto

end Typical
end OrderedStarCliques
