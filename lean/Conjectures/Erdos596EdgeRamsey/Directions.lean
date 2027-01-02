import Conjectures.Erdos596EdgeRamsey.Selection
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Shifts with arbitrarily many directions

Section 2 of `results/erdos-596-edge-ramsey/ordered-lifts.md`, and the cancellation argument at the
beginning of Section 3.

The windows of radius `r` are defined here by recursion. `BallWindows.lean` maps them to injections
of a ball in the free group and gives the window lemma in that form. A window of radius `0` is a
name. A window of radius `r + 1` is a window of radius `r`, its center, with one neighboring window
of radius `r` in each signed direction, such that the new names in different directions are
different. Two windows of radius `r + 1` form an arc in the direction `s` if each center is the
neighbor prescribed by the other window and the remaining new names are different.

* `windows_good`: the assertion proved by induction in the window lemma.
* `closed_walk_trivial`: the letters along a closed walk of length at most the radius multiply to
  the identity of the free group.
* `exists_same_color`: the window lemma for the recursively defined windows.
* `exists_directions`: the digraph with directions used in the lift.
-/

namespace Erdos596EdgeRamsey

open Cardinal Set

universe u

/-! ## Walks -/

/-- `l` is the list of letters of a walk from `x` to `y`. -/
def Path {S V : Type*} (arc : S → V → V → Prop) : V → List S → V → Prop
  | x, [], y => x = y
  | x, s :: l, y => ∃ z, arc s x z ∧ Path arc z l y

lemma Path.append {S V : Type*} {arc : S → V → V → Prop} {l l' : List S} {x y : V} :
    Path arc x (l ++ l') y ↔ ∃ z, Path arc x l z ∧ Path arc z l' y := by
  induction l generalizing x with
  | nil => simp [Path]
  | cons s l ih =>
    simp only [List.cons_append, Path, ih]
    constructor
    · rintro ⟨z, h, w, h1, h2⟩
      exact ⟨w, ⟨z, h, h1⟩, h2⟩
    · rintro ⟨w, ⟨z, h, h1⟩, h2⟩
      exact ⟨z, h, w, h1, h2⟩

lemma Path.map {S V V' : Type*} {arc : S → V → V → Prop} {arc' : S → V' → V' → Prop} (φ : V → V')
    (h : ∀ s x y, arc s x y → arc' s (φ x) (φ y)) {x y : V} {l : List S} (hp : Path arc x l y) :
    Path arc' (φ x) l (φ y) := by
  induction l generalizing x with
  | nil => exact congrArg φ hp
  | cons s l ih =>
    obtain ⟨z, h1, h2⟩ := hp
    exact ⟨φ z, h _ _ _ h1, ih h2⟩

/-! ## Windows -/

/-- Signed directions. The letter `(a, true)` is `a` and `(a, false)` is its inverse. -/
abbrev Signed (A : Type u) : Type u := A × Bool

/-- The inverse letter. -/
def bar {A : Type u} (s : Signed A) : Signed A := (s.1, !s.2)

@[simp] lemma bar_bar {A : Type u} (s : Signed A) : bar (bar s) = s := by simp [bar]

/-- Windows of some radius: the supports are sets of names, and the arcs have signed directions. -/
structure Level (A K : Type u) where
  /-- the windows -/
  V : Type u
  /-- the names used by a window -/
  supp : V → Set K
  /-- `arc s x y`: the window `y` is a neighbor of `x` in the direction `s` -/
  arc : Signed A → V → V → Prop

/-- The names of `y` that are new for `x`. -/
def Level.fresh {A K : Type u} (L : Level A K) (x y : L.V) : Set K := L.supp y \ L.supp x

/-- The windows of the next radius. -/
def Level.next {A K : Type u} (L : Level A K) : Level A K where
  V := {X : L.V × (Signed A → L.V) // (∀ s, L.arc s X.1 (X.2 s)) ∧
    ∀ s t, s ≠ t → Disjoint (L.fresh X.1 (X.2 s)) (L.fresh X.1 (X.2 t))}
  supp X := L.supp X.1.1 ∪ ⋃ s, L.supp (X.1.2 s)
  arc s X Y := X.1.2 s = Y.1.1 ∧ Y.1.2 (bar s) = X.1.1 ∧
    Disjoint ((L.supp X.1.1 ∪ ⋃ s, L.supp (X.1.2 s)) \ (L.supp X.1.1 ∪ L.supp Y.1.1))
      ((L.supp Y.1.1 ∪ ⋃ s, L.supp (Y.1.2 s)) \ (L.supp X.1.1 ∪ L.supp Y.1.1))

/-- The windows of radius `r` with names in `K`. -/
def windows (A K : Type u) : ℕ → Level A K
  | 0 => ⟨K, fun x => {x}, fun _ x y => x ≠ y⟩
  | r + 1 => (windows A K r).next

variable {A K : Type u}

/-- The name at the center of a window. -/
def root (A K : Type u) : ∀ r, (windows A K r).V → K
  | 0, x => x
  | r + 1, X => root A K r X.1.1

lemma root_mem : ∀ r (x : (windows A K r).V), root A K r x ∈ (windows A K r).supp x
  | 0, x => mem_singleton x
  | r + 1, X => Or.inl (root_mem r X.1.1)

lemma windows_arc_symm : ∀ r s (x y : (windows A K r).V), (windows A K r).arc s x y →
    (windows A K r).arc (bar s) y x
  | 0, _, _, _, h => Ne.symm h
  | r + 1, s, X, Y, h => by
    refine ⟨h.2.1, ?_, ?_⟩
    · rw [bar_bar]
      exact h.1
    · rw [union_comm ((windows A K r).supp Y.1.1) ((windows A K r).supp X.1.1)]
      exact h.2.2.symm

lemma windows_arc_center {r : ℕ} {s : Signed A} {X Y : (windows A K (r + 1)).V}
    (h : (windows A K (r + 1)).arc s X Y) : (windows A K r).arc s X.1.1 Y.1.1 := by
  have h1 := X.2.1 s
  rwa [h.1] at h1

lemma windows_supp_small {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hA : #(Signed A) ≤ τ) :
    ∀ r (x : (windows A K r).V), #((windows A K r).supp x) ≤ τ
  | 0, x => (mk_singleton x).le.trans (one_le_aleph0.trans hτ)
  | r + 1, _ => mk_union_le_of hτ (windows_supp_small hτ hA r _)
      (mk_iUnion_le_of hτ hA _ fun _ => windows_supp_small hτ hA r _)

/-! ## Cancellation -/

/-- A reduced walk of length equal to the radius ends at a name that is new in its first
direction. -/
lemma reduced_walk : ∀ (r : ℕ) (s : Signed A) (l : List (Signed A)), l.length = r →
    FreeGroup.IsReduced (s :: l) → ∀ X Y : (windows A K (r + 1)).V,
      Path (windows A K (r + 1)).arc X (s :: l) Y →
        root A K (r + 1) Y ∈ (windows A K r).fresh X.1.1 (X.1.2 s)
  | 0, s, [], _, _, X, Y, ⟨Z, h, hZ⟩ => by
    obtain rfl : Z = Y := hZ
    change Z.1.1 ∈ ({X.1.2 s} : Set K) \ {X.1.1}
    exact ⟨h.1.symm, fun h' => X.2.1 s (by rw [h.1]; exact Eq.symm h')⟩
  | r + 1, s, t :: l, hl, hred, X, Y, ⟨X', h, hp⟩ => by
    have h1 : Path (windows A K (r + 1)).arc X'.1.1 (t :: l) Y.1.1 :=
      hp.map (fun Z : (windows A K (r + 2)).V => Z.1.1) fun _ _ _ => windows_arc_center
    obtain ⟨hne, hred'⟩ := FreeGroup.isReduced_cons_cons.1 hred
    have h2 := reduced_walk r t l (by simpa using hl) hred' _ _ h1
    have h3 : (windows A K (r + 1)).arc s X.1.1 X'.1.1 := windows_arc_center h
    rw [h.1]
    have h4 : bar s ≠ t := by
      rintro rfl
      have := hne rfl
      simp [bar] at this
    have h5 : root A K (r + 1) Y.1.1 ∈ (windows A K (r + 1)).supp X'.1.1 :=
      Or.inr (mem_iUnion.2 ⟨t, h2.1⟩)
    refine ⟨h5, fun h6 => ?_⟩
    have h7 : root A K (r + 1) Y.1.1 ∉ (windows A K r).supp X.1.1.1.1 := fun h7 => by
      refine Set.disjoint_left.1 (X'.1.1.2.2 (bar s) t h4) ⟨?_, h2.2⟩ h2
      rw [h3.2.1]
      exact h7
    have h8 : root A K (r + 1) Y.1.1 ∉ (windows A K r).supp X.1.1.1.1 ∪
        (windows A K r).supp X'.1.1.1.1 := fun h => h.elim h7 h2.2
    exact Set.disjoint_left.1 h3.2.2 ⟨h6, h8⟩ ⟨h5, h8⟩

lemma path_center {r : ℕ} {l : List (Signed A)} {X Y : (windows A K (r + 1)).V}
    (h : Path (windows A K (r + 1)).arc X l Y) : Path (windows A K r).arc X.1.1 l Y.1.1 :=
  h.map (fun Z : (windows A K (r + 1)).V => Z.1.1) fun _ _ _ => windows_arc_center

/-- A closed walk of length at most the radius has a trivial word. -/
theorem closed_walk_trivial : ∀ (r : ℕ) (l : List (Signed A)), l.length ≤ r →
    ∀ X : (windows A K r).V, Path (windows A K r).arc X l X → FreeGroup.mk l = 1 := by
  intro r
  induction r with
  | zero =>
    intro l hl X _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
    rfl
  | succ r ih =>
    intro l hl X hp
    by_cases hred : FreeGroup.IsReduced l
    · rcases Nat.lt_or_ge l.length (r + 1) with h | h
      · exact ih l (Nat.lt_succ_iff.1 h) _ (path_center hp)
      · rcases l with _ | ⟨s, l⟩
        · rfl
        · have h1 := reduced_walk r s l (by simp at hl h; omega) hred X X hp
          exact absurd (root_mem r X.1.1) h1.2
    · rw [FreeGroup.isReduced_iff_not_step] at hred
      push Not at hred
      obtain ⟨l', hstep⟩ := hred
      have h1 : FreeGroup.mk l = FreeGroup.mk l' := Quot.sound hstep
      have h2 : l'.length + 2 = l.length := hstep.length
      have h3 : Path (windows A K r).arc X.1.1 l' X.1.1 := by
        cases hstep with
        | @not l₁ l₂ a b =>
          obtain ⟨Y, hp1, Y', h, Y'', h', hp2⟩ := Path.append.1 hp
          refine Path.append.2 ⟨Y.1.1, path_center hp1, ?_⟩
          have h4 : Y.1.1 = Y''.1.1 := by rw [← h'.1, ← h.2.1]; rfl
          rw [h4]
          exact path_center hp2
      rw [h1]
      exact ih l' (by omega) _ h3

/-! ## The window lemma -/

/-- The assertion proved by induction on the radius. Every window gets a color, every color a
direction, and every window a small forbidden set. There is an arc in the direction of the source
between windows of the same color, and the new names on both sides avoid the forbidden sets. -/
theorem windows_good (A : Type u) : ∀ (r : ℕ) (η : Cardinal.{u}), ℵ₀ ≤ η → #(Signed A) ≤ η →
    ∃ K : Type u, ∀ (C : Type u), #C ≤ η → ∀ (c : (windows A K r).V → C) (dir : C → A)
      (D : (windows A K r).V → Set K), (∀ x, #(D x) ≤ η) →
      ∃ x y, (windows A K r).arc (dir (c x), true) x y ∧ c y = c x ∧
        Disjoint ((windows A K r).fresh x y) (D x) ∧
        Disjoint ((windows A K r).fresh y x) (D y) := by
  classical
  intro r
  induction r with
  | zero =>
    intro η hη _
    refine ⟨Ini (Order.succ (Order.succ η)), fun C hC c dir D hD => ?_⟩
    have hreg : (Order.succ (Order.succ η)).IsRegular := isRegular_succ (hη.trans (Order.le_succ η))
    obtain ⟨b, hb⟩ := exists_big_fiber hreg (mk_ini _)
      (hC.trans_lt ((Order.lt_succ η).trans (Order.lt_succ _))) c
    obtain ⟨I, hI, hfree⟩ := exists_free_set (E := c ⁻¹' {b}) hη ((Order.lt_succ _).trans_eq hb.symm)
      (fun e => Subtype.val ⁻¹' D e.1) fun e =>
        (mk_preimage_of_injective _ _ Subtype.val_injective).trans (hD e.1)
    obtain ⟨x, y, hxy⟩ := (one_lt_iff_nontrivial.1 (one_lt_aleph0.trans_le (hη.trans hI.le))).exists_pair_ne
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    refine ⟨x.1.1, y.1.1, fun h => hne (Subtype.ext h), (y.1.2 : _ = b).trans (x.1.2 : _ = b).symm,
      ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨rfl, -⟩ h
      exact hfree _ x.2 _ y.2 hne h
    · rw [Set.disjoint_left]
      rintro _ ⟨rfl, -⟩ h
      exact hfree _ y.2 _ x.2 hne.symm h
  | succ r ih =>
    intro η hη hA
    let ρ := Order.succ η
    let τ := Order.succ ρ
    have hηρ : η ≤ ρ := Order.le_succ η
    have hρτ : ρ ≤ τ := Order.le_succ ρ
    have hρ : ℵ₀ ≤ ρ := hη.trans hηρ
    have hτ : ℵ₀ ≤ τ := hρ.trans hρτ
    let p : Cardinal.{u} := 2 ^ τ
    have hτp : τ ≤ p := (cantor τ).le
    have hp : ℵ₀ ≤ p := hτ.trans hτp
    have hpq : p ≤ 2 ^ p := (cantor p).le
    have hq : ℵ₀ ≤ (2 : Cardinal.{u}) ^ p := hp.trans hpq
    have hAp : #(Signed A) ≤ p := hA.trans (hηρ.trans (hρτ.trans hτp))
    obtain ⟨K, hK⟩ := ih (2 ^ p) hq (hAp.trans hpq)
    refine ⟨K, fun C hC c dir D hD => ?_⟩
    let L := windows A K r
    let M := windows A K (r + 1)
    have hsupp : ∀ x : L.V, #(L.supp x) ≤ η := windows_supp_small hη hA r
    have hsuppM : ∀ X : M.V, #(M.supp X) ≤ η := windows_supp_small hη hA (r + 1)
    -- the remaining new names, and the colors that can be achieved
    let rem : M.V → L.V → Set K := fun X y => M.supp X \ (L.supp X.1.1 ∪ L.supp y)
    let U : Signed A → L.V → L.V → Set C := fun s x y => {γ | ∀ N : Set K, #N ≤ ρ →
      ∃ X : M.V, X.1.1 = x ∧ X.1.2 s = y ∧ c X = γ ∧ Disjoint (rem X y) N}
    have hH : ∀ s x y, ∃ H : Set K, #H ≤ ρ ∧ ∀ X : M.V, X.1.1 = x → X.1.2 s = y →
        Disjoint (rem X y) H → c X ∈ U s x y := by
      intro s x y
      have h1 : ∀ γ : C, ∃ N : Set K, #N ≤ ρ ∧ (γ ∉ U s x y → ∀ X : M.V, X.1.1 = x →
          X.1.2 s = y → c X = γ → ¬ Disjoint (rem X y) N) := by
        intro γ
        by_cases h : γ ∈ U s x y
        · exact ⟨∅, by simp, fun h' => absurd h h'⟩
        · have h2 := h
          simp only [U, mem_ofPred_eq] at h2
          push Not at h2
          obtain ⟨N, hN, h3⟩ := h2
          exact ⟨N, hN, fun _ => h3⟩
      choose N hN1 hN2 using h1
      refine ⟨⋃ γ, N γ, mk_iUnion_le_of hρ (hC.trans hηρ) _ hN1, fun X hX1 hX2 hX3 => ?_⟩
      by_contra h
      exact hN2 _ h X hX1 hX2 rfl (hX3.mono_right (subset_iUnion N _))
    choose H hH1 hH2 using hH
    let type : Signed A → L.V → L.V → Set C × Set C := fun s x y => (U s x y, U (bar s) y x)
    have htype : ∀ s x y, type (bar s) y x = (type s x y).swap := fun s x y => by
      simp only [type, bar_bar, Prod.swap_prod_mk]
    let Cand : Signed A → L.V → Set C × Set C → L.V → Prop := fun s x π y =>
      L.arc s x y ∧ type s x y = π
    let Freq : Signed A → L.V → Set C × Set C → Prop := fun s x π => ∀ N : Set K, #N ≤ τ →
      ∃ y, Cand s x π y ∧ Disjoint (L.fresh x y) N
    have hhit : ∀ s x π, ∃ N : Set K, #N ≤ τ ∧
        (¬ Freq s x π → ∀ y, Cand s x π y → ¬ Disjoint (L.fresh x y) N) := by
      intro s x π
      by_cases h : Freq s x π
      · exact ⟨∅, by simp, fun h' => absurd h h'⟩
      · have h2 := h
        simp only [Freq] at h2
        push Not at h2
        obtain ⟨N, hN, h3⟩ := h2
        exact ⟨N, hN, fun _ => h3⟩
    choose N hN1 hN2 using hhit
    have hSC : #(Set C) ≤ p := by
      rw [mk_set]
      exact power_le_power_left two_ne_zero (hC.trans (hηρ.trans hρτ))
    have hSC2 : #(Set C × Set C) ≤ p := by
      rw [mk_prod, Cardinal.lift_id]
      exact mul_le_of_le hp hSC hSC
    -- a window where the same type is frequent in both slots of each direction
    obtain ⟨x, hx⟩ : ∃ x : L.V, ∀ a : A, ∃ π, Freq (a, true) x π ∧ Freq (a, false) x π.swap := by
      by_contra! hcon
      choose mark hmark using hcon
      let C' : Type u := (Signed A → Set (Set C × Set C)) × A
      have hC' : #C' ≤ 2 ^ p := by
        have h1 : #(Signed A → Set (Set C × Set C)) ≤ 2 ^ p := by
          rw [← power_def, mk_set, ← power_mul]
          exact power_le_power_left two_ne_zero (mul_le_of_le hp hSC2 hAp)
        have h2 : #A ≤ 2 ^ p := (mk_le_of_injective
          (f := fun a : A => ((a, true) : Signed A)) fun _ _ h => (Prod.ext_iff.1 h).1).trans
            (hAp.trans hpq)
        rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact mul_le_of_le hq h1 h2
      obtain ⟨x, y, harc, hc, hdx, hdy⟩ := hK C' hC' (fun x => (fun s => {π | Freq s x π}, mark x))
        Prod.snd (fun x => ⋃ i : Signed A × (Set C × Set C), N i.1 x i.2) fun x =>
          mk_iUnion_le_of hq (by
            rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
            exact mul_le_of_le hq (hAp.trans hpq) (hSC2.trans hpq)) _ fun i =>
              (hN1 _ _ _).trans (hτp.trans hpq)
      obtain ⟨hc1, hc2⟩ := Prod.ext_iff.1 hc
      have h1 : Freq (mark x, true) x (type (mark x, true) x y) := by
        by_contra h
        exact hN2 _ _ _ h y ⟨harc, rfl⟩ (hdx.mono_right (subset_iUnion
          (fun i : Signed A × (Set C × Set C) => N i.1 x i.2) (_, _)))
      have h2 : Freq (mark x, false) y (type (mark x, true) x y).swap := by
        by_contra h
        exact hN2 _ _ _ h x ⟨windows_arc_symm _ _ _ _ harc, htype (mark x, true) x y⟩
          (hdy.mono_right (subset_iUnion
            (fun i : Signed A × (Set C × Set C) => N i.1 y i.2) (_, _)))
      have h3 : Freq (mark x, false) x (type (mark x, true) x y).swap := by
        have h4 : {π | Freq (mark x, false) y π} = {π | Freq (mark x, false) x π} :=
          congrFun hc1 (mark x, false)
        have h5 : (type (mark x, true) x y).swap ∈ {π | Freq (mark x, false) y π} := h2
        rw [h4] at h5
        exact h5
      exact hmark x _ h1 h3
    choose π hπ1 hπ2 using hx
    let π' : Signed A → Set C × Set C := fun s => if s.2 then π s.1 else (π s.1).swap
    have hπ' : ∀ s, Freq s x (π' s) := by
      rintro ⟨a, _ | _⟩
      · exact hπ2 a
      · exact hπ1 a
    -- many lists with disjoint new names
    let E : Type u := Ini (Order.succ τ)
    have hES : #(E × Signed A) ≤ Order.succ τ := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ini]
      exact mul_le_of_le (hτ.trans (Order.le_succ τ)) le_rfl
        (hA.trans (hηρ.trans (hρτ.trans (Order.le_succ τ))))
    obtain ⟨y, hy1, hy2⟩ := exists_disjoint_choice hτ hES (fun e z => Cand e.2 x (π' e.2) z)
      (fun z => L.fresh x z) (fun z => (mk_le_mk_of_subset sdiff_subset).trans
        ((hsupp z).trans (hηρ.trans hρτ))) fun e => hπ' e.2
    obtain ⟨I, hI, hfree⟩ := exists_free_set (E := E) hρ (by rw [mk_ini]; exact Order.lt_succ _)
      (fun e => {e' | ∃ s t, ¬ Disjoint (L.fresh x (y (e', t))) (H s x (y (e, s)))}) (by
        intro e
        have h1 : #(⋃ s, H s x (y (e, s)) : Set K) ≤ ρ :=
          mk_iUnion_le_of hρ (hA.trans hηρ) _ fun s => hH1 _ _ _
        refine le_trans ?_ h1
        have h2 : ∀ e' : {e' | ∃ s t, ¬ Disjoint (L.fresh x (y (e', t))) (H s x (y (e, s)))},
            ∃ k : (⋃ s, H s x (y (e, s)) : Set K), ∃ t, k.1 ∈ L.fresh x (y (e'.1, t)) := by
          rintro ⟨e', s, t, h⟩
          obtain ⟨k, hk1, hk2⟩ := Set.not_disjoint_iff.1 h
          exact ⟨⟨k, mem_iUnion.2 ⟨s, hk2⟩⟩, t, hk1⟩
        choose k hk using h2
        refine mk_le_of_injective (f := k) fun e₁ e₂ h => Subtype.ext ?_
        by_contra hne
        obtain ⟨t₁, h1⟩ := hk e₁
        obtain ⟨t₂, h2⟩ := hk e₂
        rw [h] at h1
        exact Set.disjoint_left.1 (hy2 (e₁.1, t₁) (e₂.1, t₂)
          fun h' => hne (Prod.ext_iff.1 h').1) h1 h2)
    obtain ⟨σ⟩ : Nonempty (Signed A ↪ I) := (hA.trans (hηρ.trans hI.le))
    let z : Signed A → L.V := fun s => y ((σ s).1, s)
    have hz1 : ∀ s, Cand s x (π' s) (z s) := fun s => hy1 ((σ s).1, s)
    have hz2 : ∀ s t, s ≠ t → Disjoint (L.fresh x (z s)) (L.fresh x (z t)) := fun s t hst =>
      hy2 _ _ fun h => hst (Prod.ext_iff.1 h).2
    have hz3 : ∀ s t, s ≠ t → Disjoint (L.fresh x (z t)) (H s x (z s)) := by
      intro s t hst
      by_contra h
      exact hfree _ (σ s).2 _ (σ t).2 (fun h' => hst (σ.injective (Subtype.ext h'))) ⟨s, t, h⟩
    let X : M.V := ⟨(x, z), fun s => (hz1 s).1, hz2⟩
    have hXU : ∀ s, c X ∈ U s x (z s) := by
      intro s
      refine hH2 s x (z s) X rfl rfl ?_
      rw [Set.disjoint_left]
      rintro k ⟨hk1, hk2⟩ hk3
      rcases hk1 with hk1 | hk1
      · exact hk2 (Or.inl hk1)
      · obtain ⟨t, ht⟩ := mem_iUnion.1 hk1
        by_cases hst : s = t
        · subst hst
          exact hk2 (Or.inr ht)
        · exact Set.disjoint_left.1 (hz3 s t hst) ⟨ht, fun h => hk2 (Or.inl h)⟩ hk3
    let γ := c X
    let a : A := dir γ
    let w : L.V := z (a, true)
    have hw1 : γ ∈ U (a, true) x w := hXU (a, true)
    have hw2 : γ ∈ U (a, false) w x := by
      have h1 : type (a, true) x w = π a := (hz1 (a, true)).2
      have h2 : type (a, false) x (z (a, false)) = (π a).swap := (hz1 (a, false)).2
      have h3 : γ ∈ (type (a, false) x (z (a, false))).1 := hXU (a, false)
      rw [h2, ← h1] at h3
      exact h3
    -- many extensions on both sides
    let E' : Type u := Ini (Order.succ ρ)
    have hE' : #(E' × ULift.{u} Bool) ≤ Order.succ ρ := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ini]
      exact mul_le_of_le (hρ.trans (Order.le_succ ρ)) le_rfl
        ((lt_aleph0_of_finite _).le.trans (hρ.trans (Order.le_succ ρ)))
    let R : M.V → Set K := fun Z => M.supp Z \ (L.supp x ∪ L.supp w)
    obtain ⟨Z, hZ1, hZ2⟩ := exists_disjoint_choice hρ hE'
      (fun e Z => if e.2.down then Z.1.1 = x ∧ Z.1.2 (a, true) = w ∧ c Z = γ
        else Z.1.1 = w ∧ Z.1.2 (a, false) = x ∧ c Z = γ) R
      (fun Z => (mk_le_mk_of_subset sdiff_subset).trans ((hsuppM Z).trans hηρ)) (by
        rintro ⟨e, ⟨_ | _⟩⟩ N hN
        · obtain ⟨Z, h1, h2, h3, h4⟩ := hw2 N hN
          refine ⟨Z, ?_, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨h1, h2, h3⟩
          · simp only [rem, h1, union_comm (L.supp w)] at h4
            exact h4
        · obtain ⟨Z, h1, h2, h3, h4⟩ := hw1 N hN
          refine ⟨Z, ?_, ?_⟩
          · simp only [↓reduceIte]
            exact ⟨h1, h2, h3⟩
          · simp only [rem, h1] at h4
            exact h4)
    have hZt : ∀ e : E', (Z (e, ⟨true⟩)).1.1 = x ∧ (Z (e, ⟨true⟩)).1.2 (a, true) = w ∧
        c (Z (e, ⟨true⟩)) = γ := fun e => by simpa using hZ1 (e, ⟨true⟩)
    have hZf : ∀ e : E', (Z (e, ⟨false⟩)).1.1 = w ∧ (Z (e, ⟨false⟩)).1.2 (a, false) = x ∧
        c (Z (e, ⟨false⟩)) = γ := fun e => by simpa using hZ1 (e, ⟨false⟩)
    obtain ⟨J, hJ, hfree'⟩ := exists_free_set (E := E') hη (by rw [mk_ini]; exact Order.lt_succ _)
      (fun e => {e' | ∃ i j, ¬ Disjoint (R (Z (e', j))) (D (Z (e, i)))}) (by
        intro e
        have h1 : #(⋃ i, D (Z (e, i)) : Set K) ≤ η :=
          mk_iUnion_le_of hη ((lt_aleph0_of_finite _).le.trans hη) _ fun i => hD _
        refine le_trans ?_ h1
        have h2 : ∀ e' : {e' | ∃ i j, ¬ Disjoint (R (Z (e', j))) (D (Z (e, i)))},
            ∃ k : (⋃ i, D (Z (e, i)) : Set K), ∃ j, k.1 ∈ R (Z (e'.1, j)) := by
          rintro ⟨e', i, j, h⟩
          obtain ⟨k, hk1, hk2⟩ := Set.not_disjoint_iff.1 h
          exact ⟨⟨k, mem_iUnion.2 ⟨i, hk2⟩⟩, j, hk1⟩
        choose k hk using h2
        refine mk_le_of_injective (f := k) fun e₁ e₂ h => Subtype.ext ?_
        by_contra hne
        obtain ⟨t₁, h1⟩ := hk e₁
        obtain ⟨t₂, h2⟩ := hk e₂
        rw [h] at h1
        exact Set.disjoint_left.1 (hZ2 (e₁.1, t₁) (e₂.1, t₂)
          fun h' => hne (Prod.ext_iff.1 h').1) h1 h2)
    obtain ⟨⟨e, he⟩, ⟨e', he'⟩, hee⟩ := (one_lt_iff_nontrivial.1
      (one_lt_aleph0.trans_le (hη.trans hJ.le))).exists_pair_ne
    have hne : e ≠ e' := fun h => hee (Subtype.ext h)
    obtain ⟨p1, p2, p3⟩ := hZt e
    obtain ⟨q1, q2, q3⟩ := hZf e'
    have hx1 : L.supp x ∪ L.supp w ⊆ M.supp (Z (e, ⟨true⟩)) := by
      refine union_subset (fun k hk => Or.inl (by rwa [p1])) fun k hk => Or.inr ?_
      exact mem_iUnion.2 ⟨(a, true), by rwa [p2]⟩
    have hx2 : L.supp x ∪ L.supp w ⊆ M.supp (Z (e', ⟨false⟩)) := by
      refine union_subset (fun k hk => Or.inr ?_) fun k hk => Or.inl (by rwa [q1])
      exact mem_iUnion.2 ⟨(a, false), by rwa [q2]⟩
    refine ⟨Z (e, ⟨true⟩), Z (e', ⟨false⟩), ?_, q3.trans p3.symm, ?_, ?_⟩
    · rw [p3]
      refine ⟨p2.trans q1.symm, q2.trans p1.symm, ?_⟩
      have h1 := hZ2 (e, ⟨true⟩) (e', ⟨false⟩) fun h => hne (Prod.ext_iff.1 h).1
      have h2 : L.supp x ∪ L.supp w = L.supp (Z (e, ⟨true⟩)).1.1 ∪ L.supp (Z (e', ⟨false⟩)).1.1 := by
        rw [p1, q1]
      simp only [R, h2] at h1
      exact h1
    · by_contra h
      refine hfree' e he e' he' hne ⟨⟨true⟩, ⟨false⟩, fun h' => h (h'.mono_left ?_)⟩
      exact fun k hk => ⟨hk.1, fun h => hk.2 (hx1 h)⟩
    · by_contra h
      refine hfree' e' he' e he hne.symm ⟨⟨false⟩, ⟨true⟩, fun h' => h (h'.mono_left ?_)⟩
      exact fun k hk => ⟨hk.1, fun h => hk.2 (hx2 h)⟩

/-- **The window lemma for the recursively defined windows.** For every set `A` of directions, every
palette and every radius there is a set of names such that every coloring of the windows has a window
with an outgoing neighbor of its own color in each direction. -/
theorem exists_same_color (A C : Type u) (r : ℕ) : ∃ K : Type u, ∀ c : (windows A K r).V → C,
    ∃ x, ∀ a, ∃ y, (windows A K r).arc (a, true) x y ∧ c y = c x := by
  classical
  let η : Cardinal.{u} := max ℵ₀ (max #(Signed A) #(C × A))
  obtain ⟨K, hK⟩ := windows_good A r η (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨K, fun c => ?_⟩
  by_contra! hcon
  choose dir hdir using hcon
  obtain ⟨x, y, h1, h2, -⟩ := hK (C × A) ((le_max_right _ _).trans (le_max_right _ _))
    (fun x => (c x, dir x)) Prod.snd (fun _ => ∅) fun _ => by simp
  exact hdir x y h1 (Prod.ext_iff.1 h2).1

/-- For every set `A` of directions, every palette and every `r` there is a digraph with arcs in the
directions of `A` such that every coloring of its vertices has a vertex with an outgoing neighbor of
its own color in each direction, and such that the product of the letters along each closed walk of
length at most `r`, with inverses for the backward steps, is the identity of the free group on
`A`. -/
theorem exists_directions (A C : Type u) (r : ℕ) :
    ∃ (X : Type u) (arc : A → X → X → Prop),
      (∀ c : X → C, ∃ x, ∀ a, ∃ y, arc a x y ∧ c y = c x) ∧
      ∀ (l : List (A × Bool)) (x : X), l.length ≤ r →
        Path (fun s x y => if s.2 then arc s.1 x y else arc s.1 y x) x l x →
          FreeGroup.mk l = 1 := by
  obtain ⟨K, hK⟩ := exists_same_color A C r
  refine ⟨(windows A K r).V, fun a => (windows A K r).arc (a, true), hK,
    fun l x hl hp => closed_walk_trivial r l hl x (hp.map id ?_)⟩
  rintro ⟨a, _ | _⟩ x y h
  · exact windows_arc_symm r (a, true) y x (by simpa using h)
  · simpa using h

end Erdos596EdgeRamsey
