import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Gyárfás–Sumner for set-defined graph classes

Formalization of `results/gyarfas-sumner-set-defined/PROOF.md`.
-/

namespace GyarfasSumnerSetDefined

open Finset Classical
open scoped SimpleGraph

noncomputable section

universe u v

/-! ## Basic notions -/

/-- The cross-equality pattern `R(x,y) = {(i,j) : x i = y j}`. -/
def crossEq {ι : Type*} [Fintype ι] {L : Type*} (x y : ι → L) : Finset (ι × ι) :=
  univ.filter (fun p => x p.1 = y p.2)

theorem mem_crossEq {ι : Type*} [Fintype ι] {L : Type*} {x y : ι → L} {p : ι × ι} :
    p ∈ crossEq x y ↔ x p.1 = y p.2 := by
  simp [crossEq]

/-- A colouring of the vertices of `X` with `n` colours that is proper on `X`. -/
def ColorableOn {V : Type*} (G : SimpleGraph V) (X : Finset V) (n : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ X, c x < n) ∧ ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c x ≠ c y

section Colorings
variable {V : Type*} (G : SimpleGraph V)

variable {G} in
theorem ColorableOn.mono {X : Finset V} {n m : ℕ} (h : ColorableOn G X n) (hnm : n ≤ m) :
    ColorableOn G X m := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun x hx => lt_of_lt_of_le (hc x hx) hnm, hp⟩

variable {G} in
theorem ColorableOn.subset {X Y : Finset V} {n : ℕ} (h : ColorableOn G X n) (hYX : Y ⊆ X) :
    ColorableOn G Y n := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun x hx => hc x (hYX hx), fun x hx y hy => hp x (hYX hx) y (hYX hy)⟩

theorem colorableOn_of_noEdge {X : Finset V} (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    ColorableOn G X 1 :=
  ⟨fun _ => 0, fun _ _ => Nat.one_pos, fun x hx y hy hxy => (h x hx y hy hxy).elim⟩

theorem encode_inj {K a b a' b' : ℕ} (hb : b < K) (hb' : b' < K)
    (h : a * K + b = a' * K + b') : a = a' ∧ b = b' := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hb
  have h1 : (a * K + b) / K = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (a' * K + b') / K = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← h1, ← h2, h]
  subst ha
  exact ⟨rfl, by omega⟩

theorem encode_lt {K a b A : ℕ} (ha : a < A) (hb : b < K) : a * K + b < A * K := by
  have : (a + 1) * K ≤ A * K := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- Combining colourings of the parts of a partition. -/
theorem colorableOn_of_parts {X : Finset V} (p : V → ℕ) {a b : ℕ} (hp : ∀ x ∈ X, p x < a)
    (hparts : ∀ i, ColorableOn G (X.filter (fun x => p x = i)) b) :
    ColorableOn G X (a * b) := by
  choose c hc hcp using hparts
  refine ⟨fun x => p x * b + c (p x) x, ?_, ?_⟩
  · intro x hx
    exact encode_lt (hp x hx) (hc (p x) x (by simp [hx]))
  · intro x hx y hy hxy heq
    have hcx := hc (p x) x (by simp [hx])
    have hcy := hc (p y) y (by simp [hy])
    obtain ⟨h1, h2⟩ := encode_inj hcx hcy heq
    have hy' : y ∈ X.filter (fun z => p z = p x) := by simp [hy, h1]
    have hx' : x ∈ X.filter (fun z => p z = p x) := by simp [hx]
    apply hcp (p x) x hx' y hy' hxy
    rw [h2, h1]

theorem colorable_of_colorableOn_univ [Fintype V] {n : ℕ} (h : ColorableOn G univ n) :
    G.Colorable n := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨SimpleGraph.Coloring.mk (fun x => ⟨c x, hc x (mem_univ _)⟩)
    (fun {x y} hxy heq => hp x (mem_univ _) y (mem_univ _) hxy (by simpa using heq))⟩

end Colorings

/-! ## Maximal disjoint families and covering colourings -/

theorem exists_cover {α β : Type*} (Y : Finset α) (s : α → Finset β) (M k : ℕ)
    (hk : ∀ x ∈ Y, (s x).card ≤ k) (hne : ∀ x ∈ Y, (s x).Nonempty)
    (hno : ¬ ∃ T ⊆ Y, T.card = M ∧ (T : Set α).Pairwise (fun a b => Disjoint (s a) (s b))) :
    ∃ U : Finset β, U.card ≤ k * (M - 1) ∧ ∀ x ∈ Y, (s x ∩ U).Nonempty := by
  let 𝒯 := Y.powerset.filter (fun T : Finset α => (T : Set α).Pairwise (fun a b => Disjoint (s a) (s b)))
  have h𝒯 : (∅ : Finset α) ∈ 𝒯 := by simp [𝒯]
  obtain ⟨T, hT, hmax⟩ := 𝒯.exists_max_image Finset.card ⟨∅, h𝒯⟩
  simp only [𝒯, mem_filter, mem_powerset] at hT
  have hTM : T.card < M := by
    by_contra hc
    push Not at hc
    obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq hc
    exact hno ⟨T', hT'T.trans hT.1, hT'c, hT.2.mono hT'T⟩
  refine ⟨T.biUnion s, ?_, ?_⟩
  · calc (T.biUnion s).card ≤ ∑ x ∈ T, (s x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ T, k := sum_le_sum (fun x hx => hk x (hT.1 hx))
      _ = k * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ k * (M - 1) := Nat.mul_le_mul_left _ (by omega)
  · intro x hx
    by_cases hxT : x ∈ T
    · obtain ⟨b, hb⟩ := hne x hx
      exact ⟨b, mem_inter.2 ⟨hb, mem_biUnion.2 ⟨x, hxT, hb⟩⟩⟩
    · by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have hins : insert x T ∈ 𝒯 := by
        simp only [𝒯, mem_filter, mem_powerset, coe_insert]
        refine ⟨insert_subset hx hT.1, ?_⟩
        refine hT.2.insert ?_
        intro b hb _
        have hd : Disjoint (s x) (s b) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have : z ∈ s x ∩ T.biUnion s := mem_inter.2 ⟨hz1, mem_biUnion.2 ⟨b, hb, hz2⟩⟩
          rw [hcon] at this
          simp at this
        exact ⟨hd, hd.symm⟩
      have := hmax _ hins
      rw [card_insert_of_notMem hxT] at this
      omega

/-- The covering colouring used twice in the proof: inside every key class no `M` members have
pairwise disjoint label sets on `O`; then a bounded colouring exists such that two members of
one key class with the same colour share a label at the same position of `O`. -/
theorem cover_color {ι V L κ : Type*} [Fintype ι] (g : V → ι → L) (key : V → κ) (Y : Finset V)
    (O : Finset ι) (M : ℕ) (hO : O.Nonempty)
    (hno : ∀ x ∈ Y, ¬ ∃ T ⊆ Y, (∀ y ∈ T, key y = key x) ∧ T.card = M ∧
      (T : Set V).Pairwise (fun a b => Disjoint (O.image (g a)) (O.image (g b)))) :
    ∃ (cj : V → ι) (ci : V → ℕ), (∀ x ∈ Y, cj x ∈ O ∧ ci x < Fintype.card ι * (M - 1)) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, key x = key y → cj x = cj y → ci x = ci y →
        g x (cj x) = g y (cj x) := by
  have hU : ∀ k0 : κ, ∃ U : Finset L, U.card ≤ Fintype.card ι * (M - 1) ∧
      ∀ x ∈ Y, key x = k0 → (O.image (g x) ∩ U).Nonempty := by
    intro k0
    by_cases hk : ∃ x ∈ Y, key x = k0
    · obtain ⟨x0, hx0, hkx0⟩ := hk
      obtain ⟨U, hU1, hU2⟩ := exists_cover (Y.filter (fun y => key y = k0))
        (fun a => O.image (g a)) M (Fintype.card ι)
        (fun x _ => card_image_le.trans (card_le_univ _))
        (fun x _ => hO.image _)
        (by
          rintro ⟨T, hTY, hTc, hTd⟩
          apply hno x0 hx0
          refine ⟨T, fun y hy => (mem_filter.1 (hTY hy)).1, fun y hy => ?_, hTc, hTd⟩
          rw [hkx0]; exact (mem_filter.1 (hTY hy)).2)
      exact ⟨U, hU1, fun x hx hkx => hU2 x (by simp [hx, hkx])⟩
    · push Not at hk
      exact ⟨∅, by simp, fun x hx hkx => (hk x hx hkx).elim⟩
  choose U hUc hUm using hU
  let idx : κ → L → ℕ := fun k l => (U k).toList.idxOf l
  have hex : ∀ x ∈ Y, ∃ j ∈ O, g x j ∈ U (key x) := by
    intro x hx
    obtain ⟨l, hl⟩ := hUm (key x) x hx rfl
    rw [mem_inter, mem_image] at hl
    obtain ⟨⟨j, hj, rfl⟩, hl2⟩ := hl
    exact ⟨j, hj, hl2⟩
  let cj : V → ι := fun x =>
    if h : ∃ j ∈ O, g x j ∈ U (key x) then h.choose else hO.choose
  have hcj : ∀ x ∈ Y, cj x ∈ O ∧ g x (cj x) ∈ U (key x) := by
    intro x hx
    have h := hex x hx
    simp only [cj, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨cj, fun x => idx (key x) (g x (cj x)), ?_, ?_⟩
  · intro x hx
    refine ⟨(hcj x hx).1, ?_⟩
    have hm : g x (cj x) ∈ (U (key x)).toList := by
      rw [mem_toList]; exact (hcj x hx).2
    have := List.idxOf_lt_length_iff.2 hm
    rw [length_toList] at this
    exact lt_of_lt_of_le this (hUc _)
  · intro x hx y hy hk hj hi
    have hm : g x (cj x) ∈ (U (key x)).toList := by
      rw [mem_toList]; exact (hcj x hx).2
    simp only [idx] at hi
    rw [← hk, ← hj] at hi
    exact (List.idxOf_inj hm).1 hi

/-! ## Three colours for a fixed-point-free functional digraph -/

theorem three_color {U : Type*} (φ : U → U) (s : Finset U) (hφ : ∀ u ∈ s, φ u ≠ u) :
    ∃ κ : U → Fin 3, ∀ u ∈ s, φ u ∈ s → κ u ≠ κ (φ u) := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨fun _ => 0, by simp [hs]⟩
  -- a vertex of in-degree at most one
  have hlow : ∃ u0 ∈ s, (s.filter (fun v => φ v = u0)).card ≤ 1 := by
    by_contra hc
    push Not at hc
    have h1 := card_eq_sum_card_fiberwise (f := φ) (s := s.filter (fun v => φ v ∈ s)) (t := s)
      (by intro v hv; simp only [coe_filter, Set.mem_ofPred_eq] at hv; exact hv.2)
    have h2 : ∀ b ∈ s, ((s.filter (fun v => φ v ∈ s)).filter (fun a => φ a = b)) =
        s.filter (fun v => φ v = b) := by
      intro b hb
      ext v; simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hb⟩, h3⟩
    rw [sum_congr rfl (fun b hb => by rw [h2 b hb])] at h1
    have h3 : ∑ b ∈ s, 2 ≤ ∑ b ∈ s, (s.filter (fun v => φ v = b)).card :=
      sum_le_sum (fun b hb => hc b hb)
    have h4 : (s.filter (fun v => φ v ∈ s)).card ≤ s.card := card_filter_le _ _
    rw [sum_const, smul_eq_mul] at h3
    have h5 : 0 < s.card := hs.card_pos
    omega
  obtain ⟨u0, hu0, hdeg⟩ := hlow
  obtain ⟨κ0, hκ0⟩ := ih (s.erase u0) (erase_ssubset hu0)
    (fun u hu => hφ u (mem_of_mem_erase hu))
  let forb : Finset (Fin 3) := insert (κ0 (φ u0)) ((s.filter (fun v => φ v = u0)).image κ0)
  have hforb : forb.card < 3 := by
    have : forb.card ≤ 1 + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hdeg) 1)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ∉ forb := by
    by_contra h
    push Not at h
    have : (univ : Finset (Fin 3)) ⊆ forb := fun c _ => h c
    have := card_le_card this
    simp at this
    omega
  refine ⟨fun u => if u = u0 then c else κ0 u, ?_⟩
  intro u hu hφu
  by_cases h1 : u = u0
  · subst h1
    have hne : φ u ≠ u := hφ u hu
    simp only [hne, ↓reduceIte]
    intro h; apply hc; rw [h]; exact mem_insert_self _ _
  · by_cases h2 : φ u = u0
    · simp only [h1, h2, ↓reduceIte]
      intro h; apply hc; rw [← h]
      exact mem_insert_of_mem (mem_image.2 ⟨u, by simp [hu, h2], rfl⟩)
    · simp only [h1, h2, ↓reduceIte]
      exact hκ0 u (mem_erase.2 ⟨h1, hu⟩) (mem_erase.2 ⟨h2, hφu⟩)


/-! ## The setting: patterns, closures and the measure -/

section Setting

variable {ι V L : Type*} [Fintype ι] (G : SimpleGraph V) (g : V → ι → L)

/-- The cross-equality pattern of two vertices. -/
def pat (x y : V) : Finset (ι × ι) := crossEq (g x) (g y)

/-- The diagonal pattern on `S`. -/
def diag (S : Finset ι) : Finset (ι × ι) := S.image (fun i => (i, i))

/-- Agreement of two vertices on a set of positions. -/
def agree (S : Finset ι) (x y : V) : Prop := ∀ i ∈ S, g x i = g y i

/-- The closure operator `D_X`. -/
def clo (X : Finset V) (S : Finset ι) : Finset ι :=
  univ.filter (fun j => ∀ x ∈ X, ∀ y ∈ X, agree g S x y → g x j = g y j)

/-- The ordered edge patterns realized in `X`. -/
def pats (X : Finset V) : Finset (Finset (ι × ι)) :=
  ((X ×ˢ X).filter (fun q => G.Adj q.1 q.2)).image (fun q => pat g q.1 q.2)

/-- The decreasing integer `m(X)`. -/
def meas (X : Finset V) : ℕ :=
  (pats G g X).card + ∑ S : Finset ι, (Fintype.card ι - (clo g X S).card)

/-- No edge of `X` has the diagonal pattern on `S`. -/
def NoDiag (X : Finset V) (S : Finset ι) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → pat g x y ≠ diag S

variable {G g}

theorem mem_pat {x y : V} {p : ι × ι} : p ∈ pat g x y ↔ g x p.1 = g y p.2 := mem_crossEq

omit [Fintype ι] in
theorem mem_diag {S : Finset ι} {p : ι × ι} : p ∈ diag S ↔ p.1 ∈ S ∧ p.1 = p.2 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact ⟨hi, rfl⟩
  · rintro ⟨h1, h2⟩
    exact mem_image.2 ⟨p.1, h1, Prod.ext rfl h2⟩

theorem mem_pats {X : Finset V} {R : Finset (ι × ι)} :
    R ∈ pats G g X ↔ ∃ x ∈ X, ∃ y ∈ X, G.Adj x y ∧ pat g x y = R := by
  simp only [pats, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩

theorem mem_clo {X : Finset V} {S : Finset ι} {j : ι} :
    j ∈ clo g X S ↔ ∀ x ∈ X, ∀ y ∈ X, agree g S x y → g x j = g y j := by
  simp [clo]

theorem subset_clo (X : Finset V) (S : Finset ι) : S ⊆ clo g X S := by
  intro j hj
  rw [mem_clo]
  intro x _ y _ h
  exact h j hj

omit [Fintype ι] in
theorem agree_mono {S T : Finset ι} {x y : V} (h : agree g T x y) (hST : S ⊆ T) :
    agree g S x y := fun i hi => h i (hST hi)

theorem agree_clo {X : Finset V} {S : Finset ι} {x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (h : agree g S x y) : agree g (clo g X S) x y := fun _ hj => mem_clo.1 hj x hx y hy h

theorem clo_mono (X : Finset V) {S T : Finset ι} (hST : S ⊆ T) : clo g X S ⊆ clo g X T := by
  intro j hj
  rw [mem_clo] at hj ⊢
  intro x hx y hy h
  exact hj x hx y hy (agree_mono h hST)

theorem clo_idem (X : Finset V) (S : Finset ι) : clo g X (clo g X S) ⊆ clo g X S := by
  intro j hj
  rw [mem_clo] at hj ⊢
  intro x hx y hy h
  exact hj x hx y hy (agree_clo hx hy h)

theorem clo_anti {W X : Finset V} (hWX : W ⊆ X) (S : Finset ι) : clo g X S ⊆ clo g W S := by
  intro j hj
  rw [mem_clo] at hj ⊢
  intro x hx y hy h
  exact hj x (hWX hx) y (hWX hy) h

theorem pats_mono {W X : Finset V} (hWX : W ⊆ X) : pats G g W ⊆ pats G g X := by
  intro R hR
  obtain ⟨x, hx, y, hy, h1, h2⟩ := mem_pats.1 hR
  exact mem_pats.2 ⟨x, hWX hx, y, hWX hy, h1, h2⟩

theorem meas_lt {W X : Finset V} (hWX : W ⊆ X)
    (h : (∃ R ∈ pats G g X, R ∉ pats G g W) ∨ (∃ S j, j ∈ clo g W S ∧ j ∉ clo g X S)) :
    meas G g W < meas G g X := by
  unfold meas
  have hp : (pats G g W).card ≤ (pats G g X).card := card_le_card (pats_mono hWX)
  have hs : ∀ S ∈ (univ : Finset (Finset ι)),
      Fintype.card ι - (clo g W S).card ≤ Fintype.card ι - (clo g X S).card := by
    intro S _
    have := card_le_card (clo_anti (g := g) hWX S)
    omega
  rcases h with ⟨R, hRX, hRW⟩ | ⟨S, j, hjW, hjX⟩
  · have : (pats G g W).card < (pats G g X).card :=
      card_lt_card ⟨pats_mono hWX, fun hsub => hRW (hsub hRX)⟩
    have := sum_le_sum hs
    omega
  · have hlt : ∑ S : Finset ι, (Fintype.card ι - (clo g W S).card) <
        ∑ S : Finset ι, (Fintype.card ι - (clo g X S).card) := by
      apply sum_lt_sum hs
      refine ⟨S, mem_univ _, ?_⟩
      have h1 : (clo g X S).card < (clo g W S).card :=
        card_lt_card ⟨clo_anti hWX S, fun hsub => hjX (hsub hjW)⟩
      have h2 : (clo g W S).card ≤ Fintype.card ι := card_le_univ _
      omega
    omega

theorem meas_le (X : Finset V) :
    meas G g X ≤ 2 ^ (Fintype.card ι * Fintype.card ι) + 2 ^ Fintype.card ι * Fintype.card ι := by
  unfold meas
  have h1 : (pats G g X).card ≤ 2 ^ (Fintype.card ι * Fintype.card ι) := by
    have := card_le_univ (pats G g X)
    rw [Fintype.card_finset, Fintype.card_prod] at this
    exact this
  have h2 : ∑ S : Finset ι, (Fintype.card ι - (clo g X S).card) ≤
      ∑ _S : Finset ι, Fintype.card ι := sum_le_sum (fun _ _ => Nat.sub_le _ _)
  rw [sum_const, card_univ, Fintype.card_finset, smul_eq_mul] at h2
  omega

theorem pats_nonempty {X : Finset V} {x y : V} (hx : x ∈ X) (hy : y ∈ X) (h : G.Adj x y) :
    (pats G g X).Nonempty := ⟨_, mem_pats.2 ⟨x, hx, y, hy, h, rfl⟩⟩

/-! ## Separating the diagonal patterns -/

theorem pat_eq_diag {S : Finset ι} {x y : V} (hx : Function.Injective (g x))
    (hy : Function.Injective (g y)) (hag : agree g S x y)
    (hdis : Disjoint ((univ \ S).image (g x)) ((univ \ S).image (g y))) :
    pat g x y = diag S := by
  ext ⟨i, j⟩
  rw [mem_pat, mem_diag]
  constructor
  · intro h
    by_cases hi : i ∈ S
    · refine ⟨hi, hy ?_⟩
      simp only at h ⊢
      rw [← h, hag i hi]
    · exfalso
      by_cases hj : j ∈ S
      · have : g x i = g x j := by simp only at h; rw [h, hag j hj]
        have := hx this
        subst this
        exact hi hj
      · simp only at h
        exact Finset.disjoint_left.1 hdis (mem_image.2 ⟨i, by simp [hi], rfl⟩)
          (mem_image.2 ⟨j, by simp [hj], h.symm⟩)
  · rintro ⟨hi, hij⟩
    simp only at hi hij
    subst hij
    exact hag i hi

theorem diag_partition (P : Finset (ι × ι) → Prop) (X : Finset V)
    (hinj : ∀ x ∈ X, Function.Injective (g x))
    (hadj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (w : ℕ) (hw : G.CliqueFree (w + 1)) (S : Finset ι) (hS : S ≠ univ) :
    ∃ p : V → ℕ, (∀ x ∈ X, p x < Fintype.card ι * (Fintype.card ι * w)) ∧
      ∀ x ∈ X, ∀ y ∈ X, p x = p y → G.Adj x y → pat g x y ≠ diag S := by
  have hO : (univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hS
    rw [sdiff_eq_empty_iff_subset] at h
    exact eq_univ_of_forall (fun i => h (mem_univ i))
  by_cases hP : P (diag S)
  · let key : V → ι → Option L := fun x i => if i ∈ S then some (g x i) else none
    have hkey : ∀ x y, key x = key y ↔ agree g S x y := by
      intro x y
      constructor
      · intro h i hi
        have := congrFun h i
        simp only [key, hi, ↓reduceIte, Option.some.injEq] at this
        exact this
      · intro h
        funext i
        by_cases hi : i ∈ S
        · simp [key, hi, h i hi]
        · simp [key, hi]
    obtain ⟨cj, ci, hc, hcg⟩ := cover_color g key X (univ \ S) (w + 1) hO (by
      rintro x hx ⟨T, hTX, hTk, hTc, hTd⟩
      apply hw T
      refine ⟨?_, hTc⟩
      intro a ha b hb hab
      have hag : agree g S a b := (hkey a b).1 ((hTk a ha).trans (hTk b hb).symm)
      rw [hadj a (hTX ha) b (hTX hb) hab,
        pat_eq_diag (hinj a (hTX ha)) (hinj b (hTX hb)) hag (hTd ha hb hab)]
      exact hP)
    simp only [Nat.add_sub_cancel] at hc hcg
    refine ⟨fun x => (Fintype.equivFin ι (cj x)).val * (Fintype.card ι * w) + ci x, ?_, ?_⟩
    · intro x hx
      exact encode_lt (Fin.isLt _) (hc x hx).2
    · intro x hx y hy hxy _ hpat
      obtain ⟨h1, h2⟩ := encode_inj (hc x hx).2 (hc y hy).2 hxy
      have hj : cj x = cj y := (Fintype.equivFin ι).injective (Fin.ext h1)
      by_cases hag : agree g S x y
      · have := hcg x hx y hy ((hkey x y).2 hag) hj h2
        have hmem : (cj x, cj x) ∈ pat g x y := mem_pat.2 this
        rw [hpat, mem_diag] at hmem
        exact (mem_sdiff.1 (hc x hx).1).2 hmem.1
      · apply hag
        intro i hi
        have : (i, i) ∈ pat g x y := by rw [hpat, mem_diag]; exact ⟨hi, rfl⟩
        exact mem_pat.1 this
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x hx
      have hw1 : 1 ≤ w := by
        rcases Nat.eq_zero_or_pos w with h0 | h0
        · subst h0
          exact ((SimpleGraph.cliqueFree_one.1 hw).false x).elim
        · exact h0
      have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨hO.choose⟩
      simp only
      exact Nat.mul_pos hn (Nat.mul_pos hn hw1)
    · intro x hx y hy _ hxy hpat
      rw [hadj x hx y hy hxy.ne, hpat] at hxy
      exact hP hxy

theorem stage1 (P : Finset (ι × ι) → Prop) (X0 : Finset V)
    (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (w : ℕ) (hw : G.CliqueFree (w + 1)) (b : ℕ) :
    ∀ 𝒮 : Finset (Finset ι), (∀ S ∈ 𝒮, S ≠ univ) → ∀ X ⊆ X0,
      (∀ X' ⊆ X, (∀ S ∈ 𝒮, NoDiag G g X' S) → ColorableOn G X' b) →
      ColorableOn G X ((Fintype.card ι * (Fintype.card ι * w)) ^ 𝒮.card * b) := by
  intro 𝒮
  induction 𝒮 using Finset.induction_on with
  | empty =>
    intro _ X _ h
    simpa using h X subset_rfl (by simp)
  | insert S 𝒮 hS ih =>
    intro hprop X hX h
    obtain ⟨p, hp, hpd⟩ := diag_partition P X (fun x hx => hinj x (hX hx))
      (fun x hx y hy => hadj x (hX hx) y (hX hy)) w hw S (hprop S (mem_insert_self _ _))
    rw [card_insert_of_notMem hS, pow_succ, mul_comm _ (Fintype.card ι * (Fintype.card ι * w)),
      mul_assoc]
    apply colorableOn_of_parts G p hp
    intro i
    apply ih (fun S' hS' => hprop S' (mem_insert_of_mem hS')) _
      ((filter_subset _ _).trans hX)
    intro X' hX' hnd
    apply h X' (hX'.trans (filter_subset _ _))
    intro S' hS'
    rcases mem_insert.1 hS' with rfl | hS'
    · intro x hx y hy hxy
      have hx' := mem_filter.1 (hX' hx)
      have hy' := mem_filter.1 (hX' hy)
      exact hpd x hx'.1 y hy'.1 (hx'.2.trans hy'.2.symm) hxy
    · exact hnd S' hS'

end Setting

/-! ## Ordered trees -/

/-- The tree on `Fin t` in which every `k > 0` is joined to its parent `par k < k`. -/
def treeGraph (t : ℕ) (par : ℕ → ℕ) : SimpleGraph (Fin t) :=
  SimpleGraph.fromRel (fun j k : Fin t => 0 < k.1 ∧ par k.1 = j.1)

theorem treeGraph_adj_of_lt {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, 0 < k → k < t → par k < k)
    {j k : Fin t} (hjk : j.1 < k.1) : (treeGraph t par).Adj j k ↔ par k.1 = j.1 := by
  simp only [treeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (⟨_, h⟩ | ⟨hj, h⟩)⟩
    · exact h
    · have := hpar j.1 hj j.2
      omega
  · intro h
    refine ⟨fun h' => by rw [h'] at hjk; omega, Or.inl ⟨by omega, h⟩⟩

/-! ## Auxiliary counting lemmas -/

theorem card_image_le_of_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (Y : Finset α) (f : α → β) (r : α → γ)
    (h : ∀ a ∈ Y, ∀ a' ∈ Y, r a = r a' → f a = f a') : (Y.image f).card ≤ (Y.image r).card := by
  rcases Y.eq_empty_or_nonempty with hY | ⟨a0, ha0⟩
  · simp [hY]
  apply card_le_card_of_surjOn
    (fun c => if hc : ∃ a ∈ Y, r a = c then f hc.choose else f a0)
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (by simpa using hb)
  refine ⟨r a, by simp only [coe_image, Set.mem_image, mem_coe]; exact ⟨a, ha, rfl⟩, ?_⟩
  have hc : ∃ a' ∈ Y, r a' = r a := ⟨a, ha, rfl⟩
  simp only [hc, ↓reduceDIte]
  exact h _ hc.choose_spec.1 _ ha hc.choose_spec.2

theorem exists_disjoint_of_card {α β : Type*} (T : Finset α) (s : α → Finset β) (E : Finset β)
    (hpw : (T : Set α).Pairwise (fun a b => Disjoint (s a) (s b))) (hc : E.card < T.card) :
    ∃ y ∈ T, Disjoint (s y) E := by
  by_contra h
  push Not at h
  have h' : ∀ y ∈ T, ∃ l, l ∈ s y ∧ l ∈ E := fun y hy => Finset.not_disjoint_iff.1 (h y hy)
  have : Nonempty β := by
    obtain ⟨y, hy⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hc)
    obtain ⟨l, _⟩ := h' y hy
    exact ⟨l⟩
  choose! l hl using h'
  have : T.card ≤ E.card := by
    apply card_le_card_of_injOn l
    · intro y hy; exact (hl y hy).2
    · intro y1 hy1 y2 hy2 heq
      by_contra hne
      exact Finset.disjoint_left.1 (hpw hy1 hy2 hne) (hl y1 hy1).1 (heq ▸ (hl y2 hy2).1)
  omega

/-! ## The tree-growing step -/

section Tree

variable {ι V L : Type*} [Fintype ι] (G : SimpleGraph V) (g : V → ι → L)

/-- Target positions of a pattern. -/
def tgt (R : Finset (ι × ι)) : Finset ι := R.image Prod.snd

/-- `y` lies in the fibre `β(y) = α(x)`. -/
def Fits (R : Finset (ι × ι)) (x y : V) : Prop := ∀ q ∈ R, g x q.1 = g y q.2

/-- Labels of `y` outside `Q`. -/
def outL (Q : Finset ι) (y : V) : Finset L := (univ \ Q).image (g y)

/-- All labels of `y`. -/
def labels (y : V) : Finset L := univ.image (g y)

/-- The fibre of `y` (agreement on `B`) in `Z` is rich. -/
def RichF (B Q : Finset ι) (M : ℕ) (Z : Finset V) (y : V) : Prop :=
  ∃ T ⊆ Z, (∀ y' ∈ T, agree g B y y') ∧ T.card = M ∧
    (T : Set V).Pairwise (fun a b => Disjoint (outL g Q a) (outL g Q b))

/-- The nested layers `Z_i`. -/
def Zs (X : Finset V) (R : Finset (ι × ι)) (M : ℕ) : ℕ → Finset V
  | 0 => X
  | i + 1 => (Zs X R M i).filter (fun x => ∃ y ∈ Zs X R M i, G.Adj x y ∧ pat g x y = R ∧
      RichF g (tgt R) (clo g X (tgt R)) M (Zs X R M i) y)

/-- Anticipated labels at the determined positions of any future child. -/
def Ant (X : Finset V) (R : Finset (ι × ι)) (x : V) : Finset L :=
  if h : ∃ y ∈ X, Fits g R x y then (clo g X (tgt R)).image (g h.choose) else ∅

/-- The set `E` before step `k`. -/
def Eset (X : Finset V) (R : Finset (ι × ι)) (e : ℕ → V) (k : ℕ) : Finset L :=
  (range k).biUnion (fun m => labels g (e m) ∪ Ant g X R (e m))

/-- Position `b` is determined by the positions in `S` on `X`. -/
def DetS (X : Finset V) (b : ι) (S : Finset ι) : Prop :=
  ∀ y ∈ X, ∀ y' ∈ X, agree g S y y' → g y b = g y' b

/-- The enlarged forbidden set `E⁺`. -/
def Eplus (X : Finset V) (b : ι) (E : Finset L) : Finset L :=
  E ∪ (univ.filter (fun S => DetS g X b S)).biUnion
    (fun S => (X.filter (fun y => ∀ l ∈ S, g y l ∈ E)).image (fun y => g y b))

/-- The choice condition for the vertex number `k`. -/
def Choice (X : Finset V) (R : Finset (ι × ι)) (b : ι) (par : ℕ → ℕ) (e : ℕ → V) (k : ℕ) :
    Prop :=
  Fits g R (e (par k)) (e k) ∧ ∀ j ∉ clo g X (tgt R), g (e k) j ∉ Eplus g X b (Eset g X R e k)

/-- The first `n` vertices have been placed correctly. -/
def Good (X : Finset V) (R : Finset (ι × ι)) (M : ℕ) (b : ι) (t : ℕ) (par : ℕ → ℕ) (n : ℕ)
    (e : ℕ → V) : Prop :=
  ∀ k < n, e k ∈ Zs G g X R M (t - k) ∧ (0 < k → Choice g X R b par e k)

/-- The richness threshold. -/
def Mval (n t : ℕ) : ℕ := 2 * n * t + 2 ^ n * (2 * n * t + 1) ^ n + 1

variable {G g}

omit [Fintype ι] in
theorem mem_tgt {R : Finset (ι × ι)} {l : ι} : l ∈ tgt R ↔ ∃ i, (i, l) ∈ R := by
  simp [tgt]

theorem Zs_succ_subset (X : Finset V) (R : Finset (ι × ι)) (M i : ℕ) :
    Zs G g X R M (i + 1) ⊆ Zs G g X R M i := filter_subset _ _

theorem Zs_anti (X : Finset V) (R : Finset (ι × ι)) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    Zs G g X R M j ⊆ Zs G g X R M i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih => exact (Zs_succ_subset X R M j).trans ih

theorem Zs_subset (X : Finset V) (R : Finset (ι × ι)) (M i : ℕ) : Zs G g X R M i ⊆ X :=
  Zs_anti X R M (Nat.zero_le i)

theorem mem_Zs_succ {X : Finset V} {R : Finset (ι × ι)} {M i : ℕ} {x : V} :
    x ∈ Zs G g X R M (i + 1) ↔ x ∈ Zs G g X R M i ∧ ∃ y ∈ Zs G g X R M i, G.Adj x y ∧
      pat g x y = R ∧ RichF g (tgt R) (clo g X (tgt R)) M (Zs G g X R M i) y := by
  simp [Zs]

omit [Fintype ι] in
theorem fits_of_pat {R : Finset (ι × ι)} {x y : V} [Fintype ι] (h : pat g x y = R) :
    Fits g R x y := by
  intro q hq
  rw [← h] at hq
  exact mem_pat.1 hq

omit [Fintype ι] in
theorem agree_of_fits {R : Finset (ι × ι)} {x y y' : V} (h : Fits g R x y) (h' : Fits g R x y') :
    agree g (tgt R) y y' := by
  intro l hl
  obtain ⟨i, hi⟩ := mem_tgt.1 hl
  rw [← h (i, l) hi, h' (i, l) hi]

omit [Fintype ι] in
theorem fits_of_agree {R : Finset (ι × ι)} {x y y' : V} (h : Fits g R x y)
    (h' : agree g (tgt R) y y') : Fits g R x y' := by
  intro q hq
  rw [h q hq]
  exact h' q.2 (mem_tgt.2 ⟨q.1, hq⟩)

theorem ant_spec {X : Finset V} {R : Finset (ι × ι)} {x y : V} (hy : y ∈ X) (hf : Fits g R x y)
    {l : ι} (hl : l ∈ clo g X (tgt R)) : g y l ∈ Ant g X R x := by
  have h : ∃ y ∈ X, Fits g R x y := ⟨y, hy, hf⟩
  simp only [Ant, h, ↓reduceDIte]
  refine mem_image.2 ⟨l, hl, ?_⟩
  have hag := agree_clo h.choose_spec.1 hy (agree_of_fits h.choose_spec.2 hf)
  exact hag l hl

theorem card_Ant (X : Finset V) (R : Finset (ι × ι)) (x : V) :
    (Ant g X R x).card ≤ Fintype.card ι := by
  unfold Ant
  split
  · exact card_image_le.trans (card_le_univ _)
  · simp

theorem card_labels (y : V) : (labels g y).card ≤ Fintype.card ι :=
  card_image_le.trans (by simp)

theorem card_Eset (X : Finset V) (R : Finset (ι × ι)) (e : ℕ → V) (k : ℕ) :
    (Eset g X R e k).card ≤ 2 * Fintype.card ι * k := by
  unfold Eset
  calc _ ≤ ∑ m ∈ range k, (labels g (e m) ∪ Ant g X R (e m)).card := card_biUnion_le
    _ ≤ ∑ _m ∈ range k, 2 * Fintype.card ι := by
        apply sum_le_sum
        intro m _
        have := card_union_le (labels g (e m)) (Ant g X R (e m))
        have := card_labels (g := g) (e m)
        have := card_Ant (g := g) X R (e m)
        omega
    _ = 2 * Fintype.card ι * k := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

theorem labels_subset_Eset {X : Finset V} {R : Finset (ι × ι)} {e : ℕ → V} {m k : ℕ}
    (hmk : m < k) : labels g (e m) ⊆ Eset g X R e k := by
  intro l hl
  exact mem_biUnion.2 ⟨m, mem_range.2 hmk, mem_union_left _ hl⟩

theorem Ant_subset_Eset {X : Finset V} {R : Finset (ι × ι)} {e : ℕ → V} {m k : ℕ}
    (hmk : m < k) : Ant g X R (e m) ⊆ Eset g X R e k := by
  intro l hl
  exact mem_biUnion.2 ⟨m, mem_range.2 hmk, mem_union_right _ hl⟩

theorem mem_labels (y : V) (i : ι) : g y i ∈ labels g y := mem_image.2 ⟨i, mem_univ _, rfl⟩

theorem Eset_congr {X : Finset V} {R : Finset (ι × ι)} {e e' : ℕ → V} {k : ℕ}
    (h : ∀ m < k, e m = e' m) : Eset g X R e k = Eset g X R e' k := by
  unfold Eset
  apply biUnion_congr rfl
  intro m hm
  rw [h m (mem_range.1 hm)]

theorem subset_Eplus (X : Finset V) (b : ι) (E : Finset L) : E ⊆ Eplus g X b E :=
  subset_union_left

theorem mem_Eplus_of_det {X : Finset V} {b : ι} {E : Finset L} {S : Finset ι}
    (hS : DetS g X b S) {y : V} (hy : y ∈ X) (hE : ∀ l ∈ S, g y l ∈ E) :
    g y b ∈ Eplus g X b E := by
  apply mem_union_right
  refine mem_biUnion.2 ⟨S, by simp [hS], mem_image.2 ⟨y, mem_filter.2 ⟨hy, hE⟩, rfl⟩⟩

theorem card_det_image (X : Finset V) (b : ι) (S : Finset ι) (hS : DetS g X b S) (E : Finset L) :
    ((X.filter (fun y => ∀ l ∈ S, g y l ∈ E)).image (fun y => g y b)).card ≤
      (E.card + 1) ^ Fintype.card ι := by
  set Yf := X.filter (fun y => ∀ l ∈ S, g y l ∈ E)
  let r : V → ι → Option L := fun y l => if l ∈ S then some (g y l) else none
  have h1 : (Yf.image (fun y => g y b)).card ≤ (Yf.image r).card := by
    apply card_image_le_of_factor
    intro y hy y' hy' hr
    apply hS y (mem_filter.1 hy).1 y' (mem_filter.1 hy').1
    intro l hl
    have := congrFun hr l
    simp only [r, hl, ↓reduceIte, Option.some.injEq] at this
    exact this
  have h2 : Yf.image r ⊆ Fintype.piFinset (fun _ : ι => insert none (E.image some)) := by
    intro f hf
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro l
    by_cases hl : l ∈ S
    · simp only [r, hl, ↓reduceIte]
      exact mem_insert_of_mem (mem_image.2 ⟨g y l, (mem_filter.1 hy).2 l hl, rfl⟩)
    · simp only [r, hl, ↓reduceIte]
      exact mem_insert_self _ _
  have h3 := card_le_card h2
  rw [Fintype.card_piFinset, prod_const, card_univ] at h3
  have h4 : (insert none (E.image some)).card ≤ E.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  exact h1.trans (h3.trans (Nat.pow_le_pow_left h4 _))

theorem card_Eplus (X : Finset V) (b : ι) (E : Finset L) :
    (Eplus g X b E).card ≤ E.card + 2 ^ Fintype.card ι * (E.card + 1) ^ Fintype.card ι := by
  unfold Eplus
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _S ∈ univ.filter (fun S => DetS g X b S), (E.card + 1) ^ Fintype.card ι := by
        apply sum_le_sum
        intro S hS
        exact card_det_image X b S (mem_filter.1 hS).2 E
    _ ≤ 2 ^ Fintype.card ι * (E.card + 1) ^ Fintype.card ι := by
        rw [sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        have := card_le_univ (univ.filter (fun S : Finset ι => DetS g X b S))
        rw [Fintype.card_finset] at this
        exact this

/-! ### Fixed labels and reconstruction -/

theorem fixed_labels {X : Finset V} {R : Finset (ι × ι)} {x y0 y : V} (hy0 : y0 ∈ X) (hy : y ∈ X)
    (hp0 : pat g x y0 = R) (hf : Fits g R x y)
    (hout : ∀ j ∉ clo g X (tgt R), g y j ∉ labels g x) : pat g x y = R := by
  have hag : agree g (clo g X (tgt R)) y y0 :=
    agree_clo hy hy0 (agree_of_fits hf (fits_of_pat hp0))
  ext ⟨i, j⟩
  rw [mem_pat]
  by_cases hj : j ∈ clo g X (tgt R)
  · simp only
    rw [hag j hj, ← hp0, mem_pat]
  · simp only
    constructor
    · intro h
      exact (hout j hj (h ▸ mem_labels x i)).elim
    · intro h
      exact (hj (subset_clo X (tgt R) (mem_tgt.2 ⟨i, h⟩))).elim

theorem reconstruct {X : Finset V} {R : Finset (ι × ι)}
    (hmin : ∀ R' ∈ pats G g X, (clo g X (tgt R)).card ≤ (clo g X (tgt R')).card)
    {z y : V} (hz : z ∈ X) (hy : y ∈ X) (hzy : G.Adj z y)
    (hsh : ∀ i l, g z i = g y l → l ∈ clo g X (tgt R)) {b : ι} (hb : b ∈ tgt R) :
    DetS g X b (tgt (pat g z y)) := by
  have hS : tgt (pat g z y) ⊆ clo g X (tgt R) := by
    intro l hl
    obtain ⟨i, hi⟩ := mem_tgt.1 hl
    exact hsh i l (mem_pat.1 hi)
  have h1 : clo g X (tgt (pat g z y)) ⊆ clo g X (tgt R) :=
    (clo_mono X hS).trans (clo_idem X (tgt R))
  have h2 := hmin _ (mem_pats.2 ⟨z, hz, y, hy, hzy, rfl⟩)
  have h3 : clo g X (tgt (pat g z y)) = clo g X (tgt R) := eq_of_subset_of_card_le h1 h2
  have hb' : b ∈ clo g X (tgt (pat g z y)) := by
    rw [h3]; exact subset_clo X (tgt R) hb
  intro y1 hy1 y2 hy2 hag
  exact mem_clo.1 hb' y1 hy1 y2 hy2 hag

end Tree

section TreeMain

variable {ι V L : Type*} [Fintype ι] {G : SimpleGraph V} {g : V → ι → L}
  {P : Finset (ι × ι) → Prop} {X0 X : Finset V} {R : Finset (ι × ι)} {M : ℕ} {a b : ι}
  {t : ℕ} {par : ℕ → ℕ}

theorem good_mem {n : ℕ} {e : ℕ → V} (h : Good G g X R M b t par n e) {k : ℕ} (hk : k < n) :
    e k ∈ X :=
  Zs_subset X R M _ (h k hk).1

theorem good_parent (hpar : ∀ k, 0 < k → k < t → par k < k) {e : ℕ → V}
    (hgood : Good G g X R M b t par t e) {k : ℕ} (hk0 : 0 < k) (hk : k < t) :
    ∃ y0 ∈ X, G.Adj (e (par k)) y0 ∧ pat g (e (par k)) y0 = R := by
  have hpk := hpar k hk0 hk
  have hx := (hgood (par k) (by omega)).1
  have hx' : e (par k) ∈ Zs G g X R M ((t - k) + 1) :=
    Zs_anti X R M (by omega) hx
  obtain ⟨_, y0, hy0, h1, h2, _⟩ := mem_Zs_succ.1 hx'
  exact ⟨y0, Zs_subset X R M _ hy0, h1, h2⟩

theorem good_adj_par (hX : X ⊆ X0)
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (ha : a ∉ clo g X (tgt R)) (hpar : ∀ k, 0 < k → k < t → par k < k) {e : ℕ → V}
    (hgood : Good G g X R M b t par t e) {k : ℕ} (hk0 : 0 < k) (hk : k < t) :
    G.Adj (e (par k)) (e k) := by
  have hpk := hpar k hk0 hk
  obtain ⟨y0, hy0, hxy0, hp0⟩ := good_parent hpar hgood hk0 hk
  obtain ⟨hfit, hfresh⟩ := (hgood k hk).2 hk0
  have hxX := good_mem hgood (show par k < t by omega)
  have hyX := good_mem hgood hk
  have hout : ∀ j ∉ clo g X (tgt R), g (e k) j ∉ labels g (e (par k)) := by
    intro j hj hmem
    exact hfresh j hj (subset_Eplus _ _ _ (labels_subset_Eset hpk hmem))
  have hpat := fixed_labels hy0 hyX hp0 hfit hout
  have hne : e (par k) ≠ e k := by
    intro h
    apply hout a ha
    rw [← h]
    exact mem_labels _ a
  rw [hadj _ (hX hxX) _ (hX hyX) hne, hpat]
  rw [hadj _ (hX hxX) _ (hX hy0) hxy0.ne, hp0] at hxy0
  exact hxy0

theorem good_nonadj (hX : X ⊆ X0)
    (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hnd : ∀ x ∈ X0, ∀ y ∈ X0, G.Adj x y → ∀ S, pat g x y ≠ diag S)
    (hmin : ∀ R' ∈ pats G g X, (clo g X (tgt R)).card ≤ (clo g X (tgt R')).card)
    (hab : (a, b) ∈ R) (ha : a ∉ clo g X (tgt R)) (hpar : ∀ k, 0 < k → k < t → par k < k)
    {e : ℕ → V} (hgood : Good G g X R M b t par t e) {j k : ℕ} (hjk : j < k) (hk : k < t)
    (hne : par k ≠ j) : ¬ G.Adj (e j) (e k) := by
  intro huy
  set Q := clo g X (tgt R) with hQ
  have hk0 : 0 < k := by omega
  have hpk := hpar k hk0 hk
  obtain ⟨hfit, hfresh⟩ := (hgood k hk).2 hk0
  have hyX := good_mem hgood hk
  have huX := good_mem hgood (show j < t by omega)
  have hxX := good_mem hgood (show par k < t by omega)
  have hb : b ∈ Q := subset_clo X (tgt R) (mem_tgt.2 ⟨a, hab⟩)
  have hbt : b ∈ tgt R := mem_tgt.2 ⟨a, hab⟩
  -- Step A: shared positions of the later vertex are determined
  have stepA : ∀ i l, g (e j) i = g (e k) l → l ∈ Q := by
    intro i l h
    by_contra hl
    apply hfresh l hl
    rw [← h]
    exact subset_Eplus _ _ _ (labels_subset_Eset hjk (mem_labels _ i))
  have hDS := reconstruct hmin huX hyX huy stepA hbt
  have hxy_ab : g (e (par k)) a = g (e k) b := hfit (a, b) hab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `u` placed after `x`
    have hj0 : 0 < j := by omega
    obtain ⟨hfitu, hfreshu⟩ := (hgood j (by omega)).2 hj0
    have hpj := hpar j hj0 (by omega)
    have hvX := good_mem hgood (show par j < t by omega)
    have stepB : ∀ i l, g (e j) i = g (e k) l → i ∈ Q := by
      intro i l h
      by_contra hi
      apply hfreshu i hi
      rw [h]
      exact subset_Eplus _ _ _ (Ant_subset_Eset hlt (ant_spec hyX hfit (stepA i l h)))
    have hDS' := reconstruct hmin hyX huX huy.symm (fun l i h => stepB i l h.symm) hbt
    have hvu_ab : g (e (par j)) a = g (e j) b := hfitu (a, b) hab
    rcases lt_trichotomy (par j) (par k) with h1 | h1 | h1
    · -- the parent of `u` came before `x`
      have hpk0 : 0 < par k := by omega
      obtain ⟨_, hfreshx⟩ := (hgood (par k) (by omega)).2 hpk0
      apply hfreshx a ha
      rw [hxy_ab]
      apply mem_Eplus_of_det hDS hyX
      intro l hl
      obtain ⟨i, hi⟩ := mem_tgt.1 hl
      have hi' := mem_pat.1 hi
      simp only at hi'
      rw [← hi']
      exact Ant_subset_Eset h1 (ant_spec huX hfitu (stepB i l hi'))
    · -- both have the same parent: the pattern would be diagonal
      have hfitu' : Fits g R (e (par k)) (e j) := by rw [← h1]; exact hfitu
      have hag : agree g Q (e j) (e k) := agree_clo huX hyX (agree_of_fits hfitu' hfit)
      apply hnd _ (hX huX) _ (hX hyX) huy Q
      ext ⟨i, l⟩
      rw [mem_pat, mem_diag]
      simp only
      constructor
      · intro h
        have hi := stepB i l h
        refine ⟨hi, hinj _ (hX hyX) ?_⟩
        rw [← hag i hi, h]
      · rintro ⟨hi, rfl⟩
        exact hag i hi
    · -- `x` came before the parent of `u`
      have hpj0 : 0 < par j := by omega
      obtain ⟨_, hfreshv⟩ := (hgood (par j) (by omega)).2 hpj0
      apply hfreshv a ha
      rw [hvu_ab]
      apply mem_Eplus_of_det hDS' huX
      intro i hi
      obtain ⟨l, hl⟩ := mem_tgt.1 hi
      have hl' := mem_pat.1 hl
      simp only at hl'
      rw [← hl']
      exact Ant_subset_Eset h1 (ant_spec hyX hfit (stepA i l hl'.symm))
  · -- `u` placed before `x`
    have hpk0 : 0 < par k := by omega
    obtain ⟨_, hfreshx⟩ := (hgood (par k) (by omega)).2 hpk0
    apply hfreshx a ha
    rw [hxy_ab]
    apply mem_Eplus_of_det hDS hyX
    intro l hl
    obtain ⟨i, hi⟩ := mem_tgt.1 hl
    have hi' := mem_pat.1 hi
    simp only at hi'
    rw [← hi']
    exact labels_subset_Eset hgt (mem_labels _ i)

theorem good_embed (hX : X ⊆ X0)
    (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (hnd : ∀ x ∈ X0, ∀ y ∈ X0, G.Adj x y → ∀ S, pat g x y ≠ diag S)
    (hmin : ∀ R' ∈ pats G g X, (clo g X (tgt R)).card ≤ (clo g X (tgt R')).card)
    (hab : (a, b) ∈ R) (ha : a ∉ clo g X (tgt R)) (hpar : ∀ k, 0 < k → k < t → par k < k)
    {e : ℕ → V} (hgood : Good G g X R M b t par t e) : treeGraph t par ⊴ G := by
  have hlt : ∀ j k : ℕ, j < k → k < t → (G.Adj (e j) (e k) ↔ par k = j) := by
    intro j k hjk hk
    constructor
    · intro h
      by_contra hne
      exact good_nonadj hX hinj hnd hmin hab ha hpar hgood hjk hk hne h
    · intro h
      rw [← h]
      exact good_adj_par hX hadj ha hpar hgood (by omega) hk
  have hdist : ∀ j k : ℕ, j < k → k < t → e j ≠ e k := by
    intro j k hjk hk heq
    obtain ⟨_, hfresh⟩ := (hgood k hk).2 (by omega)
    apply hfresh a ha
    rw [← heq]
    exact subset_Eplus _ _ _ (labels_subset_Eset hjk (mem_labels _ a))
  refine ⟨⟨⟨fun k => e k.1, ?_⟩, ?_⟩⟩
  · intro j k h
    simp only at h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
    · exact hdist _ _ h1 k.2 h
    · exact hdist _ _ h1 j.2 h.symm
  · intro j k
    show G.Adj (e j.1) (e k.1) ↔ _
    rcases lt_trichotomy j.1 k.1 with h1 | h1 | h1
    · rw [treeGraph_adj_of_lt hpar h1]
      exact hlt _ _ h1 k.2
    · have : j = k := Fin.ext h1
      subst this
      simp
    · rw [(treeGraph t par).adj_comm, treeGraph_adj_of_lt hpar h1, G.adj_comm]
      exact hlt _ _ h1 j.2

theorem good_extend
    (hpar : ∀ k, 0 < k → k < t → par k < k) (hM : M = Mval (Fintype.card ι) t)
    (hroot : (Zs G g X R M t).Nonempty) {n : ℕ} (hn : n < t) {e : ℕ → V}
    (hgood : Good G g X R M b t par n e) : ∃ e', Good G g X R M b t par (n + 1) e' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨fun _ => hroot.choose, ?_⟩
    intro k hk
    have : k = 0 := by omega
    subst this
    exact ⟨by simpa using hroot.choose_spec, fun h => (lt_irrefl _ h).elim⟩
  have hpn := hpar n hn0 hn
  have hx := (hgood (par n) hpn).1
  have hx' : e (par n) ∈ Zs G g X R M ((t - n) + 1) := Zs_anti X R M (by omega) hx
  obtain ⟨_, y0, hy0, _, hp0, T, hTZ, hTag, hTc, hTd⟩ := mem_Zs_succ.1 hx'
  have hcard : (Eplus g X b (Eset g X R e n)).card < T.card := by
    rw [hTc, hM]
    have h1 := card_Eplus (g := g) X b (Eset g X R e n)
    have h2 := card_Eset (g := g) X R e n
    have h3 : 2 * Fintype.card ι * n ≤ 2 * Fintype.card ι * t := Nat.mul_le_mul_left _ hn.le
    have h4 : (Eset g X R e n).card + 1 ≤ 2 * Fintype.card ι * t + 1 := by omega
    have h5 := Nat.pow_le_pow_left h4 (Fintype.card ι)
    have h6 := Nat.mul_le_mul_left (2 ^ Fintype.card ι) h5
    unfold Mval
    omega
  obtain ⟨y, hyT, hyd⟩ := exists_disjoint_of_card T (outL g (clo g X (tgt R))) _ hTd hcard
  refine ⟨fun m => if m = n then y else e m, ?_⟩
  have hEq : ∀ k ≤ n, Eset g X R (fun m => if m = n then y else e m) k = Eset g X R e k := by
    intro k hk
    apply Eset_congr
    intro m hm
    simp [show m ≠ n by omega]
  intro k hk
  by_cases hkn : k = n
  · subst hkn
    simp only [↓reduceIte]
    refine ⟨hTZ hyT, fun _ => ⟨?_, ?_⟩⟩
    · simp only [show par k ≠ k by omega, ↓reduceIte]
      exact fits_of_agree (fits_of_pat hp0) (hTag y hyT)
    · intro j hj
      rw [hEq k le_rfl]
      intro hmem
      simp only [↓reduceIte] at hmem
      exact Finset.disjoint_left.1 hyd (mem_image.2 ⟨j, by simp [hj], rfl⟩) hmem
  · have hkn' : k < n := by omega
    simp only [hkn, ↓reduceIte]
    refine ⟨(hgood k hkn').1, fun hk0 => ?_⟩
    obtain ⟨h1, h2⟩ := (hgood k hkn').2 hk0
    have hpk := hpar k hk0 (by omega)
    refine ⟨?_, ?_⟩
    · simp only [show par k ≠ n by omega, ↓reduceIte, hkn]
      exact h1
    · simp only [hkn, ↓reduceIte]
      rw [hEq k hkn'.le]
      exact h2

theorem Zs_empty (hX : X ⊆ X0)
    (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (hnd : ∀ x ∈ X0, ∀ y ∈ X0, G.Adj x y → ∀ S, pat g x y ≠ diag S)
    (hmin : ∀ R' ∈ pats G g X, (clo g X (tgt R)).card ≤ (clo g X (tgt R')).card)
    (hab : (a, b) ∈ R) (ha : a ∉ clo g X (tgt R)) (hpar : ∀ k, 0 < k → k < t → par k < k)
    (hM : M = Mval (Fintype.card ι) t) (hT : ¬ treeGraph t par ⊴ G) :
    Zs G g X R M t = ∅ := by
  by_contra hne
  have hroot := nonempty_iff_ne_empty.2 hne
  have : ∀ n ≤ t, ∃ e, Good G g X R M b t par n e := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => hroot.choose, fun k hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨e, he⟩ := ih (by omega)
      exact good_extend hpar hM hroot (by omega) he
  obtain ⟨e, he⟩ := this t le_rfl
  exact hT (good_embed hX hinj hadj hnd hmin hab ha hpar he)

end TreeMain

/-! ## Refining the partition -/

section Split

variable {ι V L : Type*} [Fintype ι] {G : SimpleGraph V} {g : V → ι → L}
  {P : Finset (ι × ι) → Prop} {X0 X : Finset V} {R : Finset (ι × ι)}

/-- Restriction to positions in `S`, as a total function. -/
def restrOpt (g : V → ι → L) (S : Finset ι) (x : V) : ι → Option L :=
  fun l => if l ∈ S then some (g x l) else none

omit [Fintype ι] in
theorem restrOpt_eq_iff {S : Finset ι} {x y : V} :
    restrOpt g S x = restrOpt g S y ↔ agree g S x y := by
  constructor
  · intro h i hi
    have := congrFun h i
    simp only [restrOpt, hi, ↓reduceIte, Option.some.injEq] at this
    exact this
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [restrOpt, hi, h i hi]
    · simp [restrOpt, hi]

omit [Fintype ι] in
theorem agree_symm {S : Finset ι} {x y : V} (h : agree g S x y) : agree g S y x :=
  fun i hi => (h i hi).symm

theorem split_layers {M t : ℕ} {a : ι} (hR : R ∈ pats G g X) (ha : a ∉ clo g X (tgt R))
    (hZ : Zs G g X R M t = ∅) :
    ∃ p : V → ℕ, (∀ x ∈ X, p x < t * (1 + Fintype.card ι * (Fintype.card ι * (M - 1)))) ∧
      ∀ i, meas G g (X.filter (fun x => p x = i)) < meas G g X := by
  set n := Fintype.card ι
  set K := n * (M - 1) with hK
  set A := 1 + n * K with hA
  set Q := clo g X (tgt R) with hQ
  have hO : (univ \ Q).Nonempty := ⟨a, by simp [ha]⟩
  have hex : ∀ x ∈ X, ∃ i, x ∉ Zs G g X R M (i + 1) := by
    intro x hx
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      simp only [Zs] at hZ
      rw [hZ] at hx
      simp at hx
    · refine ⟨t - 1, ?_⟩
      rw [show t - 1 + 1 = t by omega, hZ]
      simp
  let layer : V → ℕ := fun x => if h : ∃ i, x ∉ Zs G g X R M (i + 1) then Nat.find h else 0
  have hlay : ∀ x ∈ X, layer x < t ∧ x ∈ Zs G g X R M (layer x) ∧
      x ∉ Zs G g X R M (layer x + 1) := by
    intro x hx
    have h := hex x hx
    simp only [layer, h, ↓reduceDIte]
    refine ⟨?_, ?_, Nat.find_spec h⟩
    · have ht : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; simp only [Zs] at hZ; rw [hZ] at hx; simp at hx
        · exact h0
      have : Nat.find h ≤ t - 1 := Nat.find_min' h (by rw [show t - 1 + 1 = t by omega, hZ]; simp)
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
      · rw [h0]; exact hx
      · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
        push Not at this
        rwa [show Nat.find h - 1 + 1 = Nat.find h by omega] at this
  let Rich : V → Prop := fun x => RichF g (tgt R) Q M (Zs G g X R M (layer x)) x
  let Y : ℕ → Finset V := fun i => X.filter (fun x => layer x = i ∧ ¬ Rich x)
  have hcc : ∀ i, ∃ (cj : V → ι) (ci : V → ℕ), (∀ x ∈ Y i, cj x ∈ univ \ Q ∧ ci x < n * (M - 1)) ∧
      ∀ x ∈ Y i, ∀ y ∈ Y i, restrOpt g (tgt R) x = restrOpt g (tgt R) y → cj x = cj y →
        ci x = ci y → g x (cj x) = g y (cj x) := by
    intro i
    apply cover_color g (restrOpt g (tgt R)) (Y i) (univ \ Q) M hO
    rintro x hx ⟨T, hTY, hTk, hTc, hTd⟩
    have hx' := mem_filter.1 hx
    apply hx'.2.2
    show RichF g (tgt R) Q M (Zs G g X R M (layer x)) x
    refine ⟨T, fun y hy => ?_, fun y hy => ?_, hTc, ?_⟩
    · have hy' := mem_filter.1 (hTY hy)
      rw [hx'.2.1, ← hy'.2.1]
      exact (hlay y hy'.1).2.1
    · exact agree_symm (restrOpt_eq_iff.1 (hTk y hy))
    · exact hTd
  choose cj ci hc hcg using hcc
  let code : V → ℕ := fun x =>
    (Fintype.equivFin ι (cj (layer x) x)).val * K + ci (layer x) x
  let sub : V → ℕ := fun x => if Rich x then 0 else 1 + code x
  have hmemY : ∀ x ∈ X, ¬ Rich x → x ∈ Y (layer x) := fun x hx hr => by simp [Y, hx, hr]
  have hcode : ∀ x ∈ X, ¬ Rich x → code x < n * K := by
    intro x hx hr
    exact encode_lt (Fin.isLt _) (hc _ x (hmemY x hx hr)).2
  have hsub : ∀ x ∈ X, sub x < A := by
    intro x hx
    by_cases hr : Rich x
    · simp only [sub, hr, ↓reduceIte]; omega
    · simp only [sub, hr, ↓reduceIte]; have := hcode x hx hr; omega
  refine ⟨fun x => layer x * A + sub x, ?_, ?_⟩
  · intro x hx
    exact encode_lt (hlay x hx).1 (hsub x hx)
  · intro i0
    set W := X.filter (fun x => layer x * A + sub x = i0) with hW
    have hWX : W ⊆ X := filter_subset _ _
    apply meas_lt hWX
    rcases W.eq_empty_or_nonempty with hWe | ⟨x0, hx0⟩
    · left
      refine ⟨R, hR, fun hRW => ?_⟩
      obtain ⟨x, hx, _⟩ := mem_pats.1 hRW
      rw [hWe] at hx
      simp at hx
    have hx0' := mem_filter.1 hx0
    have hdec : ∀ x ∈ W, layer x = layer x0 ∧ sub x = sub x0 := by
      intro x hx
      have hx' := mem_filter.1 hx
      exact encode_inj (hsub x hx'.1) (hsub x0 hx0'.1) (hx'.2.trans hx0'.2.symm)
    by_cases hr0 : Rich x0
    · left
      refine ⟨R, hR, fun hRW => ?_⟩
      obtain ⟨x, hx, y, hy, hxy, hpat⟩ := mem_pats.1 hRW
      have hxX := hWX hx
      have hyX := hWX hy
      have hry : Rich y := by
        by_contra hry
        have := (hdec y hy).2
        simp only [sub, hry, hr0, ↓reduceIte] at this
        omega
      apply (hlay x hxX).2.2
      rw [mem_Zs_succ]
      refine ⟨(hlay x hxX).2.1, y, ?_, hxy, hpat, ?_⟩
      · rw [(hdec x hx).1, ← (hdec y hy).1]; exact (hlay y hyX).2.1
      · have : layer x = layer y := (hdec x hx).1.trans (hdec y hy).1.symm
        show RichF g (tgt R) Q M (Zs G g X R M (layer x)) y
        rw [this]; exact hry
    · right
      have hnr : ∀ x ∈ W, ¬ Rich x := by
        intro x hx hrx
        have := (hdec x hx).2
        simp only [sub, hrx, hr0, ↓reduceIte] at this
        omega
      have hcodeeq : ∀ x ∈ W, cj (layer x0) x = cj (layer x0) x0 ∧
          ci (layer x0) x = ci (layer x0) x0 := by
        intro x hx
        have h1 := (hdec x hx).2
        simp only [sub, hnr x hx, hr0, ↓reduceIte] at h1
        have h2 : code x = code x0 := by omega
        simp only [code, (hdec x hx).1] at h2
        have hl := (hdec x hx).1
        have := encode_inj (hc _ x (by rw [← hl]; exact hmemY x (hWX hx) (hnr x hx))).2
          (hc _ x0 (hmemY x0 hx0'.1 hr0)).2 h2
        exact ⟨(Fintype.equivFin ι).injective (Fin.ext this.1), this.2⟩
      refine ⟨tgt R, cj (layer x0) x0, ?_, (mem_sdiff.1 (hc _ x0 (hmemY x0 hx0'.1 hr0)).1).2⟩
      rw [mem_clo]
      intro x hx y hy hag
      have hxY : x ∈ Y (layer x0) := by rw [← (hdec x hx).1]; exact hmemY x (hWX hx) (hnr x hx)
      have hyY : y ∈ Y (layer x0) := by rw [← (hdec y hy).1]; exact hmemY y (hWX hy) (hnr y hy)
      have := hcg _ x hxY y hyY (restrOpt_eq_iff.2 hag)
        ((hcodeeq x hx).1.trans (hcodeeq y hy).1.symm)
        ((hcodeeq x hx).2.trans (hcodeeq y hy).2.symm)
      rwa [(hcodeeq x hx).1] at this

theorem split_functional (hX : X ⊆ X0)
    (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hnd : ∀ x ∈ X0, ∀ y ∈ X0, G.Adj x y → ∀ S, pat g x y ≠ diag S)
    (hR : R ∈ pats G g X) (hfun : ∀ q ∈ R, q.1 ∈ clo g X (tgt R)) :
    ∃ p : V → ℕ, (∀ x ∈ X, p x < 3) ∧
      ∀ i, meas G g (X.filter (fun x => p x = i)) < meas G g X := by
  let alphaV : V → ι × ι → Option L := fun x q => if q ∈ R then some (g x q.1) else none
  let betaV : V → ι × ι → Option L := fun y q => if q ∈ R then some (g y q.2) else none
  have hfitv : ∀ x y, Fits g R x y → alphaV x = betaV y := by
    intro x y h
    funext q
    by_cases hq : q ∈ R
    · simp [alphaV, betaV, hq, h q hq]
    · simp [alphaV, betaV, hq]
  have hbeta : ∀ x x', betaV x = betaV x' → agree g (tgt R) x x' := by
    intro x x' h l hl
    obtain ⟨i, hi⟩ := mem_tgt.1 hl
    have := congrFun h (i, l)
    simp only [betaV, hi, ↓reduceIte, Option.some.injEq] at this
    exact this
  have halpha : ∀ x ∈ X, ∀ x' ∈ X, betaV x = betaV x' → alphaV x = alphaV x' := by
    intro x hx x' hx' h
    have hag := agree_clo hx hx' (hbeta x x' h)
    funext q
    by_cases hq : q ∈ R
    · simp only [alphaV, hq, ↓reduceIte, hag q.1 (hfun q hq)]
    · simp [alphaV, hq]
  have hnond : ∃ q ∈ R, q.1 ≠ q.2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, y, hy, hxy, hpat⟩ := mem_pats.1 hR
    apply hnd x (hX hx) y (hX hy) hxy (tgt R)
    rw [hpat]
    ext q
    rw [mem_diag]
    constructor
    · intro hq
      exact ⟨by rw [hcon q hq]; exact mem_tgt.2 ⟨q.1, by simpa using hq⟩, hcon q hq⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := mem_tgt.1 h1
      have := hcon _ hi
      simp only at this
      rw [this] at hi
      rwa [show q = (q.2, q.2) from Prod.ext h2 rfl, ← h2]
  obtain ⟨q0, hq0, hq0ne⟩ := hnond
  have hab : ∀ x ∈ X, alphaV x ≠ betaV x := by
    intro x hx h
    have := congrFun h q0
    simp only [alphaV, betaV, hq0, ↓reduceIte, Option.some.injEq] at this
    exact hq0ne (hinj x (hX hx) this)
  let φ : (ι × ι → Option L) → (ι × ι → Option L) := fun u =>
    if h : ∃ x ∈ X, betaV x = u then alphaV h.choose else u
  have hφ : ∀ x ∈ X, φ (betaV x) = alphaV x := by
    intro x hx
    have h : ∃ x' ∈ X, betaV x' = betaV x := ⟨x, hx, rfl⟩
    simp only [φ, h, ↓reduceDIte]
    exact halpha _ h.choose_spec.1 _ hx h.choose_spec.2
  obtain ⟨κ, hκ⟩ := three_color φ (X.image betaV) (by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    rw [hφ x hx]
    exact hab x hx)
  refine ⟨fun x => (κ (betaV x)).val, fun x _ => (κ (betaV x)).isLt, ?_⟩
  intro i
  apply meas_lt (filter_subset _ _)
  left
  refine ⟨R, hR, fun hRW => ?_⟩
  obtain ⟨x, hx, y, hy, hxy, hpat⟩ := mem_pats.1 hRW
  have hx' := mem_filter.1 hx
  have hy' := mem_filter.1 hy
  have hfy : φ (betaV x) = betaV y := by rw [hφ x hx'.1]; exact hfitv x y (fits_of_pat hpat)
  have := hκ (betaV x) (mem_image_of_mem _ hx'.1) (by rw [hfy]; exact mem_image_of_mem _ hy'.1)
  apply this
  rw [hfy]
  exact Fin.ext (hx'.2.trans hy'.2.symm)

/-- The number of parts used at each refinement step. -/
def Lc (n t : ℕ) : ℕ := 3 + t * (1 + n * (n * Mval n t))

theorem split_step (hX : X ⊆ X0)
    (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (hnd : ∀ x ∈ X0, ∀ y ∈ X0, G.Adj x y → ∀ S, pat g x y ≠ diag S)
    {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, 0 < k → k < t → par k < k)
    (hT : ¬ treeGraph t par ⊴ G) (hne : (pats G g X).Nonempty) :
    ∃ p : V → ℕ, (∀ x ∈ X, p x < Lc (Fintype.card ι) t) ∧
      ∀ i, meas G g (X.filter (fun x => p x = i)) < meas G g X := by
  obtain ⟨R, hR, hmin⟩ := exists_min_image (pats G g X) (fun R => (clo g X (tgt R)).card) hne
  by_cases hfun : ∀ q ∈ R, q.1 ∈ clo g X (tgt R)
  · obtain ⟨p, hp, hm⟩ := split_functional hX hinj hnd hR hfun
    exact ⟨p, fun x hx => lt_of_lt_of_le (hp x hx) (by unfold Lc; omega), hm⟩
  · push Not at hfun
    obtain ⟨q, hq, hqQ⟩ := hfun
    have hZ := Zs_empty (M := Mval (Fintype.card ι) t) (a := q.1) (b := q.2) hX hinj hadj hnd
      hmin (by simpa using hq) hqQ hpar rfl hT
    obtain ⟨p, hp, hm⟩ := split_layers hR hqQ hZ
    refine ⟨p, fun x hx => lt_of_lt_of_le (hp x hx) ?_, hm⟩
    unfold Lc
    have : Fintype.card ι * (Fintype.card ι * (Mval (Fintype.card ι) t - 1)) ≤
        Fintype.card ι * (Fintype.card ι * Mval (Fintype.card ι) t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have := Nat.mul_le_mul_left t (Nat.add_le_add_left this 1)
    omega

theorem core_color (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (hnd : ∀ x ∈ X0, ∀ y ∈ X0, G.Adj x y → ∀ S, pat g x y ≠ diag S)
    {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, 0 < k → k < t → par k < k)
    (hT : ¬ treeGraph t par ⊴ G) :
    ∀ N, ∀ X ⊆ X0, meas G g X ≤ N → ColorableOn G X (Lc (Fintype.card ι) t ^ N) := by
  intro N
  induction N with
  | zero =>
    intro X _ hm
    rw [pow_zero]
    apply colorableOn_of_noEdge
    intro x hx y hy hxy
    have := (pats_nonempty (g := g) hx hy hxy).card_pos
    unfold meas at hm
    omega
  | succ N ih =>
    intro X hX hm
    by_cases hne : (pats G g X).Nonempty
    · obtain ⟨p, hp, hpm⟩ := split_step hX hinj hadj hnd hpar hT hne
      rw [pow_succ']
      apply colorableOn_of_parts G p hp
      intro i
      apply ih _ ((filter_subset _ _).trans hX)
      have := hpm i
      omega
    · apply (colorableOn_of_noEdge G _).mono
      · exact Nat.one_le_pow _ _ (by unfold Lc; omega)
      · intro x hx y hy hxy
        exact hne (pats_nonempty hx hy hxy)

/-- The core theorem: no induced ordered tree and no diagonal edge pattern gives a bounded number
of colours, independent of the clique number. -/
theorem core (hinj : ∀ x ∈ X0, Function.Injective (g x))
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (hnd : ∀ x ∈ X0, ∀ y ∈ X0, G.Adj x y → ∀ S, pat g x y ≠ diag S)
    {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, 0 < k → k < t → par k < k)
    (hT : ¬ treeGraph t par ⊴ G) :
    ColorableOn G X0 (Lc (Fintype.card ι) t ^
      (2 ^ (Fintype.card ι * Fintype.card ι) + 2 ^ Fintype.card ι * Fintype.card ι)) :=
  core_color hinj hadj hnd hpar hT _ X0 subset_rfl (meas_le X0)

end Split

/-! ## One equality type -/

section Parts

variable {V L : Type*}

/-- One equality type with distinct labels inside each tuple. -/
theorem part_color {ι : Type*} [Fintype ι] (G : SimpleGraph V) (g : V → ι → L)
    (P : Finset (ι × ι) → Prop) (X0 : Finset V)
    (hinj : ∀ x ∈ X0, Function.Injective (g x)) (hginj : Set.InjOn g X0)
    (hadj : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → (G.Adj x y ↔ P (pat g x y)))
    (w : ℕ) (hw : G.CliqueFree (w + 1))
    {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, 0 < k → k < t → par k < k)
    (hT : ¬ treeGraph t par ⊴ G) :
    ColorableOn G X0 ((Fintype.card ι * (Fintype.card ι * w)) ^ (2 ^ Fintype.card ι - 1) *
      Lc (Fintype.card ι) t ^
        (2 ^ (Fintype.card ι * Fintype.card ι) + 2 ^ Fintype.card ι * Fintype.card ι)) := by
  have hcard : (univ.filter (fun S : Finset ι => S ≠ univ)).card = 2 ^ Fintype.card ι - 1 := by
    rw [filter_ne' univ univ, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]
  rw [← hcard]
  apply stage1 P X0 hinj hadj w hw _ _ (fun S hS => (mem_filter.1 hS).2) X0 subset_rfl
  intro X' hX' hnd
  apply core (P := P) (fun x hx => hinj x (hX' hx))
    (fun x hx y hy => hadj x (hX' hx) y (hX' hy)) _ hpar hT
  intro x hx y hy hxy S
  by_cases hS : S = univ
  · subst hS
    intro hpat
    apply hxy.ne
    apply hginj (hX' hx) (hX' hy)
    funext i
    have : (i, i) ∈ pat g x y := by rw [hpat, mem_diag]; exact ⟨mem_univ _, rfl⟩
    exact mem_pat.1 this
  · exact hnd S (mem_filter.2 ⟨mem_univ _, hS⟩) x hx y hy hxy

/-- The positions that are the first in their block for a reference tuple. -/
abbrev FirstPos {d : ℕ} (x0 : Fin d → L) : Type := {i : Fin d // ∀ j, j < i → x0 j ≠ x0 i}

theorem card_firstPos_le {d : ℕ} (x0 : Fin d → L) : Fintype.card (FirstPos x0) ≤ d := by
  unfold FirstPos
  exact (Fintype.card_subtype_le _).trans (by simp)

/-- The first position of the block of `i`. -/
def rep {d : ℕ} (x0 : Fin d → L) (i : Fin d) : FirstPos x0 :=
  ⟨(univ.filter (fun j => x0 j = x0 i)).min' ⟨i, by simp⟩, by
    intro j hj heq
    have hmem := min'_mem (univ.filter (fun j => x0 j = x0 i)) ⟨i, by simp⟩
    rw [mem_filter] at hmem
    have : j ∈ univ.filter (fun j => x0 j = x0 i) := by
      rw [mem_filter]; exact ⟨mem_univ _, heq.trans hmem.2⟩
    exact absurd (min'_le _ _ this) (not_le.2 hj)⟩

theorem x0_rep {d : ℕ} (x0 : Fin d → L) (i : Fin d) : x0 (rep x0 i).1 = x0 i := by
  have hmem := min'_mem (univ.filter (fun j => x0 j = x0 i)) ⟨i, by simp⟩
  rw [mem_filter] at hmem
  exact hmem.2

/-- Reduction of one equality type to tuples with distinct labels. -/
theorem type_color {d : ℕ} (G : SimpleGraph V) (f : V → Fin d → L) (hf : Function.Injective f)
    (P : Finset (Fin d × Fin d) → Prop)
    (hadj : ∀ x y, x ≠ y → (G.Adj x y ↔ P (crossEq (f x) (f y))))
    (w : ℕ) (hw : G.CliqueFree (w + 1))
    {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, 0 < k → k < t → par k < k)
    (hT : ¬ treeGraph t par ⊴ G) (x0 : Fin d → L) (X0 : Finset V)
    (hX0 : ∀ v ∈ X0, ∀ i j, f v i = f v j ↔ x0 i = x0 j) :
    ColorableOn G X0 ((Fintype.card (FirstPos x0) * (Fintype.card (FirstPos x0) * w)) ^
      (2 ^ Fintype.card (FirstPos x0) - 1) * Lc (Fintype.card (FirstPos x0)) t ^
        (2 ^ (Fintype.card (FirstPos x0) * Fintype.card (FirstPos x0)) +
          2 ^ Fintype.card (FirstPos x0) * Fintype.card (FirstPos x0))) := by
  let g' : V → FirstPos x0 → L := fun v i => f v i.1
  have hrep : ∀ v ∈ X0, ∀ i, f v (rep x0 i).1 = f v i := fun v hv i =>
    (hX0 v hv _ _).2 (x0_rep x0 i)
  let pull : Finset (FirstPos x0 × FirstPos x0) → Finset (Fin d × Fin d) :=
    fun R => univ.filter (fun q => (rep x0 q.1, rep x0 q.2) ∈ R)
  apply part_color G g' (fun R => P (pull R)) X0
  · intro v hv i j h
    apply Subtype.ext
    have h' : f v i.1 = f v j.1 := h
    rw [hX0 v hv] at h'
    rcases lt_trichotomy i.1 j.1 with hl | hl | hl
    · exact (j.2 _ hl h').elim
    · exact hl
    · exact (i.2 _ hl h'.symm).elim
  · intro u hu v hv h
    apply hf
    funext i
    rw [← hrep u hu i, ← hrep v hv i]
    exact congrFun h (rep x0 i)
  · intro x hx y hy hxy
    rw [hadj x y hxy]
    apply Iff.of_eq
    congr 1
    ext q
    simp only [pull, mem_filter, mem_univ, true_and, mem_crossEq]
    rw [mem_pat]
    simp only [g']
    rw [hrep x hx, hrep y hy]
  · exact hw
  · exact hpar
  · exact hT

/-- The constant for one equality type, summed over all possible sizes. -/
def Bconst (d t : ℕ) : ℕ :=
  ∑ n ∈ range (d + 1), (n * n) ^ (2 ^ n - 1) * Lc n t ^ (2 ^ (n * n) + 2 ^ n * n)

theorem bound_le (d t n w : ℕ) (hn : n ≤ d) (hw : 1 ≤ w) :
    (n * (n * w)) ^ (2 ^ n - 1) * Lc n t ^ (2 ^ (n * n) + 2 ^ n * n) ≤
      Bconst d t * w ^ (2 ^ d - 1) := by
  have h1 : (n * (n * w)) ^ (2 ^ n - 1) = (n * n) ^ (2 ^ n - 1) * w ^ (2 ^ n - 1) := by
    rw [← mul_assoc, mul_pow]
  have h2 : w ^ (2 ^ n - 1) ≤ w ^ (2 ^ d - 1) := by
    apply Nat.pow_le_pow_right hw
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have h3 : (n * n) ^ (2 ^ n - 1) * Lc n t ^ (2 ^ (n * n) + 2 ^ n * n) ≤ Bconst d t := by
    unfold Bconst
    exact single_le_sum (f := fun n => (n * n) ^ (2 ^ n - 1) * Lc n t ^ (2 ^ (n * n) + 2 ^ n * n))
      (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  rw [h1]
  calc (n * n) ^ (2 ^ n - 1) * w ^ (2 ^ n - 1) * Lc n t ^ (2 ^ (n * n) + 2 ^ n * n)
      = (n * n) ^ (2 ^ n - 1) * Lc n t ^ (2 ^ (n * n) + 2 ^ n * n) * w ^ (2 ^ n - 1) := by ring
    _ ≤ Bconst d t * w ^ (2 ^ d - 1) := Nat.mul_le_mul h3 h2

/-- The theorem for an excluded ordered tree. -/
theorem colorable_of_tree {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) (f : V → Fin d → L)
    (hf : Function.Injective f) (P : Finset (Fin d × Fin d) → Prop)
    (hadj : ∀ x y, x ≠ y → (G.Adj x y ↔ P (crossEq (f x) (f y))))
    {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, 0 < k → k < t → par k < k)
    (hT : ¬ treeGraph t par ⊴ G) (w : ℕ) (hw : G.CliqueFree (w + 1)) :
    G.Colorable ((2 ^ d) ^ d * Bconst d t * w ^ (2 ^ d - 1)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw1
  · have := SimpleGraph.cliqueFree_one.1 hw
    exact SimpleGraph.Colorable.of_isEmpty _
  apply colorable_of_colorableOn_univ
  let τ : V → Fin d → Fin d → Bool := fun v i j => decide (f v i = f v j)
  have hτcard : Fintype.card (Fin d → Fin d → Bool) = (2 ^ d) ^ d := by
    simp
  rw [mul_assoc]
  apply colorableOn_of_parts G (fun v => (Fintype.equivFin _ (τ v)).val)
  · intro x _
    rw [← hτcard]; exact Fin.isLt _
  · intro i
    set Xi := univ.filter (fun v => (Fintype.equivFin _ (τ v)).val = i)
    rcases Xi.eq_empty_or_nonempty with he | ⟨v0, hv0⟩
    · rw [he]
      exact ⟨fun _ => 0, by simp, by simp⟩
    have hX : ∀ v ∈ Xi, ∀ a b, f v a = f v b ↔ f v0 a = f v0 b := by
      intro v hv a b
      have h1 := (mem_filter.1 hv).2
      have h2 := (mem_filter.1 hv0).2
      have : τ v = τ v0 := (Fintype.equivFin _).injective (Fin.ext (h1.trans h2.symm))
      have := congrFun (congrFun this a) b
      simpa [τ] using this
    exact (type_color G f hf P hadj w hw hpar hT (f v0) Xi hX).mono
      (bound_le d t _ w (card_firstPos_le _) hw1)

end Parts

/-! ## Every finite forest is an induced subgraph of an ordered tree -/

section Forest

variable {W : Type*} [Fintype W] (F : SimpleGraph W)

theorem forest_in_tree (hF : F.IsAcyclic) :
    ∃ (t : ℕ) (par : ℕ → ℕ), (∀ k, 0 < k → k < t → par k < k) ∧ F ⊴ treeGraph t par := by
  set n := Fintype.card W
  let root : W → W := fun v => (F.connectedComponentMk v).out
  have hreach : ∀ v, F.Reachable (root v) v := by
    intro v
    apply SimpleGraph.ConnectedComponent.exact
    exact Quot.out_eq _
  have hroot : ∀ v w, F.Adj v w → root v = root w := by
    intro v w h
    simp only [root, SimpleGraph.ConnectedComponent.sound h.reachable]
  let depth : W → ℕ := fun v => F.dist (root v) v
  have hdepth : ∀ v, depth v < n := by
    intro v
    obtain ⟨p, hp, hpl⟩ := (hreach v).exists_path_of_dist
    have := hp.length_lt
    simp only [depth]
    omega
  let idx : W → ℕ := fun v => (Fintype.equivFin W v).val
  have hidx : ∀ v, idx v < n := fun v => (Fintype.equivFin W v).isLt
  let key : W → ℕ := fun v => depth v * n + idx v
  have hkey_inj : ∀ v w, key v = key w → v = w := by
    intro v w h
    have := encode_inj (hidx v) (hidx w) h
    exact (Fintype.equivFin W).injective (Fin.ext this.2)
  have hkey_lt : ∀ v, key v < n * n := fun v => encode_lt (hdepth v) (hidx v)
  -- an earlier neighbour is one level closer to the root
  have hlevel : ∀ v w, F.Adj v w → key w < key v → depth v = depth w + 1 := by
    intro v w hvw hk
    have h := hF.dist_eq_dist_add_one_of_adj_of_reachable (root v) hvw (hreach v)
    have hrw : root w = root v := (hroot v w hvw).symm
    simp only [depth, hrw]
    rcases h with h | h
    · exact h
    · exfalso
      have h1 : depth w = depth v + 1 := by simp only [depth, hrw]; exact h
      have h2 : (depth v + 1) * n ≤ depth w * n := by rw [h1]
      have h3 := hidx v
      simp only [key] at hk
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  have huniq : ∀ v w1 w2, F.Adj v w1 → F.Adj v w2 → key w1 < key v → key w2 < key v →
      w1 = w2 := by
    intro v w1 w2 h1 h2 hk1 hk2
    obtain ⟨q, hq, hql⟩ := (hreach v).exists_path_of_dist
    have hpen : ∀ w, F.Adj v w → key w < key v → w = q.penultimate := by
      intro w hw hkw
      have hlev := hlevel v w hw hkw
      have hrw : root w = root v := (hroot v w hw).symm
      have hr : F.Reachable (root v) w := hrw ▸ hreach w
      obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
      have hvp : v ∉ p.support := by
        intro hv
        have hle := SimpleGraph.Walk.length_takeUntil_le_length p hv
        have hd := SimpleGraph.dist_le (p.takeUntil v hv)
        simp only [depth, hrw] at hlev
        omega
      have hwq := hF.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hw hvp
      exact hF.eq_penultimate_of_adj_end hq hw hwq
    rw [hpen w1 h1 hk1, hpen w2 h2 hk2]
  let par : ℕ → ℕ := fun m =>
    if h : ∃ v, 2 * key v + 2 = m then
      (if h2 : ∃ w, F.Adj h.choose w ∧ key w < key h.choose then 2 * key h2.choose + 2 else m - 1)
    else 0
  have hparφ : ∀ v w, par (2 * key w + 2) = 2 * key v + 2 ↔ F.Adj w v ∧ key v < key w := by
    intro v w
    have h : ∃ u, 2 * key u + 2 = 2 * key w + 2 := ⟨w, rfl⟩
    have hc : h.choose = w := hkey_inj _ _ (by have := h.choose_spec; omega)
    simp only [par, h, ↓reduceDIte]
    generalize h.choose = c at hc ⊢
    subst hc
    by_cases h2 : ∃ u, F.Adj c u ∧ key u < key c
    · simp only [h2, ↓reduceDIte]
      have hs := h2.choose_spec
      constructor
      · intro he
        have : h2.choose = v := hkey_inj _ _ (by omega)
        rw [← this]; exact hs
      · rintro ⟨hwv, hkv⟩
        rw [huniq c _ _ hs.1 hwv hs.2 hkv]
    · simp only [h2, ↓reduceDIte]
      constructor
      · intro he; omega
      · rintro ⟨hwv, hkv⟩
        exact (h2 ⟨v, hwv, hkv⟩).elim
  refine ⟨2 * (n * n) + 2, par, ?_, ?_⟩
  · intro k hk0 _
    simp only [par]
    split
    · split
      · rename_i h h2
        have := h2.choose_spec.2
        have := h.choose_spec
        omega
      · omega
    · exact hk0
  · refine ⟨⟨⟨fun v => ⟨2 * key v + 2, by have := hkey_lt v; omega⟩, ?_⟩, ?_⟩⟩
    · intro v w h
      simp only [Fin.mk.injEq] at h
      exact hkey_inj v w (by omega)
    · intro v w
      show (treeGraph _ par).Adj ⟨2 * key v + 2, _⟩ ⟨2 * key w + 2, _⟩ ↔ F.Adj v w
      simp only [treeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
      constructor
      · rintro ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩
        · exact ((hparφ v w).1 h).1.symm
        · exact ((hparφ w v).1 h).1
      · intro h
        refine ⟨fun he => h.ne (hkey_inj v w (by omega)), ?_⟩
        rcases lt_or_gt_of_ne (fun he : key v = key w => h.ne (hkey_inj v w he)) with hl | hl
        · exact Or.inl ⟨by omega, (hparφ v w).2 ⟨h.symm, hl⟩⟩
        · exact Or.inr ⟨by omega, (hparφ w v).2 ⟨h, hl⟩⟩

end Forest

/-! ## Main theorem -/

/-- **Gyárfás–Sumner for set-defined graphs.**  Fix a dimension `d` and a finite forest `F`.
There is a constant `C` such that every finite graph `G` whose vertices are represented by
distinct `d`-tuples of labels, with adjacency of distinct vertices decided by a common Boolean
test `P` of the cross-equality pattern `{(i,j) : x i = y j}`, and with no induced copy of `F`,
satisfies `χ(G) ≤ C ω(G)^(2^d - 1)`; here `ω(G) ≤ w` is expressed by `G.CliqueFree (w + 1)`. -/
theorem gyarfas_sumner_set_defined (d : ℕ) {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hF : F.IsAcyclic) :
    ∃ C : ℕ, ∀ {V : Type u} {L : Type v} [Fintype V] (G : SimpleGraph V) (f : V → Fin d → L),
      Function.Injective f → ∀ P : Finset (Fin d × Fin d) → Prop,
      (∀ x y, x ≠ y → (G.Adj x y ↔ P (crossEq (f x) (f y)))) → ¬ F ⊴ G →
      ∀ w : ℕ, G.CliqueFree (w + 1) → G.Colorable (C * w ^ (2 ^ d - 1)) := by
  obtain ⟨t, par, hpar, hFT⟩ := forest_in_tree F hF
  refine ⟨(2 ^ d) ^ d * Bconst d t, ?_⟩
  intro V L _ G f hf P hadj hFG w hw
  exact colorable_of_tree G f hf P hadj hpar (fun h => hFG (hFT.trans h)) w hw

/-- The same theorem with Mathlib's chromatic number and clique number. -/
theorem gyarfas_sumner_set_defined_chromaticNumber (d : ℕ) {W : Type*} [Fintype W]
    (F : SimpleGraph W) (hF : F.IsAcyclic) :
    ∃ C : ℕ, ∀ {V : Type u} {L : Type v} [Fintype V] (G : SimpleGraph V) (f : V → Fin d → L),
      Function.Injective f → ∀ P : Finset (Fin d × Fin d) → Prop,
      (∀ x y, x ≠ y → (G.Adj x y ↔ P (crossEq (f x) (f y)))) → ¬ F ⊴ G →
      G.chromaticNumber ≤ ((C * G.cliqueNum ^ (2 ^ d - 1) : ℕ) : ℕ∞) := by
  obtain ⟨C, hC⟩ := gyarfas_sumner_set_defined.{u, v} d F hF
  refine ⟨C, ?_⟩
  intro V L _ G f hf P hadj hFG
  apply SimpleGraph.Colorable.chromaticNumber_le
  apply hC G f hf P hadj hFG
  intro s hs
  have := hs.isClique.card_le_cliqueNum
  rw [hs.card_eq] at this
  omega

theorem crossEq_swap {ι : Type*} [Fintype ι] {L : Type*} (x y : ι → L) :
    crossEq y x = (crossEq x y).image Prod.swap := by
  ext ⟨i, j⟩
  simp only [mem_crossEq, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · intro h; exact ⟨j, i, h.symm, rfl, rfl⟩
  · rintro ⟨a, b, h, rfl, rfl⟩; exact h.symm

/-- The version with a directed test `D`, whose underlying simple graph joins `x` and `y` when
`D` accepts either `R(x,y)` or `R(y,x)`. -/
theorem gyarfas_sumner_set_defined_directed (d : ℕ) {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hF : F.IsAcyclic) :
    ∃ C : ℕ, ∀ {V : Type u} {L : Type v} [Fintype V] (G : SimpleGraph V) (f : V → Fin d → L),
      Function.Injective f → ∀ D : Finset (Fin d × Fin d) → Prop,
      (∀ x y, x ≠ y → (G.Adj x y ↔ D (crossEq (f x) (f y)) ∨ D (crossEq (f y) (f x)))) →
      ¬ F ⊴ G →
      ∀ w : ℕ, G.CliqueFree (w + 1) → G.Colorable (C * w ^ (2 ^ d - 1)) := by
  obtain ⟨C, hC⟩ := gyarfas_sumner_set_defined.{u, v} d F hF
  refine ⟨C, ?_⟩
  intro V L _ G f hf D hadj
  apply hC G f hf (fun R => D R ∨ D (R.image Prod.swap))
  intro x y hxy
  rw [hadj x y hxy, crossEq_swap (f x) (f y)]
  convert Iff.rfl

end

end GyarfasSumnerSetDefined
