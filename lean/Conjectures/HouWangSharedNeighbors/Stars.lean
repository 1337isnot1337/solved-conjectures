import Conjectures.HouWangSharedNeighbors.Embed

/-!
# The two embeddings of the upper bound

A vertex off `W` is good if it forms a rich pair with every point of `W`. A linear star off `W`
whose petals contain good points gives the expanded tree. So do two disjoint stars with one petal
fewer, if some point of `W` has enough usable pairs inside `W`.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r L : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}
  {W : Finset (Fin n)}

/-- `p` lies off `W` and forms a rich pair with every point of `W`. -/
def Good (F : Family n) (L : ℕ) (W : Finset (Fin n)) (p : Fin n) : Prop :=
  p ∉ W ∧ ∀ w ∈ W, Rich F L {w, p}

/-- The good points. -/
def goods (F : Family n) (L : ℕ) (W : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (Good F L W)

/-- `E` lists the petals of a linear star with centre `c` off `W`, each with a good point other
than the centre. -/
structure IsStar (F : Family n) (L : ℕ) (W : Finset (Fin n)) {j : ℕ} (c : Fin n)
    (E : Fin j → Finset (Fin n)) : Prop where
  mem : ∀ i, E i ∈ F ∧ c ∈ E i ∧ Disjoint (E i) W
  inter : ∀ i i', i ≠ i' → E i ∩ E i' = {c}
  good : ∀ i, ∃ p ∈ E i, p ≠ c ∧ Good F L W p

/-- Index the petals of a star by a given set of size `j`. -/
lemma IsStar.relabel {j : ℕ} {c : Fin n} {E : Fin j → Finset (Fin n)} (h : IsStar F L W c E)
    (N : Finset (Fin m)) (hN : N.card = j) :
    ∃ (D : Fin m → Finset (Fin n)) (q : Fin m → Fin n),
      (∀ y ∈ N, D y ∈ F ∧ c ∈ D y ∧ Disjoint (D y) W ∧ q y ∈ D y ∧ q y ≠ c ∧ Good F L W (q y) ∧
        ∃ i, D y = E i) ∧ ∀ y ∈ N, ∀ y' ∈ N, y ≠ y' → D y ∩ D y' = {c} := by
  choose p hp using h.good
  let e := equivFinOfCardEq hN
  refine ⟨fun y => if hy : y ∈ N then E (e ⟨y, hy⟩) else ∅,
    fun y => if hy : y ∈ N then p (e ⟨y, hy⟩) else c, fun y hy => ?_, fun y hy y' hy' hne => ?_⟩
  · simp only [hy, ↓reduceDIte]
    have := h.mem (e ⟨y, hy⟩)
    have := hp (e ⟨y, hy⟩)
    exact ⟨by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, _, rfl⟩
  · simp only [hy, hy', ↓reduceDIte]
    exact h.inter _ _ fun he => hne (congrArg Subtype.val (e.injective he))

variable (hr : ∀ E ∈ F, E.card = r) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
  (hW : W.card + 1 = A.card) (hL : m + 2 * (m * m * r) ≤ L)
include hr hp hW hL

/-- **One star.** -/
theorem star_embeds {k : ℕ} {a₀ : Fin m} (ha : a₀ ∈ A) (hk : (nb T a₀).card = k) {c : Fin n}
    {E : Fin k → Finset (Fin n)} (hE : IsStar F L W c E) (hc : c ∉ W)
    (hG : m + (k * r + 1) ≤ (goods F L W).card) : ¬ Free T r F := by
  obtain ⟨D, q, hD, hDD⟩ := hE.relabel (nb T a₀) hk
  set N := nb T a₀ with hN
  have haN : a₀ ∉ N := fun h => (mem_nb.mp h).ne rfl
  set U := insert c (univ.biUnion E) with hU
  have hUc : U.card ≤ k * r + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    simpa using card_biUnion_le_card_mul univ E r fun i _ => (hr _ (hE.mem i).1).le
  have hDU : ∀ y ∈ N, D y ⊆ U := fun y hy => by
    obtain ⟨i, hi⟩ := (hD y hy).2.2.2.2.2.2
    rw [hi]; exact (subset_biUnion_of_mem E (mem_univ i)).trans (subset_insert _ _)
  have hUW : Disjoint U W := by
    rw [hU, disjoint_insert_left, disjoint_biUnion_left]
    exact ⟨hc, fun i _ => (hE.mem i).2.2⟩
  let f : Fin m → Fin n := fun x => if x = a₀ then c else q x
  have fa : f a₀ = c := by simp [f]
  have fN : ∀ y ∈ N, f y = q y := fun y hy => by
    simp [f, show y ≠ a₀ from fun e => haN (e ▸ hy)]
  have qU : ∀ y ∈ N, q y ∈ U := fun y hy => hDU y hy (hD y hy).2.2.2.1
  have qinj : ∀ y ∈ N, ∀ y' ∈ N, q y ∈ D y' → y = y' := by
    intro y hy y' hy' h
    by_contra hne
    have : q y ∈ D y ∩ D y' := mem_inter.mpr ⟨(hD y hy).2.2.2.1, h⟩
    rw [hDD y hy y' hy' hne, mem_singleton] at this
    exact (hD y hy).2.2.2.2.1 this
  have hfinj : Set.InjOn f (insert a₀ N : Finset (Fin m)) := by
    intro x hx y hy h
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · rw [fa, fN y hy] at h; exact absurd h.symm (hD y hy).2.2.2.2.1
    · rw [fa, fN x hx] at h; exact absurd h (hD x hx).2.2.2.2.1
    · rw [fN x hx, fN y hy] at h
      exact qinj x hx y hy (h ▸ (hD y hy).2.2.2.1)
  have hfU : (insert a₀ N).image f ⊆ U := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp hx with rfl | hx
    · rw [fa]; exact mem_insert_self _ _
    · rw [fN x hx]; exact qU x hx
  have hNA : ∀ y ∈ N, y ∉ A := fun y hy => (hp _ _ (mem_nb.mp hy)).mp ha
  obtain ⟨g, g0, g1, ginj⟩ := extend_into (insert a₀ N) (A.erase a₀) f hfinj
    (by
      rw [disjoint_left]; intro x hx hx'
      rcases mem_insert.mp hx with rfl | hx
      · simp at hx'
      · exact hNA x hx (mem_of_mem_erase hx'))
    W (disjoint_of_subset_right hfU hUW.symm) (by rw [card_erase_of_mem ha]; omega)
  set S := insert a₀ N ∪ A.erase a₀ with hS
  have hgS : S.image g ⊆ U ∪ W := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hx with hx | hx
    · rw [g0 x hx]; exact mem_union_left _ (hfU (mem_image_of_mem _ hx))
    · exact mem_union_right _ (g1 x hx)
  have hgoodW : Disjoint (goods F L W) W := by
    rw [disjoint_left]; intro z hz; exact (mem_filter.mp hz).2.1
  obtain ⟨φ, p0, p1, pinj⟩ := extend_into S (univ \ S) g ginj disjoint_sdiff (goods F L W \ U)
    (disjoint_of_subset_right hgS (disjoint_union_right.mpr
      ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hgoodW⟩))
    (by
      have h1 := le_card_sdiff U (goods F L W)
      have h2 : (univ \ S).card ≤ m := (card_le_univ _).trans (by simp)
      omega)
  have pinj' : Function.Injective φ := by
    rw [union_sdiff_of_subset (subset_univ S)] at pinj
    intro x y h; exact pinj (by simp) (by simp) h
  have φa : φ a₀ = c := by rw [p0 _ (by simp [hS]), g0 _ (by simp), fa]
  have φN : ∀ y ∈ N, φ y = q y := fun y hy => by
    rw [p0 _ (by simp [hS, hy]), g0 _ (by simp [hy]), fN y hy]
  have φA : ∀ x ∈ A, x ≠ a₀ → φ x ∈ W := fun x hx hne => by
    have : x ∈ A.erase a₀ := mem_erase.mpr ⟨hne, hx⟩
    rw [p0 _ (mem_union_right _ this)]; exact g1 x this
  have φB : ∀ y, y ∉ A → y ∉ N → φ y ∈ goods F L W \ U := fun y hy hyN => p1 y (by
    simp only [mem_sdiff, mem_univ, true_and, hS, mem_union, mem_insert, mem_erase]
    rintro ((rfl | h) | h)
    exacts [hy ha, hyN h, hy h.2])
  refine not_free_of_mixed hr hp ⟨φ, pinj'⟩ (fun x _ => x = a₀) (fun _ y => D y) ?_ ?_ ?_ hL
  · rintro x y hx hxy rfl
    have hy : y ∈ N := mem_nb.mpr hxy
    have h := hD y hy
    refine ⟨h.1, ?_, ?_, fun z hz => ?_⟩
    · show φ x ∈ _; rw [φa]; exact h.2.1
    · show φ y ∈ _; rw [φN y hy]; exact h.2.2.2.1
    · change φ z ∈ D y at hz
      by_cases h1 : z = x
      · exact Or.inl h1
      by_cases h3 : z ∈ N
      · rw [φN z h3] at hz; exact Or.inr (qinj z h3 y hy hz)
      by_cases h4 : z ∈ A
      · exact absurd (φA z h4 h1) (disjoint_left.mp h.2.2.1 hz)
      · exact absurd (hDU y hy hz) (mem_sdiff.mp (φB z h4 h3)).2
  · rintro x y x' y' hx hxy rfl hx' hxy' rfl hne z hz hz'
    have := hDD y (mem_nb.mpr hxy) y' (mem_nb.mpr hxy') (fun e => hne (by rw [e]))
    have hz : z ∈ D y ∩ D y' := mem_inter.mpr ⟨hz, hz'⟩
    rw [this, mem_singleton] at hz
    exact mem_image.mpr ⟨x', mem_univ _, by rw [hz]; exact φa⟩
  · intro x y hx hxy hxa
    show Rich F L {φ x, φ y}
    have hyA := (hp _ _ hxy).mp hx
    have : Good F L W (φ y) := by
      by_cases hy : y ∈ N
      · rw [φN y hy]; exact (hD y hy).2.2.2.2.2.1
      · exact (mem_filter.mp (mem_sdiff.mp (φB y hyA hy)).1).2
    exact this.2 _ (φA x hx hxa)

/-- **Two stars with a shared neighbour.** The set `Nw` lists usable neighbours of `w₀` inside `W`.
The pair of `w₀` and `w'` may be realised by the single member `F₀`. -/
theorem two_stars_embed {d : ℕ} (hd : 1 ≤ d) {x₁ x₂ y₀ : Fin m} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hx : x₁ ≠ x₂) (hy₁ : T.Adj x₁ y₀) (hy₂ : T.Adj x₂ y₀) (hd₁ : (nb T x₁).card = d + 1)
    (hd₂ : (nb T x₂).card = d + 1) (hcap : ∀ y, T.Adj x₁ y → T.Adj x₂ y → y = y₀)
    {c₁ c₂ : Fin n} {E₁ E₂ : Fin d → Finset (Fin n)} (hE₁ : IsStar F L W c₁ E₁)
    (hE₂ : IsStar F L W c₂ E₂) (hEE : ∀ i i', Disjoint (E₁ i) (E₂ i'))
    (hc₁ : Good F L W c₁) (hc₂ : Good F L W c₂)
    {w₀ w' : Fin n} (hw₀ : w₀ ∈ W) (Nw F₀ : Finset (Fin n)) (hNw : Nw ⊆ W.erase w₀)
    (hNc : (nb T y₀).card ≤ Nw.card + 2) (hNr : ∀ w ∈ Nw, w ≠ w' → Rich F L {w₀, w})
    (hF₀r : F₀.card ≤ r)
    (hF₀ : w' ∈ Nw → F₀ ∈ F ∧ F₀ ∩ W = {w₀, w'} ∧ (∀ i, Disjoint F₀ (E₁ i)) ∧
      ∀ i, Disjoint F₀ (E₂ i))
    (hG : m + (2 * (d * r) + r) ≤ (goods F L W).card) : ¬ Free T r F := by
  set N₁ := (nb T x₁).erase y₀ with hN₁
  set N₂ := (nb T x₂).erase y₀ with hN₂
  have c1 : N₁.card = d := by rw [hN₁, card_erase_of_mem (mem_nb.mpr hy₁), hd₁]; omega
  have c2 : N₂.card = d := by rw [hN₂, card_erase_of_mem (mem_nb.mpr hy₂), hd₂]; omega
  obtain ⟨D₁, q₁, hD₁, hDD₁⟩ := hE₁.relabel N₁ c1
  obtain ⟨D₂, q₂, hD₂, hDD₂⟩ := hE₂.relabel N₂ c2
  have m1 : ∀ {y}, y ∈ N₁ ↔ y ≠ y₀ ∧ T.Adj x₁ y := by intro y; rw [hN₁, mem_erase, mem_nb]
  have m2 : ∀ {y}, y ∈ N₂ ↔ y ≠ y₀ ∧ T.Adj x₂ y := by intro y; rw [hN₂, mem_erase, mem_nb]
  have hy₀A : y₀ ∉ A := (hp _ _ hy₁).mp hx₁
  have hN₁A : ∀ y ∈ N₁, y ∉ A := fun y hy => (hp _ _ (m1.mp hy).2).mp hx₁
  have hN₂A : ∀ y ∈ N₂, y ∉ A := fun y hy => (hp _ _ (m2.mp hy).2).mp hx₂
  have hN₁₂ : ∀ y ∈ N₁, y ∉ N₂ := fun y hy hy' =>
    (m1.mp hy).1 (hcap y (m1.mp hy).2 (m2.mp hy').2)
  set U₁ := univ.biUnion E₁ with hU₁
  set U₂ := univ.biUnion E₂ with hU₂
  have cU₁ : U₁.card ≤ d * r := by
    simpa using card_biUnion_le_card_mul univ E₁ r fun i _ => (hr _ (hE₁.mem i).1).le
  have cU₂ : U₂.card ≤ d * r := by
    simpa using card_biUnion_le_card_mul univ E₂ r fun i _ => (hr _ (hE₂.mem i).1).le
  have hDU₁ : ∀ y ∈ N₁, D₁ y ⊆ U₁ := fun y hy => by
    obtain ⟨i, hi⟩ := (hD₁ y hy).2.2.2.2.2.2
    rw [hi]; exact subset_biUnion_of_mem E₁ (mem_univ i)
  have hDU₂ : ∀ y ∈ N₂, D₂ y ⊆ U₂ := fun y hy => by
    obtain ⟨i, hi⟩ := (hD₂ y hy).2.2.2.2.2.2
    rw [hi]; exact subset_biUnion_of_mem E₂ (mem_univ i)
  have hcU₁ : c₁ ∈ U₁ := mem_biUnion.mpr ⟨⟨0, hd⟩, mem_univ _, (hE₁.mem _).2.1⟩
  have hcU₂ : c₂ ∈ U₂ := mem_biUnion.mpr ⟨⟨0, hd⟩, mem_univ _, (hE₂.mem _).2.1⟩
  have hUU : Disjoint U₁ U₂ := by
    rw [hU₁, hU₂, disjoint_biUnion_left]; intro i _
    rw [disjoint_biUnion_right]; exact fun i' _ => hEE i i'
  have hUW₁ : Disjoint U₁ W := by
    rw [hU₁, disjoint_biUnion_left]; exact fun i _ => (hE₁.mem i).2.2
  have hUW₂ : Disjoint U₂ W := by
    rw [hU₂, disjoint_biUnion_left]; exact fun i _ => (hE₂.mem i).2.2
  have u12 : ∀ {z}, z ∈ U₁ → z ∉ U₂ := fun h h' => disjoint_left.mp hUU h h'
  have u1w : ∀ {z}, z ∈ U₁ → z ∉ W := fun h h' => disjoint_left.mp hUW₁ h h'
  have u2w : ∀ {z}, z ∈ U₂ → z ∉ W := fun h h' => disjoint_left.mp hUW₂ h h'
  have q1U : ∀ y ∈ N₁, q₁ y ∈ U₁ := fun y hy => hDU₁ y hy (hD₁ y hy).2.2.2.1
  have q2U : ∀ y ∈ N₂, q₂ y ∈ U₂ := fun y hy => hDU₂ y hy (hD₂ y hy).2.2.2.1
  have qinj₁ : ∀ y ∈ N₁, ∀ y' ∈ N₁, q₁ y ∈ D₁ y' → y = y' := by
    intro y hy y' hy' h
    by_contra hne
    have : q₁ y ∈ D₁ y ∩ D₁ y' := mem_inter.mpr ⟨(hD₁ y hy).2.2.2.1, h⟩
    rw [hDD₁ y hy y' hy' hne, mem_singleton] at this
    exact (hD₁ y hy).2.2.2.2.1 this
  have qinj₂ : ∀ y ∈ N₂, ∀ y' ∈ N₂, q₂ y ∈ D₂ y' → y = y' := by
    intro y hy y' hy' h
    by_contra hne
    have : q₂ y ∈ D₂ y ∩ D₂ y' := mem_inter.mpr ⟨(hD₂ y hy).2.2.2.1, h⟩
    rw [hDD₂ y hy y' hy' hne, mem_singleton] at this
    exact (hD₂ y hy).2.2.2.2.1 this
  let f : Fin m → Fin n := fun x => if x = x₁ then c₁ else if x = x₂ then c₂ else
    if x = y₀ then w₀ else if x ∈ N₁ then q₁ x else q₂ x
  have ne1 : y₀ ≠ x₁ := fun e => hy₀A (e ▸ hx₁)
  have ne2 : y₀ ≠ x₂ := fun e => hy₀A (e ▸ hx₂)
  have f1 : f x₁ = c₁ := by simp [f]
  have f2 : f x₂ = c₂ := by simp [f, hx.symm]
  have f0 : f y₀ = w₀ := by simp [f, ne1, ne2]
  have fN₁ : ∀ y ∈ N₁, f y = q₁ y := fun y hy => by
    simp [f, show y ≠ x₁ from fun e => hN₁A y hy (e ▸ hx₁),
      show y ≠ x₂ from fun e => hN₁A y hy (e ▸ hx₂), (m1.mp hy).1, hy]
  have fN₂ : ∀ y ∈ N₂, f y = q₂ y := fun y hy => by
    simp [f, show y ≠ x₁ from fun e => hN₂A y hy (e ▸ hx₁),
      show y ≠ x₂ from fun e => hN₂A y hy (e ▸ hx₂), (m2.mp hy).1,
      show y ∉ N₁ from fun h => hN₁₂ y h hy]
  set S₀ : Finset (Fin m) := {x₁, x₂, y₀} ∪ (N₁ ∪ N₂) with hS₀
  have memS₀ : ∀ {x}, x ∈ S₀ ↔ x = x₁ ∨ x = x₂ ∨ x = y₀ ∨ x ∈ N₁ ∨ x ∈ N₂ := by
    intro x; simp only [hS₀, mem_union, mem_insert, mem_singleton]; tauto
  have val : ∀ x ∈ S₀, (x = x₁ ∧ f x = c₁) ∨ (x = x₂ ∧ f x = c₂) ∨ (x = y₀ ∧ f x = w₀) ∨
      (x ∈ N₁ ∧ f x = q₁ x) ∨ (x ∈ N₂ ∧ f x = q₂ x) := by
    intro x hx'
    rcases memS₀.mp hx' with h | h | h | h | h
    · exact Or.inl ⟨h, h ▸ f1⟩
    · exact Or.inr (Or.inl ⟨h, h ▸ f2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h ▸ f0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, fN₁ x h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, fN₂ x h⟩)))
  have hfinj : Set.InjOn f (S₀ : Finset (Fin m)) := by
    intro x hx' y hy h
    rcases val x hx' with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases val y hy with ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
      rw [e1, e3] at h
    · rw [h1, h3]
    · exact absurd hcU₂ (u12 (h ▸ hcU₁))
    · exact absurd hw₀ (u1w (h ▸ hcU₁))
    · exact absurd h.symm (hD₁ y h3).2.2.2.2.1
    · exact absurd (q2U y h3) (u12 (h ▸ hcU₁))
    · exact absurd hcU₂ (u12 (h ▸ hcU₁))
    · rw [h1, h3]
    · exact absurd hw₀ (u2w (h ▸ hcU₂))
    · exact absurd hcU₂ (u12 (h ▸ q1U y h3))
    · exact absurd h.symm (hD₂ y h3).2.2.2.2.1
    · exact absurd hw₀ (u1w (h ▸ hcU₁))
    · exact absurd hw₀ (u2w (h ▸ hcU₂))
    · rw [h1, h3]
    · exact absurd hw₀ (u1w (h ▸ q1U y h3))
    · exact absurd hw₀ (u2w (h ▸ q2U y h3))
    · exact absurd h (hD₁ x h1).2.2.2.2.1
    · exact absurd hcU₂ (u12 (h ▸ q1U x h1))
    · exact absurd hw₀ (u1w (h ▸ q1U x h1))
    · exact qinj₁ x h1 y h3 (h ▸ (hD₁ y h3).2.2.2.1)
    · exact absurd (q2U y h3) (u12 (h ▸ q1U x h1))
    · exact absurd (q2U x h1) (u12 (h ▸ hcU₁))
    · exact absurd h (hD₂ x h1).2.2.2.2.1
    · exact absurd hw₀ (u2w (h ▸ q2U x h1))
    · exact absurd (q2U x h1) (u12 (h ▸ q1U y h3))
    · exact qinj₂ x h1 y h3 (h ▸ (hD₂ y h3).2.2.2.1)
  have hfS₀ : ∀ x ∈ S₀, f x ∈ U₁ ∪ U₂ ∨ f x = w₀ := by
    intro x hx'
    rcases memS₀.mp hx' with rfl | rfl | rfl | h | h
    · rw [f1]; exact Or.inl (mem_union_left _ hcU₁)
    · rw [f2]; exact Or.inl (mem_union_right _ hcU₂)
    · exact Or.inr f0
    · rw [fN₁ x h]; exact Or.inl (mem_union_left _ (q1U x h))
    · rw [fN₂ x h]; exact Or.inl (mem_union_right _ (q2U x h))
  have hWf : Disjoint (W.erase w₀) (S₀.image f) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hz'
    rcases hfS₀ x hx' with h | h
    · rcases mem_union.mp h with h | h
      exacts [u1w h (mem_of_mem_erase hz), u2w h (mem_of_mem_erase hz)]
    · exact (ne_of_mem_erase hz) h
  -- the remaining neighbours of `y₀`
  set S₁ := ((nb T y₀).erase x₁).erase x₂ with hS₁
  have hx₂S : x₂ ∈ (nb T y₀).erase x₁ := mem_erase.mpr ⟨hx.symm, mem_nb.mpr hy₂.symm⟩
  have cS₁ : S₁.card + 2 = (nb T y₀).card := by
    have h1 := card_erase_add_one hx₂S
    rw [← hS₁] at h1
    have h3 := card_erase_add_one (mem_nb.mpr hy₁.symm : x₁ ∈ nb T y₀)
    omega
  have memS₁ : ∀ {x}, x ∈ S₁ ↔ x ≠ x₂ ∧ x ≠ x₁ ∧ T.Adj y₀ x := by
    intro x; rw [hS₁, mem_erase, mem_erase, mem_nb]
  have hS₁A : S₁ ⊆ A := fun x hx' => (hp _ _ (memS₁.mp hx').2.2.symm).mpr hy₀A
  have hAS₀ : ∀ x ∈ A, x ∈ S₀ → x = x₁ ∨ x = x₂ := by
    intro x hx' h
    rcases memS₀.mp h with h | h | h | h | h
    exacts [Or.inl h, Or.inr h, absurd (h ▸ hx') hy₀A, absurd hx' (hN₁A x h), absurd hx' (hN₂A x h)]
  have hS₀₁ : Disjoint S₀ S₁ := by
    rw [disjoint_left]; intro x h h'
    rcases hAS₀ x (hS₁A h') h with e | e
    exacts [(memS₁.mp h').2.1 e, (memS₁.mp h').1 e]
  obtain ⟨g, g0, g1, ginj⟩ := extend_into S₀ S₁ f hfinj hS₀₁ Nw
    (disjoint_of_subset_left hNw hWf) (by omega)
  -- the rest of `A`
  set S₂ := A \ (S₀ ∪ S₁) with hS₂
  have hgS : ∀ x ∈ S₀ ∪ S₁, g x ∈ U₁ ∪ U₂ ∨ g x = w₀ ∨ g x ∈ S₁.image g := by
    intro x hx'
    rcases mem_union.mp hx' with h | h
    · rw [g0 x h]; exact (hfS₀ x h).imp id Or.inl
    · exact Or.inr (Or.inr (mem_image_of_mem _ h))
  have hAc : S₂.card + S₁.card + 2 = A.card := by
    have h1 : (A \ (S₀ ∪ S₁)) = ((A.erase x₁).erase x₂) \ S₁ := by
      ext x; simp only [mem_sdiff, mem_union, mem_erase, not_or]
      constructor
      · rintro ⟨h1, h3, h4⟩
        exact ⟨⟨fun e => h3 (memS₀.mpr (Or.inr (Or.inl e))), fun e => h3 (memS₀.mpr (Or.inl e)), h1⟩,
          h4⟩
      · rintro ⟨⟨h1, h3, h4⟩, h5⟩
        exact ⟨h4, fun h => (hAS₀ x h4 h).elim h3 h1, h5⟩
    have h3 : S₁ ⊆ (A.erase x₁).erase x₂ := fun x hx' =>
      mem_erase.mpr ⟨(memS₁.mp hx').1, mem_erase.mpr ⟨(memS₁.mp hx').2.1, hS₁A hx'⟩⟩
    have h4 := card_erase_add_one (mem_erase.mpr ⟨hx.symm, hx₂⟩ : x₂ ∈ A.erase x₁)
    have h5 := card_erase_add_one hx₁
    have h6 := card_le_card h3
    rw [hS₂, h1, card_sdiff_of_subset h3]; omega
  have hgS₁ : S₁.image g ⊆ W.erase w₀ := by
    intro z hz; obtain ⟨x, hx', rfl⟩ := mem_image.mp hz; exact hNw (g1 x hx')
  have cgS₁ : (S₁.image g).card = S₁.card :=
    card_image_of_injOn (ginj.mono (by intro x h; simp [mem_coe.mp h]))
  obtain ⟨g', g0', g1', ginj'⟩ := extend_into (S₀ ∪ S₁) S₂ g ginj disjoint_sdiff
    (W.erase w₀ \ S₁.image g) (by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨hz, hzn⟩ := mem_sdiff.mp hz
      obtain ⟨x, hx', rfl⟩ := mem_image.mp hz'
      rcases hgS x hx' with h | h | h
      · rcases mem_union.mp h with h | h
        exacts [u1w h (mem_of_mem_erase hz), u2w h (mem_of_mem_erase hz)]
      · exact (ne_of_mem_erase hz) h
      · exact hzn h) (by
      rw [card_sdiff_of_subset hgS₁, cgS₁, card_erase_of_mem hw₀]; omega)
  set S := S₀ ∪ S₁ ∪ S₂ with hS
  have hG' : Disjoint (goods F L W \ (U₁ ∪ U₂ ∪ F₀)) (S.image g') := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨hz, hzn⟩ := mem_sdiff.mp hz
    have hzW : z ∉ W := (mem_filter.mp hz).2.1
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hz'
    rcases mem_union.mp hx' with h | h
    · rw [g0' x h] at hzW hzn
      rcases hgS x h with h | h | h
      · exact hzn (mem_union_left _ h)
      · exact hzW (h ▸ hw₀)
      · exact hzW (mem_of_mem_erase (hgS₁ h))
    · exact hzW (mem_of_mem_erase (mem_sdiff.mp (g1' x h)).1)
  obtain ⟨φ, p0, p1, pinj⟩ := extend_into S (univ \ S) g' ginj' disjoint_sdiff _ hG' (by
      have h1 := le_card_sdiff (U₁ ∪ U₂ ∪ F₀) (goods F L W)
      have h3 : (univ \ S).card ≤ m := (card_le_univ _).trans (by simp)
      have h4 := card_union_le (U₁ ∪ U₂) F₀
      have h5 := card_union_le U₁ U₂
      omega)
  have pinj' : Function.Injective φ := by
    rw [union_sdiff_of_subset (subset_univ S)] at pinj
    intro x y h; exact pinj (by simp) (by simp) h
  have φS₀ : ∀ x ∈ S₀, φ x = f x := fun x h => by
    rw [p0 x (by simp [hS, h]), g0' x (by simp [h]), g0 x h]
  have φ1 : φ x₁ = c₁ := by rw [φS₀ _ (memS₀.mpr (Or.inl rfl)), f1]
  have φ2 : φ x₂ = c₂ := by rw [φS₀ _ (memS₀.mpr (Or.inr (Or.inl rfl))), f2]
  have φ0 : φ y₀ = w₀ := by rw [φS₀ _ (memS₀.mpr (Or.inr (Or.inr (Or.inl rfl)))), f0]
  have φN₁ : ∀ y ∈ N₁, φ y = q₁ y := fun y hy => by
    rw [φS₀ y (memS₀.mpr (Or.inr (Or.inr (Or.inr (Or.inl hy))))), fN₁ y hy]
  have φN₂ : ∀ y ∈ N₂, φ y = q₂ y := fun y hy => by
    rw [φS₀ y (memS₀.mpr (Or.inr (Or.inr (Or.inr (Or.inr hy))))), fN₂ y hy]
  have φS₁ : ∀ x ∈ S₁, φ x ∈ Nw := fun x h => by
    rw [p0 x (by simp [hS, h]), g0' x (by simp [h])]; exact g1 x h
  have φA : ∀ x ∈ A, x ≠ x₁ → x ≠ x₂ → φ x ∈ W := by
    intro x hx' h1 h3
    by_cases h : x ∈ S₁
    · exact mem_of_mem_erase (hNw (φS₁ x h))
    · have : x ∈ S₂ := mem_sdiff.mpr ⟨hx', fun h' => (mem_union.mp h').elim
        (fun h' => (hAS₀ x hx' h').elim h1 h3) h⟩
      rw [p0 x (by simp [hS, this])]
      exact mem_of_mem_erase (mem_sdiff.mp (g1' x this)).1
  have φB : ∀ y, y ∉ A → y ≠ y₀ → y ∉ N₁ → y ∉ N₂ → φ y ∈ goods F L W \ (U₁ ∪ U₂ ∪ F₀) := by
    intro y hy h0 h1 h3
    refine p1 y (mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩)
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · rcases memS₀.mp h with h | h | h | h | h
        exacts [hy (h ▸ hx₁), hy (h ▸ hx₂), h0 h, h1 h, h3 h]
      · exact hy (hS₁A h)
    · exact hy (mem_sdiff.mp h).1
  -- where each value lies
  have loc : ∀ z, (z = x₁ ∨ z ∈ N₁) ∨ (z = x₂ ∨ z ∈ N₂) ∨ φ z ∈ W ∨
      φ z ∈ goods F L W \ (U₁ ∪ U₂ ∪ F₀) := by
    intro z
    by_cases h1 : z = x₁
    · exact Or.inl (Or.inl h1)
    by_cases h3 : z = x₂
    · exact Or.inr (Or.inl (Or.inl h3))
    by_cases hA : z ∈ A
    · exact Or.inr (Or.inr (Or.inl (φA z hA h1 h3)))
    by_cases h0 : z = y₀
    · subst h0; rw [φ0]; exact Or.inr (Or.inr (Or.inl hw₀))
    by_cases h4 : z ∈ N₁
    · exact Or.inl (Or.inr h4)
    by_cases h5 : z ∈ N₂
    · exact Or.inr (Or.inl (Or.inr h5))
    exact Or.inr (Or.inr (Or.inr (φB z hA h0 h4 h5)))
  have φU₁ : ∀ z, (z = x₁ ∨ z ∈ N₁) → φ z ∈ U₁ := by
    rintro z (rfl | h)
    · rw [φ1]; exact hcU₁
    · rw [φN₁ z h]; exact q1U z h
  have φU₂ : ∀ z, (z = x₂ ∨ z ∈ N₂) → φ z ∈ U₂ := by
    rintro z (rfl | h)
    · rw [φ2]; exact hcU₂
    · rw [φN₂ z h]; exact q2U z h
  have in1 : ∀ z, φ z ∈ U₁ → z = x₁ ∨ z ∈ N₁ := by
    intro z hz
    rcases loc z with h | h | h | h
    · exact h
    · exact absurd (φU₂ z h) (u12 hz)
    · exact absurd h (u1w hz)
    · exact absurd (mem_union_left _ (mem_union_left _ hz)) (mem_sdiff.mp h).2
  have in2 : ∀ z, φ z ∈ U₂ → z = x₂ ∨ z ∈ N₂ := by
    intro z hz
    rcases loc z with h | h | h | h
    · exact absurd hz (u12 (φU₁ z h))
    · exact h
    · exact absurd h (u2w hz)
    · exact absurd (mem_union_left _ (mem_union_right _ hz)) (mem_sdiff.mp h).2
  have hsp : ∀ x, x ∈ A → T.Adj x y₀ → x ≠ x₁ → x ≠ x₂ → φ x ∈ Nw := fun x _ h h1 h3 =>
    φS₁ x (memS₁.mpr ⟨h3, h1, h.symm⟩)
  have hF₀U : ∀ z, z ∈ F₀ → w' ∈ Nw → z ∉ U₁ ∧ z ∉ U₂ := by
    intro z hz hw
    obtain ⟨-, -, a, b⟩ := hF₀ hw
    constructor <;> intro h <;> obtain ⟨i, -, hi⟩ := mem_biUnion.mp h
    exacts [disjoint_left.mp (a i) hz hi, disjoint_left.mp (b i) hz hi]
  let Pre : Fin m → Fin m → Prop := fun x y =>
    (x = x₁ ∧ y ≠ y₀) ∨ (x = x₂ ∧ y ≠ y₀) ∨ (x ≠ x₁ ∧ x ≠ x₂ ∧ y = y₀ ∧ φ x = w')
  let D : Fin m → Fin m → Finset (Fin n) := fun x y =>
    if x = x₁ then D₁ y else if x = x₂ then D₂ y else F₀
  have dD1 : ∀ y, D x₁ y = D₁ y := fun y => by simp [D]
  have dD2 : ∀ y, D x₂ y = D₂ y := fun y => by simp [D, hx.symm]
  have dD0 : ∀ x y, x ≠ x₁ → x ≠ x₂ → D x y = F₀ := fun x y h1 h3 => by simp [D, h1, h3]
  refine not_free_of_mixed hr hp ⟨φ, pinj'⟩ Pre D ?_ ?_ ?_ hL
  · rintro x y hxA hxy (⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨h1, h3, rfl, hw⟩)
    · have hyN := m1.mpr ⟨hy, hxy⟩
      have h := hD₁ y hyN
      rw [dD1]
      refine ⟨h.1, ?_, ?_, fun z hz => ?_⟩
      · show φ x ∈ _; rw [φ1]; exact h.2.1
      · show φ y ∈ _; rw [φN₁ y hyN]; exact h.2.2.2.1
      · change φ z ∈ D₁ y at hz
        refine (in1 z (hDU₁ y hyN hz)).imp id fun hzN => ?_
        rw [φN₁ z hzN] at hz; exact qinj₁ z hzN y hyN hz
    · have hyN := m2.mpr ⟨hy, hxy⟩
      have h := hD₂ y hyN
      rw [dD2]
      refine ⟨h.1, ?_, ?_, fun z hz => ?_⟩
      · show φ x ∈ _; rw [φ2]; exact h.2.1
      · show φ y ∈ _; rw [φN₂ y hyN]; exact h.2.2.2.1
      · change φ z ∈ D₂ y at hz
        refine (in2 z (hDU₂ y hyN hz)).imp id fun hzN => ?_
        rw [φN₂ z hzN] at hz; exact qinj₂ z hzN y hyN hz
    · have hw' : w' ∈ Nw := hw ▸ hsp x hxA hxy h1 h3
      obtain ⟨a1, a2, -, -⟩ := hF₀ hw'
      have a3 : ∀ z ∈ ({w₀, w'} : Finset (Fin n)), z ∈ F₀ := fun z hz =>
        (mem_inter.mp (a2 ▸ hz)).1
      rw [dD0 _ _ h1 h3]
      refine ⟨a1, ?_, ?_, fun z hz => ?_⟩
      · show φ x ∈ _; rw [hw]; exact a3 _ (by simp)
      · show φ y ∈ _; rw [φ0]; exact a3 _ (by simp)
      · change φ z ∈ F₀ at hz
        rcases loc z with h | h | h | h
        · exact absurd (φU₁ z h) (hF₀U _ hz hw').1
        · exact absurd (φU₂ z h) (hF₀U _ hz hw').2
        · have : φ z ∈ F₀ ∩ W := mem_inter.mpr ⟨hz, h⟩
          rw [a2, mem_insert, mem_singleton] at this
          rcases this with h' | h'
          · exact Or.inr (pinj' (h'.trans φ0.symm))
          · exact Or.inl (pinj' (h'.trans hw.symm))
        · exact absurd (mem_union_right _ hz) (mem_sdiff.mp h).2
  · have im1 : c₁ ∈ univ.image φ := mem_image.mpr ⟨x₁, mem_univ _, φ1⟩
    have im2 : c₂ ∈ univ.image φ := mem_image.mpr ⟨x₂, mem_univ _, φ2⟩
    rintro x y x' y' hxA hxy (⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨h1, h3, rfl, hw⟩) hxA' hxy'
      (⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | ⟨h1', h3', rfl, hw'⟩) hne z hz hz'
    · rw [dD1] at hz hz'
      have : z ∈ D₁ y ∩ D₁ y' := mem_inter.mpr ⟨hz, hz'⟩
      rw [hDD₁ y (m1.mpr ⟨hy, hxy⟩) y' (m1.mpr ⟨hy', hxy'⟩) (fun e => hne (by rw [e])),
        mem_singleton] at this
      rw [this]; exact im1
    · rw [dD1] at hz; rw [dD2] at hz'
      exact absurd (hDU₂ y' (m2.mpr ⟨hy', hxy'⟩) hz') (u12 (hDU₁ y (m1.mpr ⟨hy, hxy⟩) hz))
    · rw [dD1] at hz; rw [dD0 _ _ h1' h3'] at hz'
      exact absurd (hDU₁ y (m1.mpr ⟨hy, hxy⟩) hz) (hF₀U z hz' (hw' ▸ hsp x' hxA' hxy' h1' h3')).1
    · rw [dD2] at hz; rw [dD1] at hz'
      exact absurd (hDU₂ y (m2.mpr ⟨hy, hxy⟩) hz) (u12 (hDU₁ y' (m1.mpr ⟨hy', hxy'⟩) hz'))
    · rw [dD2] at hz hz'
      have : z ∈ D₂ y ∩ D₂ y' := mem_inter.mpr ⟨hz, hz'⟩
      rw [hDD₂ y (m2.mpr ⟨hy, hxy⟩) y' (m2.mpr ⟨hy', hxy'⟩) (fun e => hne (by rw [e])),
        mem_singleton] at this
      rw [this]; exact im2
    · rw [dD2] at hz; rw [dD0 _ _ h1' h3'] at hz'
      exact absurd (hDU₂ y (m2.mpr ⟨hy, hxy⟩) hz) (hF₀U z hz' (hw' ▸ hsp x' hxA' hxy' h1' h3')).2
    · rw [dD0 _ _ h1 h3] at hz; rw [dD1] at hz'
      exact absurd (hDU₁ y' (m1.mpr ⟨hy', hxy'⟩) hz') (hF₀U z hz (hw ▸ hsp x hxA hxy h1 h3)).1
    · rw [dD0 _ _ h1 h3] at hz; rw [dD2] at hz'
      exact absurd (hDU₂ y' (m2.mpr ⟨hy', hxy'⟩) hz') (hF₀U z hz (hw ▸ hsp x hxA hxy h1 h3)).2
    · exact absurd (by rw [pinj' (hw.trans hw'.symm)]) hne
  · intro x y hxA hxy hP
    show Rich F L {φ x, φ y}
    by_cases h1 : x = x₁
    · subst h1
      have : y = y₀ := by by_contra h; exact hP (Or.inl ⟨rfl, h⟩)
      subst this
      rw [φ1, φ0, pair_comm]; exact hc₁.2 _ hw₀
    by_cases h3 : x = x₂
    · subst h3
      have : y = y₀ := by by_contra h; exact hP (Or.inr (Or.inl ⟨rfl, h⟩))
      subst this
      rw [φ2, φ0, pair_comm]; exact hc₂.2 _ hw₀
    by_cases h0 : y = y₀
    · subst h0
      rw [φ0, pair_comm]
      exact hNr _ (hsp x hxA hxy h1 h3) fun h => hP (Or.inr (Or.inr ⟨h1, h3, rfl, h⟩))
    · have hyA := (hp _ _ hxy).mp hxA
      have : Good F L W (φ y) := by
        by_cases hy : y ∈ N₁
        · rw [φN₁ y hy]; exact (hD₁ y hy).2.2.2.2.2.1
        by_cases hy' : y ∈ N₂
        · rw [φN₂ y hy']; exact (hD₂ y hy').2.2.2.2.2.1
        exact (mem_filter.mp (mem_sdiff.mp (φB y hyA h0 hy hy')).1).2
      exact this.2 _ (φA x hxA h1 h3)

end

end HouWangSharedNeighbors
