import Conjectures.FaithfulUniversalGraphs.Words

/-!
# The number of words

`card_words_le_of_copies` is the counting argument of Section 5 of the written proof: if a graph without a `K_t`
minor contains the graphs `G_w` for all words `w` of length `m` over the good matrices, then the number of these
words is bounded in terms of the number of vertices.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t κ q a β m n : ℕ}

/-- The place of `v` in a list of `q` vertices, if it occurs there. -/
noncomputable def place (f : Fin q → V) (v : V) : Option (Fin q) :=
  if h : ∃ y, f y = v then some h.choose else none

omit [Fintype V] in
lemma place_eq_some {f : Fin q → V} {v : V} {y : Fin q} (h : place f v = some y) : f y = v := by
  unfold place at h
  split_ifs at h with h1
  exact Option.some.inj h ▸ h1.choose_spec

omit [Fintype V] in
lemma place_eq_none {f : Fin q → V} {v : V} (h : place f v = none) : v ∉ univ.image f := by
  unfold place at h
  split_ifs at h with h1
  exact fun h2 => h1 (by simpa using h2)

/-- The free places of the matrix `M'_i`, if the partial maps `g` and `g'` are given. -/
noncomputable def free (G : SimpleGraph V) (f f' : Fin q → V) (g g' : Fin q → Option (Fin q)) :
    Finset (Fin q × Fin q) :=
  univ.filter fun p => g p.1 = none ∨ g' p.2 = none ∨
    ∃ x y, g p.1 = some x ∧ g' p.2 = some y ∧ G.Adj (f x) (f' y)

omit [Fintype V] in
/-- The number of vertices of a clique that are not in the corresponding clique of the other chain. -/
lemma card_none_le {f h : Fin q → V} (hh : Function.Injective h) {b : ℕ}
    (hb : q ≤ (univ.image f ∩ univ.image h).card + b) :
    (univ.filter fun x => place f (h x) = none).card ≤ b := by
  have h1 : (univ.filter fun x => place f (h x) = none).card ≤ (univ.image h \ univ.image f).card := by
    rw [← card_image_of_injective _ hh]
    refine card_le_card fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact mem_sdiff.2 ⟨mem_image_of_mem _ (mem_univ _), place_eq_none (mem_filter.1 hx).2⟩
  have h2 := card_sdiff_add_card_inter (univ.image h) (univ.image f)
  rw [card_image_of_injective _ hh, card_univ, Fintype.card_fin, inter_comm] at h2
  omega

omit [Fintype V] in
/-- There are few free places. -/
lemma card_free_le {f f' h h' : Fin q → V} (hf : Function.Injective f) (hf' : Function.Injective f')
    (hh : Function.Injective h) (hh' : Function.Injective h') {b : ℕ}
    (hb : q ≤ (univ.image f ∩ univ.image h).card + b) (hb' : q ≤ (univ.image f' ∩ univ.image h').card + b)
    (hE : q ^ 2 ≤ 2 ^ 16 * ((univ.image f ×ˢ univ.image f').filter fun x => ¬ G.Adj x.1 x.2).card) :
    (free G f f' (fun x => place f (h x)) fun y => place f' (h' y)).card ≤
      2 * b * q + (q * q - q ^ 2 / 2 ^ 16) := by
  let N := univ.filter fun x => place f (h x) = none
  let N' := univ.filter fun x => place f' (h' x) = none
  let E := univ.filter fun p : Fin q × Fin q => ∃ x y, place f (h p.1) = some x ∧
    place f' (h' p.2) = some y ∧ G.Adj (f x) (f' y)
  have h1 : free G f f' (fun x => place f (h x)) (fun y => place f' (h' y)) ⊆
      N ×ˢ univ ∪ (univ ×ˢ N' ∪ E) := by
    intro p hp
    rcases (mem_filter.1 hp).2 with h1 | h1 | h1
    · exact mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_univ _⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h1⟩⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩))
  have h2 : E.card ≤ ((univ.image f ×ˢ univ.image f').filter fun x => G.Adj x.1 x.2).card := by
    refine card_le_card_of_injOn (fun p => (h p.1, h' p.2)) (fun p hp => ?_) fun p _ p' _ hpp => ?_
    · obtain ⟨x, y, h3, h4, h5⟩ := (mem_filter.1 hp).2
      have h3 := place_eq_some h3
      have h4 := place_eq_some h4
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩)
      · exact mem_image.2 ⟨x, mem_univ _, h3⟩
      · exact mem_image.2 ⟨y, mem_univ _, h4⟩
      · change G.Adj (h p.1) (h' p.2)
        rw [← h3, ← h4]; exact h5
    · obtain ⟨h3, h4⟩ := Prod.mk.inj hpp
      exact Prod.ext (hh h3) (hh' h4)
  have h3 := card_filter_add_card_filter_not (s := univ.image f ×ˢ univ.image f')
    (fun x : V × V => G.Adj x.1 x.2)
  rw [card_product, card_image_of_injective _ hf, card_image_of_injective _ hf', card_univ,
    Fintype.card_fin] at h3
  have h4 : q ^ 2 / 2 ^ 16 ≤ ((univ.image f ×ˢ univ.image f').filter fun x => ¬ G.Adj x.1 x.2).card :=
    Nat.div_le_of_le_mul hE
  have h5 : (N ×ˢ (univ : Finset (Fin q))).card ≤ b * q := by
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_none_le hh hb)
  have h6 : ((univ : Finset (Fin q)) ×ˢ N').card ≤ b * q := by
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ (card_none_le hh' hb')
  have h7 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h8 : 2 * b * q = b * q + b * q := by ring
  rw [h8]
  omega

/-- The matrices that vanish outside `F`. -/
noncomputable def supported {ι : Type*} [Fintype ι] (F : Finset ι) : Finset (ι → Bool) :=
  univ.filter fun M => ∀ p, M p = true → p ∈ F

lemma mem_supported {ι : Type*} [Fintype ι] {F : Finset ι} {M : ι → Bool} :
    M ∈ supported F ↔ ∀ p, M p = true → p ∈ F := by simp [supported]

lemma card_supported_le {ι : Type*} [Fintype ι] (F : Finset ι) : (supported F).card ≤ 2 ^ F.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun M => univ.filter fun p => M p = true) (fun M hM => ?_)
    fun M _ M' _ h => ?_
  · exact mem_coe.2 (mem_powerset.2 fun p hp => (mem_filter.1 hM).2 p (mem_filter.1 hp).2)
  · funext p
    have h1 := congrArg (p ∈ ·) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at h1
    exact Bool.eq_iff_iff.2 h1

/-- **The counting argument of Section 5.** The number of words of length `m` over the good matrices is at most
the number of pairs of ends, times the number of systems of partial maps, times the number of words for given
partial maps. -/
theorem card_words_le_of_copies [NeZero q] (hp : Params t κ q a β) (hG : NoMinor t G) (hm : 0 < m)
    (hn : q * (m + 1) ≤ n)
    (H : ∀ M : ℕ → Fin q × Fin q → Bool, (∀ i, Good t a (M i)) → blockGraph q n m M ⊑ G) :
    (univ.filter fun M : Fin q × Fin q → Bool => Good t a M).card ^ m ≤
      ((q + 1) ^ q) ^ (m + 1) * (2 ^ (2 * (κ + a) * q + (q * q - q ^ 2 / 2 ^ 16))) ^ m *
        (2 ^ 2 ^ t * Fintype.card V) ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (κ + a) * q + (q * q - q ^ 2 / 2 ^ 16) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ 2 ^ t * Fintype.card V := ⟨_, rfl⟩
  rw [← he, ← hD]
  let 𝓖 := univ.filter fun M : Fin q × Fin q → Bool => Good t a M
  let 𝓦 : Finset (Fin m → Fin q × Fin q → Bool) := Fintype.piFinset fun _ => 𝓖
  have h𝓦 : 𝓦.card = 𝓖.card ^ m := by simp [𝓦]
  change 𝓖.card ^ m ≤ _
  rw [← h𝓦]
  rcases 𝓦.eq_empty_or_nonempty with h0 | ⟨w₁, hw₁⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  let ext : (Fin m → Fin q × Fin q → Bool) → ℕ → Fin q × Fin q → Bool := fun w i =>
    w ⟨i % m, Nat.mod_lt _ hm⟩
  have hext : ∀ w (i : Fin m), ext w i = w i := fun w i => by
    simp only [ext, Nat.mod_eq_of_lt i.2]
  have hgood : ∀ w ∈ 𝓦, ∀ i, Good t a (ext w i) := fun w hw i =>
    (mem_filter.1 (Fintype.mem_piFinset.1 hw _)).2
  have hcopy : ∀ w ∈ 𝓦, ∃ f, IsWordCopy G m (ext w) f := fun w hw =>
    exists_wordCopy hn (H _ (hgood w hw))
  have : Nonempty V := by
    obtain ⟨f, -⟩ := hcopy w₁ hw₁
    exact ⟨f 0 0⟩
  choose! f hf using hcopy
  let Q : (Fin m → Fin q × Fin q → Bool) → ℕ → Finset V := fun w i => univ.image (f w i)
  have hchain : ∀ w ∈ 𝓦, Chain G a q m (Q w) := fun w hw => (hf w hw).chain fun i _ => hgood w hw i
  have hinj : ∀ w ∈ 𝓦, ∀ i ≤ m, Function.Injective (f w i) := fun w hw i hi x y h =>
    ((hf w hw).inj i hi i hi x y h).2
  have hQ : ∀ w ∈ 𝓦, ∀ i ≤ m, Q w i ∈ cliquesIn G univ := fun w hw i hi =>
    mem_cliquesIn.2 ⟨subset_univ _, ⟨_, mem_image_of_mem _ (mem_univ 0)⟩, (hchain w hw).isClique hm hi⟩
  -- the pairs of ends
  have hends : (𝓦.image fun w => (Q w 0, Q w m)).card ≤ D ^ 2 := by
    refine (card_le_card (t := cliquesIn G univ ×ˢ cliquesIn G univ) fun p hp => ?_).trans ?_
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
      exact mem_product.2 ⟨hQ w hw 0 (Nat.zero_le _), hQ w hw m le_rfl⟩
    · rw [card_product, ← sq]
      rw [hD]
      exact Nat.pow_le_pow_left (card_cliques_le hG) 2
  refine (card_le_mul_card_image (f := fun w => (Q w 0, Q w m)) 𝓦 _ fun p hpe => ?_).trans
    (Nat.mul_le_mul_left _ hends)
  obtain ⟨w₀, hw₀, rfl⟩ := mem_image.1 hpe
  -- the partial maps
  let g : (Fin m → Fin q × Fin q → Bool) → Fin (m + 1) → Fin q → Option (Fin q) := fun w i x =>
    place (f w₀ i) (f w i x)
  let 𝓕 := 𝓦.filter fun w => (Q w 0, Q w m) = (Q w₀ 0, Q w₀ m)
  have hmaps : (𝓕.image g).card ≤ ((q + 1) ^ q) ^ (m + 1) := by
    refine (card_le_univ _).trans ?_
    simp
  rw [mul_comm]
  refine (card_le_mul_card_image (f := g) 𝓕 _ fun g₀ hg₀ => ?_).trans (Nat.mul_le_mul_left _ hmaps)
  obtain ⟨w₂, hw₂, rfl⟩ := mem_image.1 hg₀
  obtain ⟨hw₂, hw₂'⟩ := mem_filter.1 hw₂
  obtain ⟨he0, hem⟩ := Prod.mk.inj hw₂'
  let F : Fin m → Finset (Fin q × Fin q) := fun i =>
    free G (f w₀ i) (f w₀ (i + 1)) (g w₂ i.castSucc) (g w₂ i.succ)
  have hF : ∀ i, (F i).card ≤ e := fun i => by
    have h6 : ∀ j ≤ m, q ≤ (Q w₀ j ∩ Q w₂ j).card + (κ + a) := fun j hj => by
      have := lemma_six hp hG hm (hchain w₀ hw₀) (hchain w₂ hw₂) he0.symm hem.symm hj
      omega
    rw [he]
    exact card_free_le (hinj w₀ hw₀ i i.2.le) (hinj w₀ hw₀ (i + 1) i.2) (hinj w₂ hw₂ i i.2.le)
      (hinj w₂ hw₂ (i + 1) i.2) (h6 i i.2.le) (h6 (i + 1) i.2)
      (lemma_four hp hG ((hchain w₀ hw₀).link i i.2))
  calc _ ≤ (Fintype.piFinset fun i => supported (F i)).card := by
        refine card_le_card fun w hw => Fintype.mem_piFinset.2 fun i => mem_supported.2 ?_
        obtain ⟨hw, hgw⟩ := mem_filter.1 hw
        have hw := (mem_filter.1 hw).1
        rintro ⟨x, y⟩ hxy
        have hadj := (hf w hw).next i i.2 x y (by rw [hext]; exact hxy)
        simp only [F, free, mem_filter, mem_univ, true_and]
        rw [← hgw]
        rcases h1 : g w i.castSucc x with _ | x'
        · exact .inl rfl
        rcases h2 : g w i.succ y with _ | y'
        · exact .inr (.inl rfl)
        refine .inr (.inr ⟨x', y', rfl, rfl, ?_⟩)
        have h3 : f w₀ i x' = f w i x := place_eq_some h1
        have h4 : f w₀ (i + 1) y' = f w (i + 1) y := place_eq_some h2
        rw [h3, h4]
        exact hadj
    _ = ∏ i, (supported (F i)).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin m, 2 ^ e :=
        prod_le_prod fun i _ => (card_supported_le _).trans (Nat.pow_le_pow_right (by norm_num) (hF i))
    _ = _ := by simp

end FaithfulUniversalGraphs
