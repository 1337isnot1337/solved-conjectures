import Conjectures.EdgeCriticalTreeTriples.Stability
import Conjectures.EdgeCriticalTreeTriples.Critical

/-!
# Copies of the expansion using a dominating set

Here `W` is a set of `t` vertices and `Y` a set in which every vertex has many partners `z` such
that the pair forms a triple with every member of `W`.  Certain further triples then give a copy.
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
  {T : SimpleGraph α} [DecidableRel T.Adj] {H : Finset (Finset V)} {M t : ℕ}

omit [Fintype V] [DecidableEq α] [Fintype α] in
/-- An injection of `Q` into `B` sending the subset `P` into the subset `A`. -/
lemma exists_injOn_sub [DecidableEq α] [Nonempty V] {P Q : Finset α} {A B : Finset V}
    (hPQ : P ⊆ Q) (hAB : A ⊆ B) (hP : #P ≤ #A) (hQ : #Q ≤ #B) :
    ∃ ω : α → V, Set.InjOn ω Q ∧ (∀ a ∈ P, ω a ∈ A) ∧ ∀ a ∈ Q, ω a ∈ B := by
  obtain ⟨ω₁, h1, h2⟩ := exists_injOn P A hP
  have hc : #(P.image ω₁) = #P := card_image_of_injOn h1
  have hs : P.image ω₁ ⊆ B := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb; exact hAB (h2 a ha)
  obtain ⟨ω₂, h3, h4⟩ := exists_injOn (Q \ P) (B \ P.image ω₁) (by
    rw [card_sdiff_of_subset hPQ, card_sdiff_of_subset hs, hc]; omega)
  have e1 : ∀ a ∈ P, (if a ∈ P then ω₁ a else ω₂ a) = ω₁ a := fun a ha => ite_eq_left ha
  have e2 : ∀ a, a ∉ P → (if a ∈ P then ω₁ a else ω₂ a) = ω₂ a := fun a ha => ite_eq_right ha
  have hx : ∀ a ∈ P, ∀ b ∈ Q, b ∉ P → ω₁ a ≠ ω₂ b := fun a ha b hb hb' h =>
    (mem_sdiff.1 (h4 b (mem_sdiff.2 ⟨hb, hb'⟩))).2 (h ▸ mem_image_of_mem _ ha)
  refine ⟨fun a => if a ∈ P then ω₁ a else ω₂ a, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only at hab
    by_cases h : a ∈ P <;> by_cases h' : b ∈ P
    · rw [e1 a h, e1 b h'] at hab; exact h1 h h' hab
    · rw [e1 a h, e2 b h'] at hab; exact absurd hab (hx a h b hb h')
    · rw [e2 a h, e1 b h'] at hab; exact absurd hab.symm (hx b h' a ha h)
    · rw [e2 a h, e2 b h'] at hab
      exact h3 (mem_sdiff.2 ⟨ha, h⟩) (mem_sdiff.2 ⟨hb, h'⟩) hab
  · intro a ha; simp only [e1 a ha]; exact h2 a ha
  · intro a ha
    by_cases h : a ∈ P
    · simp only [e1 a h]; exact hAB (h2 a h)
    · simp only [e2 a h]; exact (mem_sdiff.1 (h4 a (mem_sdiff.2 ⟨ha, h⟩))).1

/-- `Y` is a set of vertices outside `W`, all pairs between `Y` and `W` are heavy, and every
member of `Y` has at least `d` partners in `Y` completed by all of `W`. -/
structure Dominated (H : Finset (Finset V)) (M : ℕ) (W Y : Finset V) (d : ℕ) : Prop where
  notMem : ∀ y ∈ Y, y ∉ W
  heavy : ∀ y ∈ Y, ∀ w ∈ W, Hv H M y w
  deg : ∀ y ∈ Y, d ≤ #{z ∈ Y | (y, z) ∈ full H W}
  card : d ≤ #Y

namespace TreeData

/-- A triple `a, b, y` off `W` with `y` good and `a` having heavy pairs with enough members of `W`
gives a copy: the pair `a, y` plays a matching edge. -/
theorem of_offCover (D : TreeData T t) (hM : Big α M) {W Y : Finset V} (hW : #W = t)
    (hY : Dominated H M W Y (2 * Fintype.card α + 4)) {x₁ : α} (hx₁ : x₁ ∉ D.I)
    (hm : D.mate x₁ ≠ x₁) {a b y : V} (hH : IsTripleSystem H) (h : {a, b, y} ∈ H)
    (ha : a ∉ W) (hb : b ∉ W) (hy : y ∉ W) (hgood : ∀ w ∈ W, Hv H M y w)
    (hdeg : #(D.dg x₁) ≤ #{w ∈ W | Hv H M a w}) : ContainsExpansion T H := by
  obtain ⟨hab, hay, hby⟩ := triple_ne hH h
  obtain ⟨e, he, he0⟩ := exists_order (D.mate x₁)
  have hmI := D.mate_notMem x₁ hx₁
  have hx₁h : x₁ ∈ D.heads e := mem_heads.2 ⟨hx₁, by
    rw [he0]; exact Nat.pos_of_ne_zero fun h => hm (he (by rw [he0, h]))⟩
  have : Nonempty V := ⟨a⟩
  have hIh : ∀ c ∈ D.I, c ∈ D.I ∪ (D.heads e).erase x₁ := fun c hc => mem_union_left _ hc
  obtain ⟨ω, hω, hωA, hωW⟩ := exists_injOn_sub (P := D.dg x₁) (Q := D.I ∪ (D.heads e).erase x₁)
    (A := {w ∈ W | Hv H M a w}) (B := W) (fun c hc => hIh c (mem_dg.1 hc).1) (filter_subset _ _)
    hdeg (by
      rw [card_union_of_disjoint (disjoint_of_subset_right (erase_subset _ _) disjoint_I_heads),
        card_erase_of_mem hx₁h, hW]
      have h1 := D.heads_card e he
      have h2 := D.card_eq
      have h3 := card_pos.2 ⟨x₁, hx₁h⟩
      change #(D.heads e) = _ at h1
      omega)
  let N : V → Finset V := fun z => if z = y then Y else {z' ∈ Y | (z, z') ∈ full H W}
  have hNy : N y = Y := ite_eq_left rfl
  have hav : #({a, b, y} : Finset V) ≤ 3 := card_le_three
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := D.place e hmI he0 y (fun c => if c = D.mate x₁ then {y} else Y)
    N {a, b, y} (by simp)
    (fun c _ _ hc => by
      rw [ite_eq_right hc]; have := hY.card; omega)
    (fun x hx z hz => by
      by_cases hzy : z = y
      · rw [hzy, hNy]; have := hY.card; omega
      · by_cases hc : D.mate x = D.mate x₁
        · rw [ite_eq_left hc, mem_singleton] at hz; exact absurd hz hzy
        · rw [ite_eq_right hc] at hz
          simp only [N, hzy, ite_false]
          have := hY.deg z hz; omega)
  have hav' : ∀ c, c ∉ D.I → c ≠ D.mate x₁ → f c ≠ a ∧ f c ≠ b ∧ f c ≠ y := by
    intro c hc hc'
    simpa using h5 c hc hc'
  -- every vertex outside `I` other than `x₁` lands in `Y` or at `y`
  have hmem : ∀ c, c ∉ D.I → c ≠ x₁ → f c ∉ W ∧ ∀ w ∈ W, Hv H M (f c) w := by
    intro c hc hcx
    have hYg : f c ∈ Y → f c ∉ W ∧ ∀ w ∈ W, Hv H M (f c) w := fun h =>
      ⟨hY.notMem _ h, hY.heavy _ h⟩
    by_cases hcm : c = D.mate x₁
    · rw [hcm, h2]; exact ⟨hy, hgood⟩
    by_cases hch : c ∈ D.heads e
    · refine hYg ?_
      have h6 := h4 c hch
      have h7 : f (D.mate c) ≠ y := by
        refine (hav' _ (D.mate_notMem c hc) fun h => hcx ?_).2.2
        rw [← D.mate_mate c hc, h, D.mate_mate x₁ hx₁]
      simp only [N, h7, ite_false] at h6
      exact (mem_filter.1 h6).1
    · have := h3 c hc hch
      rw [ite_eq_right hcm] at this; exact hYg this
  let f' := Function.update f x₁ a
  have f'1 : f' x₁ = a := Function.update_self ..
  have f'2 : ∀ c, c ≠ x₁ → f' c = f c := fun c hc => Function.update_of_ne hc ..
  have hf'a : ∀ c, c ∉ D.I → c ≠ x₁ → f c ≠ a := by
    intro c hc _
    by_cases hcm : c = D.mate x₁
    · rw [hcm, h2]; exact hay.symm
    · exact (hav' c hc hcm).1
  have hf'b : ∀ c, c ∉ D.I → f' c ≠ b := by
    intro c hc
    by_cases h : c = x₁
    · rw [h, f'1]; exact hab
    · rw [f'2 c h]
      by_cases hcm : c = D.mate x₁
      · rw [hcm, h2]; exact hby.symm
      · exact (hav' c hc hcm).2.1
  have hf'W : ∀ c, c ∉ D.I → f' c ∉ W := by
    intro c hc
    by_cases h : c = x₁
    · rw [h, f'1]; exact ha
    · rw [f'2 c h]; exact (hmem c hc h).1
  have hf'inj : Set.InjOn f' (↑D.I : Set α)ᶜ := by
    intro c hc c' hc' h
    by_cases h' : c = x₁ <;> by_cases h'' : c' = x₁
    · rw [h', h'']
    · rw [h', f'1, f'2 c' h''] at h; exact absurd h.symm (hf'a c' hc' h'')
    · rw [h'', f'1, f'2 c h'] at h; exact absurd h (hf'a c hc h')
    · rw [f'2 c h', f'2 c' h''] at h; exact h1 hc hc' h
  let F : α → V := fun c => if c ∈ D.I then ω c else f' c
  have FI : ∀ c ∈ D.I, F c = ω c := fun c hc => ite_eq_left hc
  have FJ : ∀ c, c ∉ D.I → F c = f' c := fun c hc => ite_eq_right hc
  let q : α → V := fun c => if c = x₁ then b else ω c
  have q1 : q x₁ = b := ite_eq_left rfl
  have q2 : ∀ c, c ≠ x₁ → q c = ω c := fun c hc => ite_eq_right hc
  have hqR : ∀ c ∈ D.heads e, c ≠ x₁ → c ∈ D.I ∪ (D.heads e).erase x₁ := fun c hc hne =>
    mem_union_right _ (mem_erase.2 ⟨hne, hc⟩)
  refine D.embed e he hM F ?_ q ?_ ?_ ?_ ∅ (fun _ => a) (by simp) (by simp) (by simp) (by simp)
    (by simp) ?_
  · refine glue_injective D.I (hω.mono (by simp)) hf'inj ?_
    intro c hc c' hc' h
    exact hf'W c' hc' (h ▸ hωW c (hIh c hc))
  · intro c hc c' hc' h
    by_cases h' : c = x₁ <;> by_cases h'' : c' = x₁
    · rw [h', h'']
    · rw [h', q1, q2 c' h''] at h; exact absurd (h ▸ hωW c' (hqR c' hc' h'')) hb
    · rw [h'', q1, q2 c h'] at h; exact absurd (h ▸ hωW c (hqR c hc h')) hb
    · rw [q2 c h', q2 c' h''] at h; exact hω (hqR c hc h') (hqR c' hc' h'') h
  · intro c hc c' h
    by_cases h' : c = x₁
    · rw [h', q1] at h
      by_cases hc' : c' ∈ D.I
      · rw [FI c' hc'] at h; exact hb (h ▸ hωW c' (hIh c' hc'))
      · rw [FJ c' hc'] at h; exact hf'b c' hc' h.symm
    · rw [q2 c h'] at h
      by_cases hc' : c' ∈ D.I
      · rw [FI c' hc'] at h
        exact (mem_heads.1 hc).1 (hω (hqR c hc h') (hIh c' hc') h ▸ hc')
      · rw [FJ c' hc'] at h; exact hf'W c' hc' (h ▸ hωW c (hqR c hc h'))
  · intro c hc
    have hcI := (mem_heads.1 hc).1
    rw [FJ c hcI, FJ _ (D.mate_notMem c hcI)]
    by_cases h' : c = x₁
    · rw [h', f'1, f'2 _ hm, h2, q1]
      rwa [Finset.pair_comm]
    · have hmc : D.mate c ≠ x₁ := fun h => mate_notMem_heads hcI hc (h ▸ hx₁h)
      have h7 : f (D.mate c) ≠ y := by
        refine (hav' _ (D.mate_notMem c hcI) fun h => h' ?_).2.2
        rw [← D.mate_mate c hcI, h, D.mate_mate x₁ hx₁]
      rw [f'2 c h', f'2 _ hmc, q2 c h']
      have h6 := h4 c hc
      simp only [N, h7, ite_false] at h6
      have := mem_full.1 (mem_filter.1 h6).2 _ (hωW c (hqR c hc h'))
      rwa [Finset.insert_comm] at this
  · intro c hc c' hc' hcc _
    rw [FI c hc, FJ c' hc']
    by_cases h' : c' = x₁
    · rw [h', f'1]
      exact (mem_filter.1 (hωA c (mem_dg.2 ⟨hc, h' ▸ hcc⟩))).2.symm
    · rw [f'2 c' h']
      exact ((hmem c' hc' h').2 _ (hωW c (hIh c hc))).symm

/-- A vertex `x` with many partners `p`, each forming triples with `x` and many members of `Y`,
gives a copy with `x` in the role of `v`. -/
theorem of_large_partners (D : TreeData T t) (hM : Big α M) {W Y : Finset V} (hW : #W = t)
    (hY : Dominated H M W Y (2 * Fintype.card α + 4)) {x : V} (hx : x ∉ W) (hxY : x ∉ Y)
    (Q : Finset V) (hQ : Fintype.card α ≤ #Q) (hQW : ∀ p ∈ Q, p ∉ W ∧ p ∉ Y ∧ p ≠ x)
    (hQc : ∀ p ∈ Q, 2 * Fintype.card α + 4 ≤ #{y ∈ Y | {x, p, y} ∈ H}) :
    ContainsExpansion T H := by
  obtain ⟨e, he, heu⟩ := exists_order D.u
  have : Nonempty V := ⟨x⟩
  have hvI := D.v_mem
  obtain ⟨p, hp, hpQ⟩ := exists_injOn (univ : Finset α) Q (by simpa using hQ)
  replace hpQ : ∀ b, p b ∈ Q := fun b => hpQ b (mem_univ b)
  let R := (D.I ∪ D.heads e).erase D.v
  have hvR : ∀ a ∈ D.I, a ≠ D.v → a ∈ R := fun a ha h =>
    mem_erase.2 ⟨h, mem_union_left _ ha⟩
  have hhR : ∀ a ∈ D.heads e, a ∈ R := fun a ha =>
    mem_erase.2 ⟨fun h => (mem_heads.1 ha).1 (h ▸ hvI), mem_union_right _ ha⟩
  obtain ⟨ω, hω, hωW⟩ := exists_injOn R W (by
    rw [card_erase_of_mem (mem_union_left _ hvI), card_I_union_heads he, hW]; omega)
  have leaf_mate : ∀ b, T.Adj D.v b → b ≠ D.u → b ∉ D.I → D.mate b = b := by
    intro b hb hbu hbI
    by_contra h
    have h1 := (D.adj_iff b hbI _ (D.mate_notMem b hbI)).2 ⟨rfl, h⟩
    exact D.mate_notMem b hbI (D.leaf b hb hbu _ h1 ▸ hvI)
  let C : α → Finset V := fun b => if T.Adj D.v b then {y ∈ Y | {x, p b, y} ∈ H} else Y
  have hCY : ∀ b, C b ⊆ Y := by
    intro b; simp only [C]; split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hCc : ∀ b, 2 * Fintype.card α + 4 ≤ #(C b) := by
    intro b; simp only [C]; split_ifs
    · exact hQc _ (hpQ b)
    · exact hY.card
  obtain ⟨y₀, hy₀⟩ := card_pos.1 (lt_of_lt_of_le (by omega) (hCc D.u))
  obtain ⟨f, h1, h2, h3, h4, -⟩ := D.place e D.u_notMem heu y₀ C
    (fun y => {z ∈ Y | (y, z) ∈ full H W}) ∅ hy₀
    (fun a _ _ _ => by have := hCc a; simp only [card_empty]; omega)
    (fun a _ y hy => by have := hY.deg y (hCY _ hy); simp only [card_empty]; omega)
  have hfY : ∀ a, a ∉ D.I → f a ∈ Y := by
    intro a ha
    by_cases h : a ∈ D.heads e
    · exact (mem_filter.1 (h4 a h)).1
    · exact hCY _ (h3 a ha h)
  have hfv : ∀ a, T.Adj D.v a → a ∉ D.I ∧ {x, p a, f a} ∈ H := by
    intro a ha
    have haI : a ∉ D.I := fun h => D.indep _ hvI _ h ha
    refine ⟨haI, ?_⟩
    have hah : a ∉ D.heads e := by
      by_cases hau : a = D.u
      · rw [hau]; exact notMem_heads_of_zero heu
      · exact fun h => mate_ne h (leaf_mate a ha hau haI)
    have := h3 a haI hah
    simp only [C, ha, ite_true] at this
    exact (mem_filter.1 this).2
  let ω' := Function.update ω D.v x
  have hω'v : ω' D.v = x := Function.update_self ..
  have hω'ne : ∀ a, a ≠ D.v → ω' a = ω a := fun a ha => Function.update_of_ne ha ..
  have hω'Y : ∀ a ∈ D.I ∪ D.heads e, ω' a ∉ Y ∧ ∀ b, p b ≠ ω' a := by
    intro a ha
    by_cases h : a = D.v
    · rw [h, hω'v]; exact ⟨hxY, fun b => (hQW _ (hpQ b)).2.2⟩
    · rw [hω'ne a h]
      have := hωW a (mem_erase.2 ⟨h, ha⟩)
      exact ⟨fun h' => hY.notMem _ h' this, fun b hb => (hQW _ (hpQ b)).1 (hb ▸ this)⟩
  have hω' : Set.InjOn ω' (D.I ∪ D.heads e : Finset α) := by
    intro a ha b hb hab
    by_cases h : a = D.v <;> by_cases h' : b = D.v
    · rw [h, h']
    · rw [h, hω'v, hω'ne b h'] at hab
      exact absurd (hab ▸ hωW b (mem_erase.2 ⟨h', hb⟩)) hx
    · rw [h', hω'v, hω'ne a h] at hab
      exact absurd (hab ▸ hωW a (mem_erase.2 ⟨h, ha⟩)) hx
    · rw [hω'ne a h, hω'ne b h'] at hab
      exact hω (mem_erase.2 ⟨h, ha⟩) (mem_erase.2 ⟨h', hb⟩) hab
  have hωS : ∀ a ∈ D.I ∪ D.heads e, ∀ b, b ∉ D.I → ω' a ≠ f b := fun a ha b hb h =>
    (hω'Y a ha).1 (h ▸ hfY b hb)
  let S : Finset (α × α) := {q | q.1 = D.v ∧ T.Adj D.v q.2}
  have hS : ∀ q ∈ S, q.1 = D.v ∧ T.Adj D.v q.2 := fun q hq => by simpa [S] using hq
  refine D.embed e he hM (fun a => if a ∈ D.I then ω' a else f a)
    (glue_injective D.I (hω'.mono (by simp)) h1 fun a ha => hωS a (mem_union_left _ ha))
    ω' (hω'.mono (by simp)) ?_ ?_ S (fun q => p q.2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha b
    have haI := (mem_heads.1 ha).1
    by_cases hb : b ∈ D.I
    · simp only [hb, ite_true]
      intro h
      have := hω' (mem_coe.2 (mem_union_right _ ha)) (mem_coe.2 (mem_union_left _ hb)) h
      exact haI (this ▸ hb)
    · simp only [hb, ite_false]
      exact hωS a (mem_union_right _ ha) b hb
  · intro a ha
    have haI := (mem_heads.1 ha).1
    simp only [haI, D.mate_notMem a haI, ite_false]
    rw [Finset.insert_comm, hω'ne a fun h => haI (h ▸ hvI)]
    exact mem_full.1 (mem_filter.1 (h4 a ha)).2 _ (hωW a (hhR a ha))
  · intro q hq q' hq' h
    have h6 := hS q hq
    have h7 := hS q' hq'
    exact Prod.ext (h6.1.trans h7.1.symm) (hp (mem_univ _) (mem_univ _) h)
  · intro q hq
    have h6 := hS q hq
    rw [h6.1]
    exact ⟨hvI, (hfv _ h6.2).1, h6.2⟩
  · intro q hq b
    by_cases hb : b ∈ D.I
    · simp only [hb, ite_true]; exact (hω'Y b (mem_union_left _ hb)).2 _
    · simp only [hb, ite_false]
      exact fun h => (hQW _ (hpQ q.2)).2.1 (h ▸ hfY b hb)
  · intro q hq a ha; exact (hω'Y a (mem_union_right _ ha)).2 _
  · intro q hq
    have h6 := hS q hq
    simp only [h6.1, hvI, (hfv _ h6.2).1, ite_true, ite_false, hω'v]
    rw [Finset.pair_comm]; exact (hfv _ h6.2).2
  · intro a ha b hb hab h
    have hav : a ≠ D.v := by
      rintro rfl; exact h (by simp [S, hab])
    simp only [ha, hb, ite_true, ite_false, hω'ne a hav]
    exact (hY.heavy _ (hfY b hb) _ (hωW a (hvR a ha hav))).symm

end TreeData

/-- In the case of a pendant edge outside an independent set of size `t`, every triple off `W` with
a good vertex gives a copy. -/
theorem of_offCover_leaf (hM : Big α M) {I : Finset α} {x z : α}
    (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b) (hIt : #I = t) (hx : x ∉ I) (hz : z ∉ I)
    (hxz : T.Adj x z) (hxI : ∀ a ∈ I, ¬ T.Adj a x)
    (hcov : ∀ a b, T.Adj a b → a ∈ I ∨ b ∈ I ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x))
    {W Y : Finset V} (hW : #W = t) (hY : Dominated H M W Y (2 * Fintype.card α + 4)) {a b y : V}
    (hH : IsTripleSystem H) (h : {a, b, y} ∈ H) (ha : a ∉ W) (hb : b ∉ W) (hy : y ∉ W)
    (hgood : ∀ w ∈ W, Hv H M y w) : ContainsExpansion T H := by
  obtain ⟨hab, hay, hby⟩ := triple_ne hH h
  have : Nonempty V := ⟨a⟩
  obtain ⟨ω, hω, hωW⟩ := exists_injOn I W (by omega)
  let J : Finset α := {c | c ∉ I ∧ c ≠ x ∧ c ≠ z}
  obtain ⟨f, h1, h2⟩ := exists_injOn J (Y \ {a, b, y}) (by
    have h1 := le_card_sdiff {a, b, y} Y
    have h2 : #({a, b, y} : Finset V) ≤ 3 := card_le_three
    have h3 := hY.card
    have h4 : #J ≤ Fintype.card α := card_le_univ _
    omega)
  have hfY : ∀ c ∈ J, f c ∈ Y ∧ f c ≠ a ∧ f c ≠ b ∧ f c ≠ y := by
    intro c hc; simpa using h2 c hc
  let F : α → V := fun c => if c ∈ I then ω c else if c = x then a else if c = z then y else f c
  have hne : x ≠ z := hxz.ne
  have FI : ∀ c ∈ I, F c = ω c := fun c hc => by simp [F, hc]
  have Fx : F x = a := by simp [F, hx]
  have Fz : F z = y := by simp [F, hz, hne.symm]
  have FJ : ∀ c ∈ J, F c = f c := fun c hc => by
    simp only [J, mem_filter, mem_univ, true_and] at hc; simp [F, hc]
  have cases4 : ∀ c, c ∈ I ∨ c = x ∨ c = z ∨ c ∈ J := by
    intro c; simp only [J, mem_filter, mem_univ, true_and]; tauto
  have hFW : ∀ c, c ∉ I → F c ∉ W := by
    intro c hc
    rcases cases4 c with h | rfl | rfl | h
    · exact absurd h hc
    · rwa [Fx]
    · rwa [Fz]
    · rw [FJ c h]; exact hY.notMem _ (hfY c h).1
  have hFinj : Function.Injective F := by
    have aux : ∀ c c', c' ∈ I → F c = F c' → c = c' := by
      intro c c' hc' h
      have hc : c ∈ I := by
        by_contra hc; exact hFW c hc (h ▸ FI c' hc' ▸ hωW c' hc')
      rw [FI c hc, FI c' hc'] at h; exact hω hc hc' h
    intro c c' h
    rcases cases4 c' with h' | h' | h' | h'
    · exact aux c c' h' h
    all_goals rcases cases4 c with h'' | h'' | h'' | h''
    all_goals try first
      | exact (aux c' c h'' h.symm).symm
      | exact h''.trans h'.symm
    · rw [h', h'', Fx, Fz] at h; exact absurd h hay.symm
    · rw [h', FJ c h'', Fx] at h; exact absurd h (hfY c h'').2.1
    · rw [h', h'', Fx, Fz] at h; exact absurd h hay
    · rw [h', FJ c h'', Fz] at h; exact absurd h (hfY c h'').2.2.2
    · rw [h'', FJ c' h', Fx] at h; exact absurd h.symm (hfY c' h').2.1
    · rw [h'', FJ c' h', Fz] at h; exact absurd h.symm (hfY c' h').2.2.2
    · rw [FJ c h'', FJ c' h'] at h; exact h1 h'' h' h
  have hFb : ∀ c, b ≠ F c := by
    intro c
    rcases cases4 c with h | rfl | rfl | h
    · rw [FI c h]; exact fun h' => hb (h' ▸ hωW c h)
    · rw [Fx]; exact hab.symm
    · rw [Fz]; exact hby
    · rw [FJ c h]; exact (hfY c h).2.2.1.symm
  let E₀ : Finset (α × α) := {p | p.1 ∈ I ∧ T.Adj p.1 p.2}
  refine complete (H := H) F hFinj (E₀ ∪ {(x, z)}) {(x, z)} ?_ subset_union_right (fun _ => b)
    (by simp) (fun _ _ c => hFb c) ?_ ?_
  · intro c d hcd
    simp only [E₀, mem_union, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    rcases hcov c d hcd with h | h | h | h
    · exact .inl (.inl ⟨h, hcd⟩)
    · exact .inr (.inl ⟨h, hcd.symm⟩)
    · exact .inl (.inr h)
    · exact .inr (.inr h.symm)
  · intro p hp
    rw [mem_singleton] at hp
    subst hp
    simp only [Fx, Fz]; rwa [Finset.pair_comm]
  · rintro ⟨c, d⟩ hp hp'
    simp only [E₀, mem_union, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hc, hcd⟩ := hp.resolve_right hp'
    refine le_trans (Nat.add_le_add_left ?_ _) (hM.trans (?_ : Hv H M (F c) (F d)))
    · refine (card_le_univ _).trans ?_
      rw [Fintype.card_prod]
    · have hd : d ∉ I := fun hd => hI c hc d hd hcd
      rw [FI c hc]
      rcases cases4 d with h | rfl | rfl | h
      · exact absurd h hd
      · exact absurd hcd (hxI c hc)
      · rw [Fz]; exact (hgood _ (hωW c hc)).symm
      · rw [FJ d h]; exact (hY.heavy _ (hfY d h).1 _ (hωW c hc)).symm

end EdgeCriticalTreeTriples
