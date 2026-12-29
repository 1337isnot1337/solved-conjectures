import Conjectures.EdgeCriticalTreeTriples.Crosscut
import Conjectures.EdgeCriticalTreeTriples.Heavy

/-!
# Placing the tree around a label set

The optimal independent set `I` and the private vertices of the remaining matching are put on a
label set, and the other vertices outside it.
-/

namespace EdgeCriticalTreeTriples

open Finset

section sdr
variable {α V : Type*} [DecidableEq α] [DecidableEq V]

/-- Greedy choice of distinct representatives avoiding a given set. -/
theorem sdr (A : Finset α) (C : α → Finset V) (av : Finset V) [Nonempty V]
    (h : ∀ a ∈ A, #A + #av ≤ #(C a)) :
    ∃ f : α → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ C a ∧ f a ∉ av := by
  have main : ∀ B ⊆ A, ∃ f : α → V, Set.InjOn f B ∧ ∀ a ∈ B, f a ∈ C a ∧ f a ∉ av := by
    intro B
    induction B using Finset.induction with
    | empty => intro _; exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
    | insert b B hb ih =>
      intro hB
      obtain ⟨f, h1, h2⟩ := ih ((subset_insert _ _).trans hB)
      have hbA := hB (mem_insert_self _ _)
      have hc : #(B.image f ∪ av) < #(C b) := by
        have e1 := card_union_le (B.image f) av
        have e2 : #(B.image f) ≤ #B := card_image_le
        have e3 : #B < #A := card_lt_card ((ssubset_iff_of_subset
          ((subset_insert _ _).trans hB)).2 ⟨b, hbA, hb⟩)
        have := h b hbA
        omega
      obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hc
      simp only [mem_union, mem_image, not_or, not_exists, not_and] at hz'
      have hne : ∀ a ∈ B, a ≠ b := fun a ha h => hb (h ▸ ha)
      refine ⟨Function.update f b z, ?_, ?_⟩
      · rw [coe_insert, Set.injOn_insert (by simpa using hb)]
        refine ⟨?_, ?_⟩
        · intro a ha c hc hac
          rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne c hc)] at hac
          exact h1 ha hc hac
        · rintro ⟨a, ha, hab⟩
          rw [Function.update_self, Function.update_of_ne (hne a ha)] at hab
          exact hz'.1 a ha hab
      · intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · rw [Function.update_self]; exact ⟨hz, hz'.2⟩
        · rw [Function.update_of_ne (hne a ha)]; exact h2 a ha
  exact main A subset_rfl

/-- An injection of a finite set into another one of at least the same size. -/
lemma exists_injOn (A : Finset α) (B : Finset V) [Nonempty V] (h : #A ≤ #B) :
    ∃ f : α → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B := by
  obtain ⟨f, h1, h2⟩ := sdr A (fun _ => B) ∅ fun _ _ => by simpa using h
  exact ⟨f, h1, fun a ha => (h2 a ha).1⟩

end sdr

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
  {T : SimpleGraph α} [DecidableRel T.Adj] {H : Finset (Finset V)} {M t : ℕ}

namespace TreeData
variable (D : TreeData T t) (e : α → ℕ)

/-- One chosen endpoint of each edge of the matching. -/
def heads : Finset α := {x | x ∉ D.I ∧ e (D.mate x) < e x}

variable {D e}

lemma mem_heads {x : α} : x ∈ D.heads e ↔ x ∉ D.I ∧ e (D.mate x) < e x := by simp [heads]

lemma mate_notMem_heads {x : α} (hx : x ∉ D.I) (h : x ∈ D.heads e) : D.mate x ∉ D.heads e := by
  rw [mem_heads] at h ⊢
  rw [D.mate_mate x hx]; omega

lemma mate_ne {x : α} (h : x ∈ D.heads e) : D.mate x ≠ x := by
  intro h'
  rw [mem_heads, h'] at h; omega

lemma disjoint_I_heads : Disjoint D.I (D.heads e) :=
  disjoint_left.2 fun _ h h' => (mem_heads.1 h').1 h

lemma card_I_union_heads (he : Function.Injective e) : #(D.I ∪ D.heads e) = t + 1 := by
  rw [card_union_of_disjoint disjoint_I_heads, ← D.card_eq]
  exact congrArg _ (D.heads_card e he)

/-- A labelling of the vertices in which a chosen vertex comes first. -/
lemma exists_order (u : α) : ∃ e : α → ℕ, Function.Injective e ∧ e u = 0 := by
  refine ⟨fun x => if x = u then 0 else (Fintype.equivFin α x).val + 1, ?_, by simp⟩
  intro x y h
  by_cases hx : x = u <;> by_cases hy : y = u <;> simp only [hx, hy, ite_true, ite_false] at h ⊢
  · omega
  · omega
  · exact (Fintype.equivFin α).injective (Fin.ext (by omega))

lemma notMem_heads_of_zero {u : α} (hu : e u = 0) : u ∉ D.heads e := by
  rw [mem_heads]; omega

/-- A copy assembled from the images of the vertices, the private vertices `q` of the matching
edges and the prescribed private vertices `g` of some of the other edges. -/
theorem embed (D : TreeData T t) (e : α → ℕ) (he : Function.Injective e) (hM : Big α M)
    (f : α → V) (hf : Function.Injective f) (q : α → V) (hq : Set.InjOn q (D.heads e))
    (hqf : ∀ x ∈ D.heads e, ∀ a, q x ≠ f a)
    (hqH : ∀ x ∈ D.heads e, {f x, f (D.mate x), q x} ∈ H)
    (S : Finset (α × α)) (g : α × α → V) (hg : Set.InjOn g S)
    (hS : ∀ p ∈ S, p.1 ∈ D.I ∧ p.2 ∉ D.I ∧ T.Adj p.1 p.2)
    (hgf : ∀ p ∈ S, ∀ a, g p ≠ f a) (hgq : ∀ p ∈ S, ∀ x ∈ D.heads e, g p ≠ q x)
    (hgH : ∀ p ∈ S, {f p.1, f p.2, g p} ∈ H)
    (heavy : ∀ a ∈ D.I, ∀ x, x ∉ D.I → T.Adj a x → (a, x) ∉ S → Hv H M (f a) (f x)) :
    ContainsExpansion T H := by
  let E₀ : Finset (α × α) := {p | p.1 ∈ D.I ∧ p.2 ∉ D.I ∧ T.Adj p.1 p.2}
  let E₁ : Finset (α × α) := (D.heads e).image fun x => (x, D.mate x)
  have hE₁ : ∀ p ∈ E₁, p.1 ∈ D.heads e ∧ p.2 = D.mate p.1 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact ⟨hx, rfl⟩
  have hSI : ∀ p ∈ S, p.1 ∈ D.I := fun p hp => (hS p hp).1
  have hI₁ : ∀ p ∈ E₁, p.1 ∉ D.I := fun p hp => (mem_heads.1 (hE₁ p hp).1).1
  have g1 : ∀ p ∈ S, (if p.1 ∈ D.I then g p else q p.1) = g p := fun p hp =>
    ite_eq_left (hSI p hp)
  have g2 : ∀ p ∈ E₁, (if p.1 ∈ D.I then g p else q p.1) = q p.1 := fun p hp =>
    ite_eq_right (hI₁ p hp)
  refine complete (H := H) f hf (E₀ ∪ E₁) (S ∪ E₁) ?_ ?_
    (fun p => if p.1 ∈ D.I then g p else q p.1) ?_ ?_ ?_ ?_
  · intro a b hab
    by_cases ha : a ∈ D.I
    · left
      refine mem_union_left _ ?_
      simp only [E₀, mem_filter, mem_univ, true_and]
      exact ⟨ha, fun hb => D.indep a ha b hb hab, hab⟩
    by_cases hb : b ∈ D.I
    · right
      refine mem_union_left _ ?_
      simp only [E₀, mem_filter, mem_univ, true_and]
      exact ⟨hb, ha, hab.symm⟩
    have h1 := ((D.adj_iff a ha b hb).1 hab)
    have h2 := ((D.adj_iff b hb a ha).1 hab.symm)
    rcases lt_or_gt_of_ne (he.ne hab.ne) with h | h
    · right
      refine mem_union_right _ (mem_image.2 ⟨b, mem_heads.2 ⟨hb, ?_⟩, by rw [← h2.1]⟩)
      rwa [← h2.1]
    · left
      refine mem_union_right _ (mem_image.2 ⟨a, mem_heads.2 ⟨ha, ?_⟩, by rw [← h1.1]⟩)
      rwa [← h1.1]
  · refine union_subset_union_left fun p hp => ?_
    simpa [E₀] using hS p hp
  · intro p hp p' hp' h
    rcases mem_union.1 (mem_coe.1 hp) with hp | hp <;>
      rcases mem_union.1 (mem_coe.1 hp') with hp' | hp'
    · simp only [g1 p hp, g1 p' hp'] at h; exact hg hp hp' h
    · simp only [g1 p hp, g2 p' hp'] at h; exact absurd h (hgq p hp _ (hE₁ p' hp').1)
    · simp only [g2 p hp, g1 p' hp'] at h; exact absurd h.symm (hgq p' hp' _ (hE₁ p hp).1)
    · simp only [g2 p hp, g2 p' hp'] at h
      have := hq (hE₁ p hp).1 (hE₁ p' hp').1 h
      exact Prod.ext this (by rw [(hE₁ p hp).2, (hE₁ p' hp').2, this])
  · intro p hp a
    rcases mem_union.1 hp with hp | hp
    · simp only [g1 p hp]; exact hgf p hp a
    · simp only [g2 p hp]; exact hqf _ (hE₁ p hp).1 a
  · intro p hp
    rcases mem_union.1 hp with hp | hp
    · simp only [g1 p hp]; exact hgH p hp
    · simp only [g2 p hp]
      rw [(hE₁ p hp).2]; exact hqH _ (hE₁ p hp).1
  · intro p hp hp'
    simp only [mem_union, not_or] at hp hp'
    have hp0 := hp.resolve_right hp'.2
    simp only [E₀, mem_filter, mem_univ, true_and] at hp0
    refine le_trans (Nat.add_le_add_left ?_ _)
      (hM.trans (heavy p.1 hp0.1 p.2 hp0.2.1 hp0.2.2 hp'.1))
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod]

omit [Fintype V] in
/-- Placement of the vertices outside `I`: `u₀` goes to `x₀`, every other unmatched vertex or
first end of a matching edge into its set `C`, and then every head into `N` of its partner. -/
theorem place (D : TreeData T t) (e : α → ℕ) {u₀ : α} (hu : u₀ ∉ D.I) (hu₀ : e u₀ = 0)
    (x₀ : V) (C : α → Finset V) (N : V → Finset V) (av : Finset V)
    (hC₀ : x₀ ∈ C u₀)
    (hC : ∀ a, a ∉ D.I → a ∉ D.heads e → a ≠ u₀ → 2 * Fintype.card α + 1 + #av ≤ #(C a))
    (hN : ∀ x ∈ D.heads e, ∀ y ∈ C (D.mate x), 2 * Fintype.card α + 1 + #av ≤ #(N y)) :
    ∃ f : α → V, Set.InjOn f (↑D.I : Set α)ᶜ ∧ f u₀ = x₀ ∧
      (∀ a, a ∉ D.I → a ∉ D.heads e → f a ∈ C a) ∧
      (∀ x ∈ D.heads e, f x ∈ N (f (D.mate x))) ∧ ∀ a, a ∉ D.I → a ≠ u₀ → f a ∉ av := by
  have : Nonempty V := ⟨x₀⟩
  let A₁ : Finset α := {a | a ∉ D.I ∧ a ∉ D.heads e ∧ a ≠ u₀}
  have hA₁ : #A₁ ≤ Fintype.card α := card_le_univ _
  obtain ⟨f₁, h1, h2⟩ := sdr A₁ C (insert x₀ av) (by
    intro a ha
    simp only [A₁, mem_filter, mem_univ, true_and] at ha
    have := hC a ha.1 ha.2.1 ha.2.2
    have := card_insert_le x₀ av
    omega)
  let f₂ := Function.update f₁ u₀ x₀
  have hf₂ : ∀ a, a ∉ D.I → a ∉ D.heads e → f₂ a ∈ C a := by
    intro a ha ha'
    by_cases h : a = u₀
    · subst h; simpa [f₂] using hC₀
    · simp only [f₂, Function.update_of_ne h]
      exact (h2 a (by simp [A₁, ha, ha', h])).1
  obtain ⟨f₃, h3, h4⟩ := sdr (D.heads e) (fun x => N (f₂ (D.mate x))) (univ.image f₂ ∪ av) (by
    intro x hx
    have hxI := (mem_heads.1 hx).1
    have := hN x hx _ (hf₂ _ (D.mate_notMem x hxI) (mate_notMem_heads hxI hx))
    have e1 := card_union_le (univ.image f₂) av
    have e2 : #(univ.image f₂) ≤ Fintype.card α := card_image_le
    have e3 : #(D.heads e) ≤ Fintype.card α := card_le_univ _
    omega)
  have hu' : u₀ ∉ D.heads e := notMem_heads_of_zero hu₀
  let f : α → V := fun a => if a ∈ D.heads e then f₃ a else f₂ a
  have fh : ∀ a, a ∈ D.heads e → f a = f₃ a := fun a ha => ite_eq_left ha
  have fn : ∀ a, a ∉ D.heads e → f a = f₂ a := fun a ha => ite_eq_right ha
  have hf₂inj : ∀ a b, a ∉ D.I → a ∉ D.heads e → b ∉ D.I → b ∉ D.heads e → f₂ a = f₂ b →
      a = b := by
    intro a b ha ha' hb hb' hab
    by_cases h : a = u₀ <;> by_cases h' : b = u₀
    · rw [h, h']
    · subst h
      simp only [f₂, Function.update_self, Function.update_of_ne h'] at hab
      have := (h2 b (by simp [A₁, hb, hb', h'])).2
      simp [hab] at this
    · subst h'
      simp only [f₂, Function.update_self, Function.update_of_ne h] at hab
      have := (h2 a (by simp [A₁, ha, ha', h])).2
      simp [hab] at this
    · simp only [f₂, Function.update_of_ne h, Function.update_of_ne h'] at hab
      exact h1 (by simp [A₁, ha, ha', h]) (by simp [A₁, hb, hb', h']) hab
  have hcross : ∀ a b, a ∈ D.heads e → f₃ a ≠ f₂ b := by
    intro a b ha hab
    have := (h4 a ha).2
    simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at this
    exact this.1 b hab.symm
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_compl_iff, mem_coe] at ha hb
    by_cases h : a ∈ D.heads e <;> by_cases h' : b ∈ D.heads e
    · rw [fh a h, fh b h'] at hab; exact h3 h h' hab
    · rw [fh a h, fn b h'] at hab; exact absurd hab (hcross a b h)
    · rw [fn a h, fh b h'] at hab; exact absurd hab.symm (hcross b a h')
    · rw [fn a h, fn b h'] at hab; exact hf₂inj a b ha h hb h' hab
  · rw [fn _ hu']; simp [f₂]
  · intro a ha ha'; rw [fn a ha']; exact hf₂ a ha ha'
  · intro x hx
    rw [fh x hx, fn _ (mate_notMem_heads (mem_heads.1 hx).1 hx)]
    exact (h4 x hx).1
  · intro a ha hau
    by_cases h : a ∈ D.heads e
    · rw [fh a h]
      have := (h4 a h).2
      simp only [mem_union, not_or] at this
      exact this.2
    · rw [fn a h]
      simp only [f₂, Function.update_of_ne hau]
      have := (h2 a (by simp [A₁, ha, h, hau])).2
      simp only [mem_insert, not_or] at this
      exact this.2

omit [Fintype α] [Fintype V] [DecidableEq V] in
/-- Combine a placement of `I` with a placement of the other vertices. -/
lemma glue_injective {ω f : α → V} (I : Finset α) (hω : Set.InjOn ω I)
    (hf : Set.InjOn f (↑I : Set α)ᶜ) (h : ∀ a ∈ I, ∀ b, b ∉ I → ω a ≠ f b) :
    Function.Injective fun a => if a ∈ I then ω a else f a := by
  intro a b hab
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp only [ha, hb, ite_true, ite_false] at hab
  · exact hω ha hb hab
  · exact absurd hab (h a ha b hb)
  · exact absurd hab.symm (h b hb a ha)
  · exact hf ha hb hab

end TreeData

/-- `Γ` consists of pairs forming a triple with every member of `A`, both ends having heavy pairs
with all members of `A`. -/
def Labels (H : Finset (Finset V)) (M : ℕ) (Γ : Finset (V × V)) (A : Finset V) : Prop :=
  ∀ x y, (x, y) ∈ Γ → ∀ w ∈ A, {x, y, w} ∈ H ∧ Hv H M x w ∧ Hv H M y w

/-- Every member of `S` has at least `4k` partners inside `S`. -/
def MinDeg (α : Type*) [Fintype α] (Γ : Finset (V × V)) (S : Finset V) : Prop :=
  ∀ x ∈ S, 4 * Fintype.card α + 1 ≤ #{y ∈ S | (x, y) ∈ Γ}

omit [Fintype V] [DecidableEq α] in
lemma MinDeg.card_le {Γ : Finset (V × V)} {S : Finset V} (h : MinDeg α Γ S) (hS : S.Nonempty) :
    4 * Fintype.card α + 1 ≤ #S := by
  obtain ⟨x, hx⟩ := hS
  exact (h x hx).trans (card_le_card (filter_subset _ _))

/-- A label set with `t + 1` members and enough pairs contains the expansion. -/
theorem TreeData.of_large_label (D : TreeData T t) (hM : Big α M)
    {Γ : Finset (V × V)} {A S : Finset V} (hA : t + 1 ≤ #A) (hΓ : Labels H M Γ A)
    (hS : S.Nonempty) (hd : MinDeg α Γ S) (hAS : Disjoint A S) : ContainsExpansion T H := by
  obtain ⟨e, he, heu⟩ := exists_order D.u
  obtain ⟨x₀, hx₀⟩ := hS
  have : Nonempty V := ⟨x₀⟩
  obtain ⟨ω, hω, hωA⟩ := exists_injOn (D.I ∪ D.heads e) A
    (by rw [card_I_union_heads he]; exact hA)
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := D.place e D.u_notMem heu x₀ (fun _ => S)
    (fun y => {z ∈ S | (y, z) ∈ Γ}) ∅ hx₀
    (fun _ _ _ _ => by have := hd.card_le ⟨x₀, hx₀⟩; simp only [card_empty]; omega)
    (fun _ _ y hy => by have := hd y hy; simp only [card_empty]; omega)
  have hfS : ∀ a, a ∉ D.I → f a ∈ S := by
    intro a ha
    by_cases h : a ∈ D.heads e
    · exact (mem_filter.1 (h4 a h)).1
    · exact h3 a ha h
  have hfA : ∀ a, a ∉ D.I → ∀ w ∈ A, Hv H M (f a) w := by
    intro a ha w hw
    obtain ⟨y, hy⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) (hd _ (hfS a ha)))
    exact (hΓ _ _ (mem_filter.1 hy).2 w hw).2.1
  have hωS : ∀ a ∈ D.I ∪ D.heads e, ∀ b, b ∉ D.I → ω a ≠ f b := fun a ha b hb h =>
    disjoint_left.1 hAS (hωA a ha) (h ▸ hfS b hb)
  refine D.embed e he hM (fun a => if a ∈ D.I then ω a else f a)
    (glue_injective D.I (hω.mono (by simp)) h1 fun a ha => hωS a (mem_union_left _ ha))
    ω (hω.mono (by simp)) ?_ ?_ ∅ (fun _ => x₀) (by simp) (by simp) (by simp) (by simp)
    (by simp) ?_
  · intro x hx a
    have hxI := (mem_heads.1 hx).1
    by_cases ha : a ∈ D.I
    · simp only [ha, ite_true]
      intro h
      have := hω (mem_coe.2 (mem_union_right _ hx)) (mem_coe.2 (mem_union_left _ ha)) h
      exact hxI (this ▸ ha)
    · simp only [ha, ite_false]
      exact hωS x (mem_union_right _ hx) a ha
  · intro x hx
    have hxI := (mem_heads.1 hx).1
    simp only [hxI, D.mate_notMem x hxI, ite_false]
    rw [Finset.insert_comm]
    exact (hΓ _ _ (mem_filter.1 (h4 x hx)).2 _ (hωA x (mem_union_right _ hx))).1
  · intro a ha x hx _ _
    simp only [ha, hx, ite_true, ite_false]
    exact (hfA x hx _ (hωA a (mem_union_left _ ha))).symm

/-- Two different labels of size `t` cannot have supports with a common vertex. -/
theorem TreeData.of_common_vertex (D : TreeData T t) (hM : Big α M)
    {Γ₁ Γ₂ : Finset (V × V)} {A₁ A₂ S₁ S₂ : Finset V} (hA₁ : t ≤ #A₁)
    (hΓ₁ : Labels H M Γ₁ A₁) (hΓ₂ : Labels H M Γ₂ A₂) (hd₁ : MinDeg α Γ₁ S₁)
    (hd₂ : MinDeg α Γ₂ S₂) (hd : Disjoint (A₁ ∪ A₂) (S₁ ∪ S₂)) {x₀ w : V} (hx₁ : x₀ ∈ S₁)
    (hx₂ : x₀ ∈ S₂) (hw : w ∈ A₂) (hw' : w ∉ A₁) : ContainsExpansion T H := by
  obtain ⟨e, he, heu⟩ := exists_order D.u
  have : Nonempty V := ⟨x₀⟩
  let R := (D.I ∪ D.heads e).erase D.v
  have hvI := D.v_mem
  have hvR : ∀ a ∈ D.I, a ≠ D.v → a ∈ R := fun a ha h =>
    mem_erase.2 ⟨h, mem_union_left _ ha⟩
  have hhR : ∀ a ∈ D.heads e, a ∈ R := fun a ha =>
    mem_erase.2 ⟨fun h => (mem_heads.1 ha).1 (h ▸ hvI), mem_union_right _ ha⟩
  obtain ⟨ω, hω, hωA⟩ := exists_injOn R A₁ (by
    rw [card_erase_of_mem (mem_union_left _ hvI), card_I_union_heads he]; exact hA₁)
  have leaf_mate : ∀ b, T.Adj D.v b → b ≠ D.u → b ∉ D.I → D.mate b = b := by
    intro b hb hbu hbI
    by_contra h
    have h1 := (D.adj_iff b hbI _ (D.mate_notMem b hbI)).2 ⟨rfl, h⟩
    exact D.mate_notMem b hbI (D.leaf b hb hbu _ h1 ▸ hvI)
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := D.place e D.u_notMem heu x₀
    (fun a => if T.Adj D.v a ∧ a ≠ D.u then S₂ else S₁)
    (fun y => {z ∈ S₁ | (y, z) ∈ Γ₁}) ∅ (by simpa using hx₁)
    (fun a _ _ _ => by
      have := hd₁.card_le ⟨x₀, hx₁⟩
      have := hd₂.card_le ⟨x₀, hx₂⟩
      simp only [card_empty]; split_ifs <;> omega)
    (fun x hx y hy => by
      have hxI := (mem_heads.1 hx).1
      rw [ite_eq_right] at hy
      · have := hd₁ y hy; simp only [card_empty]; omega
      · rintro ⟨h, h'⟩
        have := leaf_mate _ h h' (D.mate_notMem x hxI)
        rw [D.mate_mate x hxI] at this
        exact mate_ne hx this.symm)
  have hfS₁ : ∀ a, a ∉ D.I → ¬ (T.Adj D.v a ∧ a ≠ D.u) → f a ∈ S₁ := by
    intro a ha ha'
    by_cases h : a ∈ D.heads e
    · exact (mem_filter.1 (h4 a h)).1
    · have := h3 a ha h; rwa [ite_eq_right ha'] at this
  have hfS₂ : ∀ a, a ∉ D.I → T.Adj D.v a → f a ∈ S₂ := by
    intro a ha hva
    by_cases hau : a = D.u
    · rw [hau, h2]; exact hx₂
    by_cases h : a ∈ D.heads e
    · exact absurd (leaf_mate a hva hau ha) (mate_ne h)
    · have := h3 a ha h; rwa [ite_eq_left ⟨hva, hau⟩] at this
  have hfS : ∀ a, a ∉ D.I → f a ∈ S₁ ∪ S₂ := by
    intro a ha
    by_cases h : T.Adj D.v a ∧ a ≠ D.u
    · exact mem_union_right _ (hfS₂ a ha h.1)
    · exact mem_union_left _ (hfS₁ a ha h)
  have hv₁ : ∀ y ∈ S₁, ∀ w ∈ A₁, Hv H M y w := by
    intro y hy w hw
    obtain ⟨z, hz⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) (hd₁ _ hy))
    exact (hΓ₁ _ _ (mem_filter.1 hz).2 w hw).2.1
  have hv₂ : ∀ y ∈ S₂, ∀ w ∈ A₂, Hv H M y w := by
    intro y hy w hw
    obtain ⟨z, hz⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) (hd₂ _ hy))
    exact (hΓ₂ _ _ (mem_filter.1 hz).2 w hw).2.1
  let ω' := Function.update ω D.v w
  have hω'v : ω' D.v = w := Function.update_self ..
  have hω'ne : ∀ a, a ≠ D.v → ω' a = ω a := fun a ha => Function.update_of_ne ha ..
  have hω'A : ∀ a ∈ D.I ∪ D.heads e, ω' a ∈ A₁ ∪ A₂ := by
    intro a ha
    by_cases h : a = D.v
    · rw [h, hω'v]; exact mem_union_right _ hw
    · rw [hω'ne a h]; exact mem_union_left _ (hωA a (mem_erase.2 ⟨h, ha⟩))
  have hω' : Set.InjOn ω' (D.I ∪ D.heads e : Finset α) := by
    intro a ha b hb hab
    by_cases h : a = D.v <;> by_cases h' : b = D.v
    · rw [h, h']
    · rw [h, hω'v, hω'ne b h'] at hab
      exact absurd (hab ▸ hωA b (mem_erase.2 ⟨h', hb⟩)) hw'
    · rw [h', hω'v, hω'ne a h] at hab
      exact absurd (hab ▸ hωA a (mem_erase.2 ⟨h, ha⟩)) hw'
    · rw [hω'ne a h, hω'ne b h'] at hab
      exact hω (mem_erase.2 ⟨h, ha⟩) (mem_erase.2 ⟨h', hb⟩) hab
  have hωS : ∀ a ∈ D.I ∪ D.heads e, ∀ b, b ∉ D.I → ω' a ≠ f b := fun a ha b hb h =>
    disjoint_left.1 hd (hω'A a ha) (h ▸ hfS b hb)
  refine D.embed e he hM (fun a => if a ∈ D.I then ω' a else f a)
    (glue_injective D.I (hω'.mono (by simp)) h1 fun a ha => hωS a (mem_union_left _ ha))
    ω' (hω'.mono (by simp)) ?_ ?_ ∅ (fun _ => x₀) (by simp) (by simp) (by simp) (by simp)
    (by simp) ?_
  · intro x hx a
    have hxI := (mem_heads.1 hx).1
    by_cases ha : a ∈ D.I
    · simp only [ha, ite_true]
      intro h
      have := hω' (mem_coe.2 (mem_union_right _ hx)) (mem_coe.2 (mem_union_left _ ha)) h
      exact hxI (this ▸ ha)
    · simp only [ha, ite_false]
      exact hωS x (mem_union_right _ hx) a ha
  · intro x hx
    have hxI := (mem_heads.1 hx).1
    simp only [hxI, D.mate_notMem x hxI, ite_false]
    rw [Finset.insert_comm, hω'ne x fun h => hxI (h ▸ hvI)]
    exact (hΓ₁ _ _ (mem_filter.1 (h4 x hx)).2 _ (hωA x (hhR x hx))).1
  · intro a ha x hx hax _
    simp only [ha, hx, ite_true, ite_false]
    by_cases hav : a = D.v
    · subst hav
      rw [hω'v]; exact (hv₂ _ (hfS₂ x hx hax) _ hw).symm
    · rw [hω'ne a hav]
      refine (hv₁ _ (hfS₁ x hx ?_) _ (hωA a (hvR a ha hav))).symm
      rintro ⟨h, h'⟩
      exact hav (D.leaf x h h' a hax.symm)

end EdgeCriticalTreeTriples
