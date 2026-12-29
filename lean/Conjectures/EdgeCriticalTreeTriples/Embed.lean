import Conjectures.EdgeCriticalTreeTriples.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
# Greedy embeddings of expanded trees
-/

namespace EdgeCriticalTreeTriples

open Finset

section complete
variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]

/-- The number of triples containing `x` and `y`, for a system of three-element sets. -/
def codeg (H : Finset (Finset V)) (x y : V) : ℕ := #{z | {x, y, z} ∈ H}

lemma codeg_comm (H : Finset (Finset V)) (x y : V) : codeg H x y = codeg H y x := by
  unfold codeg
  congr 1; ext z
  rw [mem_filter, mem_filter, Finset.insert_comm]

omit [Fintype V] in
lemma triple_ne {H : Finset (Finset V)} (hH : IsTripleSystem H) {x y z : V}
    (h : {x, y, z} ∈ H) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have := hH _ h
  rw [card_eq_three] at this
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact absurd (hH _ h) (by have := card_le_two (a := x) (b := z); simp; omega)
  · exact absurd (hH _ h) (by have := card_le_two (a := y) (b := x); simp; omega)
  · exact absurd (hH _ h) (by have := card_le_two (a := x) (b := y); simp; omega)

variable {T : SimpleGraph α} {H : Finset (Finset V)}

/-- Complete a placement of the vertices to a copy of the expansion.  Some private vertices are
prescribed; every other edge has at least `|α| + |E|` possible private vertices. -/
theorem complete (f : α → V) (hf : Function.Injective f) (E S : Finset (α × α))
    (hE : ∀ a b, T.Adj a b → (a, b) ∈ E ∨ (b, a) ∈ E) (hSE : S ⊆ E)
    (g₀ : α × α → V) (hg : Set.InjOn g₀ S) (hav : ∀ e ∈ S, ∀ a, g₀ e ≠ f a)
    (hval : ∀ e ∈ S, {f e.1, f e.2, g₀ e} ∈ H)
    (heavy : ∀ e ∈ E, e ∉ S → Fintype.card α + #E ≤ codeg H (f e.1) (f e.2)) :
    ContainsExpansion T H := by
  have main : ∀ R : Finset (α × α), R ⊆ E \ S → ∃ g : α × α → V, Set.InjOn g (S ∪ R : Finset _) ∧
      (∀ e ∈ S ∪ R, ∀ a, g e ≠ f a) ∧ ∀ e ∈ S ∪ R, {f e.1, f e.2, g e} ∈ H := by
    intro R
    induction R using Finset.induction with
    | empty => intro _; exact ⟨g₀, by simpa using hg, by simpa using hav, by simpa using hval⟩
    | insert e R he ih =>
      intro hR
      obtain ⟨g, h1, h2, h3⟩ := ih ((subset_insert _ _).trans hR)
      have heE := mem_sdiff.1 (hR (mem_insert_self _ _))
      have hSR : S ∪ R ⊆ E := union_subset hSE
        (((subset_insert _ _).trans hR).trans sdiff_subset)
      have heSR : e ∉ S ∪ R := by simp [heE.2, he]
      have hc : #(univ.image f ∪ (S ∪ R).image g) < codeg H (f e.1) (f e.2) := by
        refine lt_of_lt_of_le ?_ (heavy e heE.1 heE.2)
        refine (card_union_le _ _).trans_lt ?_
        have e1 : #(univ.image f) ≤ Fintype.card α := card_image_le
        have e2 : #((S ∪ R).image g) ≤ #(S ∪ R) := card_image_le
        have e3 : #(S ∪ R) < #E := card_lt_card
          (ssubset_iff_of_subset hSR |>.2 ⟨e, heE.1, heSR⟩)
        omega
      obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hc
      rw [mem_filter] at hz
      simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists, not_and] at hz'
      have hne : ∀ e' ∈ S ∪ R, e' ≠ e := fun e' h h' => heSR (h' ▸ h)
      have hins : S ∪ insert e R = insert e (S ∪ R) := by rw [union_insert]
      refine ⟨Function.update g e z, ?_, ?_, ?_⟩
      · rw [hins, coe_insert, Set.injOn_insert (by simpa using heSR)]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] at hab
          exact h1 ha hb hab
        · rintro ⟨a, ha, hab⟩
          rw [Function.update_self, Function.update_of_ne (hne a ha)] at hab
          exact hz'.2 a (by simpa using ha) hab
      · rw [hins]
        intro e' he' a
        rcases mem_insert.1 he' with rfl | h
        · rw [Function.update_self]; exact fun h => hz'.1 a h.symm
        · rw [Function.update_of_ne (hne _ h)]; exact h2 _ h a
      · rw [hins]
        intro e' he'
        rcases mem_insert.1 he' with rfl | h
        · rw [Function.update_self]; exact hz.2
        · rw [Function.update_of_ne (hne _ h)]; exact h3 _ h
  obtain ⟨g, h1, h2, h3⟩ := main (E \ S) subset_rfl
  rw [union_sdiff_of_subset hSE] at h1 h2 h3
  have pick : ∀ e : Sym2 α, e ∈ T.edgeSet → ∃ p ∈ E, s(p.1, p.2) = e := by
    intro e he
    induction e with
    | _ a b => rcases hE a b he with h | h
               · exact ⟨_, h, rfl⟩
               · exact ⟨_, h, Sym2.eq_swap⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · exact containsExpansion_of f (fun e => (hα.false e.out.1).elim) hf
      (fun e => (hα.false e.out.1).elim) (fun e => (hα.false e.out.1).elim) fun a => hα.elim a
  choose! p hp hpe using pick
  refine containsExpansion_of f (fun e => g (p e)) hf ?_ (fun e he a => h2 _ (hp e he) a) ?_
  · intro e he e' he' h
    have := h1 (hp e he) (hp e' he') h
    rw [← hpe e he, ← hpe e' he', this]
  · intro a b hab
    have hab' : s(a, b) ∈ T.edgeSet := hab
    have h := h3 _ (hp _ hab')
    have := hpe _ hab'
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rwa [h4, h5] at h
    · rw [h4, h5] at h; rwa [Finset.insert_comm]

end complete

section tree
variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α}

/-- Every vertex of a tree other than the root has a unique parent, closer to the root, and
every edge joins a vertex to its parent. -/
theorem exists_parent (hT : T.IsTree) (ρ : α) : ∃ (par : α → α) (rank : α → ℕ),
    (∀ b, b ≠ ρ → T.Adj (par b) b ∧ rank (par b) < rank b) ∧
    ∀ a b, T.Adj a b → (b ≠ ρ ∧ a = par b) ∨ (a ≠ ρ ∧ b = par a) := by
  classical
  have h1 : ∀ b, b ≠ ρ → ∃ a, T.Adj a b ∧ T.dist ρ a < T.dist ρ b := by
    intro b hb
    obtain ⟨p, hp⟩ := (hT.connected b ρ).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hb
    | cons h q =>
      refine ⟨_, h.symm, ?_⟩
      rw [T.dist_comm (u := ρ), T.dist_comm (u := ρ), ← hp]
      exact (SimpleGraph.dist_le q).trans_lt (by simp)
  choose! par hpar using h1
  refine ⟨par, T.dist ρ, hpar, ?_⟩
  let F : Finset (Sym2 α) := (univ.erase ρ).image fun b => s(par b, b)
  have hinj : Set.InjOn (fun b => s(par b, b)) (univ.erase ρ : Finset α) := by
    intro a ha b hb hab
    rcases Sym2.eq_iff.1 hab with h | h
    · exact h.2
    · have h2 := (hpar a (by simpa using ha)).2
      have h3 := (hpar b (by simpa using hb)).2
      rw [h.1] at h2; rw [← h.2] at h3; omega
  have hsub : F ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := mem_image.1 he
    rw [SimpleGraph.mem_edgeFinset]
    exact (hpar b (by simpa using hb)).1
  have hF : F = T.edgeFinset := by
    apply eq_of_subset_of_card_le hsub
    have := hT.card_edgeFinset
    rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ _), card_univ]
    omega
  intro a b hab
  have : s(a, b) ∈ F := by rw [hF, SimpleGraph.mem_edgeFinset]; exact hab
  obtain ⟨c, hc, h⟩ := mem_image.1 this
  have hc : c ≠ ρ := by simpa using hc
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hc, rfl⟩
  · exact .inr ⟨hc, rfl⟩

/-- Greedy embedding of a tree.  `ok` is required between a parent and its child, and the
symmetric relation `cf` must never hold between two images. -/
theorem tree_greedy (hT : T.IsTree) {β : Type*} [DecidableEq β] (S : Set β) (hS : S.Nonempty)
    (ok cf : β → β → Prop) (hcf : ∀ x y, cf x y → cf y x)
    (step : ∀ s ∈ S, ∀ used : Finset β, #used ≤ Fintype.card α → (∀ u ∈ used, u ∈ S) →
      ∃ s' ∈ S, ok s s' ∧ ∀ u ∈ used, ¬ cf u s') :
    ∃ (ρ : α) (par : α → α) (f : α → β), (∀ a, f a ∈ S) ∧
      (∀ b, b ≠ ρ → ok (f (par b)) (f b)) ∧
      (∀ a b, T.Adj a b → (b ≠ ρ ∧ a = par b) ∨ (a ≠ ρ ∧ b = par a)) ∧
      ∀ a b, a ≠ b → ¬ cf (f a) (f b) := by
  obtain ⟨ρ⟩ := hT.connected.nonempty
  obtain ⟨par, rank, h1, h2⟩ := exists_parent hT ρ
  obtain ⟨s₀, hs₀⟩ := hS
  have main : ∀ m, m + 1 ≤ Fintype.card α → ∃ (A : Finset α) (f : α → β), #A = m + 1 ∧ ρ ∈ A ∧
      (∀ b ∈ A, b ≠ ρ → par b ∈ A) ∧ (∀ a, f a ∈ S) ∧
      (∀ b ∈ A, b ≠ ρ → ok (f (par b)) (f b)) ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ cf (f a) (f b) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨{ρ}, fun _ => s₀, by simp, by simp, ?_, fun _ => hs₀, ?_, ?_⟩ <;> simp
    | succ m ih =>
      intro hm
      obtain ⟨A, f, hA, hρ, hcl, hfS, hok, hfc⟩ := ih (by omega)
      have hne : (Aᶜ).Nonempty := by
        rw [← card_pos, card_compl]; omega
      obtain ⟨b, hb, hmin⟩ := exists_min_image Aᶜ rank hne
      rw [mem_compl] at hb
      have hbρ : b ≠ ρ := fun h => hb (h ▸ hρ)
      have hpb : par b ∈ A := by
        by_contra h
        have := hmin _ (mem_compl.2 h)
        have := (h1 b hbρ).2
        omega
      obtain ⟨s', hs', hok', hcf'⟩ := step (f (par b)) (hfS _) (A.image f)
        (card_image_le.trans (by omega)) (by
          intro u hu; obtain ⟨a, -, rfl⟩ := mem_image.1 hu; exact hfS a)
      have hneb : ∀ a ∈ A, a ≠ b := fun a ha h => hb (h ▸ ha)
      refine ⟨insert b A, Function.update f b s', by rw [card_insert_of_notMem hb, hA],
        mem_insert_of_mem hρ, ?_, ?_, ?_, ?_⟩
      · intro c hc hcρ
        rcases mem_insert.1 hc with rfl | hc
        · exact mem_insert_of_mem hpb
        · exact mem_insert_of_mem (hcl c hc hcρ)
      · intro a
        by_cases h : a = b
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact hfS a
      · intro c hc hcρ
        rcases mem_insert.1 hc with rfl | hc
        · rwa [Function.update_self, Function.update_of_ne (hneb _ hpb)]
        · rw [Function.update_of_ne (hneb _ hc), Function.update_of_ne (hneb _ (hcl c hc hcρ))]
          exact hok c hc hcρ
      · intro a ha c hc hac
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hc with hc' | hc'
        · exact absurd (ha'.trans hc'.symm) hac
        · rw [ha', Function.update_self, Function.update_of_ne (hneb _ hc')]
          exact fun h => hcf' _ (mem_image_of_mem _ hc') (hcf _ _ h)
        · rw [hc', Function.update_self, Function.update_of_ne (hneb _ ha')]
          exact hcf' _ (mem_image_of_mem _ ha')
        · rw [Function.update_of_ne (hneb _ ha'), Function.update_of_ne (hneb _ hc')]
          exact hfc a ha' c hc' hac
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨ρ⟩
  obtain ⟨A, f, hA, -, -, hfS, hok, hfc⟩ := main (Fintype.card α - 1) (by omega)
  have hu : A = univ := (card_eq_iff_eq_univ A).1 (by omega)
  subst hu
  exact ⟨ρ, par, f, hfS, fun b => hok b (mem_univ _), h2,
    fun a b => hfc a (mem_univ _) b (mem_univ _)⟩

/-- A copy given by a rooted placement, with the private vertex of each edge attached to the
child. -/
theorem containsExpansion_of_parent {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (ρ : α) (par : α → α)
    (hpar : ∀ a b, T.Adj a b → (b ≠ ρ ∧ a = par b) ∨ (a ≠ ρ ∧ b = par a))
    (f q : α → V) (hf : Function.Injective f) (hq : ∀ a b, a ≠ ρ → b ≠ ρ → q a = q b → a = b)
    (hqf : ∀ a, a ≠ ρ → ∀ b, q a ≠ f b)
    (h : ∀ b, b ≠ ρ → {f (par b), f b, q b} ∈ H) : ContainsExpansion T H := by
  let E : Finset (α × α) := (univ.erase ρ).image fun b => (par b, b)
  have hE : ∀ e ∈ E, e.2 ≠ ρ ∧ e.1 = par e.2 := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := mem_image.1 he
    exact ⟨by simpa using hb, rfl⟩
  refine complete f hf E E ?_ subset_rfl (fun e => q e.2) ?_ ?_ ?_ fun e h h' => absurd h h'
  · intro a b hab
    rcases hpar a b hab with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact .inl (mem_image.2 ⟨b, by simpa using h, rfl⟩)
    · exact .inr (mem_image.2 ⟨a, by simpa using h, rfl⟩)
  · intro e he e' he' h
    have h1 := hE e he
    have h2 := hE e' he'
    have := hq _ _ h1.1 h2.1 h
    exact Prod.ext (by rw [h1.2, h2.2, this]) this
  · exact fun e he a => hqf _ (hE e he).1 a
  · intro e he
    have := h _ (hE e he).1
    rwa [← (hE e he).2] at this

end tree

end EdgeCriticalTreeTriples
