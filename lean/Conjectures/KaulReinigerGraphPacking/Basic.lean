import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Graph packing: definitions, greedy insertion, exchanges, the degree-sum theorem

A packing of `G` (on *positions* `β`) with `H` (on *labels* `α`) is a bijection `α ≃ β` taking
edges of `H` to non-edges of `G`.  The main result of this file is `packs_of_topSum_lt`, the
degree-sum packing theorem of Kaul and Reiniger (their Theorem 5).
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- `f` places every edge of `H` on a non-edge of `G`. -/
def IsPacking (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) : Prop :=
  ∀ x y, H.Adj x y → ¬ G.Adj (f x) (f y)

/-- The graphs `G` and `H` pack. -/
def Packs (G : SimpleGraph β) (H : SimpleGraph α) : Prop := ∃ f : α ≃ β, IsPacking G H f

/-- `S_k(J)`: the largest possible sum of the degrees of at most `k` vertices of `J`. -/
def topSum (J : SimpleGraph α) (k : ℕ) : ℕ :=
  ((univ : Finset α).powerset.filter (fun s => s.card ≤ k)).sup (fun s => ∑ x ∈ s, J.degree x)

/-- Every nonempty vertex set has a vertex with at most `d` neighbours inside it. -/
def IsDegenerate (H : SimpleGraph α) (d : ℕ) : Prop :=
  ∀ s : Finset α, s.Nonempty → ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ d

lemma le_topSum (J : SimpleGraph α) {k : ℕ} {s : Finset α} (hs : s.card ≤ k) :
    ∑ x ∈ s, J.degree x ≤ topSum J k :=
  Finset.le_sup (f := fun s => ∑ x ∈ s, J.degree x)
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ s), hs⟩)

lemma topSum_le (J : SimpleGraph α) {k N : ℕ}
    (h : ∀ s : Finset α, s.card ≤ k → ∑ x ∈ s, J.degree x ≤ N) : topSum J k ≤ N :=
  Finset.sup_le fun s hs => h s (mem_filter.mp hs).2

lemma exists_topSum (J : SimpleGraph α) (k : ℕ) :
    ∃ s : Finset α, s.card ≤ k ∧ ∑ x ∈ s, J.degree x = topSum J k := by
  have hne : ((univ : Finset α).powerset.filter (fun s => s.card ≤ k)).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup _ hne (fun s => ∑ x ∈ s, J.degree x)
  exact ⟨s, (mem_filter.mp hs).2, h.symm⟩

lemma degree_mono {J J' : SimpleGraph α} (h : J ≤ J') (x : α) : J.degree x ≤ J'.degree x := by
  refine card_le_card fun y hy => ?_
  rw [mem_neighborFinset] at hy ⊢
  exact h hy

lemma topSum_mono {J J' : SimpleGraph α} (h : J ≤ J') (k : ℕ) : topSum J k ≤ topSum J' k :=
  topSum_le J fun _ hs => (sum_le_sum fun x _ => degree_mono h x).trans (le_topSum J' hs)

lemma IsDegenerate.anti {H H' : SimpleGraph α} {d : ℕ} (h : IsDegenerate H d) (hle : H' ≤ H) :
    IsDegenerate H' d := by
  intro s hs
  obtain ⟨x, hx, hc⟩ := h s hs
  refine ⟨x, hx, le_trans (card_le_card fun y hy => ?_) hc⟩
  rw [mem_filter] at hy ⊢
  exact ⟨hy.1, hle hy.2⟩

lemma filter_adj_card_le_degree (J : SimpleGraph α) (s : Finset α) (x : α) :
    (s.filter (J.Adj x)).card ≤ J.degree x := by
  refine card_le_card fun y hy => ?_
  rw [mem_neighborFinset]
  exact (mem_filter.mp hy).2

/-- A nonempty graph has a non-isolated vertex of degree at most its degeneracy. -/
lemma IsDegenerate.exists_adj {H : SimpleGraph α} {d : ℕ} (h : IsDegenerate H d)
    (he : ∃ x y, H.Adj x y) : ∃ u v, H.Adj u v ∧ H.degree u ≤ d := by
  obtain ⟨x, y, hxy⟩ := he
  obtain ⟨u, hu, hc⟩ := h (univ.filter (fun z => ∃ w, H.Adj z w))
    ⟨x, mem_filter.mpr ⟨mem_univ _, y, hxy⟩⟩
  obtain ⟨v, hv⟩ := (mem_filter.mp hu).2
  refine ⟨u, v, hv, le_trans (card_le_card fun z hz => ?_) hc⟩
  rw [mem_neighborFinset] at hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, u, hz.symm⟩, hz⟩

/-! ## Partial packings -/

/-- `g` is injective on the labels `s` and places no edge of `H` inside `s` on an edge of `G`. -/
def PartialPack (G : SimpleGraph β) (H : SimpleGraph α) (s : Finset α) (g : α → β) : Prop :=
  Set.InjOn g s ∧ ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → ¬ G.Adj (g x) (g y)

lemma PartialPack.mono {G : SimpleGraph β} {H : SimpleGraph α} {s t : Finset α} {g : α → β}
    (h : PartialPack G H t g) (hst : s ⊆ t) : PartialPack G H s g :=
  ⟨h.1.mono (coe_subset.mpr hst), fun x hx y hy => h.2 x (hst hx) y (hst hy)⟩

lemma PartialPack.empty (G : SimpleGraph β) (H : SimpleGraph α) (g : α → β) :
    PartialPack G H ∅ g := ⟨by simp, by simp⟩

lemma PartialPack.insert {G : SimpleGraph β} {H : SimpleGraph α} {s : Finset α} {g : α → β}
    (h : PartialPack G H s g) {x : α} (hx : x ∉ s) {p : β} (hp : p ∉ s.image g)
    (hadj : ∀ y ∈ s, H.Adj x y → ¬ G.Adj p (g y)) :
    PartialPack G H (insert x s) (Function.update g x p) := by
  have hne : ∀ y ∈ s, Function.update g x p y = g y := fun y hy =>
    Function.update_of_ne (fun e => hx (by rw [← e]; exact hy)) _ _
  have hpne : ∀ y ∈ s, g y ≠ p := fun y hy e => hp (mem_image.mpr ⟨y, hy, e⟩)
  constructor
  · intro a ha b hb hab
    rw [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [Function.update_self, hne b hb] at hab
      exact absurd hab.symm (hpne b hb)
    · rw [Function.update_self, hne a ha] at hab
      exact absurd hab (hpne a ha)
    · rw [hne a ha, hne b hb] at hab
      exact h.1 ha hb hab
  · intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd hab (H.irrefl)
    · rw [Function.update_self, hne b hb]
      exact hadj b hb hab
    · rw [Function.update_self, hne a ha]
      exact fun c => hadj a ha hab.symm c.symm
    · rw [hne a ha, hne b hb]
      exact h.2 a ha b hb hab

/-- Greedy insertion of the labels `t` at positions in `P`, keeping the placement of `s₀`. -/
lemma greedy (G : SimpleGraph β) (H : SimpleGraph α) (P : Finset β) (s₀ : Finset α) (g : α → β)
    (hg : PartialPack G H s₀ g) (t : Finset α) (hdisj : Disjoint s₀ t)
    (hfree : ∀ r ⊆ t, r.Nonempty → ∃ x ∈ r, ∀ g' : α → β,
      PartialPack G H (s₀ ∪ r.erase x) g' → (∀ y ∈ s₀, g' y = g y) →
      (∀ y ∈ r.erase x, g' y ∈ P) →
      ∃ p ∈ P, p ∉ (s₀ ∪ r.erase x).image g' ∧
        ∀ y ∈ s₀ ∪ r.erase x, H.Adj x y → ¬ G.Adj p (g' y)) :
    ∃ g' : α → β, PartialPack G H (s₀ ∪ t) g' ∧ (∀ y ∈ s₀, g' y = g y) ∧ ∀ y ∈ t, g' y ∈ P := by
  induction t using Finset.strongInduction with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨g, by simpa using hg, fun _ _ => rfl, by simp⟩
    obtain ⟨x, hx, hstep⟩ := hfree t Subset.rfl hne
    have hsub : t.erase x ⊆ t := erase_subset _ _
    obtain ⟨g', h1, h2, h3⟩ := ih (t.erase x) (erase_ssubset hx)
      (hdisj.mono_right hsub) (fun r hr => hfree r (hr.trans hsub))
    obtain ⟨p, hpP, hp, hadj⟩ := hstep g' h1 h2 h3
    have hx0 : x ∉ s₀ := fun h => Finset.disjoint_left.mp hdisj h hx
    have hxs : x ∉ s₀ ∪ t.erase x := by simp [hx0]
    have he : s₀ ∪ t = insert x (s₀ ∪ t.erase x) := by
      rw [← union_insert, insert_erase hx]
    refine ⟨Function.update g' x p, he ▸ h1.insert hxs hp hadj, fun y hy => ?_, fun y hy => ?_⟩
    · rw [Function.update_of_ne (fun e : y = x => hx0 (by rw [← e]; exact hy)), h2 y hy]
    · by_cases e : y = x
      · subst e; rwa [Function.update_self]
      · rw [Function.update_of_ne e]
        exact h3 y (mem_erase.mpr ⟨e, hy⟩)

/-- A position in `P` is free for `x` if the occupied and excluded positions are too few. -/
lemma exists_free (G : SimpleGraph β) (H : SimpleGraph α) (P : Finset β) (s : Finset α)
    (g : α → β) (x : α) (h : s.card + ∑ y ∈ s.filter (H.Adj x), G.degree (g y) < P.card) :
    ∃ p ∈ P, p ∉ s.image g ∧ ∀ y ∈ s, H.Adj x y → ¬ G.Adj p (g y) := by
  set F := s.image g ∪ (s.filter (H.Adj x)).biUnion (fun y => G.neighborFinset (g y)) with hF
  have hFc : F.card < P.card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (add_le_add card_image_le ?_)) h
    exact card_biUnion_le
  obtain ⟨p, hpP, hpF⟩ := exists_mem_notMem_of_card_lt_card hFc
  rw [hF, mem_union, not_or] at hpF
  refine ⟨p, hpP, hpF.1, fun y hy hxy hadj => hpF.2 ?_⟩
  exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, (mem_neighborFinset _ _ _).mpr hadj.symm⟩

/-- A partial packing containing both ends of every edge of `H` extends to a packing. -/
lemma PartialPack.extend {G : SimpleGraph β} {H : SimpleGraph α} {s : Finset α} {g : α → β}
    (h : PartialPack G H s g) (hcard : Fintype.card α = Fintype.card β)
    (hs : ∀ x y, H.Adj x y → x ∈ s ∧ y ∈ s) :
    ∃ f : α ≃ β, IsPacking G H f ∧ ∀ x ∈ s, f x = g x := by
  have hc : Fintype.card α = (univ : Finset β).card := by rw [card_univ]; exact hcard
  obtain ⟨f, hf⟩ := Finset.exists_equiv_extend_of_card_eq hc (s := s) (f := g)
    (subset_univ _) h.1
  let e : α ≃ β := f.trans ((Equiv.subtypeUnivEquiv (fun x => mem_univ x)))
  have he : ∀ x ∈ s, e x = g x := fun x hx => hf x hx
  refine ⟨e, fun x y hxy => ?_, he⟩
  obtain ⟨hx, hy⟩ := hs x y hxy
  rw [he x hx, he y hy]
  exact h.2 x hx y hy hxy

/-- Placing a set `s` of labels inside a union `U` of components of `G`, and the other labels
outside `U`, gives a packing: edges of `H` between the two parts never conflict. -/
lemma packs_glue {G : SimpleGraph β} {H : SimpleGraph α} (hcard : Fintype.card α = Fintype.card β)
    (s : Finset α) (U : Finset β) (hU : ∀ p q, G.Adj p q → (p ∈ U ↔ q ∈ U))
    (g₁ g₂ : α → β) (h₁ : PartialPack G H s g₁) (h₂ : PartialPack G H sᶜ g₂)
    (m₁ : ∀ x ∈ s, g₁ x ∈ U) (m₂ : ∀ x, x ∉ s → g₂ x ∉ U) : Packs G H := by
  set g : α → β := fun x => if x ∈ s then g₁ x else g₂ x with hg
  have e1 : ∀ x ∈ s, g x = g₁ x := fun x hx => by simp [hg, hx]
  have e2 : ∀ x, x ∉ s → g x = g₂ x := fun x hx => by simp [hg, hx]
  have key : PartialPack G H univ g := by
    constructor
    · intro a _ b _ hab
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
      · rw [e1 a ha, e1 b hb] at hab
        exact h₁.1 ha hb hab
      · rw [e1 a ha, e2 b hb] at hab
        exact absurd (hab ▸ m₁ a ha) (m₂ b hb)
      · rw [e2 a ha, e1 b hb] at hab
        exact absurd (hab.symm ▸ m₁ b hb) (m₂ a ha)
      · rw [e2 a ha, e2 b hb] at hab
        exact h₂.1 (mem_compl.mpr ha) (mem_compl.mpr hb) hab
    · intro a _ b _ hab hadj
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
      · rw [e1 a ha, e1 b hb] at hadj
        exact h₁.2 a ha b hb hab hadj
      · rw [e1 a ha, e2 b hb] at hadj
        exact m₂ b hb ((hU _ _ hadj).mp (m₁ a ha))
      · rw [e2 a ha, e1 b hb] at hadj
        exact m₂ a ha ((hU _ _ hadj).mpr (m₁ b hb))
      · rw [e2 a ha, e2 b hb] at hadj
        exact h₂.2 a (mem_compl.mpr ha) b (mem_compl.mpr hb) hab hadj
  obtain ⟨f, hf, _⟩ := key.extend hcard (fun x y _ => ⟨mem_univ _, mem_univ _⟩)
  exact ⟨f, hf⟩

/-! ## A single conflict and the exchange argument -/

/-- `uv` is the only edge of `H` which `f` places on an edge of `G`. -/
structure Sole (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u v : α) : Prop where
  adj : H.Adj u v
  conf : G.Adj (f u) (f v)
  uniq : ∀ x y, H.Adj x y → G.Adj (f x) (f y) → s(x, y) = s(u, v)

/-- Exchanging `u` with `x` removes the sole conflict `uv`. -/
lemma Sole.swap_packing {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u v x : α}
    (h : Sole G H f u v) (hxu : x ≠ u) (hxv : x ≠ v)
    (h1 : ∀ a, H.Adj u a → ¬ G.Adj (f x) (f a))
    (h2 : ∀ t, G.Adj (f u) (f t) → ¬ H.Adj t x) :
    IsPacking G H ((Equiv.swap u x).trans f) := by
  intro a b hab hadj
  have hux : ∀ c, H.Adj u c → c ≠ x → ¬ G.Adj (f x) (f c) := fun c hc _ => h1 c hc
  have hself : H.Adj u x → ¬ G.Adj (f x) (f u) := by
    intro hH hG
    have := h.uniq u x hH hG.symm
    rw [Sym2.eq_iff] at this
    rcases this with ⟨_, e⟩ | ⟨_, e⟩
    · exact hxv e
    · exact hxu e
  have hsw : ∀ c, c ≠ u → c ≠ x → (Equiv.swap u x).trans f c = f c := by
    intro c hc hc'
    simp [Equiv.swap_apply_of_ne_of_ne hc hc']
  have gu : (Equiv.swap u x).trans f u = f x := by simp
  have gx : (Equiv.swap u x).trans f x = f u := by simp
  -- conflicts at `u`
  have keyu : ∀ b, H.Adj u b →
      ¬ G.Adj ((Equiv.swap u x).trans f u) ((Equiv.swap u x).trans f b) := by
    intro b hb
    rw [gu]
    by_cases e : b = x
    · subst e
      rw [gx]
      exact hself hb
    · rw [hsw b hb.ne' e]
      exact h1 b hb
  have keyx : ∀ b, b ≠ u → H.Adj x b →
      ¬ G.Adj ((Equiv.swap u x).trans f x) ((Equiv.swap u x).trans f b) := by
    intro b hbu hb hG
    rw [gx, hsw b hbu hb.ne'] at hG
    exact h2 b hG hb.symm
  by_cases au : a = u
  · subst au; exact keyu b hab hadj
  by_cases bu : b = u
  · subst bu; exact keyu a hab.symm hadj.symm
  by_cases ax : a = x
  · subst ax; exact keyx b bu hab hadj
  by_cases bx : b = x
  · subst bx; exact keyx a au hab.symm hadj.symm
  rw [hsw a au ax, hsw b bu bx] at hadj
  have := h.uniq a b hab hadj
  rw [Sym2.eq_iff] at this
  rcases this with ⟨e, _⟩ | ⟨_, e⟩
  · exact au e
  · exact bu e

/-- Labels placed at neighbours of the images of the `H`-neighbours of `u`. -/
def covB (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u : α) : Finset α :=
  univ.filter (fun x => ∃ a, H.Adj u a ∧ G.Adj (f x) (f a))

/-- Labels placed at neighbours of the position of `u`. -/
def covT (G : SimpleGraph β) (f : α ≃ β) (u : α) : Finset α :=
  univ.filter (fun t => G.Adj (f u) (f t))

/-- `H`-neighbours of the labels in `covT`. -/
def covC (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u : α) : Finset α :=
  (covT G f u).biUnion (fun t => H.neighborFinset t)

lemma mem_covB {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u x : α} :
    x ∈ covB G H f u ↔ ∃ a, H.Adj u a ∧ G.Adj (f x) (f a) := by simp [covB]

lemma mem_covT {G : SimpleGraph β} {f : α ≃ β} {u t : α} :
    t ∈ covT G f u ↔ G.Adj (f u) (f t) := by simp [covT]

lemma mem_covC {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u x : α} :
    x ∈ covC G H f u ↔ ∃ t, G.Adj (f u) (f t) ∧ H.Adj t x := by
  simp [covC, mem_covT]

lemma card_covT_le (G : SimpleGraph β) (f : α ≃ β) (u : α) :
    (covT G f u).card ≤ G.degree (f u) := by
  refine card_le_card_of_injOn f (fun t ht => ?_) f.injective.injOn
  rw [mem_coe, mem_neighborFinset]
  exact mem_covT.mp ht

lemma card_covB_le (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u : α) :
    (covB G H f u).card ≤ ∑ a ∈ H.neighborFinset u, G.degree (f a) := by
  have h : (covB G H f u).card ≤
      ((H.neighborFinset u).biUnion (fun a => G.neighborFinset (f a))).card := by
    refine card_le_card_of_injOn f (fun x hx => ?_) f.injective.injOn
    obtain ⟨a, ha, hG⟩ := mem_covB.mp hx
    exact mem_biUnion.mpr ⟨a, (mem_neighborFinset _ _ _).mpr ha,
      (mem_neighborFinset _ _ _).mpr hG.symm⟩
  exact h.trans card_biUnion_le

lemma card_covC_le (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u : α) :
    (covC G H f u).card ≤ ∑ t ∈ covT G f u, H.degree t :=
  card_biUnion_le

/-- If there is no packing, every label other than `v` is obstructed. -/
lemma Sole.cover {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u v : α}
    (h : Sole G H f u v) (hno : ¬ Packs G H) {x : α} (hxv : x ≠ v) :
    x ∈ covB G H f u ∨ x ∈ covC G H f u := by
  by_cases hxu : x = u
  · subst hxu
    exact Or.inl (mem_covB.mpr ⟨v, h.adj, h.conf⟩)
  by_contra hc
  rw [not_or, mem_covB, mem_covC] at hc
  exact hno ⟨_, h.swap_packing hxu hxv (fun a ha hG => hc.1 ⟨a, ha, hG⟩)
    (fun t ht hH => hc.2 ⟨t, ht, hH⟩)⟩

lemma Sole.u_mem {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u v : α}
    (h : Sole G H f u v) : u ∈ covB G H f u ∩ covC G H f u :=
  mem_inter.mpr ⟨mem_covB.mpr ⟨v, h.adj, h.conf⟩,
    mem_covC.mpr ⟨v, h.conf, h.adj.symm⟩⟩

/-- The counting inequality of the exchange argument. -/
lemma Sole.card_le {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u v : α}
    (h : Sole G H f u v) (hno : ¬ Packs G H) :
    Fintype.card α ≤ (covB G H f u).card + (covC G H f u).card := by
  have h1 : univ.erase v ⊆ covB G H f u ∪ covC G H f u := by
    intro x hx
    rw [mem_union]
    exact h.cover hno (ne_of_mem_erase hx)
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_univ _), card_univ] at h2
  have h3 := card_union_add_card_inter (covB G H f u) (covC G H f u)
  have h4 : 0 < (covB G H f u ∩ covC G H f u).card := card_pos.mpr ⟨u, h.u_mem⟩
  omega

/-- An edge of a minimal obstruction can be made the only conflict. -/
lemma exists_sole {G : SimpleGraph β} {H : SimpleGraph α} (hno : ¬ Packs G H) {u v : α}
    (huv : H.Adj u v) (hp : Packs G (H.deleteEdges {s(u, v)})) : ∃ f, Sole G H f u v := by
  obtain ⟨f, hf⟩ := hp
  have huniq : ∀ x y, H.Adj x y → G.Adj (f x) (f y) → s(x, y) = s(u, v) := by
    intro x y hxy hG
    by_contra hne
    exact hf x y (by rw [deleteEdges_adj]; exact ⟨hxy, hne⟩) hG
  refine ⟨f, huv, ?_, huniq⟩
  by_contra hG
  refine hno ⟨f, fun x y hxy hadj => ?_⟩
  have := huniq x y hxy hadj
  rw [Sym2.eq_iff] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hG hadj
  · exact hG hadj.symm

lemma ncard_deleteEdges_lt {H : SimpleGraph α} {u v : α} (huv : H.Adj u v) :
    (H.deleteEdges {s(u, v)}).edgeSet.ncard < H.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_lt_of_mem (by simpa using huv)

/-- **Kaul–Reiniger, Theorem 5.** If `H` is `d`-degenerate and `S_b(H) + S_d(G) < n`, where
`b = Δ(G)`, then `G` and `H` pack. -/
theorem packs_of_topSum_lt (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (d : ℕ) (hd : IsDegenerate H d)
    (h : topSum H G.maxDegree + topSum G d < Fintype.card α) : Packs G H := by
  induction hn : H.edgeSet.ncard using Nat.strong_induction_on generalizing H with
  | _ m ih =>
    by_cases he : ∃ x y, H.Adj x y
    swap
    · obtain ⟨f⟩ := Fintype.card_eq.mp hcard
      exact ⟨f, fun x y hxy => absurd ⟨x, y, hxy⟩ he⟩
    by_contra hno
    obtain ⟨u, v, huv, hdu⟩ := hd.exists_adj he
    have hle : H.deleteEdges {s(u, v)} ≤ H := deleteEdges_le _
    have hp : Packs G (H.deleteEdges {s(u, v)}) :=
      ih _ (hn ▸ ncard_deleteEdges_lt huv) _ (hd.anti hle)
        (lt_of_le_of_lt (add_le_add_left (topSum_mono hle _) _) h) rfl
    obtain ⟨f, hf⟩ := exists_sole hno huv hp
    have h1 := hf.card_le hno
    have h2 : (covB G H f u).card ≤ topSum G d := by
      refine (card_covB_le G H f u).trans ?_
      have : ∑ a ∈ H.neighborFinset u, G.degree (f a)
          = ∑ p ∈ (H.neighborFinset u).map f.toEmbedding, G.degree p := by
        rw [sum_map]; rfl
      rw [this]
      refine le_topSum G ?_
      rw [card_map]
      exact hdu
    have h3 : (covC G H f u).card ≤ topSum H G.maxDegree :=
      (card_covC_le G H f u).trans
        (le_topSum H ((card_covT_le G f u).trans (G.degree_le_maxDegree _)))
    omega

end

end KaulReinigerGraphPacking
