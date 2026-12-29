import Conjectures.EdgeCriticalTreeTriples.Embed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The structure of a tree whose cover and crosscut numbers agree

An independent set `I` attaining the crosscut number and of largest size leaves a matching and
isolated vertices.
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The structure of a tree with `τ = σ = t + 1`, relative to a largest optimal independent set
`I`.  Outside `I` the edges are the pairs `x, mate x` with `mate x ≠ x`, and there are `r` of
them. -/
structure TreeData (T : SimpleGraph α) [DecidableRel T.Adj] (t : ℕ) where
  /-- the independent set -/
  I : Finset α
  /-- the partner in the remaining matching, or the vertex itself -/
  mate : α → α
  /-- the number of edges of the matching -/
  r : ℕ
  /-- a vertex of `I` all of whose neighbours except `u` are leaves -/
  v : α
  /-- the exceptional neighbour of `v` -/
  u : α
  indep : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b
  mate_notMem : ∀ x, x ∉ I → mate x ∉ I
  mate_mate : ∀ x, x ∉ I → mate (mate x) = x
  adj_iff : ∀ x, x ∉ I → ∀ y, y ∉ I → (T.Adj x y ↔ y = mate x ∧ y ≠ x)
  pos : ∀ x, x ∉ I → ∃ a ∈ I, T.Adj a x
  nbr_disj : ∀ x, x ∉ I → mate x ≠ x → ∀ a, T.Adj a x → ¬ T.Adj a (mate x)
  card_eq : #I + r = t + 1
  heads_card : ∀ e : α → ℕ, Function.Injective e → #{x | x ∉ I ∧ e (mate x) < e x} = r
  count : ∑ x ∈ Iᶜ, #{a | a ∈ I ∧ T.Adj a x} + r + 1 = #I + #Iᶜ
  two_le : 2 ≤ #I
  v_mem : v ∈ I
  u_notMem : u ∉ I
  adj_vu : T.Adj v u
  leaf : ∀ b, T.Adj v b → b ≠ u → ∀ c, T.Adj b c → c = v

section
variable (T : SimpleGraph α) [DecidableRel T.Adj]

/-- The edges avoiding `I`. -/
def outEdges (I : Finset α) : Finset (Sym2 α) := T.edgeFinset.filter fun e => ∀ a ∈ e, a ∉ I

variable {T}

lemma mem_outEdges {I : Finset α} {a b : α} :
    s(a, b) ∈ outEdges T I ↔ T.Adj a b ∧ a ∉ I ∧ b ∉ I := by
  simp [outEdges]

lemma encard_induce_edgeSet (I : Finset α) :
    (T.induce (↑I : Set α)ᶜ).edgeSet.encard = #(outEdges T I) := by
  rw [← Set.encard_coe_eq_coe_finsetCard,
    ← (Sym2.map.injective (Subtype.val_injective (p := (· ∈ (↑I : Set α)ᶜ)))).encard_image]
  congr 1
  ext e
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e with
    | _ a b => exact mem_outEdges.2 ⟨he, a.2, b.2⟩
  · intro he
    induction e with
    | _ a b =>
      have := mem_outEdges.1 he
      exact ⟨s(⟨a, this.2.1⟩, ⟨b, this.2.2⟩), this.1, rfl⟩

lemma crosscutNum_eq_min {m : ℕ} (h : crosscutNum T = m) :
    (∀ I : Finset α, T.IsIndepSet I → m ≤ #I + #(outEdges T I)) ∧
      ∃ I : Finset α, T.IsIndepSet I ∧ #I + #(outEdges T I) = m := by
  classical
  have h1 : ∀ I : Finset α, T.IsIndepSet I → m ≤ #I + #(outEdges T I) := by
    intro I hI
    have := crosscutNum_le hI
    rw [h, encard_induce_edgeSet, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  refine ⟨h1, ?_⟩
  by_contra! hcon
  have : ((m + 1 : ℕ) : ℕ∞) ≤ crosscutNum T := by
    refine le_crosscutNum fun I hI => ?_
    have hI' : (↑I.toFinset : Set α) = I := Set.coe_toFinset I
    rw [← hI'] at hI ⊢
    rw [encard_induce_edgeSet, Set.encard_coe_eq_coe_finsetCard]
    have := h1 _ hI
    have := hcon _ hI
    exact_mod_cast (by omega : m + 1 ≤ #I.toFinset + #(outEdges T I.toFinset))
  rw [h] at this
  have : m + 1 ≤ m := by exact_mod_cast this
  omega

omit [Fintype α] [DecidableEq α] [DecidableRel T.Adj] in
lemma vertexCoverNum_le_card {C : Finset α} {m : ℕ} (h : T.vertexCoverNum = m)
    (hC : ∀ a b, T.Adj a b → a ∈ C ∨ b ∈ C) : m ≤ #C := by
  have := SimpleGraph.IsVertexCover.vertexCoverNum_le (G := T) (c := ↑C) fun a b => hC a b
  rw [h, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

omit [Fintype α] [DecidableEq α] [DecidableRel T.Adj] in
lemma no_triangle (hT : T.IsTree) {a b c : α} (h1 : T.Adj a b) (h2 : T.Adj b c)
    (h3 : T.Adj a c) : False := by
  obtain ⟨C⟩ := hT.isBipartite
  have e1 := C.valid h1
  have e2 := C.valid h2
  have e3 := C.valid h3
  revert e1 e2 e3
  generalize C a = x; generalize C b = y; generalize C c = z
  revert x y z; decide

/-- Outside an optimal independent set the edges form a matching. -/
theorem outEdges_matching {t : ℕ} (hτ : T.vertexCoverNum = (t + 1 : ℕ)) {I : Finset α}
    (hIc : #I + #(outEdges T I) = t + 1) :
    ∀ x y z, x ∉ I → y ∉ I → z ∉ I → T.Adj x y → T.Adj x z → y = z := by
  classical
  intro x y z hx hy hz hxy hxz
  by_contra hyz
  let E := ((outEdges T I).erase s(x, y)).erase s(x, z)
  have hE : #E + 2 = #(outEdges T I) := by
    have e1 : s(x, y) ∈ outEdges T I := mem_outEdges.2 ⟨hxy, hx, hy⟩
    have e2 : s(x, z) ∈ (outEdges T I).erase s(x, y) := by
      refine mem_erase.2 ⟨?_, mem_outEdges.2 ⟨hxz, hx, hz⟩⟩
      rw [Ne, Sym2.eq_iff]
      rintro (h | h)
      · exact hyz h.2.symm
      · exact hyz (h.2.trans h.1).symm
    have h1 := card_erase_add_one e1
    have h2 := card_erase_add_one e2
    simp only [E]
    omega
  let C := insert x (I ∪ E.image fun e => e.out.1)
  have hC : ∀ a b, T.Adj a b → a ∈ C ∨ b ∈ C := by
    intro a b hab
    by_contra! hcon
    simp only [C, mem_insert, mem_union, not_or] at hcon
    have hm : s(a, b) ∈ E := by
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, mem_outEdges.2 ⟨hab, hcon.1.2.1, hcon.2.2.1⟩⟩⟩ <;>
      · rw [Ne, Sym2.eq_iff]
        rintro (h | h)
        · exact hcon.1.1 h.1
        · exact hcon.2.1 h.2
    have := mem_image_of_mem (fun e : Sym2 α => e.out.1) hm
    rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(a, b)) with h | h <;> rw [h] at this
    · exact hcon.1.2.2 this
    · exact hcon.2.2.2 this
  have h1 := vertexCoverNum_le_card hτ hC
  have h2 : #C ≤ #I + #E + 1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) 1)
  omega

/-- A vertex outside an optimal independent set `I` with no neighbour in `I` can be added to
it. -/
theorem insert_optimal (hT : T.IsTree) {t : ℕ} (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {I : Finset α} (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b)
    (hIc : #I + #(outEdges T I) = t + 1) {x : α} (hx : x ∉ I) (hcon : ∀ a ∈ I, ¬ T.Adj a x) :
    T.IsIndepSet (insert x I : Finset α) ∧ #(insert x I) + #(outEdges T (insert x I)) = t + 1 := by
  classical
  obtain ⟨hmin, -⟩ := crosscutNum_eq_min hσ
  have hnt : Nontrivial α := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have := vertexCoverNum_le_card (C := ∅) hτ fun a b hab =>
      absurd (Subsingleton.elim a b) hab.ne
    simp at this
  have hI' : T.IsIndepSet (insert x I : Finset α) := by
    intro a ha b hb _ hab
    rcases mem_insert.1 (mem_coe.1 ha) with h | h <;>
      rcases mem_insert.1 (mem_coe.1 hb) with h' | h'
    · exact hab.ne (h.trans h'.symm)
    · exact hcon _ h' (h ▸ hab.symm)
    · exact hcon _ h (h' ▸ hab)
    · exact hind a h b h' hab
  obtain ⟨y, hy⟩ := hT.connected.preconnected.exists_adj_of_nontrivial x
  have hyI : y ∉ I := fun h => hcon y h hy.symm
  have hlt : #(outEdges T (insert x I)) < #(outEdges T I) := by
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨s(x, y), mem_outEdges.2 ⟨hy, hx, hyI⟩, fun h =>
        (mem_outEdges.1 h).2.1 (mem_insert_self _ _)⟩
    · intro e he
      induction e with
      | _ a b =>
        have := mem_outEdges.1 he
        simp only [mem_insert, not_or] at this
        exact mem_outEdges.2 ⟨this.1, this.2.1.2, this.2.2.2⟩
  have h1 := hmin _ hI'
  have hc : #(insert x I) = #I + 1 := card_insert_of_notMem hx
  exact ⟨hI', by omega⟩

/-- An optimal independent set that meets the neighbourhood of every other vertex carries the
structure described in `TreeData`. -/
theorem treeData_of_pos (hT : T.IsTree) {t : ℕ} (ht : 1 ≤ t)
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) {I : Finset α} (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b)
    (hIc : #I + #(outEdges T I) = t + 1) (hpos : ∀ x, x ∉ I → ∃ a ∈ I, T.Adj a x) :
    ∃ D : TreeData T t, D.I = I ∧ D.r = #(outEdges T I) := by
  classical
  have hmatch := outEdges_matching hτ hIc
  let mate : α → α := fun x => if h : x ∉ I ∧ ∃ y, y ∉ I ∧ T.Adj x y then h.2.choose else x
  have mate_spec : ∀ x y, x ∉ I → y ∉ I → T.Adj x y → mate x = y := by
    intro x y hx hy hxy
    have h : x ∉ I ∧ ∃ y, y ∉ I ∧ T.Adj x y := ⟨hx, y, hy, hxy⟩
    have e : mate x = h.2.choose := dite_eq_left h
    rw [e]
    exact hmatch x _ _ hx h.2.choose_spec.1 hy h.2.choose_spec.2 hxy
  have mate_or : ∀ x, x ∉ I → mate x = x ∨ (mate x ∉ I ∧ T.Adj x (mate x)) := by
    intro x hx
    by_cases h : ∃ y, y ∉ I ∧ T.Adj x y
    · obtain ⟨y, hy, hxy⟩ := h
      rw [mate_spec x y hx hy hxy]; exact .inr ⟨hy, hxy⟩
    · exact .inl (dite_eq_right fun h' => h h'.2)
  have mate_nm : ∀ x, x ∉ I → mate x ∉ I := by
    intro x hx
    rcases mate_or x hx with h | h
    · rwa [h]
    · exact h.1
  have mate_mate : ∀ x, x ∉ I → mate (mate x) = x := by
    intro x hx
    rcases mate_or x hx with h | h
    · rw [h, h]
    · exact mate_spec _ _ h.1 hx h.2.symm
  have adj_iff : ∀ x, x ∉ I → ∀ y, y ∉ I → (T.Adj x y ↔ y = mate x ∧ y ≠ x) := by
    intro x hx y hy
    constructor
    · intro h; exact ⟨(mate_spec x y hx hy h).symm, h.ne'⟩
    · rintro ⟨rfl, h⟩
      exact (mate_or x hx).resolve_left h |>.2
  have heads : ∀ e : α → ℕ, Function.Injective e →
      #{x | x ∉ I ∧ e (mate x) < e x} = #(outEdges T I) := by
    intro e he
    refine card_bij (fun x _ => s(x, mate x)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      refine mem_outEdges.2 ⟨(adj_iff x hx.1 _ (mate_nm x hx.1)).2 ⟨rfl, ?_⟩, hx.1, mate_nm x hx.1⟩
      intro h; rw [h] at hx; omega
    · intro x hx y hy h
      simp only [mem_filter, mem_univ, true_and] at hx hy
      rcases Sym2.eq_iff.1 h with h | h
      · exact h.1
      · have := mate_mate y hy.1
        rw [← h.1] at this
        rw [this] at hx; rw [← h.1] at hy; omega
    · intro s hs
      induction s with
      | _ a b =>
        obtain ⟨hab, ha, hb⟩ := mem_outEdges.1 hs
        have h1 := mate_spec a b ha hb hab
        have h2 := mate_spec b a hb ha hab.symm
        rcases lt_or_gt_of_ne (he.ne hab.ne) with h | h
        · exact ⟨b, by simp [h2, hb, h], by rw [h2]; exact Sym2.eq_swap⟩
        · exact ⟨a, by simp [h1, ha, h], by rw [h1]⟩
  have hcount : ∑ x ∈ Iᶜ, #{a | a ∈ I ∧ T.Adj a x} + #(outEdges T I) + 1 = #I + #Iᶜ := by
    have h1 := hT.card_edgeFinset
    have h2 : #I + #Iᶜ = Fintype.card α := card_add_card_compl I
    rw [h2, ← h1, ← card_sigma]
    congr 1
    have h3 : #T.edgeFinset = #(T.edgeFinset.filter fun e => ∀ a ∈ e, a ∉ I) +
        #(T.edgeFinset.filter fun e => ¬ ∀ a ∈ e, a ∉ I) :=
      (card_filter_add_card_filter_not _).symm
    rw [h3, add_comm]
    unfold outEdges
    congr 1
    refine card_bij (fun p _ => s(p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨x, a⟩ h
      simp only [mem_sigma, mem_compl, mem_filter, mem_univ, true_and] at h
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨h.2.2, fun h' => h' a (by simp) h.2.1⟩
    · rintro ⟨x, a⟩ h ⟨y, b⟩ h' heq
      simp only [mem_sigma, mem_compl, mem_filter, mem_univ, true_and] at h h'
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2; subst h1 h2; rfl
      · simp only at h1 h2; subst h1; exact absurd h.2.1 h'.1
    · intro e he
      induction e with
      | _ a b =>
        simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        obtain ⟨hab, h⟩ := he
        have : a ∈ I ∨ b ∈ I := by
          by_contra! hcon
          exact h fun c hc => by
            rcases Sym2.mem_iff.1 hc with rfl | rfl
            exacts [hcon.1, hcon.2]
        rcases this with ha | hb
        · exact ⟨⟨b, a⟩, by simpa [ha, hab] using fun hb => hind a ha b hb hab, rfl⟩
        · exact ⟨⟨a, b⟩, by simpa [hb, hab.symm] using fun ha => hind a ha b hb hab, Sym2.eq_swap⟩
  have htwo : 2 ≤ #I := by
    have : #Iᶜ ≤ ∑ x ∈ Iᶜ, #{a | a ∈ I ∧ T.Adj a x} := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun x hx => card_pos.2 ?_
      obtain ⟨a, ha, h⟩ := hpos x (mem_compl.1 hx)
      exact ⟨a, by simp [ha, h]⟩
    omega
  -- a vertex of `I` farthest from a vertex of `I`
  obtain ⟨ρ, hρ⟩ : I.Nonempty := card_pos.1 (by omega)
  obtain ⟨par, rank, hp1, hp2⟩ := exists_parent hT ρ
  obtain ⟨v, hv, hvmax⟩ := exists_max_image I rank ⟨ρ, hρ⟩
  have hrank : ∀ b, b ≠ ρ → rank ρ < rank b := by
    intro b
    induction h : rank b using Nat.strong_induction_on generalizing b with
    | _ m ih =>
      intro hb
      have := (hp1 b hb).2
      by_cases h' : par b = ρ
      · rw [h'] at this; omega
      · have := ih _ (by omega) (par b) rfl h'; omega
  have hvρ : v ≠ ρ := by
    rintro rfl
    obtain ⟨w, hw, hwρ⟩ := exists_mem_ne (by omega : 1 < #I) v
    have := hvmax w hw
    have := hrank w hwρ
    omega
  have hadj := (hp1 v hvρ).1
  refine ⟨⟨I, mate, #(outEdges T I), v, par v, hind, mate_nm, mate_mate, adj_iff, hpos, ?_, hIc,
    heads, hcount, htwo, hv, fun h => hind _ h v hv hadj, hadj.symm, ?_⟩, rfl, rfl⟩
  · intro x hx hm a h1 h2
    exact no_triangle hT h1 ((adj_iff x hx _ (mate_nm x hx)).2 ⟨rfl, hm⟩) h2
  · intro b hvb hb c hbc
    have hbv : b ≠ ρ ∧ v = par b := (hp2 v b hvb).resolve_right fun h => hb h.2
    by_contra hcv
    have hbI : b ∉ I := fun h => hind v hv b h hvb
    have hcb : c ≠ ρ ∧ b = par c := (hp2 b c hbc).resolve_right fun h => hcv (h.2.trans hbv.2.symm)
    have r1 := (hp1 b hbv.1).2
    have r2 := (hp1 c hcb.1).2
    rw [← hbv.2] at r1; rw [← hcb.2] at r2
    have hcI : c ∉ I := fun h => by have := hvmax c h; omega
    obtain ⟨d, hd, hdc⟩ := hpos c hcI
    have hdb : d ≠ b := fun h => hbI (h ▸ hd)
    have hdc' : d ≠ ρ ∧ c = par d := (hp2 c d hdc.symm).resolve_right fun h =>
      hdb (h.2.trans hcb.2.symm)
    have r3 := (hp1 d hdc'.1).2
    rw [← hdc'.2] at r3
    have := hvmax d hd
    omega

/-- A tree whose cover and crosscut numbers are both `t + 1`, with `t ≥ 1`, carries the structure
described in `TreeData`, relative to a largest optimal independent set. -/
theorem exists_treeData_max (hT : T.IsTree) {t : ℕ} (ht : 1 ≤ t)
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (hσ : crosscutNum T = (t + 1 : ℕ)) :
    ∃ D : TreeData T t, #D.I + #(outEdges T D.I) = t + 1 ∧
      ∀ I : Finset α, T.IsIndepSet I → #I + #(outEdges T I) = t + 1 → #I ≤ #D.I := by
  classical
  obtain ⟨-, I₀, hI₀, hI₀c⟩ := crosscutNum_eq_min hσ
  obtain ⟨I, hIm, hImax⟩ := exists_max_image
    (univ.filter fun I : Finset α => T.IsIndepSet I ∧ #I + #(outEdges T I) = t + 1) card
    ⟨I₀, by simp [hI₀, hI₀c]⟩
  simp only [mem_filter, mem_univ, true_and] at hIm hImax
  obtain ⟨hI, hIc⟩ := hIm
  have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b := fun a ha b hb hab => hI ha hb hab.ne hab
  obtain ⟨D, hD, -⟩ := treeData_of_pos hT ht hτ hind hIc fun x hx => by
    by_contra! hcon
    have := hImax _ (insert_optimal hT hτ hσ hind hIc hx hcon)
    rw [card_insert_of_notMem hx] at this; omega
  exact ⟨D, by rw [hD]; exact hIc, fun I' h1 h2 => by rw [hD]; exact hImax I' ⟨h1, h2⟩⟩

theorem exists_treeData (hT : T.IsTree) {t : ℕ} (ht : 1 ≤ t)
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (hσ : crosscutNum T = (t + 1 : ℕ)) :
    Nonempty (TreeData T t) := ⟨(exists_treeData_max hT ht hτ hσ).choose⟩

end

end EdgeCriticalTreeTriples
