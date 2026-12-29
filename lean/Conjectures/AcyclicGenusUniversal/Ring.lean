import Conjectures.AcyclicGenusUniversal.Chord

/-!
# Joining consecutive neighbours

`exists_ring`: let `R` be an independent set of vertices of a graph of Euler genus at most `g`. Then edges
can be added without raising the genus such that every neighbour of a vertex `r ∈ R` is adjacent to the
next neighbours of `r` on both sides. In particular the neighbours of a vertex `r ∈ R` of degree two or
three become pairwise adjacent.
-/

namespace AcyclicGenusUniversal

open SimpleGraph Relation TreeAlphaFragileIndependenceDegeneracy
open scoped Classical

universe u

variable {W : Type u} {B : SimpleGraph W}

/-- Consecutive neighbours of `v` are adjacent (or equal, if `v` has only one neighbour). -/
def GoodAt (E : CellularEmbedding B) (v : W) : Prop :=
  ∀ f : Flag B, f.1.fst = v → f.1.snd = (E.corner f).1.snd ∨ B.Adj f.1.snd (E.corner f).1.snd

/-- If `r` has a second neighbour, then the corner at an edge leads to a different edge. -/
lemma corner_snd_ne (E : CellularEmbedding B) (f : Flag B) {z : W} (hz : B.Adj f.1.fst z)
    (hzf : z ≠ f.1.snd) : (E.corner f).1.snd ≠ f.1.snd := by
  intro h
  have h1 : (E.corner f).1 = f.1 := Dart.ext _ _ (Prod.ext (E.corner_fst f) h)
  have h2 : E.corner f = otherSide f := by
    refine Prod.ext h1 ?_
    have h5 : (E.corner f).2 ≠ f.2 := fun h => E.corner_ne _ (Prod.ext h1 h)
    show _ = !f.2
    cases h6 : (E.corner f).2 <;> cases h7 : f.2 <;> simp_all
  have h3 : ∀ a : Flag B, a.1 = f.1 → (E.corner a).1 = f.1 := by
    intro a ha
    by_cases h4 : a.2 = f.2
    · rw [show a = f from Prod.ext ha h4, h1]
    · have : a = E.corner f := by
        rw [h2]
        refine Prod.ext ha ?_
        show _ = !f.2
        cases h6 : a.2 <;> cases h7 : f.2 <;> simp_all
      rw [this, E.corner_corner]
  have h4 := orb_iff (σ := E.corner) (τ := otherSide) (p := fun a => a.1 = f.1)
    (fun a => ⟨h3 a, fun h => by simpa [E.corner_corner] using h3 _ h⟩) (fun a => Iff.rfl)
    (E.cyclic f (flag hz true) rfl)
  exact hzf (congrArg (fun d : B.Dart => d.snd) (h4.1 rfl))

/-- If `r` has a third neighbour, then the corners on both sides of an edge lead to different edges. -/
lemma corner_snd_ne_corner (E : CellularEmbedding B) (f : Flag B) {z : W} (hz : B.Adj f.1.fst z)
    (hzf : z ≠ f.1.snd) (hzx : z ≠ (E.corner f).1.snd) :
    (E.corner (otherSide f)).1.snd ≠ (E.corner f).1.snd := by
  intro h
  have h1 : (E.corner (otherSide f)).1 = (E.corner f).1 :=
    Dart.ext _ _ (Prod.ext ((E.corner_fst _).trans (E.corner_fst f).symm) h)
  have h2 : ∀ a : Flag B, a.1 = f.1 → a = f ∨ a = otherSide f := by
    intro a ha
    by_cases h4 : a.2 = f.2
    · exact .inl (Prod.ext ha h4)
    · refine .inr (Prod.ext ha ?_)
      show _ = !f.2
      cases h6 : a.2 <;> cases h7 : f.2 <;> simp_all
  have h3 : ∀ a : Flag B, a.1 = (E.corner f).1 → a = E.corner f ∨ a = E.corner (otherSide f) := by
    intro a ha
    by_cases h4 : a.2 = (E.corner f).2
    · exact .inl (Prod.ext ha h4)
    · refine .inr (Prod.ext (ha.trans h1.symm) ?_)
      have h5 : (E.corner (otherSide f)).2 ≠ (E.corner f).2 := fun h5 => by
        have h6 := congrArg E.corner (Prod.ext h1 h5 : E.corner (otherSide f) = E.corner f)
        rw [E.corner_corner, E.corner_corner] at h6
        exact CellularEmbedding.otherSide_ne _ h6
      cases h6 : a.2 <;> cases h7 : (E.corner f).2 <;> cases h8 : (E.corner (otherSide f)).2 <;>
        simp_all
  let p : Flag B → Prop := fun a => a.1 = f.1 ∨ a.1 = (E.corner f).1
  have h4 : ∀ a, p a → p (E.corner a) := by
    rintro a (h | h)
    · rcases h2 a h with rfl | rfl
      · exact .inr rfl
      · exact .inr h1
    · rcases h3 a h with rfl | rfl
      · exact .inl (by rw [E.corner_corner])
      · exact .inl (by rw [E.corner_corner]; rfl)
  have h5 := orb_iff (σ := E.corner) (τ := otherSide) (p := p)
    (fun a => ⟨h4 a, fun h => by simpa [E.corner_corner] using h4 _ h⟩) (fun a => Iff.rfl)
    (E.cyclic f (flag hz true) rfl)
  rcases h5.1 (.inl rfl) with h | h
  · exact hzf (congrArg (fun d : B.Dart => d.snd) h)
  · exact hzx (congrArg (fun d : B.Dart => d.snd) h)

lemma GoodAt.of_lift {B' : SimpleGraph W} {E : CellularEmbedding B} {E' : CellularEmbedding B'}
    {v : W} (h : GoodAt E v) (h1 : ∀ u, B'.Adj v u → B.Adj v u)
    (h2 : ∀ (a : Flag B) (a' : Flag B'), a.1.fst = v → a'.1.fst = v → a'.1.snd = a.1.snd →
      a'.2 = a.2 → (E'.corner a').1.snd = (E.corner a).1.snd)
    (h3 : ∀ a b, B.Adj v a → B.Adj v b → B.Adj a b → B'.Adj a b) : GoodAt E' v := by
  intro f' hf'
  have h4 : B.Adj v f'.1.snd := h1 _ (hf' ▸ f'.1.adj)
  have h5 := h2 (flag h4 f'.2) f' rfl hf' rfl rfl
  have h6 : B.Adj v (E.corner (flag h4 f'.2)).1.snd := by
    have := (E.corner (flag h4 f'.2)).1.adj
    rwa [E.corner_fst] at this
  rw [h5]
  exact (h (flag h4 f'.2) rfl).imp id (h3 _ _ h4 h6)

variable [Finite W] {g : ℕ}

/-- All chords around `r`. -/
lemma exists_chords (r : W) (n : ℕ) : ∀ {B : SimpleGraph W} (E : CellularEmbedding B),
    Nat.card Bᶜ.edgeSet = n → GenusLe E g → ∃ (B' : SimpleGraph W) (E' : CellularEmbedding B'),
      B ≤ B' ∧ GenusLe E' g ∧ GoodAt E' r ∧
      (∀ a b, B'.Adj a b → B.Adj a b ∨ (B.Adj r a ∧ B.Adj r b)) ∧
      ∀ v, ¬ B.Adj r v → GoodAt E v → GoodAt E' v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B E hn hE
  by_cases hr : GoodAt E r
  · exact ⟨B, E, le_rfl, hE, hr, fun _ _ h => .inl h, fun _ _ h => h⟩
  unfold GoodAt at hr
  push Not at hr
  obtain ⟨f, rfl, hxy, hadj⟩ := hr
  obtain ⟨B₁, E₁, hB, hE₁, h1, h2, h3⟩ := exists_chord E hE f hxy hadj
  have hrx : B.Adj f.1.fst f.1.snd := f.1.adj
  have hry : B.Adj f.1.fst (E.corner f).1.snd := by
    have := (E.corner f).1.adj
    rwa [E.corner_fst] at this
  have h4 : ∀ a b, B₁.Adj a b → B.Adj a b ∨ (B.Adj f.1.fst a ∧ B.Adj f.1.fst b) := by
    intro a b h
    rcases h2 a b h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl h
    · exact .inr ⟨hrx, hry⟩
    · exact .inr ⟨hry, hrx⟩
  have h5 : ∀ u, B₁.Adj f.1.fst u → B.Adj f.1.fst u := fun u h =>
    (h4 _ _ h).elim id fun h => absurd h.1 (B.irrefl)
  have hlt : Nat.card B₁ᶜ.edgeSet < n := by
    rw [← hn, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    refine Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.2 (compl_lt_compl_iff_lt.2 ?_))
      (Set.toFinite _)
    exact lt_of_le_of_ne hB fun h => hadj (h ▸ h1)
  obtain ⟨B', E', hB', hE', h6, h7, h8⟩ := ih _ hlt E₁ rfl hE₁
  refine ⟨B', E', hB.trans hB', hE', h6, fun a b h => ?_, fun v hv hEv => ?_⟩
  · rcases h7 a b h with h | ⟨h, h'⟩
    · exact h4 a b h
    · exact .inr ⟨h5 _ h, h5 _ h'⟩
  · refine h8 v (fun h => hv (h5 _ h)) (hEv.of_lift (fun u hu => ?_) (fun a a' h9 h10 h11 h12 => ?_)
      fun a b _ _ h => hB h)
    · exact (h4 _ _ hu).elim id fun h => absurd h.1 hv
    · have h13 : a' = lift hB a := flag_ext (h10.trans h9.symm) h11 h12
      rw [h13, h3 a (fun h => hv (by rw [← h9, h]; exact hrx))
        (fun h => hv (by rw [← h9, h]; exact hry))]
      rfl

/-- One vertex `r`: its neighbours outside `T` are cut off, and consecutive neighbours are joined. -/
lemma exists_ring_one {r : W} {T : Set W} (hT : T.Nonempty) (n : ℕ) :
    ∀ {B : SimpleGraph W} (E : CellularEmbedding B), {u | B.Adj r u ∧ u ∉ T}.ncard = n →
      (∀ u ∈ T, B.Adj r u) → B.Connected → GenusLe E g →
      ∃ (B' : SimpleGraph W) (E' : CellularEmbedding B'), B'.Connected ∧ GenusLe E' g ∧
        GoodAt E' r ∧ (∀ u, B'.Adj r u ↔ u ∈ T) ∧
        (∀ a b, B.Adj a b → a ≠ r → b ≠ r → B'.Adj a b) ∧
        (∀ a b, B'.Adj a b → B.Adj a b ∨ (B.Adj r a ∧ B.Adj r b)) ∧
        ∀ v, v ≠ r → ¬ B.Adj r v → GoodAt E v → GoodAt E' v := by
  induction n with
  | zero =>
    intro B E hn h1 hB hE
    obtain ⟨B', E', h2, h3, h4, h5, h6⟩ := exists_chords r _ E rfl hE
    refine ⟨B', E', hB.mono h2, h3, h4, fun u => ⟨fun h => ?_, fun h => h2 (h1 u h)⟩,
      fun a b h _ _ => h2 h, h5, fun v _ => h6 v⟩
    have h7 : B.Adj r u := (h5 _ _ h).elim id fun h => absurd h.1 B.irrefl
    by_contra h8
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hn
    exact (Set.eq_empty_iff_forall_notMem.1 hn) u ⟨h7, h8⟩
  | succ n ih =>
    intro B E hn h1 hB hE
    obtain ⟨B₁, E₁, h2, h3, h4, h5, h6⟩ := exists_chords r _ E rfl hE
    have h7 : ∀ u, B₁.Adj r u ↔ B.Adj r u := fun u =>
      ⟨fun h => (h5 _ _ h).elim id fun h => absurd h.1 B.irrefl, fun h => h2 h⟩
    obtain ⟨z, hz, hzT⟩ : {u | B.Adj r u ∧ u ∉ T}.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    obtain ⟨t, ht⟩ := hT
    have hz1 : B₁.Adj r z := h2 hz
    let d : B₁.Dart := ⟨(r, z), hz1⟩
    have hde : d.edge = s(r, z) := rfl
    -- the graph stays connected
    let x := (E₁.corner (flag hz1 true)).1.snd
    have hx1 : x ≠ z := corner_snd_ne E₁ (flag hz1 true) (z := t) (h2 (h1 t ht))
      (fun h => hzT ((show t = z from h) ▸ ht))
    have hx2 : B₁.Adj r x := by
      have := (E₁.corner (flag hz1 true)).1.adj
      rwa [E₁.corner_fst] at this
    have hx3 : B₁.Adj z x := (h4 (flag hz1 true) rfl).resolve_left (fun h => hx1 h.symm)
    have hadj : ∀ a b, (del B₁ d.edge).Adj a b ↔ B₁.Adj a b ∧ s(a, b) ≠ s(r, z) := fun a b =>
      deleteEdges_adj
    have hrz : (del B₁ d.edge).Reachable r z := by
      refine (Adj.reachable ((hadj r x).2 ⟨hx2, ?_⟩)).trans (Adj.reachable ((hadj x z).2 ⟨hx3.symm, ?_⟩))
      · simp [hx1, hz1.ne]
      · simp [hx2.ne', hx1]
    have hcon : (del B₁ d.edge).Connected := by
      have := hB.nonempty
      refine ⟨fun a b => ?_⟩
      obtain ⟨p⟩ := (hB.mono h2).preconnected a b
      induction p with
      | nil => exact .rfl
      | @cons a b c h _ ih =>
        refine Reachable.trans ?_ ih
        by_cases h8 : s(a, b) = s(r, z)
        · rcases Sym2.eq_iff.1 h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hrz
          · exact hrz.symm
        · exact Adj.reachable ((hadj a b).2 ⟨h, h8⟩)
    have hE₂ : GenusLe (delEmbedding E₁ (e := d.edge)) g := by
      refine (euler_iff _ hcon ((hadj r x).2 ⟨hx2, ?_⟩)).1
        (euler_del E₁ ((euler_iff _ (hB.mono h2) hz1).2 h3) d)
      simp [hx1, hz1.ne]
    have hcount : {u | (del B₁ d.edge).Adj r u ∧ u ∉ T}.ncard = n := by
      have h8 : {u | (del B₁ d.edge).Adj r u ∧ u ∉ T} = {u | B.Adj r u ∧ u ∉ T} \ {z} := by
        ext u
        simp only [Set.mem_ofPred_eq, hadj, h7, Set.mem_sdiff, Set.mem_singleton_iff]
        have : s(r, u) = s(r, z) ↔ u = z := Sym2.congr_right
        rw [ne_eq, this]; tauto
      have h9 := Set.ncard_sdiff_singleton_add_one (s := {u | B.Adj r u ∧ u ∉ T})
        (show z ∈ _ from ⟨hz, hzT⟩) (Set.toFinite _)
      rw [h8]; omega
    obtain ⟨B', E', k1, k2, k3, k4, k5, k6, k7⟩ := ih (delEmbedding E₁ (e := d.edge)) hcount
      (fun u hu => (hadj r u).2 ⟨h2 (h1 u hu), by
        simp only [ne_eq, Sym2.congr_right]; rintro rfl; exact hzT hu⟩) hcon hE₂
    refine ⟨B', E', k1, k2, k3, k4, fun a b h ha hb => k5 a b ((hadj a b).2 ⟨h2 h, ?_⟩) ha hb,
      fun a b h => ?_, fun v hvr hv hEv => ?_⟩
    · simp [ha, hb]
    · rcases k6 a b h with h | ⟨h, h'⟩
      · exact h5 a b ((hadj a b).1 h).1
      · exact .inr ⟨(h7 a).1 ((hadj r a).1 h).1, (h7 b).1 ((hadj r b).1 h').1⟩
    · have hvz : v ≠ z := by rintro rfl; exact hv hz
      refine k7 v hvr (fun h => hv ((h7 v).1 ((hadj r v).1 h).1)) ((h6 v hv hEv).of_lift
        (fun u hu => ((hadj v u).1 hu).1) (fun a a' h9 h10 h11 h12 => ?_) fun a b ha hb h => ?_)
      · have h13 : a = lift (del_le d.edge) a' := flag_ext (h9.trans h10.symm) h11.symm h12.symm
        have h14 := lift_corner_of_ne E₁ (e := d.edge) (a := a') (by
          rw [h10, hde]; simp [hvr, hvz])
        rw [h13, ← h14]
        rfl
      · refine (hadj a b).2 ⟨h, fun h' => ?_⟩
        have h15 : ¬ B₁.Adj v r := fun h => hv ((h7 v).1 h.symm)
        rcases Sym2.eq_iff.1 h' with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact h15 ha
        · exact h15 hb

/-- All vertices of an independent set. -/
lemma exists_ring_all {A : SimpleGraph W} {B : SimpleGraph W} (E : CellularEmbedding B) (hAB : A ≤ B)
    (hB : B.Connected) (hE : GenusLe E g) (R : Finset W) (hR : ∀ r ∈ R, ∀ r' ∈ R, ¬ A.Adj r r')
    (hne : ∀ r ∈ R, ∃ u, A.Adj r u) :
    ∃ (B' : SimpleGraph W) (E' : CellularEmbedding B'), B'.Connected ∧ GenusLe E' g ∧ A ≤ B' ∧
      ∀ r ∈ R, GoodAt E' r ∧ ∀ u, B'.Adj r u ↔ A.Adj r u := by
  induction R using Finset.induction_on with
  | empty => exact ⟨B, E, hB, hE, hAB, by simp⟩
  | insert r R hr ih =>
    obtain ⟨B₁, E₁, h1, h2, h3, h4⟩ := ih
      (fun a ha b hb => hR a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      (fun a ha => hne a (Finset.mem_insert_of_mem ha))
    obtain ⟨B', E', k1, k2, k3, k4, k5, k6, k7⟩ := exists_ring_one (r := r) (T := {u | A.Adj r u})
      (hne r (Finset.mem_insert_self _ _)) _ E₁ rfl (fun u hu => h3 hu) h1 h2
    have h5 : ∀ r' ∈ R, ¬ B₁.Adj r r' := fun r' hr' h =>
      hR r' (Finset.mem_insert_of_mem hr') r (Finset.mem_insert_self _ _) (((h4 r' hr').2 r).1 h.symm)
    refine ⟨B', E', k1, k2, fun a b h => ?_, fun r' hr' => ?_⟩
    · by_cases ha : a = r
      · subst ha; exact (k4 b).2 h
      by_cases hb : b = r
      · subst hb; exact ((k4 a).2 h.symm).symm
      exact k5 a b (h3 h) ha hb
    · rcases Finset.mem_insert.1 hr' with h6 | hr'
      · subst h6; exact ⟨k3, k4⟩
      · have h6 : r' ≠ r := fun h => hr (h ▸ hr')
        refine ⟨k7 r' h6 (h5 r' hr') (h4 r' hr').1, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
        · refine ((h4 r' hr').2 u).1 ((k6 _ _ h).resolve_right fun h => h5 r' hr' h.1)
        · refine k5 _ _ (h3 h) h6 fun h7 => ?_
          rw [h7] at h
          exact h5 r' hr' (h3 h).symm

omit [Finite W] in
/-- Joining consecutive neighbours. Let `R` be an independent set in a graph `A` of Euler genus at most
`g`. Then `A` is contained in a graph `A'` on the same vertices of Euler genus at most `g` such that the
following holds for every neighbour `w` of a vertex `r ∈ R`: if `r` has a second neighbour, then `w` is
adjacent in `A'` to another neighbour of `r`, and if `r` has at least three neighbours, then `w` is
adjacent in `A'` to two other neighbours of `r`. -/
theorem exists_ring {V : Type*} {A : SimpleGraph V} (hA : EulerGenusAtMost A g) (R : Set V)
    (hR : ∀ r ∈ R, ∀ r' ∈ R, ¬ A.Adj r r') :
    ∃ A' : SimpleGraph V, A ≤ A' ∧ EulerGenusAtMost A' g ∧ ∀ r ∈ R, ∀ w, A.Adj r w →
      ∀ z, A.Adj r z → z ≠ w → ∃ x, A.Adj r x ∧ x ≠ w ∧ A'.Adj w x ∧
        ∀ z', A.Adj r z' → z' ≠ w → z' ≠ x → ∃ y, A.Adj r y ∧ y ≠ w ∧ y ≠ x ∧ A'.Adj w y := by
  obtain ⟨N, B, E, hB, ⟨φ, hφ⟩, hE⟩ := hA
  let ψ : V ↪ Fin N := ⟨φ, hφ⟩
  have hAB : A.map ψ ≤ B := by
    rintro _ _ ⟨-, a, b, h, rfl, rfl⟩
    exact φ.map_adj h
  have hmap : ∀ a u, (A.map ψ).Adj (ψ a) u → ∃ b, ψ b = u ∧ A.Adj a b := by
    rintro a u ⟨-, a', b, h, h1, rfl⟩
    exact ⟨b, rfl, ψ.injective h1 ▸ h⟩
  have hmap' : ∀ {a b}, A.Adj a b → (A.map ψ).Adj (ψ a) (ψ b) := fun h => (map_adj_apply).2 h
  let R' : Finset (Fin N) := Finset.univ.filter fun v => ∃ r ∈ R, ψ r = v ∧ ∃ u, A.Adj r u
  obtain ⟨B', E', h1, h2, h3, h4⟩ := exists_ring_all E hAB hB (g := g)
    (by unfold GenusLe; rwa [Nat.card_fin]) R'
    (by
      intro v hv v' hv' h
      obtain ⟨r, hr, rfl, -⟩ := (Finset.mem_filter.1 hv).2
      obtain ⟨r', hr', rfl, -⟩ := (Finset.mem_filter.1 hv').2
      exact hR r hr r' hr' (map_adj_apply.1 h))
    (by
      intro v hv
      obtain ⟨r, hr, rfl, u, hu⟩ := (Finset.mem_filter.1 hv).2
      exact ⟨ψ u, hmap' hu⟩)
  refine ⟨B'.comap ψ, fun a b h => h3 (hmap' h), ⟨N, B', E', h1,
    ⟨⟨⟨ψ, fun h => h⟩, ψ.injective⟩⟩, by unfold GenusLe at h2; rwa [Nat.card_fin] at h2⟩, ?_⟩
  intro r hr w hw z hz hzw
  obtain ⟨h5, h6⟩ := h4 (ψ r) (Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hr, rfl, w, hw⟩)
  have hw' : B'.Adj (ψ r) (ψ w) := h3 (hmap' hw)
  have key : ∀ s, ∃ x, ψ x = (E'.corner (flag hw' s)).1.snd ∧ A.Adj r x ∧ x ≠ w ∧ B'.Adj (ψ w) (ψ x) := by
    intro s
    have k1 : B'.Adj (ψ r) (E'.corner (flag hw' s)).1.snd := by
      have := (E'.corner (flag hw' s)).1.adj
      rwa [E'.corner_fst] at this
    obtain ⟨x, k2, k3⟩ := hmap r _ ((h6 _).1 k1)
    have k4 : ψ x ≠ ψ w := by
      rw [k2]
      exact corner_snd_ne E' (flag hw' s) (h3 (hmap' hz)) (fun h => hzw (ψ.injective h))
    refine ⟨x, k2, k3, fun h => k4 (congrArg ψ h), ?_⟩
    have k5 := h5 (flag hw' s) rfl
    rw [← k2] at k5
    exact k5.resolve_left k4.symm
  obtain ⟨x, k1, k2, k3, k4⟩ := key true
  refine ⟨x, k2, k3, k4, fun z' hz' h7 h8 => ?_⟩
  obtain ⟨y, l1, l2, l3, l4⟩ := key false
  refine ⟨y, l2, l3, fun h => ?_, l4⟩
  refine corner_snd_ne_corner E' (flag hw' true) (h3 (hmap' hz')) (fun h => h7 (ψ.injective h))
    (fun h => h8 (ψ.injective (h.trans k1.symm))) ?_
  exact l1.symm.trans ((congrArg ψ h).trans k1)

end AcyclicGenusUniversal
