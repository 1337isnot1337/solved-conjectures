import Conjectures.KaulReinigerGraphPacking.LeafBipartite
import Conjectures.KaulReinigerGraphPacking.Degree

/-!
# Sharpness of the leaf bound for packing a forest (Kaul–Reiniger, Question 7)

Put `b = Δ(G)` and `ℓ*(H) = ∑ (d(z) - 2)₊` for a forest `H`. `leaf_bound_classification`
describes all pairs with `3 b + ℓ*(H) = n + 1` which do not pack, when `n` is odd or `b ≥ 2`.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ## A list along a path -/

/-- A subforest with all degrees at most two and one edge fewer than vertices is a path; list it
starting from any vertex of degree at most one. -/
lemma exists_path_list {H : SimpleGraph α} (hf : IsDegenerate H 1) (Q : Finset α) (a : α)
    (ha : a ∈ Q) (h1 : (Q.filter (H.Adj a)).card ≤ 1)
    (h2 : ∀ x ∈ Q, (Q.filter (H.Adj x)).card ≤ 2)
    (hs : ∑ x ∈ Q, (Q.filter (H.Adj x)).card + 2 = 2 * Q.card) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = Q ∧ l.head? = some a ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), H.Adj l[i] l[j] → j = i + 1 ∨ i = j + 1 := by
  induction hn : Q.card generalizing Q a with
  | zero => exact absurd (card_eq_zero.mp hn ▸ ha) (notMem_empty _)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | npos
    · obtain ⟨q, hq⟩ := card_eq_one.mp hn
      have : a = q := by rwa [hq, mem_singleton] at ha
      subst this
      refine ⟨[a], List.nodup_singleton _, by simp [hq], rfl, fun i j hi hj h => ?_⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hi hj
      subst hi hj
      exact absurd h H.irrefl
    set Q' := Q.erase a with hQ'
    have hQ'c : Q'.card = n := by rw [hQ', card_erase_of_mem ha, hn]; omega
    -- the sum of degrees after removing `a`
    have hsum : ∑ x ∈ Q', (Q'.filter (H.Adj x)).card + 2 * (Q.filter (H.Adj a)).card
        = ∑ x ∈ Q, (Q.filter (H.Adj x)).card := by
      have e1 : ∀ x, (Q.filter (H.Adj x)).card
          = (Q'.filter (H.Adj x)).card + (if H.Adj x a then 1 else 0) := by
        intro x
        rw [hQ', filter_erase]
        split_ifs with h
        · rw [card_erase_add_one (mem_filter.mpr ⟨ha, h⟩)]
        · rw [erase_eq_of_notMem (fun h' => h (mem_filter.mp h').2), add_zero]
      have e2 : ∑ x ∈ Q', (if H.Adj x a then 1 else 0) = (Q.filter (H.Adj a)).card := by
        rw [← card_filter]
        refine congrArg card (Finset.ext fun x => ?_)
        rw [mem_filter, mem_filter, hQ', mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2.symm⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2.symm⟩⟩
      rw [← sum_erase_add Q _ ha, ← hQ', sum_congr rfl (fun x (_ : x ∈ Q') => e1 x),
        sum_add_distrib, e2]
      omega
    have hQ'ne : Q'.Nonempty := card_pos.mp (by omega)
    have hforest := hf.forest_sum_le Q' hQ'ne
    have hdeg : (Q.filter (H.Adj a)).card = 1 := by omega
    obtain ⟨b, hb⟩ := card_eq_one.mp hdeg
    obtain ⟨hbQ, hab⟩ := mem_filter.mp (hb ▸ mem_singleton_self b)
    have hbQ' : b ∈ Q' := mem_erase.mpr ⟨hab.ne', hbQ⟩
    have hsub : ∀ x, Q'.filter (H.Adj x) ⊆ Q.filter (H.Adj x) := fun x =>
      filter_subset_filter _ (erase_subset _ _)
    have hb1 : (Q'.filter (H.Adj b)).card ≤ 1 := by
      have h3 := h2 b hbQ
      have h4 : Q'.filter (H.Adj b) ⊆ (Q.filter (H.Adj b)).erase a := fun x hx => by
        obtain ⟨hx, h⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨ne_of_mem_erase hx, mem_filter.mpr ⟨mem_of_mem_erase hx, h⟩⟩
      have h5 := card_le_card h4
      rw [card_erase_of_mem (mem_filter.mpr ⟨ha, hab.symm⟩)] at h5
      omega
    obtain ⟨l, hl, hlQ, hhd, hadj⟩ := ih Q' b hbQ' hb1
      (fun x hx => (card_le_card (hsub x)).trans (h2 x (mem_of_mem_erase hx)))
      (by omega) hQ'c
    have hal : a ∉ l := fun h => by
      rw [← List.mem_toFinset, hlQ] at h
      exact (mem_erase.mp h).1 rfl
    have h0 : ∀ i (hi : i < l.length), H.Adj a l[i] → i = 0 := by
      intro i hi h
      have hm : l[i] ∈ Q' := hlQ ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
      have : l[i] ∈ Q.filter (H.Adj a) := mem_filter.mpr ⟨mem_of_mem_erase hm, h⟩
      rw [hb, mem_singleton] at this
      have h0l : 0 < l.length := by omega
      have e0 : l[0] = b := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0l] at hhd
        exact Option.some.inj hhd
      exact hl.getElem_inj_iff.mp (this.trans e0.symm)
    refine ⟨a :: l, List.nodup_cons.mpr ⟨hal, hl⟩, ?_, rfl, fun i j hi hj h => ?_⟩
    · rw [List.toFinset_cons, hlQ, hQ', insert_erase ha]
    · rcases i with _ | i <;> rcases j with _ | j
      · exact absurd h H.irrefl
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
        have := h0 j (by simpa using hj) h
        omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
        have := h0 i (by simpa using hi) h.symm
        omega
      · simp only [List.getElem_cons_succ] at h
        have := hadj i j (by simpa using hi) (by simpa using hj) h
        omega

/-- The labels at positions `f i` of a duplicate-free list. -/
lemma card_positions (l : List α) (hl : l.Nodup) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f s) (h : ∀ i ∈ s, f i < l.length) (d : α) :
    (s.image fun i => l.getD (f i) d).card = s.card := by
  refine card_image_of_injOn fun i hi j hj e => hf hi hj ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h i hi),
    List.getElem?_eq_getElem (h j hj), Option.getD_some] at e
  exact hl.getElem_inj_iff.mp e

/-- Cut a path of order `3 b - 4` into the parts used by the final packing: `b - 2` vertices for
the first side, `b` for the second, with the other `b - 2` independent and left outside. -/
lemma path_split {H : SimpleGraph α} (l : List α) (hl : l.Nodup) {b : ℕ} (hb : 3 ≤ b)
    (hlen : l.length = 3 * b - 4)
    (hadj : ∀ i j (hi : i < l.length) (hj : j < l.length), H.Adj l[i] l[j] →
      j = i + 1 ∨ i = j + 1) (a : α) (ha : l.head? = some a) :
    ∃ A B : Finset α, A ⊆ l.toFinset ∧ B ⊆ l.toFinset ∧ Disjoint A B ∧ A.card = b - 2 ∧
      B.card = b ∧ a ∈ A ∧ (∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y) ∧
      ∀ x ∈ l.toFinset, x ∉ A → x ∉ B → ∀ y ∈ l.toFinset, y ∉ A → y ∉ B → ¬ H.Adj x y := by
  set A := (range (b - 2)).image fun i => l.getD (2 * i) a with hA
  set B := (range b).image fun i => l.getD (2 * b - 4 + i) a with hB
  have get : ∀ i (hi : i < l.length), l.getD i a = l[i] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have memA : ∀ x, x ∈ A ↔ ∃ i, i < b - 2 ∧ l.getD (2 * i) a = x := fun x => by
    simp [hA]
  have memB : ∀ x, x ∈ B ↔ ∃ i, i < b ∧ l.getD (2 * b - 4 + i) a = x := fun x => by
    simp [hB]
  have inj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j :=
    fun i j hi hj e => hl.getElem_inj_iff.mp e
  have h0 : 0 < l.length := by omega
  have e0 : l[0] = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at ha
    exact Option.some.inj ha
  refine ⟨A, B, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (memA x).mp hx
    rw [get _ (by omega)]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · obtain ⟨i, hi, rfl⟩ := (memB x).mp hx
    rw [get _ (by omega)]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := (memA x).mp hx
    obtain ⟨j, hj, e⟩ := (memB _).mp hy
    rw [get _ (by omega), get _ (by omega)] at e
    have := inj _ _ _ _ e
    omega
  · rw [hA, card_positions l hl _ (fun i => 2 * i) (fun i _ j _ (e : 2 * i = 2 * j) => by omega)
      (fun i hi => by have := mem_range.mp hi; omega), card_range]
  · rw [hB, card_positions l hl _ (fun i => 2 * b - 4 + i)
      (fun i _ j _ (e : 2 * b - 4 + i = 2 * b - 4 + j) => by omega)
      (fun i hi => by have := mem_range.mp hi; omega), card_range]
  · refine (memA a).mpr ⟨0, by omega, ?_⟩
    rw [Nat.mul_zero, get 0 h0, e0]
  · intro x hx y hy h
    obtain ⟨i, hi, rfl⟩ := (memA x).mp hx
    obtain ⟨j, hj, rfl⟩ := (memB y).mp hy
    rw [get _ (by omega), get _ (by omega)] at h
    have := hadj _ _ _ _ h
    omega
  · intro x hx xA xB y hy yA yB h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
    have odd : ∀ k (hk : k < l.length), l[k] ∉ A → l[k] ∉ B → k % 2 = 1 := by
      intro k hk kA kB
      by_contra hc
      by_cases h1 : k < 2 * b - 4
      · refine kA ((memA _).mpr ⟨k / 2, by omega, ?_⟩)
        rw [show 2 * (k / 2) = k by omega, get _ hk]
      · refine kB ((memB _).mpr ⟨k - (2 * b - 4), by omega, ?_⟩)
        rw [show 2 * b - 4 + (k - (2 * b - 4)) = k by omega, get _ hk]
    have oi := odd i hi xA xB
    have oj := odd j hj yA yB
    have := hadj _ _ _ _ h
    omega

/-! ## States of the chosen leaf -/

/-- Labels at neighbours of the position of `v`. -/
abbrev sideD (G : SimpleGraph β) (f : α ≃ β) (v : α) : Finset α := covT G f v

/-- Labels other than `v` at neighbours of the position of `u`. -/
abbrev sideS (G : SimpleGraph β) (f : α ≃ β) (u v : α) : Finset α := (covT G f u).erase v

/-- The standing assumptions: a forest at or below the bound, with a chosen leaf `u` whose
neighbour `v` has degree at least two, and no packing. -/
structure Setting (G : SimpleGraph β) (H : SimpleGraph α) (u v : α) : Prop where
  card : Fintype.card α = Fintype.card β
  forest : IsDegenerate H 1
  two : 2 ≤ G.maxDegree
  bound : 3 * G.maxDegree + leafExcess H ≤ Fintype.card α + 1
  adj : H.Adj u v
  leaf : H.degree u = 1
  parent : 2 ≤ H.degree v
  no : ¬ Packs G H

variable {G : SimpleGraph β} {H : SimpleGraph α} {u v : α} {f : α ≃ β}

lemma Setting.only (h : Setting G H u v) : ∀ y, H.Adj u y → y = v := by
  intro y hy
  have h1 := h.leaf
  rw [← card_neighborFinset_eq_degree] at h1
  exact card_le_one.mp h1.le y ((mem_neighborFinset _ _ _).mpr hy) v
    ((mem_neighborFinset _ _ _).mpr h.adj)

/-- Facts about one placement with `uv` as its only conflict. -/
structure Facts (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u v : α) : Prop where
  sole : Sole G H f u v
  Sc : (sideS G f u v).card + 1 = G.maxDegree
  Dc : (sideD G f v).card = G.maxDegree
  basic : G.maxDegree + ∑ s ∈ sideS G f u v, (2 - H.degree s)
      + ∑ z ∈ (insert v (sideS G f u v))ᶜ, (H.degree z - 2) + ∑ s ∈ sideS G f u v, H.degree s
      + H.degree v ≤ Fintype.card α + 1

lemma Sole.u_D (h : Sole G H f u v) : u ∈ sideD G f v := mem_covT.mpr h.conf.symm

lemma Sole.v_D (_ : Sole G H f u v) : v ∉ sideD G f v := fun h => G.irrefl (mem_covT.mp h)

lemma Sole.u_S (_ : Sole G H f u v) : u ∉ sideS G f u v := fun h =>
  G.irrefl (mem_covT.mp (mem_of_mem_erase h))

lemma v_S : v ∉ sideS G f u v := notMem_erase _ _

lemma mem_sideS {w : α} : w ∈ sideS G f u v ↔ w ≠ v ∧ G.Adj (f u) (f w) := by
  rw [mem_erase, mem_covT]

lemma Sole.D_nbr (h : Sole G H f u v) : ∀ x ∈ sideD G f v, H.Adj v x → x = u := by
  intro x hx hvx
  have := h.uniq v x hvx (mem_covT.mp hx)
  rw [Sym2.eq_iff] at this
  rcases this with ⟨e, _⟩ | ⟨_, e⟩
  · exact absurd (e ▸ h.adj) H.irrefl
  · exact e

/-- The positions not at a neighbour of `v` are covered from `S`. -/
lemma Sole.coverS (h : Sole G H f u v) (s : Setting G H u v) :
    ∀ w ∉ sideD G f v, w ≠ v → ¬ H.Adj v w → ∃ t ∈ sideS G f u v, H.Adj t w := by
  intro w hwD hwv hvw
  rcases h.cover s.no hwv with hw | hw
  · obtain ⟨a, ha, hG⟩ := mem_covB.mp hw
    rw [s.only a ha] at hG
    exact absurd (mem_covT.mpr hG.symm) hwD
  · obtain ⟨t, ht, htw⟩ := mem_covC.mp hw
    exact ⟨t, mem_sideS.mpr ⟨fun e => hvw (e ▸ htw), ht⟩, htw⟩

/-- The number of vertices left to be covered. -/
lemma Sole.card_W (h : Sole G H f u v) :
    (sideD G f v ∪ insert v (H.neighborFinset v))ᶜ.card + (sideD G f v).card + H.degree v
      = Fintype.card α := by
  have h1 : sideD G f v ∩ insert v (H.neighborFinset v) = {u} := by
    ext x
    rw [mem_inter, mem_insert, mem_singleton, mem_neighborFinset]
    constructor
    · rintro ⟨hx, rfl | hvx⟩
      · exact absurd hx h.v_D
      · exact h.D_nbr x hx hvx
    · rintro rfl
      exact ⟨h.u_D, Or.inr h.adj.symm⟩
  have h2 := card_union_add_card_inter (sideD G f v) (insert v (H.neighborFinset v))
  rw [h1, card_singleton, card_insert_of_notMem (by simp),
    card_neighborFinset_eq_degree] at h2
  have h3 := card_add_card_compl (sideD G f v ∪ insert v (H.neighborFinset v))
  omega

lemma Sole.counts (h : Sole G H f u v) (s : Setting G H u v) :
    (sideS G f u v).card + 1 = G.maxDegree ∧
      (sideD G f v).card ≤ G.maxDegree ∧
      G.maxDegree + ∑ t ∈ sideS G f u v, (2 - H.degree t)
        + ∑ z ∈ (insert v (sideS G f u v))ᶜ, (H.degree z - 2)
        + ∑ t ∈ sideS G f u v, H.degree t + H.degree v ≤ Fintype.card α + 1 ∧
      (sideD G f v ∪ insert v (H.neighborFinset v))ᶜ.card ≤ ∑ t ∈ sideS G f u v, H.degree t := by
  set S := sideS G f u v with hS
  set W := (sideD G f v ∪ insert v (H.neighborFinset v))ᶜ with hW
  have hGb : ∀ p, G.degree p ≤ G.maxDegree := G.degree_le_maxDegree
  have hDb : (sideD G f v).card ≤ G.maxDegree := (card_covT_le G f v).trans (hGb _)
  have hTc : S.card + 1 = (covT G f u).card :=
    card_erase_add_one (mem_covT.mpr h.conf)
  have hTb : (covT G f u).card ≤ G.maxDegree := (card_covT_le G f u).trans (hGb _)
  have hWS : W.card ≤ ∑ t ∈ S, H.degree t := by
    have h1 : W ⊆ S.biUnion fun t => H.neighborFinset t := fun w hw => by
      rw [hW, mem_compl, mem_union, not_or, mem_insert, not_or, mem_neighborFinset] at hw
      obtain ⟨t, ht, htw⟩ := h.coverS s w hw.1 hw.2.1 hw.2.2
      exact mem_biUnion.mpr ⟨t, ht, (mem_neighborFinset _ _ _).mpr htw⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun t _ => ?_))
    rw [card_neighborFinset_eq_degree]
  have hcW := h.card_W
  rw [← hW] at hcW
  have hsplit : leafExcess H = (H.degree v - 2) + ∑ t ∈ S, (H.degree t - 2)
      + ∑ z ∈ (insert v S)ᶜ, (H.degree z - 2) := by
    rw [leafExcess, ← sum_add_sum_compl (insert v S), sum_insert v_S]
  have htwo : ∑ t ∈ S, (H.degree t - 2) + 2 * S.card
      = ∑ t ∈ S, H.degree t + ∑ t ∈ S, (2 - H.degree t) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by omega
  have hb := s.bound
  have hv := s.parent
  have h2 := s.two
  refine ⟨by omega, hDb, by omega, hWS⟩

/-- Exchanging `u` and `v`, when no member of `S` is a neighbour of `v`. -/
lemma Sole.turn (h : Sole G H f u v) (s : Setting G H u v)
    (hrev : ∀ t ∈ sideS G f u v, ¬ H.Adj v t) :
    Sole G H ((Equiv.swap u v).trans f) u v ∧
      sideD G ((Equiv.swap u v).trans f) v = insert u (sideS G f u v) ∧
      sideS G ((Equiv.swap u v).trans f) u v = (sideD G f v).erase u := by
  have huv : u ≠ v := h.adj.ne
  have hv : v ∉ covC G H f u := by
    intro hv
    obtain ⟨t, ht, htv⟩ := mem_covC.mp hv
    exact hrev t (mem_sideS.mpr ⟨htv.ne, ht⟩) htv.symm
  have gu : (Equiv.swap u v).trans f u = f v := by simp
  have gv : (Equiv.swap u v).trans f v = f u := by simp
  have go : ∀ c, c ≠ u → c ≠ v → (Equiv.swap u v).trans f c = f c := fun c h1 h2 => by
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨h.reverse s.only hv, Finset.ext fun w => ?_, Finset.ext fun w => ?_⟩
  · rw [mem_covT, gv, mem_insert, mem_sideS]
    by_cases wu : w = u
    · subst wu
      rw [gu]
      exact iff_of_true h.conf (Or.inl rfl)
    by_cases wv : w = v
    · subst wv
      rw [gv]
      exact iff_of_false (G.irrefl) (by tauto)
    rw [go w wu wv]
    tauto
  · rw [mem_sideS, gu, mem_erase, mem_covT]
    by_cases wu : w = u
    · subst wu
      rw [gu]
      exact iff_of_false (fun h => G.irrefl h.2) (fun h => h.1 rfl)
    by_cases wv : w = v
    · subst wv
      exact iff_of_false (fun h => h.1 rfl) (fun h => G.irrefl h.2)
    rw [go w wu wv]
    tauto

/-- Every state satisfies the counting facts. -/
lemma Sole.facts (h : Sole G H f u v) (s : Setting G H u v) : Facts G H f u v := by
  obtain ⟨hSc, hDb, hbasic, hWS⟩ := h.counts s
  refine ⟨h, hSc, le_antisymm hDb ?_, hbasic⟩
  by_cases hrev : ∀ t ∈ sideS G f u v, ¬ H.Adj v t
  · obtain ⟨h', _, hS'⟩ := h.turn s hrev
    have h1 := (h'.counts s).1
    rw [hS', card_erase_add_one h.u_D] at h1
    omega
  · push Not at hrev
    obtain ⟨t, ht, hvt⟩ := hrev
    have h1 : insert v (sideD G f v ∪ insert v (H.neighborFinset v))ᶜ.val.toFinset
        ⊆ (sideS G f u v).biUnion fun t => H.neighborFinset t := by
      intro w hw
      rw [val_toFinset, mem_insert] at hw
      rcases hw with rfl | hw
      · exact mem_biUnion.mpr ⟨t, ht, (mem_neighborFinset _ _ _).mpr hvt.symm⟩
      rw [mem_compl, mem_union, not_or, mem_insert, not_or, mem_neighborFinset] at hw
      obtain ⟨t', ht', htw⟩ := h.coverS s w hw.1 hw.2.1 hw.2.2
      exact mem_biUnion.mpr ⟨t', ht', (mem_neighborFinset _ _ _).mpr htw⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    rw [val_toFinset, card_insert_of_notMem (by simp)] at h2
    simp only [card_neighborFinset_eq_degree] at h2
    have h3 := h.card_W
    omega

/-- Each wasted incidence costs one unit. -/
lemma Facts.excess (F : Facts G H f u v) (E : Finset (α × α))
    (hE : ∀ e ∈ E, e.1 ∈ sideS G f u v ∧ H.Adj e.1 e.2)
    (hcov : ∀ w ∉ sideD G f v, w ≠ v → ¬ H.Adj v w →
      ∃ t ∈ sideS G f u v, H.Adj t w ∧ (t, w) ∉ E) :
    E.card + ∑ t ∈ sideS G f u v, (2 - H.degree t)
      + ∑ z ∈ (insert v (sideS G f u v))ᶜ, (H.degree z - 2) ≤ 1 := by
  set S := sideS G f u v with hS
  set W := (sideD G f v ∪ insert v (H.neighborFinset v))ᶜ with hW
  set Fp := (S ×ˢ univ).filter (fun p => H.Adj p.1 p.2) with hFp
  have hFc : Fp.card = ∑ t ∈ S, H.degree t := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hEF : E ⊆ Fp := fun p hp =>
    mem_filter.mpr ⟨mem_product.mpr ⟨(hE p hp).1, mem_univ _⟩, (hE p hp).2⟩
  have hWF : W ⊆ (Fp \ E).image Prod.snd := by
    intro w hw
    rw [hW, mem_compl, mem_union, not_or, mem_insert, not_or, mem_neighborFinset] at hw
    obtain ⟨t, ht, htw, hn⟩ := hcov w hw.1 hw.2.1 hw.2.2
    exact mem_image.mpr ⟨(t, w), mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨ht, mem_univ _⟩, htw⟩, hn⟩, rfl⟩
  have h1 := (card_le_card hWF).trans card_image_le
  have h2 := card_sdiff_add_card_eq_card hEF
  have h3 := F.sole.card_W
  rw [← hW, F.Dc] at h3
  have h4 := F.basic
  rw [← hS] at h4
  omega

/-- The facts about a state in which some member `t` of `S` is a neighbour of `v`. -/
lemma Facts.fixed (F : Facts G H f u v) (s : Setting G H u v) {t : α} (ht : t ∈ sideS G f u v)
    (hvt : H.Adj v t) :
    (∀ a ∈ sideS G f u v, ∀ w, H.Adj a w → w = v ∨ (w ∉ sideD G f v ∧ ¬ H.Adj v w)) ∧
    (∀ a ∈ sideS G f u v, ∀ a' ∈ sideS G f u v, ∀ w, H.Adj a w → H.Adj a' w → a = a') ∧
    (∀ a ∈ sideS G f u v, 2 ≤ H.degree a) ∧
    (∀ z ∉ sideS G f u v, z ≠ v → H.degree z ≤ 2) ∧
    (∀ w, (w = v ∨ (w ∉ sideD G f v ∧ ¬ H.Adj v w)) → ∃ a ∈ sideS G f u v, H.Adj a w) := by
  have two : ∀ e e' : α × α, e ≠ e' → e.1 ∈ sideS G f u v → H.Adj e.1 e.2 →
      e'.1 ∈ sideS G f u v → H.Adj e'.1 e'.2 →
      (∀ w ∉ sideD G f v, w ≠ v → ¬ H.Adj v w →
        ∃ a ∈ sideS G f u v, H.Adj a w ∧ (a, w) ≠ e ∧ (a, w) ≠ e') → False := by
    intro e e' hne h1 h2 h3 h4 hc
    have := F.excess {e, e'} (fun x hx => by
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [⟨h1, h2⟩, ⟨h3, h4⟩]) (fun w hw hwv hvw => by
      obtain ⟨a, ha, haw, n1, n2⟩ := hc w hw hwv hvw
      exact ⟨a, ha, haw, by simp [n1, n2]⟩)
    rw [card_pair hne] at this
    omega
  have c := F.sole.coverS s
  have nb : ∀ a ∈ sideS G f u v, ∀ w, H.Adj a w →
      w = v ∨ (w ∉ sideD G f v ∧ ¬ H.Adj v w) := by
    intro a ha w haw
    by_contra hc
    rw [not_or, not_and_or, not_not, not_not] at hc
    obtain ⟨hwv, hw⟩ := hc
    refine two (t, v) (a, w) (fun e => hwv (Prod.ext_iff.mp e).2.symm) ht hvt.symm ha haw
      fun w' hw' hw'v hvw' => ?_
    obtain ⟨a', ha', haw'⟩ := c w' hw' hw'v hvw'
    refine ⟨a', ha', haw', fun e => hw'v (Prod.ext_iff.mp e).2, fun e => ?_⟩
    have := (Prod.ext_iff.mp e).2
    dsimp only at this
    rcases hw with hw | hw
    · exact hw' (this ▸ hw)
    · exact hvw' (this ▸ hw)
  have dj : ∀ a ∈ sideS G f u v, ∀ a' ∈ sideS G f u v, ∀ w, H.Adj a w → H.Adj a' w →
      a = a' := by
    intro a ha a' ha' w haw ha'w
    by_contra hne
    by_cases hwv : w = v
    · subst hwv
      refine two (a, w) (a', w) (fun e => hne (Prod.ext_iff.mp e).1) ha haw ha' ha'w
        fun w' hw' hw'v hvw' => ?_
      obtain ⟨b, hb, hbw⟩ := c w' hw' hw'v hvw'
      exact ⟨b, hb, hbw, fun e => hw'v (Prod.ext_iff.mp e).2,
        fun e => hw'v (Prod.ext_iff.mp e).2⟩
    refine two (t, v) (a, w) (fun e => hwv (Prod.ext_iff.mp e).2.symm) ht hvt.symm ha haw
      fun w' hw' hw'v hvw' => ?_
    by_cases e : w' = w
    · exact ⟨a', ha', e ▸ ha'w, fun h => hw'v (Prod.ext_iff.mp h).2,
        fun h => hne (Prod.ext_iff.mp h).1.symm⟩
    obtain ⟨b, hb, hbw⟩ := c w' hw' hw'v hvw'
    exact ⟨b, hb, hbw, fun h => hw'v (Prod.ext_iff.mp h).2,
      fun h => e (Prod.ext_iff.mp h).2⟩
  have one := F.excess {(t, v)} (fun x hx => by
    rw [mem_singleton] at hx
    subst hx
    exact ⟨ht, hvt.symm⟩) (fun w hw hwv hvw => by
    obtain ⟨b, hb, hbw⟩ := c w hw hwv hvw
    exact ⟨b, hb, hbw, by simp [hwv]⟩)
  rw [card_singleton] at one
  refine ⟨nb, dj, fun a ha => ?_, fun z hz hzv => ?_, fun w hw => ?_⟩
  · have := single_le_sum (f := fun a => 2 - H.degree a) (fun _ _ => Nat.zero_le _) ha
    omega
  · have := single_le_sum (f := fun a => H.degree a - 2) (fun _ _ => Nat.zero_le _)
      (mem_compl.mpr fun h => (mem_insert.mp h).elim hzv hz)
    omega
  · rcases hw with rfl | ⟨h1, h2⟩
    · exact ⟨t, ht, hvt.symm⟩
    by_cases hwv : w = v
    · exact ⟨t, ht, hwv ▸ hvt.symm⟩
    exact c w h1 hwv h2

/-- In states with `S` meeting the neighbourhood of `v` and the same `D`, `S` is the same. -/
lemma Facts.fixed_unique {f' : α ≃ β} (F : Facts G H f u v) (F' : Facts G H f' u v)
    (s : Setting G H u v) {t t' : α} (ht : t ∈ sideS G f u v) (hvt : H.Adj v t)
    (ht' : t' ∈ sideS G f' u v) (hvt' : H.Adj v t') (hD : sideD G f' v = sideD G f v) :
    sideS G f' u v = sideS G f u v := by
  obtain ⟨nb, dj, deg, _, cov⟩ := F.fixed s ht hvt
  obtain ⟨nb', dj', deg', _, cov'⟩ := F'.fixed s ht' hvt'
  refine s.forest.cover_unique deg' deg dj' dj fun w => ⟨?_, ?_⟩
  · rintro ⟨a, ha, haw⟩
    exact cov w (hD ▸ nb' a ha w haw)
  · rintro ⟨a, ha, haw⟩
    exact cov' w (hD.symm ▸ nb a ha w haw)

/-- Exchanging `u` with a position adjacent to that of `v`. -/
lemma Facts.exchange (F : Facts G H f u v) (s : Setting G H u v)
    (hPS : ∀ a ∈ sideS G f u v, ∀ p ∈ sideD G f v, p ≠ u → ¬ H.Adj a p) {y : α}
    (hy : y ∈ sideD G f v) :
    Facts G H ((Equiv.swap u y).trans f) u v ∧
      sideD G ((Equiv.swap u y).trans f) v = sideD G f v ∧
      ∀ w, w ∈ sideS G ((Equiv.swap u y).trans f) u v ↔
        w ≠ v ∧ G.Adj (f y) (f (Equiv.swap u y w)) := by
  have hyv : y ≠ v := fun e => F.sole.v_D (e ▸ hy)
  have huv : u ≠ v := F.sole.adj.ne
  have h' : Sole G H ((Equiv.swap u y).trans f) u v := by
    refine F.sole.move s.only hyv (mem_covT.mp hy).symm fun hyu hc => ?_
    obtain ⟨t, ht, hty⟩ := mem_covC.mp hc
    by_cases htv : t = v
    · exact hyu (F.sole.D_nbr y hy (htv ▸ hty))
    · exact hPS t (mem_sideS.mpr ⟨htv, ht⟩) y hy hyu hty
  refine ⟨h'.facts s, ?_, fun w => ?_⟩
  · ext w
    rw [covT_swap G f u y v v (Equiv.swap_apply_of_ne_of_ne huv.symm hyv.symm),
      swap_mem_iff (iff_of_true F.sole.u_D hy)]
  · rw [mem_sideS, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left]

/-! ## A reversible state -/

/-- What the two directions of a reversible state say about `H`: the set `A` covers all
vertices outside `B` and the closed neighbourhood of `v`. -/
structure Half (H : SimpleGraph α) (b : ℕ) (u v : α) (A B : Finset α) : Prop where
  vA : v ∉ A
  uA : u ∉ A
  indep : ∀ a ∈ A, ¬ H.Adj v a
  card : A.card + 1 = b
  cover : ∀ w, w ≠ v → ¬ H.Adj v w → w ∉ B → ∃ a ∈ A, H.Adj a w
  excess : ∀ E : Finset (α × α), (∀ e ∈ E, e.1 ∈ A ∧ H.Adj e.1 e.2) →
    (∀ w, w ≠ v → ¬ H.Adj v w → w ∉ B → ∃ a ∈ A, H.Adj a w ∧ (a, w) ∉ E) →
    E.card + ∑ a ∈ A, (2 - H.degree a) + ∑ z ∈ (insert v A)ᶜ, (H.degree z - 2) ≤ 1

lemma Facts.half (F : Facts G H f u v) (s : Setting G H u v)
    (hrev : ∀ t ∈ sideS G f u v, ¬ H.Adj v t) :
    Half H G.maxDegree u v (sideS G f u v) ((sideD G f v).erase u) := by
  have key : ∀ w, w ≠ v → ¬ H.Adj v w → w ∉ (sideD G f v).erase u → w ∉ sideD G f v :=
    fun w _ hvw hw h => hw (mem_erase.mpr ⟨fun e => hvw (e ▸ s.adj.symm), h⟩)
  exact ⟨v_S, F.sole.u_S, hrev, F.Sc,
    fun w hwv hvw hw => F.sole.coverS s w (key w hwv hvw hw) hwv hvw,
    fun E hE hc => F.excess E hE fun w hw hwv hvw =>
      hc w hwv hvw fun h => hw (mem_of_mem_erase h)⟩

/-- Two wasted incidences are impossible. -/
lemma Half.waste_two {b : ℕ} {A B : Finset α} (h : Half H b u v A B) {a a' : α} (ha : a ∈ A)
    (ha' : a' ∈ A) (haa : H.Adj a a') (haB : a ∈ B) (ha'B : a' ∈ B) : False := by
  have := h.excess {(a, a'), (a', a)} (fun e he => by
    rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    exacts [⟨ha, haa⟩, ⟨ha', haa.symm⟩]) (fun w hwv hvw hwB => by
    obtain ⟨c, hc, h'⟩ := h.cover w hwv hvw hwB
    refine ⟨c, hc, h', ?_⟩
    rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
    exacts [hwB ha'B, hwB haB])
  rw [card_pair fun e => haa.ne (Prod.ext_iff.mp e).1] at this
  omega

end

end KaulReinigerGraphPacking
