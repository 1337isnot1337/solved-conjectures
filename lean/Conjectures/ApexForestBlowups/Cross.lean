import Conjectures.ApexForestBlowups.Paths
import Mathlib.Combinatorics.Pigeonhole

/-!
# Paths that cross many connected sets

`exists_preGrid_or_linkage`: let `P i` be disjoint connected sets and let `S` and `T` be linked by `k`
disjoint paths. Then these paths can be chosen so that only few of the sets `P i` meet `q` or more of them,
or there are `r` of the sets and `q` disjoint paths such that every path visits the sets one after the
other (`PreGrid`).

The proof takes a minimal subgraph that contains the edges inside the sets `P i` and links `S` and `T`.
Every other edge `e` of a path in this graph has a set `X` of fewer than `k` vertices such that `e` and `X`
separate `S` from `T` (`exists_side`). A set `P i` that avoids `X` lies on one side.
-/

namespace ApexForestBlowups

open Finset Relation
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

/-- There are `r` disjoint connected sets `R s` and `q` disjoint paths. The path `j` is cut into the
consecutive segments `z 0 j, …, z (r-1) j`, the segment `z s j` meets `R s`, and it is disjoint from the
other sets `R s'`. -/
structure PreGrid {V : Type u} (G : SimpleGraph V) (r q : ℕ) (R : Fin r → Set V)
    (z : Fin r → Fin q → Set V) : Prop where
  row : ∀ s, Conn G (R s)
  row_disj : ∀ s s', s ≠ s' → Disjoint (R s) (R s')
  seg : ∀ s j, Conn G (z s j)
  seg_disj : ∀ s j s' j', (s, j) ≠ (s', j') → Disjoint (z s j) (z s' j')
  meet : ∀ s j, ∃ v ∈ z s j, v ∈ R s
  avoid : ∀ s j s', s ≠ s' → Disjoint (z s j) (R s')
  next : ∀ (s s' : Fin r) j, (s : ℕ) + 1 = s' → ∃ a ∈ z s j, ∃ b ∈ z s' j, G.Adj a b

variable {V : Type u} {G H : SimpleGraph V} {S T : Set V} {k : ℕ} {p : Fin k → List V}

/-- If `e` is an edge of one of `k` disjoint paths and `S` and `T` are not linked by `k` paths without
`e`, then there is a set `X` of fewer than `k` vertices such that the set `D` of the vertices that can be
reached from `S` without `e` and `X` contains an initial part of every path. -/
lemma exists_side (hp : Linkage H S T p) (j₀ : Fin k) {m : ℕ} (hm : m + 1 < (p j₀).length)
    (he : ¬ Linked (H.deleteEdges {s((p j₀)[m], (p j₀)[m + 1])}) S T k) :
    ∃ (X : Finset V) (D : Set V), X.card < k ∧ (∀ v ∈ D, v ∉ X) ∧
      (∀ a ∈ D, ∀ b, b ∉ X → H.Adj a b → s(a, b) ≠ s((p j₀)[m], (p j₀)[m + 1]) → b ∈ D) ∧
      (∀ j, ∃ c, ∀ n (hn : n < (p j).length), (p j)[n] ∈ D ↔ n < c) ∧
      ∀ n (hn : n < (p j₀).length), (p j₀)[n] ∈ D ↔ n ≤ m := by
  set E := H.deleteEdges {s((p j₀)[m], (p j₀)[m + 1])} with hE
  have hEadj : ∀ {a b}, H.Adj a b → s(a, b) ≠ s((p j₀)[m], (p j₀)[m + 1]) → E.Adj a b := fun h h' => by
    rw [hE, SimpleGraph.deleteEdges_adj]
    exact ⟨h, h'⟩
  -- the other edges of the paths remain
  have hadj : ∀ j n (hn : n + 1 < (p j).length), (j = j₀ → n ≠ m) → E.Adj (p j)[n] (p j)[n + 1] := by
    intro j n hn hj
    refine hEadj (hp.adj j n hn) fun h => ?_
    have h1 : j = j₀ := by
      refine hp.disj j j₀ (p j)[n] (List.getElem_mem _) ?_
      rcases Sym2.eq_iff.1 h with h | h <;> rw [h.1] <;> exact List.getElem_mem _
    subst h1
    rcases Sym2.eq_iff.1 h with h | h
    · exact hj rfl ((hp.nodup j).getElem_inj_iff.1 h.1)
    · have h2 := (hp.nodup j).getElem_inj_iff.1 h.1
      have h3 := (hp.nodup j).getElem_inj_iff.1 h.2
      omega
  unfold Linked at he
  push Not at he
  obtain ⟨X, hXk, hX⟩ := he
  -- every other path meets `X`
  have hmeet : ∀ j, j ≠ j₀ → ∃ v ∈ p j, v ∈ X := by
    intro j hj
    by_contra! hc
    refine hX _ (hp.getElem_zero j) (hc _ (List.getElem_mem _)) _ (hp.getElem_last j) ?_
    exact reach_getElem (Nat.zero_le _) _ (fun n hn _ _ => hadj j n hn fun h => absurd h hj)
      fun n hn _ _ => hc _ (List.getElem_mem _)
  have : Nonempty V := ⟨(p j₀)[m]⟩
  choose! f hfp hfX using hmeet
  have himg : (univ.erase j₀).image f = X := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
      exact hfX j (ne_of_mem_erase hj)
    · rw [card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      · omega
      · intro i hi j hj hij
        have hi := ne_of_mem_erase (mem_coe.1 hi)
        have hj := ne_of_mem_erase (mem_coe.1 hj)
        exact hp.disj i j (f i) (hfp i hi) (by rw [show f i = f j from hij]; exact hfp j hj)
  have huniq : ∀ j, ∀ v ∈ p j, v ∈ X → j ≠ j₀ ∧ v = f j := by
    intro j v hv hvX
    rw [← himg] at hvX
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hvX
    have hi := ne_of_mem_erase hi
    obtain rfl := hp.disj i j _ (hfp i hi) hv
    exact ⟨hi, rfl⟩
  let D : Set V := {v | ∃ s ∈ S, s ∉ X ∧ Reach E {v | v ∉ X} s v}
  have hDX : ∀ v ∈ D, v ∉ X := by
    rintro v ⟨s, -, hsX, h⟩
    exact Reach.mem h hsX
  have hD0 : ∀ j n (hn : n < (p j).length), (∀ i (hi : i < (p j).length), i ≤ n → (p j)[i] ∉ X) →
      (j = j₀ → n ≤ m) → (p j)[n] ∈ D := by
    intro j n hn h1 h2
    refine ⟨_, hp.getElem_zero j, h1 0 (hp.pos j) (Nat.zero_le _), ?_⟩
    exact reach_getElem (Nat.zero_le _) hn (fun i hi _ hin => hadj j i hi fun h => by
      have := h2 h; omega) fun i hi _ hin => h1 i hi hin
  have hD1 : ∀ j n (hn : n < (p j).length), (∀ i (hi : i < (p j).length), n < i → (p j)[i] ∉ X) →
      (j = j₀ → m < n) → (p j)[n] ∉ D := by
    rintro j n hn h1 h2 ⟨s, hs, hsX, h⟩
    refine hX s hs hsX _ (hp.getElem_last j) (h.trans ?_)
    exact reach_getElem (by omega) _ (fun i hi hin _ => hadj j i hi fun h => by
      have := h2 h; omega) fun i hi hin _ => h1 i hi hin
  have hD2 : ∀ n (hn : n < (p j₀).length), (p j₀)[n] ∈ D ↔ n ≤ m := by
    intro n hn
    have h1 : ∀ i (hi : i < (p j₀).length), (p j₀)[i] ∉ X := fun i hi h =>
      (huniq j₀ _ (List.getElem_mem _) h).1 rfl
    refine ⟨fun h => ?_, fun h => hD0 j₀ n hn (fun i hi _ => h1 i hi) fun _ => h⟩
    by_contra hlt
    exact hD1 j₀ n hn (fun i hi _ => h1 i hi) (fun _ => by omega) h
  refine ⟨X, D, hXk, hDX, ?_, fun j => ?_, hD2⟩
  · rintro a ⟨s, hs, hsX, h⟩ b hb hab hne
    exact ⟨s, hs, hsX, h.tail ⟨hEadj hab hne, hb⟩⟩
  · by_cases hj : j = j₀
    · subst hj
      exact ⟨m + 1, fun n hn => (hD2 n hn).trans Nat.lt_succ_iff.symm⟩
    obtain ⟨c, hc, hcf⟩ := List.getElem_of_mem (hfp j hj)
    have h1 : ∀ i (hi : i < (p j).length), i ≠ c → (p j)[i] ∉ X := fun i hi hic h =>
      hic ((hp.nodup j).getElem_inj_iff.1 ((huniq j _ (List.getElem_mem _) h).2.trans hcf.symm))
    refine ⟨c, fun n hn => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hlt
      rcases (not_lt.1 hlt).eq_or_lt with rfl | hlt
      · exact hDX _ h (hcf ▸ hfX j hj)
      · exact hD1 j n hn (fun i hi _ => h1 i hi (by omega)) (fun h => absurd h hj) h
    · exact hD0 j n hn (fun i hi _ => h1 i hi (by omega)) fun h => absurd h hj

/-- The step from one minimal linkage to a `PreGrid`: many sets `P i`, those with `i ∈ I`, meet the same
`q ≥ 1` paths. -/
lemma exists_preGrid {ι : Type*} {P : ι → Set V} (I : Finset ι) (hPc : ∀ i, Conn G (P i)) (hHG : H ≤ G)
    (hPd : ∀ i j v, v ∈ P i → v ∈ P j → i = j)
    (hPH : ∀ i, ∀ a ∈ P i, ∀ b ∈ P i, G.Adj a b → H.Adj a b) (hp : Linkage H S T p)
    (hmin : ∀ a b, H.Adj a b → (∀ i, a ∈ P i → b ∉ P i) → ¬ Linked (H.deleteEdges {s(a, b)}) S T k)
    {r q : ℕ} (hq : 1 ≤ q) (J : Fin q ↪ Fin k) (hJ : ∀ i ∈ I, ∀ j, ∃ v ∈ p (J j), v ∈ P i)
    (hcard : r * ((r + 1) * k + 1) ≤ I.card) :
    ∃ (R : Fin r → Set V) (z : Fin r → Fin q → Set V), PreGrid G r q R z := by
  obtain ⟨w, hw⟩ : ∃ w, w = (r + 1) * k + 1 := ⟨_, rfl⟩
  rw [← hw] at hcard
  have hw0 : 0 < w := by omega
  let j₀ : Fin k := J ⟨0, hq⟩
  -- the first vertex of the path `j₀` in `P i`
  have hfirst : ∀ i : I, ∃ n, ∃ hn : n < (p j₀).length, (p j₀)[n] ∈ P i := fun i => by
    obtain ⟨v, hv, hvP⟩ := hJ i i.2 ⟨0, hq⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
    exact ⟨n, hn, hvP⟩
  choose a ha haP using hfirst
  have hainj : Function.Injective a := fun i j hij => by
    refine Subtype.ext (hPd i j _ (haP i) ?_)
    have := haP j
    simp only [← hij] at this
    exact this
  obtain ⟨B, hBa, hB⟩ := exists_subset_card_eq (s := (univ : Finset I).image a) (n := r * w) (by
    rwa [card_image_of_injective _ hainj, card_univ, Fintype.card_coe])
  let b : Fin (r * w) ↪o ℕ := B.orderEmbOfFin hB
  have hbI : ∀ n, ∃ i, a i = b n := fun n => by
    obtain ⟨i, -, hi⟩ := mem_image.1 (hBa (B.orderEmbOfFin_mem hB n))
    exact ⟨i, hi⟩
  choose i' hi using hbI
  obtain ⟨i, hi'⟩ : ∃ i : Fin (r * w) → ι, ∀ n, i n = i' n := ⟨_, fun _ => rfl⟩
  have hiinj : Function.Injective i := fun n n' h => b.injective (by
    rw [hi', hi'] at h
    rw [← hi, ← hi, Subtype.ext h])
  have hiJ : ∀ n j, ∃ v ∈ p (J j), v ∈ P (i n) := fun n => by
    rw [hi']; exact hJ _ (i' n).2
  have hbP : ∀ n, ∃ hn : b n < (p j₀).length, (p j₀)[b n] ∈ P (i n) := fun n => by
    have h1 := ha (i' n)
    have h2 := haP (i' n)
    simp only [hi, ← hi'] at h1 h2
    exact ⟨h1, h2⟩
  -- between two of these vertices there is an edge that lies in no set `P i`
  have hedge : ∀ n n', n < n' → ∃ m, b n ≤ m ∧ m < b n' ∧ ∃ hm : m + 1 < (p j₀).length,
      ∀ i, (p j₀)[m] ∈ P i → (p j₀)[m + 1] ∉ P i := by
    intro n n' hnn
    have hlt : b n < b n' := b.strictMono hnn
    obtain ⟨h1, h2⟩ := hbP n
    obtain ⟨h3, h4⟩ := hbP n'
    by_contra! hc
    have : ∀ m, b n ≤ m → m ≤ b n' → ∃ hm : m < (p j₀).length, (p j₀)[m] ∈ P (i n) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => ⟨h1, h2⟩
      | succ m hm ih =>
        intro hm'
        obtain ⟨h5, h6⟩ := ih (by omega)
        obtain ⟨i', h7, h8⟩ := hc m hm hm' (by omega)
        exact ⟨by omega, hPd _ _ _ h6 h7 ▸ h8⟩
    obtain ⟨h5, h6⟩ := this _ hlt.le le_rfl
    exact hnn.ne (hiinj (hPd _ _ _ h6 h4))
  -- the cuts
  have hcut : ∀ s, ∃ (X : Finset V) (D : Set V), X.card ≤ k ∧ (∀ v ∈ D, v ∉ X) ∧
      (∀ i, ∀ a ∈ P i, ∀ b ∈ P i, b ∉ X → G.Adj a b → a ∈ D → b ∈ D) ∧
      (∀ j, ∃ c, ∀ n (hn : n < (p j).length), (p j)[n] ∈ D ↔ n < c) ∧
      (∀ n : Fin (r * w), (p j₀)[b n]'(hbP n).1 ∈ D ↔ (n : ℕ) < s * w) := by
    intro s
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact ⟨∅, ∅, by simp, by simp, by simp, fun j => ⟨0, by simp⟩, by simp⟩
    rcases le_or_gt r s with hrs | hrs
    · refine ⟨∅, Set.univ, by simp, by simp, by simp, fun j => ⟨(p j).length, by simp⟩, fun n => ?_⟩
      have := n.2.trans_le (Nat.mul_le_mul_right w hrs)
      simp [this]
    have h1 : w ≤ s * w := Nat.le_mul_of_pos_left w hs
    have h2 : (s + 1) * w ≤ r * w := Nat.mul_le_mul_right w hrs
    rw [add_mul, one_mul] at h2
    obtain ⟨m, hm1, hm2, hm, hmP⟩ := hedge ⟨s * w - 1, by omega⟩ ⟨s * w, by omega⟩ (by
      rw [Fin.lt_def]; exact Nat.sub_lt (by omega) one_pos)
    obtain ⟨X, D, hX, hDX, hD, hc, hD₀⟩ := exists_side hp j₀ hm (hmin _ _ (hp.adj j₀ m hm) hmP)
    refine ⟨X, D, hX.le, hDX, fun i x hx y hy hyX hxy hxD => ?_, hc, fun n => ?_⟩
    · refine hD x hxD y hyX (hPH i x hx y hy hxy) fun h => ?_
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hmP i hx hy, hmP i hy hx]
    · rw [hD₀]
      constructor
      · intro h
        by_contra hlt
        have : b ⟨s * w, by omega⟩ ≤ b n := b.monotone (Fin.le_def.2 (not_lt.1 hlt))
        omega
      · intro h
        have : b n ≤ b ⟨s * w - 1, by omega⟩ := b.monotone (Fin.le_def.2 (Nat.le_sub_one_of_lt h))
        omega
  choose X D hX hDX hDP hc hDb using hcut
  choose c hc using hc
  -- a set in every group that avoids the cuts
  have hrow : ∀ s : Fin r, ∃ n : Fin (r * w), s * w ≤ n ∧ (n : ℕ) < (s + 1) * w ∧
      ∀ s' : Fin (r + 1), ∀ v ∈ P (i n), v ∉ X s' := by
    intro s
    by_contra! hcon
    have h2 : (s + 1) * w ≤ r * w := Nat.mul_le_mul_right w s.2
    have h3 : (s + 1) * w = s * w + w := by ring
    have h1 : ∀ x : Fin w, ∃ s' : Fin (r + 1), ∃ v ∈ P (i ⟨s * w + x, by omega⟩), v ∈ X s' :=
      fun x => hcon ⟨s * w + x, by omega⟩ (Nat.le_add_right _ _) (by dsimp only; omega)
    choose s' v hv hvX using h1
    have h4 := card_le_card_of_injOn (s := univ) (t := univ.biUnion fun s' : Fin (r + 1) => X s') v
      (fun x _ => mem_biUnion.2 ⟨s' x, mem_univ _, hvX x⟩) fun x _ y _ hxy => by
        have h5 := hiinj (hPd _ _ _ (hv x) (by rw [show v x = v y from hxy]; exact hv y))
        have h6 := congrArg Fin.val h5
        exact Fin.ext (by simpa using h6)
    have h5 : (univ.biUnion fun s' : Fin (r + 1) => X s').card ≤ (r + 1) * k := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul univ (fun s' : Fin (r + 1) => (X s').card) k
        fun s' _ => hX s').trans ?_)
      simp
    rw [card_univ, Fintype.card_fin] at h4
    omega
  choose n hn1 hn2 hnX using hrow
  have hside : ∀ (s : Fin r) (s' : ℕ), s' ≤ r → ∀ v ∈ P (i (n s)), (v ∈ D s' ↔ (s : ℕ) < s') := by
    intro s s' hs' v hv
    have hXs : ∀ v ∈ P (i (n s)), v ∉ X s' := hnX s ⟨s', by omega⟩
    have h1 : (p j₀)[b (n s)]'(hbP _).1 ∈ D s' ↔ (s : ℕ) < s' := by
      rw [hDb]
      constructor
      · intro h
        exact lt_of_mul_lt_mul_right ((hn1 s).trans_lt h) (Nat.zero_le _)
      · exact fun h => (hn2 s).trans_le (Nat.mul_le_mul_right w h)
    rw [← h1]
    have h2 : ∀ x ∈ P (i (n s)), ∀ y ∈ P (i (n s)), x ∈ D s' → y ∈ D s' := fun x hx y hy hxD =>
      subset_of_no_cut (hPc (i (n s))) ⟨x, hx, hxD⟩ (fun a ha haD b hb hab =>
        hDP s' _ a ha b hb (hXs b hb) hab haD) hy
    exact ⟨h2 v hv _ (hbP _).2, h2 _ (hbP _).2 v hv⟩
  have hninj : ∀ s s', n s = n s' → s = s' := by
    intro s s' h
    have h1 := (hn1 s).trans_lt (h ▸ hn2 s')
    have h2 := (hn1 s').trans_lt (h ▸ hn2 s)
    have h3 := lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
    have h4 := lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
    exact Fin.ext (by omega)
  -- the vertex of a path in a row
  have hx : ∀ (s : Fin r) j, ∃ m, ∃ hm : m < (p (J j)).length, (p (J j))[m] ∈ P (i (n s)) ∧
      c s (J j) ≤ m ∧ m < c (s + 1) (J j) := by
    intro s j
    obtain ⟨v, hv, hvP⟩ := hiJ (n s) j
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
    refine ⟨m, hm, hvP, ?_, ?_⟩
    · have := (hc s (J j) m hm).not.1 (by rw [hside s s s.2.le _ hvP]; exact lt_irrefl _)
      omega
    · exact (hc _ (J j) m hm).1 ((hside s (s + 1) s.2 _ hvP).2 (Nat.lt_succ_self _))
  have hcmono : ∀ j s s', s ≤ s' → s' ≤ r → c s (J j) ≤ c s' (J j) := by
    intro j s s' hs hs'
    induction s', hs using Nat.le_induction with
    | base => exact le_rfl
    | succ s' hs ih =>
      obtain ⟨m, -, -, h1, h2⟩ := hx ⟨s', hs'⟩ j
      exact (ih (by omega)).trans (h1.trans h2.le)
  refine ⟨fun s => P (i (n s)), fun s j => {v | ∃ m, ∃ hm : m < (p (J j)).length,
    (p (J j))[m] = v ∧ c s (J j) ≤ m ∧ m < c (s + 1) (J j)}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s => hPc _
  · exact fun s s' hs => Set.disjoint_left.2 fun v h1 h2 => hs (hninj _ _ (hiinj (hPd _ _ _ h1 h2)))
  · intro s j
    obtain ⟨m, hm, -, h1, h2⟩ := hx s j
    have key : ∀ a b (ha : a < (p (J j)).length) (hb : b < (p (J j)).length), a ≤ b →
        c s (J j) ≤ a → b < c (s + 1) (J j) → Reach G {v | ∃ m, ∃ hm : m < (p (J j)).length,
          (p (J j))[m] = v ∧ c s (J j) ≤ m ∧ m < c (s + 1) (J j)} (p (J j))[a] (p (J j))[b] :=
      fun a b ha hb hab h1 h2 => reach_getElem hab hb (fun m hm _ _ => hHG (hp.adj _ m hm))
        fun m hm h3 h4 => ⟨m, hm, rfl, by omega, by omega⟩
    refine conn_iff.2 ⟨⟨_, m, hm, rfl, h1, h2⟩, ?_⟩
    rintro _ ⟨a, ha, rfl, ha1, ha2⟩ _ ⟨b, hb, rfl, hb1, hb2⟩
    rcases le_total a b with hab | hab
    · exact key a b ha hb hab ha1 hb2
    · exact (key b a hb ha hab hb1 ha2).symm ⟨b, hb, rfl, hb1, hb2⟩
  · intro s j s' j' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl, ha1, ha2⟩ ⟨b, hb, hab, hb1, hb2⟩
    have h1 : j = j' := J.injective (hp.disj _ _ _ (List.getElem_mem ha)
      (by rw [← hab]; exact List.getElem_mem hb))
    subst h1
    obtain rfl := (hp.nodup _).getElem_inj_iff.1 hab
    refine hne (Prod.ext (Fin.ext ?_) rfl)
    dsimp only
    rcases lt_trichotomy (s : ℕ) s' with h | h | h
    · have := hcmono j (s + 1) s' h s'.2.le
      omega
    · exact h
    · have := hcmono j (s' + 1) s h s.2.le
      omega
  · intro s j
    obtain ⟨m, hm, h0, h1, h2⟩ := hx s j
    exact ⟨_, ⟨m, hm, rfl, h1, h2⟩, h0⟩
  · intro s j s' hs
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl, ha1, ha2⟩ hP
    have h1 := (hside s' (s + 1) s.2 _ hP).1 ((hc _ _ a ha).2 ha2)
    have h2 := (hside s' s s.2.le _ hP).not.1 (by rw [hc]; omega)
    exact hs (Fin.ext (by omega))
  · intro s s' j hs
    obtain ⟨m, hm, -, h1, h2⟩ := hx s j
    obtain ⟨m', hm', -, h1', h2'⟩ := hx s' j
    have h3 : c s' (J j) = c (s + 1) (J j) := by rw [hs]
    refine ⟨_, ⟨c (s + 1) (J j) - 1, by omega, rfl, by omega, by omega⟩, _,
      ⟨c (s + 1) (J j) - 1 + 1, by omega, rfl, by omega, by omega⟩, hHG (hp.adj _ _ _)⟩

/-- **Paths that cross many connected sets.** Let `P i` be disjoint connected sets, and let `S` and `T` be
linked by `k` disjoint paths. If `G` has no `PreGrid` with `r` rows and `q` columns, then there are `k`
disjoint paths from `S` to `T` such that fewer than `r * ((r + 1) * k + 1) * 2 ^ k` of the sets `P i` meet
`q` or more of the paths. -/
theorem exists_preGrid_or_linkage [Fintype V] {ι : Type*} [Fintype ι] {P : ι → Set V}
    (hPc : ∀ i, Conn G (P i)) (hPd : ∀ i j v, v ∈ P i → v ∈ P j → i = j) (hk : Linked G S T k)
    (r : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (∃ (R : Fin r → Set V) (z : Fin r → Fin q → Set V), PreGrid G r q R z) ∨
    ∃ p : Fin k → List V, Linkage G S T p ∧
      (univ.filter fun i => q ≤ (univ.filter fun j => ∃ v ∈ p j, v ∈ P i).card).card <
        r * ((r + 1) * k + 1) * 2 ^ k + 1 := by
  obtain ⟨H, hH, hmin⟩ := (Set.toFinite {H : SimpleGraph V | H ≤ G ∧ Linked H S T k ∧
    ∀ i, ∀ a ∈ P i, ∀ b ∈ P i, G.Adj a b → H.Adj a b}).exists_minimal ⟨G, le_rfl, hk, fun _ _ _ _ _ h => h⟩
  obtain ⟨hHG, hHk, hHP⟩ := hH
  obtain ⟨p, hp⟩ := hHk.exists_linkage
  refine or_iff_not_imp_right.2 fun hno => ?_
  push Not at hno
  have hno := hno p (hp.mono hHG)
  have hsub : ∀ i, ∃ F : Finset (Fin k), q ≤ (univ.filter fun j => ∃ v ∈ p j, v ∈ P i).card →
      F.card = q ∧ ∀ j ∈ F, ∃ v ∈ p j, v ∈ P i := fun i => by
    by_cases h : q ≤ (univ.filter fun j => ∃ v ∈ p j, v ∈ P i).card
    · obtain ⟨F, hF, hFq⟩ := exists_subset_card_eq h
      exact ⟨F, fun _ => ⟨hFq, fun j hj => (mem_filter.1 (hF hj)).2⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose F hF using hsub
  obtain ⟨F₀, -, hF₀⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ.filter fun i => q ≤ (univ.filter fun j => ∃ v ∈ p j, v ∈ P i).card)
    (t := (univ : Finset (Finset (Fin k)))) (f := F) (n := r * ((r + 1) * k + 1))
    (fun _ _ => mem_univ _) (by
      rw [card_univ, Fintype.card_finset, Fintype.card_fin, mul_comm]; omega)
  obtain ⟨I, hI⟩ : ∃ I, I = (univ.filter fun i => q ≤ (univ.filter fun j =>
    ∃ v ∈ p j, v ∈ P i).card).filter fun i => F i = F₀ := ⟨_, rfl⟩
  rw [← hI] at hF₀
  have hIF : ∀ i ∈ I, F₀.card = q ∧ ∀ j ∈ F₀, ∃ v ∈ p j, v ∈ P i := fun i hi => by
    rw [hI, mem_filter, mem_filter] at hi
    exact hi.2 ▸ hF i hi.1.2
  obtain ⟨i₀, hi₀⟩ := card_pos.1 ((Nat.zero_le _).trans_lt hF₀)
  exact exists_preGrid I hPc hHG hPd hHP hp
    (fun a b hab hP hL => absurd (hmin (y := H.deleteEdges {s(a, b)})
      ⟨(H.deleteEdges_le _).trans hHG, hL, fun i x hx y hy hxy => by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hHP i x hx y hy hxy, fun h => ?_⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hP i hx hy, hP i hy hx]⟩ (H.deleteEdges_le _) hab)
      (by rw [SimpleGraph.deleteEdges_adj]; simp)) hq
    (F₀.orderEmbOfFin (hIF i₀ hi₀).1).toEmbedding
    (fun i hi j => (hIF i hi).2 _ (F₀.orderEmbOfFin_mem (hIF i₀ hi₀).1 j)) hF₀.le

end ApexForestBlowups
