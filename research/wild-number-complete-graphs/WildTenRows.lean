import WildTenRow
import WildTenMarked

/-!
# Relative permutations of empty rows

On the seven ordinary columns, a tripled colour pairs six vertices.
Pair its remaining column with the dummy. This gives seven disjoint
perfect matchings on the completed set of eight columns.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C) {O : Finset V}

/-- Extend each tripled matching, pairing its unmatched vertex with none. -/
private theorem ten_matching (size : O.card = 7) (c : C) :
    ∃ M : Option ↥O → Option ↥O, (F.ends O c).card = 6 →
      Function.Involutive M ∧ (∀ x, M x ≠ x) ∧
      ∀ x y : ↥O, M (some x) = some y ↔ F.mate c x.val = y.val := by
  by_cases six : (F.ends O c).card = 6
  · have one : (O \ F.ends O c).card = 1 := by
      rw [card_sdiff_of_subset (show F.ends O c ⊆ O from filter_subset _ _), size, six]
    obtain ⟨u, eq⟩ := card_eq_one.mp one
    have hu := mem_sdiff.mp (show u ∈ O \ F.ends O c by rw [eq]; simp)
    let a : ↥O := ⟨u, hu.1⟩
    have miss : F.mate c a.val ∉ O := fun h => hu.2 (mem_filter.mpr ⟨hu.1, h⟩)
    let M : Option ↥O → Option ↥O
      | none => some a
      | some x => if h : F.mate c x.val ∈ O then some ⟨F.mate c x.val, h⟩ else none
    have corr (x y : ↥O) : M (some x) = some y ↔ F.mate c x.val = y.val := by
      by_cases inside : F.mate c x.val ∈ O
      · simp only [M, dite_eq_left inside, Option.some_inj, Subtype.ext_iff]
      simp [M, inside, show F.mate c x.val ≠ y.val from fun h => inside (h.symm ▸ y.property)]
    refine ⟨M, fun _ => ⟨?_, ?_, corr⟩⟩
    · rintro (_ | x)
      · change M (some a) = none
        simp [M, miss]
      by_cases h : F.mate c x.val ∈ O
      · let y : ↥O := ⟨F.mate c x.val, h⟩
        rw [(corr x y).mpr rfl]
        exact (corr y x).mpr (F.invol _ _)
      have hx : x.val ∈ O \ F.ends O c :=
        mem_sdiff.mpr ⟨x.property, fun bad => h (mem_filter.mp bad).2⟩
      rw [eq, mem_singleton] at hx
      have same : x = a := Subtype.ext hx
      rw [same]
      simp [M, miss]
    rintro (_ | x)
    · exact Option.some_ne_none _
    exact fun h => F.ne _ _ ((corr x x).mp h)
  exact ⟨id, fun h => (six h).elim⟩

variable [Fintype C]

/-- Each ordinary column meets six distinct tripled colours, so two
different tripled colours cannot both omit it. -/
private theorem ten_omission (size : O.card = 7) (full : F.TenFull O) {c d : C}
    (hc : (F.ends O c).card = 6) (hd : (F.ends O d).card = 6) (ne : c ≠ d)
    (x : ↥O) (out : F.mate c x.val ∉ O) (out' : F.mate d x.val ∉ O) : False := by
  classical
  have sub : ({c,d} : Finset C) ⊆ F.triples O :=
    insert_subset (mem_filter.mpr ⟨mem_univ _, hc⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hd⟩))
  have low : (O.erase x.val).card ≤ (F.triples O \ {c,d}).card := by
    apply card_le_card_of_injOn (F.colour x.val)
    · intro y hy
      obtain ⟨diff, inside⟩ := mem_erase.mp hy
      have edge := (F.edge (F.colour x.val y) x.val y diff.symm).mp rfl
      have pos : 0 < (F.ends O (F.colour x.val y)).card :=
        card_pos.mpr ⟨_, mem_filter.mpr ⟨x.property, edge.symm ▸ inside⟩⟩
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (full _).resolve_left (Nat.ne_of_gt pos)⟩, ?_⟩
      rw [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact out (edge.symm ▸ inside)
      exact out' (edge.symm ▸ inside)
    intro y hy z hz eq
    exact F.colour_inj (mem_erase.mp hy).1.symm (mem_erase.mp hz).1.symm eq
  rw [card_erase_of_mem x.property, card_sdiff_of_subset sub, F.ten_triples size full,
    size, card_pair ne] at low
  omega

/-- Completing the matchings creates no common edge, including at none. -/
private theorem ten_disjoint (size : O.card = 7) (full : F.TenFull O) {c d : C}
    (hc : (F.ends O c).card = 6) (hd : (F.ends O d).card = 6) (ne : c ≠ d)
    {M N : Option ↥O → Option ↥O}
    (hm : Function.Involutive M ∧ (∀ x, M x ≠ x) ∧
      ∀ x y : ↥O, M (some x) = some y ↔ F.mate c x.val = y.val)
    (hn : Function.Involutive N ∧ (∀ x, N x ≠ x) ∧
      ∀ x y : ↥O, N (some x) = some y ↔ F.mate d x.val = y.val) :
    ∀ x, M x ≠ N x := by
  have ordinary (x : ↥O) : M (some x) ≠ N (some x) := by
    intro same
    cases hit : M (some x) with
    | none =>
      apply F.ten_omission size full hc hd ne x
      · intro h
        exact Option.some_ne_none _ (((hm.2.2 x ⟨_, h⟩).mpr rfl).symm.trans hit)
      intro h
      exact Option.some_ne_none _
        (((hn.2.2 x ⟨_, h⟩).mpr rfl).symm.trans (same.symm.trans hit))
    | some y =>
      exact ne (F.colour_mate_inj _ (((hm.2.2 x y).mp hit).trans
        ((hn.2.2 x y).mp (same.symm.trans hit)).symm))
  rintro (_ | x)
  · intro same
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hm.2.1 none)
    apply ordinary y
    rw [← hy, hm.1, same, hn.1]
  exact ordinary x

variable [Fintype V]

/-- If two rows omit the same colour, then their common edge has
that colour. Indeed, the colour crosses the balanced cut O + e. -/
private theorem ten_shared (nv : Fintype.card V = 16) (size : O.card = 7)
    {e f : V} (he : e ∉ O) (hf : f ∉ O) (ne : e ≠ f)
    {p q : Option ↥O ≃ ↥(F.missing O)}
    (rp : ∀ x : ↥O, (p (some x)).val = F.colour e x.val)
    (rq : ∀ x : ↥O, (q (some x)).val = F.colour f x.val)
    (same : p none = q none) : (F.ends O (F.colour e f)).card = 0 := by
  let c := q none
  have eout : F.mate c.val e ∉ O := by
    unfold c
    rw [← same]
    exact F.ten_row_none rp
  have fout := F.ten_row_none rq
  have zero := (mem_filter.mp c.property).2
  have eight : (insert e O).card = 8 := by rw [card_insert_of_notMem he, size]
  have hit : F.mate c.val f ∈ insert e O := by
    by_contra miss
    have out : f ∉ insert e O := fun h => (mem_insert.mp h).elim ne.symm hf
    have h : 0 < (F.ends (insert e O)ᶜ c.val).card :=
      card_pos.mpr ⟨f, mem_filter.mpr ⟨mem_compl.mpr out, mem_compl.mpr miss⟩⟩
    rw [F.team_ends_compl nv eight, F.insert_count he, zero, ite_eq_right eout] at h
    exact Nat.lt_irrefl 0 h
  have eq := (F.edge c.val f e ne.symm).mpr ((mem_insert.mp hit).resolve_right fout)
  rw [F.symm e f, eq]
  exact zero

variable {Z : Finset V}

/-- Complete every empty row to a bijection on eight columns, and extend
the matchings of the colours between rows to those same columns. -/
theorem ten_rows (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (strong : F.TenStrong O) (full : F.TenFull O)
    (empty : ∀ e ∈ Z, F.TenEmpty O e) :
    ∃ L : LatinPairs (Option ↥O) ↥Z, ∃ p : ↥Z → (Option ↥O ≃ ↥(F.missing O)),
      (∀ e (x : ↥O), (p e (some x)).val = F.colour e.val x.val) ∧
      ∀ e f, e ≠ f → (F.ends O (F.colour e.val f.val)).card = 6 ∧
      (∀ x, p e (L.P e f x) = p f x) ∧
      ∀ x y : ↥O, L.M e f (some x) = some y ↔
        F.mate (F.colour e.val f.val) x.val = y.val := by
  have out (e : ↥Z) := (empty _ e.property).1
  have diff {e f : ↥Z} (ne : e ≠ f) : e.val ≠ f.val := fun h => ne (Subtype.ext h)
  have six (e f : ↥Z) (ne : e ≠ f) : (F.ends O (F.colour e.val f.val)).card = 6 := by
    apply (full _).resolve_left
    intro zero
    have h := F.ten_heavy nv nc strong full (empty _ e.property) (out f) (diff ne) zero
    rw [(F.ten_row_empty full (out f)).mpr (empty _ f.property)] at h
    omega
  have eight := F.ten_missing nc strong.size full
  obtain ⟨p, read⟩ := Classical.axiomOfChoice fun e : ↥Z =>
    F.ten_row strong.size eight (empty _ e.property)
  obtain ⟨m, matchings⟩ := Classical.axiomOfChoice (F.ten_matching strong.size)
  let P (e f : ↥Z) := (p f).trans (p e).symm
  let M (e f : ↥Z) := m (F.colour e.val f.val)
  have corr (e f : ↥Z) (x) : p e (P e f x) = p f x := (p e).apply_symm_apply _
  refine ⟨⟨P, M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, p, read, ?_⟩
  · exact fun e x => (p e).symm_apply_apply x
  · intro e f g x
    apply (p e).injective
    rw [corr, corr, corr]
  · intro e x f g eq
    change P e f x = P e g x at eq
    have same : p f x = p g x := by rw [← corr e f, ← corr e g, eq]
    cases x with
    | none =>
      by_contra ne
      have zero := F.ten_shared nv strong.size (out f) (out g) (diff ne) (read f) (read g) same
      rw [six f g ne] at zero
      contradiction
    | some x =>
      have col := congrArg Subtype.val same
      rw [read, read, F.symm f.val, F.symm g.val] at col
      exact Subtype.ext (F.colour_inj (fun h => out f (h ▸ x.property))
        (fun h => out g (h ▸ x.property)) col)
  · exact fun e f h => (matchings _ (six e f h)).1
  · exact fun e f h => (matchings _ (six e f h)).2.1
  · intro e f _ x
    unfold M
    rw [F.symm e.val f.val]
  · intro e f g fe ge fg
    have a := six e f fe.symm
    have b := six e g ge.symm
    apply F.ten_disjoint strong.size full a b _ (matchings _ a) (matchings _ b)
    exact fun h => fg (Subtype.ext (F.colour_inj (diff fe.symm) (diff ge.symm) h))
  exact fun e f h => ⟨six e f h, corr e f, (matchings _ (six e f h)).2.2⟩

end WildFour.Factorization
