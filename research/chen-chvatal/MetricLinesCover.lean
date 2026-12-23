import MetricLinesWitness

/-! Degree and vertex cover bounds for the retained generators of one line. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

namespace Band
variable {X : Type*} [MetricSpace X] {u v a x y z w : X} {b : Band X} {r : ℕ}
variable {U W : Finset X}

/-- This one implication handles both a fork (w = a) and disjoint generators. -/
theorem Detects.force {K D : Finset X} (h : b.Detects W u K D)
    (ha : a ∈ W) (ad : a ∉ D) (s : b.Short u a)
    (hz : z ∈ W) (hw : w ∈ W) (t : b.Short z w)
    (e : line u a = line z w) (l : b.Long u z) (zk : z ∉ K) : w ∈ D := by
  obtain ⟨x, sx, lx, sub⟩ := h z hz l zk
  have test : ∀ p ∈ W, p ∉ D → b.Short p x := by
    intro p hp hn
    by_contra ns
    exact hn (sub (mem_keep.mpr ⟨hp, fun h' => ns h'.rev⟩))
  by_contra wd
  exact s.exclude sx (test a ha ad) (e.symm ▸ t.includePt lx (test w hw wd))

theorem Pass.degree (p : b.Pass W r u a) (ha : a ∈ W) :
    ∃ T : Finset X, #T ≤ 3 * r + 1 ∧
      ∀ w ∈ W, b.Short a w → line a u = line a w → w ∈ T := by
  obtain ⟨s, K, D, hk, ad, _, h⟩ := p
  refine ⟨insert u K, (card_insert_le ..).trans (by omega), ?_⟩
  intro w hw t e
  by_cases uw : u = w
  · exact mem_insert.mpr (.inl uw.symm)
  apply mem_insert.mpr
  right
  by_contra wn
  have eq : line u a = line w a := (line_symm ..).trans (e.trans (line_symm ..))
  exact ad (h.force ha ad s hw ha t.rev eq (s.rev.fork t e uw) wn)

theorem Pass.cover (p : b.Pass W r u a) (ha : a ∈ W) :
    ∃ T : Finset X, #T ≤ 5 * r + 2 ∧ ∀ z ∈ W, ∀ w ∈ W, b.Short z w →
      line u a = line z w → z ∈ T ∨ w ∈ T := by
  obtain ⟨s, K, D, hk, ad, bd, h⟩ := p
  let T := ({u, a} : Finset X) ∪ (K ∪ (b.bad W a ∩ D))
  refine ⟨T, ?_, ?_⟩
  · apply (card_union_le ..).trans
    have hit := (card_union_le ..).trans (Nat.add_le_add hk bd)
    have two := pair_le u a
    omega
  have step : ∀ z ∈ W, ∀ w ∈ W, b.Short z w → line u a = line z w →
      b.Long u z → b.Short u w → z ∈ T ∨ w ∈ T := by
    intro z hz w hw t e l sw
    by_cases zk : z ∈ K
    · exact .inl (mem_union.mpr (.inr (mem_union.mpr (.inl zk))))
    have wd := h.force ha ad s hz hw t e l zk
    have aw : ¬b.Short a w := fun f => s.exclude sw f (e.symm ▸ right_mem z w)
    exact .inr (mem_union.mpr (.inr (mem_union.mpr (.inr
      (mem_inter.mpr ⟨mem_keep.mpr ⟨hw, aw⟩, wd⟩)))))
  intro z hz w hw t e
  have ut : u ∈ T := mem_union.mpr (.inl (mem_insert_self ..))
  by_cases uz : u = z
  · exact .inl (uz ▸ ut)
  by_cases uw : u = w
  · exact .inr (uw ▸ ut)
  rcases t.cross (e ▸ left_mem u a) uz uw with k|k
  · exact step z hz w hw t e k.1.rev k.2.rev
  · exact (step w hw z hz t.rev (e.trans (line_symm ..)) k.2.rev k.1.rev).symm

def Good (b : Band X) (W : Finset X) (r : ℕ) (u a : X) :=
  b.Pass W r u a ∧ b.Pass W r a u

/-- Each retained line admits a cover of size at most 7r and degree at most 4r.
The count includes both orientations of every edge. -/
theorem good_bound [Fintype X] {A : Finset X} (sub : A ⊆ W) (b : Band X) (hr : 0 < r) :
    #(pairs A A (b.Good W r)) ≤ #(lines X) * (56 * r^2) := by
  apply line_bound _ (fun _ hp => (mem_pairs.mp hp).2.2.1.1.ne)
  intro L
  let E := (pairs A A (b.Good W r)).filter fun p => line p.1 p.2 = L
  have deg : ∀ a : X, #(E.filter fun p => p.1 = a) ≤ 3 * r + 1 := by
    intro a
    let S := E.filter fun p => p.1 = a
    change #S ≤ _
    rcases S.eq_empty_or_nonempty with h|⟨p, hp⟩
    · simp [h]
    obtain ⟨pe, pa⟩ := mem_filter.mp hp
    obtain ⟨pg, pl⟩ := mem_filter.mp pe
    obtain ⟨ph, _, _, rev⟩ := mem_pairs.mp pg
    obtain ⟨T, tc, hit⟩ := rev.degree (sub ph)
    apply le_trans _ tc
    apply card_le_card_of_injOn Prod.snd
    · intro q hq
      obtain ⟨qe, qa⟩ := mem_filter.mp hq
      obtain ⟨qg, ql⟩ := mem_filter.mp qe
      obtain ⟨_, qh, k, _⟩ := mem_pairs.mp qg
      have qp : q.1 = p.1 := qa.trans pa.symm
      rw [qp] at k ql
      exact hit q.2 (sub qh) k.1 (pl.trans ql.symm)
    · intro q hq g hg he
      exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hg).2.symm) he
  change #E ≤ _
  rcases E.eq_empty_or_nonempty with h|⟨p, hp⟩
  · simp [h]
  obtain ⟨pg, pl⟩ := mem_filter.mp hp
  obtain ⟨_, ph, k, _⟩ := mem_pairs.mp pg
  obtain ⟨T, tc, hit⟩ := k.cover (sub ph)
  have hc : 2 * #T * (3 * r + 1) ≤ 56 * r^2 := by
    apply le_trans (b := 2 * (7 * r) * (4 * r))
    · exact Nat.mul_le_mul (by omega) (by omega)
    · exact le_of_eq (by ring)
  apply le_trans _ hc
  refine hit_bound ?_ (fun a _ => deg a) ?_
  · intro q hq
    obtain ⟨qg, ql⟩ := mem_filter.mp hq
    obtain ⟨u₁, u₂, pass, _⟩ := mem_pairs.mp qg
    exact hit _ (sub u₁) _ (sub u₂) pass.1 (pl.trans ql.symm)
  · intro q hq
    obtain ⟨qg, ql⟩ := mem_filter.mp hq
    obtain ⟨u₁, u₂, f, g⟩ := mem_pairs.mp qg
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨u₂, u₁, g, f⟩, (line_symm _ _).trans ql⟩

end Band
end MetricLines
