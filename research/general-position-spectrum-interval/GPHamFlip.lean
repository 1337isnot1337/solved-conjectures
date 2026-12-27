import GPTopSelect

/-!
# Reversing one edge at a selected vertex

A shortest path from v that witnesses a shorter route in J than in J−i
must pass through i. The potential excludes i as an internal vertex, so
the absence of selected internal vertices passes to J−i. This is the
condition needed by the single-edge reversal lemma.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {t : ℕ}
    {J B S : Finset V} {e v : V} {r : V → ℕ}

omit [Fintype V] in
private theorem avoid_or_split {a b i : V} {n : ℕ} (ai : a ≠ i)
    (p : Walk (restricted D J) n a b) :
    Walk (restricted D (J.erase i)) n a b ∨
      ∃ m k, n = m + k ∧ Walk (restricted D J) m a i ∧ Walk (restricted D J) k i b := by
  induction n generalizing a with
  | zero => exact Or.inl p
  | succ n ih =>
    obtain ⟨z, edge, tail⟩ := p
    by_cases zi : z = i
    · subst z
      exact Or.inr ⟨1, n, by omega, ⟨i, edge, rfl⟩, tail⟩
    rcases ih zi tail with w | ⟨m, k, eq, left, right⟩
    · exact Or.inl ⟨z, ⟨edge.1, mem_erase.mpr ⟨ai, edge.2.1⟩,
        mem_erase.mpr ⟨zi, edge.2.2⟩⟩, w⟩
    exact Or.inr ⟨m + 1, k, by omega, ⟨z, edge, left⟩, right⟩

omit [Fintype V] in
private theorem clean_erase
    (clean : ∀ x ∈ S ∩ J, ∀ y ∈ J, v ≠ x → x ≠ y → v ≠ y → ¬ Between (restricted D J) v x y)
    {i : V} (hi : i ∈ S ∩ J) (vi : v ≠ i) :
    ∀ x ∈ S ∩ J.erase i, ∀ y ∈ J.erase i, v ≠ x → x ≠ y → v ≠ y →
      ¬ Between (restricted D (J.erase i)) v x y := by
  classical
  rintro x hx y hy vx xy vy ⟨m, n, p, q, short⟩
  have sub := erase_subset i J
  have incl (a b : V) (e : restricted D (J.erase i) a b) : restricted D J a b :=
    ⟨e.1, sub e.2.1, sub e.2.2⟩
  have xj := mem_inter.mpr ⟨(mem_inter.mp hx).1, sub (mem_inter.mp hx).2⟩
  refine clean x xj y (sub hy) vx xy vy ⟨m, n, lift_walk incl p, lift_walk incl q, ?_⟩
  intro k hk w
  have ex : ∃ d, Walk (restricted D J) d v y := ⟨k, w⟩
  rcases avoid_or_split vi (Nat.find_spec ex) with old | ⟨a, b, len, left, right⟩
  · exact short _ (lt_of_le_of_lt (Nat.find_min' ex w) hk) old
  exact clean i hi y (sub hy) vi (ne_of_mem_erase hy).symm vy
    ⟨a, b, left, right, fun _ h => Nat.find_min ex (by omega)⟩

/-- The opposite orientation of a single arc into a selected vertex
still admits the rest of the selected set in general position. -/
theorem crossing_flip (ctx : Exterior U t J B) (he : e ∈ B)
    (d : Initial U t J B e r D) (vj : v ∈ J)
    (g : General D S) (big : t < S.card) (vs : v ∉ S)
    (clean : ∀ x ∈ S ∩ J, ∀ y ∈ J, v ≠ x → x ≠ y → v ≠ y → ¬ Between (restricted D J) v x y)
    {i : V} (hi : i ∈ S ∩ J) (vi : D v i) :
    ∃ E, Initial U t J B e r E ∧ E i v := by
  obtain ⟨is, ij⟩ := mem_inter.mp hi
  have ne : v ≠ i := fun eq => vs (eq.symm ▸ is)
  have stay (a : V) (ha : a ∈ J.erase i) (b : V) (ab : D a b) : b = i ∨ b ∈ J.erase i := by
    by_cases bi : b = i
    · exact Or.inl bi
    refine Or.inr (mem_erase.mpr ⟨bi, ?_⟩)
    by_contra bj
    have h := d.closed ctx a b ((ctx.mem_compl b).mpr bj) ab
    exact (ctx.mem_compl a).mp h (mem_of_mem_erase ha)
  have next : General (Flip.reverse D v i) (S.erase i) :=
    geo_reversal g is vs (mem_erase.mpr ⟨ne, vj⟩) (notMem_erase i J) stay (clean_erase clean hi ne)
  have ge : t ≤ score (Flip.reverse D v i) := by
    have := score_bound _ _ next
    have := card_erase_add_one is
    omega
  refine ⟨_, d.preserve he (Flip.orients d.o ctx.sym vi) ge ?_, Or.inr ⟨rfl, rfl⟩⟩
  intro a b hb
  have out := (ctx.mem_compl b).mp hb
  have bv : b ≠ v := fun eq => out (eq.symm ▸ vj)
  have bi : b ≠ i := fun eq => out (eq.symm ▸ ij)
  exact ⟨fun edge => (edge.resolve_right fun h => bv h.2).1,
    fun edge => Or.inl ⟨edge, Or.inr bi⟩⟩

end GPInterval.Rank.Pair.Top
