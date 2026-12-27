import GPGeoReversal

/-! # Reversing an incoming edge at the proposed source -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {D : Arcs V} {S H : Finset V} {v e : V}

/-- A walk starting where neither endpoint can be reached is unchanged
in both directions of the reversal. -/
private theorem unchanged_walk {a b : V}
    (avoid : ∀ n, ¬ Walk D n a e ∧ ¬ Walk D n a v) (n : ℕ) :
    Walk (Flip.reverse D v e) n a b ↔ Walk D n a b := by
  induction n generalizing a with
  | zero => exact Iff.rfl
  | succ n ih =>
    have ae : a ≠ e := (avoid 0).1
    have av : a ≠ v := (avoid 0).2
    have next {x : V} (arc : D a x) : ∀ k, ¬ Walk D k x e ∧ ¬ Walk D k x v :=
      fun k => ⟨fun w => (avoid (k+1)).1 ⟨x, arc, w⟩, fun w => (avoid (k+1)).2 ⟨x, arc, w⟩⟩
    constructor
    · rintro ⟨x, arc, w⟩
      have old := (arc.resolve_right (fun h => ae h.1)).1
      exact ⟨x, old, (ih (next old)).mp w⟩
    · rintro ⟨x, arc, w⟩
      exact ⟨x, .inl ⟨arc, .inl av⟩, (ih (next arc)).mpr w⟩

private theorem stays_inside (closed : ∀ a ∈ H, ∀ b, D a b → b ∈ H) (vh : v ∈ H)
    {a b : V} {n : ℕ} (ha : a ∈ H) (w : Walk (Flip.reverse D v e) n a b) : b ∈ H := by
  induction n generalizing a with
  | zero => exact (show a = b from w) ▸ ha
  | succ n ih =>
    obtain ⟨x, arc, tail⟩ := w
    apply ih _ tail
    exact arc.elim (fun h => closed a ha x h.1) (fun h => h.2.symm ▸ vh)

/-- If e was not selected, keep the selected vertices inside H and add e.
No remaining vertex can reach e. The only new triples to check therefore
start at e, and cleanliness excludes them. -/
private theorem add_source [DecidableEq V] (gen : General D S) (absent : e ∉ S)
    (avoid : ∀ w ∈ S ∩ H, w ≠ e → ∀ n, ¬ Walk D n w e ∧ ¬ Walk D n w v)
    (clean : ∀ w ∈ S ∩ H, ∀ y, e ≠ w → w ≠ y → e ≠ y → ¬ Between (Flip.reverse D v e) e w y) :
    General (Flip.reverse D v e) (insert e (S ∩ H)) := by
  have safe (x) (hx : x ∈ S ∩ H) := avoid x hx (fun eq => absent (eq ▸ (mem_inter.mp hx).1))
  intro a ha b hb c hc ab bc ac triple
  rcases mem_insert.mp ha with rfl | ha
  · exact clean b ((mem_insert.mp hb).resolve_left ab.symm) c ab bc ac triple
  obtain ⟨i, j, p, q, shortest⟩ := triple
  have left := (unchanged_walk (safe a ha) i).mp p
  rcases mem_insert.mp hb with eq | hb
  · exact (safe a ha i).1 (eq ▸ left)
  have right := (unchanged_walk (safe b hb) j).mp q
  rcases mem_insert.mp hc with eq | hc
  · exact (safe b hb j).1 (eq ▸ right)
  exact gen a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1 ab bc ac
    ⟨i, j, left, right, fun k hk w => shortest k hk ((unchanged_walk (safe a ha) k).mpr w)⟩

/-- Reversal costs at most one selected vertex. When e is selected, discard
it. Otherwise replace the at most two exterior selections by e. -/
theorem source_reversal [Fintype V] [DecidableEq V] {t : ℕ}
    (gen : General D S) (big : t < S.card) (small : (S \ H).card ≤ 2)
    (closed : ∀ a ∈ H, ∀ b, D a b → b ∈ H) (vh : v ∈ H)
    (avoid : ∀ w ∈ S ∩ H, w ≠ e → ∀ n, ¬ Walk D n w e ∧ ¬ Walk D n w v)
    (clean : ∀ w ∈ S ∩ H, ∀ y, e ≠ w → w ≠ y → e ≠ y → ¬ Between (Flip.reverse D v e) e w y) :
    t ≤ score (Flip.reverse D v e) := by
  by_cases he : e ∈ S
  · have count := card_erase_add_one he
    refine le_trans (show t ≤ (S.erase e).card by omega)
      (score_bound _ _ (selected_reversal gen he v ?_))
    intro b hb c hc bc i j p q short
    obtain ⟨be, bs⟩ := mem_erase.mp hb
    have bh := stays_inside closed vh vh p
    exact clean b (mem_inter.mpr ⟨bs, bh⟩) c be.symm bc (mem_erase.mp hc).1.symm
      ⟨i + 1, j, ⟨v, .inr ⟨rfl, rfl⟩, p⟩, q, fun k hk => short k (by omega)⟩
  have part := card_inter_add_card_sdiff S H
  have out : e ∉ S ∩ H := fun h => he (mem_inter.mp h).1
  refine le_trans ?_ (score_bound _ _ (add_source gen he avoid clean))
  rw [card_insert_of_notMem out]
  omega

end GPInterval.Rank.Pair
