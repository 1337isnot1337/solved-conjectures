import Conjectures.StrongColorability.Coloring

/-!
# The local sampling theorem

The theorem of `Conjectures.StrongColorability.CellSampling`, with distances measured between vertices
in the graph with a clique on every part.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

variable {V ι : Type}

/-- A partial independent transversal: an independent set with at most one vertex in every part. -/
def IsPIT (G : SimpleGraph V) (part : V → ι) (T : Finset V) : Prop :=
  (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ ∀ u ∈ T, ∀ v ∈ T, part u = part v → u = v

/-- Distances between parts bound distances between vertices. -/
lemma ball_parts {J : Type} {G : SimpleGraph V} {part : V → J} {cell : J → Finset V}
    (hc : ∀ j, ∀ v ∈ cell j, part v = j) {r : ℕ} {i j : J} (h : j ∈ ball (cellG G cell) r i)
    {u v : V} (hu : part u = i) (hv : part v = j) : v ∈ ball (joined G part) (2 * r + 1) u := by
  have step : ∀ u v : V, part u = part v → v ∈ ball (joined G part) 1 u := fun u v e => by
    by_cases h : v = u
    · rw [h]; exact self_mem_ball
    · exact adj_mem_ball ⟨Ne.symm h, .inr e⟩ le_rfl
  induction r generalizing i u with
  | zero =>
    rw [mem_ball_zero] at h
    exact step u v (by rw [hu, hv, h])
  | succ r ih =>
    rcases mem_ball_succ.1 h with h | ⟨l, ⟨-, a, ha, b, hb, e⟩, h⟩
    · exact ball_mono le_rfl (by omega) (step u v (by rw [hu, hv, h]))
    · have h1 := step u a (by rw [hu, hc _ a ha])
      have h2 : b ∈ ball (joined G part) 1 a := adj_mem_ball ⟨e.ne, .inl e⟩ le_rfl
      exact ball_mono le_rfl (by omega) (ball_trans (ball_trans h1 h2) (ih h (hc _ b hb)))

/-- **Local sampling theorem.** Let `0 < ε` and `0 < δ < 1`. There are numbers `s`, `R` and `M` that
depend only on `ε` and `δ`. Let `G` be a finite graph of maximum degree at most `d` with parts of at
least `b > 0` vertices, and let `(2 + ε) d ≤ b`. Then there are `M` random partial independent
transversals `T m` with the following properties. The random inputs `ω j` are independent, and `ω j` sits
at the vertex `loc j`.

1. Whether `T m` contains `v` depends only on the inputs at the vertices within distance `R` of `v` in
   the graph with the cliques on the parts.
2. For every `m`, a set of `ℓ` vertices is contained in `T m` with a probability at most `(s / b) ^ ℓ`.
3. The average over `m` of the probability that `T m` contains `v` is `(1 - δ) / bᵥ`, where `bᵥ` is the
   size of the part of `v`. -/
theorem local_sampling {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ s R M : ℕ, 0 < s ∧ 0 < M ∧ ∀ (V ι : Type) [Fintype V] (G : SimpleGraph V) (part : V → ι)
      (b d : ℕ), 0 < b → (∀ v, b ≤ (univ.filter fun u => part u = part v).card) →
      (∀ v, (univ.filter (G.Adj v)).card ≤ d) → (2 + ε) * d ≤ b →
      ∃ (J Ω : Type) (_ : Fintype J) (_ : Fintype Ω) (loc : J → V) (μ : J → Ω → ℝ)
        (T : Fin M → (J → Ω) → Finset V), IsProb μ ∧ (∀ m ω, IsPIT G part (T m ω)) ∧
        (∀ m v, ∀ ω ω' : J → Ω, (∀ j, loc j ∈ ball (joined G part) R v → ω j = ω' j) →
          (v ∈ T m ω ↔ v ∈ T m ω')) ∧
        (∀ m (S : Finset V), prob μ (fun ω => S ⊆ T m ω) ≤ (s / b) ^ S.card) ∧
        ∀ v, (∑ m, prob μ fun ω => v ∈ T m ω) / M =
          (1 - δ) / (univ.filter fun u => part u = part v).card := by
  obtain ⟨s, R, M, hs, hM, H⟩ := cell_sampling hε hδ hδ1
  refine ⟨s, 2 * R + 1, M, hs, hM, ?_⟩
  intro V ι _ G part b d hb hbc hdeg hd
  let J := {i : ι // ∃ v, part v = i}
  have : Finite J := Finite.of_surjective (fun v => (⟨part v, v, rfl⟩ : J)) fun ⟨i, v, h⟩ =>
    ⟨v, Subtype.ext h⟩
  have : Fintype J := Fintype.ofFinite J
  let part' : V → J := fun v => ⟨part v, v, rfl⟩
  let cell : J → Finset V := fun j => univ.filter fun u => part u = j.1
  have mem : ∀ j v, v ∈ cell j ↔ part v = j.1 := fun j v => by simp [cell]
  have jn : joined G part' = joined G part := by
    ext u v
    exact and_congr_right fun _ => or_congr Iff.rfl Subtype.ext_iff
  obtain ⟨Ω, _, μ, T, h1, h2, h3, h4, h5⟩ := H V J G cell b d
    (fun i j v hi hj => Subtype.ext (((mem i v).1 hi).symm.trans ((mem j v).1 hj))) hb
    (fun ⟨i, v, h⟩ => by subst h; exact hbc v) hd
    fun i u _ => (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.1⟩).trans
      (hdeg u)
  refine ⟨J, Ω, inferInstance, inferInstance, fun j => j.2.choose, μ, T, h1, fun m ω =>
    ⟨(h2 m ω).2.2, fun u hu v hv e => ?_⟩, fun m v ω ω' h => ?_, h4, fun v => ?_⟩
  · exact (h2 m ω).2.1 (part' u) u hu v hv ((mem _ _).2 rfl) ((mem _ _).2 e.symm)
  · refine h3 m (part' v) v ((mem _ _).2 rfl) ω ω' fun j hj => h j ?_
    rw [← jn]
    exact ball_parts (part := part') (fun j v hv => Subtype.ext ((mem j v).1 hv)) hj rfl
      (Subtype.ext j.2.choose_spec)
  · exact h5 (part' v) v ((mem _ _).2 rfl)

end
end StrongColorability
