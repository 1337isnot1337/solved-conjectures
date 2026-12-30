import Conjectures.LeastPlanarUniversal.GraphV
import Conjectures.LeastPlanarUniversal.UniversalU
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Infinite words

Section 5 of the written proof, up to the choice of the two universal graphs. For an infinite word
`w : ℕ → Bool` the graph `G_w` is `wordGraph w`.

* `finite_continuations`: if every three vertices of `H` have only finitely many common neighbours, then
  only finitely many embeddings of a partial tube in `H` extend a given embedding of the wheel.
* `not_contained_in_both`: for a countable graph `H` of this kind there is a function `g` such that no
  graph that contains all `wordGraph w` is contained in both `H` and `chainGraph g`.

The written proof ends with a measure argument. Here a word outside all the sets `A_n` is built step by
step, by avoiding one of these sets after the other.
-/

namespace LeastPlanarUniversal

open SimpleGraph Finset

/-- The prefix of length `t` of an infinite word. -/
def pref (w : ℕ → Bool) (t : ℕ) : List Bool := (List.range t).map w

/-- The positions of the steps for an infinite word. -/
def wordPos (w : ℕ → Bool) (k : ℕ) : Fin 4 := pos (pref w (k + 1)) k

/-- The graph `G_w`. -/
abbrev wordGraph (w : ℕ → Bool) : SimpleGraph ℕ := tube (wordPos w)

@[simp] lemma length_pref (w : ℕ → Bool) (t : ℕ) : (pref w t).length = t := by simp [pref]

lemma pref_add (w : ℕ → Bool) (t r : ℕ) :
    pref w (t + r) = pref w t ++ pref (fun i => w (t + i)) r := by
  simp [pref, List.range_add, Function.comp_def]

lemma wordPos_eq (w : ℕ → Bool) (t : ℕ) {k : ℕ} (hk : k < numSteps (pref w t)) :
    wordPos w k = pos (pref w t) k := by
  have h1 := length_le_numSteps (pref w (k + 1))
  rw [length_pref] at h1
  rcases le_total t (k + 1) with h | h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [wordPos, hr, pref_add, pos_append_left _ hk]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [wordPos, pref_add w (k + 1) r, pos_append_left _ (by omega)]

/-- The graphs `J(w|t)` are the restrictions of `wordGraph w`. -/
lemma emb_pref {V : Type*} {G : SimpleGraph V} {w : ℕ → Bool} (f : Copy (wordGraph w) G) (t : ℕ) :
    Emb (pos (pref w t)) (size (pref w t)) G f :=
  ⟨fun _ _ _ _ h => f.injective h, fun _ _ hx hy h =>
    f.toHom.map_adj ((tube_congr (fun _ hj => wordPos_eq w t hj) hx hy).2 h)⟩

/-! ## Finitely many continuations -/

/-- The lists of values of the embeddings of the first `N` vertices of a tube that extend `ψ`. -/
def continuations {V : Type*} (H : SimpleGraph V) (ψ : Fin 5 → V) (s : ℕ → Fin 4) (N : ℕ) :
    Set (List V) :=
  {l | ∃ φ : ℕ → V, Emb s N H φ ∧ (∀ i : Fin 5, φ i = ψ i) ∧ l = (List.range N).map φ}

lemma finite_continuations {V : Type*} {H : SimpleGraph V} (hH : FewCommon H) (ψ : Fin 5 → V)
    (s : ℕ → Fin 4) (n : ℕ) : (continuations H ψ s (5 + n)).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (List.ofFn ψ)).subset ?_
    rintro _ ⟨φ, -, h, rfl⟩
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact h ⟨i, by simpa using h2⟩
  | succ n ih =>
    -- the values at the three neighbours of the new vertex
    let r : List V → Fin 4 → V := fun l i => l.getD (rim s n (s n + i)) (ψ 0)
    let T : List V → Set (List V) := fun l => (fun x => l ++ [x]) ''
      {x | r l 3 ≠ r l 0 ∧ r l 3 ≠ r l 1 ∧ r l 0 ≠ r l 1 ∧
        H.Adj (r l 3) x ∧ H.Adj (r l 0) x ∧ H.Adj (r l 1) x}
    have hT : ∀ l, (T l).Finite := by
      intro l
      by_cases h : r l 3 ≠ r l 0 ∧ r l 3 ≠ r l 1 ∧ r l 0 ≠ r l 1
      · exact ((hH _ _ _ h.1 h.2.1 h.2.2).subset fun x hx => hx.2.2.2).image _
      · exact (Set.finite_empty.subset fun x hx => h ⟨hx.1, hx.2.1, hx.2.2.1⟩).image _
    refine (ih.biUnion fun l _ => hT l).subset ?_
    rintro _ ⟨φ, hφ, h, rfl⟩
    refine Set.mem_biUnion (x := (List.range (5 + n)).map φ) ⟨φ, hφ.mono (by omega), h, rfl⟩ ?_
    have hr : ∀ i, r ((List.range (5 + n)).map φ) i = φ (rim s n (s n + i)) := by
      intro i
      have hlt := rim_lt s n (s n + i)
      simp only [r]
      rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
      simp
    have hne : ∀ i j : Fin 4, i ≠ j → φ (rim s n (s n + i)) ≠ φ (rim s n (s n + j)) := by
      intro i j hij he
      have h1 := rim_lt s n (s n + i)
      have h2 := rim_lt s n (s n + j)
      have := rim_injective s n (hφ.inj _ _ (by omega) (by omega) he)
      exact hij (by omega)
    have hadj : ∀ i : Fin 4, i ≠ 2 → H.Adj (φ (rim s n (s n + i))) (φ (5 + n)) := by
      intro i hi
      have h1 := rim_lt s n (s n + i)
      exact hφ.adj _ _ (by omega) (by omega) (adj_new (by omega))
    refine ⟨φ (5 + n), ?_, by rw [← Nat.add_assoc, List.range_succ, List.map_append]; rfl⟩
    simp only [Set.mem_ofPred_eq, hr]
    exact ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hadj _ (by decide),
      hadj _ (by decide), hadj _ (by decide)⟩

/-- The pairs `(v, θ)` where `v` has length `t` and `θ` is an embedding of `J(v)` that extends `ψ`. -/
def wordContinuations {V : Type*} (H : SimpleGraph V) (ψ : Fin 5 → V) (t : ℕ) :
    Set (List Bool × List V) :=
  {q | q.1.length = t ∧ q.2 ∈ continuations H ψ (pos q.1) (size q.1)}

lemma finite_wordContinuations {V : Type*} {H : SimpleGraph V} (hH : FewCommon H) (ψ : Fin 5 → V)
    (t : ℕ) : (wordContinuations H ψ t).Finite := by
  refine ((List.finite_length_eq Bool t).biUnion fun v _ =>
    (finite_continuations hH ψ (pos v) (numSteps v)).image fun l => (v, l)).subset ?_
  rintro ⟨v, l⟩ ⟨h1, h2⟩
  exact Set.mem_biUnion h1 ⟨l, h2, rfl⟩

/-! ## A word that is not spelled -/

/-- If every finite word `u` with `|u| ≥ n` has an extension by at least one letter such that no infinite
word with this prefix is in `A n`, then the sets `A n` do not contain all infinite words. -/
lemma exists_word_avoiding (A : ℕ → Set (ℕ → Bool))
    (h : ∀ (n : ℕ) (u : List Bool), n ≤ u.length → ∃ y : List Bool, 0 < y.length ∧
      ∀ w, pref w (u ++ y).length = u ++ y → w ∉ A n) : ∃ w, ∀ n, w ∉ A n := by
  classical
  let next : ℕ → List Bool → List Bool := fun n u =>
    if hu : n ≤ u.length then u ++ (h n u hu).choose else u
  let u : ℕ → List Bool := fun n => Nat.rec (motive := fun _ => List Bool) [] next n
  have hu : ∀ n, u (n + 1) = next n (u n) := fun _ => rfl
  have hnext : ∀ n v (hv : n ≤ v.length), next n v = v ++ (h n v hv).choose := fun n v hv =>
    dite_eq_left hv
  have hlen : ∀ n, n ≤ (u n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [hu, hnext n _ ih, List.length_append]
      have := (h n _ ih).choose_spec.1
      omega
  have hpre : ∀ n m, n ≤ m → u n <+: u m := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ m _ ih =>
      rw [hu, hnext m _ (hlen m)]
      exact ih.trans (List.prefix_append _ _)
  let w : ℕ → Bool := fun k => (u (k + 1)).getD k false
  have hw : ∀ n, pref w (u n).length = u n := by
    intro n
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have h3 := hlen (k + 1)
    simp only [pref, List.getElem_map, List.getElem_range, w]
    rw [List.getD_eq_getElem _ _ (by omega)]
    rcases le_total n (k + 1) with h4 | h4
    · exact ((hpre _ _ h4).getElem h2).symm
    · exact (hpre _ _ h4).getElem (by omega)
  refine ⟨w, fun n => ?_⟩
  have h1 := (h n _ (hlen n)).choose_spec.2 w
  rw [← hnext n _ (hlen n), ← hu] at h1
  exact h1 (hw (n + 1))

/-- **The main step.** Let `H` be a countable graph in which every three vertices have only finitely many
common neighbours. For a suitable `g`, no graph that contains `wordGraph w` for every infinite word `w` is
contained in both `chainGraph g` and `H`. -/
theorem not_contained_in_both {V : Type*} [Countable V] {H : SimpleGraph V} (hH : FewCommon H) :
    ∃ g : ℕ → ℕ, ∀ {α : Type*} (W : SimpleGraph α), (∀ w, wordGraph w ⊑ W) →
      ¬ (W ⊑ chainGraph g ∧ W ⊑ H) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Fin 5 → V)
  let All : ℕ → Set (List Bool × List V) := fun t => ⋃ ψ ∈ e ⁻¹' Set.Iic t, wordContinuations H ψ t
  have hAll : ∀ t, (All t).Finite := fun t =>
    ((Set.finite_Iic t).preimage he.injOn).biUnion fun ψ _ => finite_wordContinuations hH ψ t
  refine ⟨fun t => (All t).ncard + 1, ?_⟩
  set g : ℕ → ℕ := fun t => (All t).ncard + 1 with hg
  rintro α W hW ⟨⟨a⟩, ⟨b⟩⟩
  let θ : ∀ w, Copy (wordGraph w) W := fun w => (hW w).some
  -- the start of the copy of `wordGraph w` in `H`
  let ψ : (ℕ → Bool) → Fin 5 → V := fun w i => b (θ w i)
  obtain ⟨w, hw⟩ := exists_word_avoiding (fun n => {w | e (ψ w) = n}) (by
    intro n u hn
    by_contra! hcon
    -- every continuation of `u` of length `g |u|` is spelled by a word in `A n`
    have hy : ∀ y : List.Vector Bool (g u.length), ∃ w, pref w (u ++ y.1).length = u ++ y.1 ∧
        e (ψ w) = n := fun y => hcon y.1 (by rw [y.2]; exact Nat.succ_pos _)
    choose w hw1 hw2 using hy
    have hu : ∀ y, pref (w y) u.length = u ∧
        pref (fun i => w y (u.length + i)) (g u.length) = y.1 := by
      intro y
      have h1 := hw1 y
      rw [List.length_append, y.2, pref_add] at h1
      exact List.append_inj h1 (by simp)
    let F : List.Vector Bool (g u.length) → List Bool × List V := fun y =>
      (u, (List.range (size u)).map fun x => b (θ (w y) x))
    have hF : ∀ y, F y ∈ All u.length := by
      intro y
      refine Set.mem_biUnion (x := ψ (w y)) (by simpa [hw2 y] using hn) ⟨rfl, _, ?_, fun _ => rfl, rfl⟩
      have h1 := emb_pref (b.comp (θ (w y))) u.length
      rw [(hu y).1] at h1
      exact h1
    have hinj : Function.Injective F := by
      intro y y' hyy
      have h1 := (Prod.mk.inj hyy).2
      have h2 : ∀ x < size u, θ (w y) x = θ (w y') x := fun x hx =>
        b.injective (List.map_inj_left.1 h1 x (List.mem_range.2 hx))
      -- the copies in `chainGraph g`
      have h3 : ∀ y, Emb (pos (u ++ pref (fun i => w y (u.length + i)) (g u.length + 3)))
          (size (u ++ pref (fun i => w y (u.length + i)) (g u.length + 3))) (chainGraph g)
          fun x => a (θ (w y) x) := by
        intro y
        have h4 := emb_pref (a.comp (θ (w y))) (u.length + (g u.length + 3))
        rw [pref_add, (hu y).1] at h4
        exact h4
      have h5 := commitment (by simp) (by simp) (h3 y) (h3 y') fun x hx => by rw [h2 x hx]
      have h6 : ∀ y, (pref (fun i => w y (u.length + i)) (g u.length + 3)).take (g u.length) = y.1 := by
        intro y
        rw [pref_add, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
          (hu y).2]
      rw [h6, h6] at h5
      exact Subtype.ext h5
    have hcard : Fintype.card (List.Vector Bool (g u.length)) ≤ (All u.length).ncard := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard_of_injOn F (fun y _ => hF y) hinj.injOn (hAll _)
    rw [card_vector, Fintype.card_bool] at hcard
    have := Nat.lt_two_pow_self (n := g u.length)
    simp only [hg] at this hcard
    omega)
  exact hw _ rfl

end LeastPlanarUniversal
