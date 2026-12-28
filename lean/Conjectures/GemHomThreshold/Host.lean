import Conjectures.GemHomThreshold.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The graphs `G_{k,N}` of the lower bound

The construction of Proposition 2 of the written proof, its order, its minimum degree, the proof
that it is gem-free, and the proof that it has no homomorphism to a gem-free graph on fewer than
`3k` vertices.
-/

namespace GemHomThreshold

open Finset

/-! ## Arcs -/

/-- The index `r ∈ {0, 1, 2}` of the arc `I^θ_r` that contains the type `x < 3k`, for `θ < k`. -/
def arc (k θ x : ℕ) : ℕ :=
  if x < θ then 2 else if x < θ + k then 0 else if x < θ + 2 * k then 1 else 2

theorem arc_lt (k θ x : ℕ) : arc k θ x < 3 := by
  unfold arc; split_ifs <;> omega

/-- `arc k θ x = r` says that `x` lies in `I^θ_r = {θ + rk, …, θ + rk + k - 1}` modulo `3k`. -/
theorem arc_eq_iff {k θ x r : ℕ} (hθ : θ < k) (hx : x < 3 * k) (hr : r < 3) :
    arc k θ x = r ↔ ∃ t < k, x = (θ + r * k + t) % (3 * k) := by
  constructor
  · intro h
    refine ⟨if x < θ then x + 3 * k - θ - r * k else x - θ - r * k, ?_, ?_⟩
    · unfold arc at h
      interval_cases r <;> split_ifs at h ⊢ <;> omega
    · unfold arc at h
      by_cases hxθ : x < θ
      · have : r = 2 := by simpa [hxθ] using h.symm
        subst this
        rw [ite_eq_left hxθ, show θ + 2 * k + (x + 3 * k - θ - 2 * k) = x + 3 * k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · rw [ite_eq_right hxθ, show θ + r * k + (x - θ - r * k) = x by
          interval_cases r <;> split_ifs at h <;> omega, Nat.mod_eq_of_lt hx]
  · rintro ⟨t, ht, h⟩
    by_cases hlt : θ + r * k + t < 3 * k
    · rw [Nat.mod_eq_of_lt hlt] at h
      unfold arc
      interval_cases r <;> split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by interval_cases r <;> omega)] at h
      unfold arc
      interval_cases r <;> split_ifs <;> omega

/-- Two different types lie in different arcs for some `θ`. -/
theorem exists_arc_ne {k x x' : ℕ} (hx : x < 3 * k) (hx' : x' < 3 * k) (hne : x ≠ x') :
    ∃ θ < k, arc k θ x ≠ arc k θ x' := by
  wlog hlt : x < x' generalizing x x'
  · obtain ⟨θ, h, h'⟩ := this hx' hx hne.symm (by omega)
    exact ⟨θ, h, h'.symm⟩
  by_cases h : arc k (x' % k) x = arc k (x' % k) x'
  · have hk : 0 < k := by omega
    have hm := Nat.mod_lt x' hk
    have hd := Nat.div_add_mod x' k
    have hq : x' / k < 3 := (Nat.div_lt_iff_lt_mul hk).2 hx'
    generalize x' % k = θ at *
    generalize x' / k = q at *
    have hxk : x < k := by
      unfold arc at h
      interval_cases q <;> split_ifs at h <;> omega
    refine ⟨x, hxk, ?_⟩
    rw [show arc k x x = 0 by unfold arc; split_ifs <;> omega]
    unfold arc at h ⊢
    interval_cases q <;> split_ifs at h ⊢ <;> omega
  · exact ⟨_, Nat.mod_lt _ (by omega), h⟩

/-! ## The graph -/

/-- The vertices of `G_{k,N}`. The Boolean tells the two 9-cycles for one `θ` apart: `false` is
`j = 1` and `true` is `j = 2`. An edge of a 9-cycle is given by its first end `i`; its ends are
`i` and `i + 1`. -/
inductive HV (k N : ℕ) : Type
  /-- The set `A`. -/
  | a : Fin (2 * k * N) → HV k N
  /-- The set `B`; the first coordinate is the type. -/
  | b : Fin (3 * k) → Fin N → HV k N
  /-- The vertex `v_i` of the cycle `C^{θ,j}`. -/
  | v : Fin k → Bool → Fin 9 → HV k N
  /-- The vertex `y_{θ,e,e'}`. -/
  | y : Fin k → Fin 9 → Fin 9 → HV k N
  /-- The vertex `z_{θ,e,e'}`. -/
  | z : Fin k → Fin 9 → Fin 9 → HV k N
  deriving DecidableEq

variable {k N : ℕ}

/-- The vertex set as a disjoint union. -/
def HV.equivSum : HV k N ≃ Fin (2 * k * N) ⊕ (Fin (3 * k) × Fin N) ⊕ (Fin k × Bool × Fin 9) ⊕
    (Fin k × Fin 9 × Fin 9) ⊕ (Fin k × Fin 9 × Fin 9) where
  toFun
    | .a i => .inl i
    | .b x i => .inr (.inl (x, i))
    | .v θ j i => .inr (.inr (.inl (θ, j, i)))
    | .y θ e e' => .inr (.inr (.inr (.inl (θ, e, e'))))
    | .z θ e e' => .inr (.inr (.inr (.inr (θ, e, e'))))
  invFun
    | .inl i => .a i
    | .inr (.inl (x, i)) => .b x i
    | .inr (.inr (.inl (θ, j, i))) => .v θ j i
    | .inr (.inr (.inr (.inl (θ, e, e')))) => .y θ e e'
    | .inr (.inr (.inr (.inr (θ, e, e')))) => .z θ e e'
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

instance : Fintype (HV k N) := Fintype.ofEquiv _ HV.equivSum.symm

/-- The order of `G_{k,N}`. -/
theorem HV.card_eq : Fintype.card (HV k N) = 5 * k * N + 180 * k := by
  rw [Fintype.card_congr HV.equivSum]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The adjacency relation of `G_{k,N}`. -/
def hostAdj : HV k N → HV k N → Prop
  | .a _, .b _ _ => True
  | .b _ _, .a _ => True
  | .a _, .y _ _ _ => True
  | .y _ _ _, .a _ => True
  | .a _, .z _ _ _ => True
  | .z _ _ _, .a _ => True
  | .b x _, .v θ _ i => arc k θ x ≠ i % 3
  | .v θ _ i, .b x _ => arc k θ x ≠ i % 3
  | .v θ j i, .v θ' j' i' => θ = θ' ∧ j = j' ∧ (SimpleGraph.cycleGraph 9).Adj i i'
  | .y θ e _, .v θ' j i => θ = θ' ∧ j = false ∧ (i = e ∨ i = e + 1)
  | .v θ' j i, .y θ e _ => θ = θ' ∧ j = false ∧ (i = e ∨ i = e + 1)
  | .z θ _ e', .v θ' j i => θ = θ' ∧ j = true ∧ (i = e' ∨ i = e' + 1)
  | .v θ' j i, .z θ _ e' => θ = θ' ∧ j = true ∧ (i = e' ∨ i = e' + 1)
  | .y θ e e', .z θ' f f' => θ = θ' ∧ e = f ∧ e' = f'
  | .z θ' f f', .y θ e e' => θ = θ' ∧ e = f ∧ e' = f'
  | _, _ => False

/-- The graph `G_{k,N}` of Proposition 2. -/
def host (k N : ℕ) : SimpleGraph (HV k N) where
  Adj := hostAdj
  symm := ⟨by
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp only [hostAdj] at h ⊢ <;>
      first | exact h | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨by rintro (_ | _ | _ | _ | _) h <;> simp [hostAdj] at h⟩

theorem host_adj (x y : HV k N) : (host k N).Adj x y ↔ hostAdj x y := Iff.rfl

/-! ## Minimum degree -/

theorem host_degree [DecidableRel (host k N).Adj] (u : HV k N) :
    2 * k * N ≤ (host k N).degree u := by
  have key : ∀ g : Fin (2 * k) × Fin N → HV k N, Function.Injective g →
      (∀ t, (host k N).Adj u (g t)) → 2 * k * N ≤ (host k N).degree u := by
    intro g hg hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc 2 * k * N = (univ.image g).card := by
          rw [card_image_of_injective _ hg, card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin]
      _ ≤ _ := card_le_card fun x hx => by
          obtain ⟨t, -, rfl⟩ := mem_image.1 hx
          simpa using hadj t
  have keyA : (∀ i, (host k N).Adj u (.a i)) → 2 * k * N ≤ (host k N).degree u := by
    intro h
    refine key (fun t => .a (finProdFinEquiv t)) (fun s t hst => ?_) fun t => h _
    exact finProdFinEquiv.injective (HV.a.inj hst)
  rcases u with i | ⟨x, i⟩ | ⟨θ, j, i⟩ | ⟨θ, e, e'⟩ | ⟨θ, e, e'⟩
  · refine key (fun t => .b ⟨t.1, by omega⟩ t.2) (fun s t hst => ?_) fun t => trivial
    simp only [HV.b.injEq, Fin.mk.injEq] at hst
    exact Prod.ext (Fin.ext hst.1) hst.2
  · exact keyA fun _ => trivial
  · obtain ⟨c, hci⟩ : ∃ c, c = (i : ℕ) % 3 := ⟨_, rfl⟩
    have hc : c < 3 := by omega
    obtain ⟨m, hm⟩ : ∃ m, m = (θ : ℕ) := ⟨_, rfl⟩
    have hθ : m < k := hm ▸ θ.2
    let g : ℕ → ℕ := fun t =>
      if m + (c + 1) * k + t < 3 * k then m + (c + 1) * k + t else m + (c + 1) * k + t - 3 * k
    have hg1 : ∀ t < 2 * k, g t < 3 * k ∧ arc k m (g t) ≠ c := by
      intro t ht
      simp only [g]
      unfold arc
      clear hci
      interval_cases c <;> split_ifs <;> omega
    have hg2 : ∀ s < 2 * k, ∀ t < 2 * k, g s = g t → s = t := by
      intro s hs t ht h
      simp only [g] at h
      clear hci
      interval_cases c <;> split_ifs at h <;> omega
    refine key (fun t => .b ⟨g t.1, (hg1 _ t.1.2).1⟩ t.2) (fun s t hst => ?_)
      fun t => show arc k θ (g t.1) ≠ (i : ℕ) % 3 from hm ▸ hci ▸ (hg1 _ t.1.2).2
    simp only [HV.b.injEq, Fin.mk.injEq] at hst
    exact Prod.ext (Fin.ext (hg2 _ s.1.2 _ t.1.2 hst.1)) hst.2
  · exact keyA fun _ => trivial
  · exact keyA fun _ => trivial

theorem host_minDegree [DecidableRel (host k N).Adj] (hk : 0 < k) :
    2 * k * N ≤ (host k N).minDegree := by
  have : Nonempty (HV k N) := ⟨.v ⟨0, hk⟩ false 0⟩
  exact SimpleGraph.le_minDegree_of_forall_le_degree _ _ host_degree

/-! ## The graph is gem-free -/

theorem cyc_adj {i j : Fin 9} : (SimpleGraph.cycleGraph 9).Adj i j ↔ i = j + 1 ∨ j = i + 1 := by
  revert i j; decide

/-- Of three consecutive vertices of a 9-cycle one is not adjacent to a given vertex of `B`. -/
theorem cyc_mod {i j l : Fin 9} {c : ℕ} (hc : c < 3) (hj : (SimpleGraph.cycleGraph 9).Adj i j)
    (hl : (SimpleGraph.cycleGraph 9).Adj i l) (h1 : c ≠ i % 3) (h2 : c ≠ j % 3)
    (h3 : c ≠ l % 3) : j = l := by
  have key : ∀ i j l : Fin 9, ∀ c : Fin 3, (i = j + 1 ∨ j = i + 1) → (i = l + 1 ∨ l = i + 1) →
      (c : ℕ) ≠ i % 3 → (c : ℕ) ≠ j % 3 → (c : ℕ) ≠ l % 3 → j = l := by decide
  exact key i j l ⟨c, hc⟩ (cyc_adj.1 hj) (cyc_adj.1 hl) h1 h2 h3

/-- A 9-cycle has no triangle. -/
theorem cyc_triangle : ∀ {i j l : Fin 9}, (SimpleGraph.cycleGraph 9).Adj i j →
    (SimpleGraph.cycleGraph 9).Adj i l → ¬ (SimpleGraph.cycleGraph 9).Adj j l := by
  simp only [cyc_adj]; decide

/-- An end of an edge has only one neighbour among the ends of that edge. -/
theorem cyc_edge : ∀ {e i j l : Fin 9}, (SimpleGraph.cycleGraph 9).Adj i j →
    (SimpleGraph.cycleGraph 9).Adj i l → (j = e ∨ j = e + 1) → (l = e ∨ l = e + 1) →
    (i = e ∨ i = e + 1) → j = l := by
  simp only [cyc_adj]; decide

/-- Every edge inside a neighbourhood has an end with no other neighbour there. -/
theorem host_leaf {w q r : HV k N} (hq : (host k N).Adj w q) (hr : (host k N).Adj w r)
    (hqr : (host k N).Adj q r) :
    (∀ p, (host k N).Adj w p → (host k N).Adj p q → p = r) ∨
      ∀ s, (host k N).Adj w s → (host k N).Adj r s → s = q := by
  have hcyc := fun i j : Fin 9 => (SimpleGraph.cycleGraph 9).adj_comm i j
  rcases w with i | ⟨x, i⟩ | ⟨θ, j, i⟩ | ⟨θ, e, e'⟩ | ⟨θ, e, e'⟩ <;>
    rcases q with i₁ | ⟨x₁, i₁⟩ | ⟨θ₁, j₁, i₁⟩ | ⟨θ₁, e₁, e₁'⟩ | ⟨θ₁, e₁, e₁'⟩ <;>
    rcases r with i₂ | ⟨x₂, i₂⟩ | ⟨θ₂, j₂, i₂⟩ | ⟨θ₂, e₂, e₂'⟩ | ⟨θ₂, e₂, e₂'⟩ <;>
    simp only [host_adj, hostAdj] at hq hr hqr
  all_goals
    first
    | (exfalso; grind [cyc_triangle])
    | (left
       rintro (i₃ | ⟨x₃, i₃⟩ | ⟨θ₃, j₃, i₃⟩ | ⟨θ₃, e₃, e₃'⟩ | ⟨θ₃, e₃, e₃'⟩) h1 h2 <;>
         simp only [host_adj, hostAdj] at h1 h2 <;> grind [cyc_mod, cyc_edge, arc_lt])
    | (right
       rintro (i₃ | ⟨x₃, i₃⟩ | ⟨θ₃, j₃, i₃⟩ | ⟨θ₃, e₃, e₃'⟩ | ⟨θ₃, e₃, e₃'⟩) h1 h2 <;>
         simp only [host_adj, hostAdj] at h1 h2 <;> grind [cyc_mod, cyc_edge, arc_lt])

theorem host_free : gem.Free (host k N) := by
  rw [gem_free_iff]
  rintro ⟨w, p, q, r, s, hp, hq, hr, hs, hpq, hqr, hrs, hpr, hqs, -⟩
  rcases host_leaf hq hr hqr with h | h
  · exact hpr (h p hp hpq)
  · exact hqs (h s hs hrs).symm

/-! ## There is no small gem-free image -/

/-- In a gem-free graph `F`, a closed walk of length 9 inside `N(β)` covers a triangle that is a
component of `F[N(β)]`. -/
theorem exists_triangle {X : Type*} {F : SimpleGraph X} (hF : gem.Free F) {β : X} (c : Fin 9 → X)
    (hc : ∀ i, F.Adj β (c i)) (hcyc : ∀ i, F.Adj (c i) (c (i + 1))) :
    ∃ T : Set X, (∀ x ∈ T, F.Adj β x) ∧ (∀ i, c i ∈ T) ∧
      (∀ x ∈ T, ∀ y, F.Adj β y → F.Adj x y → y ∈ T) ∧
      ∃ f g h, F.Adj f g ∧ F.Adj g h ∧ F.Adj f h ∧ T = {f, g, h} := by
  let N := F.neighborSet β
  let φ : SimpleGraph.cycleGraph 9 →g F.induce N :=
    ⟨fun i => ⟨c i, hc i⟩, fun {i j} h => by
      rcases cyc_adj.1 h with rfl | rfl
      · exact (hcyc _).symm
      · exact hcyc _⟩
  have h4 := (gem_free_iff_neighborSet F).1 hF β
  let p := (SimpleGraph.cycleGraph.cycle 6).map φ
  obtain ⟨⟨f, g, h, hfg, hgh, hfh, hS⟩, -⟩ := lemma_one_odd_walk h4 p
    (by simp only [p, SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle]; decide)
  set C := ((F.induce N).connectedComponentMk (φ 0)) with hC
  refine ⟨Subtype.val '' C.supp, ?_, ?_, ?_, f, g, h, hfg, hgh, hfh, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · intro i
    refine ⟨φ i, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hC, SimpleGraph.ConnectedComponent.eq]
    exact (SimpleGraph.preconnected_cycleGraph i 0).map φ
  · rintro _ ⟨x, hx, rfl⟩ y hy hxy
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx, SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.Adj.reachable (G := F.induce N) (u := ⟨y, hy⟩) hxy.symm
  · rw [hS]; simp [Set.image_insert_eq]

/-- A 9-cycle has no proper colouring with two colours. -/
theorem nine_odd : ∀ s : Fin 9 → Bool, ∃ i, s i = s (i + 1) := by
  intro s
  by_contra! h
  have h' : ∀ i, s i = !s (i + 1) := fun i => Bool.eq_not.2 (h i)
  have h0 := h' 0
  rw [h' (0 + 1), h' (0 + 1 + 1), h' (0 + 1 + 1 + 1), h' (0 + 1 + 1 + 1 + 1),
    h' (0 + 1 + 1 + 1 + 1 + 1), h' (0 + 1 + 1 + 1 + 1 + 1 + 1),
    h' (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1), h' (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)] at h0
  simp only [Bool.not_not, Fin.isValue, Fin.reduceAdd] at h0
  simp at h0

/-- The Claim in the proof of Proposition 2: for some edge of the 9-cycle, every vertex adjacent to
`α` and to the images of both ends of this edge equals `β`. -/
theorem claim {X : Type*} {F : SimpleGraph X} (hF : gem.Free F) {α β : X} (hαβ : F.Adj β α)
    (c : Fin 9 → X) (hc : ∀ i, F.Adj β (c i)) (hcyc : ∀ i, F.Adj (c i) (c (i + 1))) :
    ∃ i, ∀ ω, F.Adj ω α → F.Adj ω (c i) → F.Adj ω (c (i + 1)) → ω = β := by
  classical
  obtain ⟨T, hTβ, hcT, hTc, f, g, h, hfg, hgh, hfh, hT⟩ := exists_triangle hF c hc hcyc
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ α ∧ c (i + 1) ≠ α := by
    obtain ⟨i, hi⟩ := nine_odd fun i => decide (c i = α)
    refine ⟨i, ?_⟩
    have h1 := (hcyc i).ne
    by_cases h2 : c i = α <;> by_cases h3 : c (i + 1) = α <;> simp_all
  refine ⟨i, fun ω hωα h1 h2 => ?_⟩
  by_contra hωβ
  -- the third vertex of the triangle
  obtain ⟨t, ht, ht1, ht2, hall⟩ : ∃ t ∈ T, F.Adj (c i) t ∧ F.Adj (c (i + 1)) t ∧
      ∀ x ∈ T, x = c i ∨ x = c (i + 1) ∨ x = t := by
    have hi1 := hcT i
    have hi2 := hcT (i + 1)
    have hne := (hcyc i).ne
    rw [hT] at hi1 hi2 ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi1 hi2 ⊢
    have := hfg.symm
    have := hgh.symm
    have := hfh.symm
    grind
  by_cases hωt : ω = t
  · subst hωt
    rcases hall α (hTc _ ht α hαβ hωα) with e | e | e
    · exact hi.1 e.symm
    · exact hi.2 e.symm
    · exact hωα.ne e.symm
  · exact (gem_free_iff F).1 hF ⟨c i, ω, c (i + 1), t, β, h1.symm, hcyc i, ht1, (hc i).symm, h2,
      ht2, (hTβ t ht).symm, hωt, (hc (i + 1)).ne', hωβ⟩

/-- `G_{k,N}` has no homomorphism to a gem-free graph on fewer than `3k` vertices. -/
theorem host_no_small_image (hN : 0 < N) {X : Type*} [Fintype X] {F : SimpleGraph X}
    (hF : gem.Free F) (hX : Fintype.card X < 3 * k) : IsEmpty (host k N →g F) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨x, x', hxx, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin (3 * k) => φ (.b x ⟨0, hN⟩)) (by simpa using hX)
  obtain ⟨θ, hθ, harc⟩ := exists_arc_ne x.2 x'.2 (fun e => hxx (Fin.ext e))
  have hk : 0 < k := by omega
  let α := φ (.a ⟨0, by positivity⟩)
  set β := φ (.b x ⟨0, hN⟩) with hβ
  have hβα : F.Adj β α := φ.map_adj (show (host k N).Adj _ _ from trivial)
  have hc : ∀ j i, F.Adj β (φ (.v ⟨θ, hθ⟩ j i)) := by
    intro j i
    by_cases h : arc k θ x = (i : ℕ) % 3
    · rw [hφ]
      exact φ.map_adj (show arc k θ x' ≠ (i : ℕ) % 3 from fun e => harc (h.trans e.symm))
    · exact φ.map_adj (show arc k θ x ≠ (i : ℕ) % 3 from h)
  have hcyc : ∀ j i, F.Adj (φ (.v ⟨θ, hθ⟩ j i)) (φ (.v ⟨θ, hθ⟩ j (i + 1))) := fun j i =>
    φ.map_adj (show (host k N).Adj _ _ from ⟨rfl, rfl, cyc_adj.2 (.inr rfl)⟩)
  obtain ⟨e, he⟩ := claim hF hβα _ (hc false) (hcyc false)
  obtain ⟨e', he'⟩ := claim hF hβα _ (hc true) (hcyc true)
  have hy : φ (.y ⟨θ, hθ⟩ e e') = β := he _ (φ.map_adj (show (host k N).Adj _ _ from trivial))
    (φ.map_adj (show (host k N).Adj _ _ from ⟨rfl, rfl, .inl rfl⟩))
    (φ.map_adj (show (host k N).Adj _ _ from ⟨rfl, rfl, .inr rfl⟩))
  have hz : φ (.z ⟨θ, hθ⟩ e e') = β := he' _ (φ.map_adj (show (host k N).Adj _ _ from trivial))
    (φ.map_adj (show (host k N).Adj _ _ from ⟨rfl, rfl, .inl rfl⟩))
    (φ.map_adj (show (host k N).Adj _ _ from ⟨rfl, rfl, .inr rfl⟩))
  have : F.Adj (φ (.y ⟨θ, hθ⟩ e e')) (φ (.z ⟨θ, hθ⟩ e e')) :=
    φ.map_adj (show (host k N).Adj _ _ from ⟨rfl, rfl, rfl⟩)
  exact this.ne (hy.trans hz.symm)

end GemHomThreshold
