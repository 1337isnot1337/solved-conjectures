import Conjectures.GemHomThreshold.Host
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-!
# The VC-dimension of `G_{k,N}` is at most 10

A shattered set has at most 1, 3, 2 and 4 elements in `A`, `B`, `Y ∪ Z` and `V`.
`Shat` and `graphVCDim_le` are the same as in `Conjectures.K123HomThreshold`.
-/

namespace GemHomThreshold

open Finset

/-- Every subset of `T` is cut out of `T` by a neighbourhood. -/
def Shat {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ S ⊆ T, ∃ u, ∀ z ∈ T, G.Adj u z ↔ z ∈ S

theorem Shat.mono {V : Type*} {G : SimpleGraph V} {T T' : Finset V} (h : Shat G T) (hT : T' ⊆ T) :
    Shat G T' := fun S hS => by
  obtain ⟨u, hu⟩ := h S (hS.trans hT)
  exact ⟨u, fun z hz => hu z (hT hz)⟩

theorem graphVCDim_le {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : ∀ T, Shat G T → T.card ≤ d) : graphVCDim G ≤ d := by
  classical
  unfold graphVCDim Finset.vcDim
  refine Finset.sup_le fun T hT => h T fun S hS => ?_
  obtain ⟨_, hu, hS'⟩ := mem_shatterer.1 hT hS
  obtain ⟨u, -, rfl⟩ := mem_image.1 hu
  refine ⟨u, fun z hz => ?_⟩
  rw [← hS']
  simp [hz]

variable {k N : ℕ}

/-- No neighbourhood separates two vertices of `A`. -/
theorem shat_a {T : Finset (HV k N)} (hT : Shat (host k N) T)
    (h : ∀ u ∈ T, ∃ i, u = .a i) : T.card ≤ 1 := by
  rw [card_le_one]
  intro u hu u' hu'
  by_contra hne
  obtain ⟨w, hw⟩ := hT {u} (by simpa using hu)
  have h1 := (hw u hu).2 (by simp)
  have h2 := mt (hw u' hu').1 (by simpa using Ne.symm hne)
  obtain ⟨i, rfl⟩ := h u hu
  obtain ⟨i', rfl⟩ := h u' hu'
  rcases w with _ | _ | _ | _ | _ <;> simp [host_adj, hostAdj] at h1 h2

/-- No arc contains the second and the fourth of four types but not the first and the third. -/
theorem arc_four {k θ x₁ x₂ x₃ x₄ c : ℕ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (h1 : arc k θ x₁ ≠ c) (h2 : arc k θ x₂ = c) (h3 : arc k θ x₃ ≠ c) (h4 : arc k θ x₄ = c) :
    False := by
  unfold arc at *
  split_ifs at * <;> omega

/-- In `B` a shattered set has at most three elements. -/
theorem shat_b {T : Finset (HV k N)} (hT : Shat (host k N) T)
    (h : ∀ u ∈ T, ∃ x i, u = .b x i) : T.card ≤ 3 := by
  classical
  by_contra! hcard
  -- the type of a vertex
  let τ : HV k N → ℕ := fun u => match u with
    | .b x _ => x
    | _ => 0
  have hadj : ∀ w, ∀ u ∈ T, ∀ u' ∈ T, τ u = τ u' → ((host k N).Adj w u ↔ (host k N).Adj w u') := by
    intro w u hu u' hu' he
    obtain ⟨x, i, rfl⟩ := h u hu
    obtain ⟨x', i', rfl⟩ := h u' hu'
    have : x = x' := Fin.ext he
    subst this
    rcases w with _ | _ | _ | _ | _ <;> simp [host_adj, hostAdj]
  have hinj : Set.InjOn τ T := by
    intro u hu u' hu' he
    by_contra hne
    obtain ⟨w, hw⟩ := hT {u} (by simpa using hu)
    have h1 := (hw u hu).2 (by simp)
    exact hne (mem_singleton.1 ((hw u' hu').1 ((hadj w u hu u' hu' he).1 h1))).symm
  obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq (n := 4) (s := T.image τ)
    (by rw [card_image_of_injOn hinj]; omega)
  let f := P.orderEmbOfFin hPc
  have hf : ∀ i, ∃ u ∈ T, τ u = f i := fun i => mem_image.1 (hP (P.orderEmbOfFin_mem hPc i))
  choose g hgT hg using hf
  have hlt : ∀ i j, i < j → τ (g i) < τ (g j) := fun i j hij => by
    rw [hg, hg]; exact f.strictMono hij
  obtain ⟨w, hw⟩ := hT {g 0, g 2} (by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hgT 0
    · rw [mem_singleton.1 hx]; exact hgT 2)
  have hne : ∀ i j, i < j → g i ≠ g j := fun i j hij e => (hlt i j hij).ne (congrArg τ e)
  have h0 := (hw _ (hgT 0)).2 (by simp)
  have h2 := (hw _ (hgT 2)).2 (by simp)
  have h1 := mt (hw _ (hgT 1)).1 (by
    simp [(hne 0 1 (by decide)).symm, hne 1 2 (by decide)])
  have h3 := mt (hw _ (hgT 3)).1 (by
    simp [(hne 0 3 (by decide)).symm, (hne 2 3 (by decide)).symm])
  have l1 := hlt 0 1 (by decide)
  have l2 := hlt 1 2 (by decide)
  have l3 := hlt 2 3 (by decide)
  obtain ⟨x0, i0, e0⟩ := h _ (hgT 0)
  obtain ⟨x1, i1, e1⟩ := h _ (hgT 1)
  obtain ⟨x2, i2, e2⟩ := h _ (hgT 2)
  obtain ⟨x3, i3, e3⟩ := h _ (hgT 3)
  rw [e0] at h0 l1
  rw [e1] at h1 l1 l2
  rw [e2] at h2 l2 l3
  rw [e3] at h3 l3
  rcases w with _ | _ | ⟨θ, j, i⟩ | _ | _ <;>
    simp only [host_adj, hostAdj, not_true_eq_false, ne_eq, not_not] at h0 h1 h2 h3
  exact arc_four l1 l2 l3 h0 h1 h2 h3

/-- In `Y ∪ Z` a shattered set has at most two elements: three of them would give three edges of a
9-cycle, any two of which have a common vertex off the third. -/
theorem shat_yz {T : Finset (HV k N)} (hT : Shat (host k N) T)
    (h : ∀ u ∈ T, ∃ θ e e', u = .y θ e e' ∨ u = .z θ e e') : T.card ≤ 2 := by
  classical
  by_contra! hcard
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hcard
  obtain ⟨w₁, hw₁⟩ := hT {a, b} (by simp [insert_subset_iff, ha, hb])
  obtain ⟨w₂, hw₂⟩ := hT {a, c} (by simp [insert_subset_iff, ha, hc])
  obtain ⟨w₃, hw₃⟩ := hT {b, c} (by simp [insert_subset_iff, hb, hc])
  have a1 := (hw₁ a ha).2 (by simp)
  have b1 := (hw₁ b hb).2 (by simp)
  have c1 := mt (hw₁ c hc).1 (by simp [hac.symm, hbc.symm])
  have a2 := (hw₂ a ha).2 (by simp)
  have b2 := mt (hw₂ b hb).1 (by simp [hab.symm, hbc])
  have c2 := (hw₂ c hc).2 (by simp)
  have a3 := mt (hw₃ a ha).1 (by simp [hab, hac])
  have b3 := (hw₃ b hb).2 (by simp)
  have c3 := (hw₃ c hc).2 (by simp)
  clear hw₁ hw₂ hw₃
  -- a vertex adjacent to exactly two of the three lies in `V`
  have key : ∀ {w p q r : HV k N}, p ∈ T → q ∈ T → r ∈ T → p ≠ q → (host k N).Adj w p →
      (host k N).Adj w q → ¬ (host k N).Adj w r → ∃ θ j i, w = .v θ j i := by
    intro w p q r hp hq hr hne h1 h2 h3
    obtain ⟨_, _, _, rfl | rfl⟩ := h p hp <;> obtain ⟨_, _, _, rfl | rfl⟩ := h q hq <;>
      obtain ⟨_, _, _, rfl | rfl⟩ := h r hr <;> rcases w with _ | _ | _ | _ | _ <;>
      simp only [host_adj, hostAdj, not_true_eq_false] at h1 h2 h3 <;>
      first | exact ⟨_, _, _, rfl⟩ | (exfalso; grind)
  obtain ⟨θ₁, j₁, i₁, rfl⟩ := key ha hb hc hab a1 b1 c1
  obtain ⟨θ₂, j₂, i₂, rfl⟩ := key ha hc hb hac a2 c2 b2
  obtain ⟨θ₃, j₃, i₃, rfl⟩ := key hb hc ha hbc b3 c3 a3
  obtain ⟨_, _, _, rfl | rfl⟩ := h a ha <;> obtain ⟨_, _, _, rfl | rfl⟩ := h b hb <;>
    obtain ⟨_, _, _, rfl | rfl⟩ := h c hc <;>
    simp only [host_adj, hostAdj] at a1 b1 c1 a2 b2 c2 a3 b3 c3 <;> grind

/-- The first type at which the adjacency to `v_i` may change, for `c = i % 3`. -/
def lo (k θ c : ℕ) : ℕ := if c = 1 then θ + k else θ

/-- The second type at which the adjacency to `v_i` may change, for `c = i % 3`. -/
def hi (k θ c : ℕ) : ℕ := if c = 0 then θ + k else θ + 2 * k

theorem arc_succ {k θ c x : ℕ} (hθ : θ < k) (hc : c < 3) (h1 : x + 1 ≠ lo k θ c)
    (h2 : x + 1 ≠ hi k θ c) : arc k θ (x + 1) ≠ c ↔ arc k θ x ≠ c := by
  unfold lo at h1
  unfold hi at h2
  unfold arc
  interval_cases c <;> simp at h1 h2 <;> split_ifs <;> omega

/-- The trace of a vertex of `B` of type `x` on `V`, for all natural numbers `x`. -/
def seen (x : ℕ) : HV k N → Prop
  | .v θ _ i => arc k θ x ≠ i % 3
  | _ => False

/-- The types at which the adjacency to the vertex may change. -/
def jumps : HV k N → Finset ℕ
  | .v θ _ i => {lo k θ (i % 3), hi k θ (i % 3)}
  | _ => ∅

open Classical in
/-- The vertices of `B` have at most `2s + 1` different traces on a set of `s` vertices. -/
theorem card_traces (T : Finset (HV k N)) (P : Finset (Finset (HV k N)))
    (hP : ∀ S ∈ P, ∃ x, S = T.filter (seen x)) : P.card ≤ 2 * T.card + 1 := by
  let D := T.biUnion jumps
  have hD : D.card ≤ 2 * T.card := by
    rw [mul_comm]
    refine card_biUnion_le_card_mul _ _ _ fun u _ => ?_
    rcases u with _ | _ | _ | _ | _ <;> simp [jumps, card_le_two]
  have hmem : ∀ x : ℕ, T.filter (seen x) ∈ insert (T.filter (seen 0))
      (D.image fun d => T.filter (seen d)) := by
    intro x
    induction x with
    | zero => exact mem_insert_self _ _
    | succ x ih =>
      by_cases hx : x + 1 ∈ D
      · exact mem_insert_of_mem (mem_image_of_mem _ hx)
      · convert ih using 1
        refine filter_congr fun u hu => ?_
        have hu' : x + 1 ∉ jumps u := fun e => hx (mem_biUnion.2 ⟨u, hu, e⟩)
        rcases u with _ | _ | ⟨θ, j, i⟩ | _ | _ <;> simp only [seen]
        simp only [jumps, mem_insert, mem_singleton, not_or] at hu'
        exact arc_succ θ.2 (Nat.mod_lt _ (by norm_num)) hu'.1 hu'.2
  calc P.card ≤ (insert (T.filter (seen 0)) (D.image fun d => T.filter (seen d))).card :=
        card_le_card fun S hS => by obtain ⟨x, rfl⟩ := hP S hS; exact hmem x
    _ ≤ (D.image fun d => T.filter (seen d)).card + 1 := card_insert_le _ _
    _ ≤ D.card + 1 := by gcongr; exact card_image_le
    _ ≤ _ := by omega

/-- In `V` a shattered set has at most four elements. -/
theorem shat_v {T : Finset (HV k N)} (hT : Shat (host k N) T)
    (h : ∀ u ∈ T, ∃ θ j i, u = .v θ j i) : T.card ≤ 4 := by
  classical
  by_contra! hcard
  obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (n := 5) (s := T) (by omega)
  replace hT := hT.mono hT'
  replace h := fun u hu => h u (hT' hu)
  clear hcard hT'
  have key : ∀ S ⊆ T', 3 ≤ S.card → ∃ x, S = T'.filter (seen x) := by
    intro S hS hS3
    obtain ⟨w, hw⟩ := hT S hS
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.1 hS3
    have p1 := (hw p (hS hp)).2 hp
    have q1 := (hw q (hS hq)).2 hq
    have r1 := (hw r (hS hr)).2 hr
    obtain ⟨x, i, rfl⟩ : ∃ x i, w = .b x i := by
      obtain ⟨_, _, _, rfl⟩ := h p (hS hp)
      obtain ⟨_, _, _, rfl⟩ := h q (hS hq)
      obtain ⟨_, _, _, rfl⟩ := h r (hS hr)
      rcases w with _ | _ | _ | _ | _ <;> simp only [host_adj, hostAdj, cyc_adj] at p1 q1 r1
      · exact ⟨_, _, rfl⟩
      all_goals exfalso; grind
    refine ⟨x, ?_⟩
    ext u
    rw [mem_filter]
    constructor
    · intro hu
      have := (hw u (hS hu)).2 hu
      obtain ⟨_, _, _, rfl⟩ := h u (hS hu)
      exact ⟨hS hu, this⟩
    · rintro ⟨hu, hs⟩
      refine (hw u hu).1 ?_
      obtain ⟨_, _, _, rfl⟩ := h u hu
      exact hs
  have h1 := card_traces T' (T'.powersetCard 3 ∪ T'.powersetCard 4) (by
    intro S hS
    rcases mem_union.1 hS with hS | hS <;> rw [mem_powersetCard] at hS
    · exact key S hS.1 hS.2.ge
    · exact key S hS.1 (by omega))
  rw [card_union_of_disjoint (by
    rw [disjoint_left]
    intro S h3 h4
    rw [mem_powersetCard] at h3 h4
    omega), card_powersetCard, card_powersetCard, hc] at h1
  revert h1
  decide

/-- The graph `G_{k,N}` has VC-dimension at most 10. -/
theorem host_vcDim (k N : ℕ) : graphVCDim (host k N) ≤ 10 := by
  classical
  refine graphVCDim_le fun T hT => ?_
  let part : HV k N → Fin 4 := fun u => match u with
    | .a _ => 0
    | .b _ _ => 1
    | .y _ _ _ => 2
    | .z _ _ _ => 2
    | .v _ _ _ => 3
  have hp : ∀ i, Shat (host k N) (T.filter fun u => part u = i) := fun i =>
    hT.mono (filter_subset _ _)
  have h0 := shat_a (hp 0) fun u hu => by
    have := (mem_filter.1 hu).2
    rcases u with _ | _ | _ | _ | _ <;> simp [part] at this ⊢
  have h1 := shat_b (hp 1) fun u hu => by
    have := (mem_filter.1 hu).2
    rcases u with _ | _ | _ | _ | _ <;> simp [part] at this ⊢
  have h2 := shat_yz (hp 2) fun u hu => by
    have := (mem_filter.1 hu).2
    rcases u with _ | _ | _ | _ | _ <;> simp [part] at this ⊢
  have h3 := shat_v (hp 3) fun u hu => by
    have := (mem_filter.1 hu).2
    rcases u with _ | _ | _ | _ | _ <;> simp [part] at this ⊢
  have hsum := card_eq_sum_card_fiberwise (f := part) (s := T) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _)
  rw [Fin.sum_univ_four] at hsum
  omega

end GemHomThreshold
