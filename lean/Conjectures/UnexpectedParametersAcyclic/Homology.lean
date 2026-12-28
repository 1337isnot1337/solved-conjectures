import Conjectures.UnexpectedParametersAcyclic.Defs

/-!
# Exactness of the chain complex of a simplicial complex

The signs of the boundary map can be any system `ε` with the property `Inc`. Families of faces are
sets `D` of finite sets that contain all subsets of their members, including the empty set.
-/

namespace UnexpectedParametersAcyclic

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

/-- The properties of the signs that give a chain complex. -/
structure Inc (ε : V → Finset V → K) : Prop where
  ne : ∀ v s, v ∉ s → ε v s ≠ 0
  anti : ∀ u v s, u ≠ v → u ∉ s → v ∉ s →
    ε v s * ε u (insert v s) + ε u s * ε v (insert u s) = 0

omit [Fintype V] in
theorem inc_orderSign (o : LinearOrder V) : Inc (orderSign K o) := by
  let := o
  refine ⟨fun v s _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), ?_⟩
  have key : ∀ u v : V, ∀ s : Finset V, u < v → u ∉ s → v ∉ s →
      orderSign K o v s * orderSign K o u (insert v s) +
        orderSign K o u s * orderSign K o v (insert u s) = 0 := by
    intro u v s h hu hv
    have h1 : #{x ∈ insert v s | x < u} = #{x ∈ s | x < u} := by
      rw [filter_insert, ite_eq_right (not_lt.mpr h.le)]
    have h2 : #{x ∈ insert u s | x < v} = #{x ∈ s | x < v} + 1 := by
      rw [filter_insert, ite_eq_left h, card_insert_of_notMem (by simp [hu])]
    have e1 : orderSign K o u (insert v s) = orderSign K o u s := by
      simp only [orderSign]; convert congrArg ((-1 : K) ^ ·) h1
    have e2 : orderSign K o v (insert u s) = orderSign K o v s * (-1) := by
      simp only [orderSign]; rw [← pow_succ]; convert congrArg ((-1 : K) ^ ·) h2
    rw [e1, e2]; ring
  intro u v s huv hu hv
  rcases lt_or_gt_of_ne huv with h | h
  · exact key u v s h hu hv
  · rw [add_comm]; exact key v u s h hv hu

theorem boundary_apply (ε : V → Finset V → K) (f : Finset V → K) (s : Finset V) :
    boundary ε f s = ∑ v ∈ sᶜ, ε v s * f (insert v s) := rfl

/-! ### The boundary and one vertex -/

/-- The part of a chain on the faces that contain `v`, as a chain on the link of `v`. -/
def lkPart (ε : V → Finset V → K) (v : V) (f : Finset V → K) (s : Finset V) : K :=
  if v ∈ s then 0 else ε v s * f (insert v s)

/-- The cone with apex `v` over a chain. -/
def conePart (ε : V → Finset V → K) (v : V) (g : Finset V → K) (s : Finset V) : K :=
  if v ∈ s then (ε v (s.erase v))⁻¹ * g (s.erase v) else 0

/-- The part of a chain on the faces that do not contain `v`. -/
def freePart (v : V) (f : Finset V → K) (s : Finset V) : K := if v ∈ s then 0 else f s

variable {ε : V → Finset V → K}

omit [Fintype V] in
theorem freePart_add (hε : Inc ε) (v : V) (f : Finset V → K) :
    freePart v f + conePart ε v (lkPart ε v f) = f := by
  funext s
  by_cases h : v ∈ s
  · simp [freePart, conePart, lkPart, h, insert_erase h,
      inv_mul_cancel_left₀ (hε.ne v _ (notMem_erase v s))]
  · simp [freePart, conePart, h]

theorem boundary_free {v : V} {g : Finset V → K} (hg : ∀ s, v ∈ s → g s = 0) :
    ∀ s, v ∈ s → boundary ε g s = 0 := fun s hs => by
  rw [boundary_apply]
  exact sum_eq_zero fun u _ => by rw [hg _ (mem_insert_of_mem hs), mul_zero]

/-- The boundary of a cone. -/
theorem boundary_conePart (hε : Inc ε) {v : V} {g : Finset V → K} (hg : ∀ s, v ∈ s → g s = 0) :
    boundary ε (conePart ε v g) = g - conePart ε v (boundary ε g) := by
  funext s
  rw [Pi.sub_apply, boundary_apply]
  by_cases h : v ∈ s
  · rw [hg s h, zero_sub, conePart, ite_eq_left h, boundary_apply, mul_sum, ← sum_neg_distrib]
    have hc : (s.erase v)ᶜ = insert v sᶜ := by ext x; by_cases x = v <;> simp_all
    rw [hc, sum_insert (by simpa using h), hg _ (mem_insert_self _ _), mul_zero, mul_zero, neg_zero,
      zero_add]
    refine sum_congr rfl fun u hu => ?_
    have hus : u ∉ s := by simpa using hu
    have huv : u ≠ v := fun e => hus (e ▸ h)
    rw [conePart, ite_eq_left (mem_insert_of_mem h), erase_insert_of_ne huv]
    have ha := hε.anti u v (s.erase v) huv (fun h' => hus (mem_of_mem_erase h')) (notMem_erase v s)
    rw [insert_erase h] at ha
    have h1 := hε.ne v _ (notMem_erase v s)
    have h2 := hε.ne v (insert u (s.erase v)) (by simp [huv.symm])
    field_simp
    linear_combination (g (insert u (s.erase v))) * ha
  · rw [conePart, ite_eq_right h, sub_zero, sum_eq_single v]
    · rw [conePart, ite_eq_left (mem_insert_self _ _), erase_insert h,
        mul_inv_cancel_left₀ (hε.ne v s h)]
    · intro u _ huv
      rw [conePart, ite_eq_right (by simp [huv.symm, h]), mul_zero]
    · simp [h]

theorem lkPart_boundary (hε : Inc ε) (v : V) (f : Finset V → K) :
    lkPart ε v (boundary ε f) = - boundary ε (lkPart ε v f) := by
  funext s
  rw [Pi.neg_apply]
  by_cases h : v ∈ s
  · rw [boundary_free (v := v) (fun t ht => by simp [lkPart, ht]) s h, lkPart,
      ite_eq_left h, neg_zero]
  · rw [lkPart, ite_eq_right h, boundary_apply, boundary_apply, mul_sum, ← sum_neg_distrib]
    have hc : sᶜ = insert v (insert v s)ᶜ := by ext x; by_cases x = v <;> simp_all
    rw [hc, sum_insert (by simp)]
    rw [lkPart, ite_eq_left (mem_insert_self _ _), mul_zero, neg_zero, zero_add]
    refine sum_congr rfl fun u hu => ?_
    have hu' : u ≠ v ∧ u ∉ s := by simpa using hu
    rw [lkPart, ite_eq_right (by simp [hu'.1.symm, h]), insert_comm u v]
    linear_combination (f (insert v (insert u s))) * hε.anti u v s hu'.1 hu'.2 h

theorem lkPart_cycle (hε : Inc ε) (v : V) {z : Finset V → K} (h0 : boundary ε z = 0) :
    boundary ε (lkPart ε v z) = 0 := by
  have h := lkPart_boundary hε v z
  rw [h0] at h
  refine neg_eq_zero.mp (h.symm.trans ?_)
  funext s; simp [lkPart]

/-- The composition of two boundary maps is zero. -/
theorem boundary_boundary (hε : Inc ε) (f : Finset V → K) :
    boundary ε (boundary ε f) = 0 := by
  funext s
  rw [boundary_apply, Pi.zero_apply]
  simp only [boundary_apply, mul_sum]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨v, u⟩ h
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h
    simp only
    rw [insert_comm u v]
    linear_combination (f (insert v (insert u s))) * hε.anti u v s h.2.1 h.2.2 h.1
  · rintro ⟨v, u⟩ h _ he
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h
    exact h.2.1 (by simpa using congrArg Sigma.fst he)
  · rintro ⟨v, u⟩ h
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h ⊢
    exact ⟨h.2.2, fun e => h.2.1 e.symm, h.1⟩
  · rintro ⟨v, u⟩ _; rfl

/-! ### Independence of the signs -/

omit [Fintype V] in
theorem exists_scaling {ε' : V → Finset V → K} (hε : Inc ε) (hε' : Inc ε') (n : ℕ) :
    ∃ c : Finset V → K, (∀ s, c s ≠ 0) ∧
      ∀ s v, v ∉ s → #s < n → ε' v s * c (insert v s) = c s * ε v s := by
  induction n with
  | zero => exact ⟨fun _ => 1, fun _ => one_ne_zero, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    let c' : Finset V → K := fun t => if ht : #t = n + 1 then
      let w := (card_pos.mp (by omega : 0 < #t)).choose
      c (t.erase w) * ε w (t.erase w) * (ε' w (t.erase w))⁻¹ else c t
    refine ⟨c', fun t => ?_, fun s v hv hs => ?_⟩
    · by_cases ht : #t = n + 1
      · simp only [c', dite_eq_left ht]
        exact mul_ne_zero (mul_ne_zero (hc _) (hε.ne _ _ (notMem_erase _ _)))
          (inv_ne_zero (hε'.ne _ _ (notMem_erase _ _)))
      · simp only [c', dite_eq_right ht]; exact hc t
    · have hs' : c' s = c s := by simp only [c']; rw [dite_eq_right (by omega)]
      rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h' | h'
      · have : c' (insert v s) = c (insert v s) := by
          simp only [c']; rw [dite_eq_right (by rw [card_insert_of_notMem hv]; omega)]
        rw [this]; exact h s v hv h'
      · have hcard : #(insert v s) = n + 1 := by rw [card_insert_of_notMem hv, h']
        have hw := (card_pos.mp (by omega : 0 < #(insert v s))).choose_spec
        simp only [c', dite_eq_left hcard]
        generalize (card_pos.mp (by omega : 0 < #(insert v s))).choose = w at hw ⊢
        by_cases hwv : w = v
        · subst hwv
          rw [erase_insert hv]
          have := hε'.ne w s hv
          field_simp
        · have hws : w ∈ s := (mem_insert.mp hw).resolve_left hwv
          rw [erase_insert_of_ne (Ne.symm hwv)]
          have hv0 : v ∉ s.erase w := fun h => hv (mem_of_mem_erase h)
          have hw0 := notMem_erase w s
          have hlt : #(s.erase w) < n := by
            rw [card_erase_of_mem hws]; have := card_pos.mpr ⟨w, hws⟩; omega
          have h1 := h _ v hv0 hlt
          have h2 := h _ w hw0 hlt
          have a1 := hε.anti w v _ hwv hw0 hv0
          have a2 := hε'.anti w v _ hwv hw0 hv0
          rw [insert_erase hws] at h2 a1 a2
          have n1 := hε'.ne w (insert v (s.erase w)) (by simp [hwv])
          have n2 := hε'.ne w _ hw0
          have n3 := hε'.ne v _ hv0
          have n4 := hε.ne w _ hw0
          have n5 := hε.ne v _ hv0
          have n6 := hε'.ne v s hv
          rw [← mul_assoc, ← div_eq_mul_inv, eq_comm, ← sub_eq_zero]
          have e1 : c (insert v (s.erase w)) =
              c (s.erase w) * ε v (s.erase w) / ε' v (s.erase w) := by
            rw [eq_div_iff n3, mul_comm]; exact h1
          have e2 : c s = c (s.erase w) * ε w (s.erase w) / ε' w (s.erase w) := by
            rw [eq_div_iff n2, mul_comm]; exact h2
          have e3 : ε v s = - (ε v (s.erase w) * ε w (insert v (s.erase w))) / ε w (s.erase w) := by
            rw [eq_div_iff n4]; linear_combination a1
          have e4 : ε' v s =
              - (ε' v (s.erase w) * ε' w (insert v (s.erase w))) / ε' w (s.erase w) := by
            rw [eq_div_iff n2]; linear_combination a2
          rw [e1, e2, e3, e4]
          field_simp
          ring

/-- Exactness does not depend on the signs. -/
theorem ExactAt.congr_sign {ε' : V → Finset V → K} (hε : Inc ε) (hε' : Inc ε')
    {D : Set (Finset V)} {j : ℕ} (h : ExactAt ε D j) : ExactAt ε' D j := by
  obtain ⟨c, hc, hcs⟩ := exists_scaling hε hε' (Fintype.card V + 1)
  have key : ∀ f, boundary ε' (c * f) = c * boundary ε f := fun f => by
    funext s
    rw [Pi.mul_apply, boundary_apply, boundary_apply, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [Pi.mul_apply, ← mul_assoc, hcs s v (by simpa using hv) (Nat.lt_succ_of_le (card_le_univ s)),
      mul_assoc]
  intro f hf h0
  have hff : c * (c⁻¹ * f) = f := by funext s; simp [mul_inv_cancel_left₀ (hc s)]
  obtain ⟨g, hg, hgf⟩ := h (c⁻¹ * f) (fun s hs => hf s fun h => hs (by simp [h])) (by
    rw [← hff, key] at h0
    funext s
    simpa [hc s] using congrFun h0 s)
  exact ⟨c * g, fun s hs => hg s fun h => hs (by simp [h]), by rw [key, hgf, hff]⟩

/-- One order of the vertices is enough to test that the homology vanishes. -/
theorem homologyVanishes_iff (Δ : PreAbstractSimplicialComplex V) (j : ℕ) (hε : Inc ε) :
    HomologyVanishes K Δ j ↔ ExactAt ε {s | HollebenSkeletonQuestions.IsFace Δ s} j := by
  refine ⟨fun h => ?_, fun h o => h.congr_sign hε (inc_orderSign o)⟩
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact (h o).congr_sign (inc_orderSign o) hε

/-! ### Deletion of a vertex -/

/-- The faces of `D` without `v`. -/
def del (D : Set (Finset V)) (v : V) : Set (Finset V) := {s | s ∈ D ∧ v ∉ s}

/-- The link of `σ` in `D`. -/
def lnk (D : Set (Finset V)) (σ : Finset V) : Set (Finset V) := {τ | Disjoint τ σ ∧ τ ∪ σ ∈ D}

omit [Fintype V] in
theorem mem_lnk_singleton {D : Set (Finset V)} {v : V} {s : Finset V} :
    s ∈ lnk D {v} ↔ v ∉ s ∧ insert v s ∈ D := by
  rw [lnk, Set.mem_ofPred_eq, disjoint_singleton_right, insert_eq, union_comm]

/-- The family contains the subsets of its members. -/
def Down (D : Set (Finset V)) : Prop := ∀ s ∈ D, ∀ t ⊆ s, t ∈ D

omit [Fintype V] in
theorem Down.link {D : Set (Finset V)} (hD : Down D) (σ : Finset V) : Down (lnk D σ) :=
  fun _ hs _ hts => ⟨hs.1.mono_left hts, hD _ hs.2 _ (union_subset_union_left hts)⟩

omit [Fintype V] in
theorem lkPart_isChainOn {D : Set (Finset V)} {j : ℕ} {f : Finset V → K} (v : V)
    (hf : IsChainOn D (j + 1) f) : IsChainOn (lnk D {v}) j (lkPart ε v f) := fun s hs => by
  by_cases h : v ∈ s
  · simp [lkPart, h] at hs
  · rw [lkPart, ite_eq_right h] at hs
    obtain ⟨h1, h2⟩ := hf _ (right_ne_zero_of_mul hs)
    rw [card_insert_of_notMem h] at h2
    exact ⟨mem_lnk_singleton.mpr ⟨h, h1⟩, by omega⟩

omit [Fintype V] in
theorem conePart_isChainOn {D : Set (Finset V)} {j : ℕ} {g : Finset V → K} (v : V)
    (hg : IsChainOn (lnk D {v}) j g) : IsChainOn D (j + 1) (conePart ε v g) := fun s hs => by
  by_cases h : v ∈ s
  · rw [conePart, ite_eq_left h] at hs
    obtain ⟨h1, h2⟩ := hg _ (right_ne_zero_of_mul hs)
    have h3 := (mem_lnk_singleton.mp h1).2
    rw [insert_erase h] at h3
    exact ⟨h3, by rw [← h2, card_erase_add_one h]⟩
  · simp [conePart, h] at hs

omit [Fintype V] in
theorem IsChainOn.lnk_free {D : Set (Finset V)} {j : ℕ} {g : Finset V → K} {v : V}
    (hg : IsChainOn (lnk D {v}) j g) (s : Finset V) (h : v ∈ s) : g s = 0 := by
  by_contra h'
  exact (mem_lnk_singleton.mp (hg s h').1).1 h

omit [Fintype V] [DecidableEq V] in
theorem IsChainOn.add {D : Set (Finset V)} {j : ℕ} {f g : Finset V → K} (hf : IsChainOn D j f)
    (hg : IsChainOn D j g) : IsChainOn D j (f + g) := fun s hs => by
  by_cases h : f s = 0
  · exact hg s fun h' => hs (by simp [h, h'])
  · exact hf s h

omit [Fintype V] [DecidableEq V] in
theorem IsChainOn.neg {D : Set (Finset V)} {j : ℕ} {f : Finset V → K} (hf : IsChainOn D j f) :
    IsChainOn D j (-f) := fun s hs => hf s fun h => hs (by simp [h])

/-- If the homology of the faces without `v` vanishes, and the homology of the link of `v` vanishes
one dimension lower, then the homology of `D` vanishes. -/
theorem ExactAt.of_del_lnk (hε : Inc ε) {D : Set (Finset V)} (hD : Down D) {v : V} {i : ℕ}
    (h1 : ExactAt ε (del D v) (i + 1)) (h2 : ExactAt ε (lnk D {v}) i) : ExactAt ε D (i + 1) := by
  intro z hz h0
  have hl := lkPart_cycle hε v h0
  obtain ⟨w, hw, hwz⟩ := h2 _ (lkPart_isChainOn v hz) hl
  have hc := boundary_conePart hε hw.lnk_free
  rw [hwz] at hc
  have hz' : z + boundary ε (conePart ε v w) = freePart v z + w := by
    rw [hc]; nth_rw 1 [← freePart_add hε v z]; abel
  obtain ⟨g, hg, hgz⟩ := h1 (freePart v z + w) (by
    refine IsChainOn.add (fun s hs => ?_) fun s hs => ?_
    · by_cases h : v ∈ s
      · simp [freePart, h] at hs
      · rw [freePart, ite_eq_right h] at hs
        exact ⟨⟨(hz s hs).1, h⟩, (hz s hs).2⟩
    · obtain ⟨h3, h4⟩ := hw s hs
      obtain ⟨h5, h6⟩ := mem_lnk_singleton.mp h3
      exact ⟨⟨hD _ h6 _ (subset_insert _ _), h5⟩, h4⟩) (by
    rw [← hz', map_add, h0, boundary_boundary hε, add_zero])
  refine ⟨g + -conePart ε v w, IsChainOn.add (fun s hs => ⟨(hg s hs).1.1, (hg s hs).2⟩)
    (conePart_isChainOn v hw).neg, ?_⟩
  rw [map_add, map_neg, hgz, ← hz', add_neg_cancel_right]

/-- The homology of a cone vanishes. -/
theorem exactAt_cone (hε : Inc ε) {D : Set (Finset V)} {v : V} (hv : ∀ s ∈ D, insert v s ∈ D)
    (j : ℕ) : ExactAt ε D j := by
  intro z hz h0
  have hl := lkPart_cycle hε v h0
  have hf : ∀ s, v ∈ s → freePart v z s = 0 := fun s h => by simp [freePart, h]
  have h1 : boundary ε (freePart v z) = - lkPart ε v z := by
    have h2 := congrArg (boundary ε) (freePart_add hε v z)
    rw [h0, map_add, boundary_conePart hε (fun s h => by simp [lkPart, h]), hl] at h2
    have h3 : conePart ε v (0 : Finset V → K) = 0 := by funext s; simp [conePart]
    rw [h3, sub_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2
  refine ⟨conePart ε v (freePart v z), conePart_isChainOn v fun s hs => ?_, ?_⟩
  · by_cases h : v ∈ s
    · simp [freePart, h] at hs
    · rw [freePart, ite_eq_right h] at hs
      exact ⟨mem_lnk_singleton.mpr ⟨h, hv _ (hz s hs).1⟩, (hz s hs).2⟩
  · rw [boundary_conePart hε hf, h1]
    nth_rw 3 [← freePart_add hε v z]
    funext s
    by_cases h : v ∈ s <;> simp [conePart, h]

/-- The homology in dimension `-1` vanishes if there is a vertex. -/
theorem exactAt_zero (hε : Inc ε) {D : Set (Finset V)} {v : V} (hv : {v} ∈ D) :
    ExactAt ε D 0 := by
  intro z hz _
  have hz0 : ∀ s, v ∈ s → z s = 0 := fun s hs => by
    by_contra h
    have := (hz s h).2
    rw [card_eq_zero] at this
    simp [this] at hs
  have hb : boundary ε z = 0 := by
    funext s
    rw [boundary_apply]
    refine sum_eq_zero fun u _ => ?_
    by_contra h
    exact insert_ne_empty u s (card_eq_zero.mp (hz _ (right_ne_zero_of_mul h)).2)
  refine ⟨conePart ε v z, conePart_isChainOn v fun s hs => ?_, ?_⟩
  · have h1 := card_eq_zero.mp (hz s hs).2
    subst h1
    exact ⟨mem_lnk_singleton.mpr ⟨by simp, by simpa using hv⟩, rfl⟩
  · rw [boundary_conePart hε hz0, hb]
    funext s; simp [conePart]

/-- If the homology in dimension `0` vanishes, a set of vertices that is closed under adjacency and
contains one vertex contains all vertices. -/
theorem ExactAt.connected (hε : Inc ε) {D : Set (Finset V)} (h : ExactAt ε D 1) {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v, {u, v} ∈ D → v ∈ S) {r w : V} (hr : r ∈ S) (hrD : {r} ∈ D)
    (hw : {w} ∈ D) : w ∈ S := by
  by_contra hwS
  have hrw : r ≠ w := fun e => hwS (e ▸ hr)
  let f : Finset V → K := Pi.single {r} (ε r ∅)⁻¹ - Pi.single {w} (ε w ∅)⁻¹
  have hs1 : ∀ s, #s ≠ 1 → f s = 0 := fun s hs => by
    have h1 : s ≠ {r} := fun e => hs (by simp [e])
    have h2 : s ≠ {w} := fun e => hs (by simp [e])
    simp [f, h1, h2]
  obtain ⟨g, hg, hgf⟩ := h f (fun s hs => by
      by_cases h1 : s = {r}
      · subst h1; exact ⟨hrD, card_singleton r⟩
      · by_cases h2 : s = {w}
        · subst h2; exact ⟨hw, card_singleton w⟩
        · simp [f, h1, h2] at hs) (by
      funext s
      rw [boundary_apply, Pi.zero_apply]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · have e : ∀ v, ε v ∅ * f (insert v ∅) =
            (if v = r then 1 else 0) - (if v = w then 1 else 0) := fun v => by
          have := hε.ne v ∅ (notMem_empty v)
          by_cases h1 : v = r
          · subst h1; simp [f, hrw, this]
          · by_cases h2 : v = w
            · subst h2; simp [f, h1, this]
            · simp [f, h1, h2]
        rw [sum_congr rfl fun v _ => e v]; simp
      · refine sum_eq_zero fun v hv => ?_
        rw [hs1, mul_zero]
        rw [card_insert_of_notMem (by simpa using hv)]
        have := card_pos.mpr hs
        omega)
  let g' : Finset V → K := fun s => if s ⊆ S then g s else 0
  have key : boundary ε (boundary ε g') ∅ = 0 := by rw [boundary_boundary hε]; rfl
  have hb : ∀ v, boundary ε g' {v} = if v ∈ S then f {v} else 0 := fun v => by
    rw [← hgf, boundary_apply, boundary_apply]
    split_ifs with hv
    · refine sum_congr rfl fun u _ => ?_
      by_cases hz : g (insert u {v}) = 0
      · simp [g', hz]
      · have hu : u ∈ S := hS v hv u (by rw [pair_comm]; exact (hg _ hz).1)
        simp [g', insert_subset_iff, hu, hv]
    · refine sum_eq_zero fun u _ => ?_
      simp [g', insert_subset_iff, hv]
  rw [boundary_apply] at key
  have e : ∀ v, ε v ∅ * boundary ε g' (insert v ∅) = if v = r then 1 else 0 := fun v => by
    have hne := hε.ne v ∅ (notMem_empty v)
    rw [insert_empty_eq, hb]
    by_cases h1 : v = r
    · subst h1; simp [f, hr, hrw, hne]
    · by_cases h2 : v = w
      · subst h2; simp [hwS, h1]
      · simp [f, h1, h2]
  rw [sum_congr rfl fun v _ => e v] at key
  simp at key

end UnexpectedParametersAcyclic
