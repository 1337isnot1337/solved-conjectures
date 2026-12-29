import Conjectures.EdgeCriticalTreeTriples.Core
import Conjectures.EdgeCriticalTreeTriples.Example

/-!
# Copies of the expanded double broom around two dominating vertices
-/

namespace EdgeCriticalTreeTriples

open Finset

section
variable {V : Type*}

/-- The vertices of a list of pairs. -/
def flat (L : List (V × V)) : List V := L.flatMap fun e => [e.1, e.2]

@[simp] lemma flat_nil : flat ([] : List (V × V)) = [] := rfl

@[simp] lemma flat_cons (e : V × V) (L : List (V × V)) : flat (e :: L) = e.1 :: e.2 :: flat L := rfl

lemma length_flat (L : List (V × V)) : (flat L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons e L ih => simp [ih]; ring

/-- The positions of the vertices of the tree in the list used in `broom`. -/
def broomPos : Fin 14 → Fin 27 := ![0, 2, 4, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25]

/-- The positions of the private vertices, attached to the child. -/
def broomPriv : Fin 14 → Fin 27 := ![0, 1, 3, 5, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]

/-- A copy given by an expanded path with five disjoint link pairs at each end. -/
theorem broom [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {p c₀ a c₁ b c₂ q : V}
    {L L' : List (V × V)} (hL : L.length = 5) (hL' : L'.length = 5)
    (hnd : ([p, c₀, a, c₁, b, c₂, q] ++ (flat L ++ flat L')).Nodup)
    (h₀ : {p, a, c₀} ∈ H) (h₁ : {a, b, c₁} ∈ H) (h₂ : {b, q, c₂} ∈ H)
    (hp : ∀ e ∈ L, {p, e.1, e.2} ∈ H) (hq : ∀ e ∈ L', {q, e.1, e.2} ∈ H) :
    ContainsExpansion doubleBroom H := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, rfl⟩ : ∃ a b c d e, L = [a, b, c, d, e] := by
    match L, hL with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, rfl⟩ : ∃ a b c d e, L' = [a, b, c, d, e] := by
    match L', hL' with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  have hinj := List.nodup_iff_injective_get.1 hnd
  set F : Fin 27 → V := List.get ([p, c₀, a, c₁, b, c₂, q] ++
    (flat [e₁, e₂, e₃, e₄, e₅] ++ flat [f₁, f₂, f₃, f₄, f₅])) with hF
  have i1 : Function.Injective broomPos := by decide
  have i2 : ∀ a b, a ≠ 0 → b ≠ 0 → broomPriv a = broomPriv b → a = b := by decide
  have i3 : ∀ a, a ≠ 0 → ∀ b, broomPriv a ≠ broomPos b := by decide
  refine containsExpansion_of_parent 0 broomParent (by decide) (F ∘ broomPos) (F ∘ broomPriv)
    (hinj.comp i1) (fun a b ha hb h => i2 a b ha hb (hinj h)) (fun a ha b h => i3 a ha b (hinj h)) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp hq
  intro b hb
  fin_cases b
  · exact absurd rfl hb
  · exact h₀
  · exact h₁
  · exact h₂
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2.1
  · exact hp.2.2.2.2
  · exact hq.1
  · exact hq.2.1
  · exact hq.2.2.1
  · exact hq.2.2.2.1
  · exact hq.2.2.2.2

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {M : ℕ} {W Y : Finset V}

/-- A fresh partner of a good vertex. -/
lemma Dominated.fresh {d : ℕ} (hY : Dominated H M W Y d) {y : V} (hy : y ∈ Y) (S : List V)
    (hS : S.length < d) : ∃ y' ∈ Y, y' ∉ S ∧ (y, y') ∈ full H W := by
  have h1 : #S.toFinset < #{z ∈ Y | (y, z) ∈ full H W} :=
    lt_of_le_of_lt (List.toFinset_card_le S) (lt_of_lt_of_le hS (hY.deg y hy))
  obtain ⟨y', h2, h3⟩ := exists_mem_notMem_of_card_lt_card h1
  exact ⟨y', (mem_filter.1 h2).1, by simpa using h3, (mem_filter.1 h2).2⟩

/-- A fresh good vertex. -/
lemma Dominated.fresh₀ {d : ℕ} (hY : Dominated H M W Y d) (S : List V)
    (hS : S.length < d) : ∃ y ∈ Y, y ∉ S := by
  have h1 : #S.toFinset < #Y :=
    lt_of_le_of_lt (List.toFinset_card_le S) (lt_of_lt_of_le hS hY.card)
  obtain ⟨y', h2, h3⟩ := exists_mem_notMem_of_card_lt_card h1
  exact ⟨y', h2, by simpa using h3⟩

/-- Fresh disjoint link pairs at a dominating vertex. -/
lemma Dominated.leaves {d : ℕ} (hH : IsTripleSystem H) (hY : Dominated H M W Y d) {w : V}
    (hw : w ∈ W) (k : ℕ) :
    ∀ S : List V, S.length + 2 * k < d → ∃ L : List (V × V), L.length = k ∧ (flat L).Nodup ∧
      (∀ v ∈ flat L, v ∉ S) ∧ (∀ v ∈ flat L, v ∈ Y) ∧ ∀ e ∈ L, {w, e.1, e.2} ∈ H := by
  induction k with
  | zero => exact fun S _ => ⟨[], rfl, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    obtain ⟨y, hy, hyS⟩ := hY.fresh₀ S (by omega)
    obtain ⟨y', hy', hyS', hf⟩ := hY.fresh hy S (by omega)
    have h := mem_full.1 hf w hw
    have hne := (triple_ne hH h).1
    obtain ⟨L, h1, h2, h3, h4, h5⟩ := ih (y :: y' :: S) (by simp only [List.length_cons]; omega)
    refine ⟨(y, y') :: L, by simp [h1], ?_, ?_, ?_, ?_⟩
    · have := fun h => h3 y h (by simp)
      have := fun h => h3 y' h (by simp)
      simp_all
    · intro v hv
      simp only [flat_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact hyS
      · exact hyS'
      · exact fun h => h3 v hv (by simp [h])
    · intro v hv
      simp only [flat_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      exacts [hy, hy', h4 v hv]
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · have e1 : ({w, y, y'} : Finset V) = {y, y', w} := by
          rw [Finset.insert_comm, Finset.pair_comm]
        rw [e1]; exact h
      · exact h5 e he

/-- No expanded path from a dominating vertex to a good vertex avoiding the other one. -/
theorem no_path (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32) {w w' : V}
    (hw : w ∈ W) (hw' : w' ∈ W) (hne : w ≠ w') {x c y x' : V} (h1 : {w, x, c} ∈ H)
    (h2 : {x, y, x'} ∈ H) (hy : y ∈ Y) (hx : x ∉ W) (hc : c ∉ W) (hx' : x' ∉ W) (hcx : c ≠ x')
    (hcy : c ≠ y) : False := by
  have hyW := hY.notMem y hy
  obtain ⟨y', hy', hyS, hf⟩ := hY.fresh hy [w, c, x, x', y, w'] (by simp)
  have t1 := triple_ne hfree.1 h1
  have t2 := triple_ne hfree.1 h2
  obtain ⟨L, a1, a2, a3, a4, a5⟩ := hY.leaves hfree.1 hw 5 [w, c, x, x', y, y', w'] (by simp)
  obtain ⟨L', b1, b2, b3, b4, b5⟩ := hY.leaves hfree.1 hw' 5
    ([w, c, x, x', y, y', w'] ++ flat L) (by simp [length_flat, a1])
  refine hfree.2 (broom (p := w) (c₀ := c) (a := x) (c₁ := x') (b := y) (c₂ := y') (q := w')
    a1 b1 ?_ h1 h2 ?_ a5 b5)
  · rw [← List.append_assoc]
    refine List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨?_, a2, ?_⟩, b2, ?_⟩
    · have n1 : ∀ v, v ∉ W → v ≠ w ∧ v ≠ w' := fun v hv =>
        ⟨fun h => hv (h ▸ hw), fun h => hv (h ▸ hw')⟩
      have := n1 _ hx
      have := n1 _ hc
      have := n1 _ hx'
      have := n1 _ hyW
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hyS
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      grind
    · exact fun v h h' => a3 v h' h
    · exact fun v h h' => b3 v h' h
  · have := mem_full.1 hf w' hw'
    rwa [Finset.pair_comm]

/-- Six disjoint link pairs off `W` at a vertex off `W` cannot use a good vertex. -/
theorem no_star (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32) {w w' : V}
    (hw : w ∈ W) (hw' : w' ∈ W) (hne : w ≠ w') {x y p : V} (h1 : {x, y, p} ∈ H) (hy : y ∈ Y)
    (hx : x ∉ W) (hp : p ∉ W) {L : List (V × V)} (hL : L.length = 5) (hnd : (flat L).Nodup)
    (hLW : ∀ v ∈ flat L, v ∉ W ∧ v ≠ x ∧ v ≠ y ∧ v ≠ p) (hLH : ∀ e ∈ L, {x, e.1, e.2} ∈ H) :
    False := by
  have hyW := hY.notMem y hy
  obtain ⟨y', hy', hyS, hf⟩ := hY.fresh hy ([x, p, y, w, w'] ++ flat L)
    (by simp [length_flat, hL])
  obtain ⟨y'', hy'', hyS', hf'⟩ := hY.fresh hy' ([x, p, y, w, y', w'] ++ flat L)
    (by simp [length_flat, hL])
  have t1 := triple_ne hfree.1 h1
  obtain ⟨L', b1, b2, b3, b4, b5⟩ := hY.leaves hfree.1 hw' 5
    ([x, p, y, w, y', y'', w'] ++ flat L) (by simp [length_flat, hL])
  refine hfree.2 (broom (p := x) (c₀ := p) (a := y) (c₁ := w) (b := y') (c₂ := y'') (q := w')
    hL b1 ?_ h1 (mem_full.1 hf w hw) ?_ hLH b5)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hyS hyS'
    rw [← List.append_assoc]
    refine List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨?_, hnd, ?_⟩, b2, ?_⟩
    · have n1 : ∀ v, v ∉ W → v ≠ w ∧ v ≠ w' := fun v hv =>
        ⟨fun h => hv (h ▸ hw), fun h => hv (h ▸ hw')⟩
      have := n1 _ hx
      have := n1 _ hp
      have := n1 _ hyW
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      grind
    · intro v h h'
      have := hLW v h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [this.2.1 rfl, this.2.2.2 rfl, this.2.2.1 rfl, this.1 hw, hyS.2 h', hyS'.2 h',
        this.1 hw']
    · exact fun v h h' => b3 v h' h
  · have := mem_full.1 hf' w' hw'
    rwa [Finset.pair_comm]

/-- Five disjoint link pairs off `W` at a good vertex give a copy. -/
theorem no_good_star (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32) {w w' : V}
    (hw : w ∈ W) (hw' : w' ∈ W) (hne : w ≠ w') {y : V} (hy : y ∈ Y)
    {L : List (V × V)} (hL : L.length = 5) (hnd : (flat L).Nodup)
    (hLW : ∀ v ∈ flat L, v ∉ W ∧ v ≠ y) (hLH : ∀ e ∈ L, {y, e.1, e.2} ∈ H) : False := by
  have hyW := hY.notMem y hy
  obtain ⟨y₁, hy₁, s₁, f₁⟩ := hY.fresh hy ([y, w, w'] ++ flat L) (by simp [length_flat, hL])
  obtain ⟨y₂, hy₂, s₂⟩ := hY.fresh₀ ([y, w, w', y₁] ++ flat L) (by simp [length_flat, hL])
  obtain ⟨y₃, hy₃, s₃, f₃⟩ := hY.fresh hy₂ ([y, w, w', y₁, y₂] ++ flat L)
    (by simp [length_flat, hL])
  obtain ⟨y₄, hy₄, s₄, f₄⟩ := hY.fresh hy₂ ([y, w, w', y₁, y₂, y₃] ++ flat L)
    (by simp [length_flat, hL])
  obtain ⟨L', b1, b2, b3, b4, b5⟩ := hY.leaves hfree.1 hw' 5
    ([y, y₁, w, y₃, y₂, y₄, w'] ++ flat L) (by simp [length_flat, hL])
  refine hfree.2 (broom (p := y) (c₀ := y₁) (a := w) (c₁ := y₃) (b := y₂) (c₂ := y₄) (q := w')
    hL b1 ?_ ?_ ?_ ?_ hLH b5)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at s₁ s₂ s₃ s₄
    rw [← List.append_assoc]
    refine List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨?_, hnd, ?_⟩, b2, ?_⟩
    · have n1 : ∀ v, v ∉ W → v ≠ w ∧ v ≠ w' := fun v hv =>
        ⟨fun h => hv (h ▸ hw), fun h => hv (h ▸ hw')⟩
      have := n1 _ hyW
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      grind
    · intro v h h'
      have := hLW v h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [this.2 rfl, s₁.2 h', this.1 hw, s₃.2 h', s₂.2 h', s₄.2 h', this.1 hw']
    · exact fun v h h' => b3 v h' h
  · have := mem_full.1 f₁ w hw
    rwa [Finset.pair_comm]
  · have e : ({w, y₂, y₃} : Finset V) = {y₂, y₃, w} := by
      rw [Finset.insert_comm, Finset.pair_comm]
    rw [e]; exact mem_full.1 f₃ w hw
  · have := mem_full.1 f₄ w' hw'
    rwa [Finset.pair_comm]

end

end EdgeCriticalTreeTriples
