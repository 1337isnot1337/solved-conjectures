import Conjectures.ConnectedEdgePartitions.Blocks
import Conjectures.ConnectedEdgePartitions.EdgeGraph

/-!
# The graph `G`

Every vertex `c` of the class `C` of the skeleton is replaced by three ports and two hubs. The
hub `i` of `c` is a ladder with `M c i + 1` rungs, together with one more vertex that is joined
to both ends of the first rung. This is a cubic graph with `2 * (M c i + 1) + 2` vertices from
which one vertex has been removed. The file proves that `G` is simple, cubic and that every cut
has at least three edges.
-/

namespace ConnectedEdgePartitions

open Finset BEdge

/-- The vertices of `G`. -/
inductive Vtx (A C : Type) (M : C → Fin 2 → ℕ)
  /-- A vertex of the class `A`. -/
  | a (x : A)
  /-- The port `k` of the block `c`. -/
  | p (c : C) (k : Fin 3)
  /-- The vertex of the hub `i` below the first rung. -/
  | o (c : C) (i : Fin 2)
  /-- The end `b` of the rung `j` of the hub `i`. -/
  | r (c : C) (i : Fin 2) (j : Fin (M c i + 1)) (b : Bool)

namespace Vtx

variable {A C : Type} {M : C → Fin 2 → ℕ}

/-- The vertices as a sum type. -/
def equiv : Vtx A C M ≃ A ⊕ (C × Fin 3) ⊕ (C × Fin 2) ⊕
    (Σ c : C, Σ i : Fin 2, Fin (M c i + 1) × Bool) where
  toFun
    | a x => .inl x
    | p c k => .inr (.inl (c, k))
    | o c i => .inr (.inr (.inl (c, i)))
    | r c i j b => .inr (.inr (.inr ⟨c, i, j, b⟩))
  invFun
    | .inl x => a x
    | .inr (.inl (c, k)) => p c k
    | .inr (.inr (.inl (c, i))) => o c i
    | .inr (.inr (.inr ⟨c, i, j, b⟩)) => r c i j b
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩) <;> rfl

instance [Fintype A] [Fintype C] : Fintype (Vtx A C M) := Fintype.ofEquiv _ equiv.symm

/-- The lower end of a rail that ends at the rung `j`. -/
def low (c : C) (i : Fin 2) (j : Fin (M c i + 1)) (b : Bool) : Vtx A C M :=
  if (j : ℕ) = 0 then o c i else r c i ⟨j - 1, by omega⟩ b

/-- The vertex of the hub `i` that is joined to the port `k`. -/
def att (c : C) (i : Fin 2) : Fin 3 → Vtx A C M
  | 0 => o c i
  | 1 => r c i (Fin.last _) false
  | 2 => r c i (Fin.last _) true

end Vtx

open Vtx

variable {A C : Type} {M : C → Fin 2 → ℕ}

/-- The first end of an edge. -/
def fstV (nb : C → Fin 3 → A) : BEdge C M → Vtx A C M
  | port c k => a (nb c k)
  | hub c k _ => p c k
  | rung c i j => r c i j false
  | rail c i j b => low c i j b

/-- The second end of an edge. -/
def sndV : BEdge C M → Vtx A C M
  | port c k => p c k
  | hub c k i => att c i k
  | rung c i j => r c i j true
  | rail c i j b => r c i j b

theorem fstV_ne_sndV (nb : C → Fin 3 → A) (e : BEdge C M) : fstV nb e ≠ sndV e := by
  rcases e with ⟨c, k⟩ | ⟨c, k, i⟩ | ⟨c, i, j⟩ | ⟨c, i, j, b⟩
  · simp [fstV, sndV]
  · fin_cases k <;> simp [fstV, sndV, att]
  · simp [fstV, sndV]
  · simp only [fstV, sndV, low]
    split_ifs with h
    · simp
    · simp only [ne_eq, r.injEq, heq_eq_eq, true_and, and_true]
      intro h'
      have := congrArg Fin.val h'
      simp only at this
      omega

/-- The port that is joined to the end `b` of the last rung. -/
def kb : Bool → Fin 3
  | false => 1
  | true => 2

theorem att_kb (c : C) (i : Fin 2) (b : Bool) :
    (att c i (kb b) : Vtx A C M) = r c i (Fin.last _) b := by
  cases b <;> rfl

/-- The three edges at a vertex. The function `incA` lists the edges of the skeleton at the
vertices of `A`. -/
def incV (incA : A → Fin 3 → C × Fin 3) : Vtx A C M → Fin 3 → BEdge C M
  | a x, t => port (incA x t).1 (incA x t).2
  | p c k, 0 => port c k
  | p c k, 1 => hub c k 0
  | p c k, 2 => hub c k 1
  | o c i, 0 => hub c 0 i
  | o c i, 1 => rail c i 0 false
  | o c i, 2 => rail c i 0 true
  | r c i j b, 0 => rail c i j b
  | r c i j _, 1 => rung c i j
  | r c i j b, 2 => if h : (j : ℕ) < M c i then rail c i ⟨j + 1, by omega⟩ b else hub c (kb b) i

section Cubic

variable {nb : C → Fin 3 → A} {incA : A → Fin 3 → C × Fin 3}

theorem incV_injective (hinc : ∀ x, Function.Injective (incA x)) (v : Vtx A C M) :
    Function.Injective (incV incA v) := by
  intro t t' h
  rcases v with x | ⟨c, k⟩ | ⟨c, i⟩ | ⟨c, i, j, b⟩
  · simp only [incV, port.injEq] at h
    exact hinc x (Prod.ext h.1 h.2)
  · fin_cases t <;> fin_cases t' <;> simp_all [incV]
  · fin_cases t <;> fin_cases t' <;> simp_all [incV]
  · by_cases hj : (j : ℕ) < M c i <;> fin_cases t <;> fin_cases t' <;>
      simp [incV, hj, Fin.ext_iff] at h ⊢

theorem incV_spec (hinc : ∀ x c k, nb c k = x ↔ ∃ t, incA x t = (c, k)) (v : Vtx A C M)
    (e : BEdge C M) : (fstV nb e = v ∨ sndV e = v) ↔ ∃ t, incV incA v t = e := by
  constructor
  · rintro (rfl | rfl)
    · rcases e with ⟨c, k⟩ | ⟨c, k, i⟩ | ⟨c, i, j⟩ | ⟨c, i, j, b⟩
      · obtain ⟨t, ht⟩ := (hinc _ c k).1 rfl
        exact ⟨t, by simp [fstV, incV, ht]⟩
      · fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · by_cases hj : (j : ℕ) = 0
        · have : j = 0 := Fin.ext hj
          subst this
          cases b
          · exact ⟨1, by simp [fstV, low, incV]⟩
          · exact ⟨2, by simp [fstV, low, incV]⟩
        · refine ⟨2, ?_⟩
          have h1 : (j : ℕ) - 1 < M c i := by omega
          have h2 : (j : ℕ) - 1 + 1 = j := by omega
          simp [fstV, low, incV, hj, h1, h2]
    · rcases e with ⟨c, k⟩ | ⟨c, k, i⟩ | ⟨c, i, j⟩ | ⟨c, i, j, b⟩
      · exact ⟨0, rfl⟩
      · fin_cases k
        · exact ⟨0, rfl⟩
        · exact ⟨2, by simp [sndV, att, incV, kb]⟩
        · exact ⟨2, by simp [sndV, att, incV, kb]⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  · rintro ⟨t, rfl⟩
    rcases v with x | ⟨c, k⟩ | ⟨c, i⟩ | ⟨c, i, j, b⟩
    · exact .inl (congrArg a ((hinc x _ _).2 ⟨t, rfl⟩))
    · fin_cases t
      · exact .inr rfl
      · exact .inl rfl
      · exact .inl rfl
    · fin_cases t
      · exact .inr rfl
      · exact .inl (by simp [fstV, low, incV])
      · exact .inl (by simp [fstV, low, incV])
    · fin_cases t
      · exact .inr rfl
      · cases b
        · exact .inl rfl
        · exact .inr rfl
      · by_cases hj : (j : ℕ) < M c i
        · exact .inl (by simp [fstV, low, incV, hj])
        · have : j = Fin.last _ := Fin.ext (by simp; omega)
          subst this
          refine .inr ?_
          simp only [incV, Fin.val_last, lt_irrefl, dite_false]
          exact att_kb c i b

/-- Different edges have different pairs of ends. -/
theorem ends_injective (e e' : BEdge C M)
    (h : s(fstV nb e, sndV e) = s(fstV nb e', sndV e')) : e = e' := by
  rcases e with ⟨c, k⟩ | ⟨c, k, i⟩ | ⟨c, i, j⟩ | ⟨c, i, j, b⟩ <;>
    rcases e' with ⟨c', k'⟩ | ⟨c', k', i'⟩ | ⟨c', i', j'⟩ | ⟨c', i', j', b'⟩
  case port.port => simp_all [fstV, sndV]
  case port.hub => fin_cases k' <;> simp_all [fstV, sndV, att]
  case port.rung => simp_all [fstV, sndV]
  case port.rail => simp only [fstV, sndV, low] at h; split_ifs at h <;> simp_all
  case hub.port => fin_cases k <;> simp_all [fstV, sndV, att]
  case hub.hub => fin_cases k <;> fin_cases k' <;> simp_all [fstV, sndV, att]
  case hub.rung => fin_cases k <;> simp_all [fstV, sndV, att]
  case hub.rail =>
    simp only [fstV, sndV, low] at h
    split_ifs at h <;> fin_cases k <;> simp_all [att]
  case rung.port => simp_all [fstV, sndV]
  case rung.hub => fin_cases k' <;> simp_all [fstV, sndV, att]
  case rung.rung => simp_all [fstV, sndV]
  case rung.rail =>
    simp only [fstV, sndV, low] at h
    split_ifs at h
    · simp at h
    · simp only [Sym2.eq_iff, r.injEq] at h
      rcases h with h | h <;> exact absurd (h.1.2.2.2.trans h.2.2.2.2.symm) (by simp)
  case rail.port => simp only [fstV, sndV, low] at h; split_ifs at h <;> simp_all
  case rail.hub =>
    simp only [fstV, sndV, low] at h
    split_ifs at h <;> fin_cases k' <;> simp_all [att]
  case rail.rung =>
    simp only [fstV, sndV, low] at h
    split_ifs at h
    · simp at h
    · simp only [Sym2.eq_iff, r.injEq] at h
      rcases h with h | h <;> exact absurd (h.1.2.2.2.symm.trans h.2.2.2.2) (by simp)
  case rail.rail =>
    simp only [fstV, sndV, low] at h
    rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, h2⟩ := r.inj h2
      simp_all
    · exfalso
      split_ifs at h1 h2
      cases h1
      simp only [r.injEq, heq_eq_eq, true_and, and_true, Fin.ext_iff] at h2
      omega

/-- The edges at the kinds of vertices. -/
def AtV (nb : C → Fin 3 → A) : Vtx A C M → BEdge C M → Prop
  | a x, e => ∃ c k, nb c k = x ∧ e = port c k
  | p c k, e => AtPort c k e
  | o c i, e => InHub c i e
  | r c i _ _, e => InHub c i e

theorem atV_of_end {e : BEdge C M} {v : Vtx A C M} (h : fstV nb e = v ∨ sndV e = v) :
    AtV nb v e := by
  rcases h with rfl | rfl <;> rcases e with ⟨c, k⟩ | ⟨c, k, i⟩ | ⟨c, i, j⟩ | ⟨c, i, j, b⟩
  · exact ⟨c, k, rfl, rfl⟩
  · exact .inr ⟨i, rfl⟩
  · exact .inr (.inl ⟨j, rfl⟩)
  · simp only [fstV, low]
    split_ifs <;> exact .inr (.inr ⟨j, b, rfl⟩)
  · exact .inl rfl
  · fin_cases k <;> exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨j, rfl⟩)
  · exact .inr (.inr ⟨j, b, rfl⟩)

/-- Two edges with a common end are at the same vertex of `A`, at the same port or at the same
hub. -/
theorem meet_of_common_end {e e' : BEdge C M} {v : Vtx A C M} (h : fstV nb e = v ∨ sndV e = v)
    (h' : fstV nb e' = v ∨ sndV e' = v) : Meet nb e e' := by
  have h1 := atV_of_end h
  have h2 := atV_of_end h'
  rcases v with x | ⟨c, k⟩ | ⟨c, i⟩ | ⟨c, i, j, b⟩
  · obtain ⟨c, k, h3, rfl⟩ := h1
    obtain ⟨c', k', h4, rfl⟩ := h2
    exact .inl ⟨c, k, c', k', h3.trans h4.symm, rfl, rfl⟩
  · exact .inr (.inl ⟨c, k, h1, h2⟩)
  · exact .inr (.inr ⟨c, i, h1, h2⟩)
  · exact .inr (.inr ⟨c, i, h1, h2⟩)

end Cubic

/-! ### Cuts -/

section Cuts

variable (nb : C → Fin 3 → A) (X : Vtx A C M → Prop)

/-- The edge `e` has exactly one end in `X`. -/
def Crosses (e : BEdge C M) : Prop := ¬ (X (fstV nb e) ↔ X (sndV e))

variable {nb X}

theorem low_succ (c : C) (i : Fin 2) (j : Fin (M c i + 1)) (b : Bool) (h : (j : ℕ) < M c i) :
    (low c i ⟨j + 1, by omega⟩ b : Vtx A C M) = r c i j b := by
  simp [low]

/-- The way up along a side of a ladder, through a port and out of the block. -/
theorem way_up {c : C} (ha : ∀ x, ¬ X (a x)) (i : Fin 2) (b : Bool) (j : Fin (M c i + 1))
    (hj : X (r c i j b)) : ∃ e, Crosses nb X e ∧
      ((∃ j', j < j' ∧ e = rail c i j' b) ∨ e = hub c (kb b) i ∨ e = port c (kb b)) := by
  obtain ⟨m, hm⟩ : ∃ m, M c i - (j : ℕ) = m := ⟨_, rfl⟩
  induction m generalizing j with
  | zero =>
    have hl : j = Fin.last _ := Fin.ext (by simp; omega)
    subst hl
    by_cases hp : X (p c (kb b))
    · exact ⟨port c (kb b), fun h => ha _ (h.2 hp), .inr (.inr rfl)⟩
    · refine ⟨hub c (kb b) i, fun h => hp (h.2 ?_), .inr (.inl rfl)⟩
      change X (att c i (kb b))
      rwa [att_kb]
  | succ m ih =>
    have hlt : (j : ℕ) < M c i := by omega
    by_cases hn : X (r c i ⟨j + 1, by omega⟩ b)
    · obtain ⟨e, he, h⟩ := ih ⟨j + 1, by omega⟩ hn (by simp only; omega)
      refine ⟨e, he, h.imp_left ?_⟩
      rintro ⟨j', h1, rfl⟩
      refine ⟨j', ?_, rfl⟩
      rw [Fin.lt_def] at h1 ⊢
      simp only at h1
      omega
    · refine ⟨rail c i ⟨j + 1, by omega⟩ b, fun h => hn (h.1 ?_),
        .inl ⟨_, by rw [Fin.lt_def]; simp, rfl⟩⟩
      change X (low c i _ b)
      rwa [low_succ c i j b hlt]

/-- The way down along a side of a ladder, through the port `0` and out of the block. -/
theorem way_down {c : C} (ha : ∀ x, ¬ X (a x)) (i : Fin 2) (b : Bool) (j : Fin (M c i + 1))
    (hj : X (r c i j b)) : ∃ e, Crosses nb X e ∧
      ((∃ j', j' ≤ j ∧ e = rail c i j' b) ∨ e = hub c 0 i ∨ e = port c 0) := by
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m := ⟨_, rfl⟩
  induction m generalizing j with
  | zero =>
    by_cases ho : X (o c i)
    · by_cases hp : X (p c 0)
      · exact ⟨port c 0, fun h => ha _ (h.2 hp), .inr (.inr rfl)⟩
      · exact ⟨hub c 0 i, fun h => hp (h.2 ho), .inr (.inl rfl)⟩
    · refine ⟨rail c i j b, fun h => ho ?_, .inl ⟨j, le_rfl, rfl⟩⟩
      have := h.2 hj
      simpa [fstV, low, hm] using this
  | succ m ih =>
    by_cases hn : X (r c i ⟨m, by omega⟩ b)
    · obtain ⟨e, he, h⟩ := ih ⟨m, by omega⟩ hn rfl
      refine ⟨e, he, h.imp_left ?_⟩
      rintro ⟨j', h1, rfl⟩
      refine ⟨j', ?_, rfl⟩
      rw [Fin.le_def] at h1 ⊢
      simp only at h1
      omega
    · refine ⟨rail c i j b, fun h => hn ?_, .inl ⟨j, le_rfl, rfl⟩⟩
      have := h.2 hj
      simpa [fstV, low, hm] using this

/-- The way from one port to another through a hub and out of the block. -/
theorem way_through {c : C} (ha : ∀ x, ¬ X (a x)) (i : Fin 2) (k k' : Fin 3)
    (hk : X (p c k)) : ∃ e, Crosses nb X e ∧ (InHub c i e ∨ e = port c k') := by
  by_contra hno
  have hhub : ∀ e, InHub c i e → (X (fstV nb e) ↔ X (sndV e)) := by
    intro e he
    by_contra h
    exact hno ⟨e, h, .inl he⟩
  have hr : ∀ (b : Bool) (m : ℕ) (hm : m < M c i + 1),
      X (r c i ⟨m, hm⟩ b) ↔ X (o c i) := by
    intro b m
    induction m with
    | zero =>
      intro hm
      have := hhub (rail c i ⟨0, hm⟩ b) (.inr (.inr ⟨_, _, rfl⟩))
      simpa [fstV, sndV, low] using this.symm
    | succ m ih =>
      intro hm
      have := hhub (rail c i ⟨m + 1, hm⟩ b) (.inr (.inr ⟨_, _, rfl⟩))
      rw [← ih (by omega)]
      simpa [fstV, sndV, low] using this.symm
  have hp : ∀ k, X (p c k) ↔ X (o c i) := by
    intro k
    refine (hhub (hub c k i) (.inl ⟨k, rfl⟩)).trans ?_
    fin_cases k
    · exact Iff.rfl
    · exact hr false _ _
    · exact hr true _ _
  have hk' : X (p c k') := (hp k').2 ((hp k).1 hk)
  exact hno ⟨port c k', fun h => ha _ (h.2 hk'), .inr rfl⟩

/-- A nonempty part of a block is left by at least three edges. -/
theorem three_in_block [Fintype C] {c : C}
    (hX : ∀ v, X v → (∃ k, v = p c k) ∨ (∃ i, v = o c i) ∨ ∃ i j b, v = r c i j b)
    (hne : ∃ v, X v) : 3 ≤ cut (fstV nb) sndV X := by
  classical
  have ha : ∀ x, ¬ X (a x) := by
    intro x hx
    rcases hX _ hx with ⟨k, h⟩ | ⟨i, h⟩ | ⟨i, j, b, h⟩ <;> cases h
  obtain ⟨v, hv⟩ := hne
  have fin : ∀ e1 e2 e3 : BEdge C M, Crosses nb X e1 → Crosses nb X e2 → Crosses nb X e3 →
      e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 → 3 ≤ cut (fstV nb) sndV X := by
    intro e1 e2 e3 h1 h2 h3 h12 h13 h23
    unfold cut
    exact three_le_card (fun e : BEdge C M => ¬ (X (fstV nb e) ↔ X (sndV e))) h12 h13 h23 h1 h2 h3
  rcases hX v hv with ⟨k, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, b, rfl⟩
  · have hk : ∀ k : Fin 3, ∃ k1 k2 : Fin 3, k ≠ k1 ∧ k ≠ k2 ∧ k1 ≠ k2 := by decide
    obtain ⟨k1, k2, h1, h2, h12⟩ := hk k
    obtain ⟨e1, c1, m1⟩ := way_through (nb := nb) ha 0 k k1 hv
    obtain ⟨e2, c2, m2⟩ := way_through (nb := nb) ha 1 k k2 hv
    refine fin (port c k) e1 e2 (fun h => ha _ (h.2 hv)) c1 c2 ?_ ?_ ?_
    · rcases m1 with (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> simp [h1]
    · rcases m2 with (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> simp [h2]
    · rcases m1 with (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;>
        rcases m2 with (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> simp [h12]
  · have hside : ∀ b, ∃ e, Crosses nb X e ∧
        ((∃ j, e = rail c i j b) ∨ e = hub c (kb b) i ∨ e = port c (kb b)) := by
      intro b
      by_cases h0 : X (r c i 0 b)
      · obtain ⟨e, he, h⟩ := way_up (nb := nb) ha i b 0 h0
        exact ⟨e, he, h.imp_left fun ⟨j, _, h⟩ => ⟨j, h⟩⟩
      · refine ⟨rail c i 0 b, fun h => h0 (h.1 ?_), .inl ⟨0, rfl⟩⟩
        simpa [fstV, low] using hv
    obtain ⟨e1, c1, m1⟩ := hside false
    obtain ⟨e2, c2, m2⟩ := hside true
    obtain ⟨e3, c3, m3⟩ : ∃ e, Crosses nb X e ∧ (e = hub c 0 i ∨ e = port c 0) := by
      by_cases hp : X (p c 0)
      · exact ⟨port c 0, fun h => ha _ (h.2 hp), .inr rfl⟩
      · exact ⟨hub c 0 i, fun h => hp (h.2 hv), .inl rfl⟩
    refine fin e1 e2 e3 c1 c2 c3 ?_ ?_ ?_
    · rcases m1 with ⟨_, rfl⟩ | rfl | rfl <;> rcases m2 with ⟨_, rfl⟩ | rfl | rfl <;> simp [kb]
    · rcases m1 with ⟨_, rfl⟩ | rfl | rfl <;> rcases m3 with rfl | rfl <;> simp [kb]
    · rcases m2 with ⟨_, rfl⟩ | rfl | rfl <;> rcases m3 with rfl | rfl <;> simp [kb]
  · have hkb : kb b ≠ kb (!b) := by cases b <;> decide
    have hk0 : ∀ b, kb b ≠ 0 := by intro b; cases b <;> decide
    obtain ⟨e1, c1, m1⟩ := way_up (nb := nb) ha i b j hv
    obtain ⟨e2, c2, m2⟩ := way_down (nb := nb) ha i b j hv
    obtain ⟨e3, c3, m3⟩ : ∃ e, Crosses nb X e ∧ (e = rung c i j ∨ (∃ j', e = rail c i j' (!b)) ∨
        e = hub c (kb (!b)) i ∨ e = port c (kb (!b))) := by
      by_cases h' : X (r c i j (!b))
      · obtain ⟨e, he, h⟩ := way_up (nb := nb) ha i (!b) j h'
        exact ⟨e, he, .inr (h.imp_left fun ⟨j, _, h⟩ => ⟨j, h⟩)⟩
      · refine ⟨rung c i j, fun h => h' ?_, .inl rfl⟩
        cases b
        · exact h.1 hv
        · exact h.2 hv
    refine fin e1 e2 e3 c1 c2 c3 ?_ ?_ ?_
    · rcases m1 with ⟨j1, h1, rfl⟩ | rfl | rfl <;> rcases m2 with ⟨j2, h2, rfl⟩ | rfl | rfl <;>
        simp [hk0]
      rintro rfl
      exact absurd h1 (not_lt.2 h2)
    · rcases m1 with ⟨_, _, rfl⟩ | rfl | rfl <;>
        rcases m3 with rfl | ⟨_, rfl⟩ | rfl | rfl <;> simp [hkb]
    · rcases m2 with ⟨_, _, rfl⟩ | rfl | rfl <;>
        rcases m3 with rfl | ⟨_, rfl⟩ | rfl | rfl <;> simp [(hk0 _).symm]

/-- The vertex of the skeleton that is replaced by a vertex of `G`. -/
def proj : Vtx A C M → A ⊕ C
  | a x => .inl x
  | p c _ => .inr c
  | o c _ => .inr c
  | r c _ _ _ => .inr c

theorem proj_sndV (e : BEdge C M) : proj (sndV e : Vtx A C M) = .inr e.block := by
  rcases e with ⟨c, k⟩ | ⟨c, k, i⟩ | ⟨c, i, j⟩ | ⟨c, i, j, b⟩
  · rfl
  · fin_cases k <;> rfl
  · rfl
  · rfl

theorem proj_fstV {e : BEdge C M} (h : ¬ e.IsPort) :
    proj (fstV nb e : Vtx A C M) = .inr e.block := by
  rcases e with ⟨c, k⟩ | ⟨c, k, i⟩ | ⟨c, i, j⟩ | ⟨c, i, j, b⟩
  · exact absurd trivial h
  · rfl
  · rfl
  · simp only [fstV, low]
    split_ifs <;> rfl

open scoped Classical in
/-- **Every cut of `G` has at least three edges**, if this holds for the skeleton. -/
theorem cutThree [Fintype C]
    (hB : ∀ (XA : A → Prop) (XC : C → Prop), ((∃ a, XA a) ∨ ∃ c, XC c) →
      ((∃ a, ¬ XA a) ∨ ∃ c, ¬ XC c) →
      3 ≤ #{q : C × Fin 3 | ¬ (XA (nb q.1 q.2) ↔ XC q.1)}) :
    CutThree (fstV nb : BEdge C M → Vtx A C M) sndV := by
  refine cut_of_projection proj ?_ ?_ ?_
  · intro Y h1 h2
    have key : ∀ Y : A ⊕ C → Prop, (∃ v : Vtx A C M, Y (proj v)) →
        (∃ x, Y (.inl x)) ∨ ∃ c, Y (.inr c) := by
      rintro Y ⟨v, hv⟩
      rcases h : (proj v : A ⊕ C) with x | c
      · exact .inl ⟨x, h ▸ hv⟩
      · exact .inr ⟨c, h ▸ hv⟩
    refine (hB (fun x => Y (.inl x)) (fun c => Y (.inr c)) (key Y h1)
      (key (fun w => ¬ Y w) h2)).trans ?_
    refine card_le_card_of_injOn (fun q => port q.1 q.2) ?_ ?_
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      exact hq
    · rintro ⟨c, k⟩ - ⟨c', k'⟩ - h
      simpa using h
  · intro w X h1 h2 h3
    rcases w with x | c
    · exfalso
      have key : ∀ v : Vtx A C M, proj v = .inl x → v = a x := by
        rintro (_ | _ | _ | _) h <;> simp [proj] at h
        rw [h]
      obtain ⟨u, hu⟩ := h2
      obtain ⟨v, hv, hv'⟩ := h3
      rw [key u (h1 u hu)] at hu
      rw [key v hv] at hv'
      exact hv' hu
    · refine three_in_block (c := c) (fun v hv => ?_) h2
      have := h1 v hv
      rcases v with x | ⟨c', k⟩ | ⟨c', i⟩ | ⟨c', i, j, b⟩ <;> simp only [proj, Sum.inr.injEq] at this
      · cases this
      · subst this; exact .inl ⟨k, rfl⟩
      · subst this; exact .inr (.inl ⟨i, rfl⟩)
      · subst this; exact .inr (.inr ⟨i, j, b, rfl⟩)
  · intro w u v hu hv huv
    rcases w with x | c
    · exfalso
      have key : ∀ v : Vtx A C M, proj v = .inl x → v = a x := by
        rintro (_ | _ | _ | _) h <;> simp [proj] at h
        rw [h]
      exact huv ((key u hu).trans (key v hv).symm)
    · refine (cut_le _ (univ.image fun k => port c k) ?_).trans (card_image_le.trans ?_)
      · intro e he
        change ¬ (proj (fstV nb e) = .inr c ↔ proj (sndV e) = .inr c) at he
        rw [proj_sndV] at he
        by_cases hp : e.IsPort
        · rcases e with ⟨c', k⟩ | _ | _ | _
          · simp only [fstV, proj, block, reduceCtorEq, false_iff, not_not, Sum.inr.injEq] at he
            exact mem_image.2 ⟨k, mem_univ _, by rw [he]⟩
          all_goals exact hp.elim
        · rw [proj_fstV hp] at he
          exact absurd Iff.rfl he
      · simp

end Cuts

end ConnectedEdgePartitions
