/-
The signed four-port network of
`results/five-cycle-double-cover-universal-boundary/ORIENTABLE-BOUNDARY.md`: sixteen
vertices which extend exactly the oriented port labellings of sum zero.
-/
import Conjectures.FiveCoverBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Perm.Fin

namespace FiveCoverSigned

open FiveCoverBoundary Finset

/-- An integral flow value on the five members. -/
abbrev Flow := Fin 5 → ℤ

/-- A pair of distinct indices: member `p.1` runs forwards and member `p.2` backwards. -/
abbrev Arc := Fin 5 × Fin 5

/-- The root `e_i - e_j`. -/
def vec (p : Arc) : Flow := Pi.single p.1 1 - Pi.single p.2 1

/-- The roots: the labels of an oriented edge covered twice. -/
def IsRoot (x : Flow) : Prop := ∃ p : Arc, p.1 ≠ p.2 ∧ x = vec p

/-- `Signed N b`: the outward port labels `b` extend to a labelling of all half-edges by
roots, opposite at the two ends of an edge, with sum zero at every vertex. These are the
orientable five-cycle double covers of the network with the given boundary. -/
def Signed {ι : Type} (N : Network ι) (b : ι → Flow) : Prop :=
  ∃ l : N.V × Fin 3 → Flow, (∀ d, IsRoot (l d)) ∧ (∀ d e, N.wire d = .inl e → l e = -l d) ∧
    (∀ i, l (N.port i) = b i) ∧ ∀ v, l (v, 0) + l (v, 1) + l (v, 2) = 0

/-- Conservation: the outward port labels of an extension add up to zero. -/
theorem sum_ports {ι : Type} [Fintype ι] (N : Network ι) (b : ι → Flow) (h : Signed N b) :
    ∑ i, b i = 0 := by
  classical
  obtain ⟨l, -, edge, port, vertex⟩ := h
  have all : ∑ d, l d = 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun v _ => by rw [Fin.sum_univ_three]; exact vertex v
  have split := sum_filter_add_sum_filter_not univ (fun d => ∃ i, N.wire d = .inr i) l
  have internal : ∑ d ∈ univ.filter (fun d => ¬∃ i, N.wire d = .inr i), l d = 0 := by
    have partner : ∀ d, d ∈ univ.filter (fun d => ¬∃ i, N.wire d = .inr i) →
        ∃ e, N.wire d = .inl e := by
      intro d hd
      rcases h : N.wire d with e | i
      · exact ⟨e, rfl⟩
      · exact absurd ⟨i, h⟩ (mem_filter.1 hd).2
    refine sum_involution (fun d hd => (partner d hd).choose) (fun d hd => ?_)
      (fun d hd _ => ?_) (fun d hd => ?_) (fun d hd => ?_)
    · rw [edge _ _ (partner d hd).choose_spec, add_neg_cancel]
    · exact fun e => N.loopless _ _ (partner d hd).choose_spec (by rw [e])
    · refine mem_filter.2 ⟨mem_univ _, fun ⟨i, hi⟩ => ?_⟩
      rw [N.symm _ _ (partner d hd).choose_spec] at hi
      exact Sum.inl_ne_inr hi
    · have back := N.symm _ _ (partner d hd).choose_spec
      have mem : (partner d hd).choose ∈
          univ.filter (fun d => ¬∃ i, N.wire d = .inr i) := by
        refine mem_filter.2 ⟨mem_univ _, fun ⟨i, hi⟩ => ?_⟩
        rw [back] at hi
        exact Sum.inl_ne_inr hi
      exact Sum.inl.inj ((partner _ mem).choose_spec.symm.trans back)
  have outer : univ.filter (fun d => ∃ i, N.wire d = .inr i) = univ.image N.port := by
    ext d
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, i, hi⟩
      exact ⟨i, mem_univ _, (N.port_wire _ _ hi).symm⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨mem_univ _, i, N.wire_port i⟩
  have inj : Function.Injective N.port := fun i j e =>
    Sum.inr.inj ((N.wire_port i).symm.trans (e ▸ N.wire_port j))
  rw [internal, add_zero, all, outer, sum_image fun a _ b _ e => inj e] at split
  rw [← split]
  exact sum_congr rfl fun i _ => (port i).symm

/-- A signed boundary extends over a glued network exactly when some labels of the glued
wires extend it over both parts, with opposite signs on the two sides. -/
theorem signed_glue {ι κ μ : Type} (A : Network (ι ⊕ κ)) (B : Network (κ ⊕ μ))
    (b : ι ⊕ μ → Flow) : Signed (glue A B) b ↔ ∃ c : κ → Flow,
      Signed A (Sum.elim (b ∘ .inl) c) ∧ Signed B (Sum.elim (-c) (b ∘ .inr)) := by
  have neg_root : ∀ x, IsRoot x → IsRoot (-x) := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨p.swap, hp.symm, by simp [vec, Prod.swap]⟩
  constructor
  · rintro ⟨l, h1, h2, h3, h4⟩
    have glued : ∀ k, l (inB A B (B.port (.inl k))) = -l (inA A B (A.port (.inr k))) :=
      fun k => h2 _ _ ((glueWire_AB A B _ _).2 ⟨k, rfl, rfl⟩)
    refine ⟨fun k => l (inA A B (A.port (.inr k))),
      ⟨fun d => l (inA A B d), fun d => h1 _, fun d e h => h2 _ _ ((glueWire_AA A B _ _).2 h),
        ?_, fun v => h4 (.inl v)⟩,
      ⟨fun d => l (inB A B d), fun d => h1 _, fun d e h => h2 _ _ ((glueWire_BB A B _ _).2 h),
        ?_, fun v => h4 (.inr v)⟩⟩
    · rintro (i | k)
      · exact h3 (.inl i)
      · rfl
    · rintro (k | j)
      · exact glued k
      · exact h3 (.inr j)
  · rintro ⟨c, ⟨la, a1, a2, a3, a4⟩, ⟨lb, b1, b2, b3, b4⟩⟩
    let l : (A.V ⊕ B.V) × Fin 3 → Flow :=
      fun d => Sum.elim (fun v => la (v, d.2)) (fun v => lb (v, d.2)) d.1
    have lA : ∀ d, l (inA A B d) = la d := fun _ => rfl
    have lB : ∀ d, l (inB A B d) = lb d := fun _ => rfl
    refine ⟨l, fun d => ?_, fun d e h => ?_, ?_, ?_⟩
    · rcases dart_cases A B d with ⟨a, rfl⟩ | ⟨b', rfl⟩
      · exact a1 _
      · exact b1 _
    · change glueWire A B d = .inl e at h
      rcases dart_cases A B d with ⟨a, rfl⟩ | ⟨b', rfl⟩ <;>
        rcases dart_cases A B e with ⟨a', rfl⟩ | ⟨b'', rfl⟩
      · exact a2 _ _ ((glueWire_AA A B _ _).1 h)
      · obtain ⟨k, rfl, rfl⟩ := (glueWire_AB A B _ _).1 h
        rw [lA, lB, a3, b3]; rfl
      · obtain ⟨k, rfl, rfl⟩ := (glueWire_BA A B _ _).1 h
        rw [lA, lB, a3, b3]
        exact (neg_neg _).symm
      · exact b2 _ _ ((glueWire_BB A B _ _).1 h)
    · rintro (i | j)
      · exact a3 (.inl i)
      · exact b3 (.inr j)
    · rintro (v | v)
      · exact a4 v
      · exact b4 v

/-! ### The eight-vertex network -/

/-- The wiring of the network `W`, with ports at the vertices `0` to `3`. -/
def eightWire : Fin 8 × Fin 3 → (Fin 8 × Fin 3) ⊕ Fin 4 := fun d =>
  ![![.inl (3, 1), .inl (7, 2), .inr 0],
    ![.inl (2, 0), .inl (5, 1), .inr 1],
    ![.inl (1, 0), .inl (6, 0), .inr 2],
    ![.inl (4, 0), .inl (0, 0), .inr 3],
    ![.inl (3, 0), .inl (5, 2), .inl (6, 2)],
    ![.inl (7, 0), .inl (1, 1), .inl (4, 1)],
    ![.inl (2, 1), .inl (7, 1), .inl (4, 2)],
    ![.inl (5, 0), .inl (6, 1), .inl (0, 1)]] d.1 d.2

/-- The network `W`. -/
def eight : Network (Fin 4) where
  V := Fin 8
  wire := eightWire
  symm := by decide
  loopless := by decide
  port i := (![0, 1, 2, 3] i, 2)
  wire_port := by decide
  port_wire := by decide

/-- The half-edge labels determined by the ten edge labels and the four port labels. -/
def halves (b : Fin 4 → Arc) (e : Fin 10 → Arc) : Fin 8 → Fin 3 → Arc :=
  ![![e 5, e 6, b 0],
    ![e 1, e 7, b 1],
    ![(e 1).swap, e 3, b 2],
    ![e 0, (e 5).swap, b 3],
    ![(e 0).swap, e 8, e 9],
    ![e 2, (e 7).swap, (e 8).swap],
    ![(e 3).swap, e 4, (e 9).swap],
    ![(e 2).swap, (e 4).swap, (e 6).swap]]

/-- Port labels and edge labels which form an oriented cover of `W`. -/
def Good (b : Fin 4 → Arc) (e : Fin 10 → Arc) : Prop :=
  (∀ v i, (halves b e v i).1 ≠ (halves b e v i).2) ∧
    ∀ v k, vec (halves b e v 0) k + vec (halves b e v 1) k + vec (halves b e v 2) k = 0

instance (b : Fin 4 → Arc) (e : Fin 10 → Arc) : Decidable (Good b e) := by
  unfold Good; infer_instance

/-- The certificate of the written proof: one port word from each orbit, with edge labels. -/
def table : List ((Fin 4 → Arc) × (Fin 10 → Arc)) := [
  (![(0, 1), (0, 1), (1, 0), (1, 0)],
    ![(0, 2), (3, 0), (0, 3), (3, 1), (3, 2), (1, 2), (2, 0), (1, 3), (0, 1), (1, 2)]),
  (![(0, 1), (0, 2), (1, 0), (2, 0)],
    ![(3, 2), (3, 0), (2, 1), (3, 1), (3, 2), (3, 0), (1, 3), (2, 3), (3, 1), (1, 2)]),
  (![(0, 1), (0, 2), (2, 0), (1, 0)],
    ![(0, 3), (1, 0), (0, 1), (1, 2), (1, 3), (1, 3), (3, 0), (2, 1), (0, 2), (2, 3)]),
  (![(0, 1), (1, 0), (0, 1), (1, 0)],
    ![(0, 2), (0, 3), (0, 1), (1, 3), (1, 2), (1, 2), (2, 0), (3, 1), (0, 3), (3, 2)]),
  (![(0, 1), (1, 0), (0, 2), (2, 0)],
    ![(3, 2), (0, 3), (3, 2), (2, 3), (2, 1), (3, 0), (1, 3), (3, 1), (1, 2), (3, 1)]),
  (![(0, 1), (1, 0), (1, 2), (2, 1)],
    ![(1, 0), (0, 2), (2, 3), (0, 1), (3, 1), (2, 0), (1, 2), (2, 1), (1, 3), (3, 0)]),
  (![(0, 1), (1, 0), (2, 0), (0, 2)],
    ![(1, 0), (2, 1), (3, 2), (0, 1), (0, 3), (1, 2), (2, 0), (0, 2), (3, 0), (1, 3)]),
  (![(0, 1), (1, 0), (2, 1), (1, 2)],
    ![(2, 3), (3, 1), (2, 3), (3, 2), (0, 2), (1, 3), (3, 0), (0, 3), (2, 0), (0, 3)]),
  (![(0, 1), (1, 0), (2, 3), (3, 2)],
    ![(1, 3), (0, 3), (0, 1), (0, 2), (1, 2), (1, 2), (2, 0), (3, 1), (0, 3), (1, 0)]),
  (![(0, 1), (1, 2), (1, 0), (2, 1)],
    ![(1, 0), (2, 0), (3, 1), (2, 1), (2, 3), (2, 0), (1, 2), (0, 1), (3, 0), (1, 3)]),
  (![(0, 1), (1, 2), (2, 1), (1, 0)],
    ![(0, 2), (2, 3), (0, 1), (1, 3), (1, 2), (1, 2), (2, 0), (3, 1), (0, 3), (3, 2)]),
  (![(0, 1), (1, 2), (2, 3), (3, 0)],
    ![(4, 3), (2, 4), (4, 3), (3, 4), (3, 1), (4, 0), (1, 4), (4, 1), (1, 3), (4, 1)]),
  (![(0, 1), (1, 2), (3, 0), (2, 3)],
    ![(1, 2), (2, 0), (0, 4), (2, 3), (4, 3), (1, 3), (3, 0), (0, 1), (1, 4), (4, 2)]),
  (![(0, 1), (2, 0), (0, 2), (1, 0)],
    ![(0, 3), (0, 1), (0, 2), (2, 1), (2, 3), (1, 3), (3, 0), (1, 2), (0, 1), (1, 3)]),
  (![(0, 1), (2, 0), (1, 0), (0, 2)],
    ![(1, 0), (1, 2), (0, 3), (0, 2), (3, 2), (1, 2), (2, 0), (0, 1), (1, 3), (3, 0)]),
  (![(0, 1), (2, 0), (1, 3), (3, 2)],
    ![(1, 3), (0, 3), (4, 2), (0, 1), (0, 4), (1, 2), (2, 0), (3, 2), (4, 3), (1, 4)]),
  (![(0, 1), (2, 0), (3, 2), (1, 3)],
    ![(3, 4), (4, 2), (3, 4), (4, 3), (0, 3), (1, 4), (4, 0), (0, 4), (3, 0), (0, 4)]),
  (![(0, 1), (2, 1), (1, 0), (1, 2)],
    ![(2, 3), (1, 3), (0, 2), (0, 3), (2, 3), (1, 3), (3, 0), (3, 2), (0, 3), (2, 0)]),
  (![(0, 1), (2, 1), (1, 2), (1, 0)],
    ![(0, 2), (3, 2), (0, 3), (3, 1), (3, 2), (1, 2), (2, 0), (1, 3), (0, 1), (1, 2)]),
  (![(0, 1), (2, 3), (1, 0), (3, 2)],
    ![(1, 3), (1, 2), (0, 1), (0, 2), (1, 2), (1, 2), (2, 0), (3, 1), (0, 3), (1, 0)]),
  (![(0, 1), (2, 3), (1, 2), (3, 0)],
    ![(4, 3), (4, 2), (3, 1), (4, 1), (4, 3), (4, 0), (1, 4), (3, 4), (4, 1), (1, 3)]),
  (![(0, 1), (2, 3), (3, 0), (1, 2)],
    ![(2, 4), (3, 4), (0, 2), (0, 4), (2, 4), (1, 4), (4, 0), (4, 2), (0, 4), (2, 0)]),
  (![(0, 1), (2, 3), (3, 2), (1, 0)],
    ![(0, 2), (1, 2), (0, 1), (1, 3), (1, 2), (1, 2), (2, 0), (3, 1), (0, 3), (3, 2)])]

theorem table_good : ∀ p ∈ table, Good p.1 p.2 := by
  unfold table
  repeat' refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
  exact fun p h => absurd h List.not_mem_nil

theorem signed_of_good {b : Fin 4 → Arc} {e : Fin 10 → Arc} (h : Good b e) :
    Signed eight fun i => vec (b i) := by
  have swap : ∀ p : Arc, vec p.swap = -vec p := fun p => by simp [vec, Prod.swap]
  refine ⟨fun d => vec (halves b e (show Fin 8 from d.1) d.2),
    fun d => ⟨_, h.1 _ _, rfl⟩, fun d d' w => ?_, fun i => ?_, fun v => funext fun k => ?_⟩
  · change eightWire d = .inl d' at w
    obtain ⟨v, i⟩ := d
    change Fin 8 at v
    fin_cases v <;> fin_cases i <;> first
      | (cases w; exact swap _)
      | (cases w; exact (neg_eq_iff_eq_neg.1 (swap _).symm))
      | (exact absurd w Sum.inr_ne_inl)
  · fin_cases i <;> rfl
  · exact h.2 v k

/-- Relabel the member indices. -/
def act (s : Equiv.Perm (Fin 5)) (p : Arc) : Arc := (s p.1, s p.2)

theorem vec_act (s : Equiv.Perm (Fin 5)) (p : Arc) (k : Fin 5) :
    vec (act s p) (s k) = vec p k := by
  simp [vec, act, Pi.single_apply, s.injective.eq_iff]

theorem signed_relabel {ι : Type} (N : Network ι) (s : Equiv.Perm (Fin 5)) {b : ι → Arc}
    (h : Signed N fun i => vec (b i)) : Signed N fun i => vec (act s (b i)) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨fun d k => l d (s.symm k), fun d => ?_, fun d e w => ?_, fun i => ?_, fun v => ?_⟩
  · obtain ⟨p, hp, eq⟩ := h1 d
    refine ⟨act s p, s.injective.ne hp, funext fun k => ?_⟩
    have := vec_act s p (s.symm k)
    rw [s.apply_symm_apply] at this
    rw [this]
    exact congrFun eq _
  · funext k
    exact congrFun (h2 d e w) _
  · funext k
    have := vec_act s (b i) (s.symm k)
    rw [s.apply_symm_apply] at this
    change l (N.port i) (s.symm k) = vec (act s (b i)) k
    rw [this]
    exact congrFun (h3 i) _
  · funext k
    exact congrFun (h4 v) _

/-- The exceptional port word `a, -a, -a, a`. -/
def Exceptional (b : Fin 4 → Arc) : Prop :=
  b 1 = (b 0).swap ∧ b 2 = (b 0).swap ∧ b 3 = b 0

/-- The six permutations fixing the first two indices. -/
def six : List (Equiv.Perm (Fin 5)) :=
  [1, Equiv.swap 2 3, Equiv.swap 2 4, Equiv.swap 3 4, Equiv.swap 2 3 * Equiv.swap 3 4,
    Equiv.swap 3 4 * Equiv.swap 2 3]

set_option synthInstance.maxSize 2000 in
/-- The table meets every nonexceptional orbit of zero-sum port words. -/
theorem covered : ∀ q r t : Arc, q.1 ≠ q.2 → r.1 ≠ r.2 → t.1 ≠ t.2 →
    (∀ k, vec (0, 1) k + vec q k + vec r k + vec t k = 0) →
    ¬(q = (1, 0) ∧ r = (1, 0) ∧ t = (0, 1)) →
    ∃ p ∈ table, ∃ s ∈ six, act s (p.1 0) = (0, 1) ∧ act s (p.1 1) = q ∧
      act s (p.1 2) = r ∧ act s (p.1 3) = t := by
  decide +kernel

theorem to_front : ∀ i j : Fin 5, i ≠ j → ∃ s : Equiv.Perm (Fin 5), s i = 0 ∧ s j = 1 := by
  decide +kernel

/-- `W` extends every zero-sum word of roots except possibly the exceptional one. -/
theorem signed_eight (b : Fin 4 → Arc) (roots : ∀ i, (b i).1 ≠ (b i).2)
    (zero : ∑ i, vec (b i) = 0) (usual : ¬Exceptional b) : Signed eight fun i => vec (b i) := by
  obtain ⟨s, s0, s1⟩ := to_front _ _ (roots 0)
  have front : act s (b 0) = (0, 1) := by simp [act, s0, s1]
  have acts : ∀ p : Arc, act s.symm (act s p) = p := fun p => by simp [act]
  have image : ∀ i, (act s (b i)).1 ≠ (act s (b i)).2 := fun i => s.injective.ne (roots i)
  have sum : ∀ k, vec (0, 1) k + vec (act s (b 1)) k + vec (act s (b 2)) k +
      vec (act s (b 3)) k = 0 := by
    intro k
    have := congrFun zero (s.symm k)
    rw [Fin.sum_univ_four] at this
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rw [← front]
    have e : ∀ p, vec (act s p) k = vec p (s.symm k) := fun p => by
      have := vec_act s p (s.symm k)
      rwa [s.apply_symm_apply] at this
    simpa only [e] using this
  have not : ¬(act s (b 1) = (1, 0) ∧ act s (b 2) = (1, 0) ∧ act s (b 3) = (0, 1)) := by
    rintro ⟨h1, h2, h3⟩
    have swapped : act s (b 0).swap = (1, 0) := by simp [act, s0, s1]
    refine usual ⟨?_, ?_, ?_⟩
    · rw [← acts (b 1), h1, ← swapped, acts]
    · rw [← acts (b 2), h2, ← swapped, acts]
    · rw [← acts (b 3), h3, ← front, acts]
  obtain ⟨p, hp, t, -, e0, e1, e2, e3⟩ :=
    covered _ _ _ (image 1) (image 2) (image 3) sum not
  have base := signed_relabel _ s.symm (signed_relabel _ t
    (signed_of_good (table_good p hp)))
  have back : (fun i => vec (act s.symm (act t (p.1 i)))) = fun i => vec (b i) := by
    funext i
    have : act t (p.1 i) = act s (b i) := by
      fin_cases i
      exacts [e0.trans front.symm, e1, e2, e3]
    rw [this, acts]
  rwa [back] at base

/-! ### The sixteen-vertex network -/

/-- The ports of `W` as two pairs. -/
def twoTwo : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm

/-- The first copy, with the linked ports last. -/
def firstCopy : Network (Fin 2 ⊕ Fin 2) := eight.relabel twoTwo

/-- The second copy, with the linked ports first. -/
def secondCopy : Network (Fin 2 ⊕ Fin 2) :=
  eight.relabel (twoTwo.trans (Equiv.sumComm _ _))

/-- The signed four-port network: two copies of `W` with their last two ports joined. -/
def sixteen : Network (Fin 2 ⊕ Fin 2) := glue firstCopy secondCopy

theorem size_sixteen : sixteen.size = 16 := size_glue _ _

set_option maxRecDepth 100000 in
theorem exists_link : ∀ a c : Arc, ∃ x : Arc, x.1 ≠ x.2 ∧ x ≠ a ∧ x ≠ a.swap ∧ x ≠ c ∧
    x ≠ c.swap := by
  decide +kernel

/-- Signed extensions of `W` with its ports split as `2 + 2`. -/
theorem signed_split (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) (b : Fin 2 ⊕ Fin 2 → Arc)
    (h : Signed eight fun i => vec (b (e i))) :
    Signed (eight.relabel e) fun k => vec (b k) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨l, h1, fun d d' w => h2 d d' ?_, fun k => ?_, h4⟩
  · change Sum.map id e (eightWire d) = .inl d' at w
    change eightWire d = .inl d'
    revert w
    rcases eightWire d with x | x <;> intro w
    · have w' : (Sum.inl x : (Fin 8 × Fin 3) ⊕ Fin 2 ⊕ Fin 2) = .inl d' := w
      exact congrArg _ (Sum.inl.inj w')
    · exact (nomatch (w : (Sum.inr (e x) : (Fin 8 × Fin 3) ⊕ Fin 2 ⊕ Fin 2) = .inl d'))
  · have := h3 (e.symm k)
    change l (eight.port (e.symm k)) = vec (b (e (e.symm k))) at this
    rw [e.apply_symm_apply] at this
    exact this

/-- **The universal signed four-pole.** The sixteen-vertex network extends an outward
labelling of its four ports exactly when the four labels are roots of sum zero. -/
theorem signed_sixteen (b : Fin 2 ⊕ Fin 2 → Flow) :
    Signed sixteen b ↔ (∀ i, IsRoot (b i)) ∧ ∑ i, b i = 0 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, sum_ports _ _ h⟩
    obtain ⟨l, h1, -, h3, -⟩ := h
    exact h3 i ▸ h1 _
  rintro ⟨roots, zero⟩
  choose p hp eq using roots
  obtain rfl : b = fun i => vec (p i) := funext eq
  set a := p (.inl 0) with ha
  set a' := p (.inl 1) with ha'
  set c := p (.inr 0) with hc
  set c' := p (.inr 1) with hc'
  have total : vec a + vec a' + vec c + vec c' = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two, ← ha, ← ha', ← hc, ← hc']
      at zero
    rw [← zero]
    abel
  have swap : ∀ q : Arc, vec q.swap = -vec q := fun q => by simp [vec, Prod.swap]
  have inj : ∀ q r : Arc, q.1 ≠ q.2 → vec q = vec r → q = r := by
    intro q r hq e
    have h1 := congrFun e q.1
    have h2 := congrFun e q.2
    simp only [vec, Pi.sub_apply, Pi.single_apply, ite_eq_right hq, ite_eq_right hq.symm] at h1 h2
    refine Prod.ext ?_ ?_
    · by_contra ne
      rw [ite_eq_right ne] at h1
      split_ifs at h1 <;> omega
    · by_contra ne
      rw [ite_eq_right ne] at h2
      split_ifs at h2 <;> omega
  -- the link labels
  obtain ⟨x, x', hx, hx', link, first, second⟩ : ∃ x x' : Arc, x.1 ≠ x.2 ∧ x'.1 ≠ x'.2 ∧
      vec a + vec a' + vec x + vec x' = 0 ∧ ¬Exceptional ![a, a', x, x'] ∧
      ¬Exceptional ![c, c', x.swap, x'.swap] := by
    by_cases opposite : a' = a.swap
    · have cc : c' = c.swap := by
        refine inj _ _ (hp _) ?_
        rw [swap]
        rw [opposite, swap, add_neg_cancel, zero_add] at total
        exact eq_neg_of_add_eq_zero_right total
      obtain ⟨x, hx, -, xa, xc, -⟩ := exists_link a c
      refine ⟨x, x.swap, hx, hx.symm, ?_, fun h => ?_, fun h => ?_⟩
      · rw [opposite, swap, swap]; abel
      · exact xa h.2.1
      · have := h.2.1
        simp only [Matrix.cons_val] at this
        exact xc (by simpa using congrArg Prod.swap this)
    · refine ⟨a.swap, a'.swap, (hp _).symm, (hp _).symm, ?_, fun h => opposite h.1,
        fun h => ?_⟩
      · rw [swap, swap]; abel
      · have cc : c' = c.swap := h.1
        apply opposite
        refine inj _ _ (hp _) ?_
        rw [swap]
        rw [cc, swap, add_assoc, add_neg_cancel, add_zero] at total
        exact eq_neg_of_add_eq_zero_right total
  refine (signed_glue _ _ _).2 ⟨![vec x, vec x'], ?_, ?_⟩
  · have h8 := signed_eight ![a, a', x, x'] (fun i => by
      fin_cases i
      exacts [hp _, hp _, hx, hx']) (by rw [Fin.sum_univ_four]; exact link) first
    have port : (Sum.elim ((fun i => vec (p i)) ∘ .inl) ![vec x, vec x']) =
        fun k => vec (Sum.elim ![a, a'] ![x, x'] k) := by
      funext k
      rcases k with k | k <;> fin_cases k <;> rfl
    rw [port]
    refine signed_split twoTwo _ ?_
    have word : (fun i => vec (Sum.elim ![a, a'] ![x, x'] (twoTwo i))) =
        fun i => vec (![a, a', x, x'] i) := by
      funext i
      fin_cases i <;> rfl
    rw [word]
    exact h8
  · have zero' : vec c + vec c' + vec x.swap + vec x'.swap = 0 := by
      have e : vec c + vec c' + vec x.swap + vec x'.swap =
          (vec a + vec a' + vec c + vec c') - (vec a + vec a' + vec x + vec x') := by
        rw [swap, swap]; abel
      rw [e, total, link, sub_zero]
    have h8 := signed_eight ![c, c', x.swap, x'.swap] (fun i => by
      fin_cases i
      exacts [hp _, hp _, hx.symm, hx'.symm]) (by rw [Fin.sum_univ_four]; exact zero') second
    have port : (Sum.elim (-![vec x, vec x']) ((fun i => vec (p i)) ∘ .inr)) =
        fun k => vec (Sum.elim ![x.swap, x'.swap] ![c, c'] k) := by
      funext k
      rcases k with k | k <;> fin_cases k
      exacts [(swap x).symm, (swap x').symm, rfl, rfl]
    rw [port]
    refine signed_split (twoTwo.trans (Equiv.sumComm _ _)) _ ?_
    have word : (fun i => vec (Sum.elim ![x.swap, x'.swap] ![c, c']
        ((twoTwo.trans (Equiv.sumComm _ _)) i))) = fun i => vec (![c, c', x.swap, x'.swap] i) := by
      funext i
      fin_cases i <;> rfl
    rw [word]
    exact h8

end FiveCoverSigned
