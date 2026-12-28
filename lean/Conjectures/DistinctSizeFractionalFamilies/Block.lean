import Conjectures.DistinctSizeFractionalFamilies.Tower
import Conjectures.DistinctSizeFractionalFamilies.Sizes
import Conjectures.DistinctSizeFractionalFamilies.Realize
import Mathlib.Data.Fintype.EquivFin

/-!
# Units on a tower (Section 6.2)
-/

namespace DistinctSizeFractionalFamilies

open Finset

namespace Tower

variable {t : ℕ} (T : Tower t)

/-- The number `s(v)` attached to the node `v` of level `k` in the block of `B`. -/
noncomputable def nodeSize (B lam k : ℕ) (v : T.V) : ℕ :=
  B + dd T.G (t * Fintype.card T.V) lam k + (k + t * (Fintype.equivFin T.V v).val)

/-- The node `c` of level `l` belongs to the set `F(u, w)` of the linked pair `u` (level `h`),
`w` (level `i`), where `h < i`. -/
def Under (h i : ℕ) (u w : T.V) (l : ℕ) (c : T.V) : Prop :=
  h < i ∧ (∃ x, T.π h x = u ∧ T.π i x = w ∧ T.π l x = c) ∧ (l = h ∨ i ≤ l)

open Classical in
/-- `δ(p, q)` for `p = a` of level `j` and `q = b` of level `k`. -/
noncomputable def wt (B lam : ℕ) : ℕ → ℕ → T.V → T.V → ℕ
  | k, j, a, b => T.nodeSize B lam k b - T.nodeSize B lam j a - lam * T.G k -
      ∑ i : Fin k, ∑ h : Fin t, ∑ p : T.V × T.V,
        if T.Under h i.val p.1 p.2 j a ∧ T.Under h i.val p.1 p.2 k b then
          wt B lam i.val h p.1 p.2 else 0
termination_by k => k
decreasing_by exact i.2

open Classical in
/-- The sum of `w` over all levels `h < t` and pairs of nodes that satisfy `C`. -/
noncomputable def pairSum (w : ℕ → T.V × T.V → ℕ) (C : ℕ → T.V × T.V → Prop) : ℕ :=
  ∑ h : Fin t, ∑ p : T.V × T.V, if C h p then w h p else 0

/-- Kinds of units: one for every point of the tower and one for every pair of nodes. -/
abbrev Atom : Type := T.X ⊕ (Fin t × Fin t × (T.V × T.V))

/-- The nodes in the set `K_y` of a unit. -/
def Inc : T.Atom → Fin t × T.V → Prop
  | Sum.inl x, v => T.π v.1 x = v.2
  | Sum.inr y, v => T.Under y.1 y.2.1 y.2.2.1 y.2.2.2 v.1 v.2

open Classical in
/-- The number of units of each kind; it is `0` for pairs that are not linked. -/
noncomputable def num (B lam : ℕ) : T.Atom → ℕ
  | Sum.inl _ => lam
  | Sum.inr y => if y.1 < y.2.1 ∧ ∃ x, T.π y.1 x = y.2.2.1 ∧ T.π y.2.1 x = y.2.2.2 then
      T.wt B lam y.2.1 y.1 y.2.2.1 y.2.2.2 else 0

variable {T}

theorem Under.all {h i l : ℕ} {u w c : T.V} (H : T.Under h i u w l c) (hl : l < t) (x : T.X)
    (h1 : T.π h x = u) (h2 : T.π i x = w) : T.π l x = c := by
  obtain ⟨hhi, ⟨y, a1, a2, a3⟩, h3⟩ := H
  rcases h3 with rfl | h3
  · rw [h1, ← a1, a3]
  · rw [← a3]
    exact T.agree h i l hhi h3 hl x y (h1.trans a1.symm) (h2.trans a2.symm)

theorem level_offset_lt {k : ℕ} (hk : k < t) (v : T.V) :
    k + t * (Fintype.equivFin T.V v).val < t * Fintype.card T.V := by
  have := (Fintype.equivFin T.V v).2
  calc k + t * (Fintype.equivFin T.V v).val < t + t * (Fintype.equivFin T.V v).val := by omega
    _ = t * ((Fintype.equivFin T.V v).val + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left t this

/-- `s` increases with the level. -/
theorem nodeSize_lt {B lam j k : ℕ} (hjk : j < k) (hk : k < t) (a b : T.V) :
    T.nodeSize B lam j a < T.nodeSize B lam k b := by
  have h1 := level_offset_lt (hjk.trans hk) a
  have h2 := dd_add_le (G := T.G) (h := t * Fintype.card T.V) (lam := lam) hjk
  unfold nodeSize
  omega

theorem count_pairs {h i : ℕ} (hhi : h < i) (hi : i < t) (A : Finset T.X)
    (Q : Finset (T.V × T.V))
    (hQ : ∀ p ∈ Q, (∃ x, T.π h x = p.1 ∧ T.π i x = p.2) ∧
      ∀ x, T.π h x = p.1 → T.π i x = p.2 → x ∈ A) : Q.card * T.G i ≤ A.card := by
  have h1 : (A.filter fun x => (T.π h x, T.π i x) ∈ Q).card =
      ∑ p ∈ Q, ((A.filter fun x => (T.π h x, T.π i x) ∈ Q).filter
        fun x => (T.π h x, T.π i x) = p).card :=
    card_eq_sum_card_fiberwise fun x hx => (mem_filter.1 hx).2
  refine le_trans ?_ (card_filter_le A fun x => (T.π h x, T.π i x) ∈ Q)
  rw [h1, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨⟨x, hx1, hx2⟩, hA⟩ := hQ p hp
  have hne : (univ.filter fun x => T.π h x = p.1 ∧ T.π i x = p.2).card ≠ 0 :=
    (card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx1, hx2⟩⟩).ne'
  rw [← (T.inter h i hhi hi p.1 p.2).resolve_left hne]
  refine card_le_card fun y hy => ?_
  obtain ⟨-, hy1, hy2⟩ := mem_filter.1 hy
  have e : (T.π h y, T.π i y) = p := Prod.ext hy1 hy2
  exact mem_filter.2 ⟨mem_filter.2 ⟨hA y hy1 hy2, by rw [e]; exact hp⟩, e⟩

/-- Pairs of levels below `i` contribute at most `i (|A| / G_i) Δ_i`, if their fibres lie in `A`. -/
theorem sum_wt_le {B lam i : ℕ} (hi : i < t) (hG : 1 ≤ i → 1 ≤ T.G i) (A : Finset T.X)
    (C : ℕ → T.V × T.V → Prop)
    (hC : ∀ h p, C h p → h < i ∧ (∃ x, T.π h x = p.1 ∧ T.π i x = p.2) ∧
      ∀ x, T.π h x = p.1 → T.π i x = p.2 → x ∈ A)
    (d : ℕ) (hd : ∀ h p, C h p → T.wt B lam i h p.1 p.2 ≤ d) :
    T.pairSum (fun h p => T.wt B lam i h p.1 p.2) C ≤ i * (A.card / T.G i) * d := by
  classical
  have h1 : ∀ h : Fin t, ∑ p : T.V × T.V, (if C h p then T.wt B lam i h p.1 p.2 else 0) ≤
      if h.val < i then (A.card / T.G i) * d else 0 := by
    intro h
    split_ifs with hhi
    · rw [← sum_filter]
      refine (sum_le_card_nsmul _ _ d fun p hp => hd h p (mem_filter.1 hp).2).trans ?_
      rw [smul_eq_mul]
      refine Nat.mul_le_mul_right d ((Nat.le_div_iff_mul_le (hG (by omega))).2 ?_)
      exact count_pairs hhi hi A _ fun p hp => (hC h p (mem_filter.1 hp).2).2
    · refine (sum_eq_zero fun p _ => ?_).le
      rw [ite_eq_right]
      exact fun hp => hhi (hC h p hp).1
  refine (sum_le_sum fun h _ => h1 h).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun h => if h < i then (A.card / T.G i) * d else 0) t,
    ← sum_filter, sum_const, smul_eq_mul, mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have : (range t).filter (· < i) ⊆ range i := fun x hx => mem_range.2 (mem_filter.1 hx).2
  simpa using card_le_card this

theorem wt_eq (B lam k j : ℕ) (a b : T.V) :
    T.wt B lam k j a b = T.nodeSize B lam k b - T.nodeSize B lam j a - lam * T.G k -
      ∑ i ∈ range k, T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
        (fun h p => T.Under h i p.1 p.2 j a ∧ T.Under h i p.1 p.2 k b) := by
  rw [wt, Finset.sum_range]
  simp only [pairSum]
  congr!

/-- The claim of Section 6.2: the recursion for `δ` has no truncated subtraction, and
`δ(p, q) ≤ Δ_k`. -/
theorem wt_spec {B lam : ℕ} (hG : ∀ i, 1 ≤ i → i < t → 1 ≤ T.G i) (k : ℕ) (hk : k < t) :
    ∀ j, j < k → ∀ a b, (∃ x, T.π j x = a ∧ T.π k x = b) →
      (T.wt B lam k j a b + ∑ i ∈ range k, T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
        (fun h p => T.Under h i p.1 p.2 j a ∧ T.Under h i p.1 p.2 k b) + lam * T.G k + T.nodeSize B lam j a =
        T.nodeSize B lam k b) ∧
      T.wt B lam k j a b ≤ del T.G (t * Fintype.card T.V) lam k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    classical
    intro j hjk a b hx
    have hA : (univ.filter fun x => T.π j x = a ∧ T.π k x = b).card = T.G k := by
      refine (T.inter j k hjk hk a b).resolve_left ?_
      obtain ⟨x, hx⟩ := hx
      exact (card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩).ne'
    have hsum : ∑ i ∈ range k, T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
        (fun h p => T.Under h i p.1 p.2 j a ∧ T.Under h i p.1 p.2 k b) ≤
        ∑ i ∈ range k, i * (T.G k / T.G i) * del T.G (t * Fintype.card T.V) lam i := by
      refine sum_le_sum fun i hi => ?_
      have hik := mem_range.1 hi
      rw [← hA]
      refine sum_wt_le (hik.trans hk) (fun h => hG i h (hik.trans hk)) _
        _ ?_ _ ?_
      · rintro h p ⟨h1, h2⟩
        obtain ⟨x, a1, a2, -⟩ := h1.2.1
        refine ⟨h1.1, ⟨x, a1, a2⟩, fun y b1 b2 => mem_filter.2 ⟨mem_univ _, ?_, ?_⟩⟩
        · exact h1.all (hjk.trans hk) y b1 b2
        · exact h2.all hk y b1 b2
      · rintro h p ⟨h1, h2⟩
        obtain ⟨x, a1, a2, -⟩ := h1.2.1
        exact (ih i hik (hik.trans hk) h h1.1 p.1 p.2 ⟨x, a1, a2⟩).2
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e1 := del_succ (G := T.G) (h := t * Fintype.card T.V) (lam := lam) k'
    have e2 := dd_succ (G := T.G) (h := t * Fintype.card T.V) (lam := lam) k'
    have e3 : dd T.G (t * Fintype.card T.V) lam j ≤ dd T.G (t * Fintype.card T.V) lam k' := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with c | c
      · have := dd_add_le (G := T.G) (h := t * Fintype.card T.V) (lam := lam) c; omega
      · rw [c]
    have o1 := level_offset_lt (hjk.trans hk) a
    have o2 := level_offset_lt hk b
    have hw := T.wt_eq B lam (k' + 1) j a b
    have s1 : T.nodeSize B lam j a = B + dd T.G (t * Fintype.card T.V) lam j +
      (j + t * (Fintype.equivFin T.V a).val) := rfl
    have s2 : T.nodeSize B lam (k' + 1) b = B + dd T.G (t * Fintype.card T.V) lam (k' + 1) +
      (k' + 1 + t * (Fintype.equivFin T.V b).val) := rfl
    constructor <;> omega

open Classical in
/-- The multiplicity of the units containing all nodes of a nonempty set `S`, split by kind. -/
theorem mult_eq (B lam : ℕ) (S : Finset (Fin t × T.V)) (hS : S.Nonempty) :
    mult (T.num B lam) T.Inc S =
      lam * (univ.filter fun x => ∀ v ∈ S, T.π v.1 x = v.2).card +
      ∑ i ∈ range t, T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
        (fun h p => ∀ v ∈ S, T.Under h i p.1 p.2 v.1 v.2) := by
  rw [mult, sum_filter, Fintype.sum_sum_type]
  congr 1
  · rw [← sum_filter]
    refine (sum_const lam).trans ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext x
    rw [mem_filter, mem_filter]
    rfl
  · rw [Fintype.sum_prod_type, sum_congr rfl fun h _ => Fintype.sum_prod_type _, sum_comm,
      ← Fin.sum_univ_eq_sum_range (fun i => T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
        (fun h p => ∀ v ∈ S, T.Under h i p.1 p.2 v.1 v.2)) t]
    refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => sum_congr rfl fun p _ => ?_
    by_cases c : ∀ v ∈ S, T.Under h i p.1 p.2 v.1 v.2
    · obtain ⟨v, hv⟩ := hS
      obtain ⟨c1, ⟨x, c2, c3, -⟩, -⟩ := c v hv
      rw [ite_eq_left c]
      refine (ite_eq_left (show ∀ v ∈ S, T.Inc (Sum.inr (h, i, p)) v from c)).trans ?_
      exact ite_eq_left ⟨c1, x, c2, c3⟩
    · rw [ite_eq_right c]
      exact ite_eq_right (show ¬ ∀ v ∈ S, T.Inc (Sum.inr (h, i, p)) v from c)

/-- **(6.2)** for nodes of two levels that lie in a common unit. -/
theorem mult_pair {B lam : ℕ} (hG : ∀ i, 1 ≤ i → i < t → 1 ≤ T.G i) {j k : Fin t} (hjk : j < k)
    {a b : T.V} (hx : ∃ x, T.π j x = a ∧ T.π k x = b) :
    mult (T.num B lam) T.Inc {(j, a), (k, b)} + T.nodeSize B lam j a = T.nodeSize B lam k b := by
  classical
  have hA : (univ.filter fun x => T.π j x = a ∧ T.π k x = b).card = T.G k := by
    refine (T.inter j k hjk k.2 a b).resolve_left ?_
    obtain ⟨x, hx⟩ := hx
    exact (card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩).ne'
  rw [mult_eq B lam _ ⟨_, mem_insert_self _ _⟩, ← (wt_spec hG k k.2 j hjk a b hx).1]
  have e1 : (univ.filter fun x => ∀ v ∈ ({(j, a), (k, b)} : Finset (Fin t × T.V)),
      T.π v.1 x = v.2) = univ.filter fun x => T.π j x = a ∧ T.π k x = b := by
    ext x; simp
  have e2 : ∀ i, (fun (h : ℕ) (p : T.V × T.V) => ∀ v ∈ ({(j, a), (k, b)} : Finset (Fin t × T.V)),
      T.Under h i p.1 p.2 v.1 v.2) =
      fun h p => T.Under h i p.1 p.2 j a ∧ T.Under h i p.1 p.2 k b := by
    intro i; funext h p; simp
  simp only [e2]
  rw [e1, hA]
  have e3 : ∑ i ∈ range t, T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
        (fun h p => T.Under h i p.1 p.2 j a ∧ T.Under h i p.1 p.2 k b) =
      ∑ i ∈ range (k.val + 1), T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
        (fun h p => T.Under h i p.1 p.2 j a ∧ T.Under h i p.1 p.2 k b) := by
    symm
    refine sum_subset (range_subset_range.2 k.2) fun i _ hi => ?_
    have hki : k.val < i := by
      by_contra c; exact hi (mem_range.2 (by omega))
    refine sum_eq_zero fun h _ => sum_eq_zero fun p _ => ite_eq_right ?_
    rintro ⟨c1, c2⟩
    have hjk' : j.val < k.val := hjk
    have c3 := c1.2.2
    have c4 := c2.2.2
    omega
  have e4 : T.pairSum (fun h p => T.wt B lam k h p.1 p.2)
      (fun h p => T.Under h k p.1 p.2 j a ∧ T.Under h k p.1 p.2 k b) = T.wt B lam k j a b := by
    have hjk' : j.val < k.val := hjk
    rw [pairSum, sum_eq_single j, sum_eq_single (a, b)]
    · refine ite_eq_left ?_
      obtain ⟨x, h1, h2⟩ := hx
      exact ⟨⟨hjk', ⟨x, h1, h2, h1⟩, Or.inl rfl⟩, ⟨hjk', ⟨x, h1, h2, h2⟩, Or.inr le_rfl⟩⟩
    · intro p _ hp
      refine ite_eq_right ?_
      rintro ⟨c1, c2⟩
      apply hp
      obtain ⟨x, d1, d2, d3⟩ := c1.2.1
      obtain ⟨y, d4, d5, d6⟩ := c2.2.1
      exact Prod.ext (d1.symm.trans d3) (d5.symm.trans d6)
    · intro h; exact absurd (mem_univ _) h
    · intro h _ hh
      refine sum_eq_zero fun p _ => ite_eq_right ?_
      rintro ⟨c1, -⟩
      have c3 := c1.2.2
      apply hh
      apply Fin.ext
      omega
    · intro h; exact absurd (mem_univ _) h
  rw [e3, sum_range_succ, e4]
  ring

/-- The nodes of a unit lie on the path of a point (part of Property 1). -/
theorem exists_path (y : T.Atom) (hy : ∃ v, T.Inc y v) :
    ∃ x, ∀ v : Fin t × T.V, T.Inc y v → T.π v.1 x = v.2 := by
  obtain ⟨v₀, hy⟩ := hy
  rcases y with x | ⟨h, i, u, w⟩
  · exact ⟨x, fun v hv => hv⟩
  · obtain ⟨-, ⟨x, a1, a2, -⟩, -⟩ := hy
    exact ⟨x, fun v hv => Under.all hv v.1.2 x a1 a2⟩

/-- Property 2: a unit that contains two nodes of a path also contains the later nodes. -/
theorem inc_of_inc {j k l : Fin t} (hjk : j < k) (hkl : k < l) {a b c : T.V}
    (hx : ∃ y, T.Inc y (j, a) ∧ T.Inc y (k, b) ∧ T.Inc y (l, c)) (y : T.Atom)
    (h1 : T.Inc y (j, a)) (h2 : T.Inc y (k, b)) : T.Inc y (l, c) := by
  obtain ⟨z, z1, z2, z3⟩ := hx
  obtain ⟨x₀, hx₀⟩ := exists_path z ⟨_, z1⟩
  have p1 := hx₀ _ z1
  have p2 := hx₀ _ z2
  have p3 := hx₀ _ z3
  have hjk' : j.val < k.val := hjk
  have hkl' : k.val < l.val := hkl
  have hall : ∀ x, T.π j x = a → T.π k x = b → T.π l x = c := fun x q1 q2 =>
    (T.agree j k l hjk' hkl'.le l.2 x x₀ (q1.trans p1.symm) (q2.trans p2.symm)).trans p3
  rcases y with x | ⟨h, i, u, w⟩
  · exact hall x h1 h2
  · obtain ⟨d1, ⟨x, a1, a2, a3⟩, d3⟩ := h1
    have a4 := Under.all h2 k.2 x a1 a2
    have d4 : k.val = h.val ∨ i.val ≤ k.val := h2.2.2
    refine ⟨d1, ⟨x, a1, a2, hall x a3 a4⟩, Or.inr ?_⟩
    change i.val ≤ l.val
    change j.val = h.val ∨ i.val ≤ j.val at d3
    change h.val < i.val at d1
    omega

/-- Property 3: a node lies in at least `λ L` and at most `(1 + 1/t) λ L` units. -/
theorem mult_single {B lam R : ℕ} (hR : R = 3 * t * (t + 1).factorial)
    (hl : 2 * (t * Fintype.card T.V) * R ≤ lam)
    (hG1 : ∀ i, 1 ≤ i → i < t → 1 ≤ T.G i)
    (hG : ∀ i, 1 ≤ i → i + 1 < t → R * T.G i ≤ T.G (i + 1)) (v : Fin t × T.V) :
    lam * T.L ≤ mult (T.num B lam) T.Inc {v} ∧
      t * mult (T.num B lam) T.Inc {v} ≤ (t + 1) * (lam * T.L) := by
  classical
  obtain ⟨l, c⟩ := v
  have ht : 0 < t := l.pos
  have hA : (univ.filter fun x => T.π l x = c).card = T.L := T.fibre l l.2 c
  have hR' : 3 * t.factorial ≤ R := by
    rw [hR]
    calc 3 * t.factorial ≤ 3 * (t + 1).factorial :=
          Nat.mul_le_mul_left 3 (Nat.factorial_le (Nat.le_succ t))
      _ ≤ 3 * t * (t + 1).factorial := Nat.mul_le_mul_right _ (by omega)
  rw [mult_eq B lam _ ⟨_, mem_singleton_self _⟩]
  simp only [mem_singleton, forall_eq]
  rw [hA]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  set E := ∑ i ∈ range t, T.pairSum (fun h p => T.wt B lam i h p.1 p.2)
    (fun h p => T.Under h i p.1 p.2 l c) with hE
  have h1 : E ≤ ∑ i ∈ range t, i * (T.L / T.G i) * del T.G (t * Fintype.card T.V) lam i := by
    refine sum_le_sum fun i hi => ?_
    have hit := mem_range.1 hi
    rw [← hA]
    refine sum_wt_le hit (fun h => hG1 i h hit) _ _ ?_ _ ?_
    · intro h p h1
      obtain ⟨x, a1, a2, -⟩ := h1.2.1
      exact ⟨h1.1, ⟨x, a1, a2⟩, fun y b1 b2 =>
        mem_filter.2 ⟨mem_univ _, h1.all l.2 y b1 b2⟩⟩
    · intro h p h1
      obtain ⟨x, a1, a2, -⟩ := h1.2.1
      exact (wt_spec hG1 i hit h h1.1 p.1 p.2 ⟨x, a1, a2⟩).2
  have h2 : R * ∑ i ∈ range t, i * (T.L / T.G i) * del T.G (t * Fintype.card T.V) lam i ≤
      3 * (lam * T.L) * ∑ i ∈ range t, i * (i + 1).factorial := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc R * (i * (T.L / T.G i) * del T.G (t * Fintype.card T.V) lam i)
        = i * (T.L / T.G i) * (R * del T.G (t * Fintype.card T.V) lam i) := by ring
      _ ≤ i * (T.L / T.G i) * (3 * (i + 1).factorial * (lam * T.G i)) :=
          Nat.mul_le_mul_left _ (del_le hR' hl hG1 hG i (mem_range.1 hi))
      _ = i * (3 * (i + 1).factorial * (lam * (T.L / T.G i * T.G i))) := by ring
      _ ≤ i * (3 * (i + 1).factorial * (lam * T.L)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.div_mul_le_self _ _)))
      _ = _ := by ring
  have h3 : ∑ i ∈ range t, i * (i + 1).factorial ≤ (t + 1).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact (Nat.le_add_left _ 1).trans (sum_mul_factorial k)
  have h4 : (3 * (t + 1).factorial) * (t * E) ≤ (3 * (t + 1).factorial) * (lam * T.L) := by
    calc (3 * (t + 1).factorial) * (t * E) = R * E := by rw [hR]; ring
      _ ≤ _ := (Nat.mul_le_mul_left R h1).trans h2
      _ ≤ _ := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
  nlinarith

/-- The number of units, compared with the incidences. -/
theorem sum_num_le (B lam : ℕ) (ht : 0 < t) :
    ∑ y, T.num B lam y + t * Fintype.card T.V * (lam * T.L) ≤
      lam * (Fintype.card T.V * T.L) + ∑ v, mult (T.num B lam) T.Inc {v} := by
  classical
  have h1 : ∑ v, mult (T.num B lam) T.Inc {v} =
      ∑ y, T.num B lam y * (univ.filter fun v => T.Inc y v).card := by
    have : ∀ v, mult (T.num B lam) T.Inc {v} = ∑ y, if T.Inc y v then T.num B lam y else 0 := by
      intro v
      rw [mult, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      simp
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h2 : ∑ x : T.X, T.num B lam (Sum.inl x) = lam * (Fintype.card T.V * T.L) := by
    rw [← T.card_X ht]
    change ∑ _x : T.X, lam = _
    rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have h3 : ∑ x : T.X, T.num B lam (Sum.inl x) *
      (univ.filter fun v => T.Inc (Sum.inl x) v).card = t * Fintype.card T.V * (lam * T.L) := by
    have e : ∀ x : T.X, (univ.filter fun v => T.Inc (Sum.inl x) v).card = t := by
      intro x
      have : (univ.filter fun v => T.Inc (Sum.inl x) v) =
          univ.image fun l : Fin t => (l, T.π l x) := by
        ext ⟨l, c⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, exists_eq_left]
        rfl
      rw [this, card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1, card_univ,
        Fintype.card_fin]
    simp_rw [e]
    rw [← sum_mul, h2]; ring
  have h4 : ∑ y, T.num B lam (Sum.inr y) ≤ ∑ y, T.num B lam (Sum.inr y) *
      (univ.filter fun v => T.Inc (Sum.inr y) v).card := by
    refine sum_le_sum fun y _ => ?_
    by_cases c : y.1 < y.2.1 ∧ ∃ x, T.π y.1 x = y.2.2.1 ∧ T.π y.2.1 x = y.2.2.2
    · refine Nat.le_mul_of_pos_right _ (card_pos.2 ⟨(y.1, y.2.2.1), mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
      obtain ⟨c1, x, c2, c3⟩ := c
      exact ⟨c1, ⟨x, c2, c3, c2⟩, Or.inl rfl⟩
    · have : T.num B lam (Sum.inr y) = 0 := ite_eq_right c
      rw [this]; exact Nat.zero_le _
  rw [h2, h3]
  omega

end Tower

end DistinctSizeFractionalFamilies
