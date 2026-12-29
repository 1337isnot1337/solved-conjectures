import Conjectures.FoxWigdersonRemovalThresholds.Template
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Lower bounds for the linear removal threshold

Let `H` have chromatic number `r`. The linear removal threshold is at least `(r - 3) / (r - 2)`; it is
at least `(r - 2) / (r - 1)` if `H` has no critical edge, and at least `(2 r - 5) / (2 r - 3)` if `H`
is not `r`-near-acyclic.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

/-! ## Complete multipartite templates -/

/-- A dense complete graph with vertices `inl i` and a sparse complete graph with vertices `inr j`,
which are joined to all dense vertices except `inl 0`. -/
def multiTemplate (q m : ℕ) : SimpleGraph (Fin (q + 1) ⊕ Fin m) where
  Adj x y := (Sum.elim id 0 x : Fin (q + 1)) ≠ Sum.elim id 0 y ∨
    ∃ j j', j ≠ j' ∧ x = .inr j ∧ y = .inr j'
  symm := ⟨fun _ _ h => h.imp Ne.symm fun ⟨j, j', h1, h2, h3⟩ => ⟨j', j, h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h rfl) fun ⟨_, _, h1, h2, h3⟩ =>
    h1 (Sum.inr_injective (h2.symm.trans h3))⟩

theorem le_linRemovalThreshold_of_multi {W : Type*} [Fintype W] {H : SimpleGraph W} (q : ℕ) {m : ℕ}
    (hm : H.Colorable m) (h3 : ∀ (S : Set W) (c : W → Fin (q + 1)),
      (∀ u v, H.Adj u v → c u = c v → u ∈ S ∧ v ∈ S) → 3 ≤ S.ncard) :
    (q : ℝ) / (q + 1) ≤ linRemovalThreshold H := by
  classical
  obtain ⟨c₀⟩ := hm
  refine le_linRemovalThreshold_of_template (multiTemplate q m)
    (Sum.elim (fun _ => 1 / (q + 1 : ℝ)) fun _ => 0) ?_ ?_ (fun x => ?_)
    ⟨fun u => .inr (c₀ u), fun {u v} huv => .inr ⟨_, _, c₀.valid huv, rfl, rfl⟩⟩ fun f => ?_
  · rintro (i | j)
    · simp only [Sum.elim_inl]; positivity
    · exact le_rfl
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_zero, add_zero]
    push_cast
    field_simp
  · have h1 : ((univ.erase (Sum.elim id 0 x : Fin (q + 1))).map ⟨Sum.inl, Sum.inl_injective⟩ :
        Finset (Fin (q + 1) ⊕ Fin m)) ⊆ univ.filter fun w => (multiTemplate q m).Adj x w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hw
      exact mem_filter.2 ⟨mem_univ _, .inl (mem_erase.1 hi).1.symm⟩
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg h1 fun w _ _ => ?_)
    · rw [sum_map]
      simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, sum_const, nsmul_eq_mul]
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      ring
    · rcases w with i | j
      · simp only [Sum.elim_inl]; positivity
      · exact le_rfl
  · have h1 := h3 {u | ∃ j, f u = .inr j} (fun u => Sum.elim id 0 (f u)) (fun u v huv he => by
      obtain ⟨j, j', -, h1, h2⟩ := (f.map_adj huv).resolve_left (not_not.2 he)
      exact ⟨⟨j, h1⟩, ⟨j', h2⟩⟩)
    refine h1.trans ?_
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _)
    obtain ⟨j, hj⟩ := hu
    simp [hj]

section

variable {W : Type*} {H : SimpleGraph W}

theorem not_colorable_of_lt {r k : ℕ} (hr : H.chromaticNumber = r) (hk : k < r) :
    ¬ H.Colorable k := fun h => by
  have := h.chromaticNumber_le
  rw [hr] at this
  exact absurd (by exact_mod_cast this) (not_le.2 hk)

theorem colorable_of_eq {r : ℕ} (hr : H.chromaticNumber = r) : H.Colorable r :=
  chromaticNumber_le_iff_colorable.1 hr.le

variable [Fintype W]

/-- The bound `(r - 3) / (r - 2)` for all graphs with chromatic number `r = q + 3`. -/
theorem le_linRemovalThreshold_general (q : ℕ) (hr : H.chromaticNumber = (q + 3 : ℕ)) :
    (q : ℝ) / (q + 1) ≤ linRemovalThreshold H := by
  classical
  refine le_linRemovalThreshold_of_multi q (colorable_of_eq hr) fun S c hc => ?_
  by_contra! hS
  refine not_colorable_of_lt hr (show q + 2 < q + 3 by omega) ?_
  have key : ∃ x, ∀ u ∈ S, ∀ v ∈ S, u ≠ x → v ≠ x → u = v := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨x⟩ : Nonempty W := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact not_colorable_of_lt hr (show 0 < q + 3 by omega) (.of_isEmpty _)
      exact ⟨x, fun u hu => absurd hu (Set.notMem_empty u)⟩
    · refine ⟨x, fun u hu v hv hux hvx => ?_⟩
      by_contra huv
      have h1 : ({x, u, v} : Set W) ⊆ S := by
        rintro w (rfl | rfl | rfl) <;> assumption
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      rw [Set.ncard_eq_three.2 ⟨x, u, v, hux.symm, hvx.symm, huv, rfl⟩] at h2
      omega
  obtain ⟨x, hx⟩ := key
  have h1 : H.Coloring (Option (Fin (q + 1))) :=
    Coloring.mk (fun u => if u = x then none else some (c u)) fun {u v} huv he => by
      by_cases hu : u = x <;> by_cases hv : v = x
      · exact huv.ne (hu.trans hv.symm)
      · simp [hu, hv] at he
      · simp [hu, hv] at he
      · simp only [hu, hv, ite_false, Option.some.injEq] at he
        obtain ⟨h1, h2⟩ := hc u v huv he
        exact huv.ne (hx u h1 v h2 hu hv)
  simpa using h1.colorable

/-- The bound `(r - 2) / (r - 1)` for graphs with chromatic number `r = q + 2` and no critical
edge. -/
theorem le_linRemovalThreshold_of_no_critical (q : ℕ) (hr : H.chromaticNumber = (q + 2 : ℕ))
    (hcrit : ∀ u v, ¬ IsCriticalEdge H u v) : (q : ℝ) / (q + 1) ≤ linRemovalThreshold H := by
  classical
  refine le_linRemovalThreshold_of_multi q (colorable_of_eq hr) fun S c hc => ?_
  by_contra! hS
  obtain ⟨u, v, huv, he⟩ : ∃ u v, H.Adj u v ∧ c u = c v := by
    by_contra! h
    exact not_colorable_of_lt hr (show q + 1 < q + 2 by omega) ⟨Coloring.mk c fun {u v} => h u v⟩
  obtain ⟨hu, hv⟩ := hc u v huv he
  have hS' : S = {u, v} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro w (rfl | rfl) <;> assumption
    · rw [Set.ncard_pair huv.ne]; omega
  refine hcrit u v ⟨huv, ?_⟩
  have h1 : (H.deleteEdges {s(u, v)}).Colorable (q + 1) := ⟨Coloring.mk c fun {a b} hab he' => by
    rw [deleteEdges_adj] at hab
    obtain ⟨ha, hb⟩ := hc a b hab.1 he'
    rw [hS'] at ha hb
    refine hab.2 ?_
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab.1.ne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab.1.ne⟩
  refine h1.chromaticNumber_le.trans_lt ?_
  rw [hr]
  exact_mod_cast Nat.lt_succ_self _

end

/-! ## Graphs that are not near-acyclic -/

/-- The parity of a walk whose support has a proper colouring in two colours. -/
theorem even_length_iff_of_bool {V : Type*} {G : SimpleGraph V} (col : V → Bool) :
    ∀ {u v : V} (c : G.Walk u v), (∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → col a ≠ col b) →
      (Even c.length ↔ col u = col v) := by
  intro u v c
  induction c with
  | nil => simp
  | @cons a b w hab c ih =>
    intro h
    have h1 := ih fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
    have h2 := h a (by simp) b (by simp) hab
    rw [Walk.length_cons, Nat.even_add_one, h1]
    cases hu : col a <;> cases hv : col b <;> cases hw : col w <;> simp_all

/-- A graph whose edges all join two given vertices is a forest. -/
theorem isAcyclic_of_edge {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : ∀ a b, G.Adj a b → a = x ∨ a = y) : G.IsAcyclic := by
  classical
  rw [isAcyclic_iff_free_cycleGraph]
  rintro n hn ⟨f⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : ∀ v : Fin (n + 2), f v = x ∨ f v = y := fun v =>
    h _ (f (v + 1)) (f.toHom.map_adj (by rw [cycleGraph_adj]; right; simp))
  have h2 : (univ.image f : Finset V) ⊆ {x, y} := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := mem_image.1 hz
    simpa using h1 v
  have h3 := card_le_card h2
  have h4 : (univ.image f).card = n + 2 := by
    rw [card_image_of_injective univ (f := f) f.injective, card_univ, Fintype.card_fin]
  have := card_le_two (a := x) (b := y)
  omega

/-- The template of Proposition 3. The dense vertices are `inl (inl j)`, for the sets `I_j`, and
`inl (inr a)`, for `V_1, V_2, V_3`; the sparse ones are `inr (inl j)` and `inr (inr a)`. -/
def nearTemplate (p : ℕ) : SimpleGraph ((Fin p ⊕ Fin 3) ⊕ (Fin p ⊕ Fin 3)) where
  Adj x y := x ≠ y ∧ match x, y with
    | .inl (.inr a), .inl (.inr b) => a = 1 ∨ b = 1
    | .inl (.inr a), .inr (.inr b) => a = b
    | .inr (.inr a), .inl (.inr b) => a = b
    | .inl (.inl i), .inr (.inl j) => i ≠ j
    | .inr (.inl i), .inl (.inl j) => i ≠ j
    | _, _ => True
  symm := ⟨by
    rintro ((i | a) | (i | a)) ((j | b) | (j | b)) ⟨h, h'⟩ <;> refine ⟨h.symm, ?_⟩ <;>
      first | trivial | exact h'.symm⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem nearTemplate_dense {p : ℕ} {a b : Fin 3}
    (h : (nearTemplate p).Adj (.inl (.inr a)) (.inl (.inr b))) : a ≠ b ∧ (a = 1 ∨ b = 1) :=
  ⟨fun e => h.1 (by rw [e]), h.2⟩

theorem nearTemplate_cross {p : ℕ} {a b : Fin 3}
    (h : (nearTemplate p).Adj (.inl (.inr a)) (.inr (.inr b))) : a = b := h.2

/-- The class of a vertex of `nearTemplate p` in the partition into `p + 2` classes. -/
def nearClassOf (p : ℕ) : (Fin p ⊕ Fin 3) ⊕ (Fin p ⊕ Fin 3) → Fin p ⊕ Bool
  | .inl (.inl i) => .inl i
  | .inr (.inl i) => .inl i
  | .inl (.inr a) => .inr (decide (a = 1))
  | .inr (.inr a) => .inr (decide (a ≠ 1))

/-- The only edges inside a class join `W_1` and `W_3`. -/
theorem nearClassOf_eq {p : ℕ} {x y : (Fin p ⊕ Fin 3) ⊕ (Fin p ⊕ Fin 3)}
    (h : (nearTemplate p).Adj x y) (he : nearClassOf p x = nearClassOf p y) :
    (x = .inr (.inr 0) ∧ y = .inr (.inr 2)) ∨ (x = .inr (.inr 2) ∧ y = .inr (.inr 0)) := by
  rcases x with (i | a) | (i | a) <;> rcases y with (j | b) | (j | b) <;>
    simp only [nearClassOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he
  · exact absurd (by rw [he]) h.1
  · exact absurd he h.2
  · obtain ⟨h1, h2⟩ := nearTemplate_dense h
    rcases h2 with rfl | rfl
    · exact absurd (by simpa using he.symm) h1.symm
    · exact absurd (by simpa using he) h1
  · obtain rfl := nearTemplate_cross h
    fin_cases a <;> simp at he
  · exact absurd he h.2
  · exact absurd (by rw [he]) h.1
  · obtain rfl := nearTemplate_cross h.symm
    fin_cases b <;> simp at he
  · have h1 : a ≠ b := fun e => h.1 (by rw [e])
    fin_cases a <;> fin_cases b <;> simp_all

/-- If a homomorphism to the template has only the two ends of an edge in the sparse part, then the
graph is `r`-near-acyclic. -/
theorem isRNearAcyclic_of_hom {W : Type*} {H : SimpleGraph W} (p : ℕ)
    (hr : H.chromaticNumber = (p + 3 : ℕ)) (f : H →g nearTemplate p) {x y : W} (hxy : H.Adj x y)
    (hx : f x = .inr (.inr 0)) (hy : f y = .inr (.inr 2))
    (hz : ∀ u z, f u = .inr z → u = x ∨ u = y) : IsRNearAcyclic (p + 3) H := by
  classical
  let I : Fin (p + 3 - 3) → Set W := fun i => {u | f u = .inl (.inl i)}
  refine ⟨by omega, hr, I, fun i u hu v hv _ huv => ?_, ?_⟩
  · have h1 := f.map_adj huv
    rw [show f u = _ from hu, show f v = _ from hv] at h1
    exact h1.1 rfl
  set X : Set W := (⋃ i, I i)ᶜ with hX
  have hcase : ∀ u : X, (∃ a, f u = .inl (.inr a)) ∨ (u : W) = x ∨ (u : W) = y := by
    intro u
    rcases hu : f u with (i | a) | z
    · exact absurd (Set.mem_iUnion.2 ⟨i, hu⟩) u.2
    · exact .inl ⟨a, rfl⟩
    · exact .inr (hz _ _ hu)
  -- adjacency of the vertices of `V_2`
  have hV2 : ∀ u v : X, f u = .inl (.inr 1) → H.Adj u v → f v = .inl (.inr 0) ∨
      f v = .inl (.inr 2) := by
    intro u v hu huv
    have h1 := f.map_adj huv
    rcases hcase v with ⟨a, ha⟩ | h | h
    · rw [hu, ha] at h1
      fin_cases a
      · exact .inl ha
      · exact absurd rfl h1.1
      · exact .inr ha
    · rw [hu, h, hx] at h1
      exact absurd (nearTemplate_cross h1) (by decide)
    · rw [hu, h, hy] at h1
      exact absurd (nearTemplate_cross h1) (by decide)
  let S : Set X := {u | f u = .inl (.inr 0) ∨ f u = .inl (.inr 2)}
  have hSc : ∀ u : X, u ∉ S → f u = .inl (.inr 1) ∨ (u : W) = x ∨ (u : W) = y := by
    intro u hu
    rcases hcase u with ⟨a, ha⟩ | h
    · refine .inl ?_
      fin_cases a
      · exact absurd (.inl ha) hu
      · exact ha
      · exact absurd (.inr ha) hu
    · exact .inr h
  have hSind : ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v := by
    intro u hu v hv huv
    have h1 := f.map_adj huv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at h1 <;>
      exact absurd (nearTemplate_dense h1).2 (by decide)
  have hxS : ∀ u : X, (u : W) = x ∨ (u : W) = y → u ∉ S := by
    rintro u (h | h) (h' | h') <;> rw [h] at h' <;> simp [hx, hy] at h'
  -- two adjacent vertices outside `S` are `x` and `y`
  have hF : ∀ u v : X, u ∉ S → v ∉ S → H.Adj u v → (u : W) = x ∨ (u : W) = y := by
    intro u v hu hv huv
    exact (hSc u hu).resolve_left fun h => hv (hV2 u v h huv)
  have hxX : x ∈ X := fun h => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    rw [show f x = _ from hi] at hx
    cases hx
  have hyX : y ∈ X := fun h => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    rw [show f y = _ from hi] at hy
    cases hy
  have hXc : ∀ v ∉ X, ∃ i, f v = .inl (.inl i) := fun v hv =>
    Set.mem_iUnion.1 (Set.notMem_compl_iff.1 hv)
  refine ⟨le_antisymm ?_ ?_, S, fun u hu v hv _ huv => hSind u hu v hv huv, ?_, ?_⟩
  · have h1 : (H.induce X).Coloring (Fin 3) :=
      Coloring.mk (fun u => if u ∈ S then 0 else if (u : W) = x then 1 else 2) fun {u v} huv he => by
        have huv' : H.Adj u v := huv
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exact hSind u hu v hv huv
        · simp only [hu, hv, ite_true, ite_false] at he
          split_ifs at he <;> simp at he
        · simp only [hu, hv, ite_true, ite_false] at he
          split_ifs at he <;> simp at he
        · have h1 := hF u v hu hv huv
          have h2 := hF v u hv hu huv'.symm
          simp only [hu, hv, ite_false] at he
          by_cases hux : (u : W) = x <;> by_cases hvx : (v : W) = x
          · exact huv'.ne (hux.trans hvx.symm)
          · simp [hux, hvx] at he
          · simp [hux, hvx] at he
          · exact huv'.ne ((h1.resolve_left hux).trans (h2.resolve_left hvx).symm)
    exact h1.colorable.chromaticNumber_le
  · refine le_chromaticNumber_iff_colorable.2 fun m hm => ?_
    by_contra! hlt
    have hm2 : (H.induce X).Colorable 2 := hm.mono (by
      have : m < 3 := by exact_mod_cast hlt
      omega)
    obtain ⟨c⟩ := hm2
    refine not_colorable_of_lt hr (show p + 2 < p + 3 by omega) ?_
    have h1 : H.Coloring (Fin p ⊕ Fin 2) := Coloring.mk
      (fun u => if h : u ∈ X then .inr (c ⟨u, h⟩) else match f u with
        | .inl (.inl i) => .inl i
        | _ => .inr 0) fun {u v} huv he => by
        by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
        · simp only [hu, hv, dite_true, Sum.inr.injEq] at he
          exact c.valid (show (H.induce X).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) he
        · obtain ⟨i, hi⟩ := hXc v hv
          simp [hu, hv, hi] at he
        · obtain ⟨i, hi⟩ := hXc u hu
          simp [hu, hv, hi] at he
        · obtain ⟨i, hi⟩ := hXc u hu
          obtain ⟨j, hj⟩ := hXc v hv
          simp only [hu, hv, hi, hj, dite_false, Sum.inl.injEq] at he
          have h1 := f.map_adj huv
          rw [hi, hj, he] at h1
          exact h1.1 rfl
    simpa using h1.colorable
  · refine isAcyclic_of_edge (x := ⟨⟨x, hxX⟩, hxS _ (.inl rfl)⟩) (y := ⟨⟨y, hyX⟩, hxS _ (.inr rfl)⟩)
      fun a b hab => ?_
    exact (hF a b a.2 b.2 hab).imp (fun h => Subtype.ext (Subtype.ext h))
      fun h => Subtype.ext (Subtype.ext h)
  · intro v c _ hodd
    by_contra! hcon
    -- an end `w` of the edge `xy` that is not adjacent to the vertex of `S` on the cycle
    obtain ⟨w, w', hww, hw⟩ : ∃ w w', ((w = x ∧ w' = y) ∨ (w = y ∧ w' = x)) ∧
        ∀ s ∈ S, s ∈ c.support → ¬ H.Adj s w := by
      by_cases hs : ∃ s ∈ S, s ∈ c.support
      · obtain ⟨s, hs, hsc⟩ := hs
        have h1 : ∀ s' ∈ S, s' ∈ c.support → s' = s := by
          intro s' hs' hsc'
          by_contra hne
          exact hcon s' hs' s hs hne hsc' hsc
        rcases hs with hs | hs
        · refine ⟨y, x, .inr ⟨rfl, rfl⟩, fun s' hs' hsc' hadj => ?_⟩
          rw [h1 s' hs' hsc'] at hadj
          have h2 := f.map_adj hadj
          rw [hs, hy] at h2
          exact absurd (nearTemplate_cross h2) (by decide)
        · refine ⟨x, y, .inl ⟨rfl, rfl⟩, fun s' hs' hsc' hadj => ?_⟩
          rw [h1 s' hs' hsc'] at hadj
          have h2 := f.map_adj hadj
          rw [hs, hx] at h2
          exact absurd (nearTemplate_cross h2) (by decide)
      · push Not at hs
        exact ⟨x, y, .inl ⟨rfl, rfl⟩, fun s hs' hsc => absurd hsc (hs s hs')⟩
    refine Nat.not_even_iff_odd.2 hodd ((even_length_iff_of_bool
      (fun u : X => decide ((u : W) = w ∨ u ∈ S)) c fun a ha b hb hab he => ?_).2 rfl)
    have hab' : H.Adj a b := hab
    rw [decide_eq_decide] at he
    by_cases h1 : (a : W) = w ∨ a ∈ S
    · rcases h1 with h1 | h1 <;> rcases he.1 (by tauto) with h2 | h2
      · exact hab'.ne (h1.trans h2.symm)
      · exact hw b h2 hb (h1 ▸ hab'.symm)
      · exact hw a h1 ha (h2 ▸ hab')
      · exact hSind a h1 b h2 hab'
    · have h2 := not_or.1 fun h => h1 (he.2 h)
      rw [not_or] at h1
      have h3 := hF a b h1.2 h2.2 hab'
      have h4 := hF b a h2.2 h1.2 hab'.symm
      refine hab'.ne ?_
      rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (h3.resolve_left h1.1).trans (h4.resolve_left h2.1).symm
      · exact (h3.resolve_right h1.1).trans (h4.resolve_right h2.1).symm

/-- **Proposition 3** for `r = p + 3`: if `H` is not `r`-near-acyclic, the linear removal threshold is
at least `(2 r - 5) / (2 r - 3)`. -/
theorem le_linRemovalThreshold_of_not_near {W : Type*} [Fintype W] {H : SimpleGraph W} (p : ℕ)
    (hr : H.chromaticNumber = (p + 3 : ℕ)) (hH : ¬ IsRNearAcyclic (p + 3) H) :
    (2 * p + 1 : ℝ) / (2 * p + 3) ≤ linRemovalThreshold H := by
  classical
  obtain ⟨c₀⟩ : H.Colorable (Fintype.card (Fin p ⊕ Fin 3)) := by
    simpa using colorable_of_eq hr
  let c₁ : H.Coloring (Fin p ⊕ Fin 3) := (Hom.comp (Embedding.completeGraph
    (Fintype.equivFin (Fin p ⊕ Fin 3)).symm.toEmbedding).toHom c₀)
  let θ : (Fin p ⊕ Fin 3) ⊕ (Fin p ⊕ Fin 3) → ℝ :=
    Sum.elim (Sum.elim (fun _ => 2 / (2 * p + 3 : ℝ)) fun _ => 1 / (2 * p + 3 : ℝ)) fun _ => 0
  refine le_linRemovalThreshold_of_template (nearTemplate p) θ ?_ ?_ (fun x => ?_)
    ⟨fun u => .inr (c₁ u), fun {u v} huv => ?_⟩ fun f => ?_
  · rintro ((i | a) | j) <;> simp only [θ, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · simp only [θ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · have key : ∀ (i : Fin p) (c : ℝ), ∑ j, (if i ≠ j then c else 0) = (p - 1) * c := by
      intro i c
      have : ∀ j, (if i ≠ j then c else 0) = c - if i = j then c else 0 := fun j => by
        split_ifs <;> simp_all
      simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_ite_eq, mem_univ, ite_true]
      ring
    have h0 : (0 : ℝ) < 2 * p + 3 := by positivity
    rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases x with (i | a) | (i | a)
    · have h1 : ∀ j : Fin p, (nearTemplate p).Adj (.inl (.inl i)) (.inl (.inl j)) ↔ i ≠ j :=
        fun j => by simp [nearTemplate]
      have h2 : ∀ b : Fin 3, (nearTemplate p).Adj (.inl (.inl i)) (.inl (.inr b)) :=
        fun b => by simp [nearTemplate]
      simp only [h1, h2, θ, Sum.elim_inl, Sum.elim_inr, key, ite_self, sum_const_zero, ite_true,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_of_eq ?_
      field_simp
      push_cast
      ring
    · have h1 : ∀ j : Fin p, (nearTemplate p).Adj (.inl (.inr a)) (.inl (.inl j)) :=
        fun j => by simp [nearTemplate]
      have h2 : ∀ b : Fin 3, (nearTemplate p).Adj (.inl (.inr a)) (.inl (.inr b)) ↔
        a ≠ b ∧ (a = 1 ∨ b = 1) := fun b => by simp [nearTemplate]
      simp only [h1, h2, θ, Sum.elim_inl, Sum.elim_inr, ite_self, sum_const_zero, ite_true,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_three]
      have h3 : (0 : ℝ) < 1 / (2 * p + 3) := by positivity
      have h4 : (2 * p + 1 : ℝ) / (2 * p + 3) = p * (2 / (2 * p + 3)) + 1 / (2 * p + 3) := by
        field_simp
      rw [h4]
      fin_cases a <;> norm_num; linarith
    · have h1 : ∀ j : Fin p, (nearTemplate p).Adj (.inr (.inl i)) (.inl (.inl j)) ↔ i ≠ j :=
        fun j => by simp [nearTemplate]
      have h2 : ∀ b : Fin 3, (nearTemplate p).Adj (.inr (.inl i)) (.inl (.inr b)) :=
        fun b => by simp [nearTemplate]
      simp only [h1, h2, θ, Sum.elim_inl, Sum.elim_inr, key, ite_self, sum_const_zero, ite_true,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_of_eq ?_
      field_simp
      push_cast
      ring
    · have h1 : ∀ j : Fin p, (nearTemplate p).Adj (.inr (.inr a)) (.inl (.inl j)) :=
        fun j => by simp [nearTemplate]
      have h2 : ∀ b : Fin 3, (nearTemplate p).Adj (.inr (.inr a)) (.inl (.inr b)) ↔ a = b :=
        fun b => by simp [nearTemplate]
      simp only [h1, h2, θ, Sum.elim_inl, Sum.elim_inr, ite_self, sum_const_zero, ite_true,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ]
      refine le_of_eq ?_
      field_simp
      ring
  · have h1 := c₁.valid huv
    refine ⟨fun h => h1 (Sum.inr_injective h), ?_⟩
    rcases c₁ u with i | a <;> rcases c₁ v with j | b <;> trivial
  · by_contra! hlt
    obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, H.Adj x y ∧ f x = .inr (.inr 0) ∧ f y = .inr (.inr 2) := by
      by_contra! h
      refine not_colorable_of_lt hr (show p + 2 < p + 3 by omega) ?_
      have h1 : H.Coloring (Fin p ⊕ Bool) := Coloring.mk (fun u => nearClassOf p (f u))
        fun {u v} huv he => by
          rcases nearClassOf_eq (f.map_adj huv) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h u v huv h1 h2
          · exact h v u huv.symm h2 h1
      simpa using h1.colorable
    refine hH (isRNearAcyclic_of_hom p hr f hxy hx hy fun u z hu => ?_)
    by_contra! hne
    have h1 : ({x, y, u} : Finset W) ⊆ univ.filter fun u => θ (f u) = 0 := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · simp [θ, hx]
      · simp [θ, hy]
      · simp [θ, hu]
    have h2 := card_le_card h1
    rw [card_eq_three.2 ⟨x, y, u, hxy.ne, hne.1.symm, hne.2.symm, rfl⟩] at h2
    omega

end FoxWigdersonRemovalThresholds
