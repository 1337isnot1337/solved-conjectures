import Conjectures.AmenableNonElementaryGroup.ProP
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The group of families on a tree

Let `U` be a subgroup of `H` and `X = H ⧸ U` with base point `o`.  A vertex of height `j` is a sequence
`(x i)` in `X`, indexed by the integers `i > j`, with `x i = o` for all large `i`.  A family assigns to
each vertex a label in `H`, and the label lies in `U` for all but finitely many vertices.  Families act
on the vertices and form the group `Fam U`.  `TreeS U` is its semidirect product with the infinite cyclic
group that shifts the heights.
-/

namespace AmenableNonElementaryGroup

open Filter

variable {H : Type} [Group H]

/-- A vertex of height `ht`: a sequence in `H ⧸ U`, indexed by the integers above `ht`, whose entries
are the base point from some index on.  The entries at the indices up to `ht` are set to the base point. -/
@[ext] structure Vtx (U : Subgroup H) where
  /-- The height. -/
  ht : ℤ
  /-- The sequence. -/
  seq : ℤ → H ⧸ U
  low : ∀ i ≤ ht, seq i = (1 : H)
  high : ∃ m, ∀ i ≥ m, seq i = (1 : H)

namespace Vtx

variable {U : Subgroup H}

/-- The vertex of height `j` all of whose entries are the base point. -/
def base (U : Subgroup H) (j : ℤ) : Vtx U := ⟨j, fun _ => (1 : H), fun _ _ => rfl, 0, fun _ _ => rfl⟩

/-- The vertex of height `i` above `v`. -/
def trunc (v : Vtx U) (i : ℤ) : Vtx U where
  ht := i
  seq k := if k ≤ i then (1 : H) else v.seq k
  low k hk := by simp [hk]
  high := by
    obtain ⟨m, hm⟩ := v.high
    exact ⟨m, fun k hk => by split_ifs; exacts [rfl, hm k hk]⟩

theorem trunc_seq {v : Vtx U} {i k : ℤ} (h : i < k) : (v.trunc i).seq k = v.seq k := by
  simp [trunc, not_le.2 h]

@[simp] theorem trunc_ht (v : Vtx U) (i : ℤ) : (v.trunc i).ht = i := rfl

@[simp] theorem base_ht (i : ℤ) : (base U i).ht = i := rfl

theorem ext_above {v w : Vtx U} (h : v.ht = w.ht) (hs : ∀ i > v.ht, v.seq i = w.seq i) : v = w := by
  refine Vtx.ext h (funext fun i => ?_)
  by_cases hi : i ≤ v.ht
  · rw [v.low i hi, w.low i (h ▸ hi)]
  · exact hs i (not_le.1 hi)

theorem trunc_trunc {v : Vtx U} {i k : ℤ} (h : i ≤ k) : (v.trunc i).trunc k = v.trunc k :=
  ext_above rfl fun l hl => by
    have : k < l := hl
    rw [trunc_seq this, trunc_seq this, trunc_seq (h.trans_lt this)]

theorem trunc_self (v : Vtx U) : v.trunc v.ht = v := ext_above rfl fun _ hl => trunc_seq hl

theorem trunc_base {i j : ℤ} : (base U i).trunc j = base U j :=
  ext_above rfl fun _ hl => trunc_seq hl

theorem trunc_eq_base {v : Vtx U} : ∃ m, ∀ i ≥ m, v.trunc i = base U i := by
  obtain ⟨m, hm⟩ := v.high
  exact ⟨m, fun i hi => ext_above rfl fun k hk => by
    have : i < k := hk
    rw [trunc_seq this, hm k (by omega)]; rfl⟩

theorem base_injective : Function.Injective (base U) := fun _ _ h => congrArg ht h

/-- The shift of the heights by `n`. -/
def shift (n : ℤ) (v : Vtx U) : Vtx U where
  ht := v.ht + n
  seq i := v.seq (i - n)
  low i hi := v.low _ (by omega)
  high := by
    obtain ⟨m, hm⟩ := v.high
    exact ⟨m + n, fun i hi => hm _ (by omega)⟩

theorem shift_zero (v : Vtx U) : shift 0 v = v := by
  ext <;> simp [shift]

theorem shift_shift (m n : ℤ) (v : Vtx U) : shift m (shift n v) = shift (n + m) v := by
  ext
  · simp [shift]; ring
  · simp only [shift]; congr 1; ring

theorem shift_trunc (n i : ℤ) (v : Vtx U) : shift n (v.trunc i) = (shift n v).trunc (i + n) := by
  refine ext_above rfl fun k hk => ?_
  have hk : i + n < k := hk
  rw [trunc_seq hk]
  exact trunc_seq (by omega)

theorem shift_base (n i : ℤ) : shift n (base U i) = base U (i + n) := rfl

instance [Countable (H ⧸ U)] : Countable (Vtx U) := by
  let _ : Zero (H ⧸ U) := ⟨((1 : H) : H ⧸ U)⟩
  have hf : ∀ v : Vtx U, (Function.support v.seq).Finite := fun v => by
    obtain ⟨m, hm⟩ := v.high
    refine (Set.finite_Ioo v.ht m).subset fun i hi => ⟨?_, ?_⟩
    · by_contra h; exact hi (v.low i (not_lt.1 h))
    · by_contra h; exact hi (hm i (not_lt.1 h))
  let f : Vtx U → ℤ × (ℤ →₀ H ⧸ U) := fun v => (v.ht, Finsupp.ofSupportFinite v.seq (hf v))
  refine Function.Injective.countable (f := f) fun v w h => ?_
  exact Vtx.ext (congrArg Prod.fst h) (congrArg (fun z => (z.2 : ℤ → H ⧸ U)) h)

end Vtx

/-- The families: maps from the vertices to `H` with values in `U` at all but finitely many vertices. -/
@[ext] structure Fam (U : Subgroup H) where
  /-- The label at a vertex. -/
  lab : Vtx U → H
  fin : ∀ᶠ v in cofinite, lab v ∈ U

namespace Fam

variable {U : Subgroup H}

/-- The map `σ_h` on the vertices. -/
def act (h : Fam U) (v : Vtx U) : Vtx U where
  ht := v.ht
  seq i := if i ≤ v.ht then (1 : H) else h.lab (v.trunc i) • v.seq i
  low i hi := by simp [hi]
  high := by
    obtain ⟨m, hm⟩ := v.high
    obtain ⟨n, hn⟩ := Vtx.trunc_eq_base (v := v)
    have h1 : {i : ℤ | h.lab (Vtx.base U i) ∉ U}.Finite :=
      h.fin.preimage Vtx.base_injective.injOn
    obtain ⟨l, hl⟩ := h1.bddAbove
    refine ⟨max m (max n (l + 1)), fun i hi => ?_⟩
    split_ifs
    · rfl
    · rw [hm i (by omega), hn i (by omega)]
      have h2 : h.lab (Vtx.base U i) ∈ U := by
        by_contra h2
        have := hl h2
        omega
      exact QuotientGroup.eq.2 (by simpa using h2)

@[simp] theorem act_ht (h : Fam U) (v : Vtx U) : (h.act v).ht = v.ht := rfl

theorem act_seq (h : Fam U) {v : Vtx U} {i : ℤ} (hi : v.ht < i) :
    (h.act v).seq i = h.lab (v.trunc i) • v.seq i := by
  simp [act, not_le.2 hi]

theorem act_trunc (h : Fam U) {v : Vtx U} {i : ℤ} (hi : v.ht ≤ i) :
    (h.act v).trunc i = h.act (v.trunc i) := by
  refine Vtx.ext_above rfl fun k hk => ?_
  have hk : i < k := hk
  rw [Vtx.trunc_seq hk, act_seq h (hi.trans_lt hk), act_seq h hk, Vtx.trunc_seq hk,
    Vtx.trunc_trunc hk.le]

/-- `σ_h v` depends only on the labels above `v`. -/
theorem act_congr {g h : Fam U} {v : Vtx U} (H : ∀ i > v.ht, g.lab (v.trunc i) = h.lab (v.trunc i)) :
    g.act v = h.act v :=
  Vtx.ext_above rfl fun i hi => by 
    have hi : v.ht < i := hi
    rw [act_seq g hi, act_seq h hi, H i hi]

theorem act_eq_self {h : Fam U} {v : Vtx U} (H : ∀ i > v.ht, h.lab (v.trunc i) = 1) :
    h.act v = v :=
  Vtx.ext_above rfl fun i hi => by 
    have hi : v.ht < i := hi
    rw [act_seq h hi, H i hi, one_smul]

theorem act_injective (h : Fam U) : Function.Injective h.act := by
  intro v w hvw
  have hht : (h.act v).ht = (h.act w).ht := congrArg Vtx.ht hvw
  rw [act_ht, act_ht] at hht
  obtain ⟨m, hm⟩ := Vtx.trunc_eq_base (v := v)
  obtain ⟨n, hn⟩ := Vtx.trunc_eq_base (v := w)
  have key : ∀ i ≤ max (max m n) v.ht, v.ht ≤ i → v.trunc i = w.trunc i := by
    intro i hi
    induction i, hi using Int.leInductionDown with
    | base => intro _; rw [hm _ (by omega), hn _ (by omega)]
    | pred i hi ih =>
      intro h1
      have ih := ih (by omega)
      refine Vtx.ext_above rfl fun k hk => ?_
      have hk : i - 1 < k := hk
      rw [Vtx.trunc_seq hk, Vtx.trunc_seq hk]
      rcases eq_or_lt_of_le (show i ≤ k by omega) with rfl | h2
      · have h3 := congrArg (fun z => z.seq i) hvw
        rw [act_seq h (by omega), act_seq h (by omega), ih] at h3
        exact smul_left_cancel _ h3
      · have h3 := congrArg (fun z => z.seq k) ih
        rwa [Vtx.trunc_seq h2, Vtx.trunc_seq h2] at h3
  rw [← v.trunc_self, ← w.trunc_self, ← hht]
  exact key _ (le_max_right _ _) le_rfl

theorem act_surjective (h : Fam U) : Function.Surjective h.act := by
  intro w
  obtain ⟨m, hm⟩ := Vtx.trunc_eq_base (v := w)
  obtain ⟨l, hl⟩ : ∃ l, ∀ i ≥ l, h.lab (Vtx.base U i) ∈ U := by
    have h1 : {i : ℤ | h.lab (Vtx.base U i) ∉ U}.Finite := h.fin.preimage Vtx.base_injective.injOn
    obtain ⟨l, hl⟩ := h1.bddAbove
    exact ⟨l + 1, fun i hi => by
      by_contra h2
      have := hl h2
      omega⟩
  have key : ∀ i ≤ max (max m l) w.ht, w.ht ≤ i → ∃ v, h.act v = w.trunc i := by
    intro i hi
    induction i, hi using Int.leInductionDown with
    | base =>
      intro _
      refine ⟨Vtx.base U (max (max m l) w.ht), ?_⟩
      rw [hm _ (by omega)]
      refine Vtx.ext_above rfl fun k hk => ?_
      have hk : max (max m l) w.ht < k := hk
      rw [act_seq h (by exact hk), Vtx.trunc_base]
      exact QuotientGroup.eq.2 (by simpa using hl k (by omega))
    | pred i hi ih =>
      intro h1
      obtain ⟨v, hv⟩ := ih (by omega)
      have hvi : v.ht = i := congrArg Vtx.ht hv
      let v' : Vtx U :=
        { ht := i - 1
          seq := fun k => if k = i then (h.lab v)⁻¹ • w.seq i else v.seq k
          low := fun k hk => by
            rw [ite_eq_right (by omega)]
            exact v.low k (by omega)
          high := by
            obtain ⟨n, hn⟩ := v.high
            exact ⟨max n (i + 1), fun k hk => by rw [ite_eq_right (by omega)]; exact hn k (by omega)⟩ }
      have h2 : ∀ k ≥ i, v'.trunc k = v.trunc k := fun k hk => by
        refine Vtx.ext_above rfl fun l hl => ?_
        have hl : k < l := hl
        rw [Vtx.trunc_seq hl, Vtx.trunc_seq hl]
        exact ite_eq_right (by omega)
      refine ⟨v', Vtx.ext_above rfl fun k hk => ?_⟩
      have hk' : i - 1 < k := hk
      rw [act_seq h hk', Vtx.trunc_seq hk', h2 k (by omega)]
      rcases eq_or_lt_of_le (show i ≤ k by omega) with rfl | h3
      · rw [show v'.seq i = (h.lab v)⁻¹ • w.seq i from ite_eq_left rfl]
        rw [← hvi, Vtx.trunc_self, smul_inv_smul]
      · rw [show v'.seq k = v.seq k from ite_eq_right (by omega)]
        rw [← act_seq h (by omega), hv, Vtx.trunc_seq h3]
  obtain ⟨v, hv⟩ := key _ (le_max_right _ _) le_rfl
  exact ⟨v, hv.trans w.trunc_self⟩

/-- `σ_h` as a permutation of the vertices. -/
noncomputable def perm (h : Fam U) : Equiv.Perm (Vtx U) :=
  Equiv.ofBijective h.act ⟨h.act_injective, h.act_surjective⟩

noncomputable instance : Mul (Fam U) where
  mul g h :=
    { lab := fun v => g.lab (h.act v) * h.lab v
      fin := by
        filter_upwards [h.fin, h.act_injective.tendsto_cofinite.eventually g.fin] with v h1 h2
        exact U.mul_mem h2 h1 }

noncomputable instance : One (Fam U) := ⟨⟨fun _ => 1, .of_forall fun _ => U.one_mem⟩⟩

noncomputable instance : Inv (Fam U) where
  inv h :=
    { lab := fun v => (h.lab (h.perm.symm v))⁻¹
      fin := by
        filter_upwards [h.perm.symm.injective.tendsto_cofinite.eventually h.fin] with v h1
        exact U.inv_mem h1 }

/-- The multiplication rule (1). -/
theorem mul_lab (g h : Fam U) (v : Vtx U) : (g * h).lab v = g.lab (h.act v) * h.lab v := rfl

@[simp] theorem one_lab (v : Vtx U) : (1 : Fam U).lab v = 1 := rfl

theorem inv_lab_act (h : Fam U) (v : Vtx U) : (h⁻¹).lab (h.act v) = (h.lab v)⁻¹ := by
  change (h.lab (h.perm.symm (h.perm v)))⁻¹ = _
  rw [Equiv.symm_apply_apply]

theorem mul_act (g h : Fam U) (v : Vtx U) : (g * h).act v = g.act (h.act v) := by
  refine Vtx.ext_above rfl fun i hi => ?_
  have hi : v.ht < i := hi
  rw [act_seq _ hi, act_seq g (v := h.act v) hi, act_trunc h hi.le, act_seq h hi, mul_lab, mul_smul]

@[simp] theorem one_act (v : Vtx U) : (1 : Fam U).act v = v := act_eq_self fun _ _ => rfl

noncomputable instance : Group (Fam U) := Group.ofLeftAxioms
  (fun f g h => Fam.ext (funext fun v => by
    simp only [mul_lab, mul_act, mul_assoc]))
  (fun f => Fam.ext (funext fun v => by rw [mul_lab, one_lab, one_mul]))
  (fun f => Fam.ext (funext fun v => by rw [mul_lab, inv_lab_act, inv_mul_cancel, one_lab]))

theorem inv_act_act (h : Fam U) (v : Vtx U) : (h⁻¹).act (h.act v) = v := by
  rw [← mul_act, inv_mul_cancel, one_act]

theorem conj_lab (g h : Fam U) (v : Vtx U) :
    (g * h * g⁻¹).lab (g.act v) = g.lab (h.act v) * h.lab v * (g.lab v)⁻¹ := by
  rw [mul_lab, inv_act_act, mul_lab, inv_lab_act]

open Classical in
theorem eventually_single (v : Vtx U) (h : H) : ∀ᶠ w in cofinite, (if w = v then h else 1) ∈ U := by
  filter_upwards [(Set.finite_singleton v).compl_mem_cofinite] with w hw
  rw [ite_eq_right (show w ≠ v from hw)]
  exact U.one_mem

open Classical in
/-- The family with label `h` at `v` and label 1 elsewhere. -/
noncomputable def single (v : Vtx U) : H →* Fam U where
  toFun h := ⟨fun w => if w = v then h else 1, eventually_single v h⟩
  map_one' := Fam.ext (funext fun w => by simp)
  map_mul' g h := by
    refine Fam.ext (funext fun w => ?_)
    rw [mul_lab]
    by_cases hw : w = v
    · subst hw
      rw [act_eq_self fun i hi => ite_eq_right fun h' => by
        have := congrArg Vtx.ht h'; rw [Vtx.trunc_ht] at this; omega]
      simp
    · simp only [ite_eq_right hw, mul_one]
      by_cases h2 : w.ht = v.ht
      · rw [act_eq_self fun i hi => ite_eq_right fun h' => by
          have := congrArg Vtx.ht h'; rw [Vtx.trunc_ht] at this; omega]
        rw [ite_eq_right hw]
      · split_ifs with h'
        · exact absurd (congrArg Vtx.ht h') h2
        · rfl

@[simp] theorem single_same (v : Vtx U) (h : H) : (single v h).lab v = h := by simp [single]

theorem single_ne {v w : Vtx U} (hw : w ≠ v) (h : H) : (single v h).lab w = 1 := by
  simp [single, hw]

theorem single_injective (v : Vtx U) : Function.Injective (single v) := fun g h hgh => by
  simpa using congrArg (fun f => f.lab v) hgh

/-- `single v h` moves only vertices of smaller height. -/
theorem single_act {v w : Vtx U} (h : H) (hw : v.ht ≤ w.ht) : (single v h).act w = w :=
  act_eq_self fun i hi => single_ne (fun h' => by
    have := congrArg Vtx.ht h'; rw [Vtx.trunc_ht] at this; omega) h

/-- Rule (T1). -/
theorem conj_single {g : Fam U} {v : Vtx U} (hv : g.lab v = 1)
    (hg : ∀ w : Vtx U, w.ht < v.ht → g.lab w = 1) (h : H) :
    g * single v h * g⁻¹ = single (g.act v) h := by
  refine Fam.ext (funext fun w => ?_)
  obtain ⟨w, rfl⟩ := g.act_surjective w
  rw [conj_lab]
  by_cases hw : w = v
  · subst hw
    rw [single_act h le_rfl, hv, single_same, single_same]; simp
  · rw [single_ne hw, single_ne fun h' => hw (g.act_injective h'), mul_one]
    by_cases h1 : w.ht < v.ht
    · rw [hg w h1, hg _ (by simpa using h1)]; simp
    · rw [single_act h (not_lt.1 h1), mul_inv_cancel]

/-- Two elements at different vertices of the same height commute. -/
theorem single_comm {v w : Vtx U} (hvw : v ≠ w) (hh : v.ht = w.ht) (g h : H) :
    single v g * single w h = single w h * single v g := by
  have h1 := conj_single (g := single v g) (v := w) (single_ne hvw.symm g)
    (fun u hu => single_ne (fun h' => by rw [h'] at hu; omega) g) h
  rw [single_act g hh.le] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- Rule (T3). -/
theorem single_mul_lab (h : Fam U) (v : Vtx U) :
    (single (h.act v) (h.lab v)⁻¹ * h).lab v = 1 ∧
      ∀ w ≠ v, (single (h.act v) (h.lab v)⁻¹ * h).lab w = h.lab w := by
  refine ⟨by rw [mul_lab, single_same, inv_mul_cancel], fun w hw => ?_⟩
  rw [mul_lab, single_ne fun h' => hw (h.act_injective h'), one_mul]

/-- The families with labels in `U`. -/
def K (U : Subgroup H) : Subgroup (Fam U) where
  carrier := {h | ∀ v, h.lab v ∈ U}
  one_mem' _ := U.one_mem
  mul_mem' hg hh v := U.mul_mem (hg _) (hh v)
  inv_mem' hh _ := U.inv_mem (hh _)

/-- The families are generated by `K` and the families with one nontrivial label. -/
theorem le_of_single (S : Subgroup (Fam U)) (hK : K U ≤ S) (hS : ∀ v h, single v h ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro h _
  have key : ∀ (E : Finset (Vtx U)) (h : Fam U), (∀ v ∉ E, h.lab v ∈ U) → h ∈ S := by
    classical
    intro E
    induction E using Finset.induction_on with
    | empty => exact fun h hh => hK fun v => hh v (Finset.notMem_empty v)
    | insert v E _ ih =>
      intro h hh
      obtain ⟨h1, h2⟩ := single_mul_lab h v
      have := S.mul_mem (S.inv_mem (hS (h.act v) (h.lab v)⁻¹))
        (ih (single (h.act v) (h.lab v)⁻¹ * h) fun w hw => by
          by_cases hwv : w = v
          · subst hwv; rw [h1]; exact U.one_mem
          · rw [h2 w hwv]; exact hh w (by simp [hwv, hw]))
      rwa [inv_mul_cancel_left] at this
  exact key h.fin.toFinset h fun v hv => by
    by_contra h'
    exact hv ((Set.Finite.mem_toFinset _).2 h')

theorem K_act_base {k : Fam U} (hk : k ∈ K U) (i : ℤ) : k.act (Vtx.base U i) = Vtx.base U i :=
  Vtx.ext_above rfl fun j hj => by
    have hj : i < j := hj
    rw [act_seq k (by exact hj)]
    exact QuotientGroup.eq.2 (by simpa using hk _)

/-- The action of the shifts on the families. -/
noncomputable def shiftHom (U : Subgroup H) : Multiplicative ℤ →* MulAut (Fam U) where
  toFun n :=
    { toFun := fun h => ⟨fun v => h.lab (Vtx.shift (-n.toAdd) v), h.fin.filter_mono
        (Function.Injective.tendsto_cofinite (fun v w h => by
          simpa [Vtx.shift_shift, Vtx.shift_zero] using congrArg (Vtx.shift n.toAdd) h))⟩
      invFun := fun h => ⟨fun v => h.lab (Vtx.shift n.toAdd v), h.fin.filter_mono
        (Function.Injective.tendsto_cofinite (fun v w h => by
          simpa [Vtx.shift_shift, Vtx.shift_zero] using congrArg (Vtx.shift (-n.toAdd)) h))⟩
      left_inv := fun h => Fam.ext (funext fun v => by simp [Vtx.shift_shift, Vtx.shift_zero])
      right_inv := fun h => Fam.ext (funext fun v => by simp [Vtx.shift_shift, Vtx.shift_zero])
      map_mul' := fun g h => by
        refine Fam.ext (funext fun v => ?_)
        rw [mul_lab, mul_lab]
        refine congrArg (fun w => g.lab w * h.lab (Vtx.shift (-n.toAdd) v)) ?_
        refine Vtx.ext_above rfl fun i hi => ?_
        have hi : v.ht + -n.toAdd < i := hi
        rw [act_seq h hi]
        change _ = (act _ v).seq (i - -n.toAdd)
        rw [act_seq _ (by omega)]
        change _ = h.lab (Vtx.shift (-n.toAdd) (v.trunc (i - -n.toAdd))) • _
        rw [Vtx.shift_trunc, sub_add_cancel]
        rfl }
  map_one' := by
    ext h v
    exact congrArg h.lab (Vtx.shift_zero v)
  map_mul' m n := by
    ext h v
    change h.lab _ = h.lab (Vtx.shift _ (Vtx.shift _ v))
    rw [Vtx.shift_shift, toAdd_mul]
    congr 2; ring

theorem shiftHom_lab (n : Multiplicative ℤ) (h : Fam U) (v : Vtx U) :
    (shiftHom U n h).lab v = h.lab (Vtx.shift (-n.toAdd) v) := rfl

theorem shiftHom_single (n : Multiplicative ℤ) (v : Vtx U) (h : H) :
    shiftHom U n (single v h) = single (Vtx.shift n.toAdd v) h := by
  refine Fam.ext (funext fun w => ?_)
  rw [shiftHom_lab]
  by_cases hw : w = Vtx.shift n.toAdd v
  · subst hw
    rw [Vtx.shift_shift, single_same]
    simp [Vtx.shift_zero]
  · rw [single_ne hw, single_ne]
    rintro rfl
    exact hw (by rw [Vtx.shift_shift]; simp [Vtx.shift_zero])

end Fam

/-- The group `S = P ⋊ ⟨t⟩`. -/
abbrev TreeS (U : Subgroup H) : Type := Fam U ⋊[Fam.shiftHom U] Multiplicative ℤ

end AmenableNonElementaryGroup
