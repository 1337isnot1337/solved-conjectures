import Conjectures.RotaCommonReferenceDistance.Exchange
import Conjectures.RotaCommonReferenceDistance.Latin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Bases at total distance at most `n` from a common reference base

The Latin square of `exists_latin_injOn` separates all nonreference elements except possibly one.
At most one column then has two of them, and some other column has none.  A cycle or path of the
two columns is exchanged if the column with two nonreference elements is not already a base.
-/

open Set

namespace RotaCommonReferenceDistance

/-- Two distinct points of a finite set can be separated by an invariant set of a permutation, or
by a path of the permutation that leads from the first point to the second. -/
lemma exists_switch {X : Type*} [Finite X] (τ : Equiv.Perm X) {i₀ i : X} (h : i₀ ≠ i) :
    ∃ W : Set X, i₀ ∈ W ∧ i ∉ W ∧
      ((∀ w, τ w ∈ W ↔ w ∈ W) ∨
        ((∀ w ∈ W, τ w ≠ i₀ ∧ (τ w ∈ W ∨ τ w = i)) ∧
          ∀ w ∉ W, τ w ≠ i ∧ (τ w ∉ W ∨ τ w = i₀))) := by
  classical
  by_cases hc : ∃ m : ℕ, (τ ^ m) i₀ = i
  · have hm := Nat.find_spec hc
    obtain ⟨m, hmdef⟩ : ∃ m, m = Nat.find hc := ⟨_, rfl⟩
    have hmin : ∀ j < m, (τ ^ j) i₀ ≠ i := fun j hj => Nat.find_min hc (hmdef ▸ hj)
    rw [← hmdef] at hm
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hm; exact absurd hm h
      · exact h0
    have hs : ∀ j, τ ((τ ^ j) i₀) = (τ ^ (j + 1)) i₀ := fun j => by
      rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨{w | ∃ j < m, (τ ^ j) i₀ = w}, ⟨0, hm0, rfl⟩, fun ⟨j, hj, hji⟩ => hmin j hj hji,
      Or.inr ⟨?_, ?_⟩⟩
    · rintro _ ⟨j, hj, rfl⟩
      rw [hs]
      refine ⟨fun h0 => ?_, ?_⟩
      · apply hmin (m - (j + 1)) (by omega)
        have h1 : (τ ^ (m - (j + 1))) ((τ ^ (j + 1)) i₀) = i := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hm]
        rwa [h0] at h1
      · rcases Nat.lt_or_ge (j + 1) m with h1 | h1
        · exact Or.inl ⟨j + 1, h1, rfl⟩
        · right
          rw [show j + 1 = m by omega, hm]
    · intro w hw
      constructor
      · intro hwi
        apply hw
        refine ⟨m - 1, by omega, τ.injective ?_⟩
        rw [hs, Nat.sub_add_cancel hm0, hm, hwi]
      · by_cases h1 : ∃ j < m, (τ ^ j) i₀ = τ w
        · obtain ⟨j, hj, hjw⟩ := h1
          rcases j with _ | j
          · exact Or.inr hjw.symm
          · exact absurd ⟨j, by omega, τ.injective (by rw [hs, hjw])⟩ hw
        · exact Or.inl h1
  · refine ⟨{w | τ.SameCycle i₀ w}, Equiv.Perm.SameCycle.refl _ _, fun hh => ?_,
      Or.inl fun w => Equiv.Perm.sameCycle_apply_right⟩
    obtain ⟨m, _, hm⟩ := hh.exists_pow_eq''
    exact hc ⟨m, hm.2⟩

variable {α : Type*} {M : Matroid α} {B : Set α} {n : ℕ}

/-- A column with at most one nonreference entry is a base. -/
lemma column_of_single (hB : M.IsBase B) (hr : M.eRank = n) {e : Fin n → α} (he : range e = B)
    {lab : Fin n → Fin n} (hlab : Function.Injective lab) {ent : Fin n → α} (j₀ : Fin n)
    (h : ∀ j ≠ j₀, ent j = e (lab j)) (hE : ent j₀ ∈ M.E)
    (h0 : ent j₀ = e (lab j₀) ∨ ent j₀ ∉ B ∧ e (lab j₀) ∈ M.fundCircuit (ent j₀) B) :
    Function.Injective ent ∧ M.IsBase (range ent) := by
  have heB : ∀ x, e x ∈ B := fun x => he ▸ mem_range_self x
  have hE' : ∀ j, ent j ∈ M.E := fun j => by
    by_cases hj : j = j₀
    · exact hj ▸ hE
    · rw [h j hj]; exact hB.subset_ground (heB _)
  refine injective_and_isBase_of_subset_closure hB (by simpa using hr) hE' ?_
  have hs := Finite.surjective_of_injective hlab
  have := label_mem_closure_of_acyclic hB (fun j => e (lab j)) ent hE' (fun j => by
    by_cases hj : j = j₀
    · exact hj ▸ h0
    · exact Or.inl (h j hj)) (by
    intro S hS hne
    have hS' : ∀ j ∈ S, j = j₀ := fun j hj => by_contra fun hh => hne j hj (h j hh)
    obtain ⟨j, hj⟩ := hS
    refine ⟨j, hj, fun y _ hyB hy => ?_⟩
    rw [← he] at hyB
    obtain ⟨x, rfl⟩ := hyB
    obtain ⟨k, rfl⟩ := hs x
    refine ⟨k, fun hk => hy ?_, rfl⟩
    rw [hS' k hk, hS' j hj])
  intro y hy
  rw [← he] at hy
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hs x
  exact this k

/-- **Repair of two columns.**  The first column has the labels `a` and the entries `ent`, whose
only nonreference members are in the rows `i` and `i₀`.  The second column consists of the
reference elements with labels `b`.  If each of the two nonreference entries depends on the label
of the other, exchanging the two columns in the rows of a suitable set `W` makes both of them
bases. -/
lemma repair (hB : M.IsBase B) (hr : M.eRank = n) {e : Fin n → α} (he : range e = B)
    (a b : Equiv.Perm (Fin n)) {ent : Fin n → α} {i₀ i : Fin n} (hne : i₀ ≠ i)
    (hent : ∀ j, j ≠ i₀ → j ≠ i → ent j = e (a j)) (hE0 : ent i₀ ∈ M.E) (hE1 : ent i ∈ M.E)
    (h0 : ent i₀ ∉ B ∧ e (a i₀) ∈ M.fundCircuit (ent i₀) B)
    (h1 : ent i ∉ B ∧ e (a i) ∈ M.fundCircuit (ent i) B)
    (h01 : e (a i) ∈ M.fundCircuit (ent i₀) B) (h10 : e (a i₀) ∈ M.fundCircuit (ent i) B) :
    ∃ W : Set (Fin n),
      (∀ f : Fin n → α, (∀ j ∈ W, f j = e (b j)) → (∀ j ∉ W, f j = ent j) →
        Function.Injective f ∧ M.IsBase (range f)) ∧
      ∀ f : Fin n → α, (∀ j ∈ W, f j = ent j) → (∀ j ∉ W, f j = e (b j)) →
        Function.Injective f ∧ M.IsBase (range f) := by
  classical
  obtain ⟨W, hW0, hW1, hW⟩ := exists_switch (b.trans a.symm) hne
  have hτ : ∀ j, a ((b.trans a.symm) j) = b j := fun j => by simp
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = b.trans a.symm := ⟨_, rfl⟩
  rw [← hτdef] at hW hτ
  have hab : ∀ j k, b j = a k → τ j = k := fun j k h => a.injective ((hτ j).trans h)
  refine ⟨W, ?_, ?_⟩
  · intro f hf1 hf2
    rcases hW with hW | ⟨hWa, hWb⟩
    · refine column_of_single hB hr he (lab := fun j => if j ∈ W then b j else a j) ?_ i ?_
        (by rw [hf2 i hW1]; exact hE1) (Or.inr (by simpa [hf2 i hW1, hW1] using h1))
      · intro j k hjk
        dsimp only at hjk
        split_ifs at hjk with h2 h3 h3
        · exact b.injective hjk
        · exact absurd (hab j k hjk ▸ (hW j).2 h2) h3
        · exact absurd (hab k j hjk.symm ▸ (hW k).2 h3) h2
        · exact a.injective hjk
      · intro j hj
        by_cases h2 : j ∈ W
        · rw [hf1 j h2, ite_eq_left h2]
        · rw [hf2 j h2, ite_eq_right h2, hent j (fun h => h2 (h ▸ hW0)) hj]
    · refine column_of_single hB hr he
        (lab := fun j => if j ∈ W then b j else if j = i then a i₀ else a j) ?_ i ?_
        (by rw [hf2 i hW1]; exact hE1)
        (Or.inr (by simpa [hf2 i hW1, hW1] using ⟨h1.1, h10⟩))
      · have key : ∀ j ∈ W, ∀ k ∉ W, b j ≠ if k = i then a i₀ else a k := by
          intro j hj k hk h
          split_ifs at h with h2
          · exact (hWa j hj).1 (hab _ _ h)
          · rcases (hWa j hj).2 with h3 | h3
            · exact hk (hab _ _ h ▸ h3)
            · exact h2 ((hab _ _ h).symm.trans h3)
        intro j k hjk
        dsimp only at hjk
        by_cases h2 : j ∈ W <;> by_cases h3 : k ∈ W
        · rw [ite_eq_left h2, ite_eq_left h3] at hjk; exact b.injective hjk
        · rw [ite_eq_left h2, ite_eq_right h3] at hjk; exact absurd hjk (key j h2 k h3)
        · rw [ite_eq_right h2, ite_eq_left h3] at hjk; exact absurd hjk.symm (key k h3 j h2)
        · rw [ite_eq_right h2, ite_eq_right h3] at hjk
          split_ifs at hjk with h4 h5 h5
          · rw [h4, h5]
          · exact absurd (a.injective hjk ▸ hW0) h3
          · exact absurd (a.injective hjk ▸ hW0) h2
          · exact a.injective hjk
      · intro j hj
        by_cases h2 : j ∈ W
        · rw [hf1 j h2, ite_eq_left h2]
        · rw [hf2 j h2, ite_eq_right h2, ite_eq_right hj, hent j (fun h => h2 (h ▸ hW0)) hj]
  · intro f hf1 hf2
    rcases hW with hW | ⟨hWa, hWb⟩
    · refine column_of_single hB hr he (lab := fun j => if j ∈ W then a j else b j) ?_ i₀ ?_
        (by rw [hf1 i₀ hW0]; exact hE0) (Or.inr (by simpa [hf1 i₀ hW0, hW0] using h0))
      · intro j k hjk
        dsimp only at hjk
        split_ifs at hjk with h2 h3 h3
        · exact a.injective hjk
        · exact absurd ((hW k).1 (hab k j hjk.symm ▸ h2)) h3
        · exact absurd ((hW j).1 (hab j k hjk ▸ h3)) h2
        · exact b.injective hjk
      · intro j hj
        by_cases h2 : j ∈ W
        · rw [hf1 j h2, ite_eq_left h2, hent j hj (fun h => hW1 (h ▸ h2))]
        · rw [hf2 j h2, ite_eq_right h2]
    · refine column_of_single hB hr he
        (lab := fun j => if j ∈ W then (if j = i₀ then a i else a j) else b j) ?_ i₀ ?_
        (by rw [hf1 i₀ hW0]; exact hE0)
        (Or.inr (by simpa [hf1 i₀ hW0, hW0] using ⟨h0.1, h01⟩))
      · have key : ∀ j ∉ W, ∀ k ∈ W, b j ≠ if k = i₀ then a i else a k := by
          intro j hj k hk h
          split_ifs at h with h2
          · exact (hWb j hj).1 (hab _ _ h)
          · rcases (hWb j hj).2 with h3 | h3
            · exact h3 (hab _ _ h ▸ hk)
            · exact h2 ((hab _ _ h).symm.trans h3)
        intro j k hjk
        dsimp only at hjk
        by_cases h2 : j ∈ W <;> by_cases h3 : k ∈ W
        · rw [ite_eq_left h2, ite_eq_left h3] at hjk
          split_ifs at hjk with h4 h5 h5
          · rw [h4, h5]
          · exact absurd (a.injective hjk ▸ h3) hW1
          · exact absurd (a.injective hjk ▸ h2) hW1
          · exact a.injective hjk
        · rw [ite_eq_left h2, ite_eq_right h3] at hjk; exact absurd hjk.symm (key k h3 j h2)
        · rw [ite_eq_right h2, ite_eq_left h3] at hjk; exact absurd hjk (key j h2 k h3)
        · rw [ite_eq_right h2, ite_eq_right h3] at hjk; exact b.injective hjk
      · intro j hj
        by_cases h2 : j ∈ W
        · rw [hf1 j h2, ite_eq_left h2, ite_eq_right hj, hent j hj (fun h => hW1 (h ▸ h2))]
        · rw [hf2 j h2, ite_eq_right h2]

/-- A column with two nonreference entries is a base unless each of them depends on the label of
the other. -/
lemma column_of_pair (hB : M.IsBase B) (hr : M.eRank = n) {e : Fin n → α} (he : range e = B)
    {lab : Fin n → Fin n} (hlab : Function.Injective lab) {ent : Fin n → α} {i₀ i : Fin n}
    (hent : ∀ j, j ≠ i₀ → j ≠ i → ent j = e (lab j)) (hE0 : ent i₀ ∈ M.E) (hE1 : ent i ∈ M.E)
    (h0 : ent i₀ ∉ B ∧ e (lab i₀) ∈ M.fundCircuit (ent i₀) B)
    (h1 : ent i ∉ B ∧ e (lab i) ∈ M.fundCircuit (ent i) B)
    (h : e (lab i) ∉ M.fundCircuit (ent i₀) B) :
    Function.Injective ent ∧ M.IsBase (range ent) := by
  have heB : ∀ x, e x ∈ B := fun x => he ▸ mem_range_self x
  have hE' : ∀ j, ent j ∈ M.E := fun j => by
    by_cases hj : j = i₀
    · exact hj ▸ hE0
    by_cases hj' : j = i
    · exact hj' ▸ hE1
    · rw [hent j hj hj']; exact hB.subset_ground (heB _)
  have hs := Finite.surjective_of_injective hlab
  refine injective_and_isBase_of_subset_closure hB (by simpa using hr) hE' ?_
  have := label_mem_closure_of_acyclic hB (fun j => e (lab j)) ent hE' (fun j => by
    by_cases hj : j = i₀
    · exact Or.inr (hj ▸ h0)
    by_cases hj' : j = i
    · exact Or.inr (hj' ▸ h1)
    · exact Or.inl (hent j hj hj')) (by
    intro S hS hne
    have hS' : ∀ j ∈ S, j = i₀ ∨ j = i := fun j hj => by
      by_contra hh
      rw [not_or] at hh
      exact hne j hj (hent j hh.1 hh.2)
    by_cases h2 : i₀ ∈ S
    · refine ⟨i₀, h2, fun y hyC hyB hy => ?_⟩
      rw [← he] at hyB
      obtain ⟨x, rfl⟩ := hyB
      obtain ⟨k, rfl⟩ := hs x
      refine ⟨k, fun hk => ?_, rfl⟩
      rcases hS' k hk with rfl | rfl
      · exact hy rfl
      · exact h hyC
    · obtain ⟨j, hj⟩ := hS
      have h3 : ∀ k ∈ S, k = i := fun k hk => (hS' k hk).resolve_left fun hh => h2 (hh ▸ hk)
      refine ⟨j, hj, fun y _ hyB hy => ?_⟩
      rw [← he] at hyB
      obtain ⟨x, rfl⟩ := hyB
      obtain ⟨k, rfl⟩ := hs x
      exact ⟨k, fun hk => hy (by rw [h3 k hk, h3 j hj]), rfl⟩)
  intro y hy
  rw [← he] at hy
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hs x
  exact this k

/-- **Rota's basis conjecture near a common reference base.**  Let `M` be a matroid of rank `n` and
let `Bs 0, …, Bs (n - 1)` be bases whose total exchange distance from one base `B` is at most `n`.
Then the `n` rows decompose into `n` transversal bases. -/
theorem exists_isTransversalDecomposition_of_distance_le (M : Matroid α) (n : ℕ)
    (hr : M.eRank = n) (B : Set α) (hB : M.IsBase B) (Bs : Fin n → Set α)
    (hBs : ∀ i, M.IsBase (Bs i)) (hdist : ∑ i, (Bs i \ B).ncard ≤ n) :
    ∃ T : Fin n → Fin n → α, IsTransversalDecomposition M Bs T := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun a => a.elim0, fun a => a.elim0⟩
  have hBn : B.encard = n := hB.encard_eq_eRank.trans hr
  have hBfin : B.Finite := finite_of_encard_eq_coe hBn
  have := hBfin.fintype
  have hBc : Fintype.card B = n := by
    rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card] at hBn
    exact_mod_cast hBn
  let E : Fin n ≃ B := (Fintype.equivFinOfCardEq hBc).symm
  let e : Fin n → α := fun x => E x
  have he : range e = B := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (E x).2, fun hy => ⟨E.symm ⟨y, hy⟩, by simp [e]⟩⟩
  have heinj : Function.Injective e := Subtype.val_injective.comp E.injective
  have heB : ∀ x, e x ∈ B := fun x => (E x).2
  choose r hrl using fun i => exists_isExchangeLabelling hB (hBs i) hBfin
  have hrE : ∀ i x, r i (e x) ∈ M.E := fun i x =>
    (hBs i).subset_ground ((hrl i).bijOn.mapsTo (heB x))
  have hsp : ∀ i x, r i (e x) ≠ e x → r i (e x) ∉ B ∧ e x ∈ M.fundCircuit (r i (e x)) B :=
    fun i x h => ⟨(hrl i).notMem (heB x) h, (hrl i).mem_fundCircuit hB (heB x) h⟩
  -- the cells with a nonreference element
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => r p.1 (e p.2) ≠ e p.2
  have hP : P.card ≤ n := by
    refine le_trans ?_ hdist
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by intro _ _; simp)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← ncard_coe_finset]
    refine ncard_le_ncard_of_injOn (fun p => r i (e p.2)) ?_ ?_ (hB.finite_of_finite hBfin (hBs i)).sdiff
    · intro p hp
      obtain ⟨h1, rfl⟩ : p ∈ P ∧ p.1 = i := by simpa using hp
      exact ⟨(hrl _).bijOn.mapsTo (heB _), (hsp _ _ (Finset.mem_filter.1 h1).2).1⟩
    · intro p hp q hq hpq
      obtain ⟨h1, h2⟩ : p ∈ P ∧ p.1 = i := by simpa using hp
      obtain ⟨h3, h4⟩ : q ∈ P ∧ q.1 = i := by simpa using hq
      exact Prod.ext (h2.trans h4.symm) (heinj ((hrl i).bijOn.injOn (heB _) (heB _) hpq))
  -- the Latin square separates all of them except possibly `c₀`
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, (P.erase c₀).card < n := by
    rcases P.eq_empty_or_nonempty with h | ⟨c, hc⟩
    · exact ⟨(⟨0, hn⟩, ⟨0, hn⟩), by simp [h, hn]⟩
    · exact ⟨c, (Finset.card_erase_lt_of_mem hc).trans_le hP⟩
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_latin_injOn n _ hc₀
  let l : Fin n → Equiv.Perm (Fin n) := fun i =>
    Equiv.ofBijective (L i) (Finite.injective_iff_bijective.1 (hL1 i))
  have hl : ∀ i a, L i ((l i).symm a) = a := fun i a => (l i).apply_symm_apply a
  have hlab : ∀ a, Function.Injective fun i => (l i).symm a := by
    intro a i k hik
    dsimp only at hik
    refine hL2 ((l i).symm a) ?_
    dsimp only
    rw [hl, hik, hl]
  let T : Fin n → Fin n → α := fun i a => r i (e ((l i).symm a))
  have hTrow : ∀ i, BijOn (T i) univ (Bs i) := by
    intro i
    have h1 : BijOn (fun a => e ((l i).symm a)) univ B := by
      refine ⟨fun a _ => heB _, fun a _ b _ h => (l i).symm.injective (heinj h), fun y hy => ?_⟩
      rw [← he] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨l i x, mem_univ _, by simp⟩
    exact (hrl i).bijOn.comp h1
  have hmemP : ∀ i a, T i a ≠ e ((l i).symm a) → (i, (l i).symm a) ∈ P := fun i a h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have huniq : ∀ a i k, T i a ≠ e ((l i).symm a) → T k a ≠ e ((l k).symm a) →
      (i, (l i).symm a) ≠ c₀ → (k, (l k).symm a) ≠ c₀ → i = k := by
    intro a i k h1 h2 h3 h4
    have := hL3 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h3, hmemP i a h1⟩))
      (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h4, hmemP k a h2⟩)) (by dsimp only; rw [hl, hl])
    exact congrArg Prod.fst this
  have hsingle : ∀ a i₀, (∀ j ≠ i₀, T j a = e ((l j).symm a)) →
      Function.Injective (fun i => T i a) ∧ M.IsBase (range fun i => T i a) := by
    intro a i₀ h
    exact column_of_single hB hr he (hlab a) i₀ h (hrE _ _)
      (or_iff_not_imp_left.2 fun hh => hsp _ _ hh)
  have hother : ∀ a, (c₀.1, (l c₀.1).symm a) ≠ c₀ →
      Function.Injective (fun i => T i a) ∧ M.IsBase (range fun i => T i a) := by
    intro a ha
    have hne : ∀ i, (i, (l i).symm a) ≠ c₀ := fun i h => ha (by
      have h1 : i = c₀.1 := congrArg Prod.fst h
      rw [← h1]; exact h)
    by_cases h : ∃ i, T i a ≠ e ((l i).symm a)
    · obtain ⟨i, hi⟩ := h
      exact hsingle a i fun j hj => by_contra fun hh => hj (huniq a j i hh hi (hne j) (hne i))
    · push Not at h
      exact hsingle a a fun j _ => h j
  obtain ⟨i₀, x₀⟩ := c₀
  obtain ⟨a, ha⟩ : ∃ a, a = L i₀ x₀ := ⟨_, rfl⟩
  have ha' : (l i₀).symm a = x₀ := by rw [Equiv.symm_apply_eq]; exact ha
  have hother' : ∀ c ≠ a, Function.Injective (fun i => T i c) ∧
      M.IsBase (range fun i => T i c) := fun c hc => hother c fun h => hc (by
    have := congrArg Prod.snd h
    dsimp only at this
    rw [ha, ← this, hl])
  by_cases hcol : Function.Injective (fun i => T i a) ∧ M.IsBase (range fun i => T i a)
  · have hall : ∀ c, Function.Injective (fun i => T i c) ∧ M.IsBase (range fun i => T i c) :=
      fun c => by
        by_cases hc : c = a
        · exact hc ▸ hcol
        · exact hother' c hc
    exact ⟨T, hTrow, fun c => (hall c).1, fun c => (hall c).2⟩
  -- column `a` has exactly two nonreference entries
  have h0 : T i₀ a ≠ e ((l i₀).symm a) := by
    intro h0
    apply hcol
    by_cases h : ∃ i, T i a ≠ e ((l i).symm a)
    · obtain ⟨i, hi⟩ := h
      have hne : ∀ j, T j a ≠ e ((l j).symm a) → (j, (l j).symm a) ≠ (i₀, x₀) := fun j hj h => by
        obtain rfl : j = i₀ := congrArg Prod.fst h
        exact hj h0
      exact hsingle a i fun j hj => by_contra fun hh => hj (huniq a j i hh hi (hne j hh) (hne i hi))
    · push Not at h
      exact hsingle a a fun j _ => h j
  obtain ⟨i, hi0, h1⟩ : ∃ i, i ≠ i₀ ∧ T i a ≠ e ((l i).symm a) := by
    by_contra hh
    push Not at hh
    exact hcol (hsingle a i₀ hh)
  have hpair : ∀ j, j ≠ i₀ → j ≠ i → T j a = e ((l j).symm a) := fun j hj0 hj => by
    by_contra hh
    exact hj (huniq a j i hh h1 (fun h => hj0 (congrArg Prod.fst h))
      (fun h => hi0 (congrArg Prod.fst h)))
  have s0 := hsp _ _ h0
  have s1 := hsp _ _ h1
  have h01 : e ((l i).symm a) ∈ M.fundCircuit (T i₀ a) B := by
    by_contra hh
    exact hcol (column_of_pair hB hr he (hlab a) hpair (hrE _ _) (hrE _ _) s0 s1 hh)
  have h10 : e ((l i₀).symm a) ∈ M.fundCircuit (T i a) B := by
    by_contra hh
    exact hcol (column_of_pair hB hr he (hlab a) (fun j h h' => hpair j h' h) (hrE _ _) (hrE _ _)
      s1 s0 hh)
  -- a column of reference elements
  obtain ⟨b, hb⟩ : ∃ b, b ∉ (P.erase (i₀, x₀)).image fun p => L p.1 p.2 := by
    by_contra hh
    push Not at hh
    have h2 : (Finset.univ : Finset (Fin n)) ⊆ (P.erase (i₀, x₀)).image fun p => L p.1 p.2 :=
      fun y _ => hh y
    have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  have hab : a ≠ b := by
    rintro rfl
    exact hb (Finset.mem_image.2 ⟨(i, (l i).symm a), Finset.mem_erase.2
      ⟨fun h => hi0 (congrArg Prod.fst h), hmemP i a h1⟩, hl i a⟩)
  have hbref : ∀ j, T j b = e ((l j).symm b) := fun j => by
    by_contra hh
    refine hb (Finset.mem_image.2 ⟨(j, (l j).symm b), Finset.mem_erase.2
      ⟨fun h => hab ?_, hmemP j b hh⟩, hl j b⟩)
    obtain rfl : j = i₀ := congrArg Prod.fst h
    have h2 : (l j).symm b = x₀ := congrArg Prod.snd h
    exact (l j).symm.injective (ha'.trans h2.symm)
  let A := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hlab a))
  let D := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hlab b))
  obtain ⟨W, hW1, hW2⟩ := repair hB hr he A D (ent := fun j => T j a) hi0.symm hpair (hrE _ _)
    (hrE _ _) s0 s1 h01 h10
  let T' : Fin n → Fin n → α := fun j c => if j ∈ W then T j (Equiv.swap a b c) else T j c
  have hT' : ∀ c, Function.Injective (fun i => T' i c) ∧ M.IsBase (range fun i => T' i c) := by
    intro c
    by_cases hca : c = a
    · subst hca
      refine hW1 _ (fun j hj => ?_) (fun j hj => ?_)
      · simp only [T', ite_eq_left hj, Equiv.swap_apply_left]
        exact hbref j
      · simp only [T', ite_eq_right hj]
    by_cases hcb : c = b
    · subst hcb
      refine hW2 _ (fun j hj => ?_) (fun j hj => ?_)
      · simp only [T', ite_eq_left hj, Equiv.swap_apply_right]
      · simp only [T', ite_eq_right hj]
        exact hbref j
    · have h2 : (fun i => T' i c) = fun i => T i c := by
        funext j
        simp only [T', Equiv.swap_apply_of_ne_of_ne hca hcb, ite_self]
      rw [h2]
      exact hother' c hca
  refine ⟨T', fun j => ?_, fun c => (hT' c).1, fun c => (hT' c).2⟩
  by_cases hj : j ∈ W
  · have h2 : T' j = T j ∘ Equiv.swap a b := by funext c; simp [T', hj]
    rw [h2]
    exact (hTrow j).comp (Equiv.swap a b).bijective.bijOn_univ
  · have h2 : T' j = T j := by funext c; simp [T', hj]
    rw [h2]
    exact hTrow j

end RotaCommonReferenceDistance
