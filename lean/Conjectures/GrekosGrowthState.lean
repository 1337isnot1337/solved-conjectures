import Conjectures.GrekosGrowthRep

/-! A finite prefix, the marks chosen so far, and a periodic tail.
Coverage is uniform over all choices of deleted marks. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

structure Stage where
  R : ℕ
  m : ℕ
  count : ℕ
  A : Set ℕ
  P : Set ℕ
  b : ℕ → ℕ

namespace Stage
variable {h : ℕ} {k : ℕ → ℕ} {s t u : Stage}

def live (s : Stage) (J : Set ℕ) : Set ℕ :=
  {x | x ∈ s.A ∧ ∀ i < s.count, i ∈ J → s.b i ≠ x}

def rest (s : Stage) (i : ℕ) : Set ℕ :=
  {x | x ∈ s.P ∨ ∃ j < s.count, j ≠ i ∧ s.b j = x}

structure Valid (s : Stage) (h : ℕ) (k : ℕ → ℕ) : Prop where
  ord : Ordinary s.P h s.m
  tail : ∀ x > s.R, x ∈ s.A ↔ x ∈ s.P
  zero : 0 ∈ s.A
  marks : ∀ i < s.count, 0 < s.b i ∧ s.b i ≤ s.R ∧ s.b i ∈ s.A ∧ s.b i ∉ s.P
  distinct : ∀ i j, i < j → j < s.count → s.b i < s.b j
  partition : ∀ x ∈ s.A, x ∈ s.P ∨ ∃ j < s.count, s.b j = x
  separated : ∀ i < s.count, Separated (s.rest i) h s.m (s.b i)
  cover : ∀ J : Set ℕ, ∀ l ≥ h, (∀ i < s.count, i ∈ J → k i ≤ l) →
    ∀ n, Rep (s.live J) l n

structure Extends (s t : Stage) : Prop where
  cutoff : s.R ≤ t.R
  steps : s.count ≤ t.count
  marks : ∀ i < s.count, t.b i = s.b i
  same : ∀ x ≤ s.R, x ∈ t.A ↔ x ∈ s.A
  fresh : ∀ i, s.count ≤ i → i < t.count → s.R < t.b i

theorem Extends.refl (s : Stage) : Extends s s :=
  ⟨le_rfl,le_rfl,fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ a b => (not_lt.mpr a b).elim⟩

theorem Extends.trans (a : Extends s t) (b : Extends t u) : Extends s u := by
  refine ⟨a.cutoff.trans b.cutoff,a.steps.trans b.steps,fun i hi =>
    (b.marks i (hi.trans_le a.steps)).trans (a.marks i hi),
    fun x hx => (b.same x (hx.trans a.cutoff)).trans (a.same x hx),?_⟩
  intro i hi hu
  rcases lt_or_ge i t.count with h|h
  · rw [b.marks i h]
    exact a.fresh i hi h
  exact a.cutoff.trans_lt (b.fresh i h hu)

theorem Extends.fixed (a : Extends s t) (J : Set ℕ) {x : ℕ} (hx : x ≤ s.R) :
    x ∈ t.live J ↔ x ∈ s.live J := by
  rw [live,live,Set.mem_ofPred_eq,Set.mem_ofPred_eq,a.same x hx]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi hJ
    rw [← a.marks i hi]
    exact h i (hi.trans_le a.steps) hJ
  intro h i hi hJ
  rcases lt_or_ge i s.count with h'|h'
  · rw [a.marks i h']
    exact h i h' hJ
  exact (hx.trans_lt (a.fresh i h' hi)).ne'

theorem Valid.zero_live (h : s.Valid h k) (J : Set ℕ) : 0 ∈ s.live J :=
  ⟨h.zero,fun i hi _ => (h.marks i hi).1.ne'⟩

theorem Valid.unmarked (a : s.Valid h k) {x : ℕ} (hx : s.R < x) (J : Set ℕ) :
    ∀ i < s.count, i ∈ J → s.b i ≠ x :=
  fun i hi _ => ((a.marks i hi).2.1.trans_lt hx).ne

theorem Valid.live_subset (a : s.Valid h k) (i : ℕ) (hi : i < s.count) :
    s.live {i} ⊆ s.rest i := by
  intro x hx
  rcases a.partition x hx.1 with h|⟨j,hj,rfl⟩
  · exact .inl h
  exact .inr ⟨j,hj,fun e => hx.2 i hi rfl (by rw [e]),rfl⟩

def first : Stage := ⟨0,1,0,Set.univ,Set.univ,fun _ => 0⟩

theorem valid_first (hh : 3 ≤ h) (k : ℕ → ℕ) : first.Valid h k := by
  have full : Full Set.univ (h-1) 1 :=
    fun n => ⟨fun _ => 0,fun _ => Set.mem_univ _,by simp [Nat.ModEq,Nat.mod_one]⟩
  refine ⟨⟨by decide,Set.mem_univ _,fun _ _ _ => Iff.rfl,full⟩,fun _ _ => Iff.rfl,
    Set.mem_univ _,fun i hi => (Nat.not_lt_zero i hi).elim,
    fun _ j _ hj => (Nat.not_lt_zero j hj).elim,fun _ _ => .inl (Set.mem_univ _),
    fun i hi => (Nat.not_lt_zero i hi).elim,?_⟩
  intro J l hl _ n
  exact (Rep.one_univ (k:=l) (by omega) n).map_set
    (fun _ _ => ⟨Set.mem_univ _,fun i hi => (Nat.not_lt_zero i hi).elim⟩)

end Stage
end
end GrekosOrderGrowth
