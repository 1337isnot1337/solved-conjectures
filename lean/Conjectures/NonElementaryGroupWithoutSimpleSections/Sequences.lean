import Conjectures.NonElementaryGroupWithoutSimpleSections.Forest
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Order.Lattice.Nat

/-!
# The equation `X = I × 𝒱(X)`

The set `𝒱(Y)` of Section 3 of the written proof is `Seq o`, where `o` is the base point of `Y`.  This file
identifies the set `X` of the file `Forest` with `I × 𝒱(X)` (`seqEquiv`).  The identification respects components,
heights, children and spine vertices.  The last part contains the rank and (3.1).
-/

namespace NonElementaryGroupWithoutSimpleSections

open X

/-- The set `𝒱(Y)`.  A sequence `(v_l)_{l > j}` of height `j` is stored as the pair of `j` and the function on `ℤ`
that has the value `v_l` for `l > j` and the value `o` for `l ≤ j`. -/
@[ext] structure Seq {Y : Type*} (o : Y) where
  /-- The height. -/
  height : ℤ
  /-- The entries. -/
  entry : ℤ → Y
  entry_le : ∀ l ≤ height, entry l = o
  finite : {l | entry l ≠ o}.Finite

namespace Seq

variable {Y : Type*} {o : Y}

/-- The sequence `v[y]`. -/
def child (v : Seq o) (y : Y) : Seq o where
  height := v.height - 1
  entry := Function.update v.entry v.height y
  entry_le l hl := by rw [Function.update_of_ne (by omega), v.entry_le l (by omega)]
  finite := (v.finite.union (Set.finite_singleton v.height)).subset fun l hl => by
    by_cases h : l = v.height
    · exact .inr h
    · exact .inl (by rwa [Set.mem_ofPred_eq, Function.update_of_ne h] at hl)

/-- The sequence `a_m`. -/
def spine (o : Y) (m : ℤ) : Seq o where
  height := m
  entry _ := o
  entry_le _ _ := rfl
  finite := by simp

end Seq

/-- The entry `v_l` of the element `x = (i; v)` of `X`, and `o` if `l` is at most the height. -/
def ent (x : X) (l : ℤ) : X := if ht x < l then last (par^[(l - ht x - 1).toNat] x) else o

theorem ent_of_le {x : X} {l : ℤ} (h : l ≤ ht x) : ent x l = o := ite_eq_right (not_lt.2 h)

theorem ent_sp (i : Ix) (m l : ℤ) : ent (sp i m) l = o := by
  rw [ent, iter_sp, last_sp, ite_self]

theorem ent_ch (y x : X) : ent (ch y x) = Function.update (ent y) (ht y) x := by
  funext l
  rcases lt_trichotomy l (ht y) with h | rfl | h
  · rw [Function.update_of_ne h.ne, ent_of_le h.le, ent_of_le (by rw [ht_ch]; omega)]
  · rw [Function.update_self, ent, ht_ch, ite_eq_left (by omega)]
    simp
  · rw [Function.update_of_ne h.ne', ent, ent, ht_ch, ite_eq_left (by omega), ite_eq_left h,
      show (l - (ht y - 1) - 1).toNat = (l - ht y - 1).toNat + 1 by omega, Function.iterate_succ_apply, par_ch]

theorem finite_ent (x : X) : {l | ent x l ≠ o}.Finite := by
  obtain ⟨N, hN⟩ := exists_iter x
  refine (Set.finite_Icc (ht x) (ht x + N + 1)).subset fun l hl => ?_
  by_contra h
  refine hl ?_
  by_cases h1 : ht x < l
  · have h2 : ¬ l ≤ ht x + N + 1 := fun h' => h ⟨h1.le, h'⟩
    rw [ent, ite_eq_left h1, hN _ (by omega), last_sp]
  · exact ent_of_le (not_lt.1 h1)

theorem eq_of_ent {x x' : X} (h1 : comp x = comp x') (h2 : ht x = ht x') (h3 : ent x = ent x') : x = x' := by
  have key : ∀ n (x x' : X), ht x = ht x' → ent x = ent x' → par^[n] x = par^[n] x' → x = x' := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ h => h
    | succ n ih =>
      intro x x' h2 h3 h
      rw [← ch_par_last x, ← ch_par_last x'] at h3 ⊢
      rw [ent_ch, ent_ch, ht_par, ht_par, h2] at h3
      have h4 : last x = last x' := by simpa using congrFun h3 (ht x' + 1)
      have h5 : ent (par x) = ent (par x') := by
        funext l
        by_cases hl : l = ht x' + 1
        · rw [ent_of_le (by rw [ht_par, h2, hl]), ent_of_le (by rw [ht_par, hl])]
        · simpa [Function.update_of_ne hl] using congrFun h3 l
      rw [h4, ih _ _ (by rw [ht_par, ht_par, h2]) h5 (by simpa using h)]
  obtain ⟨N, hN⟩ := exists_iter x
  obtain ⟨N', hN'⟩ := exists_iter x'
  exact key (N + N') x x' h2 h3 (by rw [hN _ (by omega), hN' _ (by omega), h1, h2])

theorem exists_of_ent (i : Ix) (k : ℕ) : ∀ (j : ℤ) (v : ℤ → X), (∀ l ≤ j, v l = o) → (∀ l > j + k, v l = o) →
    ∃ x, comp x = i ∧ ht x = j ∧ ent x = v := by
  induction k with
  | zero =>
    intro j v h1 h2
    refine ⟨sp i j, rfl, rfl, funext fun l => ?_⟩
    rw [ent_sp]
    rcases le_or_gt l j with h | h
    · exact (h1 l h).symm
    · exact (h2 l (by simpa using h)).symm
  | succ k ih =>
    intro j v h1 h2
    obtain ⟨y, hy1, hy2, hy3⟩ := ih (j + 1) (Function.update v (j + 1) o) (fun l hl => by
      by_cases h : l = j + 1
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h, h1 l (by omega)]) (fun l hl => by
      rw [Function.update_of_ne (by omega), h2 l (by push_cast; omega)])
    refine ⟨ch y (v (j + 1)), by rw [comp_ch, hy1], by rw [ht_ch, hy2]; omega, ?_⟩
    rw [ent_ch, hy3, hy2, Function.update_idem, Function.update_eq_self]

/-- The sequence of an element of `X`. -/
def toSeq (x : X) : Seq o := ⟨ht x, ent x, fun _ => ent_of_le, finite_ent x⟩

/-- The identification of `X` with `I × 𝒱(X)`. -/
noncomputable def seqEquiv : X ≃ Ix × Seq o := Equiv.ofBijective (fun x => (comp x, toSeq x)) <| by
  constructor
  · intro x x' h
    exact eq_of_ent (congrArg Prod.fst h) (congrArg (fun p => p.2.height) h) (congrArg (fun p => p.2.entry) h)
  · rintro ⟨i, v⟩
    obtain ⟨M, hM⟩ := v.finite.bddAbove
    obtain ⟨x, h1, h2, h3⟩ := exists_of_ent i (M - v.height).toNat v.height v.entry v.entry_le fun l hl => by
      by_contra h
      have := hM h
      omega
    exact ⟨x, Prod.ext h1 (Seq.ext h2 h3)⟩

theorem seqEquiv_apply (x : X) : seqEquiv x = (comp x, toSeq x) := rfl

/-- The child `y[x]` of `y = (i; v)` is `(i; v[x])`. -/
theorem seqEquiv_ch (y x : X) : seqEquiv (ch y x) = ((seqEquiv y).1, (seqEquiv y).2.child x) :=
  Prod.ext (comp_ch y x) (Seq.ext (ht_ch y x) (ent_ch y x))

/-- `sp i m` is the element `(i; a_m)`. -/
theorem seqEquiv_sp (i : Ix) (m : ℤ) : seqEquiv (sp i m) = (i, Seq.spine o m) :=
  Prod.ext rfl (Seq.ext rfl (funext (ent_sp i m)))

/-! ### The rank -/

/-- The set `Ξ = {o, 1, 2}`. -/
def Xi : Set X := {o, one, two}

/-- The subsets `X_n` of `X`: `X_0 = Ξ`, and `X_{n+1}` is the set of all `(i; v)` with entries in `X_n`. -/
def Xn : ℕ → Set X
  | 0 => Xi
  | n + 1 => {x | ∀ l, ent x l ∈ Xn n}

theorem o_mem_Xn (n : ℕ) : o ∈ Xn n := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih => intro l; rw [show ent o l = o from ent_sp _ _ _]; exact ih

theorem ch_mem_Xn {n : ℕ} {y x : X} (hy : y ∈ Xn (n + 1)) (hx : x ∈ Xn n) : ch y x ∈ Xn (n + 1) := by
  intro l
  rw [ent_ch]
  by_cases h : l = ht y
  · rw [h, Function.update_self]; exact hx
  · rw [Function.update_of_ne h]; exact hy l

theorem sp_mem_Xn (i : Ix) (m : ℤ) (n : ℕ) : sp i m ∈ Xn (n + 1) := fun l => by
  rw [ent_sp]; exact o_mem_Xn n

theorem Xn_mono : Monotone Xn := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    rintro x (rfl | rfl | rfl)
    · exact o_mem_Xn 1
    · exact ch_star_one ▸ ch_mem_Xn (sp_mem_Xn _ _ _) (show one ∈ Xi by simp [Xi])
    · exact ch_star_two ▸ ch_mem_Xn (sp_mem_Xn _ _ _) (show two ∈ Xi by simp [Xi])
  | succ n ih => exact fun x hx l => ih (hx l)

/-- `X` is the union of the sets `X_n`. -/
theorem exists_mem_Xn (x : X) : ∃ n, x ∈ Xn n := by
  refine ind (p := fun x => ∃ n, x ∈ Xn n) (fun i m => ⟨1, sp_mem_Xn i m 0⟩) ⟨0, .inr (.inl rfl)⟩
    ⟨0, .inr (.inr rfl)⟩ ?_ x
  rintro y x - ⟨m, hm⟩ ⟨n, hn⟩
  exact ⟨m + n + 1, ch_mem_Xn (Xn_mono (by omega) hm) (Xn_mono (by omega) hn)⟩

/-- The rank of `x`: the least `n` with `x ∈ X_n`. -/
noncomputable def rank (x : X) : ℕ := sInf {n | x ∈ Xn n}

/-- (3.1): the entries of an element of `X` outside `Ξ` have smaller rank than the element. -/
theorem rank_ent_lt {x : X} (hx : x ∉ Xi) (l : ℤ) : rank (ent x l) < rank x := by
  have h : x ∈ Xn (rank x) := Nat.sInf_mem (exists_mem_Xn x)
  generalize rank x = n at h
  cases n with
  | zero => exact absurd h hx
  | succ n => exact Nat.lt_succ_of_le (Nat.sInf_le (h l))

end NonElementaryGroupWithoutSimpleSections
