import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Sort
import Mathlib.Logic.Relation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Sagan–Wilson's plactic centralizer stability conjecture

For a word `u` on the positive integers with largest letter `m`, the plactic centralizers of the
powers `u ^ k` are the same for all `k ≥ m (m + 1) / 2 + 2`, and equal the union of the
centralizers of all positive powers.  This is Conjecture 7.2 of Sagan and Wilson, *Centralizers in
the plactic monoid*, with an explicit cutoff.  The written proof is
`results/sagan-wilson-plactic/PROOF.md`.

No theorem about the plactic monoid is assumed.  The two facts that the written proof cites from
Johnson and Kambites are proved here:

* `KEq.W_eq`: the tropical matrix entries `W w p q` are invariant under the Knuth relations;
* `kEq_of_W_eq`: words with the same entries are Knuth equivalent.  Every word is brought to the
  column reading word of a semistandard tableau by column insertion, and the tableau is recovered
  from the entries between `{1, …, d}` and `{j - d + 1, …, j}`.

A state (a set of positive integers) is encoded by its counting function, so that no ambient
alphabet or subset size has to be fixed: the lattice operations are the pointwise maximum and
minimum, and `p` precedes `q` in the lattice when `q ≤ p` pointwise.
-/

namespace SaganWilsonPlacticStability

/-! ## The statement's definitions -/

/-- The two elementary Knuth relations, applied inside a word. -/
inductive Knuth : List ℕ → List ℕ → Prop where
  | first (a b : List ℕ) (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
      Knuth (a ++ [x,z,y] ++ b) (a ++ [z,x,y] ++ b)
  | second (a b : List ℕ) (x y z : ℕ) (hxy : x < y) (hyz : y ≤ z) :
      Knuth (a ++ [y,x,z] ++ b) (a ++ [y,z,x] ++ b)

/-- Two words commute in the plactic monoid. -/
def Commutes (u v : List ℕ) : Prop :=
  Relation.EqvGen Knuth (u ++ v) (v ++ u)

/-- The `k`-fold concatenation of `u`. -/
def power (u : List ℕ) (k : ℕ) : List ℕ := (List.replicate k u).flatten

/-- `m (m + 1) / 2 + 2`, where `m` is the largest letter of `u` (and `0` if `u` is empty). -/
def cutoff (u : List ℕ) : ℕ :=
  let m := u.foldl max 0
  m*(m+1)/2+2

/-! ## Knuth equivalence is a congruence -/

/-- Knuth equivalence. -/
abbrev KEq : List ℕ → List ℕ → Prop := Relation.EqvGen Knuth

theorem Knuth.context {v w : List ℕ} (h : Knuth v w) (a b : List ℕ) :
    Knuth (a ++ v ++ b) (a ++ w ++ b) := by
  cases h with
  | first a' b' x y z hxy hyz => simpa using Knuth.first (a ++ a') (b' ++ b) x y z hxy hyz
  | second a' b' x y z hxy hyz => simpa using Knuth.second (a ++ a') (b' ++ b) x y z hxy hyz

theorem KEq.context {v w : List ℕ} (h : KEq v w) (a b : List ℕ) :
    KEq (a ++ v ++ b) (a ++ w ++ b) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.context a b)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem KEq.append_left {v w : List ℕ} (h : KEq v w) (a : List ℕ) : KEq (a ++ v) (a ++ w) := by
  simpa using h.context a []

theorem KEq.append_right {v w : List ℕ} (h : KEq v w) (b : List ℕ) : KEq (v ++ b) (w ++ b) := by
  simpa using h.context [] b

theorem Knuth.perm {v w : List ℕ} (h : Knuth v w) : v.Perm w := by
  cases h with
  | first a b x y z _ _ =>
    exact ((List.Perm.swap z x [y]).append_left a).append_right b
  | second a b x y z _ _ =>
    exact (((List.Perm.swap z x []).cons y).append_left a).append_right b

theorem KEq.perm {v w : List ℕ} (h : KEq v w) : v.Perm w := by
  induction h with
  | rel _ _ h => exact h.perm
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Powers -/

theorem power_zero (u : List ℕ) : power u 0 = [] := rfl

theorem power_succ (u : List ℕ) (k : ℕ) : power u (k + 1) = u ++ power u k := by
  simp [power, List.replicate_succ]

theorem power_add (u : List ℕ) (k l : ℕ) : power u (k + l) = power u k ++ power u l := by
  rw [power, List.replicate_add, List.flatten_append]; rfl

theorem mem_power {u : List ℕ} {k x : ℕ} (h : x ∈ power u k) : x ∈ u := by
  simp only [power, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨_, rfl⟩, h⟩ := h
  exact h

theorem length_power (u : List ℕ) (k : ℕ) : (power u k).length = k * u.length := by
  simp [power]

/-- A word commuting with a power commutes with all multiples of that power. -/
theorem Commutes.multiple {u v : List ℕ} {a : ℕ} (h : Commutes v (power u a)) (n : ℕ) :
    Commutes v (power u (n * a)) := by
  induction n with
  | zero => simpa [Commutes, power_zero] using Relation.EqvGen.refl v
  | succ n ih =>
    unfold Commutes at *
    rw [Nat.succ_mul, power_add]
    have h₁ := KEq.append_right ih (power u a)
    have h₂ := KEq.append_left h (power u (n * a))
    simp only [List.append_assoc] at *
    exact .trans _ _ _ h₁ h₂

/-! ## States and scores

A state is encoded by its counting function: `f x` is the number of elements `≤ x`
of a set of positive integers.  Later states are pointwise smaller.  The meet and join of
states are the pointwise maximum and minimum. -/

/-- `f` is the counting function of a set of positive integers. -/
def IsState (f : ℕ → ℕ) : Prop := f 0 = 0 ∧ ∀ x, f x ≤ f (x + 1) ∧ f (x + 1) ≤ f x + 1

/-- The indicator that `x` lies in the state `f`. -/
def ind (f : ℕ → ℕ) (x : ℕ) : ℕ := f x - f (x - 1)

theorem IsState.sup {f g : ℕ → ℕ} (hf : IsState f) (hg : IsState g) : IsState (f ⊔ g) := by
  refine ⟨by simp [hf.1, hg.1], fun x => ?_⟩
  have := hf.2 x; have := hg.2 x
  simp only [Pi.sup_apply]; omega

theorem IsState.inf {f g : ℕ → ℕ} (hf : IsState f) (hg : IsState g) : IsState (f ⊓ g) := by
  refine ⟨by simp [hf.1, hg.1], fun x => ?_⟩
  have := hf.2 x; have := hg.2 x
  simp only [Pi.inf_apply]; omega

theorem IsState.mono {f : ℕ → ℕ} (hf : IsState f) : Monotone f :=
  monotone_nat_of_le_succ fun x => (hf.2 x).1

theorem IsState.pred {f : ℕ → ℕ} (hf : IsState f) (x : ℕ) :
    f (x - 1) ≤ f x ∧ f x ≤ f (x - 1) + 1 := by
  cases x with
  | zero => simp
  | succ x => simpa using hf.2 x

theorem IsState.le_self {f : ℕ → ℕ} (hf : IsState f) (x : ℕ) : f x ≤ x := by
  induction x with
  | zero => exact hf.1.le
  | succ x ih => have := hf.2 x; omega

theorem ind_le_one {f : ℕ → ℕ} (hf : IsState f) (x : ℕ) : ind f x ≤ 1 := by
  have := hf.pred x; unfold ind; omega

theorem ind_sup_add_ind_inf {f g : ℕ → ℕ} (hf : IsState f) (hg : IsState g) (x : ℕ) :
    ind (f ⊔ g) x + ind (f ⊓ g) x = ind f x + ind g x := by
  have := hf.pred x; have := hg.pred x
  simp only [ind, Pi.sup_apply, Pi.inf_apply]; omega

/-- `Run w p q s`: some sequence of states, starting below `p`, ending above `q` and pointwise
decreasing, one state for each position of `w`, captures exactly `s` positions of `w`. -/
def Run : List ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop
  | [], p, q, s => q ≤ p ∧ s = 0
  | x :: w, p, q, s => ∃ f, IsState f ∧ f ≤ p ∧ ∃ t, Run w f q t ∧ s = ind f x + t

theorem Run.le {w : List ℕ} {p q : ℕ → ℕ} {s : ℕ} (h : Run w p q s) : q ≤ p := by
  induction w generalizing p s with
  | nil => exact h.1
  | cons x w ih => obtain ⟨f, _, hf, t, ht, _⟩ := h; exact (ih ht).trans hf

theorem Run.le_length {w : List ℕ} {p q : ℕ → ℕ} {s : ℕ} (h : Run w p q s) : s ≤ w.length := by
  induction w generalizing p s with
  | nil => simp [h.2]
  | cons x w ih =>
    obtain ⟨f, hf, _, t, ht, rfl⟩ := h
    have := ih ht; have := ind_le_one hf x
    simp only [List.length_cons]; omega

theorem Run.weaken_left {w : List ℕ} {p p' q : ℕ → ℕ} {s : ℕ} (h : Run w p q s) (hp : p ≤ p') :
    Run w p' q s := by
  cases w with
  | nil => exact ⟨h.1.trans hp, h.2⟩
  | cons x w => obtain ⟨f, hf, hfp, t⟩ := h; exact ⟨f, hf, hfp.trans hp, t⟩

theorem Run.weaken_right {w : List ℕ} {p q q' : ℕ → ℕ} {s : ℕ} (h : Run w p q s) (hq : q' ≤ q) :
    Run w p q' s := by
  induction w generalizing p s with
  | nil => exact ⟨hq.trans h.1, h.2⟩
  | cons x w ih => obtain ⟨f, hf, hfp, t, ht, e⟩ := h; exact ⟨f, hf, hfp, t, ih ht, e⟩

theorem Run.append {v w : List ℕ} {p q r : ℕ → ℕ} {s t : ℕ} (hv : Run v p r s) (hw : Run w r q t) :
    Run (v ++ w) p q (s + t) := by
  induction v generalizing p s with
  | nil => obtain ⟨h, rfl⟩ := hv; simpa using hw.weaken_left h
  | cons x v ih =>
    obtain ⟨f, hf, hfp, t', ht, rfl⟩ := hv
    exact ⟨f, hf, hfp, _, ih ht, by omega⟩

theorem Run.split {v w : List ℕ} {p q : ℕ → ℕ} {s : ℕ} (hp : IsState p)
    (h : Run (v ++ w) p q s) :
    ∃ r, IsState r ∧ ∃ s₁ s₂, Run v p r s₁ ∧ Run w r q s₂ ∧ s = s₁ + s₂ := by
  induction v generalizing p s with
  | nil => exact ⟨p, hp, 0, s, ⟨le_rfl, rfl⟩, h, by simp⟩
  | cons x v ih =>
    obtain ⟨f, hf, hfp, t, ht, rfl⟩ := h
    obtain ⟨r, hr, s₁, s₂, h₁, h₂, rfl⟩ := ih hf ht
    exact ⟨r, hr, _, s₂, ⟨f, hf, hfp, s₁, h₁, rfl⟩, h₂, by omega⟩

/-- The lattice inequality at the level of state sequences. -/
theorem Run.lattice {w : List ℕ} {p q p' q' : ℕ → ℕ} {s s' : ℕ}
    (h : Run w p q s) (h' : Run w p' q' s') :
    ∃ a b, Run w (p ⊔ p') (q ⊔ q') a ∧ Run w (p ⊓ p') (q ⊓ q') b ∧ a + b = s + s' := by
  induction w generalizing p p' s s' with
  | nil =>
    exact ⟨0, 0, ⟨sup_le_sup h.1 h'.1, rfl⟩, ⟨inf_le_inf h.1 h'.1, rfl⟩, by rw [h.2, h'.2]⟩
  | cons x w ih =>
    obtain ⟨f, hf, hfp, t, ht, rfl⟩ := h
    obtain ⟨g, hg, hgp, t', ht', rfl⟩ := h'
    obtain ⟨a, b, ha, hb, e⟩ := ih ht ht'
    have := ind_sup_add_ind_inf hf hg x
    exact ⟨_, _, ⟨_, hf.sup hg, sup_le_sup hfp hgp, a, ha, rfl⟩,
      ⟨_, hf.inf hg, inf_le_inf hfp hgp, b, hb, rfl⟩, by omega⟩

/-- The number of positions of `w` captured by the constant state `f`. -/
def diag (w : List ℕ) (f : ℕ → ℕ) : ℕ := (w.map (ind f)).sum

theorem run_const (w : List ℕ) {f : ℕ → ℕ} (hf : IsState f) : Run w f f (diag w f) := by
  induction w with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons x w ih => exact ⟨f, hf, le_rfl, _, ih, by simp [diag]⟩

/-- If the endpoints of a run agree on `[0, n]` and all letters are at most `n`, the score is that
of a constant state. -/
theorem Run.eq_diag {w : List ℕ} {p q : ℕ → ℕ} {s n : ℕ} (h : Run w p q s)
    (hw : ∀ x ∈ w, x ≤ n) (hpq : ∀ x ≤ n, p x = q x) : s = diag w q := by
  induction w generalizing p s with
  | nil => simp [h.2, diag]
  | cons x w ih =>
    obtain ⟨f, hf, hfp, t, ht, rfl⟩ := h
    have hfq : ∀ x ≤ n, f x = q x := fun x hx =>
      le_antisymm ((hfp x).trans (hpq x hx).le) (ht.le x)
    have hx : x ≤ n := hw x (by simp)
    rw [ih ht (fun y hy => hw y (by simp [hy])) hfq]
    simp [diag, ind, hfq x hx, hfq (x - 1) (by omega)]

/-- The matrix entry: the largest number of captured positions. -/
noncomputable def W (w : List ℕ) (p q : ℕ → ℕ) : ℕ := sSup {s | Run w p q s}

theorem bddAbove_run (w : List ℕ) (p q : ℕ → ℕ) : BddAbove {s | Run w p q s} :=
  ⟨w.length, fun _ h => Run.le_length h⟩

theorem Run.le_W {w : List ℕ} {p q : ℕ → ℕ} {s : ℕ} (h : Run w p q s) : s ≤ W w p q :=
  le_csSup (bddAbove_run w p q) h

theorem run_W (w : List ℕ) {p q : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) : Run w p q (W w p q) :=
  Nat.sSup_mem ⟨_, (run_const w hq).weaken_left h⟩ (bddAbove_run w p q)

theorem W_le {w : List ℕ} {p q : ℕ → ℕ} {n : ℕ} (hq : IsState q) (h : q ≤ p)
    (H : ∀ s, Run w p q s → s ≤ n) : W w p q ≤ n := H _ (run_W w hq h)

theorem W_le_length (w : List ℕ) {p q : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) :
    W w p q ≤ w.length := (run_W w hq h).le_length

theorem W_mono_left (w : List ℕ) {p p' q : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) (hp : p ≤ p') :
    W w p q ≤ W w p' q := ((run_W w hq h).weaken_left hp).le_W

theorem W_mono_right (w : List ℕ) {p q q' : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) (hq' : q' ≤ q) :
    W w p q ≤ W w p q' := ((run_W w hq h).weaken_right hq').le_W

theorem W_append_ge (v w : List ℕ) {p q r : ℕ → ℕ} (hq : IsState q) (hr : IsState r)
    (hqr : q ≤ r) (hrp : r ≤ p) : W v p r + W w r q ≤ W (v ++ w) p q :=
  ((run_W v hr hrp).append (run_W w hq hqr)).le_W

theorem W_append_exists (v w : List ℕ) {p q : ℕ → ℕ} (hp : IsState p) (hq : IsState q)
    (h : q ≤ p) :
    ∃ r, IsState r ∧ q ≤ r ∧ r ≤ p ∧ W (v ++ w) p q = W v p r + W w r q := by
  obtain ⟨r, hr, s₁, s₂, h₁, h₂, e⟩ := (run_W (v ++ w) hq h).split hp
  refine ⟨r, hr, h₂.le, h₁.le, le_antisymm ?_ (W_append_ge v w hq hr h₂.le h₁.le)⟩
  have := h₁.le_W; have := h₂.le_W; omega

/-- The lattice inequality (1) of the written proof. -/
theorem W_lattice (w : List ℕ) {p q p' q' : ℕ → ℕ} (hq : IsState q) (h : q ≤ p)
    (hq' : IsState q') (h' : q' ≤ p') :
    W w p q + W w p' q' ≤ W w (p ⊔ p') (q ⊔ q') + W w (p ⊓ p') (q ⊓ q') := by
  obtain ⟨a, b, ha, hb, e⟩ := (run_W w hq h).lattice (run_W w hq' h')
  have := ha.le_W; have := hb.le_W; omega

theorem W_self (w : List ℕ) {f : ℕ → ℕ} (hf : IsState f) : W w f f = diag w f :=
  (run_W w hf le_rfl).eq_diag (n := w.foldr max 0)
    (fun x hx => by
      induction w with
      | nil => simp at hx
      | cons y w ih =>
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact (ih hx).trans (by simp)) (fun _ _ => rfl)

/-! ## The scores are invariant under the Knuth relations -/

/-- The least state above `f` obtained by adding `x`. -/
def raise (x : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ := if t < x then f t else max (f t) (f (x - 1) + 1)

/-- The greatest state below `f` obtained by adding `x`. -/
def lower (x : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ := if t < x then min (f t) (f x - 1) else f t

theorem isState_raise {x : ℕ} (hx : 0 < x) {f : ℕ → ℕ} (hf : IsState f) : IsState (raise x f) := by
  refine ⟨by simp [raise, hx, hf.1], fun t => ?_⟩
  have := hf.2 t
  unfold raise
  rcases lt_trichotomy (t + 1) x with h | h | h
  · simp [h, show t < x by omega, this]
  · subst h; simp; omega
  · simp only [show ¬ t < x by omega, show ¬ t + 1 < x by omega, ite_false]; omega

theorem isState_lower {x : ℕ} {f : ℕ → ℕ} (hf : IsState f) :
    IsState (lower x f) := by
  refine ⟨by simp [lower, hf.1], fun t => ?_⟩
  have := hf.2 t
  unfold lower
  rcases lt_trichotomy (t + 1) x with h | h | h
  · simp only [h, show t < x by omega, ite_true]; omega
  · subst h; simp; omega
  · simp only [show ¬ t < x by omega, show ¬ t + 1 < x by omega, ite_false]; omega

theorem le_raise (x : ℕ) (f : ℕ → ℕ) : f ≤ raise x f := by
  intro t; show f t ≤ raise x f t; unfold raise; split_ifs <;> omega

theorem lower_le (x : ℕ) (f : ℕ → ℕ) : lower x f ≤ f := by
  intro t; show lower x f t ≤ f t; unfold lower; split_ifs <;> omega

theorem raise_le {x : ℕ} {f g : ℕ → ℕ} (hg : IsState g) (hfg : f ≤ g)
    (h : f (x - 1) + 1 ≤ g x) : raise x f ≤ g := by
  intro t; have : f t ≤ g t := hfg t; show raise x f t ≤ g t; unfold raise; split_ifs with ht
  · exact this
  · have := hg.mono (not_lt.1 ht); omega

theorem le_lower {x : ℕ} {f g : ℕ → ℕ} (hg : IsState g) (hfg : g ≤ f)
    (h : g (x - 1) + 1 ≤ f x) : g ≤ lower x f := by
  intro t; have : g t ≤ f t := hfg t; show g t ≤ lower x f t; unfold lower; split_ifs with ht
  · have := hg.mono (show t ≤ x - 1 by omega); omega
  · exact this

theorem ind_raise {x : ℕ} (hx : 0 < x) {f : ℕ → ℕ} (hf : IsState f) : ind (raise x f) x = 1 := by
  have := hf.pred x
  simp only [ind, raise, lt_irrefl, ite_false, show x - 1 < x by omega, ite_true]; omega

theorem ind_lower {x : ℕ} {f : ℕ → ℕ} (hf : IsState f) (h : 0 < f x) : ind (lower x f) x = 1 := by
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [hf.1] at h; exact absurd h (lt_irrefl _)
    · exact hx
  have := hf.pred x
  simp only [ind, lower, lt_irrefl, ite_false, show x - 1 < x by omega, ite_true]; omega

/-- Two three-letter words such that every state sequence for the first can be replaced by one for
the second, within the same endpoints and with at least the same score. -/
def Dominated (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Prop :=
  ∀ f₁ f₂ f₃ : ℕ → ℕ, IsState f₁ → IsState f₂ → IsState f₃ → f₂ ≤ f₁ → f₃ ≤ f₂ →
    ∃ g₁ g₂ g₃ : ℕ → ℕ, IsState g₁ ∧ IsState g₂ ∧ IsState g₃ ∧
      g₁ ≤ f₁ ∧ g₂ ≤ g₁ ∧ g₃ ≤ g₂ ∧ f₃ ≤ g₃ ∧
      ind f₁ a₁ + ind f₂ a₂ + ind f₃ a₃ ≤ ind g₁ b₁ + ind g₂ b₂ + ind g₃ b₃

theorem pos_of_ind {f : ℕ → ℕ} {x : ℕ} (h : f x = f (x - 1) + 1) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp at h
  · exact hx

theorem ind_cases {f : ℕ → ℕ} (hf : IsState f) (x : ℕ) :
    ind f x = 0 ∨ (ind f x = 1 ∧ f x = f (x - 1) + 1) := by
  have := hf.pred x; unfold ind; omega

theorem dominated_first {x y z : ℕ} (hxy : x ≤ y) (hyz : y < z) : Dominated x z y z x y := by
  intro f₁ f₂ f₃ h₁ h₂ h₃ h₂₁ h₃₂
  have l₃ := ind_le_one h₃ y
  rcases ind_cases h₁ x with ex | ⟨ix, ex⟩
  · exact ⟨f₂, f₂, f₃, h₂, h₂, h₃, h₂₁, le_rfl, h₃₂, le_rfl, by omega⟩
  rcases ind_cases h₂ z with ez | ⟨iz, ez⟩
  · exact ⟨f₁, f₁, f₃, h₁, h₁, h₃, le_rfl, le_rfl, h₃₂.trans h₂₁, le_rfl, by omega⟩
  have hx := pos_of_ind ex
  have e₁ : f₂ (x - 1) ≤ f₁ (x - 1) := h₂₁ _
  have m₁ : f₂ (x - 1) ≤ f₂ (z - 1) := h₂.mono (by omega)
  have hr : raise x f₂ ≤ f₁ := raise_le h₁ h₂₁ (by omega)
  have ir := ind_raise hx h₂
  by_cases hc : f₂ (x - 1) + 1 ≤ f₂ (z - 1)
  · refine ⟨raise x f₂, raise x f₂, f₃, isState_raise hx h₂, isState_raise hx h₂, h₃, hr, le_rfl,
      h₃₂.trans (le_raise _ _), le_rfl, ?_⟩
    have : ind (raise x f₂) z = 1 := by
      simp only [ind, raise, show ¬ z < x by omega, show ¬ z - 1 < x by omega, ite_false]; omega
    omega
  have m₂ : f₂ y ≤ f₂ (z - 1) := h₂.mono (by omega)
  have m₃ : f₂ (x - 1) ≤ f₂ (y - 1) := h₂.mono (by omega)
  have m₄ := h₂.pred y
  rcases ind_cases h₃ y with ey | ⟨iy, ey⟩
  · have hy : 0 < y := by omega
    refine ⟨raise x f₂, raise x f₂, raise y f₂, isState_raise hx h₂, isState_raise hx h₂,
      isState_raise hy h₂, hr, le_rfl, raise_le (isState_raise hx h₂) (le_raise _ _) ?_,
      h₃₂.trans (le_raise _ _), ?_⟩
    · simp only [raise, show ¬ y < x by omega, ite_false]; omega
    · have := ind_raise hy h₂; omega
  · have m₅ : f₃ (x - 1) ≤ f₃ (y - 1) := h₃.mono (by omega)
    have m₆ : f₃ y ≤ f₂ y := h₃₂ _
    have m₇ := h₂.pred x
    refine ⟨f₂, lower x f₂, f₃, h₂, isState_lower h₂, h₃, h₂₁, lower_le _ _,
      le_lower h₃ h₃₂ (by omega), le_rfl, ?_⟩
    have := ind_lower h₂ (x := x) (by omega)
    omega

theorem dominated_first' {x y z : ℕ} (hxy : x ≤ y) (hyz : y < z) : Dominated z x y x z y := by
  intro f₁ f₂ f₃ h₁ h₂ h₃ h₂₁ h₃₂
  rcases ind_cases h₁ z with ez | ⟨iz, ez⟩
  · exact ⟨f₂, f₂, f₃, h₂, h₂, h₃, h₂₁, le_rfl, h₃₂, le_rfl, by omega⟩
  rcases ind_cases h₂ x with ex | ⟨ix, ex⟩
  · exact ⟨f₁, f₁, f₃, h₁, h₁, h₃, le_rfl, le_rfl, h₃₂.trans h₂₁, le_rfl, by omega⟩
  have hz := pos_of_ind ez
  have e₁ : f₂ (z - 1) ≤ f₁ (z - 1) := h₂₁ _
  refine ⟨raise z f₂, raise z f₂, f₃, isState_raise hz h₂, isState_raise hz h₂, h₃,
    raise_le h₁ h₂₁ (by omega), le_rfl, h₃₂.trans (le_raise _ _), le_rfl, ?_⟩
  have := ind_raise hz h₂
  have : ind (raise z f₂) x = 1 := by
    simp only [ind, raise, show x < z by omega, show x - 1 < z by omega, ite_true]; omega
  omega

theorem dominated_second {x y z : ℕ} (hxy : x < y) (hyz : y ≤ z) : Dominated y x z y z x := by
  intro f₁ f₂ f₃ h₁ h₂ h₃ h₂₁ h₃₂
  have l₁ := ind_le_one h₁ y
  rcases ind_cases h₂ x with ex | ⟨ix, ex⟩
  · exact ⟨f₁, f₃, f₃, h₁, h₃, h₃, le_rfl, h₃₂.trans h₂₁, le_rfl, le_rfl, by omega⟩
  rcases ind_cases h₃ z with ez | ⟨iz, ez⟩
  · exact ⟨f₁, f₂, f₂, h₁, h₂, h₂, le_rfl, h₂₁, le_rfl, h₃₂, by omega⟩
  have hz := pos_of_ind ez
  have e₁ : f₃ (z - 1) ≤ f₂ (z - 1) := h₃₂ _
  have e₂ : f₃ z ≤ f₂ z := h₃₂ _
  have m₁ : f₂ x ≤ f₂ z := h₂.mono (by omega)
  have hr : f₃ ≤ lower z f₂ := le_lower h₃ h₃₂ (by omega)
  have ir := ind_lower h₂ (x := z) (by omega)
  by_cases hc : f₂ x + 1 ≤ f₂ z
  · refine ⟨f₁, lower z f₂, lower z f₂, h₁, isState_lower h₂, isState_lower h₂, le_rfl,
      (lower_le _ _).trans h₂₁, le_rfl, hr, ?_⟩
    have : ind (lower z f₂) x = 1 := by
      simp only [ind, lower, show x < z by omega, show x - 1 < z by omega, ite_true]; omega
    omega
  have m₂ : f₂ x ≤ f₂ y := h₂.mono (by omega)
  have m₃ : f₂ y ≤ f₂ z := h₂.mono hyz
  rcases ind_cases h₁ y with ey | ⟨iy, ey⟩
  · refine ⟨lower y f₂, lower z f₂, lower z f₂, isState_lower h₂, isState_lower h₂,
      isState_lower h₂, (lower_le _ _).trans h₂₁, le_lower (isState_lower h₂) (lower_le _ _) ?_,
      le_rfl, hr, ?_⟩
    · simp only [lower, show y - 1 < z by omega, ite_true]; omega
    · have := ind_lower h₂ (x := y) (by omega); omega
  · have m₄ : f₁ x ≤ f₁ (y - 1) := h₁.mono (by omega)
    have m₅ : f₁ y ≤ f₁ z := h₁.mono hyz
    have m₆ : f₂ x ≤ f₁ x := h₂₁ _
    have m₇ := h₂.pred z
    refine ⟨f₁, raise z f₂, f₂, h₁, isState_raise hz h₂, h₂, le_rfl,
      raise_le h₁ h₂₁ (by omega), le_raise _ _, h₃₂, ?_⟩
    have := ind_raise hz h₂
    omega

theorem dominated_second' {x y z : ℕ} (hxy : x < y) (hyz : y ≤ z) : Dominated y z x y x z := by
  intro f₁ f₂ f₃ h₁ h₂ h₃ h₂₁ h₃₂
  rcases ind_cases h₂ z with ez | ⟨iz, ez⟩
  · exact ⟨f₁, f₃, f₃, h₁, h₃, h₃, le_rfl, h₃₂.trans h₂₁, le_rfl, le_rfl, by omega⟩
  rcases ind_cases h₃ x with ex | ⟨ix, ex⟩
  · exact ⟨f₁, f₂, f₂, h₁, h₂, h₂, le_rfl, h₂₁, le_rfl, h₃₂, by omega⟩
  have hz := pos_of_ind ez
  have e₁ : f₃ (z - 1) ≤ f₂ (z - 1) := h₃₂ _
  refine ⟨f₁, raise z f₃, raise z f₃, h₁, isState_raise hz h₃, isState_raise hz h₃, le_rfl,
    (raise_le h₂ h₃₂ (by omega)).trans h₂₁, le_rfl, le_raise _ _, ?_⟩
  have := ind_raise hz h₃
  have : ind (raise z f₃) x = 1 := by
    simp only [ind, raise, show x < z by omega, show x - 1 < z by omega, ite_true]; omega
  omega

theorem Dominated.run {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} (H : Dominated a₁ a₂ a₃ b₁ b₂ b₃) (a b : List ℕ)
    {p q : ℕ → ℕ} {s : ℕ} (h : Run (a ++ [a₁, a₂, a₃] ++ b) p q s) :
    ∃ t, s ≤ t ∧ Run (a ++ [b₁, b₂, b₃] ++ b) p q t := by
  induction a generalizing p s with
  | nil =>
    obtain ⟨f₁, h₁, hp, _, ⟨f₂, h₂, h₂₁, _, ⟨f₃, h₃, h₃₂, t, ht, rfl⟩, rfl⟩, rfl⟩ := h
    obtain ⟨g₁, g₂, g₃, k₁, k₂, k₃, l₁, l₂, l₃, l₄, e⟩ := H f₁ f₂ f₃ h₁ h₂ h₃ h₂₁ h₃₂
    exact ⟨_, by omega, g₁, k₁, l₁.trans hp, _,
      ⟨g₂, k₂, l₂, _, ⟨g₃, k₃, l₃, t, ht.weaken_left l₄, rfl⟩, rfl⟩, rfl⟩
  | cons x a ih =>
    obtain ⟨f, hf, hfp, t, ht, rfl⟩ := h
    obtain ⟨t', htt, ht'⟩ := ih ht
    exact ⟨ind f x + t', by omega, f, hf, hfp, t', ht', rfl⟩

theorem Dominated.W_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} (H : Dominated a₁ a₂ a₃ b₁ b₂ b₃) (a b : List ℕ)
    {p q : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) :
    W (a ++ [a₁, a₂, a₃] ++ b) p q ≤ W (a ++ [b₁, b₂, b₃] ++ b) p q := by
  obtain ⟨t, h₁, h₂⟩ := H.run a b (run_W _ hq h)
  exact h₁.trans h₂.le_W

/-- Knuth-equivalent words have the same matrix entries. -/
theorem KEq.W_eq {v w : List ℕ} (h : KEq v w) {p q : ℕ → ℕ} (hq : IsState q) (hqp : q ≤ p) :
    W v p q = W w p q := by
  induction h with
  | rel _ _ h =>
    cases h with
    | first a b x y z hxy hyz =>
      exact le_antisymm ((dominated_first hxy hyz).W_le a b hq hqp)
        ((dominated_first' hxy hyz).W_le a b hq hqp)
    | second a b x y z hxy hyz =>
      exact le_antisymm ((dominated_second hxy hyz).W_le a b hq hqp)
        ((dominated_second' hxy hyz).W_le a b hq hqp)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Every word is Knuth equivalent to the column reading word of a tableau

A column is a strictly decreasing list (read from bottom to top).  A tableau is the list of its
columns, from left to right.  Semistandardness of two consecutive columns `C`, `D` says that, for
every `t`, at least as many entries of `C` as of `D` are at most `t`. -/

/-- The number of entries of the column `C` that are at most `t`. -/
def cnt (C : List ℕ) (t : ℕ) : ℕ := C.countP (· ≤ t)

/-- A strictly decreasing list. -/
abbrev IsColumn (C : List ℕ) : Prop := C.Pairwise (· > ·)

/-- A semistandard tableau, given by its columns (trailing empty columns are allowed). -/
def IsTableau (Cs : List (List ℕ)) : Prop :=
  (∀ C ∈ Cs, IsColumn C) ∧ Cs.Pairwise fun C D => cnt D ≤ cnt C

theorem cnt_cons (x : ℕ) (C : List ℕ) (t : ℕ) :
    cnt (x :: C) t = cnt C t + if x ≤ t then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem cnt_append (A B : List ℕ) (t : ℕ) : cnt (A ++ B) t = cnt A t + cnt B t := by
  simp [cnt]

theorem cnt_mono (C : List ℕ) : Monotone (cnt C) := by
  intro s t h
  exact List.countP_mono_left fun x _ hx => by
    simp only [decide_eq_true_eq] at *; omega

theorem cnt_eq_of_gap {C : List ℕ} {s t : ℕ} (hst : s ≤ t) (h : ∀ c ∈ C, c ≤ t → c ≤ s) :
    cnt C t = cnt C s := by
  refine le_antisymm (List.countP_mono_left fun x hx hxt => ?_) (cnt_mono C hst)
  simp only [decide_eq_true_eq] at *
  exact h x hx hxt

theorem cnt_lt_of_mem {C : List ℕ} {x s t : ℕ} (hx : x ∈ C) (hs : s < x) (ht : x ≤ t) :
    cnt C s + 1 ≤ cnt C t := by
  induction C with
  | nil => simp at hx
  | cons c C ih =>
    rw [cnt_cons, cnt_cons]
    have := cnt_mono C (show s ≤ t by omega)
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [show ¬ x ≤ s by omega, ht, ite_true, ite_false]; omega
    · have := ih hx; split_ifs <;> omega

/-- The column `D` contains `x` and dominates `C`, which has no entry in `[x, t]`. -/
theorem cnt_add_one_le {C D : List ℕ} {x t : ℕ} (hx : x ∈ D) (hCD : cnt C ≤ cnt D) (ht : x ≤ t)
    (h : ∀ c ∈ C, c ≤ t → c < x) : cnt C t + 1 ≤ cnt D t := by
  cases x with
  | zero =>
    have h₁ : cnt C t = 0 := List.countP_eq_zero.2 fun c hc hct =>
      absurd (h c hc (by simpa using hct)) (by omega)
    have h₂ : 0 < cnt D t := List.countP_pos_iff.2 ⟨0, hx, by simp⟩
    omega
  | succ x =>
    have h₁ : cnt C t = cnt C x := cnt_eq_of_gap (by omega) fun c hc hct => by
      have := h c hc hct; omega
    have h₂ : cnt C x ≤ cnt D x := hCD x
    have := cnt_lt_of_mem hx (show x < x + 1 by omega) ht
    omega

/-- The two ways a letter meets a column: it extends the column or bumps an entry. -/
theorem column_cases {C : List ℕ} (hC : IsColumn C) (x : ℕ) :
    (∀ c ∈ C, c < x) ∨ ∃ A y B, C = A ++ y :: B ∧ x ≤ y ∧ ∀ b ∈ B, b < x := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have hC' := List.pairwise_cons.1 hC
    rcases ih hC'.2 with h | ⟨A, y, B, rfl, hy, hB⟩
    · by_cases hc : c < x
      · exact .inl (by simpa [hc] using h)
      · exact .inr ⟨[], c, C, rfl, by omega, h⟩
    · exact .inr ⟨c :: A, y, B, rfl, hy, hB⟩

theorem kEq_pass_large {x y : ℕ} (hxy : x ≤ y) :
    ∀ A : List ℕ, IsColumn (A ++ [y]) → KEq (x :: (A ++ [y])) (A ++ [x, y])
  | [], _ => .refl _
  | [a], h => by
    have : y < a := by simpa using h
    exact .rel _ _ (by simpa using Knuth.first [] [] x y a hxy this)
  | a :: c :: A, h => by
    have h' := List.pairwise_cons.1 h
    have hca : c < a := h'.1 c (by simp)
    have hyc : y < c := (List.pairwise_cons.1 h'.2).1 y (by simp)
    have h₁ : KEq (x :: a :: c :: (A ++ [y])) (a :: x :: c :: (A ++ [y])) :=
      .rel _ _ (by simpa using Knuth.first [] (A ++ [y]) x c a (by omega) hca)
    exact .trans _ _ _ h₁ (KEq.append_left (kEq_pass_large hxy (c :: A) h'.2) [a])

theorem kEq_pass_small {y : ℕ} :
    ∀ (B : List ℕ) (x : ℕ), x ≤ y → IsColumn (x :: B) → KEq (x :: y :: B) (x :: (B ++ [y]))
  | [], _, _, _ => .refl _
  | b :: B, x, hxy, h => by
    have h' := List.pairwise_cons.1 h
    have hb : b < x := h'.1 b (by simp)
    have h₁ : KEq (x :: y :: b :: B) (x :: b :: y :: B) :=
      .symm _ _ (.rel _ _ (by simpa using Knuth.second [] B b x y hb hxy))
    exact .trans _ _ _ h₁ (KEq.append_left (kEq_pass_small B b (by omega) h'.2) [x])

/-- Bumping `y` out of a column by `x`. -/
theorem kEq_bump {x y : ℕ} {A B : List ℕ} (hC : IsColumn (A ++ y :: B)) (hxy : x ≤ y)
    (hB : ∀ b ∈ B, b < x) : KEq (x :: (A ++ y :: B)) (A ++ x :: B ++ [y]) := by
  obtain ⟨hA, hyB, hAB⟩ := List.pairwise_append.1 hC
  have h₁ : IsColumn (A ++ [y]) := List.pairwise_append.2
    ⟨hA, by simp, fun a ha b hb => hAB a ha b (by simp at hb; simp [hb])⟩
  have h₂ : IsColumn (x :: B) := List.pairwise_cons.2 ⟨hB, (List.pairwise_cons.1 hyB).2⟩
  have k₁ := KEq.append_right (kEq_pass_large hxy A h₁) B
  have k₂ := KEq.append_left (kEq_pass_small B x hxy h₂) A
  simp only [List.append_assoc, List.cons_append, List.nil_append] at *
  exact .trans _ _ _ k₁ k₂

/-- Column insertion of a letter into a tableau. -/
theorem exists_insert (Cs : List (List ℕ)) (hCs : IsTableau Cs) (x : ℕ) :
    ∃ Ds, IsTableau Ds ∧ KEq (x :: Cs.flatten) Ds.flatten ∧
      ∀ D, x ∈ D → (∀ C ∈ Cs, cnt C ≤ cnt D) → ∀ C ∈ Ds, cnt C ≤ cnt D := by
  induction Cs generalizing x with
  | nil =>
    refine ⟨[[x]], ⟨by simp, by simp⟩, .refl _, fun D hx _ C hC t => ?_⟩
    obtain rfl : C = [x] := by simpa using hC
    by_cases ht : x ≤ t
    · have : 0 < cnt D t := List.countP_pos_iff.2 ⟨x, hx, by simpa using ht⟩
      simpa [cnt, ht] using this
    · simp [cnt, ht]
  | cons C Cs ih =>
    have hcol := hCs.1 C (by simp)
    have hpw := List.pairwise_cons.1 hCs.2
    have htail : IsTableau Cs := ⟨fun D hD => hCs.1 D (by simp [hD]), hpw.2⟩
    rcases column_cases hcol x with h | ⟨A, y, B, rfl, hxy, hB⟩
    · refine ⟨(x :: C) :: Cs, ⟨?_, ?_⟩, .refl _, fun D hx hD E hE => ?_⟩
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · exact List.pairwise_cons.2 ⟨h, hcol⟩
        · exact htail.1 D hD
      · refine List.pairwise_cons.2 ⟨fun D hD t => (hpw.1 D hD t).trans ?_, hpw.2⟩
        rw [cnt_cons]; exact Nat.le_add_right _ _
      · rcases List.mem_cons.1 hE with rfl | hE
        · intro t
          rw [cnt_cons]
          split_ifs with ht
          · exact cnt_add_one_le hx (hD C (by simp)) ht fun c hc _ => h c hc
          · exact hD C (by simp) t
        · exact hD E (by simp [hE])
    · obtain ⟨Ds, hDs, hk, hdom⟩ := ih htail y
      obtain ⟨hA, hyB, hAB⟩ := List.pairwise_append.1 hcol
      have hAy : ∀ a ∈ A, y < a := fun a ha => hAB a ha y (by simp)
      -- the new column gains one on `[x, y)`
      have hcnt : ∀ t, cnt (A ++ x :: B) t = cnt (A ++ y :: B) t +
          if x ≤ t ∧ t < y then 1 else 0 := by
        intro t
        simp only [cnt_append, cnt_cons]
        split_ifs <;> omega
      have hge : cnt (A ++ y :: B) ≤ cnt (A ++ x :: B) := fun t => by
        rw [hcnt t]; exact Nat.le_add_right _ _
      have hnew : ∀ E ∈ Ds, cnt E ≤ cnt (A ++ x :: B) := fun E hE =>
        (hdom (A ++ y :: B) (by simp) hpw.1 E hE).trans hge
      refine ⟨(A ++ x :: B) :: Ds, ⟨?_, List.pairwise_cons.2 ⟨hnew, hDs.2⟩⟩, ?_, ?_⟩
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · refine List.pairwise_append.2 ⟨hA, List.pairwise_cons.2
            ⟨hB, (List.pairwise_cons.1 hyB).2⟩, fun a ha b hb => ?_⟩
          have := hAy a ha
          rcases List.mem_cons.1 hb with rfl | hb
          · show b < a; omega
          · have := hB b hb; show b < a; omega
        · exact hDs.1 D hD
      · have k₁ := KEq.append_right (kEq_bump hcol hxy hB) Cs.flatten
        have k₂ := KEq.append_left hk (A ++ x :: B)
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.flatten_cons] at *
        exact .trans _ _ _ k₁ k₂
      · intro D hx hD E hE
        have h₁ : cnt (A ++ x :: B) ≤ cnt D := by
          intro t
          rw [hcnt t]
          split_ifs with ht
          · refine cnt_add_one_le hx (hD _ (by simp)) ht.1 fun c hc hct => ?_
            rcases List.mem_append.1 hc with hc | hc
            · have := hAy c hc; omega
            · rcases List.mem_cons.1 hc with rfl | hc
              · omega
              · exact hB c hc
          · exact hD _ (by simp) t
        rcases List.mem_cons.1 hE with rfl | hE
        · exact h₁
        · exact (hnew E hE).trans h₁

theorem exists_tableau (w : List ℕ) : ∃ Cs, IsTableau Cs ∧ KEq w Cs.flatten := by
  induction w with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, .refl _⟩
  | cons x w ih =>
    obtain ⟨Cs, hCs, h⟩ := ih
    obtain ⟨Ds, hDs, h', _⟩ := exists_insert Cs hCs x
    exact ⟨Ds, hDs, .trans _ _ _ (KEq.append_left h [x]) h'⟩

/-! ## The tableau is determined by suitable matrix entries -/

/-- The state `{1, …, d}`. -/
def top (d t : ℕ) : ℕ := min t d

/-- The state `{j - d + 1, …, j}`. -/
def bot (d j t : ℕ) : ℕ := d - (j - t)

theorem isState_bot {d j : ℕ} (h : d ≤ j) : IsState (bot d j) :=
  ⟨by simp [bot, h], fun x => by unfold bot; omega⟩

theorem isState_top (d : ℕ) : IsState (top d) :=
  ⟨by simp [top], fun x => by unfold top; omega⟩

theorem bot_le_top {d j : ℕ} (h : d ≤ j) : bot d j ≤ top d := by
  intro t; show bot d j t ≤ top d t; unfold bot top; omega

theorem isState_cnt {C : List ℕ} (hC : IsColumn C) (hpos : ∀ c ∈ C, 0 < c) : IsState (cnt C) := by
  induction C with
  | nil => exact ⟨rfl, fun x => by simp [cnt]⟩
  | cons c C ih =>
    have hC' := List.pairwise_cons.1 hC
    have hc : 0 < c := hpos c (by simp)
    have h := ih hC'.2 fun c hc => hpos c (by simp [hc])
    refine ⟨by rw [cnt_cons, h.1]; simp; omega, fun x => ?_⟩
    have := h.2 x
    rw [cnt_cons, cnt_cons]
    rcases lt_trichotomy (x + 1) c with hx | hx | hx
    · simp only [show ¬ c ≤ x + 1 by omega, show ¬ c ≤ x by omega, ite_false]; omega
    · have : cnt C (x + 1) = cnt C x := cnt_eq_of_gap (by omega) fun b hb _ => by
        have : b < c := hC'.1 b hb
        omega
      split_ifs <;> omega
    · simp only [show c ≤ x + 1 by omega, show c ≤ x by omega, ite_true]; omega

theorem column_run_le {C : List ℕ} (hC : IsColumn C) {p q : ℕ → ℕ} {s N : ℕ} (hp : IsState p)
    (h : Run C p q s) (hN : ∀ c ∈ C, c ≤ N) : s ≤ p N := by
  induction C generalizing p s N with
  | nil => simp [h.2]
  | cons x C ih =>
    obtain ⟨f, hf, hfp, t, ht, rfl⟩ := h
    have hC' := List.pairwise_cons.1 hC
    have h₁ := ih hC'.2 hf ht (N := x - 1) fun c hc => by
      have : c < x := hC'.1 c hc
      omega
    have h₂ := hp.mono (hN x (by simp))
    have h₃ : f x ≤ p x := hfp x
    have := hf.pred x
    unfold ind; omega

theorem column_run_le_cnt {C : List ℕ} {p q : ℕ → ℕ} {s d j : ℕ} (h : Run C p q s)
    (hp : p ≤ top d) (hq : bot d j ≤ q) : s ≤ cnt C j := by
  induction C generalizing p s with
  | nil => simp [h.2]
  | cons x C ih =>
    obtain ⟨f, hf, hfp, t, ht, rfl⟩ := h
    have h₁ := ih ht (hfp.trans hp)
    have h₂ := ind_le_one hf x
    rw [cnt_cons]
    split_ifs with hx
    · omega
    · have h₃ : f x ≤ top d x := (hfp.trans hp) x
      have h₄ : bot d j (x - 1) ≤ f (x - 1) := (hq.trans ht.le) (x - 1)
      unfold top at h₃; unfold bot at h₄; unfold ind; omega

/-- The number of cells of the first `d` rows with entry at most `j`. -/
def rowCount (Cs : List (List ℕ)) (d j : ℕ) : ℕ := (Cs.map fun C => min d (cnt C j)).sum

theorem tableau_run_le {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsColumn C) {p : ℕ → ℕ} {s d j : ℕ}
    (hs : IsState p) (h : Run Cs.flatten p (bot d j) s) (hp : p ≤ top d) :
    s ≤ rowCount Cs d j := by
  induction Cs generalizing p s with
  | nil => simp [(show Run [] p (bot d j) s from h).2]
  | cons C Cs ih =>
    rw [List.flatten_cons] at h
    obtain ⟨r, hr, s₁, s₂, h₁, h₂, rfl⟩ := h.split hs
    have k₁ := ih (fun D hD => hCs D (by simp [hD])) hr h₂ (h₁.le.trans hp)
    have k₂ := column_run_le_cnt h₁ hp h₂.le
    have k₃ : s₁ ≤ d := by
      have := column_run_le (hCs C (by simp)) hs h₁ (N := C.sum) fun c hc => List.le_sum_of_mem hc
      have h₃ : p C.sum ≤ top d C.sum := hp _
      unfold top at h₃; omega
    simp only [rowCount, List.map_cons, List.sum_cons] at *
    omega

/-- The state used on a column: its first `d` entries that are at most `j`, completed by the
largest other numbers up to `j`. -/
def colState (d j : ℕ) (C : List ℕ) (t : ℕ) : ℕ := max (min d (cnt C t)) (d - (j - t))

theorem isState_colState {d j : ℕ} (h : d ≤ j) {C : List ℕ} (hC : IsState (cnt C)) :
    IsState (colState d j C) := by
  refine ⟨by simp [colState, hC.1, h], fun x => ?_⟩
  have := hC.2 x; unfold colState; omega

theorem min_le_diag {d j : ℕ} {f : ℕ → ℕ} {E : List ℕ} (hE : IsColumn E)
    (h : ∀ x ∈ E, x ≤ j → cnt E x ≤ d → ind f x = 1) : min d (cnt E j) ≤ diag E f := by
  induction E with
  | nil => simp [cnt]
  | cons x E ih =>
    have hE' := List.pairwise_cons.1 hE
    have k := ih hE'.2 fun y hy hyj hyd => h y (by simp [hy]) hyj (by
      have : y < x := hE'.1 y hy
      rw [cnt_cons]; simp only [show ¬ x ≤ y by omega, ite_false]; omega)
    have hd : diag (x :: E) f = ind f x + diag E f := by simp [diag]
    rw [cnt_cons, hd]
    split_ifs with hx
    · have hc : cnt E j = cnt E x := cnt_eq_of_gap hx fun y hy _ => by
        have : y < x := hE'.1 y hy
        omega
      by_cases hle : cnt E x + 1 ≤ d
      · have := h x (by simp) hx (by rw [cnt_cons]; simpa using hle)
        omega
      · omega
    · omega

theorem tableau_run_ge {Cs : List (List ℕ)} (hCs : IsTableau Cs) (hpos : ∀ C ∈ Cs, ∀ c ∈ C, 0 < c)
    {p : ℕ → ℕ} {d j : ℕ} (hd : d ≤ j) (hp : bot d j ≤ p) (hle : ∀ C ∈ Cs, colState d j C ≤ p) :
    ∃ s, rowCount Cs d j ≤ s ∧ Run Cs.flatten p (bot d j) s := by
  induction Cs generalizing p with
  | nil => exact ⟨0, by simp [rowCount], hp, rfl⟩
  | cons C Cs ih =>
    have hpw := List.pairwise_cons.1 hCs.2
    have hcol := hCs.1 C (by simp)
    have hst := isState_cnt hcol (hpos C (by simp))
    obtain ⟨s, hs, hrun⟩ := ih ⟨fun D hD => hCs.1 D (by simp [hD]), hpw.2⟩
      (fun D hD => hpos D (by simp [hD])) (p := colState d j C)
      (fun t => le_max_right _ _) (fun D hD t => by
        have : cnt D t ≤ cnt C t := hpw.1 D hD t
        show colState d j D t ≤ colState d j C t
        unfold colState; omega)
    have h₁ := (run_const C (isState_colState hd hst)).weaken_left (hle C (by simp))
    refine ⟨_, ?_, by rw [List.flatten_cons]; exact h₁.append hrun⟩
    have : min d (cnt C j) ≤ diag C (colState d j C) := min_le_diag hcol fun x hx hxj hxd => by
      have h₂ := cnt_lt_of_mem hx (show x - 1 < x by have := hpos C (by simp) x hx; omega) le_rfl
      have h₃ := hst.pred x
      unfold ind colState; omega
    simp only [rowCount, List.map_cons, List.sum_cons] at *
    omega

theorem W_tableau {Cs : List (List ℕ)} (hCs : IsTableau Cs) (hpos : ∀ C ∈ Cs, ∀ c ∈ C, 0 < c)
    {d j : ℕ} (hd : d ≤ j) : W Cs.flatten (top d) (bot d j) = rowCount Cs d j := by
  refine le_antisymm (W_le (isState_bot hd) (bot_le_top hd) fun s hs =>
    tableau_run_le hCs.1 (isState_top d) hs le_rfl) ?_
  obtain ⟨s, h₁, h₂⟩ := tableau_run_ge hCs hpos hd (bot_le_top hd) fun C hC t => by
    have := (isState_cnt (hCs.1 C hC) (hpos C hC)).le_self t
    show colState d j C t ≤ top d t
    unfold colState top; omega
  exact h₁.trans h₂.le_W

theorem rowCount_of_le {Cs : List (List ℕ)} (hCs : IsTableau Cs)
    (hpos : ∀ C ∈ Cs, ∀ c ∈ C, 0 < c) {d j : ℕ} (hd : j ≤ d) :
    rowCount Cs d j = rowCount Cs j j := by
  unfold rowCount
  congr 1
  refine List.map_congr_left fun C hC => ?_
  have := (isState_cnt (hCs.1 C hC) (hpos C hC)).le_self j
  omega

theorem column_ext {C D : List ℕ} (hC : IsColumn C) (hD : IsColumn D) (hCp : ∀ c ∈ C, 0 < c)
    (hDp : ∀ c ∈ D, 0 < c) (h : ∀ t, cnt C t = cnt D t) : C = D := by
  have key : ∀ {C D : List ℕ}, (∀ c ∈ C, 0 < c) → (∀ t, cnt C t = cnt D t) →
      ∀ x ∈ C, x ∈ D := by
    intro C D hCp h x hx
    by_contra hxD
    have h₁ := cnt_lt_of_mem hx (show x - 1 < x by have := hCp x hx; omega) le_rfl
    have h₂ : cnt D x = cnt D (x - 1) := cnt_eq_of_gap (by omega) fun c hc hcx => by
      have : c ≠ x := fun e => hxD (e ▸ hc)
      omega
    have := h x; have := h (x - 1); omega
  have hp : C.Perm D := (List.perm_ext_iff_of_nodup (hC.imp fun h => ne_of_gt h)
    (hD.imp fun h => ne_of_gt h)).2 fun x => ⟨key hCp h x, key hDp (fun t => (h t).symm) x⟩
  exact hp.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd h₁ (not_lt.2 (le_of_lt h₂))) hC hD

theorem flatten_eq_nil_of_rowCount {Cs : List (List ℕ)} (h : ∀ d j, rowCount Cs d j = 0) :
    Cs.flatten = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨C, hC, hx⟩ := List.mem_flatten.1 hx
  have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun C => min 1 (cnt C x)) hC)
  have h₂ : 0 < cnt C x := List.countP_pos_iff.2 ⟨x, hx, by simp⟩
  have h₃ : (Cs.map fun C => min 1 (cnt C x)).sum = 0 := h 1 x
  omega

theorem rowCount_mono (Cs : List (List ℕ)) {d e : ℕ} (h : d ≤ e) (j : ℕ) :
    rowCount Cs d j ≤ rowCount Cs e j := by
  induction Cs with
  | nil => simp [rowCount]
  | cons C Cs ih => simp only [rowCount, List.map_cons, List.sum_cons] at *; omega

theorem head_cnt_le {C D : List ℕ} {Cs Ds : List (List ℕ)} (hCs : ∀ E ∈ Cs, cnt E ≤ cnt C)
    (h : ∀ d j, rowCount (C :: Cs) d j = rowCount (D :: Ds) d j) (j : ℕ) : cnt D j ≤ cnt C j := by
  by_contra hlt
  have h₁ := h (cnt C j) j
  have h₂ := h (cnt D j) j
  have h₃ := rowCount_mono Ds (show cnt C j ≤ cnt D j by omega) j
  have h₄ : rowCount Cs (cnt C j) j = rowCount Cs (cnt D j) j := by
    unfold rowCount
    congr 1
    refine List.map_congr_left fun E hE => ?_
    have : cnt E j ≤ cnt C j := hCs E hE j
    omega
  simp only [rowCount, List.map_cons, List.sum_cons] at *
  omega

theorem tableau_unique {Cs Ds : List (List ℕ)} (hCs : IsTableau Cs) (hDs : IsTableau Ds)
    (hCp : ∀ C ∈ Cs, ∀ c ∈ C, 0 < c) (hDp : ∀ C ∈ Ds, ∀ c ∈ C, 0 < c)
    (h : ∀ d j, rowCount Cs d j = rowCount Ds d j) : Cs.flatten = Ds.flatten := by
  induction Cs generalizing Ds with
  | nil => exact (flatten_eq_nil_of_rowCount fun d j => (h d j).symm).symm
  | cons C Cs ih =>
    cases Ds with
    | nil => exact flatten_eq_nil_of_rowCount h
    | cons D Ds =>
      have hC := List.pairwise_cons.1 hCs.2
      have hD := List.pairwise_cons.1 hDs.2
      obtain rfl : C = D := column_ext (hCs.1 C (by simp)) (hDs.1 D (by simp))
        (hCp C (by simp)) (hDp D (by simp)) fun t =>
          le_antisymm (head_cnt_le hD.1 (fun d j => (h d j).symm) t) (head_cnt_le hC.1 h t)
      rw [List.flatten_cons, List.flatten_cons]
      congr 1
      refine ih ⟨fun E hE => hCs.1 E (by simp [hE]), hC.2⟩
        ⟨fun E hE => hDs.1 E (by simp [hE]), hD.2⟩ (fun E hE => hCp E (by simp [hE]))
        (fun E hE => hDp E (by simp [hE])) fun d j => ?_
      have := h d j
      simp only [rowCount, List.map_cons, List.sum_cons] at *
      omega

/-- Faithfulness: words on the positive integers with the same matrix entries are Knuth
equivalent. -/
theorem kEq_of_W_eq {v w : List ℕ} (hv : ∀ a ∈ v, 0 < a) (hw : ∀ a ∈ w, 0 < a)
    (h : ∀ p q, IsState p → IsState q → q ≤ p → W v p q = W w p q) : KEq v w := by
  obtain ⟨Cs, hCs, kC⟩ := exists_tableau v
  obtain ⟨Ds, hDs, kD⟩ := exists_tableau w
  have hCp : ∀ C ∈ Cs, ∀ c ∈ C, 0 < c := fun C hC c hc =>
    hv c (kC.perm.mem_iff.2 (List.mem_flatten.2 ⟨C, hC, hc⟩))
  have hDp : ∀ C ∈ Ds, ∀ c ∈ C, 0 < c := fun C hC c hc =>
    hw c (kD.perm.mem_iff.2 (List.mem_flatten.2 ⟨C, hC, hc⟩))
  have key : ∀ d j, d ≤ j → rowCount Cs d j = rowCount Ds d j := by
    intro d j hd
    have hq := isState_bot hd
    have hqp := bot_le_top hd
    rw [← W_tableau hCs hCp hd, ← W_tableau hDs hDp hd, ← kC.W_eq hq hqp, ← kD.W_eq hq hqp]
    exact h _ _ (isState_top d) hq hqp
  have e : Cs.flatten = Ds.flatten := tableau_unique hCs hDs hCp hDp fun d j => by
    rcases le_total d j with hd | hd
    · exact key d j hd
    · rw [rowCount_of_le hCs hCp hd, rowCount_of_le hDs hDp hd]; exact key j j le_rfl
  exact .trans _ _ _ kC (e ▸ .symm _ _ kD)

/-! ## Powers have affine matrix entries, with a uniform cutoff -/

/-- The largest diagonal entry in the interval from `p` down to `q`. -/
noncomputable def lam (u : List ℕ) (p q : ℕ → ℕ) : ℕ :=
  sSup {n | ∃ f, IsState f ∧ q ≤ f ∧ f ≤ p ∧ n = diag u f}

theorem diag_le_length (u : List ℕ) {f : ℕ → ℕ} (hf : IsState f) : diag u f ≤ u.length :=
  (run_const u hf).le_length

theorem bddAbove_diag (u : List ℕ) (p q : ℕ → ℕ) :
    BddAbove {n | ∃ f, IsState f ∧ q ≤ f ∧ f ≤ p ∧ n = diag u f} :=
  ⟨u.length, by rintro _ ⟨f, hf, _, _, rfl⟩; exact diag_le_length u hf⟩

theorem diag_le_lam (u : List ℕ) {p q f : ℕ → ℕ} (hf : IsState f) (h₁ : q ≤ f) (h₂ : f ≤ p) :
    diag u f ≤ lam u p q := le_csSup (bddAbove_diag u p q) ⟨f, hf, h₁, h₂, rfl⟩

theorem exists_diag_eq_lam (u : List ℕ) {p q : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) :
    ∃ f, IsState f ∧ q ≤ f ∧ f ≤ p ∧ diag u f = lam u p q := by
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := Nat.sSup_mem
    (show Set.Nonempty {n | ∃ f, IsState f ∧ q ≤ f ∧ f ≤ p ∧ n = diag u f} from
      ⟨_, q, hq, le_rfl, h, rfl⟩) (bddAbove_diag u p q)
  exact ⟨f, h₁, h₂, h₃, h₄.symm⟩

theorem lam_mono (u : List ℕ) {p q p' q' : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) (hp : p ≤ p')
    (hq' : q' ≤ q) : lam u p q ≤ lam u p' q' := by
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_diag_eq_lam u hq h
  exact h₄ ▸ diag_le_lam u h₁ (hq'.trans h₂) (h₃.trans hp)

/-- A subinterval containing a maximizing state has the same rate. -/
theorem lam_eq (u : List ℕ) {p q p' q' H : ℕ → ℕ} (hH : IsState H) (hq' : IsState q')
    (hd : diag u H = lam u p q) (h₁ : q' ≤ H) (h₂ : H ≤ p') (h₃ : p' ≤ p) (h₄ : q ≤ q') :
    lam u p' q' = lam u p q :=
  le_antisymm (lam_mono u hq' (h₁.trans h₂) h₃ h₄) (hd ▸ diag_le_lam u hH h₁ h₂)

/-- The clipped potential of a state. -/
def phi (m : ℕ) (f : ℕ → ℕ) : ℕ := ∑ t ∈ Finset.range (m + 1), f t

theorem phi_mono (m : ℕ) {f g : ℕ → ℕ} (h : f ≤ g) : phi m f ≤ phi m g :=
  Finset.sum_le_sum fun t _ => h t

theorem eq_of_phi_le {m : ℕ} {f g : ℕ → ℕ} (h : f ≤ g) (hphi : phi m g ≤ phi m f) :
    ∀ x ≤ m, g x = f x := by
  have := (Finset.sum_eq_sum_iff_of_le fun t _ => h t).1 (le_antisymm (phi_mono m h) hphi)
  exact fun x hx => (this x (by simp; omega)).symm

theorem phi_le (m : ℕ) {f : ℕ → ℕ} (hf : IsState f) : phi m f ≤ m * (m + 1) / 2 := by
  have h : phi m f ≤ ∑ t ∈ Finset.range (m + 1), t := Finset.sum_le_sum fun t _ => hf.le_self t
  rwa [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm] at h

theorem diag_power (u : List ℕ) (k : ℕ) (f : ℕ → ℕ) : diag (power u k) f = k * diag u f := by
  induction k with
  | zero => simp [power_zero, diag]
  | succ k ih =>
    rw [power_succ, Nat.succ_mul, ← ih, Nat.add_comm]
    simp [diag]

/-- Deleting the blocks on which the low part of the state does not change. -/
theorem compress {u : List ℕ} {m L : ℕ} (hu : ∀ a ∈ u, a ≤ m) {q : ℕ → ℕ} (k : ℕ) :
    ∀ (p : ℕ → ℕ) (s : ℕ), IsState p →
      (∀ f, IsState f → q ≤ f → f ≤ p → diag u f ≤ L) → Run (power u k) p q s →
      ∃ l t, l + phi m q ≤ phi m p ∧ Run (power u l) p q t ∧ s + l * L ≤ t + k * L := by
  induction k with
  | zero =>
    intro p s _ _ h
    exact ⟨0, s, by simpa using phi_mono m h.le, h, le_rfl⟩
  | succ k ih =>
    intro p s hp hL h
    rw [power_succ] at h
    obtain ⟨r, hr, s₁, s₂, h₁, h₂, rfl⟩ := h.split hp
    obtain ⟨l, t, hl, ht, e⟩ := ih r s₂ hr (fun f hf h₃ h₄ => hL f hf h₃ (h₄.trans h₁.le)) h₂
    rcases (phi_mono m h₁.le).eq_or_lt with hphi | hphi
    · have hs := h₁.eq_diag hu (eq_of_phi_le h₁.le hphi.ge)
      have := hL r hr h₂.le h₁.le
      refine ⟨l, t, by omega, ht.weaken_left h₁.le, ?_⟩
      rw [Nat.succ_mul]; omega
    · refine ⟨l + 1, s₁ + t, by omega, by rw [power_succ]; exact h₁.append ht, ?_⟩
      rw [Nat.succ_mul, Nat.succ_mul]; omega

/-- The entries of powers are affine in the exponent beyond the cutoff `K`: for arbitrary `k` and
every `l ≥ K`, the increment from `k` to `l` is at least `(l - k)` times the rate. -/
theorem W_power_affine {u : List ℕ} {m K : ℕ} (hu : ∀ a ∈ u, a ≤ m)
    (hK : ∀ f, IsState f → phi m f ≤ K) {p q : ℕ → ℕ} (hp : IsState p) (hq : IsState q)
    (h : q ≤ p) (k : ℕ) {l : ℕ} (hl : K ≤ l) :
    W (power u k) p q + l * lam u p q ≤ W (power u l) p q + k * lam u p q := by
  obtain ⟨H, hH, h₁, h₂, hd⟩ := exists_diag_eq_lam u hq h
  obtain ⟨a, b, ha, hb, hab⟩ := (run_W (power u k) hq h).lattice (run_const (power u k) hH)
  rw [sup_eq_left.2 h₂, sup_eq_right.2 h₁] at ha
  rw [inf_eq_right.2 h₂, inf_eq_left.2 h₁] at hb
  rw [diag_power, hd] at hab
  obtain ⟨l₁, t₁, e₁, r₁, f₁⟩ := compress hu k p a hp
    (fun f hf h₃ h₄ => diag_le_lam u hf (h₁.trans h₃) h₄) ha
  obtain ⟨l₂, t₂, e₂, r₂, f₂⟩ := compress hu k H b hH
    (fun f hf h₃ h₄ => diag_le_lam u hf h₃ (h₄.trans h₂)) hb
  have hle : l₁ + l₂ ≤ l := by have := hK p hp; omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hrun := ((r₁.append (run_const (power u c) hH)).append r₂).le_W
  rw [← power_add, ← power_add, diag_power, hd, show l₁ + c + l₂ = l₁ + l₂ + c by omega] at hrun
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem mul_lam_le_W (u : List ℕ) {p q : ℕ → ℕ} (hq : IsState q) (h : q ≤ p) (k : ℕ) :
    k * lam u p q ≤ W (power u k) p q := by
  obtain ⟨H, hH, h₁, h₂, hd⟩ := exists_diag_eq_lam u hq h
  rw [← hd, ← diag_power]
  exact (((run_const _ hH).weaken_left h₂).weaken_right h₁).le_W

/-! ## Leading tropical equalities suffice for commutation -/

section Commutation

variable {u v : List ℕ} {m n K N : ℕ}

/-- The entries of a large power on an interval of smaller rate. -/
theorem W_power_small (hu : ∀ a ∈ u, a ≤ m) (hK : ∀ f, IsState f → phi m f ≤ K)
    {p q : ℕ → ℕ} (hp : IsState p) (hq : IsState q) (h : q ≤ p) {L : ℕ} (hL : lam u p q < L)
    (N : ℕ) : W (power u N) p q + N ≤ K * u.length + N * L := by
  have h₁ := W_power_affine hu hK hp hq h N le_rfl
  have h₂ := W_le_length (power u K) hq h
  rw [length_power] at h₂
  have h₃ := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hL)
  rw [Nat.mul_succ] at h₃
  omega

variable (hu : ∀ a ∈ u, a ≤ m) (hK : ∀ f, IsState f → phi m f ≤ K) (hv : ∀ a ∈ v, a ≤ n)
  (hN : K * u.length + v.length < N)
  (hc : ∀ p q, IsState p → IsState q → q ≤ p →
    W (power u N ++ v) p q = W (v ++ power u N) p q)

include hu hK hv hN hc

/-- The inequality that the leading equality gives at the first maximizing state `H`. -/
theorem lead_left {p q H P : ℕ → ℕ} (hH : IsState H) (hqH : q ≤ H) (hd : diag u H = lam u p q)
    (hmax : ∀ f, IsState f → q ≤ f → f ≤ p → diag u f = lam u p q → phi n f ≤ phi n H)
    (hP : IsState P) (hHP : H ≤ P) (hPp : P ≤ p) :
    W v P H + N * lam u p q ≤ W (power u N) P H + W v H H := by
  have h₁ := W_append_ge v (power u N) hH hH le_rfl hHP
  rw [← hc P H hP hH hHP, W_self _ hH, diag_power, hd] at h₁
  obtain ⟨R, hR, hHR, hRP, e⟩ := W_append_exists (power u N) v hP hH hHP
  rw [e] at h₁
  rcases lt_or_ge (lam u P R) (lam u p q) with hlt | hge
  · have h₂ := W_power_small hu hK hP hR hRP hlt N
    have h₃ := W_le_length v hH hHR
    omega
  · obtain ⟨f, hf, h₂, h₃, h₄⟩ := exists_diag_eq_lam u hR hRP
    have h₅ := lam_mono u hR hRP hPp (hqH.trans hHR)
    have h₆ := hmax f hf (hqH.trans (hHR.trans h₂)) (h₃.trans hPp) (by omega)
    have h₇ := (run_W v hH hHR).eq_diag hv
      (eq_of_phi_le hHR ((phi_mono n h₂).trans h₆))
    have h₈ := W_mono_right (power u N) hR hRP hHR
    rw [← W_self v hH] at h₇
    omega

/-- The inequality that the leading equality gives at the last maximizing state `H`. -/
theorem lead_right {p q H P : ℕ → ℕ} (hH : IsState H) (hHp : H ≤ p) (hd : diag u H = lam u p q)
    (hmin : ∀ f, IsState f → q ≤ f → f ≤ p → diag u f = lam u p q → phi n H ≤ phi n f)
    (hP : IsState P) (hPH : P ≤ H) (hqP : q ≤ P) :
    W v H P + N * lam u p q ≤ W (power u N) H P + W v H H := by
  have h₁ := W_append_ge (power u N) v hP hH hPH le_rfl
  rw [hc H P hH hP hPH, W_self _ hH, diag_power, hd] at h₁
  obtain ⟨R, hR, hPR, hRH, e⟩ := W_append_exists v (power u N) hH hP hPH
  rw [e] at h₁
  rcases lt_or_ge (lam u R P) (lam u p q) with hlt | hge
  · have h₂ := W_power_small hu hK hR hP hPR hlt N
    have h₃ := W_le_length v hR hRH
    omega
  · obtain ⟨f, hf, h₂, h₃, h₄⟩ := exists_diag_eq_lam u hP hPR
    have h₅ := lam_mono u hP hPR (hRH.trans hHp) hqP
    have h₆ := hmin f hf (hqP.trans h₂) (h₃.trans (hRH.trans hHp)) (by omega)
    have h₇ : W v H R ≤ W v H H := by
      have hag := eq_of_phi_le hRH (h₆.trans (phi_mono n h₃))
      have k₁ := (run_W v hR hRH).eq_diag hv hag
      have k₂ := ((run_const v hH).weaken_right hRH).eq_diag hv hag
      rw [k₁, ← k₂, W_self v hH]
    have h₈ := W_mono_left (power u N) hP hPR hRH
    omega

/-- One inequality between the two products, for every exponent beyond the cutoff. -/
theorem product_le {k : ℕ} (hk : K ≤ k) {p q : ℕ → ℕ} (hp : IsState p) (hq : IsState q)
    (h : q ≤ p) : W (power u k ++ v) p q ≤ W (v ++ power u k) p q := by
  have hKN : K ≤ N ∨ u.length = 0 := by
    rcases Nat.eq_zero_or_pos u.length with h | h
    · exact .inr h
    · have := Nat.le_mul_of_pos_right K h; omega
  rcases hKN with hKN | hu0
  swap
  · obtain rfl := List.length_eq_zero_iff.1 hu0
    simp [power]
  -- a maximizing state of largest potential
  have hbdd : BddAbove {s | ∃ f, IsState f ∧ q ≤ f ∧ f ≤ p ∧ diag u f = lam u p q ∧
      s = phi n f} :=
    ⟨phi n p, by rintro _ ⟨f, _, _, h₂, _, rfl⟩; exact phi_mono n h₂⟩
  obtain ⟨f₀, h₁, h₂, h₃, h₄⟩ := exists_diag_eq_lam u hq h
  have hne : {s | ∃ f, IsState f ∧ q ≤ f ∧ f ≤ p ∧ diag u f = lam u p q ∧
      s = phi n f}.Nonempty := ⟨_, f₀, h₁, h₂, h₃, h₄, rfl⟩
  obtain ⟨H, hH, hqH, hHp, hd, hs⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ f, IsState f → q ≤ f → f ≤ p → diag u f = lam u p q → phi n f ≤ phi n H :=
    fun f h₁ h₂ h₃ h₄ => hs ▸ le_csSup hbdd ⟨f, h₁, h₂, h₃, h₄, rfl⟩
  obtain ⟨J, hJ, hqJ, hJp, e⟩ := W_append_exists (power u k) v hp hq h
  rw [e]
  have hP := hJ.sup hH
  have hQ := hJ.inf hH
  have hHP : H ≤ J ⊔ H := le_sup_right
  have hPp : J ⊔ H ≤ p := sup_le hJp hHp
  have hQH : J ⊓ H ≤ H := inf_le_right
  have hqQ : q ≤ J ⊓ H := le_inf hqJ hqH
  have hQP : J ⊓ H ≤ J ⊔ H := hQH.trans hHP
  have hQp : J ⊓ H ≤ p := hQP.trans hPp
  -- replace the split `J` by `J ⊓ H`
  have a₁ := W_lattice v hq hqJ hH (le_refl H)
  rw [sup_eq_right.2 hqH, inf_eq_left.2 hqH] at a₁
  have a₂ := W_lattice (power u k) hJ hJp hH hHP
  rw [sup_eq_left.2 hPp, inf_eq_right.2 hPp] at a₂
  have a₃ := W_append_ge (power u k) (power u k) hQ hP hQP hPp
  rw [← power_add] at a₃
  have lQ : lam u p (J ⊓ H) = lam u p q := lam_eq u hH hQ hd hQH hHp le_rfl hqQ
  have lP : lam u (J ⊔ H) H = lam u p q := lam_eq u hH hH hd le_rfl hHP hPp hqH
  have a₄ := W_power_affine hu hK hp hQ hQp (k + k) hk
  have a₅ := lead_left hu hK hv hN hc hH hqH hd hmax hP hHP hPp
  have a₆ := W_power_affine hu hK hP hH hHP N hk
  rw [lQ, Nat.add_mul] at a₄
  rw [lP] at a₆
  -- compare the two products at the exponent `N`
  have b₁ := W_power_affine hu hK hp hQ hQp k hKN
  have b₂ := mul_lam_le_W u hQ hQp k
  rw [lQ] at b₁ b₂
  have b₃ := W_append_ge (power u N) v hq hQ hqQ hQp
  rw [hc p q hp hq h] at b₃
  obtain ⟨R, hR, hqR, hRp, e'⟩ := W_append_exists v (power u N) hp hq h
  rw [e'] at b₃
  have b₄ := W_append_ge v (power u k) hq hR hqR hRp
  rcases lt_or_ge (lam u R q) (lam u p q) with hlt | hge
  · have b₅ := W_power_small hu hK hR hq hqR hlt N
    have b₆ := W_le_length v hR hRp
    omega
  · have lR : lam u R q = lam u p q := le_antisymm (lam_mono u hq hqR hRp le_rfl) hge
    have b₅ := W_power_affine hu hK hR hq hqR N hk
    rw [lR] at b₅
    omega

/-- The other inequality between the two products. -/
theorem product_ge {k : ℕ} (hk : K ≤ k) {p q : ℕ → ℕ} (hp : IsState p) (hq : IsState q)
    (h : q ≤ p) : W (v ++ power u k) p q ≤ W (power u k ++ v) p q := by
  have hKN : K ≤ N ∨ u.length = 0 := by
    rcases Nat.eq_zero_or_pos u.length with h | h
    · exact .inr h
    · have := Nat.le_mul_of_pos_right K h; omega
  rcases hKN with hKN | hu0
  swap
  · obtain rfl := List.length_eq_zero_iff.1 hu0
    simp [power]
  -- a maximizing state of smallest potential
  obtain ⟨H, hH, hqH, hHp, hd, hs⟩ := Nat.sInf_mem (s := {s | ∃ f, IsState f ∧ q ≤ f ∧ f ≤ p ∧
      diag u f = lam u p q ∧ s = phi n f}) (by
    obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_diag_eq_lam u hq h
    exact ⟨_, f, h₁, h₂, h₃, h₄, rfl⟩)
  have hmin : ∀ f, IsState f → q ≤ f → f ≤ p → diag u f = lam u p q → phi n H ≤ phi n f :=
    fun f h₁ h₂ h₃ h₄ => hs ▸ Nat.sInf_le ⟨f, h₁, h₂, h₃, h₄, rfl⟩
  obtain ⟨J, hJ, hqJ, hJp, e⟩ := W_append_exists v (power u k) hp hq h
  rw [e]
  have hP := hJ.sup hH
  have hQ := hJ.inf hH
  have hHP : H ≤ J ⊔ H := le_sup_right
  have hPp : J ⊔ H ≤ p := sup_le hJp hHp
  have hQH : J ⊓ H ≤ H := inf_le_right
  have hqQ : q ≤ J ⊓ H := le_inf hqJ hqH
  have hQP : J ⊓ H ≤ J ⊔ H := hQH.trans hHP
  have hqP : q ≤ J ⊔ H := hqH.trans hHP
  -- replace the split `J` by `J ⊔ H`
  have a₁ := W_lattice v hJ hJp hH (le_refl H)
  rw [sup_eq_left.2 hHp, inf_eq_right.2 hHp] at a₁
  have a₂ := W_lattice (power u k) hq hqJ hQ hQH
  rw [sup_eq_right.2 hqQ, inf_eq_left.2 hqQ] at a₂
  have a₃ := W_append_ge (power u k) (power u k) hq hQ hqQ hQP
  rw [← power_add] at a₃
  have lP : lam u (J ⊔ H) q = lam u p q := lam_eq u hH hq hd hqH hHP hPp le_rfl
  have lQ : lam u H (J ⊓ H) = lam u p q := lam_eq u hH hQ hd hQH le_rfl hHp hqQ
  have a₄ := W_power_affine hu hK hP hq hqP (k + k) hk
  have a₅ := lead_right hu hK hv hN hc hH hHp hd hmin hQ hQH hqQ
  have a₆ := W_power_affine hu hK hH hQ hQH N hk
  rw [lP, Nat.add_mul] at a₄
  rw [lQ] at a₆
  -- compare the two products at the exponent `N`
  have b₁ := W_power_affine hu hK hP hq hqP k hKN
  have b₂ := mul_lam_le_W u hq hqP k
  rw [lP] at b₁ b₂
  have b₃ := W_append_ge v (power u N) hq hP hqP hPp
  rw [← hc p q hp hq h] at b₃
  obtain ⟨R, hR, hqR, hRp, e'⟩ := W_append_exists (power u N) v hp hq h
  rw [e'] at b₃
  have b₄ := W_append_ge (power u k) v hq hR hqR hRp
  rcases lt_or_ge (lam u p R) (lam u p q) with hlt | hge
  · have b₅ := W_power_small hu hK hp hR hRp hlt N
    have b₆ := W_le_length v hq hqR
    omega
  · have lR : lam u p R = lam u p q := le_antisymm (lam_mono u hR hRp le_rfl hqR) hge
    have b₅ := W_power_affine hu hK hp hR hRp N hk
    rw [lR] at b₅
    omega

end Commutation

/-! ## The theorem -/

theorem le_foldl_max (u : List ℕ) (i : ℕ) : i ≤ u.foldl max i ∧ ∀ a ∈ u, a ≤ u.foldl max i := by
  induction u generalizing i with
  | nil => simp
  | cons b u ih =>
    obtain ⟨h₁, h₂⟩ := ih (max i b)
    refine ⟨(le_max_left i b).trans h₁, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (le_max_right i a).trans h₁
    · exact h₂ a ha

/-- `cutoff u` is `m (m + 1) / 2 + 2` for the largest letter `m` of `u`. -/
theorem cutoff_eq {u : List ℕ} {m : ℕ} (hm : m ∈ u) (hmax : ∀ x ∈ u, x ≤ m) :
    cutoff u = m * (m + 1) / 2 + 2 := by
  have h : ∀ (w : List ℕ) (i : ℕ), i ≤ m → (∀ x ∈ w, x ≤ m) → w.foldl max i ≤ m := by
    intro w
    induction w with
    | nil => exact fun i hi _ => hi
    | cons b w ih =>
      exact fun i hi hw => ih _ (max_le hi (hw b (by simp))) fun x hx => hw x (by simp [hx])
  have e : u.foldl max 0 = m :=
    le_antisymm (h u 0 (Nat.zero_le _) hmax) ((le_foldl_max u 0).2 m hm)
  simp [cutoff, e]

/-- If `v` commutes with some positive power of `u`, then it commutes with every power of `u`
beyond a bound depending only on the largest letter of `u`. -/
theorem commutes_power_of_commutes_power {u v : List ℕ} (hu : ∀ a ∈ u, 0 < a)
    (hv : ∀ a ∈ v, 0 < a) {m a k : ℕ} (hm : ∀ x ∈ u, x ≤ m) (ha : 0 < a)
    (h : Commutes v (power u a)) (hk : m * (m + 1) / 2 ≤ k) : Commutes v (power u k) := by
  have hc := h.multiple (m * (m + 1) / 2 * u.length + v.length + 1)
  have hN : m * (m + 1) / 2 * u.length + v.length <
      (m * (m + 1) / 2 * u.length + v.length + 1) * a :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ ha)
  have hc' : ∀ p q, IsState p → IsState q → q ≤ p →
      W (power u ((m * (m + 1) / 2 * u.length + v.length + 1) * a) ++ v) p q =
        W (v ++ power u ((m * (m + 1) / 2 * u.length + v.length + 1) * a)) p q :=
    fun p q _ hq hqp => (KEq.W_eq hc hq hqp).symm
  have hK : ∀ f, IsState f → phi m f ≤ m * (m + 1) / 2 := fun f hf => phi_le m hf
  have hv' := (le_foldl_max v 0).2
  refine kEq_of_W_eq (fun x hx => ?_) (fun x hx => ?_) fun p q hp hq hqp => le_antisymm
    (product_ge hm hK hv' hN hc' hk hp hq hqp) (product_le hm hK hv' hN hc' hk hp hq hqp)
  · rcases List.mem_append.1 hx with hx | hx
    exacts [hv x hx, hu x (mem_power hx)]
  · rcases List.mem_append.1 hx with hx | hx
    exacts [hu x (mem_power hx), hv x hx]

theorem commutes_power_of_cutoff_le {u v : List ℕ} (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    {a k : ℕ} (ha : 0 < a) (h : Commutes v (power u a)) (hk : cutoff u ≤ k) :
    Commutes v (power u k) :=
  commutes_power_of_commutes_power hu hv (le_foldl_max u 0).2 ha h
    ((Nat.le_add_right _ 2).trans hk)

/-- **Uniform stability.** Beyond the cutoff `m (m + 1) / 2 + 2`, where `m` is the largest letter
of `u`, a word on the positive integers commutes with one power of `u` in the plactic monoid if and
only if it commutes with any other. -/
theorem alphabet_only_threshold (u v : List ℕ) (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (k l : ℕ) (hk : cutoff u ≤ k) (hl : cutoff u ≤ l) :
    Commutes v (power u k) ↔ Commutes v (power u l) := by
  have hpos : 0 < cutoff u := Nat.succ_pos _
  exact ⟨fun h => commutes_power_of_cutoff_le hu hv (hpos.trans_le hk) h hl,
    fun h => commutes_power_of_cutoff_le hu hv (hpos.trans_le hl) h hk⟩

/-- The plactic centralizer of `w`, as a set of words on the positive integers. -/
def centralizer (w : List ℕ) : Set (List ℕ) := {v | (∀ a ∈ v, 0 < a) ∧ Commutes v w}

/-- The stable centralizer is the union of the centralizers of all positive powers. -/
theorem centralizer_power_eq_iUnion (u : List ℕ) (hu : ∀ a ∈ u, 0 < a) (k : ℕ)
    (hk : cutoff u ≤ k) :
    centralizer (power u k) = ⋃ a : ℕ, ⋃ _ : 1 ≤ a, centralizer (power u a) := by
  ext v
  simp only [Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨k, (Nat.succ_le_of_lt (Nat.succ_pos _ : 0 < cutoff u)).trans hk, h⟩
  · rintro ⟨a, ha, hv, h⟩
    exact ⟨hv, commutes_power_of_cutoff_le hu hv ha h hk⟩

/-- **Sagan–Wilson, Conjecture 7.2.** For every word `u` on the positive integers there is a
threshold `K`, namely `m (m + 1) / 2 + 2` with `m` the largest letter of `u`, such that the plactic
centralizers of `u ^ k` are the same for all `k ≥ K`. -/
theorem sagan_wilson_stability (u : List ℕ) (hu : ∀ a ∈ u, 0 < a) :
    ∀ k l, cutoff u ≤ k → cutoff u ≤ l → centralizer (power u k) = centralizer (power u l) := by
  intro k l hk hl
  rw [centralizer_power_eq_iUnion u hu k hk, centralizer_power_eq_iUnion u hu l hl]


end SaganWilsonPlacticStability
