import Definitions.Def_Prove2MePlacticCentralizerStability
import Definitions.Def_Prove2MePlacticCentralizerMode

open scoped BigOperators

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

namespace Prove2MePlacticCentralizerStability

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


end Prove2MePlacticCentralizerStability

/-!
# The limiting mode of Sagan and Wilson's plactic coefficients

For `n ≥ 2` let `c_(n,m)(1) = ∑_(k < n) a_(n,k) * C(m,k)` be the number of words of length `n` over
`{1, …, m}` that commute with the one-letter word `1` in the plactic monoid, and let `b_(n,k)` be
the number of those words of length `n` over `{1, …, k}` in which every letter occurs. The written
proof is `results/sagan-wilson-plactic-mode/PROOF.md`. The main results are

* `every_mode_limit`: every sequence of modes of the rows `a_(n,·)`, and every sequence of modes of
  the rows `b_(n,·)`, divided by `n`, tends to `1 / (2 log 2)`;
* `isCoefficientRow_iff`: for `n ≥ 2` the row used in `every_mode_limit`, defined from the numbers
  `b_(n,k)` by a recurrence, is the unique solution of the defining equation of the `a_(n,k)`;
* `coefficient_mode_limit`: the limit for the `a_(n,k)`, stated with their defining equation;
* `eventually_not_mode_at_half`: Conjecture 7.3(d) of Sagan and Wilson, *Centralizers in the plactic
  monoid*, which puts a mode at `⌈n / 2⌉`, fails for all sufficiently large `n`.

No theorem about the plactic monoid is assumed. The proof has these steps.

1. A word commutes with `1` if and only if no weakly increasing subsequence is longer than the
   number of ones (`centralizesOne_iff`). This uses the invariance of the tropical matrix and the
   column insertion of `Conjectures.SaganWilsonPlacticStability`.
2. A bijection that changes the first letter shows that `a_(n,k)` counts the words of `b_(n,k)`
   whose first letter is repeated (`row_eq_repCount`), so `0 ≤ a_(n,k) ≤ b_(n,k)`.
3. All packed words of length `n` on `k` letters number at most `n! * (exp z - 1) ^ k / z ^ n` for
   every `z > 0` (`wt_pos_le`).
4. For every `z > log 2` and all large `n`, at least `n! / z ^ n` packed words of length `n` commute
   with `1` (`eventually_le_total`). They are built from packed words with bounded multiplicities
   by raising the letters and appending about a constant times `√n` ones.
5. Near `z = log 2` the two bounds exclude every `k` with `k / n` away from `1 / (2 log 2)`
   (`eventually_tail`).
-/

namespace Prove2MePlacticCentralizerMode

open scoped BigOperators

/-! ## Weakly increasing subsequences and the centralizer of `1` -/

/-- Every weakly increasing subsequence of `w` has length at most `m`. -/
def IncBound (w : List ℕ) (m : ℕ) : Prop :=
  ∀ s : List ℕ, s.Sublist w → s.Pairwise (· ≤ ·) → s.length ≤ m

section Criterion

open Prove2MePlacticCentralizerStability (KEq IsState Run W ind top bot isState_top isState_bot bot_le_top
  IsColumn IsTableau cnt exists_tableau kEq_pass_large)

theorem centralizesOne_iff_kEq (w : List ℕ) : CentralizesOne w ↔ KEq (w ++ [1]) ([1] ++ w) := by
  constructor
  · refine Relation.EqvGen.mono (fun a b h => ?_) _ _
    cases h with
    | first a b x y z h₁ h₂ => exact .first a b x y z h₁ h₂
    | second a b x y z h₁ h₂ => exact .second a b x y z h₁ h₂
  · refine Relation.EqvGen.mono (fun a b h => ?_) _ _
    cases h with
    | first a b x y z h₁ h₂ => exact .first a b x y z h₁ h₂
    | second a b x y z h₁ h₂ => exact .second a b x y z h₁ h₂

/-- A run through states with at most one element selects a weakly increasing subsequence. -/
theorem exists_sublist_of_run {w : List ℕ} {p q : ℕ → ℕ} {s : ℕ} (h : Run w p q s)
    (hp : p ≤ top 1) :
    ∃ u : List ℕ, u.Sublist w ∧ u.Pairwise (· ≤ ·) ∧ u.length = s ∧ ∀ y ∈ u, 1 ≤ p y := by
  induction w generalizing p s with
  | nil => exact ⟨[], by simp, by simp, h.2.symm, by simp⟩
  | cons x w ih =>
    obtain ⟨f, hf, hfp, t, ht, rfl⟩ := h
    obtain ⟨u, h₁, h₂, h₃, h₄⟩ := ih ht (hfp.trans hp)
    have h₅ : ∀ y ∈ u, 1 ≤ p y := fun y hy => (h₄ y hy).trans (hfp y)
    have hx : f x ≤ 1 := (hfp x).trans ((hp x).trans (by simp [top]))
    rcases Nat.eq_zero_or_pos (ind f x) with h0 | h0
    · exact ⟨u, h₁.cons x, h₂, by omega, h₅⟩
    · unfold ind at *
      refine ⟨x :: u, h₁.cons_cons x, List.pairwise_cons.2 ⟨fun y hy => ?_, h₂⟩, by
        simp only [List.length_cons]; omega, ?_⟩
      · by_contra hlt
        have := hf.mono (show y ≤ x - 1 by omega)
        have := h₄ y hy
        omega
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_trans (by omega) (hfp y)
        · exact h₅ y hy

/-- A weakly increasing subsequence is captured by a run through states with one element. -/
theorem exists_run_of_sublist {M : ℕ} {u w : List ℕ} (h : u.Sublist w) (hu : u.Pairwise (· ≤ ·))
    (hM : ∀ y ∈ u, 0 < y ∧ y ≤ M) {p : ℕ → ℕ} (hp : IsState p) (hq : bot 1 M ≤ p)
    (hpu : ∀ y ∈ u, 1 ≤ p y) : ∃ s, u.length ≤ s ∧ Run w p (bot 1 M) s := by
  induction h generalizing p with
  | slnil => exact ⟨0, le_rfl, hq, rfl⟩
  | cons x _ ih =>
    obtain ⟨s, h₁, h₂⟩ := ih hu hM hp hq hpu
    exact ⟨_, h₁.trans (Nat.le_add_left _ _), p, hp, le_rfl, s, h₂, rfl⟩
  | @cons_cons u w x _ ih =>
    have hx := hM x (by simp)
    have hu' := List.pairwise_cons.1 hu
    have hs : IsState fun t => if x ≤ t then 1 else 0 :=
      ⟨by simp; omega, fun t => by dsimp only; split_ifs <;> omega⟩
    obtain ⟨s, h₁, h₂⟩ := ih hu'.2 (fun y hy => hM y (by simp [hy])) hs
      (fun t => by dsimp only [bot]; split_ifs <;> omega) (fun y hy => by simp [hu'.1 y hy])
    refine ⟨_, ?_, _, hs, fun t => ?_, s, h₂, rfl⟩
    · simp only [List.length_cons, ind, le_refl, ite_true]
      rw [if_neg (by omega)]; omega
    · dsimp only
      split_ifs with ht
      · exact (hpu x (by simp)).trans (hp.mono ht)
      · exact Nat.zero_le _

theorem incBound_iff_W {w : List ℕ} {M : ℕ} (hM : 1 ≤ M) (hw : ∀ y ∈ w, 0 < y ∧ y ≤ M) (m : ℕ) :
    IncBound w m ↔ W w (top 1) (bot 1 M) ≤ m := by
  constructor
  · intro h
    refine Prove2MePlacticCentralizerStability.W_le (isState_bot hM) (bot_le_top hM) fun s hs => ?_
    obtain ⟨u, h₁, h₂, rfl, _⟩ := exists_sublist_of_run hs le_rfl
    exact h u h₁ h₂
  · intro h u h₁ h₂
    obtain ⟨s, h₃, h₄⟩ := exists_run_of_sublist h₁ h₂ (fun y hy => hw y (h₁.subset hy))
      (isState_top 1) (bot_le_top hM) (fun y hy => by have := hw y (h₁.subset hy); simp [top]; omega)
    exact h₃.trans (h₄.le_W.trans h)

/-- The greatest length of a weakly increasing subsequence is invariant under Knuth equivalence. -/
theorem incBound_congr {v w : List ℕ} (h : KEq v w) (hv : ∀ y ∈ v, 0 < y) (m : ℕ) :
    IncBound v m ↔ IncBound w m := by
  have h₁ : ∀ y ∈ v, 0 < y ∧ y ≤ v.sum + 1 := fun y hy =>
    ⟨hv y hy, (List.le_sum_of_mem hy).trans (Nat.le_succ _)⟩
  rw [incBound_iff_W (by omega) h₁, incBound_iff_W (by omega) fun y hy => h₁ y (h.perm.mem_iff.2 hy),
    h.W_eq (isState_bot (by omega)) (bot_le_top (by omega))]

theorem length_le_count_one {s w : List ℕ} (h : s.Sublist w) (hs : ∀ y ∈ s, y = 1) :
    s.length ≤ w.count 1 := by
  rw [← List.count_eq_length.2 fun y hy => (hs y hy).symm]
  exact h.count_le 1

/-- The entries of the bottom row of a tableau form a weakly increasing subsequence of its column
reading word. -/
theorem exists_bottom_row {Cs : List (List ℕ)} (h : IsTableau Cs) :
    ∃ s : List ℕ, s.Sublist Cs.flatten ∧ s.Pairwise (· ≤ ·) ∧
      s.length = Cs.countP (· ≠ []) ∧ ∀ y ∈ s, ∃ C ∈ Cs, 1 ≤ cnt C y := by
  induction Cs with
  | nil => exact ⟨[], by simp⟩
  | cons C Cs ih =>
    have hpw := List.pairwise_cons.1 h.2
    obtain ⟨s, h₁, h₂, h₃, h₄⟩ := ih ⟨fun D hD => h.1 D (by simp [hD]), hpw.2⟩
    rcases List.eq_nil_or_concat C with rfl | ⟨A, c, rfl⟩
    · exact ⟨s, by simpa using h₁, h₂, by simpa using h₃, fun y hy => by
        obtain ⟨D, hD, h⟩ := h₄ y hy; exact ⟨D, by simp [hD], h⟩⟩
    have hC : IsColumn (A ++ [c]) := by simpa using h.1 _ (by simp)
    refine ⟨c :: s, ?_, List.pairwise_cons.2 ⟨fun y hy => ?_, h₂⟩, by simp [h₃], ?_⟩
    · have : [c].Sublist (A.concat c) := by simp
      simpa using this.append h₁
    · obtain ⟨D, hD, h⟩ := h₄ y hy
      have := h.trans (hpw.1 D hD y)
      obtain ⟨d, hd, hdy⟩ := List.countP_pos_iff.1 this
      have hdy : d ≤ y := by simpa using hdy
      rw [List.concat_eq_append] at hd
      rcases List.mem_append.1 hd with hd | hd
      · have := (List.pairwise_append.1 hC).2.2 d hd c (by simp); omega
      · simp at hd; omega
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨A.concat y, List.mem_cons_self, List.countP_pos_iff.2 ⟨y, by simp, by simp⟩⟩
      · obtain ⟨D, hD, h⟩ := h₄ y hy; exact ⟨D, by simp [hD], h⟩

theorem count_one_column {C : List ℕ} (h : IsColumn C) : C.count 1 ≤ if C ≠ [] then 1 else 0 := by
  split_ifs with hC
  · exact List.nodup_iff_count_le_one.1 (h.imp fun h => h.ne') 1
  · simp [not_not.1 hC]

theorem count_one_flatten_le {Cs : List (List ℕ)} (h : ∀ C ∈ Cs, IsColumn C) :
    Cs.flatten.count 1 ≤ Cs.countP (· ≠ []) := by
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    have := ih fun D hD => h D (by simp [hD])
    have := count_one_column (h C (by simp))
    simp only [List.flatten_cons, List.count_append, List.countP_cons, decide_eq_true_eq]
    omega

/-- If the columns of a tableau all end in `1`, then `1` commutes with its reading word. -/
theorem kEq_flatten {Cs : List (List ℕ)} (h : ∀ C ∈ Cs, IsColumn C) (hpos : ∀ C ∈ Cs, ∀ c ∈ C, 0 < c)
    (hc : Cs.countP (· ≠ []) ≤ Cs.flatten.count 1) : KEq ([1] ++ Cs.flatten) (Cs.flatten ++ [1]) := by
  induction Cs with
  | nil => exact .refl _
  | cons C Cs ih =>
    have h₀ : ∀ D ∈ Cs, IsColumn D := fun D hD => h D (by simp [hD])
    have h₁ := count_one_flatten_le h₀
    have h₂ := count_one_column (h C (by simp))
    simp only [List.flatten_cons, List.count_append, List.countP_cons, decide_eq_true_eq] at hc
    have ih := ih h₀ (fun D hD => hpos D (by simp [hD])) (by omega)
    have hC : KEq ([1] ++ C) (C ++ [1]) := by
      rcases List.eq_nil_or_concat C with rfl | ⟨A, c, rfl⟩
      · exact .refl _
      have hcol : IsColumn (A ++ [c]) := by simpa using h _ (by simp)
      have hc1 : 0 < List.count 1 (A.concat c) := by
        rw [if_pos (by simp)] at hc h₂; omega
      have hm := List.count_pos_iff.1 hc1
      have hp : 0 < c := hpos _ List.mem_cons_self c (by simp)
      have : c = 1 := by
        rw [List.concat_eq_append] at hm
        rcases List.mem_append.1 hm with hm | hm
        · have := (List.pairwise_append.1 hcol).2.2 1 hm c (by simp); omega
        · exact (List.mem_singleton.1 hm).symm
      subst this
      simpa using kEq_pass_large le_rfl A hcol
    have k₁ := hC.append_right Cs.flatten
    have k₂ := ih.append_left C
    simp only [List.append_assoc, List.flatten_cons] at *
    exact .trans _ _ _ k₁ k₂

/-- **Criterion.** A word on the positive integers commutes with `1` if and only if no weakly
increasing subsequence is longer than the number of ones. -/
theorem centralizesOne_iff {w : List ℕ} (hw : ∀ y ∈ w, 0 < y) :
    CentralizesOne w ↔ IncBound w (w.count 1) := by
  rw [centralizesOne_iff_kEq]
  constructor
  · intro h
    by_contra hcon
    -- take the longest weakly increasing subsequence
    have hex : ∃ m, IncBound w m := ⟨w.length, fun s hs _ => hs.length_le⟩
    classical
    have hm := Nat.find_spec hex
    have hlt : w.count 1 < Nat.find hex := by
      by_contra hle
      exact hcon fun s h₁ h₂ => (hm s h₁ h₂).trans (not_lt.1 hle)
    have key : IncBound (w ++ [1]) (Nat.find hex) := by
      intro s h₁ h₂
      obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.1 h₁
      obtain ⟨p₁, p₂, p₃⟩ := List.pairwise_append.1 h₂
      rcases List.sublist_singleton.1 hb with rfl | rfl
      · simpa using hm a ha p₁
      · have := length_le_count_one ha fun y hy => by
          have := p₃ y hy 1 (by simp); have := hw y (ha.subset hy); omega
        simp only [List.length_append, List.length_singleton]; omega
    rw [incBound_congr h (by simpa [or_imp, forall_and] using hw)] at key
    refine Nat.find_min hex (Nat.sub_one_lt (by omega)) fun s h₁ h₂ => ?_
    have := key (1 :: s) (h₁.cons_cons 1)
      (List.pairwise_cons.2 ⟨fun y hy => hw y (h₁.subset hy), h₂⟩)
    simp only [List.length_cons] at this; omega
  · intro h
    obtain ⟨Cs, hCs, k⟩ := exists_tableau w
    obtain ⟨s, h₁, h₂, h₃, _⟩ := exists_bottom_row hCs
    have h₄ := (incBound_congr k hw _).1 h s h₁ h₂
    rw [h₃, k.perm.count_eq] at h₄
    have h₅ := kEq_flatten hCs.1 (fun C hC c hc =>
      hw c (k.perm.mem_iff.2 (List.mem_flatten.2 ⟨C, hC, hc⟩))) h₄
    exact .trans _ _ _ (k.append_right [1]) (.trans _ _ _ (.symm _ _ h₅)
      (.symm _ _ (k.append_left [1])))

end Criterion

/-! ## Packed words as functions -/

/-- The word on the positive integers with letters `f i + 1`. -/
def wd {n k : ℕ} (f : Fin n → Fin k) : List ℕ := List.ofFn fun i => (f i).val + 1

/-- The combinatorial form of `CentralizesOne (wd f)`. -/
def Cen {n k : ℕ} (f : Fin n → Fin k) : Prop := IncBound (wd f) ((wd f).count 1)

theorem mem_wd {n k : ℕ} {f : Fin n → Fin k} {y : ℕ} : y ∈ wd f ↔ ∃ i, (f i).val + 1 = y := by
  simp [wd, List.mem_ofFn]

theorem centralizesOne_wd {n k : ℕ} (f : Fin n → Fin k) : CentralizesOne (wd f) ↔ Cen f :=
  centralizesOne_iff fun y hy => by obtain ⟨i, rfl⟩ := mem_wd.1 hy; omega

open Classical in
theorem packedCount_eq (n k : ℕ) : packedCount n k =
    (Finset.univ.filter fun f : Fin n → Fin k => Function.Surjective f ∧ Cen f).card := by
  unfold packedCount
  congr 1
  ext f
  simp only [Finset.mem_filter, ← centralizesOne_wd, wd]

theorem wd_cons {n k : ℕ} (x : Fin k) (g : Fin n → Fin k) :
    wd (Fin.cons x g : Fin (n + 1) → Fin k) = (x.val + 1) :: wd g := by
  simp [wd, List.ofFn_succ]

theorem incBound_cons {a : ℕ} {l : List ℕ} {c : ℕ} : IncBound (a :: l) c ↔ IncBound l c ∧
    ∀ s : List ℕ, s.Sublist l → s.Pairwise (· ≤ ·) → (∀ y ∈ s, a ≤ y) → s.length + 1 ≤ c := by
  constructor
  · exact fun h => ⟨fun s h₁ h₂ => h s (h₁.cons a) h₂, fun s h₁ h₂ h₃ =>
      h (a :: s) (h₁.cons_cons a) (List.pairwise_cons.2 ⟨h₃, h₂⟩)⟩
  · rintro ⟨h, h'⟩ s h₁ h₂
    rcases List.sublist_cons_iff.1 h₁ with h₁ | ⟨r, rfl, h₁⟩
    · exact h s h₁ h₂
    · exact h' r (List.cons_sublist_cons.1 h₁) (List.pairwise_cons.1 h₂).2 (List.pairwise_cons.1 h₂).1

/-- Relabelling the letters by a strictly increasing map does not change the subsequences. -/
theorem incBound_map {φ : ℕ → ℕ} (hφ : StrictMono φ) {l : List ℕ} {c : ℕ} :
    IncBound (l.map φ) c ↔ IncBound l c := by
  have hp : ∀ s : List ℕ, (s.map φ).Pairwise (· ≤ ·) ↔ s.Pairwise (· ≤ ·) := fun s => by
    simp [List.pairwise_map, hφ.le_iff_le]
  constructor
  · intro h s h₁ h₂
    simpa using h (s.map φ) (h₁.map φ) ((hp s).2 h₂)
  · intro h s h₁ h₂
    obtain ⟨r, h₃, rfl⟩ := List.sublist_map_iff.1 h₁
    simpa using h r h₃ ((hp r).1 h₂)

/-! ## The first letter

For `n ≥ 2` the packed words on `k` letters that commute with `1` and whose first letter is
repeated correspond to those on `k + 1` letters whose first letter is not repeated. -/

/-- The new first letter: `0` becomes the largest letter `k`, other letters keep their value. -/
def tau {k : ℕ} (y : Fin k) : Fin (k + 1) := if y.val = 0 then Fin.last k else y.castSucc

theorem tau_ne_zero {k : ℕ} (y : Fin k) : (tau y).val ≠ 0 := by
  have := y.isLt
  unfold tau; split_ifs with h
  · simp; omega
  · simpa using h

theorem tau_injective {k : ℕ} : Function.Injective (tau (k := k)) := by
  intro x y h
  have hx := x.isLt; have hy := y.isLt
  have h := congrArg Fin.val h
  unfold tau at h
  ext
  split_ifs at h <;> simp at h <;> omega

theorem exists_tau_eq {k : ℕ} (hk : 0 < k) {x : Fin (k + 1)} (hx : x.val ≠ 0) : ∃ y, tau y = x := by
  by_cases h : x.val = k
  · exact ⟨⟨0, hk⟩, by ext; simp [tau, h]⟩
  · exact ⟨⟨x.val, by omega⟩, by ext; simp [tau, hx]⟩

theorem cen_cons_tau {m k : ℕ} (hm : 0 < m) (y : Fin k) (h : Fin m → Fin k) :
    Cen (Fin.cons (tau y) ((tau y).succAbove ∘ h) : Fin (m + 1) → Fin (k + 1)) ↔
      Cen (Fin.cons y h : Fin (m + 1) → Fin k) := by
  unfold Cen
  rw [wd_cons, wd_cons, incBound_cons, incBound_cons]
  by_cases hy : y.val = 0
  · have h₁ : wd ((tau y).succAbove ∘ h) = wd h := by
      simp [wd, tau, hy]
    have h₂ : (tau y).val + 1 = k + 1 := by simp [tau, hy]
    have hk : k ≠ 0 := by have := y.isLt; omega
    have hle : ∀ z ∈ wd h, 0 < z ∧ z ≤ k := fun z hz => by
      obtain ⟨i, rfl⟩ := mem_wd.1 hz; have := (h i).isLt; omega
    rw [h₁, h₂, hy, List.count_cons_of_ne (by simpa using hk), zero_add, List.count_cons_self]
    constructor
    · rintro ⟨h₃, _⟩
      exact ⟨fun s a b => (h₃ s a b).trans (Nat.le_succ _),
        fun s a b _ => Nat.succ_le_succ (h₃ s a b)⟩
    · rintro ⟨_, h₃⟩
      have h₄ : IncBound (wd h) ((wd h).count 1) := fun s a b =>
        Nat.le_of_succ_le_succ (h₃ s a b fun z hz => (hle z (a.subset hz)).1)
      refine ⟨h₄, fun s a _ c => ?_⟩
      have hs : s = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => by
        have := c z hz; have := hle z (a.subset hz); omega
      subst hs
      have h₅ : (h ⟨0, hm⟩).val + 1 ∈ wd h := mem_wd.2 ⟨_, rfl⟩
      simpa using h₄ [_] (List.singleton_sublist.2 h₅) (by simp)
  · have h₀ : (tau y).val = y.val := by simp [tau, hy]
    let φ : ℕ → ℕ := fun z => if z ≤ y.val then z else z + 1
    have hφ : StrictMono φ := fun a b hab => by simp only [φ]; split_ifs <;> omega
    have hw : wd ((tau y).succAbove ∘ h) = (wd h).map φ := by
      rw [wd, wd, List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp, φ, Fin.succAbove, Fin.lt_def, h₀, Fin.val_castSucc]
      split_ifs <;> simp_all; omega
    have hc : ((wd h).map φ).count 1 = (wd h).count 1 := by
      have : φ 1 = 1 := by simp only [φ]; split_ifs <;> omega
      conv_lhs => rw [← this]
      exact List.count_map_of_injective _ _ hφ.injective _
    rw [h₀, hw, List.count_cons_of_ne (by omega), List.count_cons_of_ne (by omega), hc,
      incBound_map hφ]
    refine and_congr_right fun _ => ⟨fun H s a b c => ?_, fun H s a b c => ?_⟩
    · have := H (s.map φ) (a.map φ) (by simpa [List.pairwise_map, hφ.le_iff_le] using b)
        (fun z hz => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
          have := c t ht; simp only [φ]; split_ifs <;> omega)
      simpa using this
    · obtain ⟨r, h₃, rfl⟩ := List.sublist_map_iff.1 a
      have := H r h₃ (by simpa [List.pairwise_map, hφ.le_iff_le] using b) (fun z hz => by
        have := c (φ z) (List.mem_map_of_mem hz); simp only [φ] at this; split_ifs at this <;> omega)
      simpa using this

/-- A word with at least two letters that begins with its only `1` does not commute with `1`. -/
theorem not_cen_of_head {m k : ℕ} (hm : 0 < m) {f : Fin (m + 1) → Fin k} (h0 : (f 0).val = 0)
    (h : ∀ j : Fin m, f j.succ ≠ f 0) : ¬ Cen f := by
  intro hc
  rw [← Fin.cons_self_tail f] at hc
  unfold Cen at hc
  rw [wd_cons, h0, zero_add, List.count_cons_self, List.count_eq_zero_of_not_mem, zero_add] at hc
  · have h₅ : (Fin.tail f ⟨0, hm⟩).val + 1 ∈ wd (Fin.tail f) := mem_wd.2 ⟨_, rfl⟩
    have := (incBound_cons.1 hc).2 [_] (List.singleton_sublist.2 h₅) (by simp) (by simp)
    simp at this
  · intro hmem
    obtain ⟨j, hj⟩ := mem_wd.1 hmem
    exact h j (Fin.ext (by simpa [Fin.tail, h0] using hj))

open Classical in
/-- The number of packed words of length `m + 1` on `k` letters that commute with `1` and whose
first letter occurs again. -/
noncomputable def repCount (m k : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin (m + 1) → Fin k =>
    (Function.Surjective f ∧ Cen f) ∧ ∃ j : Fin m, f j.succ = f 0).card

open Classical in
theorem card_unrepeated {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (Finset.univ.filter fun f : Fin (m + 1) → Fin (k + 1) =>
      (Function.Surjective f ∧ Cen f) ∧ ¬ ∃ j : Fin m, f j.succ = f 0).card = repCount m k := by
  symm
  refine Finset.card_bij (fun f _ => Fin.cons (tau (f 0)) ((tau (f 0)).succAbove ∘ Fin.tail f))
    ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    obtain ⟨⟨hs, hc⟩, j, hj⟩ := hf
    refine ⟨⟨fun x => ?_, (cen_cons_tau hm _ _).2 (by rwa [Fin.cons_self_tail])⟩, ?_⟩
    · by_cases hx : x = tau (f 0)
      · exact ⟨0, by simp [hx]⟩
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hx
        obtain ⟨i, rfl⟩ := hs z
        induction i using Fin.cases with
        | zero => exact ⟨j.succ, by simp [Fin.tail, hj]⟩
        | succ i => exact ⟨i.succ, by simp [Fin.tail]⟩
    · rintro ⟨i, hi⟩
      simp only [Fin.cons_succ, Fin.cons_zero, Function.comp] at hi
      exact Fin.succAbove_ne _ _ hi
  · intro f _ g _ h
    obtain ⟨h₁, h₂⟩ := Fin.cons_injective2 h
    have h₀ := tau_injective h₁
    rw [h₀] at h₂
    have h₃ := (Fin.succAbove_right_injective (p := tau (g 0))).comp_left h₂
    rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail g, h₀, h₃]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hf
    obtain ⟨⟨hs, hc⟩, hj⟩ := hf
    have h0 : (f 0).val ≠ 0 := fun h => not_cen_of_head hm h hj hc
    choose h hh using fun j => Fin.exists_succAbove_eq (hj j)
    have hk : 0 < k := (Nat.zero_le _).trans_lt (h ⟨0, hm⟩).isLt
    obtain ⟨y, hy⟩ := exists_tau_eq hk h0
    have hf : f = Fin.cons (tau y) ((tau y).succAbove ∘ h) := by
      rw [← Fin.cons_self_tail f, ← hy]
      congr 1
      funext j
      simp [Fin.tail, ← hh, hy]
    have hsurj : Function.Surjective h := fun z => by
      obtain ⟨i, hi⟩ := hs ((f 0).succAbove z)
      induction i using Fin.cases with
      | zero => exact absurd hi.symm (Fin.succAbove_ne _ _)
      | succ i => exact ⟨i, Fin.succAbove_right_injective (p := f 0) (by rw [hh, hi])⟩
    refine ⟨Fin.cons y h, ?_, by rw [Fin.cons_zero, Fin.tail_cons, hf]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ, Fin.cons_zero]
    refine ⟨⟨fun z => ?_, (cen_cons_tau hm y h).1 (hf ▸ hc)⟩, hsurj y⟩
    obtain ⟨i, hi⟩ := hsurj z
    exact ⟨i.succ, by simpa using hi⟩

theorem packedCount_succ {m : ℕ} (hm : 0 < m) (k : ℕ) :
    packedCount (m + 1) (k + 1) = repCount m (k + 1) + repCount m k := by
  classical
  rw [packedCount_eq, ← card_unrepeated hm k, repCount, ← Finset.card_union_of_disjoint]
  · congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  · refine Finset.disjoint_left.2 fun f h₁ h₂ => ?_
    exact (Finset.mem_filter.1 h₂).2.2 (Finset.mem_filter.1 h₁).2.2

/-- For `n ≥ 2` the row counts packed words commuting with `1` whose first letter is repeated. -/
theorem row_eq_repCount {m : ℕ} (hm : 0 < m) (k : ℕ) : row (m + 1) k = repCount m k := by
  induction k with
  | zero =>
    have : repCount m 0 = 0 := by
      rw [repCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun f _ => (f 0).elim0
    simp [row, this]
  | succ k ih => rw [row, ih, packedCount_succ hm]; push_cast; ring

theorem repCount_eq_zero {m k : ℕ} (hk : m + 1 ≤ k) : repCount m k = 0 := by
  classical
  unfold repCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨⟨hs, _⟩, j, hj⟩ := (Finset.mem_filter.1 hf).2
  have hc : m + 1 = k := le_antisymm hk (by simpa using Fintype.card_le_of_surjective f hs)
  subst hc
  exact Fin.succ_ne_zero j (Finite.injective_iff_surjective.2 hs hj)

theorem repCount_le {m : ℕ} (k : ℕ) : repCount m k ≤ packedCount (m + 1) k := by
  classical
  rw [packedCount_eq, repCount]
  exact Finset.card_le_card fun f hf => by
    simp only [Finset.mem_filter] at hf ⊢; exact ⟨hf.1, hf.2.1⟩

/-! ## The coefficients in the binomial basis -/

/-- The number `c_(n,m)(1)` of words of length `n` over `{1, …, m}` that commute with `1`. -/
noncomputable def centralizerCount (n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin n → Fin m =>
    CentralizesOne (List.ofFn fun i => (f i).val + 1)).card

/-- The definition of the coefficients in the source: `a 0, …, a (n - 1)` satisfy
`c_(n,m)(1) = ∑_(k < n) a k * C(m,k)` for every `m ≥ 1`. -/
def IsCoefficientRow (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (centralizerCount n m : ℝ) = ∑ k ∈ Finset.range n, a k * (m.choose k : ℝ)

/-- A nonempty word that commutes with `1` contains the letter `1`. -/
theorem Cen.zero_mem {n M : ℕ} (hn : 0 < n) {f : Fin n → Fin (M + 1)} (h : Cen f) :
    ∃ i, f i = 0 := by
  have h₅ : (f ⟨0, hn⟩).val + 1 ∈ wd f := mem_wd.2 ⟨_, rfl⟩
  have h₆ := h [_] (List.singleton_sublist.2 h₅) (by simp)
  obtain ⟨i, hi⟩ := mem_wd.1 (List.count_pos_iff.1 (show 0 < (wd f).count 1 by simpa using h₆))
  exact ⟨i, Fin.ext (by simpa using hi)⟩

/-- An increasing relabelling that fixes the letter `1` preserves `Cen`. -/
theorem cen_comp {n k M : ℕ} {e : Fin (k + 1) → Fin (M + 1)} (he : StrictMono e) (h0 : e 0 = 0)
    (g : Fin n → Fin (k + 1)) : Cen (e ∘ g) ↔ Cen g := by
  let φ : ℕ → ℕ := fun z => if h : z - 1 < k + 1 then (if z = 0 then 0 else (e ⟨z - 1, h⟩).val + 1)
    else z + M + 1
  have hφ : StrictMono φ := by
    intro a b hab
    have hb : b ≠ 0 := by omega
    by_cases h₂ : b - 1 < k + 1
    · have h₁ : a - 1 < k + 1 := by omega
      simp only [φ, h₁, h₂, hb, dite_true, ite_false]
      split_ifs with ha
      · omega
      · exact Nat.succ_lt_succ (he (Fin.mk_lt_mk.2 (by omega)))
    · simp only [φ, h₂, dite_false]
      split_ifs with h₁ ha
      · omega
      · have := (e ⟨a - 1, h₁⟩).isLt; omega
      · omega
  have hw : wd (e ∘ g) = (wd g).map φ := by
    rw [wd, wd, List.map_ofFn]
    congr 1
    funext i
    simp only [φ, Function.comp, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, (g i).isLt,
      dite_true]
  have h1 : φ 1 = 1 := by
    have : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
    simp [φ, this, h0]
  have h2 := List.count_map_of_injective (wd g) φ hφ.injective 1
  rw [h1] at h2
  unfold Cen
  rw [hw, incBound_map hφ, h2]

open Classical in
/-- Words whose set of letters is a given set of `k + 1` letters containing `1`. -/
theorem card_image_eq {n k M : ℕ} (T : Finset (Fin (M + 1))) (h0 : 0 ∈ T) (hT : T.card = k + 1) :
    (Finset.univ.filter fun f : Fin n → Fin (M + 1) => Cen f ∧ Finset.univ.image f = T).card =
      packedCount n (k + 1) := by
  rw [packedCount_eq]
  symm
  set e := T.orderEmbOfFin hT
  have he0 : e 0 = 0 := by
    obtain ⟨i, hi⟩ : (0 : Fin (M + 1)) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact h0
    exact le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (Fin.zero_le _)
  refine Finset.card_bij (fun g _ => e ∘ g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨(cen_comp e.strictMono he0 g).2 hg.2, ?_⟩
    rw [← Finset.image_image, Finset.image_univ_of_surjective hg.1]
    exact Finset.image_orderEmbOfFin_univ T hT
  · intro g _ g' _ h
    exact e.injective.comp_left h
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hr : ∀ i, ∃ j, e j = f i := fun i => by
      have : f i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin, ← hf.2]; simp
      exact this
    choose g hg using hr
    have hfg : e ∘ g = f := funext hg
    refine ⟨g, ?_, hfg⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j => ?_, (cen_comp e.strictMono he0 g).1 (hfg ▸ hf.1)⟩
    have : e j ∈ Finset.univ.image f := by rw [hf.2]; exact Finset.orderEmbOfFin_mem T hT j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, e.injective (by rw [hg, hi])⟩

/-- Grouping the words by their sets of letters. -/
theorem centralizerCount_succ {n : ℕ} (hn : 0 < n) (M : ℕ) : centralizerCount n (M + 1) =
    ∑ j ∈ Finset.range (M + 1), M.choose j * packedCount n (j + 1) := by
  classical
  have h₁ : centralizerCount n (M + 1) =
      (Finset.univ.filter fun f : Fin n → Fin (M + 1) => Cen f).card := by
    unfold centralizerCount
    congr 1
    ext f
    simp only [Finset.mem_filter, ← centralizesOne_wd, wd]
  let T : Finset (Fin M) → Finset (Fin (M + 1)) := fun A => insert 0 (A.map (Fin.succEmb M))
  have hcard : ∀ A, (T A).card = A.card + 1 := fun A => by
    rw [Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_map]
  have hT : ∀ (S : Finset (Fin (M + 1))) (A : Finset (Fin M)), 0 ∈ S →
      ((Finset.univ.filter fun j : Fin M => j.succ ∈ S) = A ↔ S = T A) := by
    intro S A h0
    constructor
    · rintro rfl
      ext x
      induction x using Fin.cases with
      | zero => simp [T, h0]
      | succ x => simp [T, Fin.succ_ne_zero]
    · rintro rfl
      ext x
      simp [T, Fin.succ_ne_zero]
  rw [h₁, Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin M)).powerset)
    (f := fun f => Finset.univ.filter fun j : Fin M => j.succ ∈ Finset.univ.image f)
    (fun f _ => by simp)]
  have h₂ : ∀ A ∈ (Finset.univ : Finset (Fin M)).powerset,
      ((Finset.univ.filter fun f : Fin n → Fin (M + 1) => Cen f).filter fun f =>
        (Finset.univ.filter fun j : Fin M => j.succ ∈ Finset.univ.image f) = A).card =
      packedCount n (A.card + 1) := by
    intro A _
    rw [← card_image_eq (T A) (by simp [T]) (hcard A), Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun f _ => and_congr_right fun hf => hT _ _ ?_
    obtain ⟨i, hi⟩ := hf.zero_mem hn
    exact Finset.mem_image.2 ⟨i, by simp, hi⟩
  rw [Finset.sum_congr rfl h₂,
    Finset.sum_powerset_apply_card (fun j => packedCount n (j + 1))]
  simp

theorem row_eq_zero {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) : row n k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [row_eq_repCount (by omega), repCount_eq_zero hk, Nat.cast_zero]

/-- The expansion of `c_(n,m)(1)` in the binomial basis. -/
theorem centralizerCount_eq_sum_row {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (centralizerCount n m : ℤ) = ∑ k ∈ Finset.range n, row n k * (m.choose k : ℤ) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have h₁ : ∑ k ∈ Finset.range n, row n k * ((M + 1).choose k : ℤ) =
      ∑ k ∈ Finset.range (M + 2), row n k * ((M + 1).choose k : ℤ) := by
    have hz : ∀ N, ∑ k ∈ Finset.range n, row n k * ((M + 1).choose k : ℤ) =
        ∑ k ∈ Finset.range (n + N), row n k * ((M + 1).choose k : ℤ) := fun N =>
      Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => by
        rw [row_eq_zero hn (by simpa using hk), zero_mul]
    rw [hz (M + 2)]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega)]; simp
  have h₂ : ∑ k ∈ Finset.range (M + 1), row n k * (M.choose k : ℤ) =
      ∑ k ∈ Finset.range (M + 1), row n (k + 1) * (M.choose (k + 1) : ℤ) := by
    have := Finset.sum_range_succ (fun k => row n k * (M.choose k : ℤ)) (M + 1)
    rw [Finset.sum_range_succ'] at this
    simpa [row] using this.symm
  rw [h₁, Finset.sum_range_succ', centralizerCount_succ (by omega)]
  push_cast
  simp only [row, zero_mul, add_zero, Nat.choose_succ_succ', Nat.cast_add, mul_add,
    Finset.sum_add_distrib]
  have h₃ : ∀ k, row n (k + 1) = (packedCount n (k + 1) : ℤ) - row n k := fun k => rfl
  simp only [← h₃]
  rw [← h₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [h₃]; ring

/-- Coefficients in the binomial basis are determined by the values at all large integers. -/
theorem coeff_eq_zero (n c : ℕ) (d : ℕ → ℝ)
    (h : ∀ m, c ≤ m → ∑ k ∈ Finset.range n, d k * (m.choose k : ℝ) = 0) : ∀ k < n, d k = 0 := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun k => d (k + 1)) fun m hm => by
      have a := h m hm
      have b := h (m + 1) (by omega)
      rw [Finset.sum_range_succ'] at a b
      simp only [Nat.choose_succ_succ', Nat.cast_add, mul_add, Finset.sum_add_distrib,
        Nat.choose_zero_right] at a b
      linarith
    have h₀ : d 0 = 0 := by
      have a := h c le_rfl
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k hk => by
        rw [h₁ k (Finset.mem_range.1 hk), zero_mul]] at a
      simpa using a
    intro k hk
    cases k with
    | zero => exact h₀
    | succ k => exact h₁ k (by omega)

/-- **The two descriptions of the coefficients agree.** For `n ≥ 2` the numbers
`a 0, …, a (n - 1)` satisfy `c_(n,m)(1) = ∑_(k < n) a k * C(m,k)` for all `m ≥ 1` if and only if
they are the entries of `row n`. -/
theorem isCoefficientRow_iff {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) :
    IsCoefficientRow n a ↔ ∀ k < n, a k = (row n k : ℝ) := by
  have key : ∀ m, 1 ≤ m → (centralizerCount n m : ℝ) =
      ∑ k ∈ Finset.range n, (row n k : ℝ) * (m.choose k : ℝ) := fun m hm => by
    exact_mod_cast centralizerCount_eq_sum_row hn hm
  constructor
  · intro h k hk
    refine sub_eq_zero.1 (coeff_eq_zero n 1 (fun k => a k - (row n k : ℝ)) (fun m hm => ?_) k hk)
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← h m hm, ← key m hm, sub_self]
  · intro h m hm
    rw [key m hm]
    exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

/-! ## Words with prescribed multiplicities -/

/-- The words of length `n` on `k` letters in which every letter has a multiplicity in `P`. -/
def multWords (P : ℕ → Prop) [DecidablePred P] (n k : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun f => ∀ j, P (Finset.univ.filter fun i => f i = j).card

section Multiplicities

variable (P : ℕ → Prop) [DecidablePred P]

theorem card_multWords_congr {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (h : Fintype.card α = n) (k : ℕ) :
    (Finset.univ.filter fun g : α → Fin k => ∀ j, P (Finset.univ.filter fun i => g i = j).card).card
      = (multWords P n k).card := by
  let e := Fintype.equivFinOfCardEq h
  refine Finset.card_equiv (e.arrowCongr (Equiv.refl _)) fun g => ?_
  simp only [multWords, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun j => ?_
  have : (Finset.univ.filter fun i => g i = j).card =
      (Finset.univ.filter fun i => (e.arrowCongr (Equiv.refl _)) g i = j).card :=
    Finset.card_equiv e fun i => by simp
  rw [this]

/-- The words on `k + 1` letters in which the largest letter occurs exactly at the positions in
`T`. -/
theorem card_multWords_fiber (n k : ℕ) (T : Finset (Fin n)) :
    ((multWords P n (k + 1)).filter fun f =>
      (Finset.univ.filter fun i => f i = Fin.last k) = T).card =
      if P T.card then (multWords P (n - T.card) k).card else 0 := by
  split_ifs with hP
  · rw [← card_multWords_congr P (α := {i // i ∉ T})
      (by rw [Fintype.card_subtype_compl]; simp) k]
    symm
    have hfib : ∀ (g : {i // i ∉ T} → Fin k) (j : Fin k),
        (Finset.univ.filter fun i : Fin n =>
          (if h : i ∉ T then (g ⟨i, h⟩).castSucc else Fin.last k) = j.castSucc).card =
        (Finset.univ.filter fun i => g i = j).card := by
      intro g j
      rw [← Finset.card_map (Function.Embedding.subtype fun i => i ∉ T)]
      congr 1
      ext i
      by_cases h : i ∈ T
      · simp [h, (Fin.castSucc_lt_last j).ne']
      · simp [h]
    refine Finset.card_bij
      (fun g _ i => if h : i ∉ T then (g ⟨i, h⟩).castSucc else Fin.last k) ?_ ?_ ?_
    · intro g hg
      simp only [multWords, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hT : (Finset.univ.filter fun i : Fin n =>
          (if h : i ∉ T then (g ⟨i, h⟩).castSucc else Fin.last k) = Fin.last k) = T := by
        ext i
        by_cases h : i ∈ T
        · simp [h]
        · simp [h, (Fin.castSucc_lt_last _).ne]
      refine ⟨fun j => ?_, hT⟩
      induction j using Fin.lastCases with
      | last => rwa [hT]
      | cast j => rw [hfib]; exact hg j
    · intro g _ g' _ h
      funext ⟨i, hi⟩
      have := congrFun h i
      simpa [hi] using this
    · intro f hf
      simp only [multWords, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hne : ∀ i, i ∉ T → f i ≠ Fin.last k := fun i hi h => hi (by rw [← hf.2]; simp [h])
      have hf' : (fun i => if h : i ∉ T then ((f i).castPred (hne i h)).castSucc else Fin.last k)
          = f := by
        funext i
        by_cases h : i ∈ T
        · rw [← hf.2] at h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          split_ifs <;> simp [h]
        · simp [h]
      refine ⟨fun i => (f i).castPred (hne i i.2), ?_, hf'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      rw [← hfib]
      have := hf.1 j.castSucc
      rw [← hf'] at this
      exact this
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun f hf h => hP ?_)
    rw [← h]
    exact (Finset.mem_filter.1 hf).2 _

/-- A recurrence in the number of letters, by the positions of the largest letter. -/
theorem card_multWords_succ (n k : ℕ) : (multWords P n (k + 1)).card =
    ∑ i ∈ Finset.range (n + 1), n.choose i * if P i then (multWords P (n - i) k).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin n)).powerset)
    (f := fun f => Finset.univ.filter fun i => f i = Fin.last k) (fun f _ => by simp)]
  simp_rw [card_multWords_fiber]
  rw [Finset.sum_powerset_apply_card (fun t => if P t then (multWords P (n - t) k).card else 0)]
  simp

theorem card_multWords_zero (n : ℕ) : (multWords P n 0).card = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [multWords]
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false]
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun f _ => (f 0).elim0)

/-- The number of words with multiplicities in `P`, divided by `n!`. -/
noncomputable def wt (n k : ℕ) : ℝ := ((multWords P n k).card : ℝ) / n.factorial

theorem wt_nonneg (n k : ℕ) : 0 ≤ wt P n k := by unfold wt; positivity

theorem wt_zero (n : ℕ) : wt P n 0 = if n = 0 then 1 else 0 := by
  rw [wt, card_multWords_zero]; split_ifs with h <;> simp [h]

theorem wt_succ (n k : ℕ) : wt P n (k + 1) =
    ∑ i ∈ Finset.range (n + 1), if P i then wt P (n - i) k / i.factorial else 0 := by
  rw [wt, card_multWords_succ, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs
  · have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
    have h' : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by exact_mod_cast h
    have := Nat.cast_ne_zero (R := ℝ).2 i.factorial_ne_zero
    have := Nat.cast_ne_zero (R := ℝ).2 (n - i).factorial_ne_zero
    have := Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero
    rw [wt]
    push_cast
    field_simp
    rw [← h']; ring
  · simp

end Multiplicities

/-! ### All packed words -/

theorem mem_multWords_pos {n k : ℕ} {f : Fin n → Fin k} :
    f ∈ multWords (fun i => 1 ≤ i) n k ↔ Function.Surjective f := by
  simp only [multWords, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun j => ?_
  rw [Nat.succ_le_iff, Finset.card_pos]
  simp [Finset.Nonempty]

/-- The number of packed words of length `n` on `k` letters is at most
`n! * z ^ (-n) * (exp z - 1) ^ k` for every `z > 0`. -/
theorem wt_pos_le {z : ℝ} (hz : 0 < z) (n k : ℕ) :
    wt (fun i => 1 ≤ i) n k ≤ (Real.exp z - 1) ^ k / z ^ n := by
  induction k generalizing n with
  | zero =>
    rw [wt_zero]; split_ifs with h
    · simp [h]
    · positivity
  | succ k ih =>
    have he : 0 < Real.exp z - 1 := by have := Real.add_one_lt_exp hz.ne'; linarith
    rw [wt_succ]
    calc _ ≤ ∑ i ∈ Finset.range (n + 1), (Real.exp z - 1) ^ k / z ^ n *
          (if 1 ≤ i then z ^ i / i.factorial else 0) := by
          refine Finset.sum_le_sum fun i hi => ?_
          split_ifs
          · have hi : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
            have := ih (n - i)
            have hzn : z ^ n = z ^ (n - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
            calc _ ≤ (Real.exp z - 1) ^ k / z ^ (n - i) / i.factorial := by gcongr
              _ = _ := by rw [hzn]; field_simp
          · simp
      _ = (Real.exp z - 1) ^ k / z ^ n *
          (∑ i ∈ Finset.range (n + 1), z ^ i / i.factorial - 1) := by
          rw [← Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ' _ n]
          simp
      _ ≤ (Real.exp z - 1) ^ k / z ^ n * (Real.exp z - 1) := by
          gcongr
          exact Real.sum_le_exp_of_nonneg hz.le _
      _ = _ := by rw [pow_succ]; ring

theorem packedCount_le {z : ℝ} (hz : 0 < z) (n k : ℕ) :
    (packedCount n k : ℝ) ≤ n.factorial * ((Real.exp z - 1) ^ k / z ^ n) := by
  classical
  have h : packedCount n k ≤ (multWords (fun i => 1 ≤ i) n k).card := by
    rw [packedCount_eq]
    refine Finset.card_le_card fun f hf => ?_
    exact mem_multWords_pos.2 (Finset.mem_filter.1 hf).2.1
  have h₁ := wt_pos_le hz n k
  rw [wt, div_le_iff₀ (by positivity)] at h₁
  rw [mul_comm]
  exact (Nat.cast_le.2 h).trans h₁

/-! ### Packed words with bounded multiplicities -/

/-- Multiplicities between `1` and `D`. -/
abbrev Bdd (D i : ℕ) : Prop := 1 ≤ i ∧ i ≤ D

/-- The number of packed words of length `n` with multiplicities at most `D`, divided by `n!`. -/
noncomputable def bddTotal (D n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), wt (Bdd D) n k

theorem wt_eq_zero {D n k : ℕ} (h : n < k) : wt (Bdd D) n k = 0 := by
  have : multWords (Bdd D) n k = ∅ := Finset.filter_eq_empty_iff.2 fun f _ hf => by
    have hs : Function.Surjective f := fun j => by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (hf j).1; exact ⟨i, by simpa using hi⟩
    have := Fintype.card_le_of_surjective f hs
    simp at this; omega
  simp [wt, this]

theorem sum_le_bddTotal {D n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range (n + 1), (if Bdd D i then bddTotal D (n - i) / i.factorial else 0) ≤
      bddTotal D n := by
  have h : bddTotal D n = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range n,
      (if Bdd D i then wt (Bdd D) (n - i) k / i.factorial else 0) := by
    rw [bddTotal, Finset.sum_range_succ', wt_zero, if_neg (by omega), add_zero,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => wt_succ _ _ _
  rw [h]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · rw [bddTotal, Finset.sum_div]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun k _ _ =>
      div_nonneg (wt_nonneg _ _ _) (by positivity)
    have := hi.1; omega
  · simp

theorem bddTotal_nonneg (D n : ℕ) : 0 ≤ bddTotal D n :=
  Finset.sum_nonneg fun _ _ => wt_nonneg _ _ _

theorem one_le_bddTotal {D : ℕ} (hD : 1 ≤ D) (n : ℕ) : 1 ≤ bddTotal D n := by
  induction n with
  | zero => simp [bddTotal, wt_zero]
  | succ n ih =>
    refine ih.trans (le_trans ?_ (sum_le_bddTotal (Nat.succ_pos n)))
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (a := 1)
      (f := fun i => if Bdd D i then bddTotal D (n + 1 - i) / i.factorial else 0)
      (fun i _ => ?_) (by simp))
    · simp [hD]
    · split_ifs
      · exact div_nonneg (bddTotal_nonneg _ _) (by positivity)
      · exact le_rfl

/-- If `∑_(1 ≤ i ≤ D) z ^ i / i! ≥ 1` with `0 < z ≤ 1`, then the total for length `n` is at least
`z ^ D / z ^ n`. -/
theorem le_bddTotal {D : ℕ} (hD : 1 ≤ D) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hsum : 2 ≤ ∑ i ∈ Finset.range (D + 1), z ^ i / i.factorial) (n : ℕ) :
    z ^ D / z ^ n ≤ bddTotal D n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n D with hn | hn
    · refine le_trans ?_ (one_le_bddTotal hD n)
      rw [div_le_one (by positivity)]
      exact pow_le_pow_of_le_one hz.le hz1 hn.le
    · refine le_trans ?_ (sum_le_bddTotal (by omega))
      calc z ^ D / z ^ n ≤ z ^ D / z ^ n *
            (∑ i ∈ Finset.range (D + 1), z ^ i / i.factorial - 1) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
        _ = ∑ i ∈ Finset.range (D + 1),
            (if Bdd D i then z ^ D / z ^ (n - i) / i.factorial else 0) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ' _ D]
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right]
            rw [Finset.mul_sum, if_neg (by simp), add_zero]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi : i + 1 ≤ D := by simpa using hi
            have hzn : z ^ n = z ^ (n - (i + 1)) * z ^ (i + 1) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [if_pos ⟨by omega, hi⟩, hzn]
            field_simp
        _ ≤ ∑ i ∈ Finset.range (D + 1),
            (if Bdd D i then bddTotal D (n - i) / i.factorial else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hi
            · have := hi.1
              gcongr
              exact ih (n - i) (by omega)
            · exact le_rfl
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => by
              split_ifs
              · exact div_nonneg (bddTotal_nonneg _ _) (by positivity)
              · exact le_rfl

/-! ## Few words with bounded multiplicities have a long weakly increasing subsequence -/

theorem multWords_comp_perm {P : ℕ → Prop} [DecidablePred P] {N j : ℕ} (σ : Equiv.Perm (Fin N))
    {f : Fin N → Fin j} (hf : f ∈ multWords P N j) : f ∘ σ ∈ multWords P N j := by
  simp only [multWords, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  intro a
  have : (Finset.univ.filter fun i => (f ∘ σ) i = a).card =
      (Finset.univ.filter fun i => f i = a).card := Finset.card_equiv σ fun i => by simp
  rw [this]; exact hf a

/-- A word whose multiplicities are at most `D` becomes weakly increasing on `t` given positions
for at most `D ^ t` permutations of these positions. -/
theorem card_perm_le {D N j t : ℕ} (e : Fin t ↪o Fin N) {f : Fin N → Fin j}
    (hf : f ∈ multWords (Bdd D) N j) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => Monotone ((f ∘ e) ∘ σ)).card ≤ D ^ t := by
  classical
  rcases Finset.eq_empty_or_nonempty
    (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => Monotone ((f ∘ e) ∘ σ)) with h | ⟨σ₀, h₀⟩
  · rw [h]; simp
  have h₀ := (Finset.mem_filter.1 h₀).2
  simp only [multWords, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  calc _ ≤ (Fintype.piFinset fun i : Fin t =>
        Finset.univ.filter fun x : Fin t => f (e x) = f (e (σ₀ i))).card := by
        refine Finset.card_le_card_of_injOn (fun σ => ⇑σ) (fun σ hσ => ?_)
          fun σ _ τ _ h => DFunLike.coe_injective h
        have hσ := (Finset.mem_filter.1 hσ).2
        have := Tuple.unique_monotone hσ h₀
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact fun i => congrFun this i
    _ ≤ ∏ _i : Fin t, D := by
        rw [Fintype.card_piFinset]
        refine Finset.prod_le_prod' fun i _ => le_trans ?_ (hf (f (e (σ₀ i)))).2
        exact Finset.card_le_card_of_injOn e (fun x hx => by simpa using hx) e.injective.injOn
    _ = D ^ t := by simp

theorem card_monotone_le {D N j t : ℕ} (e : Fin t ↪o Fin N) :
    t.factorial * ((multWords (Bdd D) N j).filter fun f => Monotone (f ∘ e)).card ≤
      D ^ t * (multWords (Bdd D) N j).card := by
  classical
  have h₁ : ∀ σ : Equiv.Perm (Fin t),
      ((multWords (Bdd D) N j).filter fun f => Monotone ((f ∘ e) ∘ σ)).card =
      ((multWords (Bdd D) N j).filter fun f => Monotone (f ∘ e)).card := by
    intro σ
    let σ' : Equiv.Perm (Fin N) := σ.viaEmbedding e.toEmbedding
    have hσ' : ∀ x, σ' (e x) = e (σ x) := fun x => σ.viaEmbedding_apply e.toEmbedding x
    refine Finset.card_bij (fun f _ => f ∘ σ') ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨multWords_comp_perm σ' hf.1, ?_⟩
      have : (f ∘ σ') ∘ e = (f ∘ e) ∘ σ := funext fun x => by simp [hσ']
      rw [this]; exact hf.2
    · intro f _ g _ h
      exact σ'.surjective.injective_comp_right h
    · intro f hf
      rw [Finset.mem_filter] at hf
      refine ⟨f ∘ σ'.symm, ?_, by funext x; simp⟩
      rw [Finset.mem_filter]
      refine ⟨multWords_comp_perm σ'.symm hf.1, ?_⟩
      have : ((f ∘ σ'.symm) ∘ e) ∘ σ = f ∘ e := funext fun x => by simp [← hσ']
      rw [this]; exact hf.2
  calc _ = ∑ σ : Equiv.Perm (Fin t),
        ((multWords (Bdd D) N j).filter fun f => Monotone ((f ∘ e) ∘ σ)).card := by
        simp [h₁, Fintype.card_perm]
    _ = ∑ f ∈ multWords (Bdd D) N j,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => Monotone ((f ∘ e) ∘ σ)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _f ∈ multWords (Bdd D) N j, D ^ t := Finset.sum_le_sum fun f hf => card_perm_le e hf
    _ = _ := by simp [mul_comm]

theorem card_orderEmbedding (t N : ℕ) : Fintype.card (Fin t ↪o Fin N) = N.choose t := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr Set.powersetCard.ofFinEmbEquiv,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A weakly increasing subsequence of length more than `t` gives `t` positions on which the word
is weakly increasing. -/
theorem exists_monotone_of_not_incBound {N j t : ℕ} {f : Fin N → Fin j} (h : ¬ IncBound (wd f) t) :
    ∃ e : Fin t ↪o Fin N, Monotone (f ∘ e) := by
  unfold IncBound at h
  push Not at h
  obtain ⟨s, h₁, h₂, h₃⟩ := h
  have hlen : (s.take t).length = t := by simp; omega
  have h₄ : (s.take t).Pairwise (· ≤ ·) := h₂.sublist (List.take_sublist _ _)
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1
    ((List.take_sublist t s).trans h₁)
  have hN : (wd f).length = N := by simp [wd]
  refine ⟨((Fin.castOrderIso hlen.symm).toOrderEmbedding.trans e).trans
    (Fin.castOrderIso hN).toOrderEmbedding, fun a b hab => ?_⟩
  have key : ∀ a : Fin t, (f (Fin.cast hN (e (Fin.cast hlen.symm a)))).val + 1 =
      (s.take t).get (Fin.cast hlen.symm a) := fun a => by
    rw [he]; simp [wd]; rfl
  rcases hab.lt_or_eq with hab | rfl
  · have := List.pairwise_iff_get.1 h₄ (Fin.cast hlen.symm a) (Fin.cast hlen.symm b) hab
    rw [← key, ← key] at this
    exact Fin.le_def.2 (by simpa using this)
  · exact le_rfl

open Classical in
/-- The proportion of packed words of length `N` with multiplicities at most `D` that have a weakly
increasing subsequence of length more than `t` is at most `C(N,t) * D ^ t / t!`. -/
theorem card_not_incBound_le (D N j t : ℕ) :
    t.factorial * ((multWords (Bdd D) N j).filter fun f => ¬ IncBound (wd f) t).card ≤
      N.choose t * (D ^ t * (multWords (Bdd D) N j).card) := by
  have h : ((multWords (Bdd D) N j).filter fun f => ¬ IncBound (wd f) t).card ≤
      ∑ e : Fin t ↪o Fin N, ((multWords (Bdd D) N j).filter fun f => Monotone (f ∘ e)).card := by
    refine le_trans (Finset.card_le_card fun f hf => ?_) Finset.card_biUnion_le
    rw [Finset.mem_filter] at hf
    obtain ⟨e, he⟩ := exists_monotone_of_not_incBound hf.2
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨hf.1, he⟩⟩
  calc _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = ∑ e : Fin t ↪o Fin N, t.factorial *
        ((multWords (Bdd D) N j).filter fun f => Monotone (f ∘ e)).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _e : Fin t ↪o Fin N, D ^ t * (multWords (Bdd D) N j).card :=
        Finset.sum_le_sum fun e _ => card_monotone_le e
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding, smul_eq_mul]

/-! ## Appending ones -/

/-- Raising all letters by one and appending `s` ones gives a word that commutes with `1` if no
weakly increasing subsequence is longer than `s`. -/
theorem card_incBound_le_packedCount (N j : ℕ) {s : ℕ} (hs : 1 ≤ s) (Q : Finset (Fin N → Fin j))
    (hQ : ∀ f ∈ Q, Function.Surjective f ∧ IncBound (wd f) s) :
    Q.card ≤ packedCount (N + s) (j + 1) := by
  rw [packedCount_eq]
  refine Finset.card_le_card_of_injOn
    (fun f => (Fin.append (fun i => (f i).succ) (fun _ => 0) : Fin (N + s) → Fin (j + 1)))
    (fun f hf => ?_) fun f _ g _ h => ?_
  · obtain ⟨h₁, h₂⟩ := hQ f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun x => ?_, ?_⟩
    · induction x using Fin.cases with
      | zero => exact ⟨Fin.natAdd N ⟨0, hs⟩, Fin.append_right _ _ _⟩
      | succ x =>
        obtain ⟨i, rfl⟩ := h₁ x
        exact ⟨Fin.castAdd s i, by simp⟩
    · have hw : wd (Fin.append (fun i => (f i).succ) (fun _ => 0) : Fin (N + s) → Fin (j + 1)) =
          (wd f).map (· + 1) ++ List.replicate s 1 := by
        rw [wd, List.ofFn_add]
        simp [wd, List.map_ofFn, Function.comp_def, List.ofFn_const]
      have hmem : ∀ y ∈ (wd f).map (· + 1), 2 ≤ y := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, rfl⟩ := mem_wd.1 hz
        omega
      have hc : ((wd f).map (· + 1) ++ List.replicate s 1).count 1 = s := by
        rw [List.count_append, List.count_eq_zero_of_not_mem fun h => by have := hmem 1 h; omega]
        simp
      unfold Cen
      rw [hw, hc]
      intro u h₃ h₄
      obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.1 h₃
      have hb' := hb.length_le
      rcases b.eq_nil_or_concat with rfl | ⟨b', c, rfl⟩
      · simpa using (incBound_map (φ := (· + 1)) (fun x y h => Nat.succ_lt_succ h)).2 h₂ a ha
          (by simpa using h₄)
      · have hc : c = 1 := List.eq_of_mem_replicate (hb.subset (by simp))
        have : a = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
          have := hmem x (ha.subset hx)
          have := (List.pairwise_append.1 h₄).2.2 x hx c (by simp)
          omega
        subst this
        simpa using hb'
  · funext i
    have := congrFun h (Fin.castAdd s i)
    simpa using this

/-- The number `B_n` of all packed words of length `n`, on any number of letters, that commute with
`1`. -/
noncomputable def total (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), packedCount n k

/-- If the exceptional proportion is at most one half, then half of the packed words of length `N`
with bounded multiplicities extend to packed words of length `N + s` commuting with `1`. -/
theorem half_bddTotal_le_total {D N s : ℕ} (hs : 1 ≤ s)
    (h : 2 * (N.choose s * D ^ s) ≤ s.factorial) :
    (N.factorial : ℝ) * bddTotal D N ≤ 2 * total (N + s) := by
  classical
  have h₁ : ∀ j, (multWords (Bdd D) N j).card ≤ 2 * packedCount (N + s) (j + 1) := by
    intro j
    have a := card_not_incBound_le D N j s
    have b := Finset.card_filter_add_card_filter_not (s := multWords (Bdd D) N j)
      (fun f => IncBound (wd f) s)
    have c := card_incBound_le_packedCount N j hs
      ((multWords (Bdd D) N j).filter fun f => IncBound (wd f) s) fun f hf => by
        rw [Finset.mem_filter] at hf
        refine ⟨fun x => ?_, hf.2⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.1 ((Finset.mem_filter.1 hf.1).2 x).1
        exact ⟨i, by simpa using hi⟩
    have d : 2 * ((multWords (Bdd D) N j).filter fun f => ¬ IncBound (wd f) s).card ≤
        (multWords (Bdd D) N j).card := by
      refine Nat.le_of_mul_le_mul_left ?_ s.factorial_pos
      calc _ = 2 * (s.factorial *
            ((multWords (Bdd D) N j).filter fun f => ¬ IncBound (wd f) s).card) := by ring
        _ ≤ 2 * (N.choose s * (D ^ s * (multWords (Bdd D) N j).card)) :=
            Nat.mul_le_mul_left _ a
        _ = 2 * (N.choose s * D ^ s) * (multWords (Bdd D) N j).card := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h
    omega
  have h₂ : ∑ j ∈ Finset.range (N + 1), (multWords (Bdd D) N j).card ≤ 2 * total (N + s) := by
    calc _ ≤ ∑ j ∈ Finset.range (N + 1), 2 * packedCount (N + s) (j + 1) :=
          Finset.sum_le_sum fun j _ => h₁ j
      _ = 2 * ∑ j ∈ Finset.range (N + 1), packedCount (N + s) (j + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ j ∈ Finset.range (N + s), packedCount (N + s) (j + 1) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
      _ ≤ _ := by
          rw [total, Finset.sum_range_succ']; omega
  have h₃ : (N.factorial : ℝ) * bddTotal D N =
      ((∑ j ∈ Finset.range (N + 1), (multWords (Bdd D) N j).card : ℕ) : ℝ) := by
    rw [bddTotal, Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [wt]; field_simp
  rw [h₃]
  exact_mod_cast h₂

/-! ## The lower bound for the number of packed words commuting with `1` -/

open Filter Topology Asymptotics

/-- The number of appended ones: about `4 * D * √n`. -/
def extra (D n : ℕ) : ℕ := 4 * D * (Nat.sqrt n + 1)

/-- With this number of ones the exceptional proportion is at most one half. -/
theorem two_mul_choose_le {D n N : ℕ} (hD : 1 ≤ D) (hN : N ≤ n) :
    2 * (N.choose (extra D n) * D ^ extra D n) ≤ (extra D n).factorial := by
  set s := extra D n with hs
  have hs1 : 1 ≤ s := by rw [hs, extra]; exact Nat.mul_pos (by omega) (by omega)
  have hsq : 16 * D * n ≤ s ^ 2 := by
    have h₁ : n ≤ (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt n).le
    calc 16 * D * n ≤ 16 * D ^ 2 * (Nat.sqrt n + 1) ^ 2 := by
          gcongr; exact Nat.le_self_pow (by norm_num) D
      _ = s ^ 2 := by rw [hs, extra]; ring
  have hsq' : (16 * D * n : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hsq
  have hf : (0 : ℝ) < s.factorial := by positivity
  have hfac : (s : ℝ) ^ s ≤ Real.exp 1 ^ s * s.factorial := by
    have := Real.pow_div_factorial_le_exp s (Nat.cast_nonneg s) s
    rwa [div_le_iff₀ hf, ← Real.exp_one_pow] at this
  have he : Real.exp 1 ^ 2 ≤ 8 := by
    have := Real.exp_one_lt_d9; have := Real.exp_pos 1; nlinarith
  have hc : (N.choose s : ℝ) * s.factorial ≤ (n : ℝ) ^ s := by
    have := Nat.choose_le_pow_div (α := ℝ) s N
    rw [le_div_iff₀ hf] at this
    exact this.trans (by gcongr)
  have key : 2 * ((N.choose s : ℝ) * D ^ s) * s.factorial * 8 ^ s ≤
      s.factorial * s.factorial * 8 ^ s := by
    calc 2 * ((N.choose s : ℝ) * D ^ s) * s.factorial * 8 ^ s
        = 2 * (N.choose s * s.factorial) * (8 * D) ^ s := by rw [mul_pow]; ring
      _ ≤ 2 ^ s * (n : ℝ) ^ s * (8 * D) ^ s := by
          gcongr; exact le_self_pow₀ (by norm_num) (by omega)
      _ = (16 * D * n) ^ s := by rw [← mul_pow, ← mul_pow]; ring
      _ ≤ ((s : ℝ) ^ 2) ^ s := by gcongr
      _ = ((s : ℝ) ^ s) ^ 2 := by ring
      _ ≤ (Real.exp 1 ^ s * s.factorial) ^ 2 := by gcongr
      _ = (Real.exp 1 ^ 2) ^ s * (s.factorial * s.factorial) := by ring
      _ ≤ 8 ^ s * (s.factorial * s.factorial) := by gcongr
      _ = _ := by ring
  have h₁ := le_of_mul_le_mul_right key (by positivity)
  have h₂ := le_of_mul_le_mul_right h₁ hf
  exact_mod_cast h₂

/-- The logarithmic loss in the construction is `o(n)`. -/
theorem eventually_loss_le (D : ℕ) (L : ℝ) (hL : 0 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, extra D n ≤ n ∧
      Real.log 2 + D * L + extra D n * (Real.log n + L) ≤ δ * n := by
  have o1 : ∀ c : ℝ, (fun _ : ℝ => c) =o[atTop] fun x : ℝ => x := fun c =>
    isLittleO_const_id_atTop c
  have o2 : (fun x : ℝ => √x) =o[atTop] fun x : ℝ => x := by
    have h := (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
      Real.tendsto_sqrt_atTop)) : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun x : ℝ => √x).mul_isBigO
      (isBigO_refl (fun x : ℝ => √x) atTop)
    refine h.congr' (.of_forall fun x => one_mul _) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact Real.mul_self_sqrt hx
  have o3 : Real.log =o[atTop] fun x : ℝ => x := Real.isLittleO_log_id_atTop
  have o4 : (fun x : ℝ => √x * Real.log x) =o[atTop] fun x : ℝ => x := by
    have h := (isBigO_refl (fun x : ℝ => √x) atTop).mul_isLittleO
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    refine h.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  have t₁ := ((o2.const_mul_left (4 * D)).add (o1 (4 * D))).bound one_pos
  have t₂ := (((o1 (Real.log 2 + D * L + 4 * D * L)).add (o2.const_mul_left (4 * D * L))).add
    ((o4.const_mul_left (4 * D)).add (o3.const_mul_left (4 * D)))).bound hδ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually t₁,
    tendsto_natCast_atTop_atTop.eventually t₂, eventually_ge_atTop 1] with n h₁ h₂ hn
  have hs : (extra D n : ℝ) ≤ 4 * D * (√n + 1) := by
    rw [extra]; push_cast
    have := Real.nat_sqrt_le_real_sqrt (a := n)
    gcongr
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at h₁ h₂
  have h₁ := (le_abs_self _).trans h₁
  have h₂ := (le_abs_self _).trans h₂
  constructor
  · have : (extra D n : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have : (extra D n : ℝ) * (Real.log n + L) ≤ 4 * D * (√n + 1) * (Real.log n + L) := by gcongr
    linarith

theorem factorial_le (n s : ℕ) (hs : s ≤ n) : n.factorial ≤ (n - s).factorial * n ^ s := by
  rw [← Nat.factorial_mul_descFactorial hs]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)

/-- **Lower bound.** For every `z > log 2` and all large `n`, at least `n! / z ^ n` packed words of
length `n` commute with `1`. -/
theorem eventually_le_total {z : ℝ} (hz : Real.log 2 < z) :
    ∀ᶠ n : ℕ in atTop, (n.factorial : ℝ) / z ^ n ≤ total n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hz (Real.log_two_lt_d9.trans (by norm_num :
    (0.6931471808 : ℝ) < 1)))
  have hyz := hy'.trans_le (min_le_left _ _)
  have hy1 := hy'.trans_le (min_le_right _ _)
  have hy0 := hl2.trans hy
  have hz0 := hl2.trans hz
  -- choose the bound for the multiplicities
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 2 < ∑ i ∈ Finset.range (D + 1), y ^ i / i.factorial := by
    have h₁ : 2 < Real.exp y := by rwa [Real.log_lt_iff_lt_exp (by norm_num)] at hy
    have h₂ := (NormedSpace.expSeries_div_hasSum_exp y).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h₂
    exact (((tendsto_add_atTop_iff_nat 1).2 h₂).eventually_const_lt h₁).exists
  have hD1 : 1 ≤ D := by
    by_contra h
    obtain rfl : D = 0 := by omega
    norm_num at hD
  have hL : 0 ≤ -Real.log y := by have := Real.log_neg hy0 hy1; linarith
  have hδ : 0 < Real.log z - Real.log y := sub_pos.2 (Real.log_lt_log hy0 hyz)
  filter_upwards [eventually_loss_le D _ hL hδ, eventually_ge_atTop 1] with n ⟨hsn, h⟩ hn
  set s := extra D n with hs
  have hs1 : 1 ≤ s := by rw [hs, extra]; exact Nat.mul_pos (by omega) (by omega)
  have h₁ := half_bddTotal_le_total (N := n - s) hs1 (two_mul_choose_le hD1 (Nat.sub_le n s))
  rw [Nat.sub_add_cancel hsn] at h₁
  have h₂ := le_bddTotal hD1 hy0 hy1.le hD.le (n - s)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h₃ : (n.factorial : ℝ) ≤ (n - s).factorial * (n : ℝ) ^ s := by
    exact_mod_cast factorial_le n s hsn
  have h₄ : 2 * ((n : ℝ) ^ s / z ^ n) ≤ y ^ D / y ^ (n - s) := by
    have h₅ : y ^ D / y ^ (n - s) = y ^ (D + s) / y ^ n := by
      have : y ^ n = y ^ (n - s) * y ^ s := by rw [← pow_add, Nat.sub_add_cancel hsn]
      rw [this, pow_add]; field_simp
    rw [h₅, ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast
    linarith
  have h₆ : 2 * ((n.factorial : ℝ) / z ^ n) ≤ 2 * total n := by
    calc 2 * ((n.factorial : ℝ) / z ^ n) ≤ 2 * ((n - s).factorial * (n : ℝ) ^ s / z ^ n) := by
          gcongr
      _ = (n - s).factorial * (2 * ((n : ℝ) ^ s / z ^ n)) := by ring
      _ ≤ (n - s).factorial * bddTotal D (n - s) := by gcongr; exact h₄.trans h₂
      _ ≤ _ := h₁
  linarith

/-! ## Comparison of the exponential rates -/

/-- The limiting position `1 / (2 * log 2)`. -/
noncomputable def mu : ℝ := 1 / (2 * Real.log 2)

/-- For `κ ≠ 1 / (2 log 2)` the exponent `-log z + κ log (exp z - 1)` is smaller than its value at
`log 2` for some `z` on the side of `log 2` that is needed for the tail. -/
theorem exists_rate {κ : ℝ} (h : κ ≠ mu) : ∃ z : ℝ, 0 < z ∧
    (mu < κ → Real.exp z ≤ 2) ∧ (κ < mu → 2 ≤ Real.exp z) ∧
    -Real.log z + κ * Real.log (Real.exp z - 1) < -Real.log (Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  let φ : ℝ → ℝ := fun z => -Real.log z + κ * Real.log (Real.exp z - 1)
  have hφ : φ (Real.log 2) = -Real.log (Real.log 2) := by
    simp only [φ, he]; norm_num
  have hd : HasDerivAt φ (2 * (κ - mu)) (Real.log 2) := by
    have h₁ := (Real.hasDerivAt_log hl2.ne').neg
    have h₂ := (((Real.hasDerivAt_exp (Real.log 2)).sub_const 1).log
      (by rw [he]; norm_num)).const_mul κ
    refine (h₁.add h₂).congr_deriv ?_
    rw [he, mu]; field_simp; ring
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h₁ : ∀ᶠ z in 𝓝[>] Real.log 2, slope φ (Real.log 2) z < 0 :=
      (hs.eventually_lt_const (by linarith)).filter_mono
        (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    obtain ⟨z, h₂, h₃⟩ := (h₁.and self_mem_nhdsWithin).exists
    have h₃ : Real.log 2 < z := h₃
    refine ⟨z, hl2.trans h₃, fun h => absurd h (not_lt.2 hlt.le), fun _ => ?_, ?_⟩
    · rw [← he]; exact Real.exp_le_exp.2 h₃.le
    · rw [slope_def_field, div_neg_iff] at h₂
      have : φ z < φ (Real.log 2) := by
        rcases h₂ with h | h <;> linarith
      exact hφ ▸ this
  · have h₁ : ∀ᶠ z in 𝓝[<] Real.log 2, 0 < slope φ (Real.log 2) z :=
      (hs.eventually_const_lt (by linarith)).filter_mono
        (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
    have h₀ : ∀ᶠ z in 𝓝[<] Real.log 2, 0 < z :=
      (lt_mem_nhds hl2).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, ⟨h₂, h₄⟩, h₃⟩ := ((h₁.and h₀).and self_mem_nhdsWithin).exists
    have h₃ : z < Real.log 2 := h₃
    refine ⟨z, h₄, fun _ => ?_, fun h => absurd h (not_lt.2 (le_of_lt hgt)), ?_⟩
    · rw [← he]; exact Real.exp_le_exp.2 h₃.le
    · rw [slope_def_field, div_pos_iff] at h₂
      have : φ z < φ (Real.log 2) := by
        rcases h₂ with h | h <;> linarith
      exact hφ ▸ this

/-- `k` lies on the far side of `κ * n`, seen from `n / (2 log 2)`. -/
def Outside (κ : ℝ) (n k : ℕ) : Prop := (mu < κ ∧ κ * n ≤ k) ∨ (κ < mu ∧ k ≤ κ * n)

/-- **Tail bound.** For fixed `κ` and all large `n`, every `b_(n,k)` with `k` outside is smaller
than the total divided by `2 (n + 1)`. -/
theorem eventually_tail (κ : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ k, Outside κ n k →
    2 * (n + 1) * (packedCount n k : ℝ) < total n := by
  by_cases hκ : κ = mu
  · exact .of_forall fun n k h => by
      rcases h with h | h <;> exact absurd h.1 (by simp [hκ])
  obtain ⟨z, hz, hgt, hlt, hrate⟩ := exists_rate hκ
  obtain ⟨M, hM, hM'⟩ := exists_between (show Real.log (Real.log 2) <
    -(-Real.log z + κ * Real.log (Real.exp z - 1)) by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₂ : Real.log 2 < Real.exp M := (Real.log_lt_iff_lt_exp hl2).1 hM
  set ψ := Real.log (Real.exp z - 1) with hψ
  set δ := -(-Real.log z + κ * ψ) - M with hδ
  have hδ0 : 0 < δ := by linarith
  have he : 0 < Real.exp z - 1 := by have := Real.add_one_lt_exp hz.ne'; linarith
  filter_upwards [eventually_le_total hM₂, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (8 / δ ^ 2))] with n h₁ hn hnδ k hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := packedCount_le hz n k
  have h₃ : (Real.exp z - 1) ^ k ≤ Real.exp (κ * n * ψ) := by
    rw [← Real.exp_log he, ← Real.exp_nat_mul, ← hψ]
    refine Real.exp_le_exp.2 ?_
    rcases hk with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact mul_le_mul_of_nonpos_right h'
        (Real.log_nonpos he.le (by linarith [hgt h]))
    · exact mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by linarith [hlt h]))
  have h₄ : (Real.exp z - 1) ^ k / z ^ n ≤ Real.exp (-M * n) / Real.exp (δ * n) := by
    have : z ^ n = Real.exp (n * Real.log z) := by rw [Real.exp_nat_mul, Real.exp_log hz]
    rw [this, ← Real.exp_sub]
    calc _ ≤ Real.exp (κ * n * ψ) / Real.exp (n * Real.log z) := by gcongr
      _ = _ := by rw [← Real.exp_sub, hδ]; congr 1; ring
  have h₅ : 2 * ((n : ℝ) + 1) < Real.exp (δ * n) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ δ * n by positivity)
    rw [div_lt_iff₀ (by positivity)] at hnδ
    have h₆ : 8 * (n : ℝ) ≤ n * δ ^ 2 * n := by gcongr
    have h₇ : (δ * n) ^ 2 = n * δ ^ 2 * n := by ring
    have : 0 < δ * n := by positivity
    linarith
  have h₆ : (n.factorial : ℝ) / Real.exp M ^ n = n.factorial * Real.exp (-M * n) := by
    rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  rw [h₆] at h₁
  refine lt_of_lt_of_le ?_ h₁
  have hf : (0 : ℝ) < n.factorial := by positivity
  calc 2 * ((n : ℝ) + 1) * packedCount n k
      ≤ 2 * ((n : ℝ) + 1) * (n.factorial * (Real.exp (-M * n) / Real.exp (δ * n))) := by
        gcongr; exact h₂.trans (by gcongr)
    _ = 2 * ((n : ℝ) + 1) / Real.exp (δ * n) * (n.factorial * Real.exp (-M * n)) := by ring
    _ < 1 * (n.factorial * Real.exp (-M * n)) := by
        gcongr; rwa [div_lt_one (Real.exp_pos _)]
    _ = _ := one_mul _

/-! ## Modes -/

theorem total_le_of_packed_mode {n m : ℕ} (h : ∀ k ≤ n, packedCount n k ≤ packedCount n m) :
    total n ≤ 2 * (n + 1) * packedCount n m := by
  calc total n ≤ ∑ _k ∈ Finset.range (n + 1), packedCount n m :=
        Finset.sum_le_sum fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
    _ = (n + 1) * packedCount n m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem row_nonneg {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 ≤ row n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [row_eq_repCount (by omega)]; positivity

theorem row_le_packedCount {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : row n k ≤ packedCount n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [row_eq_repCount (by omega)]; exact_mod_cast repCount_le k

theorem total_le_of_row_mode {n m : ℕ} (hn : 2 ≤ n)
    (h : ∀ k, 1 ≤ k → k < n → row n k ≤ row n m) :
    total n ≤ 2 * (n + 1) * packedCount n m := by
  have h₀ : ∀ k, row n k ≤ row n m := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact row_nonneg hn m
    rcases lt_or_ge k n with hkn | hkn
    · exact h k hk hkn
    · rw [row_eq_zero hn hkn]; exact row_nonneg hn m
  have h₁ : ∀ k, (packedCount n k : ℤ) ≤ 2 * packedCount n m := by
    intro k
    have hm := row_le_packedCount hn m
    cases k with
    | zero =>
      have : packedCount n 0 = 0 := by
        rw [packedCount_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact fun f _ => (f ⟨0, by omega⟩).elim0
      rw [this]; positivity
    | succ k =>
      have h₂ : row n (k + 1) = packedCount n (k + 1) - row n k := rfl
      have := h₀ k; have := h₀ (k + 1); linarith
  calc total n ≤ ∑ _k ∈ Finset.range (n + 1), 2 * packedCount n m :=
        Finset.sum_le_sum fun k _ => by exact_mod_cast h₁ k
    _ = _ := by simp; ring

/-- If `b_(n, w n)` is at least the total divided by `2 (n + 1)` for every `n ≥ 2`, then `w n / n`
tends to `1 / (2 log 2)`. -/
theorem tendsto_of_total_le {w : ℕ → ℕ}
    (hw : ∀ n, 2 ≤ n → total n ≤ 2 * (n + 1) * packedCount n (w n)) :
    Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 (1 / (2 * Real.log 2))) := by
  have key : ∀ κ, ∀ᶠ n : ℕ in atTop, ¬ Outside κ n (w n) ∧ 0 < (n : ℝ) := by
    intro κ
    filter_upwards [eventually_tail κ, eventually_ge_atTop 2] with n h hn
    refine ⟨fun hO => ?_, by positivity⟩
    have h₁ := h _ hO
    have h₂ : (total n : ℝ) ≤ 2 * (n + 1) * packedCount n (w n) := by exact_mod_cast hw n hn
    linarith
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [key a] with n ⟨h, hn⟩
    rw [lt_div_iff₀ hn]
    by_contra hcon
    exact h (.inr ⟨ha, not_lt.1 hcon⟩)
  · filter_upwards [key a] with n ⟨h, hn⟩
    rw [div_lt_iff₀ hn]
    by_contra hcon
    exact h (.inl ⟨ha, not_lt.1 hcon⟩)

/-- **The limiting position of the modes.** Let `u n` be a mode of the row `a_(n,0), …, a_(n,n-1)`
and `v n` a mode of `b_(n,0), …, b_(n,n)` for every `n ≥ 2`. Then `u n / n` and `v n / n` tend to
`1 / (2 log 2)`. -/
theorem every_mode_limit :
    ∀ u v : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ n → u n < n ∧ ∀ k < n, row n k ≤ row n (u n)) →
      (∀ n : ℕ, 2 ≤ n → v n ≤ n ∧ ∀ k ≤ n, packedCount n k ≤ packedCount n (v n)) →
      Filter.Tendsto (fun n : ℕ => (u n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) ∧
      Filter.Tendsto (fun n : ℕ => (v n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) :=
  fun _ _ hu hv =>
    ⟨tendsto_of_total_le fun n hn => total_le_of_row_mode hn fun k _ hk => (hu n hn).2 k hk,
      tendsto_of_total_le fun n hn => total_le_of_packed_mode (hv n hn).2⟩

/-- **The limit for the coefficients of the source.** If `a n` is the row of coefficients of
`c_(n,m)(1)` in the binomial basis for every `n ≥ 2`, and `u n` is a mode of `a n 0, …, a n (n - 1)`,
then `u n / n` tends to `1 / (2 log 2)`. -/
theorem coefficient_mode_limit (a : ℕ → ℕ → ℝ) (u : ℕ → ℕ)
    (ha : ∀ n : ℕ, 2 ≤ n → IsCoefficientRow n (a n))
    (hu : ∀ n : ℕ, 2 ≤ n → u n < n ∧ ∀ k < n, a n k ≤ a n (u n)) :
    Filter.Tendsto (fun n : ℕ => (u n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) :=
  tendsto_of_total_le fun n hn => total_le_of_row_mode hn fun k _ hk => by
    have hrow := (isCoefficientRow_iff hn (a n)).1 (ha n hn)
    have := (hu n hn).2 k hk
    rw [hrow k hk, hrow _ (hu n hn).1] at this
    exact_mod_cast this

/-- **Conjecture 7.3(d) fails for all large `n`.** From some length on, the coefficients
`a 1, …, a (n - 1)` of `c_(n,m)(1)` in the binomial basis are not all at most the coefficient with
index `⌈n / 2⌉ = (n + 1) / 2`. -/
theorem eventually_not_mode_at_half :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a : ℕ → ℝ, IsCoefficientRow n a →
      ¬ ∀ j : ℕ, 1 ≤ j → j < n → a j ≤ a ((n + 1) / 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmu : 1 / 2 < mu := by
    rw [mu, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  obtain ⟨κ, h₁, h₂⟩ := exists_between hmu
  filter_upwards [eventually_tail κ, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / (2 * κ - 1)))]
    with n h hn hnκ a ha hmode
  rw [div_lt_iff₀ (by linarith)] at hnκ
  have hrow := (isCoefficientRow_iff hn a).1 ha
  have hle := total_le_of_row_mode (m := (n + 1) / 2) hn fun k hk hkn => by
    have := hmode k hk hkn
    rw [hrow k hkn, hrow _ (show (n + 1) / 2 < n by omega)] at this
    exact_mod_cast this
  have hhalf : (((n + 1) / 2 : ℕ) : ℝ) ≤ κ * n := by
    have : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := Nat.cast_div_le
    push_cast at this
    linarith
  have h₃ := h _ (.inr ⟨h₂, hhalf⟩)
  have h₄ : (total n : ℝ) ≤ 2 * (n + 1) * packedCount n ((n + 1) / 2) := by exact_mod_cast hle
  linarith

end Prove2MePlacticCentralizerMode


theorem solution :
    ∀ u v : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ n → u n < n ∧ ∀ k < n, Prove2MePlacticCentralizerMode.row n k ≤ Prove2MePlacticCentralizerMode.row n (u n)) →
      (∀ n : ℕ, 2 ≤ n → v n ≤ n ∧ ∀ k ≤ n, Prove2MePlacticCentralizerMode.packedCount n k ≤ Prove2MePlacticCentralizerMode.packedCount n (v n)) →
      Filter.Tendsto (fun n : ℕ => (u n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) ∧
      Filter.Tendsto (fun n : ℕ => (v n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) :=
  Prove2MePlacticCentralizerMode.every_mode_limit
