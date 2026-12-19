module

public import Conjectures.MajorityTournament.Dynamic
public import Conjectures.MajorityTournament.LaneProof

/-!
# Soundness of the packed dynamic program

The invariant is one-sided. For each walk there is a field whose value
is at least the marker plus the prize of that walk. Extra states or
overestimates can only make a row check harder to pass.
-/

@[expose] public section

namespace MajorityTournament.Charge
open Lane

variable {W : ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℕ}
variable {x c n t g q v a u i : ℕ} {tie left : Bool}

private theorem k_le (p : Pattern) : p.k ≤ 3 := by
  rcases p with ⟨r,s,t⟩
  cases r <;> cases s <;> cases t <;> decide

private theorem q_le (p : Pattern) : p.q ≤ 5 := by
  unfold Pattern.q
  split_ifs <;> omega

theorem walk_size (h : Walk W x c tie left t g q v) : g ≤ 3*t ∧ q ≤ 5*t := by
  induction h with
  | start => exact ⟨by decide, by decide⟩
  | step p _ _ ih =>
    have := k_le p
    have := q_le p
    omega

theorem steps_sum (hx : x < 84) : steps x true + steps x false = 27 := by
  simp only [steps, Bool.false_eq_true, ite_true, ite_false]
  omega

private theorem steps_le (hx : x < 84) (left : Bool) : steps x left ≤ 27 := by
  have := steps_sum hx
  cases left <;> omega

private theorem price_lt (hw : WeightsOK W T) (hx : x < 84)
    (ht : t < steps x left) (p : Pattern) : p.price W x (block x left t) < 600000 := by
  have hj : block x left t < 28 := by
    unfold steps at ht
    unfold block
    split_ifs at * <;> omega
  have h0 := hw.small x hx (3*block x left t) (by omega)
  have h1 := hw.small x hx (3*block x left t+1) (by omega)
  have h2 := hw.small x hx (3*block x left t+2) (by omega)
  rcases p with ⟨r,s,b⟩
  cases r <;> cases s <;> cases b <;> simp [Pattern.price] <;> omega

private theorem gate_bound (h : bound n a u) (hu : 0 < u) (p : Pattern) :
    bound n (gate x c tie left t p a) u := by
  unfold gate
  split
  · exact upper_bound h hu _
  · exact lower_bound h hu _

private theorem gate_digit (a : ℕ) (p : Pattern) (hq : q < 136)
    (h : if left then wantL x c tie t g p else wantR x c t g p) :
    digit (gate x c tie left t p a) (ix g q) = digit a (ix g q) := by
  unfold gate
  split
  next e =>
    rw [ite_eq_left e] at h
    apply upper_digit
    unfold wantL at h
    dsimp only [ix] at h ⊢
    omega
  next e =>
    rw [ite_eq_right e] at h
    apply lower_digit
    unfold wantR at h
    dsimp only [ix] at h ⊢
    omega

private theorem merge_bound {f : Bool → ℕ} (hf : ∀ b, bound n (f b) u) (hu : u ≤ Lane.guard) :
    bound n (merge n f) u := vmax_bound (hf false) (hf true) hu

private theorem merge_digit {f : Bool → ℕ} (hf : ∀ b, bound n (f b) u) (hu : u ≤ Lane.guard)
    (hi : i < n) (b : Bool) : digit (f b) i ≤ digit (merge n f) i := by
  rw [merge, vmax_digit (hf false) (hf true) hu hi]
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem best_bound {f : Pattern → ℕ} (hf : ∀ p, bound n (f p) u) (hu : u ≤ Lane.guard) :
    bound n (best n f) u :=
  merge_bound (fun _ => merge_bound (fun _ => merge_bound (fun _ => hf _) hu) hu) hu

private theorem best_digit {f : Pattern → ℕ} (hf : ∀ p, bound n (f p) u)
    (hu : u ≤ Lane.guard) (hi : i < n) (p : Pattern) :
    digit (f p) i ≤ digit (best n f) i := by
  rcases p with ⟨r,s,b⟩
  apply le_trans _ (merge_digit (fun r => merge_bound (fun s =>
    merge_bound (fun b => hf ⟨r,s,b⟩) hu) hu) hu hi r)
  apply le_trans _ (merge_digit (fun s => merge_bound (fun b => hf ⟨r,s,b⟩) hu) hu hi s)
  exact merge_digit (fun b => hf ⟨r,s,b⟩) hu hi b

private def lim (t : ℕ) := mark + 1 + 600000*t

private theorem lim_pos (t : ℕ) : 0 < lim t := by
  unfold lim
  omega

private theorem lim_le (ht : t ≤ 27) : lim t ≤ 50000000 := by
  unfold lim mark
  omega

private theorem init_bound (hn : 0 < n) : bound n mark (lim 0) := by
  have h : mark < modulus 1 := by decide
  refine ⟨lt_of_lt_of_le h (modulus_mono hn), ?_⟩
  intro j _
  cases j with
  | zero => decide
  | succ j =>
    rw [no_high_digit h (by omega : 1 ≤ j+1)]
    exact lim_pos _

private theorem option_bound (hw : WeightsOK W T) (hx : x < 84)
    (ht : t < steps x left) (ha : bound n a (lim t)) (p : Pattern) :
    bound n (optionValue W x c tie left n t a p) (lim (t+1)) := by
  have hm := steps_le hx left
  have hu := lim_le (by omega : t ≤ 27)
  have hl := shift_bound (gate_bound (x := x) (c := c) (tie := tie) (left := left)
    (t := t) ha (lim_pos t) p) (lim_pos t) (ix p.k p.q)
  have hr := rep_bound n (price_lt hw hx ht p) (by decide)
  rw [show lim (t+1) = lim t + 600000 by unfold lim; omega]
  exact add_bound hl hr (by unfold base; omega)

private theorem dp_bound (hw : WeightsOK W T) (hx : x < 84)
    (hn : 0 < n) (ht : t ≤ steps x left) : bound n (dp W x c tie left n t) (lim t) := by
  induction t with
  | zero => exact init_bound hn
  | succ t ih =>
    have hm := steps_le hx left
    have hu := lim_le (by omega : t+1 ≤ 27)
    rw [dp]
    exact best_bound (fun p => option_bound hw hx ht (ih (by omega)) p)
      (by unfold Lane.guard; omega)

private theorem option_digit (hw : WeightsOK W T) (hx : x < 84)
    (ht : t < steps x left) (ha : bound n a (lim t)) (p : Pattern)
    (hi : ix (g+p.k) (q+p.q) < n) (hq : q < 136)
    (h : if left then wantL x c tie t g p else wantR x c t g p) :
    digit (optionValue W x c tie left n t a p) (ix (g+p.k) (q+p.q)) =
      digit a (ix g q) + p.price W x (block x left t) := by
  have hm := steps_le hx left
  have hu := lim_le (by omega : t ≤ 27)
  have hl := shift_bound (gate_bound (x := x) (c := c) (tie := tie) (left := left)
    (t := t) ha (lim_pos t) p) (lim_pos t) (ix p.k p.q)
  have hr := rep_bound n (price_lt hw hx ht p) (by decide)
  have he : ix (g+p.k) (q+p.q) = ix g q + ix p.k p.q := by unfold ix; omega
  rw [optionValue, add_digit hl hr (by unfold base; omega) hi,
    shift_digit _ hi (by omega : ix p.k p.q ≤ ix (g+p.k) (q+p.q)),
    rep_digit (lt_of_lt_of_le (price_lt hw hx ht p) (by decide)) hi, he,
    Nat.add_sub_cancel, gate_digit a p hq h]

private theorem dp_digit (hw : WeightsOK W T) (hx : x < 84)
    (w : Walk W x c tie left t g q v) (ht : t ≤ steps x left)
    (hn : span t ≤ n) : mark + v ≤ digit (dp W x c tie left n t) (ix g q) := by
  have hm := steps_le hx left
  induction w with
  | start =>
    rw [dp]
    decide
  | @step t g q v p w pass ih =>
    obtain ⟨hg,hq⟩ := walk_size w
    have hh := k_le p
    have hk := q_le p
    unfold span at hn
    have hi : ix (g+p.k) (q+p.q) < n := by unfold ix; omega
    have ha := dp_bound (c := c) (tie := tie) hw hx (by omega : 0 < n)
      (by omega : t ≤ steps x left)
    have hu := lim_le (by omega : t+1 ≤ 27)
    rw [dp]
    refine le_trans ?_ (best_digit (fun b => option_bound (c := c) (tie := tie)
      hw hx ht ha b) (by unfold Lane.guard; omega) hi p)
    rw [option_digit hw hx ht ha p hi (by omega) pass, ← Nat.add_assoc]
    exact Nat.add_le_add_right (ih (by omega) (by unfold span; omega)) _

theorem side_ok (hw : WeightsOK W T) (hx : x < 84)
    (w : Walk W x c tie left (steps x left) g q v) :
    bound (span (steps x left)) (side W x c tie left) 50000000 ∧
    ix g q < span (steps x left) ∧
    mark + v ≤ digit (side W x c tie left) (ix g q) := by
  have h := dp_bound (c := c) (tie := tie) hw hx (by unfold span; omega :
    0 < span (steps x left)) (le_refl (steps x left))
  obtain ⟨hg,hq⟩ := walk_size w
  exact ⟨⟨h.1, fun _ hi => lt_of_lt_of_le (h.2 _ hi) (lim_le (steps_le hx left))⟩,
    by unfold ix span; omega, dp_digit hw hx w le_rfl le_rfl⟩

end MajorityTournament.Charge
