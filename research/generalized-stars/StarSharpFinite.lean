import StarSharpTable

/-! # Checking the small interval and propagating the final inequality -/
namespace Stars.Extras.Sharp

variable {q j h n s T U k : ℕ}

private theorem checked {E : ℕ} (st : Step q j h (h+q+j+E) s)
    (prior : T*(s*(q+j+E)+E+s^2) ≤ 1000*(s*h+(s*(q+j+E)+E)))
    (ok : checkStep q j k T U = true) : U*(s*(q+j+E)+E) ≤ 1000*(s*h+(s*(q+j+E)+E)) := by
  let X := s*(q+j+E)+E
  have ps := st.ps
  have hj := st.hj
  have heavy := st.heavy
  rw [Nat.add_sub_cancel_left, show h+q+j+E-h=q+j+E by omega] at heavy
  have cap : (E+1)*(j+1) ≤ s*(q+j-1) := by
    linarith only [Nat.mul_le_mul_right (E+1) st.width, heavy,
      congrArg (fun b => s*b) (show q+j-1+1 = q+j by omega)]
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨ku,tail⟩,cells⟩ := ok
  change U*X ≤ 1000*(s*h+X)
  change T*(X+s^2) ≤ 1000*(s*h+X) at prior
  rcases le_or_gt k s with ks | small
  · let A := (j+1)*(q+j)+(k+1)*(q+j-1)
    have mass : k*(j+1)*X ≤ A*s^2 := by
      unfold X A
      linarith only [Nat.mul_le_mul_right ((j+1)*s*(q+j)) ks,
        Nat.mul_le_mul_left (k*(s+1)) cap, Nat.mul_le_mul_right (s*(q+j-1)) ks,
        Nat.zero_le (k*(s+1)*(j+1))]
    have pos : 0 < A := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_right _ _)
    change U*A ≤ T*A+T*k*(j+1) at tail
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [Nat.mul_le_mul_right X tail, Nat.mul_le_mul_left T mass, Nat.mul_le_mul_left A prior]
  have cellOK := cells s (List.mem_range.mpr small) E
    (List.mem_range.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr cap))
  by_contra! bad
  let H := min (((U-1000)*X-1)/(1000*s)) (s*(q+j+E)/(E+1))
  have low : h ≤ H := by
    apply le_min
    · apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) ps)).mpr
      have strict : h*(1000*s) < (U-1000)*X := by
        linarith only [bad, congrArg (fun b => b*X) (Nat.sub_add_cancel ku)]
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr heavy
  unfold cell at cellOK
  rcases of_decide_eq_true cellOK with narrow | few | ⟨single,inc⟩
  · exact narrow.not_ge (st.width.trans low)
  · apply few.not_ge
    change T*(X+s^2) ≤ 1000*s*H+1000*X
    linarith only [prior, Nat.mul_le_mul_left (1000*s) low]
  have bound : (q+j+E)*j+(j+E)*h ≤ q*h := by linarith only [st.one single]
  have room : j+E ≤ q := by
    by_contra! lt
    linarith only [bound, Nat.mul_le_mul_right h lt.le, Nat.mul_pos (show 0 < q+j+E by omega) hj]
  apply inc.not_ge
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le low
  change (q+j+E)*j+(j+E)*H ≤ q*H
  rw [hb]
  linarith only [bound, Nat.mul_le_mul_right b room]

private def Lower (q j T : ℕ) : Prop :=
  ∀ {h n s}, Path q Basic j h n s → Gain T 1000 (num q j h n s) (den h s)

private theorem initial (q : ℕ) : Lower q 0 (1000+500/q) := by
  intro h n s path
  have data : Fit q 0 h n s ∧ Basic q 0 h n s := by
    cases path with
    | base fit extra | mono fit extra => exact ⟨fit,extra⟩
    | row st extra => exact ⟨st.toFit,extra⟩
  have bound := data.2 rfl
  have excess : n-(h+q+0) ≤ q*h := by rw [Nat.add_mul, one_mul] at bound; omega
  unfold Gain num den
  linarith only [Nat.mul_le_mul_left (500/q) excess, Nat.mul_le_mul_left (500/q*s) bound,
    Nat.mul_le_mul_left (500/q*q*h) data.1.ps,
    Nat.mul_le_mul_right (s*h) (Nat.div_mul_le_self 500 q)]

private theorem advance_small (hq : 1 ≤ q) (prev : Lower q j T)
    (ok : checkStep q (j+1) k T U = true) : Lower q (j+1) U := by
  intro h n s path
  generalize eq : j+1 = i at path ⊢
  induction path with
  | base => omega
  | mono fit extra child score prior ih => exact (ih eq).weaken (positive_num hq child) score
  | @row i h n s h' n' s' st extra child cut count small score prior ih =>
    subst i
    obtain ⟨E,rfl⟩ := Nat.exists_eq_add_of_le st.many
    have bound := (prev prior).weaken (u := num q (j+1) h (h+q+(j+1)+E) s)
      (v := s*h') (positive_num hq child) (by
        unfold den
        simpa only [mul_assoc, Nat.add_sub_cancel] using Nat.mul_le_mul_right h' score)
    unfold Gain num at bound ⊢
    unfold den
    rw [Nat.add_sub_cancel_left] at bound ⊢
    subst h
    linarith only [checked st (by linarith only [bound]) ok]

/-- Propagate a weighted comparison to all subsequent shifts. -/
theorem finish {G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {i K M : ℕ}
    (pm : 0 < M) (hit : ∀ {a b c}, Path q G j a b c →
      K*(q+j)*num q j a b c ≤ M*den a c)
    (path : Path q G i h n s) (start : j ≤ i) (stop : M ≤ K*(q+i)) : False := by
  have fit : Fit q i h n s := by
    cases path with
    | base fit | mono fit => exact fit
    | row step => exact step.toFit
  have bound : K*(q+i)*num q i h n s ≤ M*den h s := by
    clear fit stop
    induction path with
    | base fit extra =>
      obtain rfl : j = 0 := by omega
      exact hit (.base fit extra)
    | @mono i h n s h' n' s' fit extra child score prior ih =>
      have pos : 0 < den h' s' := Nat.mul_pos child.ps (child.ps.trans child.sh)
      refine grow pos ?_ (ih start)
      simpa only [mul_assoc] using Nat.mul_le_mul_left (K*(q+i)) score
    | @row i h n s h' n' s' st extra child cut count small score prior ih =>
      by_cases eq : i = j
      · subst i; exact hit (.row st extra child cut count small score prior)
      have pos : 0 < den h' s' := Nat.mul_pos child.ps (child.ps.trans child.sh)
      refine grow pos ?_ (ih (by omega))
      simpa only [mul_assoc] using Nat.mul_le_mul_left K (transfer st child cut count score)
  have many := fit.many
  have big : 0 < q+i := by
    by_contra! low
    rw [show q+i=0 by omega, mul_zero] at stop
    omega
  have strict : den h s < num q i h n s :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show h < n by omega) fit.ps) (Nat.le_add_right _ _)
  exact (Nat.mul_lt_mul_of_pos_left strict pm).not_ge
    ((Nat.mul_le_mul_right (num q i h n s) stop).trans bound)

private theorem chain_sound {L : List ℕ} (hq : 1 ≤ q)
    (lev : Lower q j T) (check : chainOK q j k T L = true)
    {i : ℕ} (path : Path q Basic i h n s) (hi : 2*q ≤ i) : False := by
  induction L generalizing j T with
  | nil =>
    simp only [chainOK, decide_eq_true_eq] at check
    refine finish (K := 1) (M := 3*q) (by omega) ?_ path (check.1.trans hi) (by omega)
    intro a b c prior
    have bound := lev prior
    have pos : 0 < T := by
      by_contra! nonpos
      rw [show T=0 by omega] at check
      omega
    unfold Gain at bound
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [Nat.mul_le_mul_left (3*q) bound, Nat.mul_le_mul_right (num q j a b c) check.2]
  | cons U rest ih =>
    simp only [chainOK, Bool.and_eq_true] at check
    exact ih (advance_small hq lev check.1) check.2

theorem finite (hq : 1 ≤ q) (small : q < 12)
    (path : Path q Basic j h n s) (hj : 2*q ≤ j) : False := by
  obtain ⟨k,L,ok⟩ := table hq small
  exact chain_sound hq (initial q) ok path hj

end Stars.Extras.Sharp
