import HookSingle
import HookDouble

/-!
# Equal initial rows

Apply G1 to the diagram strictly below a chosen row. The last
hooks on a sufficiently long run of equal rows would give an
interval of nongaps, inconsistent with the largest gap.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

def slab (a L : ℕ) (t : Shape) : Shape := List.replicate a L ++ t

theorem start (a L : ℕ) (t : Shape) : slab (a+1) L t = L :: slab a L t := by
  rw [slab,slab,List.replicate_succ,List.cons_append]

theorem size (a L : ℕ) (t : Shape) : (slab a L t).sum = a*L + t.sum := by
  simp [slab,List.sum_replicate]

theorem fits (a L b : ℕ) (t : Shape) (lt : b < L) :
    height (slab a L t) b = a + height t b := by
  induction a with
  | zero => simp [slab]
  | succ a ih =>
    rw [start,rise,ite_eq_left lt,ih]
    omega

variable {G : Finset ℕ} {P a k L : ℕ} {t : Shape}

private theorem interval (sem : Closed G) (u m : ℕ) (pos : 0 < u)
    (base : ∀ j, m ≤ j → j < m+u → j ∉ G) (step : u ∉ G) :
    ∀ j, m ≤ j → j ∉ G := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro h
    by_cases small : j < m+u
    · exact base j h small
    have v := sem.add (j-u) (ih _ (by omega) (by omega)) u step
    rwa [Nat.sub_add_cancel (by omega : u ≤ j)] at v

private theorem triple (sem : Closed G) (big : 3 ≤ k)
    (base : ∀ j, k+1 ≤ j → j ≤ 2*k-1 → j ∉ G) :
    ∀ j, 3*k+3 ≤ j → j ∉ G := by
  apply interval sem (k+1) _ (by omega) _ (base _ le_rfl (by omega))
  intro j low high
  let u := min (2*k-1) (j-2*(k+1))
  let v := min (2*k-1) (j-u-(k+1))
  have b : k+1 ≤ u ∧ u ≤ 2*k-1 := by unfold u; omega
  have c : k+1 ≤ v ∧ v ≤ 2*k-1 := by unfold v u; omega
  have e : k+1 ≤ j-(u+v) ∧ j-(u+v) ≤ 2*k-1 := by unfold v u; omega
  have h := sem.add (u+v) (sem.add u (base u b.1 b.2) v (base v c.1 c.2))
    _ (base _ e.1 e.2)
  rwa [Nat.add_sub_of_le (by omega : u+v ≤ j)] at h

private theorem three_four (sem : Closed G) (three : 3 ∉ G) (four : 4 ∉ G) :
    ∀ j, 6 ≤ j → j ∉ G := by
  apply interval sem 3 6 (by decide) _ three
  intro j low high
  have e : j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases e with rfl|rfl|rfl
  · exact sem.add 3 three 3 three
  · exact sem.add 3 three 4 four
  exact sem.add 4 four 4 four

theorem lower_rows (shape : (slab a L t).Pairwise (· ≥ ·))
    (bad : tally G (slab a L t) ≤ G.card) {j : ℕ} (le : j ≤ a) :
    (slab j L t).Pairwise (· ≥ ·) ∧ tally G (slab j L t) ≤ G.card := by
  have e : slab a L t = List.replicate (a-j) L ++ slab j L t := by
    rw [slab,slab,← List.append_assoc,← List.replicate_add,Nat.sub_add_cancel le]
  rw [e] at shape bad
  exact ⟨(List.pairwise_append.mp shape).2.1,(below _ _ _).trans bad⟩

private theorem line (shape : (slab a L t).Pairwise (· ≥ ·))
    (bad : tally G (slab a L t) ≤ G.card) (sem : Closed G)
    (bound : ∀ g ∈ G, g ≤ P) {j b : ℕ} (lt : j < a)
    (high : P ≤ j*L+t.sum) (hb : b < L) :
    L-b+(j+height t b) ∉ G := by
  obtain ⟨h,v⟩ := lower_rows shape bad (show j+1 ≤ a from lt)
  rw [start] at h v
  have x := clear sem bound (by rwa [size]) (List.pairwise_cons.mp h).2 v b hb
  rwa [topLength,fits j L b t hb] at x

theorem limit_run (shape : (slab a L t).Pairwise (· ≥ ·))
    (shorter : ∀ x ∈ t, x < L) (non : 0 < t.sum)
    (orientation : a+t.length ≤ L) (pos : 0 < a)
    (sem : Closed G) (mem : P ∈ G) (bound : ∀ g ∈ G, g ≤ P)
    (large : 2*P ≤ a*L+t.sum) (bad : tally G (slab a L t) ≤ G.card) :
    t.sum < P ∧ a ≤ 2 := by
  have length : 0 < t.length := List.length_pos_of_ne_nil fun h => by simp [h] at non
  have last {j} (lt : j < a) (high : P ≤ j*L+t.sum) : j+1 ∉ G := by
    have h := line shape bad sem bound lt high (show L-1 < L by omega)
    rw [height_zero _ _ (fun u hu => Nat.le_sub_one_of_lt (shorter _ hu))] at h
    rwa [show L-(L-1)+(j+0) = j+1 by omega] at h
  have small : t.sum < P := by
    by_contra! h
    exact last pos (by simpa) (contains_one sem mem)
  have ex : ∃ j, P ≤ j*L+t.sum := ⟨a,by omega⟩
  let u := Nat.find ex
  have hi : P ≤ u*L+t.sum := Nat.find_spec ex
  have notZero : u ≠ 0 := fun h => small.not_ge (by simpa [h] using hi)
  obtain ⟨k,ek⟩ : ∃ k, u = k+1 := ⟨u-1,by omega⟩
  have lo : k*L+t.sum < P := lt_of_not_ge (Nat.find_min ex (show k < u by omega))
  have ub : k+2 ≤ P := by
    have h := Nat.mul_le_mul_left k (show 1 ≤ L by omega)
    omega
  have both : 2*k+1 ≤ a := by
    by_contra! neg
    have x := Nat.mul_le_mul_right L (show a ≤ 2*k by omega)
    nlinarith
  have key (j) (l : k+2 ≤ j) (r : j ≤ a) : j ∉ G := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact last (by omega) (hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_right L (by omega)) _))
  have stop : a ≤ 2*k+2 := by
    by_contra! more
    exact interval sem (k+2) (k+2) (by omega) (fun j h g => key j h (by omega))
      (key _ le_rfl (by omega)) P ub mem
  refine ⟨small,?_⟩
  by_cases z : k = 0
  · omega
  by_cases o : k = 1
  · subst k
    rw [one_mul] at lo
    have three := key 3 (by omega) (by omega)
    have four : 4 ∉ G := by
      by_cases e : 4 ≤ a
      · exact key _ (by omega) e
      have a3 : a = 3 := by omega
      rw [a3] at large
      have h := line shape bad sem bound (by omega : 2 < a) (by omega)
        (show L-2 < L by omega)
      have few (j) (m : j ∈ t) : j ≤ L-2 := by
        have : j ≤ t.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) j m
        omega
      rwa [height_zero _ _ few,show L-(L-2)+(2+0) = 4 by omega] at h
    exact (three_four sem three four P (by omega) mem).elim
  have main : 3*(k+1)+3 ≤ P := by
    have z₁ := Nat.mul_le_mul_left k (show 2*k+2 ≤ L by omega)
    have z₂ := Nat.mul_le_mul (show 2 ≤ k by omega) (show 2 ≤ k by omega)
    nlinarith
  exact (triple (k := k+1) sem (by omega) (fun j h r => key j h (by omega)) P main mem).elim

end HookAudit.Gaps
