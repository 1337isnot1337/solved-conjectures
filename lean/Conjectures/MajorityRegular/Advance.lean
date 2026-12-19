module

public import Conjectures.MajorityRegular.Certificate

/-!
# Extending a weighted crossing certificate by two degrees

An additional mark handles one additional success. The extreme row
also needs one more unmarked position. Increasing the number of trials
does not increase the product of this number with the maximum transfer.
-/

@[expose] public section

namespace RegularMajority
open Finset
noncomputable section

theorem layer_up {n s : ℕ} (hn : n ≤ 2*s) :
    layer (n+1) (s+1) ≤ 2 * layer n s := by
  have h : (n+1).choose (s+1) ≤ 2 * n.choose s := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s+1 by omega)
    rw [← Nat.add_one_mul_choose_eq]
    calc
      _ ≤ (2*(s+1)) * n.choose s := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  unfold layer
  rw [Nat.add_sub_add_right,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem layer_last (s : ℕ) :
    layer (2*s+2) (s+1) ≤ 8 * layer (2*s) s := by
  have h : layer (2*s+2) (s+1) = 4 * layer (2*s+1) (s+1) := by
    unfold layer
    rw [show 2*s+2 = 2*s+1+1 by rfl,Nat.choose_succ_succ',Nat.choose_symm_half,
      show 2*s+1+1-(s+1) = 2*s+1-(s+1)+1 by omega,pow_succ]
    ring
  have step := layer_up (s := s) (n := 2*s) le_rfl
  omega

theorem ways_raise (n q : ℕ) : ways (n+1) (q+1) ≤ 3 * ways n q := by
  have h := ways_split n q
  rw [ways]
  omega

theorem ways_last {s : ℕ} (hs : 1 ≤ s) :
    ways (2*s+2) (s+2) ≤ 9 * ways (2*s) (s+1) := by
  have h : layer (2*s) s ≤ 4 * layer (2*s) (s+1) := by
    have h' : (2*s).choose s ≤ 2 * (2*s).choose (s+1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < s+1 by omega)
      rw [mul_assoc,Nat.choose_succ_right_eq,show 2*s-s = s by omega]
      calc
        _ ≤ (2*s).choose s * (2*s) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    unfold layer
    rw [show 2*s-s = 2*s-(s+1)+1 by omega,pow_succ]
    refine (Nat.mul_le_mul_right _ h').trans ?_
    exact le_of_eq (by ring)
  have a := ways_split (2*s) s
  have b := ways_split (2*s) (s+1)
  have step (i j : ℕ) : ways (i+1) (j+1) = ways i j + 2*ways i (j+1) := by rw [ways]
  rw [step (2*s+1) (s+1),step (2*s) s,step (2*s) (s+1)]
  omega

def nextFlow (n r : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => if j < r then (1 + j * (2 * nextFlow n r j)) / (↑(n+1-j : ℕ) : ℝ) else 0

lemma grow_shift {n r : ℕ} {g : ℕ → ℝ} {H : ℝ} (h : Shift n r g H) (hr : r ≤ n) :
    ∃ g' H', Shift (n+1) r g' H' ∧ (((n+1 : ℕ) : ℝ) * H' = n * H) := by
  let N := ((n+1 : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hz (j : ℕ) : 0 ≤ nextFlow n r j ∧ N * nextFlow n r j ≤ n * g j := by
    induction j with
    | zero =>
      rw [nextFlow,mul_zero]
      exact ⟨le_rfl,mul_nonneg (by positivity) (h.bounds _).1⟩
    | succ j ih =>
      rw [nextFlow]
      split
      next hj =>
        have hjn : j < n := hj.trans_le hr
        have hd : (0:ℝ) < ((n+1-j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n+1-j)
        have e : ((n-j : ℕ) : ℝ) * g (j+1) = 1 + j * (2 * g j) := by
          have e := h.below j hj
          unfold rate at e
          linarith only [e]
        have nn := ih.1
        refine ⟨by positivity,?_⟩
        rw [← mul_div_assoc,div_le_iff₀ hd]
        rw [show n+1-j = n-j+1 by omega, Nat.cast_add, Nat.cast_one]
        have hge : 1 ≤ (n:ℝ) * g (j+1) := by
          have a := (h.bounds j).1
          have b := (h.bounds (j+1)).1
          have ht : (0:ℝ) ≤ (j:ℝ) * (2 * g j) := by positivity
          refine (le_add_of_nonneg_right ht).trans ?_
          rw [← e]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n j) b
        have hmul := mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (α := ℝ) j)
        have he := congrArg (fun t : ℝ => (n:ℝ)*t) e
        have ha : N = (n:ℝ)+1 := by simp [N]
        linarith only [ha,hge,hmul,he]
      next =>
        rw [mul_zero]
        exact ⟨le_rfl,mul_nonneg (by positivity) (h.bounds _).1⟩
  refine ⟨nextFlow n r, (n:ℝ) * H / N, ⟨?_,?_,?_⟩,?_⟩
  · intro j
    refine ⟨(hz j).1,(le_div_iff₀ hN).mpr ?_⟩
    rw [mul_comm]
    exact (hz j).2.trans (mul_le_mul_of_nonneg_left (h.bounds j).2 (by positivity))
  · intro j hj
    have hd : (0:ℝ) < ((n+1-j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n+1-j)
    unfold rate
    rw [nextFlow, ite_eq_left hj, mul_neg, mul_div_cancel₀ _ hd.ne']
    ring
  · intro j hj
    cases j with
    | zero => omega
    | succ j => rw [nextFlow,ite_eq_right (by omega)]
  · exact mul_div_cancel₀ _ hN.ne'

def cap (s : ℕ) : ℝ := (1634/10^5) / ((2*s+2 : ℕ) : ℝ)

lemma cap_price (s : ℕ) :
    (1/(1-X85))^2 * (1+cap s/(1-X85))^(2*(2*s+2)) ≤ L85 := by
  have hx : 0 < 1-X85 := by norm_num [X85]
  have hy : 0 ≤ cap s := by unfold cap; positivity
  have h := cost_power _ _ hx hy (2*s+2)
  have hc : ((2*s+2 : ℕ) : ℝ)*cap s = 1634/10^5 := by
    unfold cap
    field_simp
  rw [hc] at h
  rw [mul_comm 2 (2*s+2), pow_mul, ← mul_pow]
  have he : 1/(1-X85)*(1+cap s/(1-X85))^(2*s+2) ≤ 1/(1-X85-1634/10^5) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hx (by norm_num [X85]),one_mul,mul_comm]
    exact h
  refine le_trans (pow_le_pow_left₀ (by positivity) he 2) ?_
  norm_num [X85,L85]

lemma level_raise (m s : ℕ) :
    3 * levelCount m s ≤ levelCount (m+1) (s+1) := by
  have h : (ways (m+1) (s+1+1) : ℝ) ≤ 3 * ways m (s+1) := by
    exact_mod_cast ways_raise m (s+1)
  unfold levelCount
  rw [pow_succ]
  linarith only [h]

lemma level_last {s : ℕ} (hs : 1 ≤ s) :
    9 * levelCount (2*s) s ≤ levelCount (2*s+2) (s+1) := by
  have h : (ways (2*s+2) (s+2) : ℝ) ≤ 9 * ways (2*s) (s+1) := by
    exact_mod_cast ways_last hs
  unfold levelCount
  rw [pow_add]
  linarith only [h]

lemma row_raise {m m' s d : ℕ} {a b z u : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (h : (layer m s : ℝ) * ((1 + u*(L85-1)) * L85^(2+d)) ≤ 9 * levelCount m s * z)
    (h1 : (layer m' (s+1) : ℝ) ≤ a * layer m s)
    (h2 : b * levelCount m s ≤ levelCount m' (s+1)) :
    (layer m' (s+1) : ℝ) * ((1 + u*(L85-1)) * L85^(2+(d+1))) ≤
      9 * levelCount m' (s+1) * (a*L85/b*z) := by
  have hl : 0 < L85 := by unfold L85; positivity
  have hp : 0 < L85-1 := by norm_num [L85]
  rw [← add_assoc,pow_succ]
  calc
    _ ≤ a * layer m s * ((1 + u*(L85-1)) * (L85^(2+d)*L85)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (layer m s * ((1 + u*(L85-1)) * L85^(2+d))) * (a*L85) := by ring
    _ ≤ (9 * levelCount m s * z) * (a*L85) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 9 * (b * levelCount m s) * (a*L85/b*z) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)

def raised (s : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 2*s+2 then 8*L85/9*w (2*s) else if m = 0 then 0 else 2*L85/3*w (m-1)

theorem raised_first {s m : ℕ} {w : ℕ → ℝ} (hm : m ≤ 2*s) :
    raised s w (m+1) = 2*L85/3*w m := by
  simp [raised,show m ≠ 2*s+1 by omega]

theorem cap_bound {s : ℕ} (hs : 42 ≤ s) : cap s ≤ 1900/10^7 := by
  have h : (42:ℝ) ≤ s := by exact_mod_cast hs
  unfold cap
  push_cast
  field_simp
  linarith

theorem cap_step {s : ℕ} (hs : 42 ≤ s) : 8*L85/9*cap s ≤ cap (s+1) := by
  have h : (42:ℝ) ≤ s := by exact_mod_cast hs
  unfold cap L85
  push_cast
  field_simp
  linarith

theorem grow_budget {s : ℕ} {w : ℕ → ℝ} (hs : 42 ≤ s) (c : Budget s (2*s+2) w X85 (cap s) L85) :
    Budget (s+1) (2*(s+1)+2) (raised s w) X85 (cap (s+1)) L85 := by
  have hl : 0 < L85 := by unfold L85; positivity
  have last : raised s w (2*s+2) = 8*L85/9*w (2*s) := by simp [raised]
  refine ⟨⟨c.nx, by unfold cap; positivity, c.small, c.large, cap_price _, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    have h1 := c.nn (2*s)
    have h2 := c.nn (m-1)
    unfold raised
    split_ifs <;> positivity
  · rw [show 2*(s+1)+1 = 2*s+2+1 by omega,sum_range_succ,last,sum_range_succ']
    have none : raised s w 0 = 0 := by simp [raised]
    have total : ∑ m ∈ range (2*s+1), raised s w (m+1) =
        2*L85/3 * ∑ m ∈ range (2*s+1), w m := by
      rw [mul_sum]
      exact sum_congr rfl fun m hm => raised_first (Nat.le_of_lt_succ (mem_range.mp hm))
    rw [total,none,add_zero]
    refine (add_le_add (mul_le_mul_of_nonneg_left c.total (by positivity))
      (mul_le_mul_of_nonneg_left ((c.largest (2*s) le_rfl).trans (cap_bound hs))
        (by positivity))).trans ?_
    norm_num [L85,X85]
  · intro m hm
    refine le_trans ?_ (cap_step hs)
    by_cases he : m = 2*s+2
    · rw [he,last]
      exact mul_le_mul_of_nonneg_left (c.largest _ le_rfl) (by positivity)
    unfold raised
    rw [ite_eq_right he]
    split
    · unfold cap; positivity
    · exact mul_le_mul (by norm_num [L85]) (c.largest _ (by omega)) (c.nn _) (by positivity)
  · intro m hm hm'
    by_cases he : m = 2*s+2
    · obtain ⟨pos,d,hd,g,H,p,hc⟩ := c.count (2*s) (by omega) le_rfl
      rw [he,last]
      have hr := level_last (show 1 ≤ s by omega)
      obtain ⟨g',H',p',eq⟩ := grow_shift p (by omega)
      refine ⟨lt_of_lt_of_le (by positivity) hr,d+1,by omega,g',H',?_,?_⟩
      · rw [show 2*s+2-(d+1) = 2*s-d+1 by omega, Nat.add_sub_add_right]
        exact p'
      rw [show 2*s+2-(d+1) = 2*s-d+1 by omega,eq]
      have hH := (p.bounds 0).1.trans (p.bounds 0).2
      exact row_raise (by norm_num) (by norm_num) (c.nn _) (by positivity) hc
        (by exact_mod_cast layer_last s) hr
    cases m with
    | zero => omega
    | succ m =>
      have hx : m ≤ 2*s := by omega
      obtain ⟨pos,d,hd,g,H,p,hc⟩ := c.count m (by omega) hx
      have hr := level_raise m s
      refine ⟨lt_of_lt_of_le (by positivity) hr,d+1,by omega,g,H,?_,?_⟩
      · rw [Nat.add_sub_add_right,Nat.add_sub_add_right]
        exact p
      rw [Nat.add_sub_add_right,raised_first hx]
      have hH := (p.bounds 0).1.trans (p.bounds 0).2
      exact row_raise (by norm_num) (by norm_num) (c.nn _) (by positivity) hc
        (by exact_mod_cast layer_up hx) hr

theorem all_budgets {s : ℕ} (hs : 42 ≤ s) :
    ∃ w, Budget s (2*s+2) w X85 (cap s) L85 := by
  induction s, hs using Nat.le_induction with
  | base =>
    have eq : cap 42 = Y85 := by norm_num [cap,Y85]
    rw [eq]
    exact ⟨_,budget85⟩
  | succ s hs ih =>
    obtain ⟨w,c⟩ := ih
    exact ⟨_,grow_budget hs c⟩

end
end RegularMajority
