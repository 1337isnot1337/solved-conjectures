import Conjectures.GorensteinHilbertMinima.LowerValues

/-!
# The Hilbert function of the coefficient ring

The monomials outside the ideal `(x ^ 3) + x ^ 2 y_t ^ (c - 3) (y_1, …, y_t)` are, in each degree,
an initial segment in colexicographic order. Their number is a sum of blocks: `blk vs f n` adds the
numbers of monomials of the degrees `n, n - 1, …` in the numbers of variables listed in `vs`, and
then the value of `f` in the remaining degree. The functions `shad` and `growth` of Macaulay's
theorem act on such sums block by block.
-/

namespace ZanelloGorensteinInterval

open GorensteinHilbertMinima (shad growth divs mc_succ shad_step_le shad_mc growth_step_le growth_mc
  mc_mono shad_mono divs_mono shad_succ_le divs_zero_left)

/-- The number of monomials of degree `l` in `v` variables. -/
local notation "mc" => Nat.multichoose

/-- A sum of blocks of monomials. -/
def blk : List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], f, n => f n
  | _ :: _, _, 0 => 1
  | v :: vs, f, n + 1 => mc v (n + 1) + blk vs f n

theorem mc_zero (v : ℕ) : mc v 0 = 1 := Nat.multichoose_zero_right v

theorem blk_zero {vs : List ℕ} {f : ℕ → ℕ} (h : f 0 = 1) : blk vs f 0 = 1 := by
  cases vs <;> simp [blk, h]

theorem blk_le {m E : ℕ} {f : ℕ → ℕ} (hf : ∀ n ≤ E, f n ≤ mc (m + 1) n) :
    ∀ {vs : List ℕ}, (∀ v ∈ vs, v ≤ m) → ∀ n ≤ E + vs.length, blk vs f n ≤ mc (m + 1) n
  | [], _, n, hn => hf n hn
  | _ :: _, _, 0, _ => by rw [mc_zero]; exact le_rfl
  | v :: vs, h, n + 1, hn => by
    rw [blk, mc_succ]
    have h1 := blk_le hf (vs := vs) (fun w hw => h w (List.mem_cons_of_mem _ hw)) n
      (by simp only [List.length_cons] at hn; omega)
    have h2 := mc_mono (h v List.mem_cons_self) (n + 1)
    omega

/-- The shadow of a sum of blocks. -/
theorem shad_blk {E : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 1) (hs : ∀ n < E, shad n (f (n + 1)) = f n) :
    ∀ {vs : List ℕ}, vs.Pairwise (· ≥ ·) → (∀ v ∈ vs, ∀ n ≤ E, f n ≤ mc (v + 1) n) →
      ∀ n < E + vs.length, shad n (blk vs f (n + 1)) = blk vs f n
  | [], _, _, n, hn => hs n hn
  | v :: vs, _, _, 0, _ => by
    rw [blk, blk, blk_zero h0, shad]
    omega
  | v :: vs, hp, hle, n + 1, hn => by
    rw [List.pairwise_cons] at hp
    simp only [List.length_cons] at hn
    have h1 := blk_le (hle v List.mem_cons_self) hp.1 (n + 1) (by omega)
    rw [blk, shad_step_le h1, blk,
      shad_blk h0 hs hp.2 (fun w hw => hle w (List.mem_cons_of_mem _ hw)) n (by omega)]

/-- The growth of a sum of blocks, after all blocks have positive degree. -/
theorem growth_blk {w : ℕ} : ∀ {vs : List ℕ}, vs.Pairwise (· ≥ ·) → (∀ v ∈ vs, w ≤ v + 1) →
    ∀ n, vs.length ≤ n → growth (n + 1) (blk vs (mc w) (n + 1)) = blk vs (mc w) (n + 2)
  | [], _, _, n, _ => growth_mc n w
  | v :: vs, _, _, 0, hn => by simp at hn
  | v :: vs, hp, hle, n + 1, hn => by
    rw [List.pairwise_cons] at hp
    have h1 := blk_le (E := n + 1) (f := mc w) (fun n _ => mc_mono (hle v List.mem_cons_self) n)
      hp.1 (n + 1) (by omega)
    rw [blk, growth_step_le h1, blk, growth_blk hp.2
      (fun w hw => hle w (List.mem_cons_of_mem _ hw)) n (by simpa using hn)]

/-- One more variable in every block. -/
theorem blk_map_succ (w : ℕ) : ∀ (vs : List ℕ) (n : ℕ),
    blk (vs.map (· + 1)) (mc (w + 1)) (n + 1) =
      blk vs (mc w) (n + 1) + blk (vs.map (· + 1)) (mc (w + 1)) n
  | [], n => mc_succ w n
  | v :: vs, 0 => by
    rw [List.map_cons, blk, blk, blk, blk_zero (mc_zero _), blk_zero (mc_zero _), mc_succ, mc_zero]
  | v :: vs, n + 1 => by
    rw [List.map_cons, blk, blk, blk, blk_map_succ w vs n, mc_succ]
    omega

/-- The value depends on the last function only at zero as long as not all blocks are used. -/
theorem blk_congr {f g : ℕ → ℕ} (h : f 0 = g 0) : ∀ {vs : List ℕ} (n : ℕ), n ≤ vs.length →
    blk vs f n = blk vs g n
  | [], n, hn => by
    obtain rfl : n = 0 := by simpa using hn
    exact h
  | _ :: _, 0, _ => rfl
  | v :: vs, n + 1, hn => by rw [blk, blk, blk_congr h n (by simpa using hn)]

theorem divs_eq {x : ℕ → ℕ} {E : ℕ} (hx : ∀ n < E, shad n (x (n + 1)) = x n) (l : ℕ) :
    ∀ n, l + n ≤ E → divs l n (x (l + n)) = x l
  | 0, _ => rfl
  | n + 1, h => by rw [divs, ← Nat.add_assoc, hx _ (by omega), divs_eq hx l n (by omega)]

/-- The numbers of variables in the blocks of the coefficient ring. -/
def sizes (r t c : ℕ) : List ℕ := [r + t, r + t] ++ List.replicate (c - 3) (r + t - 1)

/-- `C_j`, the Hilbert function of the coefficient ring in degree `j`. -/
def coeffDim (r t c j : ℕ) : ℕ := blk (sizes r t c) (mc r) j

theorem length_sizes {r t c : ℕ} (hc : 3 ≤ c) : (sizes r t c).length = c - 1 := by
  simp only [sizes, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

theorem mem_sizes {r t c v : ℕ} (h : v ∈ sizes r t c) : v = r + t ∨ v = r + t - 1 := by
  rcases List.mem_append.1 h with h | h
  · left; simpa using h
  · right; exact List.eq_of_mem_replicate h

theorem pairwise_sizes (r t c : ℕ) : (sizes r t c).Pairwise (· ≥ ·) := by
  rw [sizes, List.pairwise_append]
  refine ⟨by simp, List.pairwise_replicate.2 (Or.inr le_rfl), fun a ha b hb => ?_⟩
  have h1 : a = r + t := by simpa using ha
  have h2 := List.eq_of_mem_replicate hb
  omega

theorem coeffDim_zero (r t c : ℕ) : coeffDim r t c 0 = 1 := rfl

theorem coeffDim_one (r t c : ℕ) : coeffDim r t c 1 = r + t + 1 := by
  simp [coeffDim, sizes, blk, Nat.multichoose_one_right]

/-- The coefficient ring grows as fast as possible from degree `c` on. -/
theorem growth_coeffDim {r t c l : ℕ} (hc : 3 ≤ c) (ht : 1 ≤ t) (hl : c ≤ l) :
    growth l (coeffDim r t c l) = coeffDim r t c (l + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  refine growth_blk (pairwise_sizes r t c) (fun v hv => ?_) n (by rw [length_sizes hc]; omega)
  have := mem_sizes hv
  omega

theorem shad_coeffDim {r t c : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (n : ℕ) :
    shad n (coeffDim r t c (n + 1)) = coeffDim r t c n := by
  refine shad_blk (E := n + 1) (mc_zero _) (fun m _ => ?_) (pairwise_sizes r t c)
    (fun v hv m _ => mc_mono (by have := mem_sizes hv; omega) m) n (by omega)
  cases m with
  | zero =>
    rw [shad, Nat.multichoose_one_right, mc_zero]
    omega
  | succ m => exact shad_mc m r

/-- Monomials without the first variable. -/
theorem coeffDim_succ {r t c : ℕ} (ht : 1 ≤ t) (n : ℕ) : coeffDim (r + 1) t c (n + 1) =
    coeffDim r t c (n + 1) + coeffDim (r + 1) t c n := by
  have h : sizes (r + 1) t c = (sizes r t c).map (· + 1) := by
    simp only [sizes, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
    rw [show r + 1 + t = r + t + 1 by omega, show r + t + 1 - 1 = r + t - 1 + 1 by omega]
  rw [coeffDim, coeffDim, coeffDim, h]
  exact blk_map_succ r _ n

theorem sum_coeffDim {r t c : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), coeffDim r t c a = coeffDim (r + 1) t c n := by
  induction n with
  | zero => simp [coeffDim_zero]
  | succ n ih => rw [Finset.sum_range_succ, ih, coeffDim_succ ht, add_comm]

theorem divs_coeffDim {r t c l n : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    divs l n (coeffDim r t c (l + n)) = coeffDim r t c l :=
  divs_eq (E := l + n) (fun m _ => shad_coeffDim hr ht m) l n le_rfl

theorem shad_le_self (l s : ℕ) : shad l s ≤ s := by
  induction s with
  | zero => rw [GorensteinHilbertMinima.shad_zero]
  | succ s ih =>
    have := shad_succ_le l s
    omega

theorem divs_le_self (l : ℕ) : ∀ n s, divs l n s ≤ s
  | 0, _ => le_rfl
  | n + 1, _ => (divs_le_self l n _).trans (shad_le_self _ _)

theorem divs_succ_le (l : ℕ) : ∀ n s, divs l n (s + 1) ≤ divs l n s + 1
  | 0, _ => le_rfl
  | n + 1, s => (divs_mono l n (shad_succ_le _ s)).trans (divs_succ_le l n _)

/-- Removing the last monomial of degree `c + E` does not remove a quadratic divisor. -/
theorem divs_two_pred {r t c m : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hc : 3 ≤ c) (hm : 1 ≤ m) :
    divs 2 (c - 1 + m - 2) (coeffDim r t c (c - 1 + m) - 1) = coeffDim r t c 2 := by
  let f : ℕ → ℕ := fun n => divs n (m - n) (mc r m - 1)
  have h2 : 2 ≤ mc r m := by
    have h3 := mc_mono hr m
    have h4 : mc 2 m = m + 1 := by rw [Nat.multichoose_two]
    omega
  have hf0 : f 0 = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact divs_zero_left (by omega) _
  have hf : ∀ n < m, shad n (f (n + 1)) = f n := fun n hn => by
    have := GorensteinHilbertMinima.shad_divs n (m - (n + 1)) (mc r m - 1)
    rwa [show m - (n + 1) + 1 = m - n by omega] at this
  have hfr : ∀ n ≤ m, f n ≤ mc r n := fun n hn => by
    have h3 : divs n (m - n) (mc r (n + (m - n))) = mc r n := by
      refine divs_eq (x := mc r) (E := m) (fun a _ => ?_) n (m - n) (by omega)
      cases a with
      | zero => rw [shad, Nat.multichoose_one_right, mc_zero]; omega
      | succ a => exact shad_mc a r
    rw [Nat.add_sub_cancel' hn] at h3
    rw [← h3]
    exact divs_mono _ _ (Nat.sub_le _ _)
  have hlen := length_sizes (r := r) (t := t) hc
  have h3 : blk (sizes r t c) f (c - 1 + m) = coeffDim r t c (c - 1 + m) - 1 := by
    have h4 : ∀ (vs : List ℕ) , blk vs f (m + vs.length) + 1 = blk vs (mc r) (m + vs.length) := by
      intro vs
      induction vs with
      | nil =>
        have : f m = mc r m - 1 := by simp only [f, Nat.sub_self]; rfl
        simp only [blk, List.length_nil, Nat.add_zero, this]
        omega
      | cons v vs ih =>
        rw [List.length_cons, ← Nat.add_assoc, blk, blk, ← ih]
        omega
    have := h4 (sizes r t c)
    rw [hlen, Nat.add_comm m] at this
    rw [coeffDim, ← this, Nat.add_sub_cancel]
  have h5 := divs_eq (x := blk (sizes r t c) f) (E := m + (c - 1)) (fun n hn =>
    shad_blk hf0 hf (pairwise_sizes r t c) (fun v hv n hn =>
      (hfr n hn).trans (mc_mono (by have := mem_sizes hv; omega) n)) n (by rwa [hlen])) 2
      (c - 1 + m - 2) (by omega)
  rw [show 2 + (c - 1 + m - 2) = c - 1 + m by omega, h3] at h5
  rw [h5]
  exact blk_congr (by rw [hf0, mc_zero]) 2 (by omega)

/-- `N_j(a) = (a + j - 1).choose j` for `j ≥ 0`, and zero for negative `j`. -/
def monoCount (a : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then ((a + j.toNat - 1).choose j.toNat : ℤ) else 0

theorem monoCount_natCast (a j : ℕ) : monoCount a j = mc a j := by
  simp [monoCount, Nat.multichoose_eq]

theorem monoCount_neg (a : ℕ) {j : ℤ} (h : j < 0) : monoCount a j = 0 := by
  simp [monoCount, h]

theorem monoCount_succ (a : ℕ) (j : ℤ) (h : j ≠ 0) :
    monoCount (a + 1) j = monoCount a j + monoCount (a + 1) (j - 1) := by
  rcases lt_or_ge j 0 with h1 | h1
  · simp [monoCount_neg _ h1, monoCount_neg _ (show j - 1 < 0 by omega)]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n + 1 : ℕ) := ⟨(j - 1).toNat, by omega⟩
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) by push_cast; ring, monoCount_natCast,
      monoCount_natCast, monoCount_natCast, mc_succ]
    push_cast
    ring

theorem blk_replicate (v w : ℕ) : ∀ N n : ℕ, (blk (List.replicate N v) (mc w) n : ℤ) =
    monoCount (v + 1) n - monoCount (v + 1) (n - N) + monoCount w (n - N)
  | 0, n => by simp [blk, monoCount_natCast]
  | N + 1, 0 => by
    have h : ((0 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) < 0 := by omega
    rw [List.replicate_succ, blk, monoCount_neg _ h, monoCount_neg _ h, monoCount_natCast, mc_zero]
    simp
  | N + 1, n + 1 => by
    rw [List.replicate_succ, blk]
    push_cast
    rw [blk_replicate v w N n, ← monoCount_natCast]
    have := monoCount_succ v ((n + 1 : ℕ) : ℤ) (by push_cast; omega)
    push_cast at this ⊢
    rw [this, add_sub_cancel_right, add_sub_add_right_eq_sub]
    ring

/-- **Formula (2)** for the Hilbert function of the coefficient ring. -/
theorem coeffDim_eq {r t c : ℕ} (hc : 3 ≤ c) (ht : 1 ≤ t) (j : ℕ) :
    (coeffDim r t c j : ℤ) = monoCount (r + t + 1) j - monoCount (r + t + 1) (j - 3) -
      monoCount (r + t) (j - c + 1) + monoCount r (j - c + 1) := by
  match j with
  | 0 =>
    rw [coeffDim_zero, monoCount_natCast, mc_zero, monoCount_neg _ (by omega),
      monoCount_neg _ (by omega), monoCount_neg _ (by omega)]
    simp
  | 1 =>
    rw [coeffDim_one, monoCount_natCast, Nat.multichoose_one_right,
      monoCount_neg _ (by omega), monoCount_neg _ (by omega), monoCount_neg _ (by omega)]
    simp
  | n + 2 =>
    have h : (coeffDim r t c (n + 2) : ℤ) = mc (r + t) (n + 2) + (mc (r + t) (n + 1) +
        blk (List.replicate (c - 3) (r + t - 1)) (mc r) n) := by
      simp only [coeffDim, sizes, List.cons_append, List.nil_append, blk]
      push_cast
      ring
    rw [h, blk_replicate, ← monoCount_natCast, ← monoCount_natCast,
      show r + t - 1 + 1 = r + t by omega]
    have h1 := monoCount_succ (r + t) ((n + 2 : ℕ) : ℤ) (by push_cast; omega)
    have h2 := monoCount_succ (r + t) ((n + 1 : ℕ) : ℤ) (by push_cast; omega)
    push_cast [Nat.cast_sub hc] at h1 h2 ⊢
    rw [show (n : ℤ) + 2 - 1 = n + 1 by ring] at h1
    rw [show (n : ℤ) + 1 - 1 = n by ring] at h2
    rw [show (n : ℤ) + 2 - 3 = n - 1 by ring, show (n : ℤ) + 2 - c + 1 = n - (c - 3) by ring]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h3 := monoCount_natCast (r + t) 0
      have h4 := monoCount_natCast (r + t + 1) 0
      rw [mc_zero] at h3 h4
      push_cast at h1 h2 h3 h4 ⊢
      rw [monoCount_neg _ (show (-1 : ℤ) < 0 by omega)]
      linarith
    · have h3 := monoCount_succ (r + t) (n : ℤ) (by omega)
      linarith

end ZanelloGorensteinInterval
