import Conjectures.ChromaticTuranSecondLayer.JoinCount

/-!
# The extremal graph

The `r - k` blocks have lengths as equal as possible. All parts get `(n - k) / r` vertices and the
`(n - k) % r` parts that come first in the order below get one more.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

/-- The stage at which part `i` of a block with `c` exceptional vertices is enlarged: single parts,
the two ends of the four-part blocks, part one and then part three of the three-part blocks, the
pentagon parts, the middle parts of the four-part blocks, the middle parts of the three-part
blocks. -/
def stage (c : ℕ) (i : Fin 4) : ℕ :=
  match c, i.val with
  | 0, _ => 0
  | 1, _ => 5
  | 2, 0 => 3
  | 2, 1 => 7
  | 2, _ => 4
  | _, 0 => 1
  | _, 3 => 2
  | _, _ => 6

/-- Whether a part is the second one of a pair that is completed at once. -/
def second (c : ℕ) (i : Fin 4) : ℕ :=
  match c, i.val with
  | 1, 1 => 1
  | 3, 2 => 1
  | _, _ => 0

section Order

variable {m : ℕ}

/-- The position of part `i` of block `b` in the order of enlargement: by stage, then by block, the
pairs completed at once being consecutive. -/
def key (c : Fin m → ℕ) (b : Fin m) (i : Fin 4) : ℕ :=
  stage (c b) i * (2 * m) + (2 * b.val + second (c b) i)

/-- All parts of all blocks. -/
def allParts (c : Fin m → ℕ) : Finset (Σ _ : Fin m, Fin 4) := univ.sigma fun b => parts (c b)

/-- The number of extra vertices, zero or one, in part `i` of block `b` when `s` parts are
enlarged. -/
def extra (c : Fin m → ℕ) (s : ℕ) (b : Fin m) (i : Fin 4) : ℕ :=
  if #((allParts c).filter fun x => key c x.1 x.2 < key c b i) < s then 1 else 0

end Order

/-- The block lengths. -/
def len (r k : ℕ) : Fin (r - k) → ℕ := balanced (r - k) k

/-- The sizes of the ordinary types. -/
def ordSize (r k n : ℕ) (b : Fin (r - k)) (i : Fin 4) : ℕ :=
  (n - k) / r + extra (len r k) ((n - k) % r) b i - mk (len r k b) i

/-- **The extremal graph.** -/
abbrev Extremal (r k n : ℕ) := blow (joinGraph (len r k)) (joinWeight (len r k) (ordSize r k n))

section Order

variable {m : ℕ} {c : Fin m → ℕ}

lemma second_le (c : ℕ) (i : Fin 4) : second c i ≤ 1 := by
  unfold second; split <;> omega

lemma key_div (b : Fin m) (i : Fin 4) : key c b i / (2 * m) = stage (c b) i ∧
    key c b i % (2 * m) = 2 * b.val + second (c b) i := by
  have h1 := second_le (c b) i
  have h2 := b.isLt
  have h3 : 2 * b.val + second (c b) i < 2 * m := by omega
  unfold key
  constructor
  · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h3, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]

lemma key_lt {b b' : Fin m} {i i' : Fin 4} (h : stage (c b) i < stage (c b') i') :
    key c b i < key c b' i' := by
  by_contra hcon
  have h1 := Nat.div_le_div_right (c := 2 * m) (not_lt.1 hcon)
  rw [(key_div b i).1, (key_div b' i').1] at h1
  omega

lemma key_lt_block {b b' : Fin m} {i i' : Fin 4} (h : stage (c b) i = stage (c b') i')
    (hb : b < b') : key c b i < key c b' i' := by
  have h1 := second_le (c b) i
  have h2 : b.val < b'.val := hb
  unfold key; rw [h]; omega

lemma key_injOn (hc : ∀ b, c b ≤ 3) :
    Set.InjOn (fun x : Σ _ : Fin m, Fin 4 => key c x.1 x.2) (allParts c) := by
  rintro ⟨b, i⟩ hx ⟨b', i'⟩ hy h
  have hi := mem_parts.1 (mem_sigma.1 hx).2
  have hi' := mem_parts.1 (mem_sigma.1 hy).2
  simp only at h hi hi'
  have h1 := key_div (c := c) b i
  have h2 := key_div (c := c) b' i'
  rw [h] at h1
  have h3 := second_le (c b) i
  have h4 := second_le (c b') i'
  have h5 : b = b' := Fin.ext (by omega)
  subst h5
  have h6 : stage (c b) i = stage (c b) i' ∧ second (c b) i = second (c b) i' := by omega
  have h7 : ∀ c ≤ 3, ∀ i i' : Fin 4, i.val ≤ c → i'.val ≤ c → stage c i = stage c i' →
      second c i = second c i' → i = i' := by
    intro c hc; interval_cases c <;> decide
  rw [h7 _ (hc b) i i' hi hi' h6.1 h6.2]

lemma extra_le (s : ℕ) (b : Fin m) (i : Fin 4) : extra c s b i ≤ 1 := by
  unfold extra; split_ifs <;> omega

/-- The enlarged parts form an initial segment. -/
lemma extra_mono {s : ℕ} {b b' : Fin m} {i i' : Fin 4} (h : key c b i < key c b' i')
    (h1 : extra c s b' i' = 1) : extra c s b i = 1 := by
  unfold extra at *
  split_ifs at h1 with h2
  refine ite_eq_left (lt_of_le_of_lt (card_le_card fun x hx => ?_) h2)
  obtain ⟨h3, h4⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h3, h4.trans h⟩

/-- The first elements of an injectively ordered finite set. -/
lemma card_initial {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℕ) (hf : Set.InjOn f A)
    {s : ℕ} (hs : s ≤ #A) : #(A.filter fun x => #(A.filter fun y => f y < f x) < s) = s := by
  induction A using Finset.induction_on_max_value f generalizing s with
  | empty => simp at hs ⊢; omega
  | insert a A ha hmax ih =>
    have hf1 : Set.InjOn f A := hf.mono (by simp)
    have h1 : ∀ x ∈ A, f x < f a := fun x hx => lt_of_le_of_ne (hmax x hx) fun h =>
      ha (hf (by simp [hx]) (by simp) h ▸ hx)
    have h2 : ∀ x ∈ A, (insert a A).filter (fun y => f y < f x) = A.filter fun y => f y < f x :=
      fun x hx => by rw [filter_insert, ite_eq_right (not_lt.2 (h1 x hx).le)]
    have h3 : (insert a A).filter (fun y => f y < f a) = A := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem h1]
    have h4 : A.filter (fun x => #((insert a A).filter fun y => f y < f x) < s)
        = A.filter fun x => #(A.filter fun y => f y < f x) < s :=
      filter_congr fun x hx => by rw [h2 x hx]
    rw [card_insert_of_notMem ha] at hs
    rw [filter_insert, h3, h4]
    rcases Nat.lt_or_ge #A s with h5 | h5
    · rw [ite_eq_left h5, card_insert_of_notMem fun h => ha (mem_filter.1 h).1,
        filter_true_of_mem fun x hx => ?_]
      · omega
      · exact lt_of_le_of_lt (card_le_card (filter_subset _ _)) h5
    · rw [ite_eq_right (not_lt.2 h5), ih hf1 h5]

lemma sum_extra (hc : ∀ b, c b ≤ 3) {s : ℕ} (hs : s ≤ ∑ b, (c b + 1)) :
    ∑ b, ∑ i ∈ parts (c b), extra c s b i = s := by
  have h0 : ∀ c ≤ 3, #(parts c) = c + 1 := by intro c hc; interval_cases c <;> rfl
  have h1 : #(allParts c) = ∑ b, (c b + 1) := by
    rw [allParts, card_sigma]; exact sum_congr rfl fun b _ => h0 _ (hc b)
  have h2 := card_initial (allParts c) (fun x => key c x.1 x.2) (key_injOn hc) (h1 ▸ hs)
  rw [← sum_sigma (univ : Finset (Fin m)) (fun b => parts (c b)) fun x => extra c s x.1 x.2]
  rw [card_filter] at h2
  exact h2

end Order

section Len

variable {r k : ℕ}

lemma len_sum (h : k < r) : ∑ b, len r k b = k := sum_balanced _ _ (by omega)

lemma len_cases (b : Fin (r - k)) : len r k b = k / (r - k) ∨ len r k b = k / (r - k) + 1 := by
  unfold len balanced; split_ifs <;> simp

lemma len_le (h : 4 * k ≤ 3 * r) (b : Fin (r - k)) : len r k b ≤ 3 := by
  have h0 := b.isLt
  have h1 := Nat.div_add_mod k (r - k)
  have h2 := Nat.mod_lt k (show 0 < r - k by omega)
  have h3 : k / (r - k) ≤ 3 := Nat.div_le_of_le_mul (by omega)
  unfold len balanced
  split_ifs with h4
  · by_contra h5
    have h6 : k / (r - k) = 3 := by omega
    rw [h6] at h1; omega
  · omega

lemma len_sum_succ (h : k < r) : ∑ b, (len r k b + 1) = r := by
  rw [sum_add_distrib, len_sum h]; simp; omega

lemma mk_le {c : ℕ} (hc : c ≤ 3) (i : Fin 4) : mk c i ≤ 3 := by
  have h1 : ∀ c ≤ 3, ∀ i, mk c i ≤ 3 := by intro c hc; interval_cases c <;> decide
  exact h1 c hc i

lemma fullSize_extremal (h : 4 * k ≤ 3 * r) {n : ℕ} (hn : 4 * r + k ≤ n) (hr : 0 < r)
    (b : Fin (r - k)) (i : Fin 4) : fullSize (len r k) (ordSize r k n) b i
      = (n - k) / r + extra (len r k) ((n - k) % r) b i ∧ 0 < ordSize r k n b i := by
  have h1 := mk_le (len_le h b) i
  have h2 : 4 ≤ (n - k) / r := (Nat.le_div_iff_mul_le hr).2 (by omega)
  unfold fullSize ordSize
  omega

/-- The extremal graph has `n` vertices. -/
theorem card_extremal (h : 4 * k ≤ 3 * r) {n : ℕ} (hr : 0 < r) (hn : 4 * r + k ≤ n) :
    Fintype.card (Σ x, Fin (joinWeight (len r k) (ordSize r k n) x)) = n := by
  rw [card_blow_join (len_le h), len_sum (by omega)]
  simp only [(fullSize_extremal h hn hr _ _).1, sum_add_distrib]
  rw [sum_extra (len_le h)
    (by rw [len_sum_succ (by omega)]; exact (Nat.mod_lt _ hr).le)]
  have h0 : ∀ c ≤ 3, #(parts c) = c + 1 := by intro c hc; interval_cases c <;> rfl
  simp only [sum_const, smul_eq_mul]
  rw [sum_congr rfl fun b _ => by rw [h0 _ (len_le h b)], ← sum_mul, len_sum_succ (by omega)]
  have := Nat.div_add_mod (n - k) r
  omega

theorem extremal_admissible (h : 4 * k ≤ 3 * r) {n : ℕ} (hr : 0 < r) (hn : 4 * r + k ≤ n) :
    Admissible r (r + k) (Extremal r k n) :=
  join_admissible (len_le h) (len_sum_succ (by omega)) (len_sum (by omega))
    fun b i => (fullSize_extremal h hn hr b i).2

end Len

end ChromaticTuranSecondLayer
