import Conjectures.WidthSurfaceTrail

/-!
# Long paths between hubs

A graph consists of edges between hubs and of long paths whose interiors are disjoint. A closed
walk that is shorter than every path has the same label as a closed walk along edges between hubs.
-/

namespace WidthSurface

variable {X : Type*}

/-- Paths of length at least `r` between hubs, with disjoint interiors. -/
structure Chains (r : ℕ) (H : X → Prop) (C : Set ((ℕ → X) × ℕ)) : Prop where
  ends : ∀ {c}, c ∈ C → H (c.1 0) ∧ H (c.1 c.2)
  inner : ∀ {c}, c ∈ C → ∀ {i}, 0 < i → i < c.2 → ¬ H (c.1 i)
  uniq : ∀ {c c'}, c ∈ C → c' ∈ C → ∀ {i j}, 0 < i → i < c.2 → 0 < j → j < c'.2 →
    c.1 i = c'.1 j → c = c' ∧ i = j
  long : ∀ {c}, c ∈ C → r ≤ c.2

/-- The edges of the paths and the edges between hubs. -/
def Link (E : X → X → Prop) (C : Set ((ℕ → X) × ℕ)) (x y : X) : Prop :=
  E x y ∨ ∃ c ∈ C, ∃ i < c.2, (x = c.1 i ∧ y = c.1 (i + 1)) ∨ (x = c.1 (i + 1) ∧ y = c.1 i)

section
variable {Γ : Type*} [Group Γ] (φ : X → X → Γ)

/-- The label of the first `i` steps of a sequence. -/
def up (f : ℕ → X) : ℕ → Γ
  | 0 => 1
  | i + 1 => up f i * φ (f i) (f (i + 1))

theorem up_add (f : ℕ → X) (a b : ℕ) : up φ f (a + b) = up φ f a * up φ (fun t => f (a + t)) b := by
  induction b with
  | zero => simp [up]
  | succ b ih => rw [← add_assoc, up, ih, up, mul_assoc]; rfl

theorem up_congr {f g : ℕ → X} {n : ℕ} (h : ∀ i ≤ n, f i = g i) : up φ f n = up φ g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [up, up, ih fun i hi => h i (by omega), h n (by omega), h (n + 1) le_rfl]

variable {φ}

theorem Trail.exists_up {A : X → X → Prop} {n : ℕ} {x y : X} {g : Γ} (h : Trail A φ n x y g) :
    ∃ f : ℕ → X, f 0 = x ∧ f n = y ∧ (∀ i < n, A (f i) (f (i + 1))) ∧ g = up φ f n := by
  classical
  induction h with
  | nil x => exact ⟨fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
  | @snoc n x y z g _ h ih =>
    obtain ⟨f, f0, fn, f1, rfl⟩ := ih
    have e : ∀ i ≤ n, (if i ≤ n then f i else z) = f i := fun i hi => ite_eq_left hi
    refine ⟨fun i => if i ≤ n then f i else z, by simpa using f0, by simp, fun i hi => ?_, ?_⟩
    · simp only
      rw [e i (by omega)]
      rcases (by omega : i + 1 ≤ n ∨ i = n) with h1 | rfl
      · rw [e _ h1]; exact f1 i (by omega)
      · rw [ite_eq_right (by omega), fn]; exact h
    · rw [up, up_congr φ e, e n le_rfl, fn, ite_eq_right (by omega)]

/-- There is no cycle of length less than `r`. -/
def NoShort (E : X → X → Prop) (r : ℕ) : Prop := ∀ m, 3 ≤ m → m < r → ∀ f : ℕ → X, f m = f 0 →
  (∀ i < m, E (f i) (f (i + 1))) → ¬ ∀ i < m, ∀ j < m, f i = f j → i = j

/-- Closed walks shorter than the girth have trivial label. -/
theorem up_closed {E : X → X → Prop} {r : ℕ} (hE : NoShort E r) (irr : ∀ {x}, ¬ E x x)
    (hφ : ∀ {x y}, E x y → φ x y * φ y x = 1) (n : ℕ) : n < r → ∀ f : ℕ → X, f n = f 0 →
      (∀ i < n, E (f i) (f (i + 1))) → up φ f n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn f h0 hf
    by_cases c : ∃ i j, i < j ∧ j < n ∧ f i = f j
    · obtain ⟨i, j, hij, hj, e⟩ := c
      obtain ⟨a, rfl⟩ : ∃ a, j = i + a := ⟨j - i, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = i + a + b := ⟨n - (i + a), by omega⟩
      have h1 := ih a (by omega) (by omega) (fun t => f (i + t)) e.symm
        fun t ht => hf (i + t) (by omega)
      let g : ℕ → X := fun t => if t ≤ i then f t else f (t + a)
      have g1 : ∀ t ≤ i, g t = f t := fun t ht => ite_eq_left ht
      have g2 : ∀ t, g (i + t) = f (i + a + t) := by
        intro t
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · rw [add_zero, add_zero, g1 i le_rfl, e]
        · change (if i + t ≤ i then _ else _) = _
          rw [ite_eq_right (by omega)]; congr 1; omega
      have h2 := ih (i + b) (by omega) (by omega) g (by rw [g2, g1 0 (Nat.zero_le _), h0]) (by
        intro t ht
        rcases (by omega : t + 1 ≤ i ∨ i ≤ t) with h | h
        · rw [g1 _ h, g1 t (by omega)]; exact hf t (by omega)
        · obtain ⟨s, rfl⟩ : ∃ s, t = i + s := ⟨t - i, by omega⟩
          rw [g2, add_assoc i s 1, g2]; exact hf (i + a + s) (by omega))
      rw [up_add, up_congr φ g1, up_congr φ fun t _ => g2 t] at h2
      rw [up_add, up_add, h1, mul_one]
      exact h2
    · push Not at c
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | h3
      · rfl
      · have := hf 0 (by omega)
        rw [zero_add, h0] at this
        exact absurd this irr
      · have := hφ (hf 0 (by omega))
        rw [up, up, up, one_mul, zero_add]
        rw [zero_add] at this
        rw [show 1 + 1 = 2 from rfl, h0]; exact this
      · refine absurd (fun i hi j hj e => ?_) (hE n h3 hn f h0 hf)
        rcases lt_trichotomy i j with h | h | h
        · exact absurd e (c i j h hj)
        · exact h
        · exact absurd e.symm (c j i h hi)

variable {r : ℕ} {H : X → Prop} {C : Set ((ℕ → X) × ℕ)} {E : X → X → Prop}

namespace Chains

/-- A walk from the hub `v` to position `i` of a path comes from one of the two ends. -/
def Reach (E : X → X → Prop) (φ : X → X → Γ) (v : X) (n : ℕ) (c : (ℕ → X) × ℕ) (i : ℕ) (k : Γ) :
    Prop :=
  (∃ m k', m + i ≤ n ∧ Trail E φ m v (c.1 0) k' ∧ k = k' * up φ c.1 i) ∨
  (∃ m k', m + (c.2 - i) ≤ n ∧ Trail E φ m v (c.1 c.2) k' ∧
    k = k' * (up φ c.1 c.2)⁻¹ * up φ c.1 i)

/-- A walk between hubs that is shorter than every path can use edges between hubs only. -/
theorem trail_hub (hC : Chains r H C) (hE : ∀ {x y}, E x y → H x ∧ H y)
    (hφ : ∀ {x y}, Link E C x y → φ x y * φ y x = 1) {v : X} (hv : H v) {n : ℕ} {x : X} {k : Γ}
    (h : Trail (Link E C) φ n v x k) : n < r → (H x → ∃ m ≤ n, Trail E φ m v x k) ∧
      ∀ c ∈ C, ∀ i, 0 < i → i < c.2 → x = c.1 i → Reach E φ v n c i k := by
  induction h with
  | nil => exact fun _ => ⟨fun _ => ⟨0, le_rfl, .nil _⟩,
      fun c hc i h1 h2 e => absurd (e ▸ hv) (hC.inner hc h1 h2)⟩
  | @snoc n v x y k _ hl ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih hv (by omega)
    -- the state at every position, ends included
    have state : ∀ c ∈ C, ∀ i, i ≤ c.2 → x = c.1 i → Reach E φ v n c i k := by
      intro c hc i hi e
      rcases (by omega : i = 0 ∨ i = c.2 ∨ (0 < i ∧ i < c.2)) with rfl | rfl | ⟨h1, h2⟩
      · obtain ⟨m, hm, t⟩ := ih1 (e ▸ (hC.ends hc).1)
        exact .inl ⟨m, k, hm, e ▸ t, by simp [up]⟩
      · obtain ⟨m, hm, t⟩ := ih1 (e ▸ (hC.ends hc).2)
        exact .inr ⟨m, k, by omega, e ▸ t, by simp⟩
      · exact ih2 c hc i h1 h2 e
    have finish : ∀ c ∈ C, ∀ i, i ≤ c.2 → y = c.1 i → Reach E φ v (n + 1) c i (k * φ x y) →
        (H y → ∃ m ≤ n + 1, Trail E φ m v y (k * φ x y)) ∧
        ∀ c ∈ C, ∀ i, 0 < i → i < c.2 → y = c.1 i → Reach E φ v (n + 1) c i (k * φ x y) := by
      intro c hc i hi e hs
      have hl := hC.long hc
      refine ⟨fun hy => ?_, fun c' hc' j j0 j1 e' => ?_⟩
      · rcases (by omega : i = 0 ∨ i = c.2 ∨ (0 < i ∧ i < c.2)) with rfl | rfl | ⟨h1, h2⟩
        · rcases hs with ⟨m, k', h1, h2, h3⟩ | ⟨m, k', h1, h2, h3⟩
          · rw [h3, e, up, mul_one]; exact ⟨m, by omega, h2⟩
          · omega
        · rcases hs with ⟨m, k', h1, h2, h3⟩ | ⟨m, k', h1, h2, h3⟩
          · omega
          · rw [h3, inv_mul_cancel_right, e]; exact ⟨m, by omega, h2⟩
        · exact absurd (e ▸ hy) (hC.inner hc h1 h2)
      · rcases (by omega : i = 0 ∨ i = c.2 ∨ (0 < i ∧ i < c.2)) with rfl | rfl | ⟨h1, h2⟩
        · exact absurd (e' ▸ e ▸ (hC.ends hc).1) (hC.inner hc' j0 j1)
        · exact absurd (e' ▸ e ▸ (hC.ends hc).2) (hC.inner hc' j0 j1)
        · obtain ⟨rfl, rfl⟩ := hC.uniq hc hc' h1 h2 j0 j1 (e.symm.trans e')
          exact hs
    have hxy := hφ hl
    rcases hl with he | ⟨c, hc, i, hi, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · obtain ⟨hx, hy⟩ := hE he
      obtain ⟨m, hm, t⟩ := ih1 hx
      exact ⟨fun _ => ⟨m + 1, by omega, t.snoc he⟩,
        fun c hc i h1 h2 e => absurd (e ▸ hy) (hC.inner hc h1 h2)⟩
    · refine finish c hc (i + 1) hi e2 ?_
      rcases state c hc i (by omega) e1 with ⟨m, k', h1, h2, h3⟩ | ⟨m, k', h1, h2, h3⟩
      · exact .inl ⟨m, k', by omega, h2, by rw [h3, up, ← mul_assoc, e1, e2]⟩
      · exact .inr ⟨m, k', by omega, h2, by rw [h3, up, ← mul_assoc, e1, e2]⟩
    · refine finish c hc i (by omega) e2 ?_
      have hu : up φ c.1 (i + 1) * φ x y = up φ c.1 i := by
        rw [up, mul_assoc, ← e1, ← e2, mul_eq_one_comm.1 hxy, mul_one]
      rcases state c hc (i + 1) hi e1 with ⟨m, k', h1, h2, h3⟩ | ⟨m, k', h1, h2, h3⟩
      · exact .inl ⟨m, k', by omega, h2, by rw [h3, mul_assoc, hu]⟩
      · exact .inr ⟨m, k', by omega, h2, by rw [h3, mul_assoc, hu]⟩

/-- A walk that avoids the hubs stays inside one path. -/
theorem trail_inner (hC : Chains r H C) (hE : ∀ {x y}, E x y → H x ∧ H y)
    (hφ : ∀ {x y}, Link E C x y → φ x y * φ y x = 1) {n : ℕ} {x y : X} {k : Γ}
    (h : Trail (fun a b => Link E C a b ∧ ¬ H a ∧ ¬ H b) φ n x y k) : ∀ c ∈ C, ∀ i, 0 < i →
      i < c.2 → y = c.1 i → ∃ j, 0 < j ∧ j < c.2 ∧ x = c.1 j ∧ up φ c.1 j * k = up φ c.1 i := by
  induction h with
  | nil => exact fun c _ i h1 h2 e => ⟨i, h1, h2, e, mul_one _⟩
  | @snoc n x y z k _ hl ih =>
    intro c hc i h1 h2 e
    obtain ⟨hl, hy, hz⟩ := hl
    have hyz := hφ hl
    rcases hl with he | ⟨c', hc', j, hj, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · exact absurd (hE he).1 hy
    · have a : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · exact absurd (e1 ▸ (hC.ends hc').1) hy
        · exact h
      have b : j + 1 < c'.2 := by
        rcases (by omega : j + 1 = c'.2 ∨ j + 1 < c'.2) with h | h
        · exact absurd (e2 ▸ h ▸ (hC.ends hc').2) hz
        · exact h
      obtain ⟨rfl, rfl⟩ := hC.uniq hc hc' h1 h2 (Nat.succ_pos j) b (e.symm.trans e2)
      obtain ⟨l, l0, l1, l2, l3⟩ := ih c hc j a hj e1
      exact ⟨l, l0, l1, l2, by rw [← mul_assoc, l3, up, e1, e2]⟩
    · have a : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · exact absurd (e2 ▸ (hC.ends hc').1) hz
        · exact h
      have b : j + 1 < c'.2 := by
        rcases (by omega : j + 1 = c'.2 ∨ j + 1 < c'.2) with h | h
        · exact absurd (e1 ▸ h ▸ (hC.ends hc').2) hy
        · exact h
      obtain ⟨rfl, rfl⟩ := hC.uniq hc hc' h1 h2 a hj (e.symm.trans e2)
      obtain ⟨l, l0, l1, l2, l3⟩ := ih c hc (i + 1) (Nat.succ_pos i) b e1
      refine ⟨l, l0, l1, l2, ?_⟩
      rw [← mul_assoc, l3, up, mul_assoc, ← e1, ← e2, mul_eq_one_comm.1 hyz, mul_one]

/-- Short closed walks have trivial labels. -/
theorem closed_trivial (hC : Chains r H C) (hE : ∀ {x y}, E x y → H x ∧ H y)
    (irr : ∀ {x}, ¬ E x x) (hr : NoShort E r)
    (hφ : ∀ {x y}, Link E C x y → φ x y * φ y x = 1) {n : ℕ} (hn : n < r) {x : X} {k : Γ}
    (h : Trail (Link E C) φ n x x k) : k = 1 := by
  refine h.closed H (fun m hm z k hz t => ?_) fun hx t => ?_
  · obtain ⟨m', hm', t'⟩ := (hC.trail_hub hE hφ hz t (by omega)).1 hz
    obtain ⟨f, f0, f1, f2, rfl⟩ := t'.exists_up
    exact up_closed hr irr (fun h => hφ (.inl h)) m' (by omega) f (f1.trans f0.symm) f2
  · by_cases hc : ∃ c ∈ C, ∃ i, 0 < i ∧ i < c.2 ∧ x = c.1 i
    · obtain ⟨c, hc, i, h1, h2, e⟩ := hc
      obtain ⟨j, j0, j1, e', hk⟩ := hC.trail_inner hE hφ t c hc i h1 h2 e
      obtain ⟨-, rfl⟩ := hC.uniq hc hc h1 h2 j0 j1 (e.symm.trans e')
      exact mul_eq_left.1 hk
    · obtain ⟨f, f0, f1, f2, rfl⟩ := t.exists_up
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rfl
      · exfalso
        obtain ⟨hl, ha, hb⟩ := f2 0 hn
        rw [f0] at hl ha
        rcases hl with he | ⟨c, h1, i, hi, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
        · exact ha (hE he).1
        · rcases Nat.eq_zero_or_pos i with rfl | h
          · exact ha (e1 ▸ (hC.ends h1).1)
          · exact hc ⟨c, h1, i, h, hi, e1⟩
        · rcases (by omega : i + 1 = c.2 ∨ i + 1 < c.2) with h | h
          · exact ha (e1 ▸ h ▸ (hC.ends h1).2)
          · exact hc ⟨c, h1, i + 1, Nat.succ_pos i, h, e1⟩

end Chains
end

/-! ### Coloring the paths -/

/-- The colors along a path of length `n` whose ends have colors `a` and `b`. -/
def tone (a b n i : ℕ) : ℕ :=
  if i = 0 then a else if i = n then b else
    if i < 2 + min 1 (n - 5) then (1 - (a - 1) - (1 - a) + i) % 2 else
      if i = 2 + min 1 (n - 5) then 2 else (1 - (b - 1) - (1 - b) + (n - i)) % 2

theorem tone_last {a b n : ℕ} (h : n ≠ 0) : tone a b n n = b := by simp [tone, h]

theorem tone_ne {a b n i : ℕ} (_ : 3 ≤ n) (_ : 6 ≤ n ∨ (a = 0 ∧ b = 0)) (_ : i < n) :
    tone a b n i ≠ tone a b n (i + 1) := by
  unfold tone; split_ifs <;> first | contradiction | omega

theorem tone_lt {a b n i k : ℕ} (_ : 5 ≤ k) (_ : a < k) (_ : b < k) : tone a b n i < k := by
  unfold tone; split_ifs <;> omega

theorem tone_two {a b n i : ℕ} (_ : 3 ≤ n) (_ : 6 ≤ n ∨ (a = 0 ∧ b = 0)) (_ : i < n) :
    tone a b n i < 2 ∨ tone a b n (i + 1) < 2 := by
  unfold tone; split_ifs <;> first | contradiction | omega

theorem tone_end {a b n : ℕ} (_ : 6 ≤ n) : tone a b n 1 < 2 ∧ tone a b n 2 < 2 ∧
    tone a b n (n - 1) < 2 ∧ tone a b n (n - 2) < 2 := by
  unfold tone; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | contradiction | omega

theorem tone_one {b n : ℕ} (_ : 3 ≤ n) : tone 0 b n 1 = 1 := by
  unfold tone; split_ifs <;> first | contradiction | omega

/-- Colors of the hubs extend along the paths. -/
theorem Chains.exists_color {r : ℕ} {H : X → Prop} {C : Set ((ℕ → X) × ℕ)} (hC : Chains r H C)
    (ch : X → ℕ) : ∃ col : X → ℕ, (∀ x, H x → col x = ch x) ∧ ∀ c ∈ C, ∀ i ≤ c.2,
      col (c.1 i) = tone (ch (c.1 0)) (ch (c.1 c.2)) c.2 i := by
  classical
  let P : X → ((ℕ → X) × ℕ) × ℕ → Prop := fun x p =>
    p.1 ∈ C ∧ 0 < p.2 ∧ p.2 < p.1.2 ∧ x = p.1.1 p.2
  let col : X → ℕ := fun x => if H x then ch x else if h : ∃ p, P x p then
    tone (ch (h.choose.1.1 0)) (ch (h.choose.1.1 h.choose.1.2)) h.choose.1.2 h.choose.2 else 0
  have h1 : ∀ x, H x → col x = ch x := fun x hx => ite_eq_left hx
  refine ⟨col, h1, fun c hc i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = c.2 ∨ (0 < i ∧ i < c.2)) with rfl | rfl | ⟨i0, i1⟩
  · rw [h1 _ (hC.ends hc).1]; simp [tone]
  · rw [h1 _ (hC.ends hc).2]
    by_cases h : c.2 = 0
    · simp [tone, h]
    · rw [tone_last h]
  · have h : ∃ p, P (c.1 i) p := ⟨(c, i), hc, i0, i1, rfl⟩
    have hs := h.choose_spec
    obtain ⟨e1, e2⟩ := hC.uniq hc hs.1 i0 i1 hs.2.1 hs.2.2.1 hs.2.2.2
    change (if H (c.1 i) then _ else if h : ∃ p, P (c.1 i) p then _ else _) = _
    rw [ite_eq_right (hC.inner hc i0 i1), dite_eq_left h, ← e1, ← e2]

end WidthSurface
