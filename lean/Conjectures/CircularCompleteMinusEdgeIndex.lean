import Conjectures.CircularCompleteMinusEdgeActualTable
import Conjectures.CircularCompleteMinusEdgeRunBoundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The circular chromatic index of a complete graph minus an edge

Conjecture 2 of Ján Mazák and Filip Zrubák, *Circular chromatic index of small graphs*
(arXiv:2603.08822): for every even `d ≥ 6`, the complete graph on `d+1` vertices with one edge
removed has circular chromatic index `d+1`. The written proof, by the GitHub user aadrianvv, is
`results/circular-index-complete-minus-edge/PROOF.md`; `h = d/2+1`.

Steps 1 to 5 of that proof are in the imported modules `CircularCompleteMinusEdge*`. This file
contains the injectivity in (B), the crossing argument (O), Lemmas 6 and 7, Step 8 and the
equality.

* `no_staircase_system`: Steps 6 to 8 as a statement about functions on the natural numbers.
* `normal_staircases`, `no_linearEdgeOrder`: the edge order of Lemma 3 would give such a system.
* `circularChromaticIndex_graph`: the theorem for every finite vertex type with `d+1` elements.
* `index_after_one_deletion`: the theorem on `Fin (d+1)`, with the definitions of the mission.

Boundaries are shifted by one against the written proof: `F c` is the row in which a vertex
passes from column `c-1` to column `c`, so its rows in column `c` are those from `F c` to
`F (c+1)`; `Occupies` explains the columns `c ≥ 2*h`. The conventions of the
written proof for the first and last column become the values of `F` at the two ends.
-/

namespace CircularCompleteMinusEdgeIndex

/-! ## Staircases -/

/-- The positions of a staircase in a table with `2*h` columns. In column `c`, for
`a ≤ c ≤ a+G`, it occupies the rows from `F c` to `F (c+1)`. Columns `c ≥ 2*h` are allowed:
position `c+2*h*k` then lies in column `c-2*h` and row `k+1`. -/
def Occupies (h : ℕ) (F : ℕ → ℕ) (a G q : ℕ) : Prop :=
  ∃ c k, a ≤ c ∧ c ≤ a + G ∧ F c ≤ k ∧ k ≤ F (c+1) ∧ q = c + 2*h*k

theorem column_row_unique {w c c' k k' : ℕ} (hc : c < w) (hc' : c' < w)
    (e : c + w*k = c' + w*k') : c = c' ∧ k = k' := by
  have h1 := congrArg (· % w) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) (by omega)⟩

/-- If `f` and `g` are nondecreasing and `f` starts and ends weakly below `g` but exceeds it
in between, then the two staircases have a common row in two different columns. This is property (O), applied at the
first crossing found before `m` and at one found after it. -/
theorem two_crossings {f g : ℕ → ℕ} {a m e : ℕ} (ham : a ≤ m) (hme : m ≤ e)
    (hf : ∀ c, a ≤ c → c < e → f c ≤ f (c+1)) (hg : ∀ c, a ≤ c → c < e → g c ≤ g (c+1))
    (ha : f a ≤ g a) (hm : g m < f m) (he : f e ≤ g e) :
    ∃ c c' k k', a ≤ c ∧ c < c' ∧ c' < e ∧
      (f c ≤ k ∧ k ≤ f (c+1) ∧ g c ≤ k ∧ k ≤ g (c+1)) ∧
      (f c' ≤ k' ∧ k' ≤ f (c'+1) ∧ g c' ≤ k' ∧ k' ≤ g (c'+1)) := by
  have up : ∀ d, g (a+d) < f (a+d) → ∃ c, a ≤ c ∧ c < a+d ∧ f c ≤ g c ∧ g (c+1) < f (c+1) := by
    intro d
    induction d with
    | zero => intro h; exact absurd ha (not_le.mpr h)
    | succ d ih =>
      intro h
      by_cases h' : g (a+d) < f (a+d)
      · obtain ⟨c, h1, h2, h3⟩ := ih h'
        exact ⟨c, h1, by omega, h3⟩
      · exact ⟨a+d, by omega, by omega, not_lt.mp h', h⟩
  have down : ∀ d, f (m+d) ≤ g (m+d) → ∃ c, m ≤ c ∧ c < m+d ∧ g c < f c ∧ f (c+1) ≤ g (c+1) := by
    intro d
    induction d with
    | zero => intro h; exact absurd h (not_le.mpr hm)
    | succ d ih =>
      intro h
      by_cases h' : f (m+d) ≤ g (m+d)
      · obtain ⟨c, h1, h2, h3⟩ := ih h'
        exact ⟨c, h1, by omega, h3⟩
      · exact ⟨m+d, by omega, by omega, not_le.mp h', h⟩
  obtain ⟨c, h1, h2, h3, h4⟩ := up (m-a) (by rwa [Nat.add_sub_cancel' ham])
  obtain ⟨c', h5, h6, h7, h8⟩ := down (e-m) (by rwa [Nat.add_sub_cancel' hme])
  have i1 := hf c h1 (by omega)
  have i2 := hg c h1 (by omega)
  have i3 := hf c' (by omega) (by omega)
  have i4 := hg c' (by omega) (by omega)
  exact ⟨c, c', g (c+1), f (c'+1), h1, by omega, by omega, by omega, by omega⟩

/-- An injective self-map of a finite set of naturals that never decreases a value is
the identity. -/
theorem eq_of_injOn_of_le {P : Finset ℕ} {f : ℕ → ℕ} (hmap : ∀ p ∈ P, f p ∈ P)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, f p = f q → p = q) (hle : ∀ p ∈ P, p ≤ f p) :
    ∀ p ∈ P, f p = p := by
  have himg : P.image f = P :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap)
      (Finset.card_image_of_injOn (fun p hp q hq e => hinj p hp q hq e)).ge
  have hs := Finset.sum_image (f := fun p : ℕ => p) (fun p hp q hq e => hinj p hp q hq e)
  rw [himg] at hs
  exact fun p hp => ((Finset.sum_eq_sum_iff_of_le hle).mp hs p hp).symm

/-- The same with the opposite inequality. -/
theorem eq_of_injOn_of_ge {P : Finset ℕ} {f : ℕ → ℕ} (hmap : ∀ p ∈ P, f p ∈ P)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, f p = f q → p = q) (hle : ∀ p ∈ P, f p ≤ p) :
    ∀ p ∈ P, f p = p := by
  have himg : P.image f = P :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap)
      (Finset.card_image_of_injOn (fun p hp q hq e => hinj p hp q hq e)).ge
  have hs := Finset.sum_image (f := fun p : ℕ => p) (fun p hp q hq e => hinj p hp q hq e)
  rw [himg] at hs
  exact fun p hp => (Finset.sum_eq_sum_iff_of_le hle).mp hs.symm p hp

/-- The number of elements of `P` below `c`. This is `π(c-1)` of the written proof. -/
def rank (P : Finset ℕ) (c : ℕ) : ℕ := (P.filter (· < c)).card

theorem rank_succ (P : Finset ℕ) (c : ℕ) :
    rank P (c+1) = rank P c + if c ∈ P then 1 else 0 := by
  unfold rank
  split_ifs with hc
  · have : P.filter (· < c+1) = insert c (P.filter (· < c)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases e : x = c
        · exact Or.inl e
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hc, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · congr 1
    ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have : x ≠ c := fun e => hc (e ▸ h1)
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

theorem mono_between {f : ℕ → ℕ} {a e : ℕ} (hf : ∀ c, a ≤ c → c < e → f c ≤ f (c+1))
    {c d : ℕ} (hac : a ≤ c) (hcd : c ≤ d) (hde : d ≤ e) : f c ≤ f d := by
  induction d, hcd using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih => exact (ih (by omega)).trans (hf d (by omega) (by omega))

/-- Two staircases with at most one common position do not cross the same boundary in the
same row. The boundaries `c` and `c' = c+2*h*t` are the same boundary of the table, and row
`F' c'` counted from `c'` is row `F' c'+t` counted from `c`. This is the injectivity in (B). -/
theorem boundary_rows_ne {h : ℕ} {F F' : ℕ → ℕ} {a a' G G' c c' t : ℕ}
    (hF : ∀ c, a ≤ c → c ≤ a+G → F c ≤ F (c+1))
    (hF' : ∀ c, a' ≤ c → c ≤ a'+G' → F' c ≤ F' (c+1))
    (hu : ∀ q q', Occupies h F a G q → Occupies h F' a' G' q →
      Occupies h F a G q' → Occupies h F' a' G' q' → q = q')
    (h1 : a < c) (h2 : c ≤ a+G) (h3 : a' < c') (h4 : c' ≤ a'+G')
    (hc : c' = c + 2*h*t) : F c ≠ F' c' + t := by
  intro e
  obtain ⟨d, rfl⟩ : ∃ d, c = d+1 := ⟨c-1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', c' = d'+1 := ⟨c'-1, by omega⟩
  have i1 := hF d (by omega) (by omega)
  have i2 := hF (d+1) (by omega) (by omega)
  have i3 := hF' d' (by omega) (by omega)
  have i4 := hF' (d'+1) (by omega) (by omega)
  have e1 : d + 2*h*F (d+1) = d' + 2*h*F' (d'+1) := by
    rw [e, Nat.mul_add]; omega
  have := hu (d + 2*h*F (d+1)) (d+1 + 2*h*F (d+1))
    ⟨d, _, by omega, by omega, i1, le_rfl, rfl⟩
    ⟨d', _, by omega, by omega, i3, le_rfl, e1⟩
    ⟨d+1, _, by omega, by omega, le_rfl, i2, rfl⟩
    ⟨d'+1, _, by omega, by omega, le_rfl, i4, by omega⟩
  omega

/-- Steps 6 to 8 of the written proof as a statement about staircases. The staircase `β`
belongs to the vertex `b`; for `α` in `P` or in `P+h`, the staircase `F α` belongs to the
vertex with first position `α`. It is impossible that any two of these staircases have exactly
one common position: those of the two smallest elements of `P` would have two. -/
theorem no_staircase_system {h : ℕ} (hh : 4 ≤ h) (P : Finset ℕ) (hP : ∀ p ∈ P, p < h)
    (hcard : P.card = h-2) (β : ℕ → ℕ) (F : ℕ → ℕ → ℕ)
    (hβ0 : β 0 = 0) (hβh : β h = h-2) (hβ : ∀ c, c < h → β c ≤ β (c+1))
    (hF0 : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → F α α = 0)
    (hFh : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → F α (α+h+1) = h-3)
    (hF : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → ∀ c, α ≤ c → c ≤ α+h → F α c ≤ F α (c+1))
    (hMb : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) →
      ∃! q, Occupies h β 0 (h-1) q ∧ Occupies h (F α) α h q)
    (hM : ∀ α α', (α ∈ P ∨ ∃ p ∈ P, α = p+h) → (α' ∈ P ∨ ∃ p ∈ P, α' = p+h) → α ≠ α' →
      ∃! q, Occupies h (F α) α h q ∧ Occupies h (F α') α' h q) : False := by
  have hβ' : ∀ c, 0 ≤ c → c ≤ 0+(h-1) → β c ≤ β (c+1) := fun c _ hc => hβ c (by omega)
  have inX : ∀ p ∈ P, (p ∈ P ∨ ∃ p' ∈ P, p = p'+h) := fun p hp => Or.inl hp
  have inY : ∀ p ∈ P, (p+h ∈ P ∨ ∃ p' ∈ P, p+h = p'+h) := fun p hp => Or.inr ⟨p, hp, rfl⟩
  have uβ : ∀ α, (α ∈ P ∨ ∃ p ∈ P, α = p+h) → ∀ q q', Occupies h β 0 (h-1) q →
      Occupies h (F α) α h q → Occupies h β 0 (h-1) q' → Occupies h (F α) α h q' → q = q' :=
    fun α hα q q' h1 h2 h3 h4 => (hMb α hα).unique ⟨h1, h2⟩ ⟨h3, h4⟩
  have uF : ∀ α α', (α ∈ P ∨ ∃ p ∈ P, α = p+h) → (α' ∈ P ∨ ∃ p ∈ P, α' = p+h) → α ≠ α' →
      ∀ q q', Occupies h (F α) α h q → Occupies h (F α') α' h q →
      Occupies h (F α) α h q' → Occupies h (F α') α' h q' → q = q' :=
    fun α α' hα hα' hne q q' h1 h2 h3 h4 => (hM α α' hα hα' hne).unique ⟨h1, h2⟩ ⟨h3, h4⟩
  -- the rows of the wrapped vertices at the left boundaries
  let Y : ℕ → ℕ → ℕ := fun p c => F (p+h) (c+2*h) + 1
  have hYend : ∀ p ∈ P, Y p (p+1) = h-2 := by
    intro p hp
    have := hFh (p+h) (inY p hp)
    change F (p+h) (p+1+2*h) + 1 = _
    rw [show p+1+2*h = p+h+h+1 by omega, this]; omega
  have hYmono : ∀ p ∈ P, ∀ c, 0 ≤ c → c < p+1 → Y p c ≤ Y p (c+1) := by
    intro p hp c _ hc
    have := hP p hp
    have := hF (p+h) (inY p hp) (c+2*h) (by omega) (by omega)
    change _ + 1 ≤ F (p+h) (c+1+2*h) + 1
    rw [show c+1+2*h = c+2*h+1 by omega]; omega
  have hXmono : ∀ p ∈ P, ∀ c, p ≤ c → c < p+h+1 → F p c ≤ F p (c+1) :=
    fun p hp c h1 h2 => hF p (inX p hp) c h1 (by omega)
  have hβle : ∀ c, c ≤ h → β c ≤ h-2 := fun c hc =>
    hβh ▸ mono_between (a := 0) (fun c _ => hβ c) (Nat.zero_le c) hc le_rfl
  have hXle : ∀ p ∈ P, ∀ c, p ≤ c → c ≤ p+h+1 → F p c ≤ h-3 := fun p hp c h1 h2 =>
    hFh p (inX p hp) ▸ mono_between (hXmono p hp) h1 h2 le_rfl
  have hYle : ∀ p ∈ P, ∀ c, c ≤ p+1 → Y p c ≤ h-2 := fun p hp c h2 =>
    hYend p hp ▸ mono_between (hYmono p hp) (Nat.zero_le c) h2 le_rfl
  -- translation of positions of a wrapped vertex to the left columns
  have occY : ∀ p, p < h → ∀ c k, c ≤ p → Y p c ≤ k → k ≤ Y p (c+1) →
      Occupies h (F (p+h)) (p+h) h (c + 2*h*k) := by
    intro p hp c k h1 h2 h3
    change F (p+h) (c+2*h) + 1 ≤ k at h2
    change k ≤ F (p+h) (c+1+2*h) + 1 at h3
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    refine ⟨c+2*h, j, by omega, by omega, by omega, ?_, by ring⟩
    rw [show c+2*h+1 = c+1+2*h by omega]; omega
  -- (B): distinct rows at the left boundaries
  have dXb : ∀ p ∈ P, ∀ c, p < c → c ≤ h → F p c ≠ β c := by
    intro p hp c h1 h2 e
    by_cases hc : c = h
    · subst hc
      have := hXle p hp c h1.le (by omega)
      omega
    · exact boundary_rows_ne (t := 0) hβ' (hF p (inX p hp)) (uβ p (inX p hp)) (by omega)
        (by omega) h1 (by omega) (by simp) e.symm
  have dYb : ∀ p ∈ P, ∀ c, c ≤ p → Y p c ≠ β c := by
    intro p hp c h1 e
    have := hP p hp
    by_cases hc : c = 0
    · subst hc
      change F (p+h) _ + 1 = _ at e
      omega
    · exact boundary_rows_ne (t := 1) hβ' (hF (p+h) (inY p hp)) (uβ (p+h) (inY p hp))
        (c := c) (c' := c+2*h) (by omega) (by omega) (by omega) (by omega) (by omega) e.symm
  have dXX : ∀ p ∈ P, ∀ p' ∈ P, ∀ c, p < c → p' < c → c ≤ h → F p c = F p' c → p = p' := by
    intro p hp p' hp' c h1 h2 h3 e
    by_contra hne
    exact boundary_rows_ne (t := 0) (hF p (inX p hp)) (hF p' (inX p' hp'))
      (uF p p' (inX p hp) (inX p' hp') hne) h1 (by omega) h2 (by omega) (by simp) e
  have dYY : ∀ p ∈ P, ∀ p' ∈ P, ∀ c, c ≤ p → c ≤ p' → Y p c = Y p' c → p = p' := by
    intro p hp p' hp' c h1 h2 e
    have := hP p hp
    have := hP p' hp'
    by_contra hne
    have e' : F (p+h) (c+2*h) = F (p'+h) (c+2*h) + 0 := by
      change F (p+h) (c+2*h) + 1 = F (p'+h) (c+2*h) + 1 at e
      omega
    exact boundary_rows_ne (t := 0) (hF _ (inY p hp)) (hF _ (inY p' hp'))
      (uF _ _ (inY p hp) (inY p' hp') (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by simp) e'
  -- Lemma 6
  have ltX : ∀ p ∈ P, ∀ c, p < c → c ≤ h → F p c < β c := by
    intro p hp c h1 h2
    by_contra hcon
    have hlt : β c < F p c := lt_of_le_of_ne (not_lt.mp hcon) (dXb p hp c h1 h2).symm
    have hph := hP p hp
    have hend : F p h ≤ β h := by
      have := hXle p hp h hph.le (by omega)
      omega
    obtain ⟨d, d', k, k', g1, g2, g3, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ :=
      two_crossings h1.le h2 (fun c hc hc' => hXmono p hp c hc (by omega))
        (fun c _ hc' => hβ c hc') (by rw [hF0 p (inX p hp)]; exact Nat.zero_le _) hlt hend
    have e := uβ p (inX p hp) (d+2*h*k) (d'+2*h*k')
      ⟨d, k, by omega, by omega, a3, a4, rfl⟩ ⟨d, k, g1, by omega, a1, a2, rfl⟩
      ⟨d', k', by omega, by omega, b3, b4, rfl⟩ ⟨d', k', by omega, by omega, b1, b2, rfl⟩
    have := (column_row_unique (by omega) (by omega) e).1
    omega
  have gtY : ∀ p ∈ P, ∀ c, c ≤ p → β c < Y p c := by
    intro p hp c h1
    by_contra hcon
    have hlt : Y p c < β c := lt_of_le_of_ne (not_lt.mp hcon) (dYb p hp c h1)
    have hph := hP p hp
    obtain ⟨d, d', k, k', g1, g2, g3, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ :=
      two_crossings (Nat.zero_le c) (show c ≤ p+1 by omega)
        (fun c _ hc' => hβ c (by omega)) (hYmono p hp)
        (by rw [hβ0]; exact Nat.zero_le _) hlt (by rw [hYend p hp]; exact hβle _ (by omega))
    have e := uβ (p+h) (inY p hp) (d+2*h*k) (d'+2*h*k')
      ⟨d, k, by omega, by omega, a1, a2, rfl⟩ (occY p hph d k (by omega) a3 a4)
      ⟨d', k', by omega, by omega, b1, b2, rfl⟩ (occY p hph d' k' (by omega) b3 b4)
    have := (column_row_unique (by omega) (by omega) e).1
    omega
  have βrank : ∀ c, c ≤ h → β c = rank P c := by
    intro c hc
    have h1 : rank P c ≤ β c := by
      have := Finset.card_le_card_of_injOn (s := P.filter (· < c)) (t := Finset.range (β c))
        (fun p => F p c)
        (fun p hp => by
          have hp := Finset.mem_filter.mp hp
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (ltX p hp.1 c hp.2 hc)))
        (fun p hp p' hp' e => by
          have hp := Finset.mem_filter.mp hp
          have hp' := Finset.mem_filter.mp hp'
          exact dXX p hp.1 p' hp'.1 c hp.2 hp'.2 hc e)
      simpa [rank] using this
    have h2 : (P.filter (fun p => ¬ p < c)).card ≤ h-2-β c := by
      have := Finset.card_le_card_of_injOn (s := P.filter (fun p => ¬ p < c))
        (t := Finset.Ioc (β c) (h-2)) (fun p => Y p c)
        (fun p hp => by
          have hp := Finset.mem_filter.mp hp
          exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨gtY p hp.1 c (not_lt.mp hp.2),
            hYle p hp.1 c (by omega)⟩))
        (fun p hp p' hp' e => by
          have hp := Finset.mem_filter.mp hp
          have hp' := Finset.mem_filter.mp hp'
          exact dYY p hp.1 p' hp'.1 c (not_lt.mp hp.2) (not_lt.mp hp'.2) e)
      simpa using this
    have h3 := Finset.card_filter_add_card_filter_not (s := P) (p := (· < c))
    have h4 := hβle c hc
    unfold rank at h1 ⊢
    omega
  -- Lemma 7(1) for the unwrapped vertices
  have meetX : ∀ p, ∃ c, p ∈ P → c ∈ P ∧ p ≤ c ∧ F p (c+1) = rank P c := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨0, fun h => absurd h hp⟩
    have hph := hP p hp
    obtain ⟨q, ⟨⟨c, k, _, h1, h2, h3, rfl⟩, ⟨c', k', h4, h5, h6, h7, e⟩⟩, _⟩ := hMb p (inX p hp)
    obtain ⟨rfl, rfl⟩ := column_row_unique (by omega) (by omega) e
    refine ⟨c, fun _ => ?_⟩
    have i1 := ltX p hp (c+1) (by omega) (by omega)
    rw [βrank (c+1) (by omega), rank_succ] at i1
    rw [βrank c (by omega)] at h2
    split_ifs at i1 with hc
    · exact ⟨hc, h4, by omega⟩
    · omega
  choose mx hmx using meetX
  have mxid := eq_of_injOn_of_le (P := P) (f := mx) (fun p hp => (hmx p hp).1)
    (fun p hp p' hp' e => by
      obtain ⟨h1, h2, h3⟩ := hmx p hp
      obtain ⟨_, h5, h6⟩ := hmx p' hp'
      have := hP _ h1
      rw [← e] at h5 h6
      exact dXX p hp p' hp' (mx p + 1) (by omega) (by omega) (by omega) (h3.trans h6.symm))
    (fun p hp => (hmx p hp).2.1)
  have X1 : ∀ p ∈ P, F p (p+1) = rank P p := fun p hp => by
    have := (hmx p hp).2.2
    rwa [mxid p hp] at this
  -- Lemma 7(1) for the wrapped vertices
  have meetY : ∀ p, ∃ c, p ∈ P → c ∈ P ∧ c ≤ p ∧ Y p c = rank P c + 1 := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨0, fun h => absurd h hp⟩
    have hph := hP p hp
    obtain ⟨q, ⟨⟨c, k, _, h1, h2, h3, rfl⟩, ⟨c', k', h4, h5, h6, h7, e⟩⟩, _⟩ :=
      hMb (p+h) (inY p hp)
    have hc' : 2*h ≤ c' := by
      by_contra hlt
      have := (column_row_unique (w := 2*h) (by omega) (by omega) e).1
      omega
    obtain ⟨d, rfl⟩ : ∃ d, c' = d+2*h := ⟨c'-2*h, by omega⟩
    obtain ⟨rfl, rfl⟩ := column_row_unique (w := 2*h) (k' := k'+1) (c' := d) (by omega) (by omega)
      (e.trans (by ring))
    refine ⟨c, fun _ => ?_⟩
    have i1 := gtY p hp c (by omega)
    have i2 : Y p c ≤ k'+1 := by change F _ _ + 1 ≤ _; omega
    rw [βrank c (by omega)] at i1
    rw [βrank (c+1) (by omega), rank_succ] at h3
    split_ifs at h3 with hc
    · exact ⟨hc, by omega, by omega⟩
    · omega
  choose my hmy using meetY
  have myid := eq_of_injOn_of_ge (P := P) (f := my) (fun p hp => (hmy p hp).1)
    (fun p hp p' hp' e => by
      obtain ⟨h1, h2, h3⟩ := hmy p hp
      obtain ⟨_, h5, h6⟩ := hmy p' hp'
      rw [← e] at h5 h6
      exact dYY p hp p' hp' (my p) h2 h5 (h3.trans h6.symm))
    (fun p hp => (hmy p hp).2.1)
  have Y1 : ∀ p ∈ P, Y p p = rank P p + 1 := fun p hp => by
    have := (hmy p hp).2.2
    rwa [myid p hp] at this
  -- Lemma 7(2)
  have X2 : ∀ p ∈ P, F p (p+h) = rank P p := by
    intro p hp
    have hph := hP p hp
    obtain ⟨q, ⟨⟨c, k, h0, h1, h2, h3, rfl⟩, ⟨c', k', h4, h5, h6, h7, e⟩⟩, _⟩ :=
      hM p (p+h) (inX p hp) (inY p hp) (by omega)
    have x1 := X1 p hp
    have y1 : F (p+h) (p+2*h) + 1 = rank P p + 1 := Y1 p hp
    have x2 := mono_between (hXmono p hp) (show p ≤ p+1 by omega)
      (show p+1 ≤ p+h by omega) (by omega)
    by_cases hc' : 2*h ≤ c'
    · obtain ⟨d, rfl⟩ : ∃ d, c' = d+2*h := ⟨c'-2*h, by omega⟩
      obtain ⟨rfl, rfl⟩ := column_row_unique (w := 2*h) (k' := k'+1) (c' := d) (by omega)
        (by omega) (e.trans (by ring))
      obtain rfl : c = p := by omega
      omega
    · obtain ⟨rfl, rfl⟩ := column_row_unique (w := 2*h) (by omega) (by omega) e
      obtain rfl : c = p+h := by omega
      have := mono_between (f := F (p+h)) (a := p+h) (e := p+h+h+1)
        (fun c h1 h2 => hF (p+h) (inY p hp) c h1 (by omega)) (show p+h ≤ p+h+1 by omega)
        (show p+h+1 ≤ p+2*h by omega) (by omega)
      omega
  have Xmid : ∀ p ∈ P, ∀ c, p+1 ≤ c → c ≤ p+h → F p c = rank P p := by
    intro p hp c h1 h2
    have i1 := mono_between (hXmono p hp) (show p ≤ p+1 by omega) h1 (by omega)
    have i2 := mono_between (hXmono p hp) (show p ≤ c by omega) h2 (by omega)
    rw [X1 p hp] at i1
    rw [X2 p hp] at i2
    omega
  -- Step 8
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  let a := P.min' hne
  have ha : a ∈ P := P.min'_mem hne
  have hne' : (P.erase a).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha]; omega)
  let d := (P.erase a).min' hne'
  have hd' : d ∈ P.erase a := (P.erase a).min'_mem hne'
  have hd : d ∈ P := Finset.mem_of_mem_erase hd'
  have had : a < d := lt_of_le_of_ne (P.min'_le d hd) (Finset.ne_of_mem_erase hd').symm
  have ra : rank P a = 0 := by
    unfold rank
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x hx => not_lt.mpr (P.min'_le x hx)
  have rd : rank P d = 1 := by
    unfold rank
    rw [Finset.card_eq_one]
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨ha, had⟩, ?_⟩⟩
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    by_contra hxa
    exact absurd ((P.erase a).min'_le x (Finset.mem_erase.mpr ⟨hxa, hx⟩)) (not_le.mpr hlt)
  have hdh := hP d hd
  have e := uF a d (inX a ha) (inX d hd) had.ne (d+2*h*0) (a+h+2*h*1)
    ⟨d, 0, by omega, by omega, by rw [Xmid a ha d (by omega) (by omega), ra], Nat.zero_le _, rfl⟩
    ⟨d, 0, le_rfl, by omega, by rw [hF0 d (inX d hd)], Nat.zero_le _, rfl⟩
    ⟨a+h, 1, by omega, by omega, by rw [X2 a ha, ra]; omega, by
      rw [hFh a (inX a ha)]; omega, rfl⟩
    ⟨a+h, 1, by omega, by omega, by rw [Xmid d hd (a+h) (by omega) (by omega), rd], by
      rw [Xmid d hd (a+h+1) (by omega) (by omega), rd], rfl⟩
  have := (column_row_unique (w := 2*h) (by omega) (by omega) e).1
  omega

/-! ## The staircases of the actual edge order -/

open CircularCompleteMinusEdge

section Order

variable {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} [Fintype (graph u v).edgeSet] {h : ℕ} [NeZero (2*h-1)]
    {C : ProperColoring (graph u v) (2*h-1)}

omit [Fintype V] in
/-- Property (M) for two normal vertices whose positions form staircases. -/
theorem unique_common_position (L : LinearEdgeOrder C) {x y : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (hxy : x ≠ y) {F F' : ℕ → ℕ} {a a' G G' : ℕ}
    (hx : ∀ q, (∃ s, x ∈ L.verticesAt s ∧ s.val = q) ↔ Occupies h F a G q)
    (hy : ∀ q, (∃ s, y ∈ L.verticesAt s ∧ s.val = q) ↔ Occupies h F' a' G' q) :
    ∃! q, Occupies h F a G q ∧ Occupies h F' a' G' q := by
  obtain ⟨i, ⟨h1, h2⟩, hu⟩ :=
    (L.adj_iff_unique_common_position hxy).mp ((graph_adj_normal hxu hxv).mpr hxy)
  refine ⟨i.val, ⟨(hx _).mp ⟨i, h1, rfl⟩, (hy _).mp ⟨i, h2, rfl⟩⟩, ?_⟩
  rintro q ⟨h3, h4⟩
  obtain ⟨s, hs, rfl⟩ := (hx q).mpr h3
  obtain ⟨t, ht, e⟩ := (hy _).mpr h4
  obtain rfl : t = s := Fin.ext e
  exact congrArg Fin.val (hu t ⟨hs, ht⟩)

/-- Lemma 5(1) and the description of the positions in Lemma 5(3) of the written proof, with the
row intervals of each normal vertex written as one staircase function. For `x = b`
there are `h` columns and the last row is `h-2`; for the other normal vertices there are `h+1`
columns and the last value is `h-3`. -/
theorem normal_staircases (L : LinearEdgeOrder C) (huv : u ≠ v) (hh : 4 ≤ h)
    (hV : Fintype.card V = 2*h-1) :
    ∃ b : V, b ≠ u ∧ b ≠ v ∧ ∃ S : Fin (2*h) → Prop,
      (∀ s : Fin (Fintype.card (graph u v).edgeSet),
         S ⟨s.val%(2*h),Nat.mod_lt _ (by omega)⟩ ↔ u ∈ L.verticesAt s ∨ v ∈ L.verticesAt s) ∧
      Nat.card {c : Fin (2*h) // S c ∧ c.val<h}=2 ∧
      Nat.card {c : Fin (2*h) // S c ∧ h≤c.val}=2 ∧
      (∀ c : Fin (2*h), S c ↔ S (tableHalfShift (by omega : 0<h) c)) ∧
      ∀ x : V, x ≠ u → x ≠ v → ∃ (α : ℕ) (F : ℕ → ℕ),
        α < 2*h ∧ (x = b → α = 0) ∧ F α = 0 ∧
        (∃ s, x ∈ L.verticesAt s ∧ s.val = α) ∧ (∀ s, x ∈ L.verticesAt s → α ≤ s.val) ∧
        (x = b → F h = h-2) ∧ (x ≠ b → F (α+h+1) = h-3) ∧
        (∀ c, α ≤ c → c ≤ α + (if x = b then h-1 else h) → F c ≤ F (c+1)) ∧
        ∀ q, (∃ s, x ∈ L.verticesAt s ∧ s.val = q) ↔
          Occupies h F α (if x = b then h-1 else h) q := by
  classical
  obtain ⟨b, hbu, hbv, hb, S, hS, hSL, hSR, hShift, hT⟩ :=
    actual_normal_occurrence_intervals L huv hh hV
  obtain ⟨b', _, _, hb', _, _, _, _, hR⟩ := actual_deleted_edge_run_rigidity L huv hh hV
  have hbb : b = b' := by
    by_contra hne
    obtain ⟨p, _, _, _, _, _, hp⟩ := hR b hbu hbv
    have := (hp hne).1
    omega
  refine ⟨b, hbu, hbv, S, hS, hSL, hSR, hShift, fun x hxu hxv => ?_⟩
  have hrun : x ≠ b → L.runCount x = h-2 := by
    intro hne
    obtain ⟨p, _, _, _, _, _, hp⟩ := hR x hxu hxv
    exact (hp (hbb ▸ hne)).1
  have hmem : ∀ s, s ∈ L.incidentPositions x ↔ x ∈ L.verticesAt s := fun s =>
    (L.mem_incidentPositions _ _).trans (L.mem_verticesAt _ _).symm
  have hTx := hT x hxu hxv
  dsimp only at hTx
  generalize hG : (if x = b then h-1 else h) = G at hTx ⊢
  obtain ⟨α, lo, hi, h1, h2, ⟨s₀, hs₀, e₀⟩, h4, h5, h6, h7, h8, h9, _, _⟩ := hTx
  let F : ℕ → ℕ := fun c => if c ≤ α+G then lo (c-α) else hi G
  have Flo : ∀ g ≤ G, F (α+g) = lo g := by
    intro g hg
    change (if α+g ≤ α+G then lo (α+g-α) else hi G) = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have Fhi : ∀ g ≤ G, F (α+g+1) = hi g := by
    intro g hg
    by_cases e : g = G
    · subst e
      change (if α+g+1 ≤ α+g then _ else hi g) = _
      rw [ite_eq_right (by omega)]
    · rw [h8 g (by omega)]
      exact Flo (g+1) (by omega)
  refine ⟨α, F, h1, h2, (Flo 0 (Nat.zero_le _)).trans h5, ⟨s₀, (hmem _).mp hs₀, e₀⟩,
    fun s hs => h4 s ((hmem s).mpr hs), ?_, ?_, ?_, ?_⟩
  · intro e
    have hG' : G = h-1 := by rw [← hG, ite_eq_left e]
    have := Fhi G le_rfl
    rw [h6, h2 e, hG', show 0+(h-1)+1 = h by omega, e, hb] at this
    omega
  · intro e
    have hG' : G = h := by rw [← hG, ite_eq_right e]
    have := Fhi G le_rfl
    rw [h6, hG', hrun e] at this
    omega
  · intro c hc hc'
    obtain ⟨g, rfl⟩ : ∃ g, c = α+g := ⟨c-α, by omega⟩
    rw [Flo g (by omega), Fhi g (by omega)]
    exact h7 g (by omega)
  · intro q
    constructor
    · rintro ⟨s, hs, e⟩
      obtain ⟨g, k, i1, i2, i3, i4⟩ := (h9 q).mp ⟨s, (hmem s).mpr hs, e⟩
      exact ⟨α+g, k, by omega, by omega, by rwa [Flo g i1], by rwa [Fhi g i1], i4⟩
    · rintro ⟨c, k, i1, i2, i3, i4, i5⟩
      obtain ⟨g, rfl⟩ : ∃ g, c = α+g := ⟨c-α, by omega⟩
      rw [Flo g (by omega)] at i3
      rw [Fhi g (by omega)] at i4
      obtain ⟨s, hs, e⟩ := (h9 q).mpr ⟨g, k, by omega, i3, i4, i5⟩
      exact ⟨s, (hmem s).mp hs, e⟩

/-- Steps 4 to 8 of the written proof: the edges of the complete graph on `2*h-1 ≥ 7` vertices
with one edge removed have no order as in Lemma 3. -/
theorem no_linearEdgeOrder (L : LinearEdgeOrder C) (huv : u ≠ v) (hh : 4 ≤ h)
    (hV : Fintype.card V = 2*h-1) : False := by
  classical
  obtain ⟨b, hbu, hbv, S, hS, hSL, hSR, hShift, hT⟩ := normal_staircases L huv hh hV
  obtain ⟨_, _, _, _, _, _, hU, hW, _⟩ := actual_deleted_edge_run_rigidity L huv hh hV
  have hT' : ∀ x : V, ∃ (α : ℕ) (F : ℕ → ℕ), x ≠ u → x ≠ v →
        α < 2*h ∧ (x = b → α = 0) ∧ F α = 0 ∧
        (∃ s, x ∈ L.verticesAt s ∧ s.val = α) ∧ (∀ s, x ∈ L.verticesAt s → α ≤ s.val) ∧
        (x = b → F h = h-2) ∧ (x ≠ b → F (α+h+1) = h-3) ∧
        (∀ c, α ≤ c → c ≤ α + (if x = b then h-1 else h) → F c ≤ F (c+1)) ∧
        ∀ q, (∃ s, x ∈ L.verticesAt s ∧ s.val = q) ↔
          Occupies h F α (if x = b then h-1 else h) q := by
    intro x
    by_cases hx : x ≠ u ∧ x ≠ v
    · obtain ⟨α, F, hF⟩ := hT x hx.1 hx.2
      exact ⟨α, F, fun _ _ => hF⟩
    · exact ⟨0, fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose α F hF using hT'
  have hb₀ : ∀ i : Fin (Fintype.card (graph u v).edgeSet), i.val = 0 → b ∈ L.verticesAt i := by
    intro i hi
    obtain ⟨_, h2, _, ⟨s, hs, e⟩, _⟩ := hF b hbu hbv
    obtain rfl : s = i := Fin.ext (by rw [e, h2 rfl, hi])
    exact hs
  -- each nonspecial column is the first position of a normal vertex other than `b`
  let X := {x : V // x ≠ u ∧ x ≠ v ∧ x ≠ b}
  have hstart : ∀ x : X, ∃ i : Fin (Fintype.card (graph u v).edgeSet),
      i.val = α x.val ∧ x.val ∈ L.runStartsAt i := by
    intro x
    obtain ⟨_, _, _, ⟨s, hs, e⟩, h5, _⟩ := hF x.val x.property.1 x.property.2.1
    refine ⟨s, e, (L.mem_runStartsAt_iff _ _).mpr ⟨hs, fun j hj hx => ?_⟩⟩
    have := h5 j hx
    omega
  have hlt : ∀ x : X, α x.val < 2*h := fun x => (hF x.val x.property.1 x.property.2.1).1
  have hns : ∀ x : X, ¬ S ⟨α x.val, hlt x⟩ := by
    intro x hSx
    obtain ⟨i, e, hi⟩ := hstart x
    have he : (⟨i.val%(2*h), Nat.mod_lt _ (by omega)⟩ : Fin (2*h)) = ⟨α x.val, hlt x⟩ :=
      Fin.ext (by change i.val % (2*h) = _; rw [e, Nat.mod_eq_of_lt (hlt x)])
    rcases (hS i).mp (he ▸ hSx) with h' | h'
    · exact L.nonendpoint_first_pos_not_special i x.property.2.2 x.property.1 hbu hi (hb₀ i) hU h'
    · exact L.nonendpoint_first_pos_not_special i x.property.2.2 x.property.2.1 hbv hi (hb₀ i) hW h'
  let f : X → {c : Fin (2*h) // ¬ S c} := fun x => ⟨⟨α x.val, hlt x⟩, hns x⟩
  have hf : Function.Injective f := by
    intro x y e
    have e' : α x.val = α y.val := congrArg (fun c : {c : Fin (2*h) // ¬ S c} => c.val.val) e
    obtain ⟨i, ei, hi⟩ := hstart x
    obtain ⟨j, ej, hj⟩ := hstart y
    obtain rfl : i = j := Fin.ext (by omega)
    exact Subtype.ext (L.first_positions_of_nonendpoint_distinct i hi hj
      x.property.2.2 y.property.2.2 (hb₀ i))
  have cL : (Finset.univ.filter fun c : Fin (2*h) => S c ∧ c.val < h).card = 2 := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hSL
  have cR : (Finset.univ.filter fun c : Fin (2*h) => S c ∧ h ≤ c.val).card = 2 := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hSR
  have cS : Fintype.card {c : Fin (2*h) // S c} = 4 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter S)
      (p := fun a : Fin (2*h) => a.val < h)
    simp only [Finset.filter_filter, not_lt] at this
    rw [cL, cR] at this
    rw [Fintype.card_subtype]
    exact this.symm
  have cX : Fintype.card X = 2*h-1-3 := by
    have e : (Finset.univ.filter fun x : V => x ≠ u ∧ x ≠ v ∧ x ≠ b) =
        ((Finset.univ.erase u).erase v).erase b := by
      ext x; simp [and_comm, and_assoc]
    rw [Fintype.card_subtype, e, Finset.card_erase_of_mem (by simp [hbu, hbv]),
      Finset.card_erase_of_mem (by simp [huv.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hV]
    omega
  have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_subtype_compl S, cS, Fintype.card_fin, cX]; omega⟩
  -- the nonspecial columns of the left half
  let P : Finset ℕ := (Finset.range h).filter fun p => ∃ hp : p < 2*h, ¬ S ⟨p, hp⟩
  have hPlt : ∀ p ∈ P, p < h := fun p hp => Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hPcard : P.card = h-2 := by
    have e : (Finset.range h).filter (fun p => ¬ ∃ hp : p < 2*h, ¬ S ⟨p, hp⟩) =
        (Finset.univ.filter fun c : Fin (2*h) => S c ∧ c.val < h).map Fin.valEmbedding := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨p, by omega⟩, ⟨not_not.mp fun h3 => h2 ⟨by omega, h3⟩, h1⟩, rfl⟩
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
        exact ⟨h2, fun ⟨_, h3⟩ => h3 h1⟩
    have := Finset.card_filter_add_card_filter_not (s := Finset.range h)
      (p := fun p => ∃ hp : p < 2*h, ¬ S ⟨p, hp⟩)
    rw [e, Finset.card_map, cL, Finset.card_range] at this
    change P.card + 2 = h at this
    omega
  have hex : ∀ a : ℕ, ∃ x : V, (a ∈ P ∨ ∃ p ∈ P, a = p+h) →
      x ≠ u ∧ x ≠ v ∧ x ≠ b ∧ α x = a := by
    intro a
    by_cases ha : a ∈ P ∨ ∃ p ∈ P, a = p+h
    swap
    · exact ⟨b, fun h' => absurd h' ha⟩
    have hns' : ∃ ha' : a < 2*h, ¬ S ⟨a, ha'⟩ := by
      rcases ha with ha | ⟨p, hp, rfl⟩
      · exact (Finset.mem_filter.mp ha).2
      · obtain ⟨hp', hSp⟩ := (Finset.mem_filter.mp hp).2
        have hph := hPlt p hp
        refine ⟨by omega, fun h' => hSp ((hShift _).mpr ?_)⟩
        convert h' using 1
        exact Fin.ext (Nat.mod_eq_of_lt (by omega : p+h < 2*h))
    obtain ⟨ha', hns'⟩ := hns'
    obtain ⟨x, hx⟩ := hfb.2 ⟨⟨a, ha'⟩, hns'⟩
    exact ⟨x.val, fun _ => ⟨x.property.1, x.property.2.1, x.property.2.2,
      congrArg (fun c : {c : Fin (2*h) // ¬ S c} => c.val.val) hx⟩⟩
  choose y hy using hex
  obtain ⟨_, b2, b3, _, _, b6, _, b8, b9⟩ := hF b hbu hbv
  rw [b2 rfl] at b3 b8 b9
  rw [ite_eq_left rfl] at b8 b9
  have hyF : ∀ a, (a ∈ P ∨ ∃ p ∈ P, a = p+h) → F (y a) a = 0 ∧ F (y a) (a+h+1) = h-3 ∧
      (∀ c, a ≤ c → c ≤ a+h → F (y a) c ≤ F (y a) (c+1)) ∧
      ∀ q, (∃ s, y a ∈ L.verticesAt s ∧ s.val = q) ↔ Occupies h (F (y a)) a h q := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := hy a ha
    obtain ⟨_, _, i3, _, _, _, i7, i8, i9⟩ := hF (y a) h1 h2
    rw [ite_eq_right h3, h4] at i8 i9
    rw [h4] at i3 i7
    exact ⟨i3, i7 h3, i8, i9⟩
  refine no_staircase_system hh P hPlt hPcard (F b) (fun a => F (y a)) b3 (b6 rfl)
    (fun c hc => b8 c (Nat.zero_le c) (by omega)) (fun a ha => (hyF a ha).1)
    (fun a ha => (hyF a ha).2.1) (fun a ha => (hyF a ha).2.2.1) ?_ ?_
  · intro a ha
    exact unique_common_position L hbu hbv (hy a ha).2.2.1.symm b9 (hyF a ha).2.2.2
  · intro a a' ha ha' hne
    refine unique_common_position L (hy a ha).1 (hy a ha).2.1 (fun e => hne ?_)
      (hyF a ha).2.2.2 (hyF a' ha').2.2.2
    rw [← (hy a ha).2.2.2, e, (hy a' ha').2.2.2]

end Order

/-! ## The circular chromatic index -/

/-- No circular edge colouring of radius below `2*h-1` exists. -/
theorem radius_ge {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) {h : ℕ} (hh : 4 ≤ h)
    (hV : Fintype.card V = 2*h-1) {r : ℝ}
    (C : CircularIndex.RealCircularEdgeColoring (graph u v) r) : (2*h-1 : ℝ) ≤ r := by
  classical
  by_contra hr
  have : NeZero (2*h-1) := ⟨by omega⟩
  have he : Fintype.card (graph u v).edgeSet = (2*h-1)*(h-1)-1 := by
    rw [← Nat.card_eq_fintype_card]
    exact graph_edge_card_parameter u v huv h (by omega) hV
  have hpos : 7*3 ≤ (2*h-1)*(h-1) := Nat.mul_le_mul (by omega) (by omega)
  have : Nonempty (graph u v).edgeSet := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C', ⟨L⟩⟩ := real_coloring_gives_linear_order (by omega) hV he C (not_le.mp hr)
  exact no_linearEdgeOrder L huv hh hV

/-- **Conjecture 2 of Mazák and Zrubák**, for an arbitrary finite vertex type: for every even
`d ≥ 6`, the complete graph on `d+1` vertices with one edge `uv` removed has circular chromatic
index `d+1`. -/
theorem circularChromaticIndex_graph {V : Type*} [Fintype V] (d : ℕ) (hd : 6 ≤ d) (he : Even d)
    (hV : Fintype.card V = d+1) (u v : V) (huv : u ≠ v) :
    CircularIndex.circularChromaticIndex (graph u v) = (d : ℝ)+1 := by
  obtain ⟨k, rfl⟩ := he
  apply le_antisymm
  · exact_mod_cast circularChromaticIndex_le_card (graph u v) (by omega) hV
  · refine le_csInf ⟨_, exists_real_coloring_card (graph u v) (by omega) hV⟩ ?_
    rintro r ⟨C⟩
    have := radius_ge huv (h := k+1) (by omega) (by omega) C
    push_cast at this ⊢
    linarith

/-! ## The statement with the definitions of the mission

`Colorable`, `circleIndex` and `deleted` restate the definitions of
`integrations/prove2me/Definitions/Def_Prove2MeCircularMinusEdge.lean`. -/

/-- `G` has a circular `r`-edge-colouring: colours in `[0,r)`, and distinct edges with a common
vertex have colours at distance at least `1` and at most `r-1`. -/
def Colorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ c : G.edgeSet → ℝ, (∀ e, c e ∈ Set.Ico 0 r) ∧
    ∀ e f : G.edgeSet, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |c e-c f| ∧ |c e-c f| ≤ r-1

/-- The circular chromatic index: the infimum of the radii of circular edge colourings. -/
noncomputable def circleIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | Colorable G r}

/-- The complete graph on `Fin n` without the edges in `F`. -/
def deleted (n : ℕ) (F : Set (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ s(x,y) ∉ F
  symm := ⟨by intro x y h; simpa only [ne_comm, Sym2.eq_swap] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The two definitions of a circular edge colouring agree. The proof is that of
`CirculantBridge.colorable_iff` in
`integrations/mission-proofs/live/circular-index-upper-half-circulants.lean`. -/
theorem colorable_iff {V : Type*} (G : SimpleGraph V) (r : ℝ) :
    Colorable G r ↔ Nonempty (CircularIndex.RealCircularEdgeColoring G r) := by
  constructor
  · rintro ⟨h1, c, hc, hsep⟩
    exact ⟨⟨h1, c, fun e => (hc e).1, fun e => (hc e).2, fun e f hef hv => by
      rw [abs_sub_comm]; exact hsep e f hef hv⟩⟩
  · rintro ⟨C⟩
    exact ⟨C.one_le, C.colors, fun e => ⟨C.nonneg e, C.lt_radius e⟩, fun e f hef hv => by
      rw [abs_sub_comm]; exact C.separated e f hef hv⟩

/-- The two definitions of the index agree. -/
theorem circleIndex_eq {V : Type*} (G : SimpleGraph V) :
    circleIndex G = CircularIndex.circularChromaticIndex G := by
  unfold circleIndex CircularIndex.circularChromaticIndex
  simp only [colorable_iff]

/-- **Conjecture 2 of Mazák and Zrubák.** For every even `d ≥ 6` and all `u ≠ v`, the graph
`K_(d+1)` minus the edge `uv` has circular chromatic index `d+1`. -/
theorem index_after_one_deletion (d : ℕ) (hd : 6 ≤ d) (he : Even d) (u v : Fin (d+1))
    (hne : u ≠ v) : circleIndex (deleted (d+1) {s(u,v)}) = (d : ℝ)+1 := by
  have hG : deleted (d+1) {s(u,v)} = graph u v := by
    ext x y
    rw [graph_adj]
    rfl
  rw [hG, circleIndex_eq]
  exact circularChromaticIndex_graph d hd he (Fintype.card_fin _) u v hne

end CircularCompleteMinusEdgeIndex
