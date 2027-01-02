import Conjectures.Erdos84CycleSets.Expand
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Max

/-!
# Independent savings along a rim

A rim interval has a multiset of savings if the path along it can be shortened by the sum of every
submultiset. Disjoint detours and nested rectangles give such multisets, and a multiset of savings
for the whole rim makes its length rich. This is the bookkeeping of Sections 2 and 4 of
`THINNING.md`.
-/

set_option linter.style.header false

open Set SimpleGraph

namespace Erdos84CycleSets

/-- The number `m` is rich in `S` with parameter `r`: there are `r` positive integers, with
repetitions allowed, such that subtracting the sum of any of them from `m` gives an element of
`S`. -/
def Rich (S : Set ℕ) (r m : ℕ) : Prop :=
  ∃ D : Multiset ℕ, D.card = r ∧ (∀ d ∈ D, 0 < d) ∧ ∀ D' ≤ D, ∃ x ∈ S, x + D'.sum = m

private lemma le_add_split {D D₁ D₂ : Multiset ℕ} (h : D ≤ D₁ + D₂) :
    ∃ E₁ ≤ D₁, ∃ E₂ ≤ D₂, D = E₁ + E₂ :=
  ⟨D ∩ D₁, Multiset.inter_le_right, D - D₁, Multiset.sub_le_iff_le_add'.2 h, by
    rw [add_comm, Multiset.sub_add_inter]⟩

variable {V : Type*} {G H : SimpleGraph V} {A C W W₁ W₂ : Set V} {u v : V} {c : ℕ → V}
  {h lo mid hi ℓ m : ℕ} {D D₁ D₂ : Multiset ℕ}

/-- The path from `c lo` to `c hi` along the rim can be shortened by every partial sum of `D`, with
new interior vertices in `W`. -/
def Savings (G : SimpleGraph V) (c : ℕ → V) (lo hi : ℕ) (W : Set V) (D : Multiset ℕ) : Prop :=
  ∀ D' ≤ D, ∃ ℓ, ℓ + D'.sum + lo = hi ∧ D.card ≤ ℓ ∧
    PathIn G (seg c lo hi ∪ W) (c lo) (c hi) ℓ

lemma Rim.savings_zero (hr : Rim G c h) (h1 : 1 ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ h) :
    Savings G c lo hi ∅ 0 := by
  intro D' hD
  rw [Multiset.le_zero] at hD
  subst hD
  exact ⟨hi - lo, by simp; omega, by simp, (hr.path h1 h2 h3).mono (by simp)⟩

lemma Savings.append (hr : Rim G c h) (h1 : 1 ≤ lo) (h2 : lo ≤ mid) (h2' : mid ≤ hi) (h3 : hi ≤ h)
    (s₁ : Savings G c lo mid W₁ D₁) (s₂ : Savings G c mid hi W₂ D₂)
    (d₁ : Disjoint W₁ (seg c 1 h)) (d₂ : Disjoint W₂ (seg c 1 h)) (d : Disjoint W₁ W₂) :
    Savings G c lo hi (W₁ ∪ W₂) (D₁ + D₂) := by
  intro D' hD
  obtain ⟨E₁, hE₁, E₂, hE₂, rfl⟩ := le_add_split hD
  obtain ⟨ℓ₁, e₁, c₁, p₁⟩ := s₁ E₁ hE₁
  obtain ⟨ℓ₂, e₂, c₂, p₂⟩ := s₂ E₂ hE₂
  refine ⟨ℓ₁ + ℓ₂, by rw [Multiset.sum_add]; omega, by rw [Multiset.card_add]; omega,
    (p₁.append p₂ ?_).mono ?_⟩
  · rintro x ⟨hx | hx, hx' | hx'⟩
    · obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, hij⟩ := hx'
      simp only [mem_Icc] at hi hj
      have := hr.inj (show j ∈ Icc 1 h from ⟨by omega, by omega⟩)
        (show i ∈ Icc 1 h from ⟨by omega, by omega⟩) hij
      rw [mem_singleton_iff]; congr 1; omega
    · exact absurd (seg_subset (by omega) (by omega) hx) (disjoint_left.1 d₂ hx')
    · exact absurd (seg_subset (by omega) (by omega) hx') (disjoint_left.1 d₁ hx)
    · exact absurd hx' (disjoint_left.1 d hx)
  · rintro x ((hx | hx) | hx | hx)
    · exact .inl (seg_subset le_rfl h2' hx)
    · exact .inr (.inl hx)
    · exact .inl (seg_subset h2 le_rfl hx)
    · exact .inr (.inr hx)

/-- One detour. -/
lemma Link.savings (hr : Rim G c h) (h1 : 1 ≤ lo) (h3 : hi ≤ h)
    (hl : Link G W (c lo) (c hi) ℓ) (h2 : lo + ℓ < hi) : Savings G c lo hi W {hi - lo - ℓ} := by
  intro D' hD
  rw [Multiset.le_singleton] at hD
  rcases hD with rfl | rfl
  · exact ⟨hi - lo, by simp; omega, by simp; omega,
      (hr.path h1 (by omega) h3).mono subset_union_left⟩
  · refine ⟨ℓ, by simp; omega, by rw [Multiset.card_singleton]; exact hl.pos, hl.2.mono ?_⟩
    rintro x (rfl | rfl | hx)
    · exact .inl ⟨lo, ⟨le_rfl, by omega⟩, rfl⟩
    · exact .inl ⟨hi, ⟨by omega, le_rfl⟩, rfl⟩
    · exact .inr hx

/-- One rectangle around an interval with savings. -/
lemma Savings.nest (hr : Rim G c h) {a b e f ℓ₁ ℓ₂ : ℕ} (s : Savings G c b e W D)
    (hl₁ : Link G W₁ (c a) (c e) ℓ₁) (hl₂ : Link G W₂ (c b) (c f) ℓ₂)
    (d : Disjoint W (seg c 1 h)) (d₁ : Disjoint W₁ (seg c 1 h)) (d₂ : Disjoint W₂ (seg c 1 h))
    (d01 : Disjoint W W₁) (d02 : Disjoint W W₂) (d12 : Disjoint W₁ W₂)
    (h1 : 1 ≤ a) (h2 : a < b) (h3 : b ≤ e) (h4 : e < f) (h5 : f ≤ h)
    (hs : ℓ₁ + ℓ₂ < (b - a) + (f - e)) :
    Savings G c a f (W ∪ W₁ ∪ W₂) ({(b - a) + (f - e) - (ℓ₁ + ℓ₂)} + D) := by
  intro D' hD
  obtain ⟨E₁, hE₁, E₂, hE₂, rfl⟩ := le_add_split hD
  obtain ⟨ℓ, e1, c1, p1⟩ := s E₂ hE₂
  rw [Multiset.le_singleton] at hE₁
  have hsub : ∀ {a' b' : ℕ}, a ≤ a' → b' ≤ f → seg c a' b' ⊆ seg c a f := fun h6 h7 =>
    seg_subset h6 h7
  rcases hE₁ with rfl | rfl
  · have q0 := hr.path (a := a) (b := b) h1 h2.le (by omega)
    have q1 := hr.path (a := e) (b := f) (by omega) h4.le h5
    have q2 := (q0.append p1 ?_).append q1 ?_
    · refine ⟨b - a + ℓ + (f - e), by rw [Multiset.sum_add]; simp; omega, by simp; omega,
        q2.mono ?_⟩
      rintro x ((hx | hx | hx) | hx)
      · exact .inl (hsub le_rfl (by omega) hx)
      · exact .inl (hsub (by omega) (by omega) hx)
      · exact .inr (.inl (.inl hx))
      · exact .inl (hsub (by omega) le_rfl hx)
    · rintro x ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩ | hx⟩
      · simp only [mem_Icc] at hi hj
        have := hr.inj (show j ∈ Icc 1 h from ⟨by omega, by omega⟩)
          (show i ∈ Icc 1 h from ⟨by omega, by omega⟩) hij
        rw [mem_singleton_iff]; congr 1; omega
      · exact absurd ⟨i, ⟨h1.trans hi.1, by have := hi.2; omega⟩, rfl⟩ (disjoint_left.1 d hx)
    · rintro x ⟨⟨i, hi, hij⟩ | ⟨i, hi, hij⟩ | hx, ⟨j, hj, rfl⟩⟩
      · simp only [mem_Icc] at hi hj
        have := hr.inj (show i ∈ Icc 1 h from ⟨by omega, by omega⟩)
          (show j ∈ Icc 1 h from ⟨by omega, by omega⟩) hij
        rw [mem_singleton_iff]; congr 1; omega
      · simp only [mem_Icc] at hi hj
        have := hr.inj (show i ∈ Icc 1 h from ⟨by omega, by omega⟩)
          (show j ∈ Icc 1 h from ⟨by omega, by omega⟩) hij
        rw [mem_singleton_iff]; congr 1; omega
      · exact absurd ⟨j, ⟨by have := hj.1; omega, hj.2.trans h5⟩, rfl⟩ (disjoint_left.1 d hx)
  · have q0 := hr.path (a := a) (b := a) h1 le_rfl (by omega)
    have q1 := hr.path (a := f) (b := f) (by omega) le_rfl h5
    have r1 := q0.link hl₁ p1.symm (by
        rw [disjoint_union_right]
        exact ⟨hr.disjoint h1 h2 (by omega), (seg_ne_of_disjoint d h1 (by omega)).symm⟩)
      (seg_ne_of_disjoint d₁ h1 (by omega)) (by
        rw [disjoint_union_right]
        exact ⟨seg_ne_of_disjoint d₁ (by omega) (by omega), d01.symm⟩)
    have r2 := r1.link hl₂ q1 (by
        simp only [disjoint_union_left]
        exact ⟨⟨hr.disjoint h1 (by omega) h5, hr.disjoint (by omega) h4 h5,
          seg_ne_of_disjoint d (by omega) h5⟩, seg_ne_of_disjoint d₁ (by omega) h5⟩) (by
        simp only [disjoint_union_right]
        exact ⟨⟨seg_ne_of_disjoint d₂ h1 (by omega), seg_ne_of_disjoint d₂ (by omega) (by omega),
          d02.symm⟩, d12.symm⟩) (seg_ne_of_disjoint d₂ (by omega) h5)
    have := hl₁.pos
    have := hl₂.pos
    refine ⟨a - a + ℓ₁ + ℓ + ℓ₂ + (f - f), by rw [Multiset.sum_add]; simp; omega, by simp; omega,
      r2.mono ?_⟩
    rintro x ((((hx | hx | hx) | hx) | hx) | hx)
    · exact .inl (hsub le_rfl (by omega) hx)
    · exact .inl (hsub (by omega) (by omega) hx)
    · exact .inr (.inl (.inl hx))
    · exact .inr (.inl (.inr hx))
    · exact .inl (hsub (by omega) le_rfl hx)
    · exact .inr (.inr hx)

/-- Savings along the whole rim make its length rich. -/
lemma Savings.rich (hr : Rim G c h) (s : Savings G c 1 h W D) (hD : 2 ≤ D.card)
    (hpos : ∀ d ∈ D, 0 < d) : Rich (cycleLengths G) D.card h := by
  refine ⟨D, rfl, hpos, fun D' hD' => ?_⟩
  obtain ⟨ℓ, e, h1, p⟩ := s D' hD'
  exact ⟨ℓ + 1, p.close (by omega) hr.wrap, by omega⟩

/-- A nested family of rectangles. -/
lemma exists_savings_of_nested (hr : Rim G c h) {a b e f ℓ₁ ℓ₂ : ℕ → ℕ} {U₁ U₂ : ℕ → Set V}
    (I : Finset ℕ)
    (hl₁ : ∀ i ∈ I, Link G (U₁ i) (c (a i)) (c (e i)) (ℓ₁ i))
    (hl₂ : ∀ i ∈ I, Link G (U₂ i) (c (b i)) (c (f i)) (ℓ₂ i))
    (d₁ : ∀ i ∈ I, Disjoint (U₁ i) (seg c 1 h)) (d₂ : ∀ i ∈ I, Disjoint (U₂ i) (seg c 1 h))
    (d12 : ∀ i ∈ I, Disjoint (U₁ i) (U₂ i))
    (dd : ∀ i ∈ I, ∀ j ∈ I, i < j → Disjoint (U₁ i ∪ U₂ i) (U₁ j ∪ U₂ j))
    (ho : ∀ i ∈ I, a i < b i ∧ b i ≤ e i ∧ e i < f i)
    (hs : ∀ i ∈ I, ℓ₁ i + ℓ₂ i < (b i - a i) + (f i - e i))
    (hn : ∀ i ∈ I, ∀ j ∈ I, i < j → b i < a j ∧ f j < e i) :
    ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ h → (∀ i ∈ I, lo ≤ a i ∧ f i ≤ hi) →
      ∃ D : Multiset ℕ, D.card = I.card ∧ (∀ d ∈ D, 0 < d) ∧
        ∃ W ⊆ ⋃ i ∈ I, U₁ i ∪ U₂ i, Savings G c lo hi W D := by
  induction I using Finset.induction_on_min with
  | empty =>
    intro lo hi h1 h2 h3 _
    exact ⟨0, by simp, by simp, ∅, empty_subset _, hr.savings_zero h1 h2 h3⟩
  | insert i I hi ih =>
    intro lo hi' h1 h2 h3 hb
    have hiI : i ∉ I := fun h => absurd (hi i h) (lt_irrefl _)
    have hmi := Finset.mem_insert_self i I
    have hm : ∀ {j}, j ∈ I → j ∈ insert i I := fun hj => Finset.mem_insert_of_mem hj
    obtain ⟨o1, o2, o3⟩ := ho i hmi
    obtain ⟨b1, b2⟩ := hb i hmi
    obtain ⟨D, hD, hDp, W, hW, s⟩ := ih (fun j hj => hl₁ j (hm hj)) (fun j hj => hl₂ j (hm hj))
      (fun j hj => d₁ j (hm hj)) (fun j hj => d₂ j (hm hj)) (fun j hj => d12 j (hm hj))
      (fun j hj k hk => dd j (hm hj) k (hm hk)) (fun j hj => ho j (hm hj))
      (fun j hj => hs j (hm hj)) (fun j hj k hk => hn j (hm hj) k (hm hk)) (b i) (e i) (by omega) o2
      (by omega) (fun j hj => by
        have := hn i hmi j (hm hj) (hi j hj)
        omega)
    have hWd : Disjoint (U₁ i ∪ U₂ i) W := disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, hj, hx2⟩ := mem_iUnion₂.1 (hW hx')
      exact disjoint_left.1 (dd i hmi j (hm hj) (hi j hj)) hx hx2
    have hWc : Disjoint W (seg c 1 h) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, hj, hx2⟩ := mem_iUnion₂.1 (hW hx)
      exact hx2.elim (fun h => disjoint_left.1 (d₁ j (hm hj)) h hx')
        fun h => disjoint_left.1 (d₂ j (hm hj)) h hx'
    rw [disjoint_union_left] at hWd
    have s1 := s.nest hr (hl₁ i hmi) (hl₂ i hmi) hWc (d₁ i hmi) (d₂ i hmi) hWd.1.symm hWd.2.symm
      (d12 i hmi) (by omega) o1 o2 o3 (by omega) (hs i hmi)
    have hall : Disjoint (W ∪ U₁ i ∪ U₂ i) (seg c 1 h) := by
      simp only [disjoint_union_left]
      exact ⟨⟨hWc, d₁ i hmi⟩, d₂ i hmi⟩
    have s2 := ((hr.savings_zero h1 b1 (by omega)).append hr h1 b1 (by omega) (by omega) s1
      (empty_disjoint _) hall (empty_disjoint _)).append hr h1 (by omega) b2 h3
      (hr.savings_zero (lo := f i) (hi := hi') (by omega) b2 h3) (by simpa using hall)
      (empty_disjoint _) (disjoint_empty _)
    refine ⟨_, ?_, ?_, _, ?_, s2⟩
    · simp [hD, hiI, add_comm]
    · intro d hd
      simp only [zero_add, add_zero, Multiset.mem_add, Multiset.mem_singleton] at hd
      rcases hd with rfl | hd
      · have := hs i hmi; omega
      · exact hDp d hd
    · rintro x ((hx | (hx | hx) | hx) | hx)
      · exact absurd hx (notMem_empty _)
      · obtain ⟨j, hj, hx2⟩ := mem_iUnion₂.1 (hW hx)
        exact mem_iUnion₂.2 ⟨j, hm hj, hx2⟩
      · exact mem_iUnion₂.2 ⟨i, hmi, .inl hx⟩
      · exact mem_iUnion₂.2 ⟨i, hmi, .inr hx⟩
      · exact absurd hx (notMem_empty _)

/-- The interior of a link. Every interior vertex is reached from the first end. -/
lemma Link.exists_interior (hl : Link G A u v ℓ) : ∃ W : Finset V, (W : Set V) ⊆ A ∧ W.card < ℓ ∧
    Link G W u v ℓ ∧ ∀ x ∈ W, NearIn G (insert u A) u x ℓ := by
  classical
  have hpos := hl.pos
  obtain ⟨hne, p, hp, hpl, hpA⟩ := hl
  refine ⟨(p.support.toFinset.erase u).erase v, ?_, ?_, ⟨hne, p, hp, hpl, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.coe_erase, List.coe_toFinset, mem_sdiff, mem_ofPred_eq, mem_singleton_iff] at hx
    rcases hpA x hx.1.1 with h1 | h1 | h1
    · exact absurd h1 hx.1.2
    · exact absurd h1 hx.2
    · exact h1
  · have h1 : p.support.toFinset.card = ℓ + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hpl]
    rw [Finset.card_erase_of_mem (by simp [hne.symm]), Finset.card_erase_of_mem (by simp), h1]
    omega
  · intro x hx
    by_cases h1 : x = u
    · exact .inl h1
    by_cases h2 : x = v
    · exact .inr (.inl h2)
    · exact .inr (.inr (by simp [h1, h2, hx]))
  · intro x hx
    simp only [Finset.mem_erase, List.mem_toFinset] at hx
    refine ⟨p.takeUntil x hx.2.2, hpl ▸ p.length_takeUntil_le_length _, fun y hy => ?_⟩
    have h1 : y ≠ v := by
      rintro rfl
      exact Walk.endpoint_notMem_support_takeUntil hp hx.2.2 (Ne.symm hx.1) hy
    rcases hpA y (p.support_takeUntil_subset_support _ hy) with h2 | h2 | h2
    · exact .inl h2
    · exact absurd h2 h1
    · exact .inr h2

/-- Two vertices that reach a common vertex through `A` are linked through `A`. -/
lemma Link.of_near {x : V} {i j : ℕ} (hne : u ≠ v) (h₁ : NearIn G (insert u A) u x i)
    (h₂ : NearIn G (insert v A) v x j) : ∃ ℓ ≤ i + j, Link G A u v ℓ := by
  obtain ⟨ℓ, h3, h4⟩ := ((h₁.mono_set (A' := insert u (insert v A))
    (insert_subset_insert (subset_insert _ _))).trans
    (h₂.symm.mono_set (A' := insert u (insert v A)) (subset_insert _ _))).exists_path
  exact ⟨ℓ, h3, hne, h4⟩

/-- A path ending in `C` starts with a link to another vertex of `C`. -/
lemma exists_first_hit (hne : u ≠ v) (hv : v ∈ C) (hp : PathIn G A u v ℓ) :
    ∃ x ∈ C, x ∈ A ∧ ∃ ℓ' ≤ ℓ, Link G (A \ C) u x ℓ' := by
  have key : ∀ {w z : V} (p : G.Walk w z), z ∈ C → (∀ x ∈ p.support, x ∈ A) →
      ∃ x ∈ C, x ∈ A ∧ ∃ q : G.Walk w x, q.length ≤ p.length ∧
        ∀ y ∈ q.support, y ∈ p.support ∧ (y = x ∨ y ∈ A \ C) := by
    intro w z p
    induction p with
    | nil =>
      intro hv h
      exact ⟨_, hv, h _ (by simp), .nil, le_rfl, by simp⟩
    | @cons w w' z hw p ih =>
      intro hv h
      by_cases hwC : w ∈ C
      · exact ⟨w, hwC, h w (by simp), .nil, by simp, by simp⟩
      · obtain ⟨x, h1, h2, q, h3, h4⟩ := ih hv fun x hx => h x (by simp [hx])
        refine ⟨x, h1, h2, .cons hw q, by simpa using h3, fun y hy => ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨by simp, .inr ⟨h _ (by simp), hwC⟩⟩
        · exact ⟨by simp [(h4 y hy).1], (h4 y hy).2⟩
  obtain ⟨p, p1, rfl, p3⟩ := hp
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hw p =>
    obtain ⟨-, h6⟩ := (Walk.cons_isPath_iff _ _).1 p1
    obtain ⟨x, h1, h2, q, h3, h4⟩ := key p hv fun x hx => p3 x (by simp [hx])
    obtain ⟨ℓ', h7, h8⟩ := NearIn.exists_path (A := insert u (insert x (A \ C)))
      (⟨.cons hw q, le_rfl, fun y hy => by
        rw [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact .inl rfl
        · exact .inr (h4 y hy).2⟩ : NearIn G _ u x _)
    exact ⟨x, h1, h2, ℓ', h7.trans (by simpa using h3),
      fun h => h6 (h ▸ (h4 x q.end_mem_support).1), h8⟩

end Erdos84CycleSets
