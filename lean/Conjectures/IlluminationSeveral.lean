/-
Illumination of a convex body times several planar bodies, after
`results/illumination-smooth-planar-products/PROOF.md`.
-/
import Conjectures.IlluminationPlanar

namespace IlluminationPlanar

open Finset Module

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Products of bodies -/

theorem Body.prod {A : Set E} {B : Set F} (hA : Body A) (hB : Body B) : Body (A ×ˢ B) :=
  ⟨hA.convex.prod hB.convex, hA.compact.prod hB.compact, by
    rw [interior_prod_eq]
    exact hA.solid.prod hB.solid⟩

theorem Body.pi {r : ℕ} {B : Fin r → Set F} (hB : ∀ k, Body (B k)) :
    Body (Set.univ.pi B) :=
  ⟨convex_pi fun k _ => (hB k).convex, isCompact_univ_pi fun k => (hB k).compact, by
    rw [interior_pi_set Set.finite_univ]
    exact Set.univ_pi_nonempty_iff.2 fun k => (hB k).solid⟩

/-- Illumination is carried by a continuous linear equivalence. -/
theorem Illuminates.image [DecidableEq G] (e : E ≃L[ℝ] G) {K : Set E} {D : Finset E}
    (h : Illuminates K D) : Illuminates (e '' K) (D.image e) := by
  intro y hy
  have fr : frontier (e '' K) = e '' frontier K := (e.toHomeomorph.image_frontier K).symm
  rw [fr] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨v, vD, t, t0, ht⟩ := h x hx
  refine ⟨e v, mem_image_of_mem _ vD, t, t0, ?_⟩
  have int : interior (e '' K) = e '' interior K := (e.toHomeomorph.image_interior K).symm
  rw [int, ← map_smul, ← map_add]
  exact Set.mem_image_of_mem _ ht

/-- Split off the first of the planar factors. -/
def split (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (r : ℕ) : (E × (Fin (r + 1) → F)) ≃L[ℝ] F × (E × (Fin r → F)) where
  toFun p := (p.2 0, p.1, Fin.tail p.2)
  invFun q := (q.2.1, Fin.cons q.1 q.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by
    unfold Fin.tail
    fun_prop
  continuous_invFun := by
    refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)

theorem split_image (r : ℕ) (A : Set E) (B : Fin (r + 1) → Set F) :
    split E F r '' (A ×ˢ Set.univ.pi B)
      = B 0 ×ˢ (A ×ˢ Set.univ.pi fun k : Fin r => B k.succ) := by
  ext ⟨x, a, y⟩
  constructor
  · rintro ⟨⟨a', z⟩, ⟨ha, hz⟩, e⟩
    change (z 0, a', Fin.tail z) = (x, a, y) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨hz 0 trivial, ha, fun k _ => hz k.succ trivial⟩
  · rintro ⟨hx, ha, hy⟩
    refine ⟨(a, Fin.cons x y), ⟨ha, fun k _ => ?_⟩, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) k
      · simpa using hx
      · simpa using hy j trivial
    · change ((Fin.cons x y : Fin (r + 1) → F) 0, a, Fin.tail (Fin.cons x y : Fin (r + 1) → F))
        = (x, a, y)
      rw [Fin.cons_zero, Fin.tail_cons]

/-! ### The lower bounds -/

section Lower

variable [FiniteDimensional ℝ E] {A : Set E}

omit [FiniteDimensional ℝ E] in
/-- One more planar factor at least doubles the length of an illuminating list. -/
theorem lower_step (plane : finrank ℝ F = 2) (hA : Body A) {r : ℕ} {B : Fin (r + 1) → Set F}
    (hB : ∀ k, Body (B k)) (d0 : 0 < finrank ℝ E) {m : ℕ}
    (ih : ∀ C : Finset (E × (Fin r → F)), Illuminates (A ×ˢ Set.univ.pi fun k : Fin r => B
        k.succ) C →
      m ≤ C.card)
    (D : Finset (E × (Fin (r + 1) → F))) (h : Illuminates (A ×ˢ Set.univ.pi B) D) :
    2 * m + 1 ≤ D.card := by
  classical
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ plane
  have : Nontrivial E := Module.nontrivial_of_finrank_pos d0
  have h' := h.image (split E F r)
  rw [split_image] at h'
  have rest : Body (A ×ˢ Set.univ.pi fun k : Fin r => B k.succ) := hA.prod (Body.pi fun k : Fin r
      => hB k.succ)
  have ne : 1 ≤ D.card := by
    obtain ⟨y, y0⟩ := exists_ne (0 : E)
    obtain ⟨f, fy⟩ := exists_dual_vector' ℝ y
    have f0 : f ≠ 0 := fun z => by
      rw [z] at fy
      exact y0 (norm_eq_zero.1 (by simpa using fy.symm))
    obtain ⟨a, ha, -⟩ := exists_support hA f f0
    obtain ⟨z, hz⟩ := (Body.pi hB).solid
    obtain ⟨v, vD, -⟩ := h _ (mem_frontier_prod hA.compact (Body.pi hB).compact
      (hA.compact.isClosed.frontier_subset ha) (interior_subset hz) (.inl ha))
    exact card_pos.2 ⟨v, vD⟩
  have := card_prod_ge (hB 0) rest (by omega) ih _ h'
    (by rw [plane, card_image_of_injective _ (split E F r).injective]; omega)
  rw [plane, card_image_of_injective _ (split E F r).injective] at this
  omega

/-- Without planar factors, one more direction than the dimension is needed. -/
theorem lower_zero (hA : Body A) (B : Fin 0 → Set F) (d0 : 0 < finrank ℝ E)
    (D : Finset (E × (Fin 0 → F))) (h : Illuminates (A ×ˢ Set.univ.pi B) D) :
    finrank ℝ E + 1 ≤ D.card := by
  classical
  have e : Set.univ.pi B = Set.univ :=
    Set.eq_univ_of_forall fun _ k _ => k.elim0
  have : Illuminates A (D.image Prod.fst) := by
    intro a ha
    have mem : (a, fun k : Fin 0 => k.elim0) ∈ frontier (A ×ˢ Set.univ.pi B) := by
      rw [e, frontier_prod_univ_eq]
      exact ⟨ha, Set.mem_univ _⟩
    obtain ⟨v, vD, t, t0, ht⟩ := h _ mem
    rw [interior_prod_eq] at ht
    exact ⟨v.1, mem_image_of_mem _ vD, t, t0, ht.1⟩
  exact (finrank_lt_card hA this d0).trans_le card_image_le

/-- **The lower bound for any number of planar factors**: `(d + 2) 2^r - 1`. -/
theorem several_lower (plane : finrank ℝ F = 2) (hA : Body A) (d0 : 0 < finrank ℝ E) :
    ∀ (r : ℕ) (B : Fin r → Set F), (∀ k, Body (B k)) → ∀ D : Finset (E × (Fin r → F)),
      Illuminates (A ×ˢ Set.univ.pi B) D → (finrank ℝ E + 2) * 2 ^ r ≤ D.card + 1 := by
  intro r
  induction r with
  | zero =>
    intro B _ D h
    have := lower_zero hA B d0 D h
    omega
  | succ r ih =>
    intro B hB D h
    have pos : 1 ≤ (finrank ℝ E + 2) * 2 ^ r :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    have := lower_step plane hA hB d0 (m := (finrank ℝ E + 2) * 2 ^ r - 1)
      (fun C hC => by
        have := ih (fun k : Fin r => B k.succ) (fun k => hB k.succ) C hC
        omega) D h
    rw [pow_succ, ← mul_assoc]
    omega

/-- **The parity gain persists**: in odd dimension `(2 d + 5) 2^(r-1) - 1` directions are
needed. -/
theorem several_lower_odd (plane : finrank ℝ F = 2) (hA : Body A) (dodd : Odd (finrank ℝ E)) :
    ∀ (r : ℕ) (B : Fin (r + 1) → Set F), (∀ k, Body (B k)) →
      ∀ D : Finset (E × (Fin (r + 1) → F)),
        Illuminates (A ×ˢ Set.univ.pi B) D → (2 * finrank ℝ E + 5) * 2 ^ r ≤ D.card + 1 := by
  classical
  have d0 := dodd.pos
  intro r
  induction r with
  | zero =>
    intro B hB D h
    have h' := h.image (split E F 0)
    rw [split_image] at h'
    have : Illuminates (A ×ˢ B 0) ((D.image (split E F 0)).image fun q => (q.2.1, q.1)) := by
      intro x hx
      have e : Set.univ.pi (fun k : Fin 0 => B k.succ) = Set.univ :=
        Set.eq_univ_of_forall fun _ k _ => k.elim0
      have mem : (x.2, x.1, fun k : Fin 0 => k.elim0)
          ∈ frontier (B 0 ×ˢ (A ×ˢ Set.univ.pi fun k : Fin 0 => B k.succ)) := by
        have cl := (hA.compact.isClosed.prod (hB 0).compact.isClosed)
        rw [cl.frontier_eq] at hx
        rw [((hB 0).compact.isClosed.prod
          (hA.prod (Body.pi fun k : Fin 0 => hB k.succ)).compact.isClosed).frontier_eq, e]
        refine ⟨⟨hx.1.2, hx.1.1, Set.mem_univ _⟩, fun c => hx.2 ?_⟩
        rw [interior_prod_eq, interior_prod_eq, interior_univ] at c
        rw [interior_prod_eq]
        exact ⟨c.2.1, c.1⟩
      obtain ⟨v, vD, t, t0, ht⟩ := h' _ mem
      refine ⟨(v.2.1, v.1), mem_image_of_mem _ vD, t, t0, ?_⟩
      rw [interior_prod_eq, interior_prod_eq] at ht
      rw [interior_prod_eq]
      exact ⟨ht.2.1, ht.1⟩
    have low := planar_lower_odd plane hA (hB 0) this dodd
    have c1 : ((D.image (split E F 0)).image fun q => (q.2.1, q.1)).card
        ≤ (D.image (split E F 0)).card := card_image_le
    have c2 : (D.image (split E F 0)).card ≤ D.card := card_image_le
    omega
  | succ r ih =>
    intro B hB D h
    have pos : 1 ≤ (2 * finrank ℝ E + 5) * 2 ^ r :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    have := lower_step plane hA hB d0 (m := (2 * finrank ℝ E + 5) * 2 ^ r - 1)
      (fun C hC => by
        have := ih (fun k : Fin (r + 1) => B k.succ) (fun k => hB k.succ) C hC
        omega) D h
    rw [pow_succ, ← mul_assoc]
    omega

end Lower

/-! ### The angle-doubling construction -/

/-- Indices whose values alternate in parity. -/
def Alternates (b : ℕ) (a : ℕ → ℕ) : Prop := ∀ i < b, Even (a i + i + a 0)

/-- Deleting an even cyclic block from an alternating list leaves an alternating list, and the
sorted order of the survivors is a rotation of their cyclic order. -/
theorem keep_block {b c s : ℕ} (sb : s < b) (_c0 : 0 < c) (cb : c ≤ b) (even : Even (b - c)) :
    ∃ (j : ℕ → ℕ) (t : ℕ), (∀ m n, m < n → n < c → j m < j n) ∧ (∀ m < c, j m < b) ∧
      (∀ m < c, Even (j m + m + j 0)) ∧ ∀ i < c, j ((i + t) % c) = (s + i) % b := by
  rw [Nat.even_iff] at even
  by_cases wrap : s + c ≤ b
  · refine ⟨fun m => s + m, 0, fun m n mn _ => by dsimp only; omega,
      fun m mc => by dsimp only; omega, fun m _ => by rw [Nat.even_iff]; dsimp only; omega, fun i
          ic => ?_⟩
    dsimp only
    rw [add_zero, Nat.mod_eq_of_lt ic, Nat.mod_eq_of_lt (by omega)]
  · set w := s + c - b - 1 with hw
    refine ⟨fun m => if m ≤ w then m else m + (b - c), w + 1, fun m n mn _ => ?_,
      fun m mc => ?_, fun m _ => ?_, fun i ic => ?_⟩
    · dsimp only
      split_ifs <;> omega
    · dsimp only
      split_ifs <;> omega
    · rw [Nat.even_iff]
      simp only [Nat.zero_le, ite_true]
      split_ifs <;> omega
    dsimp only
    by_cases h : s + i < b
    · have e : (i + (w + 1)) % c = i + (w + 1) := Nat.mod_eq_of_lt (by omega)
      rw [e, ite_eq_right (by omega), Nat.mod_eq_of_lt h]
      omega
    · have e : (i + (w + 1)) % c = i + (w + 1) - c := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have e' : (s + i) % b = s + i - b := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e, e', ite_eq_left (by omega)]
      omega

/-- The state of the selection: `b` surviving indices below `N` with alternating parity, whose
angles `M a / N` (in turns) lie in cyclic order with gaps at least `M / N`. -/
structure State (N M b : ℕ) where
  a : ℕ → ℕ
  t : ℕ
  y : ℤ → ℝ
  mono : ∀ m n, m < n → n < b → a m < a n
  lt : ∀ m < b, a m < N
  alt : Alternates b a
  period : ∀ n, y (n + b) = y n + 1
  gap : ∀ n, y n + M / N ≤ y (n + 1)
  angle : ∀ i < b, ∃ z : ℤ, y i = (M * a ((i + t) % b) : ℕ) / (N : ℝ) + z

namespace State

variable {N M b : ℕ}

theorem add_mul (S : State N M b) (n q : ℤ) : S.y (n + q * b) = S.y n + q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show n + ((q : ℤ) + 1) * b = n + q * b + b by ring, S.period, ih]
    push_cast
    ring
  | pred q ih =>
    have := S.period (n + (-(q : ℤ) - 1) * b)
    rw [show n + (-(q : ℤ) - 1) * b + b = n + -(q : ℤ) * b by ring, ih] at this
    push_cast at this ⊢
    linarith

theorem gap_add (S : State N M b) (n : ℤ) (k : ℕ) : S.y n + k * (M / N) ≤ S.y (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := S.gap (n + k)
    push_cast
    rw [← add_assoc n]
    linarith

/-- The angle of the entry at any integer position. -/
theorem angle_int (S : State N M b) (b0 : 0 < b) (n : ℤ) :
    ∃ z : ℤ, S.y n = (M * S.a (((n % b).toNat + S.t) % b) : ℕ) / (N : ℝ) + z := by
  have bz : (0 : ℤ) < b := by exact_mod_cast b0
  have r0 := Int.emod_nonneg n bz.ne'
  have rb := Int.emod_lt_of_pos n bz
  obtain ⟨z, hz⟩ := S.angle (n % b).toNat (by omega)
  refine ⟨z + n / b, ?_⟩
  have split : n = ((n % b).toNat : ℤ) + n / b * b := by
    rw [Int.toNat_of_nonneg r0]
    exact (Int.emod_add_ediv_mul n b).symm
  conv_lhs => rw [split, S.add_mul, hz]
  push_cast
  ring

end State

/-- One step of the construction: keep the `c` survivors inside the half turn starting at `φ`,
then double all angles. -/
theorem step {N M b c ε : ℕ} (S : State N M b) (M0 : 0 < M) (N0 : 0 < N) (c0 : 0 < c)
    (ε0 : 0 < ε) (hb : b = 2 * c + ε) (hN : 2 * M * (c + ε) = N + ε) (even : Even (c + ε)) (φ : ℝ) :
    ∃ T : State N (2 * M) c, ∀ m < c, ∃ i < b, T.a m = S.a i ∧
      ∃ z : ℤ, φ < (M * S.a i : ℕ) / (N : ℝ) + z ∧
        (M * S.a i : ℕ) / (N : ℝ) + z < φ + 1 / 2 := by
  have cb : c ≤ b := by omega
  have b0 : 0 < b := by omega
  have Nr : (0 : ℝ) < N := by exact_mod_cast N0
  set δ : ℝ := M / N with hδ
  have δ0 : 0 < δ := div_pos (by exact_mod_cast M0) Nr
  have big : (1 : ℝ) / 2 < (c + ε) * δ := by
    have e : (2 : ℝ) * M * (c + ε) = N + ε := by exact_mod_cast hN
    have : (0 : ℝ) < ε := by exact_mod_cast ε0
    rw [hδ, mul_div_assoc', lt_div_iff₀ Nr]
    linarith
  have big' : (1 : ℝ) / 2 < (c + ε + 1) * δ := by linarith
  -- the first position past `φ`
  have shift : ∀ n q : ℤ, S.y (n + q * b) = S.y n + q := S.add_mul
  obtain ⟨i0, after, least⟩ : ∃ i0 : ℤ, φ < S.y i0 ∧ ∀ n, φ < S.y n → i0 ≤ n := by
    have mono : Monotone S.y := by
      intro m n mn
      have := S.gap_add m (n - m).toNat
      rw [show m + ((n - m).toNat : ℤ) = n by omega] at this
      have := mul_nonneg (Nat.cast_nonneg (n - m).toNat) δ0.le
      linarith
    refine Int.exists_least_of_bdd (P := fun n => φ < S.y n) ?_ ?_
    · refine ⟨(⌊φ - S.y 0⌋ - 1) * b, fun n hn => ?_⟩
      by_contra c'
      have := mono (le_of_lt (not_le.1 c'))
      rw [show (⌊φ - S.y 0⌋ - 1) * (b : ℤ) = 0 + (⌊φ - S.y 0⌋ - 1) * b by ring, shift] at this
      push_cast at this
      linarith [Int.floor_le (φ - S.y 0)]
    · refine ⟨0 + (⌊φ - S.y 0⌋ + 1) * b, ?_⟩
      rw [shift]
      push_cast
      linarith [Int.lt_floor_add_one (φ - S.y 0)]
  have mono : Monotone S.y := by
    intro m n mn
    have := S.gap_add m (n - m).toNat
    rw [show m + ((n - m).toNat : ℤ) = n by omega] at this
    have := mul_nonneg (Nat.cast_nonneg (n - m).toNat) δ0.le
    linarith
  have before : S.y (i0 - 1) ≤ φ := by
    by_contra c'
    have := least _ (not_le.1 c')
    omega
  have around : S.y (i0 + b) = S.y i0 + 1 := S.period i0
  have last : S.y (i0 + (c - 1 : ℕ)) < φ + 1 / 2 := by
    by_contra c'
    have h1 := S.gap_add (i0 + (c - 1 : ℕ)) (c + ε)
    have e : i0 + ((c - 1 : ℕ) : ℤ) + ((c + ε : ℕ) : ℤ) = i0 - 1 + b := by omega
    rw [e, S.period] at h1
    push_cast at h1
    linarith [not_lt.1 c']
  have span : S.y (i0 + (c - 1 : ℕ)) - S.y i0 ≤ 1 / 2 - δ := by
    have h1 := S.gap_add (i0 + (c - 1 : ℕ)) (c + ε + 1)
    have e : i0 + ((c - 1 : ℕ) : ℤ) + ((c + ε + 1 : ℕ) : ℤ) = i0 + b := by omega
    rw [e, around] at h1
    push_cast at h1
    linarith
  -- the survivors
  have bz : (0 : ℤ) < b := by exact_mod_cast b0
  set s0 := (i0 % (b : ℤ)).toNat with hs0
  have s0b : s0 < b := by
    have := Int.emod_lt_of_pos i0 bz
    have := Int.emod_nonneg i0 bz.ne'
    omega
  set s := (s0 + S.t) % b with hs
  have sb : s < b := Nat.mod_lt _ b0
  have evenbc : Even (b - c) := by
    have : b - c = c + ε := by omega
    rwa [this]
  obtain ⟨j, t, jmono, jlt, jalt, rot⟩ := keep_block sb c0 cb evenbc
  have cz : (0 : ℤ) < c := by exact_mod_cast c0
  -- the angle of the `i`-th survivor in cyclic order
  have point : ∀ i < c, ∃ z : ℤ, S.y (i0 + i) = (M * S.a ((s + i) % b) : ℕ) / (N : ℝ) + z := by
    intro i ic
    obtain ⟨z, hz⟩ := S.angle_int b0 (i0 + i)
    refine ⟨z, ?_⟩
    have e : (((i0 + i) % (b : ℤ)).toNat + S.t) % b = (s + i) % b := by
      have m : ((i0 + i) % (b : ℤ)).toNat = (s0 + i) % b := by
        have h0 := Int.emod_nonneg i0 bz.ne'
        have : ((i0 + i) % (b : ℤ)) = (((s0 + i) % b : ℕ) : ℤ) := by
          rw [Int.natCast_mod, Nat.cast_add, hs0, Int.toNat_of_nonneg h0, Int.emod_add_emod]
        rw [this, Int.toNat_natCast]
      rw [m, hs, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
    rwa [e] at hz
  have inside : ∀ i < c, φ < S.y (i0 + i) ∧ S.y (i0 + i) < φ + 1 / 2 := by
    intro i ic
    exact ⟨after.trans_le (mono (by omega)), lt_of_le_of_lt (mono (by omega)) last⟩
  set y' : ℤ → ℝ := fun n => 2 * S.y (i0 + n % (c : ℤ)) + (n / (c : ℤ) : ℤ) with hy'
  have rem : ∀ n : ℤ, ∃ k < c, n % (c : ℤ) = k := by
    intro n
    have h0 := Int.emod_nonneg n cz.ne'
    have h1 := Int.emod_lt_of_pos n cz
    exact ⟨(n % (c : ℤ)).toNat, by omega, by omega⟩
  refine ⟨{
    a := fun m => S.a (j m)
    t := t
    y := y'
    mono := fun m n mn nc => S.mono _ _ (jmono m n mn nc) (jlt n nc)
    lt := fun m mc => S.lt _ (jlt m mc)
    alt := fun m mc => ?_
    period := fun n => ?_
    gap := fun n => ?_
    angle := fun i ic => ?_ }, fun m mc => ?_⟩
  · have h1 := S.alt _ (jlt m mc)
    have h2 := S.alt _ (jlt 0 c0)
    have h3 := jalt m mc
    dsimp only
    rw [Nat.even_iff] at *
    omega
  · have e1 : (n + c) % (c : ℤ) = n % c := Int.add_emod_right ..
    have e2 : (n + c) / (c : ℤ) = n / c + 1 := by
      have := Int.add_mul_ediv_right n 1 cz.ne'
      rwa [one_mul] at this
    simp only [hy', e1, e2]
    push_cast
    ring
  · have cast2 : ((2 * M : ℕ) : ℝ) / N = 2 * δ := by
      rw [hδ]
      push_cast
      ring
    rw [cast2]
    obtain ⟨k, kc, hk⟩ := rem n
    have dm := Int.emod_add_ediv_mul n c
    by_cases inner : k + 1 < c
    · have u := (Int.ediv_emod_unique (a := n + 1) (r := (k : ℤ) + 1) (q := n / c) cz).2
        ⟨by rw [← hk, mul_comm]; omega, by omega, by exact_mod_cast inner⟩
      simp only [hy', u.1, u.2, hk]
      have := S.gap (i0 + k)
      rw [← add_assoc i0]
      linarith
    · have u := (Int.ediv_emod_unique (a := n + 1) (r := 0) (q := n / c + 1) cz).2
        ⟨by
          have : (k : ℤ) + 1 = c := by omega
          rw [hk] at dm
          linear_combination dm - this, le_rfl, cz⟩
      have kl : k = c - 1 := by omega
      simp only [hy', u.1, u.2, hk, add_zero, kl]
      push_cast
      have := span
      linarith
  · have icz : (i : ℤ) % c = i := Int.emod_eq_of_lt (by omega) (by exact_mod_cast ic)
    have icd : (i : ℤ) / c = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast ic)
    obtain ⟨z, hz⟩ := point i ic
    refine ⟨2 * z, ?_⟩
    rw [rot i ic]
    simp only [hy', icz, icd, Int.cast_zero, add_zero, hz]
    push_cast
    ring
  · -- every new index is one of the survivors
    obtain ⟨i, ic, e⟩ : ∃ i < c, (i + t) % c = m := by
      refine ⟨(m + c - t % c) % c, Nat.mod_lt _ c0, ?_⟩
      have := Nat.mod_lt t c0
      rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
        show m + c - t % c + t % c = m + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt mc]
    have jm : j m = (s + i) % b := e ▸ rot i ic
    obtain ⟨z, hz⟩ := point i ic
    refine ⟨j m, jlt m mc, rfl, z, ?_⟩
    rw [jm, ← hz]
    exact inside i ic

/-- The negative side of a normal is an open half turn. -/
theorem half_turn (α β : ℝ) (ne : α ≠ 0 ∨ β ≠ 0) : ∃ φ : ℝ, ∀ x : ℝ,
    (∃ z : ℤ, φ < x + z ∧ x + z < φ + 1 / 2) →
      α * Real.cos (2 * Real.pi * x) + β * Real.sin (2 * Real.pi * x) < 0 := by
  set w : ℂ := ⟨α, β⟩ with hw
  have w0 : w ≠ 0 := fun h => by
    rcases ne with ne | ne
    exacts [ne (congrArg Complex.re h), ne (congrArg Complex.im h)]
  have R0 : 0 < ‖w‖ := norm_pos_iff.2 w0
  have a : α = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
  have b : β = ‖w‖ * Real.sin w.arg := (Complex.norm_mul_sin_arg w).symm
  have pi := Real.pi_pos
  refine ⟨w.arg / (2 * Real.pi) + 1 / 4, fun x ⟨z, lo, hi⟩ => ?_⟩
  have ψ : w.arg = 2 * Real.pi * (w.arg / (2 * Real.pi)) := by field_simp
  rw [← Real.cos_add_int_mul_two_pi (2 * Real.pi * x) z,
    ← Real.sin_add_int_mul_two_pi (2 * Real.pi * x) z]
  set θ := 2 * Real.pi * x + z * (2 * Real.pi) with hθ
  have e : α * Real.cos θ + β * Real.sin θ = ‖w‖ * Real.cos (θ - w.arg) := by
    conv_lhs => rw [a, b]
    rw [Real.cos_sub]
    ring
  have θ' : θ = 2 * Real.pi * (x + z) := by
    rw [hθ]
    ring
  have l := mul_lt_mul_of_pos_left lo (by positivity : 0 < 2 * Real.pi)
  have h := mul_lt_mul_of_pos_left hi (by positivity : 0 < 2 * Real.pi)
  rw [e]
  refine mul_neg_of_pos_of_neg R0 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_)
  · rw [θ']
    nlinarith
  · rw [θ']
    nlinarith

/-- After all the selections `d + 1` indices remain, on the chosen side of every normal. -/
theorem select {d r N ε : ℕ} (ε0 : 0 < ε) (ε2 : ε ≤ 2) (parity : Even (d + 1 + ε))
    (hN : N + ε = (d + 1 + ε) * 2 ^ r) (φ : ℕ → ℝ) :
    ∃ a : ℕ → ℕ, (∀ m n, m < n → n < d + 1 → a m < a n) ∧ (∀ m < d + 1, a m < N) ∧
      Alternates (d + 1) a ∧ ∀ m < d + 1, ∀ k < r, ∃ z : ℤ,
        φ k < (2 ^ k * a m : ℕ) / (N : ℝ) + z ∧ (2 ^ k * a m : ℕ) / (N : ℝ) + z < φ k + 1 / 2 := by
  -- the number of survivors after `k` steps
  set size : ℕ → ℕ := fun k => (d + 1 + ε) * 2 ^ (r - k) - ε with hsize
  have big : ∀ e : ℕ, d + 1 + ε ≤ (d + 1 + ε) * 2 ^ e := fun e =>
    Nat.le_mul_of_pos_right _ (by positivity)
  have N0 : 0 < N := by
    have := big r
    omega
  have start : size 0 = N := by
    simp only [hsize, Nat.sub_zero]
    omega
  have main : ∀ k ≤ r, ∃ S : State N (2 ^ k) (size k), ∀ m < size k, ∀ k' < k, ∃ z : ℤ,
      φ k' < (2 ^ k' * S.a m : ℕ) / (N : ℝ) + z ∧
        (2 ^ k' * S.a m : ℕ) / (N : ℝ) + z < φ k' + 1 / 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [start]
      have Nr : (0 : ℝ) < N := by exact_mod_cast N0
      refine ⟨{
        a := id
        t := 0
        y := fun n => n / N
        mono := fun _ _ mn _ => mn
        lt := fun _ h => h
        alt := fun i _ => by
          rw [Nat.even_iff]
          simp only [id]
          omega
        period := fun n => by
          push_cast
          field_simp
        gap := fun n => by
          push_cast
          rw [add_div]
        angle := fun i ic => ⟨0, by
          simp [Nat.mod_eq_of_lt ic]⟩ }, fun _ _ k' hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro kr
      obtain ⟨S, old⟩ := ih (by omega)
      have half : (d + 1 + ε) * 2 ^ (r - k) = 2 * ((d + 1 + ε) * 2 ^ (r - (k + 1))) := by
        rw [show r - k = r - (k + 1) + 1 by omega, pow_succ]
        ring
      have c1 := big (r - (k + 1))
      have hc : size (k + 1) + ε = (d + 1 + ε) * 2 ^ (r - (k + 1)) := by
        simp only [hsize]
        omega
      have hb : size k = 2 * size (k + 1) + ε := by
        simp only [hsize] at hc ⊢
        omega
      have hM : 2 * 2 ^ k * (size (k + 1) + ε) = N + ε := by
        rw [hc, hN, mul_comm 2, ← pow_succ,
          show (d + 1 + ε) * 2 ^ r = (d + 1 + ε) * (2 ^ (r - (k + 1)) * 2 ^ (k + 1)) by
            rw [← pow_add]
            congr 2
            omega]
        ring
      have even : Even (size (k + 1) + ε) := by
        rw [hc]
        exact parity.mul_right _
      obtain ⟨T, new⟩ := step S (by positivity) N0 (by omega : 0 < size (k + 1)) ε0 hb hM even
        (φ k)
      have eq : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
      revert new
      revert T
      rw [eq]
      intro T new
      refine ⟨T, fun m mc k' hk => ?_⟩
      obtain ⟨i, ib, e, cond⟩ := new m mc
      rw [e]
      rcases (Nat.lt_succ_iff_lt_or_eq.1 hk) with hk | rfl
      · exact old i ib k' hk
      · exact cond
  have last : size r = d + 1 := by
    simp only [hsize, Nat.sub_self, pow_zero, mul_one]
    omega
  obtain ⟨S, h⟩ := main r le_rfl
  revert h
  revert S
  rw [last]
  intro S h
  exact ⟨S.a, S.mono, S.lt, S.alt, h⟩


/-! ### The product with `r` smooth planar factors -/

/-- All sufficiently small steps along a lighting direction enter the interior. -/
theorem eventually_lights {K : Set G} {y w : G} (hK : Body K) (yK : y ∈ K) (h : Lights K y w) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), y + s • w ∈ interior K := by
  obtain ⟨t, t0, ht⟩ := h
  filter_upwards [Ioo_mem_nhdsGT t0] with s hs
  exact lights_mono hK yK hs.1 hs.2.le t0 ht

/-- Directions which pass every combination of functional tests illuminate the product. -/
theorem illuminates_several {A : Set E} (hA : Body A) (sA : Smooth A) [Nontrivial E]
    [Nontrivial F] {r : ℕ} {B : Fin r → Set F} (hB : ∀ k, Body (B k)) (sB : ∀ k, Smooth (B k))
    (D : Finset (E × (Fin r → F)))
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ g : Fin r → F →L[ℝ] ℝ, (∀ k, g k ≠ 0) →
      ∃ v ∈ D, f v.1 < 0 ∧ ∀ k, g k (v.2 k) < 0) :
    Illuminates (A ×ˢ Set.univ.pi B) D := by
  intro x hx
  have mem : x ∈ A ×ˢ Set.univ.pi B :=
    (hA.compact.isClosed.prod (Body.pi hB).compact.isClosed).frontier_subset hx
  obtain ⟨f, f0, tf⟩ := exists_test hA sA mem.1
  choose g g0 tg using fun k => exists_test (hB k) (sB k) (mem.2 k trivial)
  obtain ⟨v, vD, a, b⟩ := h f f0 g g0
  have all := (eventually_lights hA mem.1 (tf _ a)).and
    ((Filter.eventually_all.2 fun k => eventually_lights (hB k) (mem.2 k trivial) (tg k _ (b
        k))).and
      self_mem_nhdsWithin)
  obtain ⟨s, ha, hb, s0⟩ := all.exists
  refine ⟨v, vD, s, s0, ?_⟩
  rw [interior_prod_eq, interior_pi_set Set.finite_univ]
  exact ⟨ha, fun k _ => hb k⟩

/-- **The construction**: `(d + 1 + ε) 2^r - ε` directions illuminate the product of a smooth
`d`-dimensional body with `r` smooth planar bodies, where `ε` is `1` for even `d` and `2` for
odd `d`. -/
theorem several_upper [FiniteDimensional ℝ E] (plane : finrank ℝ F = 2) {A : Set E} (hA : Body A)
    (sA : Smooth A) (d0 : 0 < finrank ℝ E) {r : ℕ} {B : Fin r → Set F} (hB : ∀ k, Body (B k))
    (sB : ∀ k, Smooth (B k)) :
    ∃ D : Finset (E × (Fin r → F)), Illuminates (A ×ˢ Set.univ.pi B) D ∧
      D.card + (1 + finrank ℝ E % 2)
        ≤ (finrank ℝ E + 1 + (1 + finrank ℝ E % 2)) * 2 ^ r := by
  classical
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ plane
  have : Nontrivial E := Module.nontrivial_of_finrank_pos d0
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ plane
  set d := finrank ℝ E with hd
  set ε := 1 + d % 2 with hε
  have parity : Even (d + 1 + ε) := by
    rw [Nat.even_iff]
    omega
  obtain ⟨N, hN⟩ : ∃ N, N + ε = (d + 1 + ε) * 2 ^ r := by
    refine ⟨(d + 1 + ε) * 2 ^ r - ε, Nat.sub_add_cancel ?_⟩
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  let be : Basis (Fin d) ℝ E := Module.finBasisOfFinrankEq ℝ E hd.symm
  let bf : Basis (Fin 2) ℝ F := Module.finBasisOfFinrankEq ℝ F plane
  set u : ℕ → E := fun j => (-1 : ℝ) ^ j • ∑ l : Fin d, ((j : ℝ) ^ l.val) • be l with hu
  set v : ℕ → Fin r → F := fun j k =>
    Real.cos (2 * Real.pi * ((2 ^ k.val * j : ℕ) / (N : ℝ))) • bf 0
      + Real.sin (2 * Real.pi * ((2 ^ k.val * j : ℕ) / (N : ℝ))) • bf 1 with hv
  refine ⟨(range N).image fun j => (u j, v j), ?_, ?_⟩
  swap
  · have : ((range N).image fun j => (u j, v j)).card ≤ N :=
      card_image_le.trans (card_range N).le
    omega
  refine illuminates_several hA sA hB sB _ fun f f0 g g0 => ?_
  have normal : ∀ k : Fin r, g k (bf 0) ≠ 0 ∨ g k (bf 1) ≠ 0 := by
    intro k
    by_contra c
    rw [not_or, not_not, not_not] at c
    have z : (g k : F →ₗ[ℝ] ℝ) = 0 := bf.ext fun i => by
      fin_cases i
      exacts [by simpa using c.1, by simpa using c.2]
    exact g0 k (ContinuousLinearMap.ext fun x => DFunLike.congr_fun z x)
  choose φ hφ using fun k => half_turn _ _ (normal k)
  obtain ⟨a, mono, lt, alt, cond⟩ := select (d := d) (r := r) (N := N) (ε := ε) (by omega)
    (by omega) parity hN fun k => if h : k < r then φ ⟨k, h⟩ else 0
  obtain ⟨m, neg⟩ := moment_spans be (fun m : Fin (d + 1) => a m.val)
    (fun p q pq => mono _ _ pq q.isLt) (fun m => alt m.val m.isLt) f f0
  refine ⟨(u (a m.val), v (a m.val)),
    mem_image.2 ⟨a m.val, mem_range.2 (lt _ m.isLt), rfl⟩, neg, fun k => ?_⟩
  have c := cond m.val m.isLt k.val k.isLt
  rw [dite_eq_left k.isLt] at c
  have := hφ k _ c
  simp only [hv, map_add, map_smul, smul_eq_mul]
  linarith

/-- **Several smooth planar factors in even dimension**: the illumination number of the product
is exactly `(d + 2) 2^r - 1`. -/
theorem illumination_smooth_several [FiniteDimensional ℝ E] (plane : finrank ℝ F = 2) {A : Set E}
    (hA : Body A) (sA : Smooth A) (d0 : 0 < finrank ℝ E) (even : Even (finrank ℝ E)) {r : ℕ}
    {B : Fin r → Set F} (hB : ∀ k, Body (B k)) (sB : ∀ k, Smooth (B k)) :
    IsLeast {n | ∃ D : Finset (E × (Fin r → F)),
      Illuminates (A ×ˢ Set.univ.pi B) D ∧ D.card = n} ((finrank ℝ E + 2) * 2 ^ r - 1) := by
  have low : ∀ D : Finset (E × (Fin r → F)), Illuminates (A ×ˢ Set.univ.pi B) D →
      (finrank ℝ E + 2) * 2 ^ r - 1 ≤ D.card := by
    intro D h
    have := several_lower plane hA d0 r B hB D h
    omega
  refine ⟨?_, fun n ⟨D, h, e⟩ => e ▸ low D h⟩
  obtain ⟨D, h, le⟩ := several_upper plane hA sA d0 hB sB
  rw [Nat.even_iff.1 even] at le
  refine ⟨D, h, le_antisymm ?_ (low D h)⟩
  rw [show finrank ℝ E + 2 = finrank ℝ E + 1 + (1 + 0) by omega]
  omega

end IlluminationPlanar
