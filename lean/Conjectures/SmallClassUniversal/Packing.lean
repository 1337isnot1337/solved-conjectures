import Conjectures.SmallClassUniversal.Rows

/-!
# Trees with matched leaves that do not fit into one small graph

The analogue of Lemma 4 of the source (`exists_unpackable`).  A graph on `Fin M` of maximum degree at
most `D` is given by a function `ν : Fin M → Fin D → Fin M` that lists the neighbours of every
vertex.  If `h` is large compared with `D` and `M = (D+1)^(2h)`, there are `M` perfect matchings
with row systems such that no such graph contains all the corresponding trees with matched leaves.
-/

namespace SmallClassUniversal

open Finset

/-- The neighbour lists `ν` admit a map of the binary tree of depth `h` with leaves matched by `T`
that is injective on the leaves.  The image of the `q`-th vertex at height `j` is `img j q`. -/
def Fits {M D h : ℕ} (ν : Fin M → Fin D → Fin M) (T : PerfMatching h) : Prop :=
  ∃ img : ℕ → ℕ → Fin M, (∀ q < 2 ^ h, ∀ q' < 2 ^ h, img 0 q = img 0 q' → q = q') ∧
    (∀ j < h, ∀ q < 2 ^ (h - j), ∃ i, img j q = ν (img (j + 1) (q / 2)) i) ∧
    ∀ q < 2 ^ h, ∃ i, img 0 (T.f q) = ν (img 0 q) i

theorem card_fits_le {P : Type} [Finite P] {M D h : ℕ} (F : P → PerfMatching h)
    (hF : ∀ p q, (∀ l < 2 ^ h, (F p).f l = (F q).f l) → p = q) (ν : Fin M → Fin D → Fin M)
    (hD : 1 ≤ D) :
    Nat.card {p // Fits ν (F p)} ≤ M * D ^ (3 * 2 ^ h) := by
  have hex : ∀ p : {p // Fits ν (F p)}, ∃ (img : ℕ → ℕ → Fin M) (a : ℕ → ℕ → Fin D) (b : ℕ → Fin D),
      (∀ q < 2 ^ h, ∀ q' < 2 ^ h, img 0 q = img 0 q' → q = q') ∧
      (∀ j < h, ∀ q < 2 ^ (h - j), img j q = ν (img (j + 1) (q / 2)) (a j q)) ∧
      ∀ q < 2 ^ h, img 0 ((F p).f q) = ν (img 0 q) (b q) := by
    rintro ⟨p, img, h1, h2, h3⟩
    have d : Fin D := ⟨0, hD⟩
    have h2' : ∀ j q, ∃ i, j < h → q < 2 ^ (h - j) → img j q = ν (img (j + 1) (q / 2)) i := by
      intro j q
      by_cases hc : j < h ∧ q < 2 ^ (h - j)
      · obtain ⟨i, hi⟩ := h2 j hc.1 q hc.2; exact ⟨i, fun _ _ => hi⟩
      · exact ⟨d, fun h4 h5 => absurd ⟨h4, h5⟩ hc⟩
    have h3' : ∀ q, ∃ i, q < 2 ^ h → img 0 ((F p).f q) = ν (img 0 q) i := by
      intro q
      by_cases hc : q < 2 ^ h
      · obtain ⟨i, hi⟩ := h3 q hc; exact ⟨i, fun _ => hi⟩
      · exact ⟨d, fun h4 => absurd h4 hc⟩
    choose a ha using h2'
    choose b hb using h3'
    exact ⟨img, a, b, h1, fun j hj q hq => ha j q hj hq, hb⟩
  choose img a b h1 h2 h3 using hex
  let code : {p // Fits ν (F p)} → Fin M × (Fin (2 ^ (h + 1)) → Fin D) × (Fin (2 ^ h) → Fin D) :=
    fun p => (img p h 0, fun e => a p (h - Nat.log 2 e) (e - 2 ^ Nat.log 2 e), fun e => b p e)
  have hinj : Function.Injective code := by
    intro p p' hpp
    have e1 : img p h 0 = img p' h 0 := congrArg Prod.fst hpp
    have e2 : ∀ j ≤ h, ∀ q < 2 ^ (h - j), a p j q = a p' j q := by
      intro j hj q hq
      have hlog : Nat.log 2 (2 ^ (h - j) + q) = h - j := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
        rw [pow_succ]; omega
      have hlt : 2 ^ (h - j) + q < 2 ^ (h + 1) := by
        have : 2 ^ (h - j) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]; omega
      have := congrFun (congrArg (fun x => x.2.1) hpp) ⟨_, hlt⟩
      simp only [code, hlog, Nat.add_sub_cancel_left, show h - (h - j) = j by omega] at this
      exact this
    have e3 : ∀ q < 2 ^ h, b p q = b p' q := fun q hq =>
      congrFun (congrArg (fun x => x.2.2) hpp) ⟨q, hq⟩
    have e4 : ∀ n ≤ h, ∀ q < 2 ^ n, img p (h - n) q = img p' (h - n) q := by
      intro n
      induction n with
      | zero => intro _ q hq; obtain rfl : q = 0 := by simpa using hq
                exact e1
      | succ n ih =>
        intro hn q hq
        have hq' : q < 2 ^ (h - (h - (n + 1))) := by rwa [show h - (h - (n + 1)) = n + 1 by omega]
        rw [h2 p _ (by omega) q hq', h2 p' _ (by omega) q hq', e2 _ (by omega) q hq',
          show h - (n + 1) + 1 = h - n by omega, ih (by omega) _ (by rw [pow_succ] at hq; omega)]
    have e5 : ∀ q < 2 ^ h, img p 0 q = img p' 0 q := by
      intro q hq; have := e4 h le_rfl q hq; rwa [Nat.sub_self] at this
    apply Subtype.ext
    apply hF
    intro q hq
    apply h1 p _ ((F p).lt q hq) _ ((F p').lt q hq)
    rw [h3 p q hq, e5 _ ((F p').lt q hq), h3 p' q hq, e5 q hq, e3 q hq]
  refine (Nat.card_le_card_of_injective code hinj).trans (le_of_eq ?_)
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  rw [← pow_add]; congr 2; rw [pow_succ]; ring

/-- The union bound over all neighbour lists. -/
theorem exists_tuple {P : Type} [Finite P] {M D h : ℕ} (F : P → PerfMatching h)
    (hF : ∀ p q, (∀ l < 2 ^ h, (F p).f l = (F q).f l) → p = q) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hP : M ^ D * (M * D ^ (3 * 2 ^ h)) < Nat.card P) :
    ∃ t : Fin M → P, ∀ ν : Fin M → Fin D → Fin M, ¬ ∀ i, Fits ν (F (t i)) := by
  classical
  by_contra hc
  push Not at hc
  choose ν hν using hc
  have := Fintype.ofFinite P
  have hinj : Function.Injective (fun t : Fin M → P =>
      (⟨ν t, fun i => ⟨t i, hν t i⟩⟩ :
        Σ ν : Fin M → Fin D → Fin M, (Fin M → {p // Fits ν (F p)}))) := by
    intro t t' htt
    have h1 : ∀ (x y : Σ ν : Fin M → Fin D → Fin M, (Fin M → {p // Fits ν (F p)})), x = y →
        ∀ i, (x.2 i : P) = y.2 i := by rintro x _ rfl i; rfl
    funext i
    exact h1 _ _ htt i
  have h1 := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sigma] at h1
  have h2 : ∀ ν : Fin M → Fin D → Fin M,
      Fintype.card (Fin M → {p // Fits ν (F p)}) ≤ (M * D ^ (3 * 2 ^ h)) ^ M := by
    intro ν
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_left (card_fits_le F hF ν hD) M
  have h3 := h1.trans (Finset.sum_le_sum fun ν _ => h2 ν)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow,
    ← Nat.card_eq_fintype_card (α := P)] at h3
  exact absurd h3 (Nat.not_le.2 (Nat.pow_lt_pow_left hP (by omega)))

open Nat in
/-- The number of matchings beats the number of embeddings and the number of hosts. -/
theorem numeric {D s a κ : ℕ} (hs : 3 * (D + 1) ≤ s) (ha : a + κ = 10 * s) (ha6 : 6 * s ≤ a)
    (hκ : 1 ≤ κ) :
    ((D + 1) ^ (2 * (10 * s))) ^ D * ((D + 1) ^ (2 * (10 * s)) * D ^ (3 * 2 ^ (10 * s))) <
      (2 ^ a)! ^ 2 ^ (κ - 1) := by
  have h1 : 2 ^ ((a - 1) * 2 ^ (a - 1)) ≤ (2 ^ a)! := by
    have h := Nat.factorial_mul_pow_le_factorial (n := 2 ^ (a - 1)) (m := 2 ^ (a - 1))
    have h2 : 2 ^ (a - 1) + 2 ^ (a - 1) = 2 ^ a := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    rw [h2] at h
    refine le_trans ?_ h
    rw [pow_mul]
    calc (2 ^ (a - 1)) ^ 2 ^ (a - 1) ≤ (2 ^ (a - 1) + 1) ^ 2 ^ (a - 1) :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have h2 : 2 ^ ((a - 1) * 2 ^ (10 * s - 2)) ≤ (2 ^ a)! ^ 2 ^ (κ - 1) := by
    refine le_trans (le_of_eq ?_) (Nat.pow_le_pow_left h1 _)
    rw [← pow_mul, mul_assoc, ← pow_add]; congr 3; omega
  refine lt_of_lt_of_le ?_ h2
  have h3 : 2 * (10 * s) * (D + 1) ≤ 2 ^ (10 * s) := by
    have h4 : s < 2 ^ s := Nat.lt_two_pow_self
    have h5 : 2 ^ (10 * s) = 2 ^ s * 2 ^ s * 2 ^ (8 * s) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h6 : 2 ^ 8 ≤ 2 ^ (8 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : s * s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul h4.le h4.le
    rw [h5]
    calc 2 * (10 * s) * (D + 1) ≤ s * s * 2 ^ 8 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul h7 h6
  have h4 : 2 ^ (10 * s) = 4 * 2 ^ (10 * s - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have h5 : 0 < 2 ^ (10 * s - 2) := by positivity
  calc ((D + 1) ^ (2 * (10 * s))) ^ D * ((D + 1) ^ (2 * (10 * s)) * D ^ (3 * 2 ^ (10 * s)))
      ≤ ((D + 1) ^ (2 * (10 * s))) ^ D * ((D + 1) ^ (2 * (10 * s)) *
        (D + 1) ^ (3 * 2 ^ (10 * s))) := by gcongr; omega
    _ = (D + 1) ^ (2 * (10 * s) * (D + 1) + 3 * 2 ^ (10 * s)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ (D + 1) ^ (16 * 2 ^ (10 * s - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2 ^ (D + 1)) ^ (16 * 2 ^ (10 * s - 2)) :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((D + 1) * 16 * 2 ^ (10 * s - 2)) := by rw [← pow_mul]; congr 1; ring
    _ < 2 ^ ((a - 1) * 2 ^ (10 * s - 2)) := by
        apply Nat.pow_lt_pow_right (by norm_num)
        exact Nat.mul_lt_mul_of_pos_right (by omega) h5

/-- The analogue of Lemma 4: for `s ≥ 3 (D + 1)`, `h = 10 s` and `M = (D+1)^(2h)` there are `M`
matchings with row systems modulo `2 ^ s` that do not fit into one graph on `Fin M` of maximum
degree at most `D`. -/
theorem exists_unpackable {D s : ℕ} (hD : 1 ≤ D) (hs : 3 * (D + 1) ≤ s) :
    ∃ t : Fin ((D + 1) ^ (2 * (10 * s))) → PerfMatching (10 * s),
      (∀ i, RowSystem s (10 * s) (t i).f) ∧
      ∀ ν : Fin ((D + 1) ^ (2 * (10 * s))) → Fin D → Fin ((D + 1) ^ (2 * (10 * s))),
        ¬ ∀ i, Fits ν (t i) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  obtain ⟨P, _, F, h1, h2, a, κ, h3, h4, h5, h6⟩ := exists_matchings n
  obtain ⟨t, ht⟩ := exists_tuple F h1 hD (M := (D + 1) ^ (2 * (10 * (n + 1))))
    (Nat.one_le_pow _ _ (by omega)) (by rw [h6]; exact numeric hs h3 h4 h5)
  exact ⟨fun i => F (t i), fun i => h2 _, ht⟩

end SmallClassUniversal
