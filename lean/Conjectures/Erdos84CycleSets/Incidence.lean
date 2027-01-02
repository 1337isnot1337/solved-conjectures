import Conjectures.Erdos84CycleSets.Ranks
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Positivity

/-!
# Three incidences at a time

The estimate (1) of `ENDPOINTS.md`. A link `(a, b)` crossing a fixed cut is stored by its coordinates
`x = a + b` and `y = b - a`. The cycles or paths made from links enter only through the abstract
system `Forcing`, and the two settings of the written proof are two instances.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-- The lengths forced by three or four links in the configurations (2) and (3) of `ENDPOINTS.md`.
Links are pairs `(x, y)`. -/
structure Forcing (F : Finset (ℤ × ℤ)) (Len : Finset (ℤ × ℤ) → Set ℤ) (K s : ℤ) : Prop where
  three : ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, |q.2 - p.2| < q.1 - p.1 → |r.1 - p.1| < p.2 - r.2 →
    |r.1 - q.1| < q.2 - r.2 → K - r.2 - (q.1 - p.1) + 3 * s ∈ Len {p, q, r}
  four : ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, ∀ t ∈ F, |q.1 - p.1| < p.2 - q.2 → |t.2 - r.2| < t.1 - r.1 →
    q.1 - q.2 < r.1 - r.2 → p.1 + p.2 < r.1 + r.2 →
    K - (p.2 - q.2) - (t.1 - r.1) + 4 * s ∈ Len {p, q, r, t}

/-- At most `N` lengths arise by joining one of at most `Q` first objects of at most two links, one
of at most `Q` second objects of at most one link, and a fixed object of at most one link. -/
def FewLengths (F : Finset (ℤ × ℤ)) (Len : Finset (ℤ × ℤ) → Set ℤ) (Q N : ℕ) : Prop :=
  ∀ (A B : Finset ℤ) (g g' : ℤ → Finset (ℤ × ℤ)) (e : Finset (ℤ × ℤ)), #A ≤ Q → #B ≤ Q → #e ≤ 1 →
    e ⊆ F → (∀ i ∈ A, #(g i) ≤ 2 ∧ g i ⊆ F) → (∀ j ∈ B, #(g' j) ≤ 1 ∧ g' j ⊆ F) →
    ∀ T : Finset ℤ, (∀ l ∈ T, ∃ i ∈ A, ∃ j ∈ B, l ∈ Len (g i ∪ g' j ∪ e)) → #T ≤ N

section

variable {F : Finset (ℤ × ℤ)}

/-- The `x` coordinates in the row of height `y`. -/
def rowOf (F : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ := (F.filter fun p => p.2 = y).image Prod.fst

/-- The `y` coordinates in the column over `x`. -/
def colOf (F : Finset (ℤ × ℤ)) (x : ℤ) : Finset ℤ := (F.filter fun p => p.1 = x).image Prod.snd

@[simp] lemma mem_rowOf {x y : ℤ} : x ∈ rowOf F y ↔ (x, y) ∈ F := by
  simp [rowOf]

@[simp] lemma mem_colOf {x y : ℤ} : y ∈ colOf F x ↔ (x, y) ∈ F := by
  simp [colOf]

lemma card_lost_row (F : Finset (ℤ × ℤ)) (t : ℕ) :
    #{p ∈ F | #{x ∈ rowOf F p.2 | p.1 < x} < t} ≤ t * #(F.image Prod.snd) := by
  refine (card_le_mul_card_image (f := Prod.snd) _ t fun y _ => ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_image (filter_subset _ _))))
  refine le_trans ?_ (card_few_above (rowOf F y) t)
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_
  · obtain ⟨hp1, rfl⟩ := mem_filter.1 hp
    obtain ⟨hp2, h⟩ := mem_filter.1 hp1
    exact mem_filter.2 ⟨mem_rowOf.2 hp2, h⟩
  · exact Prod.ext h ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)

lemma card_lost_col (F : Finset (ℤ × ℤ)) (t : ℕ) :
    #{p ∈ F | #{y ∈ colOf F p.1 | y < p.2} < t} ≤ t * #(F.image Prod.fst) := by
  refine (card_le_mul_card_image (f := Prod.fst) _ t fun x _ => ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_image (filter_subset _ _))))
  refine le_trans ?_ (card_few_below (colOf F x) t)
  refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq h => ?_
  · obtain ⟨hp1, rfl⟩ := mem_filter.1 hp
    obtain ⟨hp2, h⟩ := mem_filter.1 hp1
    exact mem_filter.2 ⟨mem_colOf.2 hp2, h⟩
  · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h

variable {Len : Finset (ℤ × ℤ) → Set ℤ} {K s : ℤ} {Q N : ℕ}

/-- Points whose first `t` successors in the row are closer than the predecessors of ranks `v` to
`2 v - 1` in the column. -/
private def Near (F : Finset (ℤ × ℤ)) (t v : ℕ) (p : ℤ × ℤ) : Prop :=
  ∀ x ∈ rowOf F p.2, p.1 < x → up (rowOf F p.2) p.1 x ≤ t →
    ∀ y ∈ colOf F p.1, y < p.2 → v ≤ dn (colOf F p.1) y p.2 → x - p.1 < p.2 - y

private lemma near_case (hF : Forcing F Len K s) (hN : FewLengths F Len Q N)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) F)
    (hR : #(F.image Prod.fst) ≤ Q) (hS : #(F.image Prod.snd) ≤ Q) {t v : ℕ} (hv : 1 ≤ v)
    {P : Finset (ℤ × ℤ)} (hP : P ⊆ F)
    (h1 : ∀ p ∈ P, t ≤ #{x ∈ rowOf F p.2 | p.1 < x})
    (h2 : ∀ p ∈ P, 2 * v ≤ #{y ∈ colOf F p.1 | y < p.2})
    (h3 : ∀ p ∈ P, Near F t v p) : #P * t ≤ 2 * (N * #(F.image Prod.fst)) := by
  classical
  let Suc : ℤ × ℤ → Finset ℤ := fun p =>
    (rowOf F p.2).filter fun x => p.1 < x ∧ 1 ≤ up (rowOf F p.2) p.1 x ∧ up (rowOf F p.2) p.1 x ≤ t
  let Pre : ℤ × ℤ → Finset ℤ := fun p => (colOf F p.1).filter fun y =>
    y < p.2 ∧ v ≤ dn (colOf F p.1) y p.2 ∧ dn (colOf F p.1) y p.2 ≤ 2 * v - 1
  have cS : ∀ p ∈ P, #(Suc p) = t := fun p hp => by
    have := card_up (rowOf F p.2) p.1 (i := 1) le_rfl (h1 p hp)
    simpa using this
  have cP : ∀ p ∈ P, #(Pre p) = v := fun p hp => by
    have := card_dn (colOf F p.1) p.2 (j := 2 * v - 1) hv (by have := h2 p hp; omega)
    simp only [Pre]; omega
  let D := P.sigma fun p => Suc p ×ˢ Pre p
  have cD : #D = #P * (t * v) := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p hp => by rw [card_product, cS p hp, cP p hp]
  have hD : ∀ d ∈ D, d.1 ∈ P ∧ (d.2.1, d.1.2) ∈ F ∧ d.1.1 < d.2.1 ∧
      up (rowOf F d.1.2) d.1.1 d.2.1 ≤ t ∧ (d.1.1, d.2.2) ∈ F ∧ d.2.2 < d.1.2 ∧
      v ≤ dn (colOf F d.1.1) d.2.2 d.1.2 ∧ dn (colOf F d.1.1) d.2.2 d.1.2 ≤ 2 * v - 1 := by
    intro d hd
    obtain ⟨k1, k2⟩ := mem_sigma.1 hd
    obtain ⟨k3, k4⟩ := mem_product.1 k2
    obtain ⟨k5, k6, -, k7⟩ := mem_filter.1 k3
    obtain ⟨k8, k9, k10, k11⟩ := mem_filter.1 k4
    exact ⟨k1, mem_rowOf.1 k5, k6, k7, mem_colOf.1 k8, k9, k10, k11⟩
  let φ : (Σ _ : ℤ × ℤ, ℤ × ℤ) → ℤ × ℤ × ℤ := fun d => (d.2.1, d.1.1, d.2.2)
  have c1 : #D ≤ (2 * v) * #(D.image φ) := by
    refine card_le_mul_card_image _ _ fun τ hτ => ?_
    obtain ⟨d₀, hd₀, rfl⟩ := mem_image.1 hτ
    have hy : d₀.2.2 ∈ colOf F d₀.1.1 := mem_colOf.2 (hD _ hd₀).2.2.2.2.1
    refine le_trans ?_ (card_dn_fiber (colOf F d₀.1.1) hy (2 * v))
    refine card_le_card_of_injOn (fun d => d.1.2) (fun d hd => ?_) fun d hd d' hd' h => ?_
    · obtain ⟨hd, he⟩ := mem_filter.1 hd
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hD d hd
      simp only [φ, Prod.mk.injEq] at he
      rw [he.2.2] at k6
      rw [he.2.1, he.2.2] at k8
      refine mem_filter.2 ⟨mem_colOf.2 ?_, k6, by simp only; omega⟩
      rw [← he.2.1]; exact hP k1
    · have e1 := (mem_filter.1 hd).2
      have e2 := (mem_filter.1 hd').2
      simp only [φ, Prod.mk.injEq] at e1 e2 h
      obtain ⟨⟨a, b⟩, c, e⟩ := d
      obtain ⟨⟨a', b'⟩, c', e'⟩ := d'
      simp only at e1 e2 h
      obtain ⟨rfl, rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl, rfl⟩ := e2
      rw [h]
  have c2 : #(D.image φ) ≤ N * #(F.image Prod.fst) := by
    refine (card_le_mul_card_image (f := fun τ => τ.1) _ N fun x' hx' => ?_).trans
      (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))
    swap
    · obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hx
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hτ
      exact mem_image.2 ⟨_, (hD d hd).2.1, rfl⟩
    set T := (D.image φ).filter fun τ => τ.1 = x' with hT
    have hT' : ∀ τ ∈ T, ∃ y₀, (τ.2.1, y₀) ∈ F ∧ (x', y₀) ∈ F ∧ τ.2.1 < x' ∧ (τ.2.1, τ.2.2) ∈ F ∧
        x' - τ.2.1 < y₀ - τ.2.2 := by
      intro τ hτ
      obtain ⟨h4, rfl⟩ := mem_filter.1 hτ
      obtain ⟨d, hd, rfl⟩ := mem_image.1 h4
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hD d hd
      exact ⟨d.1.2, hP k1, k2, k3, k5,
        h3 _ k1 _ (mem_rowOf.2 k2) k3 k4 _ (mem_colOf.2 k5) k6 k7⟩
    -- the two links over `x`, and the link of height `y`
    let Y : ℤ → ℤ := fun x =>
      if h : ((colOf F x) ∩ (colOf F x')).Nonempty then ((colOf F x) ∩ (colOf F x')).max' h else 0
    let U : ℤ → ℤ := fun y =>
      if h : ((rowOf F y).filter (· ≤ x')).Nonempty then ((rowOf F y).filter (· ≤ x')).max' h else 0
    have hY : ∀ x y₀, (x, y₀) ∈ F → (x', y₀) ∈ F → (x, Y x) ∈ F ∧ (x', Y x) ∈ F ∧ y₀ ≤ Y x := by
      intro x y₀ k1 k2
      have k3 : y₀ ∈ (colOf F x) ∩ (colOf F x') := mem_inter.2 ⟨mem_colOf.2 k1, mem_colOf.2 k2⟩
      have k4 : ((colOf F x) ∩ (colOf F x')).Nonempty := ⟨_, k3⟩
      simp only [Y, dite_eq_left k4]
      have k5 := mem_inter.1 (max'_mem _ k4)
      exact ⟨mem_colOf.1 k5.1, mem_colOf.1 k5.2, le_max' _ _ k3⟩
    have hU : ∀ x y, (x, y) ∈ F → x ≤ x' → (U y, y) ∈ F ∧ x ≤ U y ∧ U y ≤ x' := by
      intro x y k1 k2
      have k3 : x ∈ (rowOf F y).filter (· ≤ x') := mem_filter.2 ⟨mem_rowOf.2 k1, k2⟩
      have k4 : ((rowOf F y).filter (· ≤ x')).Nonempty := ⟨_, k3⟩
      simp only [U, dite_eq_left k4]
      have k5 := mem_filter.1 (max'_mem _ k4)
      exact ⟨mem_rowOf.1 k5.1, le_max' _ _ k3, k5.2⟩
    have hval : ∀ τ ∈ T, K - τ.2.2 - (x' - τ.2.1) + 3 * s ∈
        Len ({(τ.2.1, Y τ.2.1), (x', Y τ.2.1)} ∪ {(U τ.2.2, τ.2.2)} ∪ ∅) := by
      intro τ hτ
      obtain ⟨y₀, k1, k2, k3, k4, k5⟩ := hT' τ hτ
      obtain ⟨m1, m2, m3⟩ := hY _ _ k1 k2
      obtain ⟨m4, m5, m6⟩ := hU _ _ k4 k3.le
      have := hF.three _ m1 _ m2 _ m4 (by simp; omega)
        (by simp only [abs_lt]; constructor <;> linarith)
        (by simp only [abs_lt]; constructor <;> linarith)
      have e : ({(τ.2.1, Y τ.2.1), (x', Y τ.2.1)} ∪ {(U τ.2.2, τ.2.2)} ∪ ∅ : Finset (ℤ × ℤ)) =
          {(τ.2.1, Y τ.2.1), (x', Y τ.2.1), (U τ.2.2, τ.2.2)} := by
        ext z; simp only [union_empty, mem_union, mem_insert, mem_singleton]; tauto
      rw [e]; exact this
    have hcard : #T = #(T.image fun τ => K - τ.2.2 - (x' - τ.2.1) + 3 * s) := by
      refine (card_image_of_injOn fun τ hτ τ' hτ' h => ?_).symm
      obtain ⟨-, -, -, -, k4, -⟩ := hT' τ hτ
      obtain ⟨-, -, -, -, k4', -⟩ := hT' τ' hτ'
      have := hinj k4 k4' (by simp only at h ⊢; linarith)
      exact Prod.ext ((mem_filter.1 hτ).2.trans (mem_filter.1 hτ').2.symm) this
    have hFx : ∀ τ ∈ T, τ.2.1 ∈ F.image Prod.fst ∧ τ.2.2 ∈ F.image Prod.snd := by
      intro τ hτ
      obtain ⟨-, -, -, -, k4, -⟩ := hT' τ hτ
      exact ⟨mem_image.2 ⟨_, k4, rfl⟩, mem_image.2 ⟨_, k4, rfl⟩⟩
    have hres := hN (T.image fun τ => τ.2.1) (T.image fun τ => τ.2.2)
      (fun x => {(x, Y x), (x', Y x)}) (fun y => {(U y, y)}) ∅
      ((card_le_card (image_subset_iff.2 fun τ hτ => (hFx τ hτ).1)).trans hR)
      ((card_le_card (image_subset_iff.2 fun τ hτ => (hFx τ hτ).2)).trans hS)
      (by simp) (empty_subset _) ?_ ?_ (T.image fun τ => K - τ.2.2 - (x' - τ.2.1) + 3 * s) ?_
    · rw [← hcard] at hres; exact hres
    · intro x hx
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hx
      obtain ⟨y₀, k1, k2, k3, k4, k5⟩ := hT' τ hτ
      obtain ⟨m1, m2, m3⟩ := hY _ _ k1 k2
      refine ⟨card_le_two, ?_⟩
      intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact m1
      · rw [mem_singleton.1 hq]; exact m2
    · intro y hy
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hy
      obtain ⟨y₀, k1, k2, k3, k4, k5⟩ := hT' τ hτ
      refine ⟨by simp, singleton_subset_iff.2 (hU _ _ k4 k3.le).1⟩
    · intro l hl
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hl
      exact ⟨_, mem_image_of_mem _ hτ, _, mem_image_of_mem _ hτ, hval τ hτ⟩
  have h4 : #P * (t * v) ≤ 2 * v * (N * #(F.image Prod.fst)) :=
    cD ▸ c1.trans (Nat.mul_le_mul_left _ c2)
  refine le_of_mul_le_mul_right ?_ (show 0 < v by omega)
  calc #P * t * v = #P * (t * v) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- Points of one scale `D`. -/
private def Far (F : Finset (ℤ × ℤ)) (t v : ℕ) (D : ℤ) (p : ℤ × ℤ) : Prop :=
  (∀ y ∈ colOf F p.1, y < p.2 → dn (colOf F p.1) y p.2 ≤ v → p.2 - y < 2 * D) ∧
    ∀ x ∈ rowOf F p.2, p.1 < x → t ≤ up (rowOf F p.2) p.1 x → D < x - p.1

private lemma far_case (hF : Forcing F Len K s) (hN : FewLengths F Len Q N)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) F)
    (hR : #(F.image Prod.fst) ≤ Q) (hS : #(F.image Prod.snd) ≤ Q) {t v : ℕ}
    (ht : 1 ≤ t) {D : ℤ} (hD0 : 0 < D) {P : Finset (ℤ × ℤ)} (hP : P ⊆ F)
    (h2 : ∀ p ∈ P, v ≤ #{y ∈ colOf F p.1 | y < p.2}) (h3 : ∀ p ∈ P, Far F t v D p) :
    (#P - 8 * t * #(F.image Prod.snd)) * v ≤ 4 * (N * #(F.image Prod.snd)) := by
  classical
  set P' := P.filter fun p => ¬ #{x ∈ rowOf P p.2 | p.1 < x} < 8 * t with hP'
  have cP' : #P - 8 * t * #(F.image Prod.snd) ≤ #P' := by
    have k1 : #{p ∈ P | #{x ∈ rowOf P p.2 | p.1 < x} < 8 * t} + #P' = #P := by
      rw [hP']
      convert card_filter_add_card_filter_not (s := P)
        fun p => #{x ∈ rowOf P p.2 | p.1 < x} < 8 * t
    have k2 := card_lost_row P (8 * t)
    have k3 : 8 * t * #(P.image Prod.snd) ≤ 8 * t * #(F.image Prod.snd) :=
      Nat.mul_le_mul_left _ (card_le_card (image_subset_image hP))
    omega
  have hrow : ∀ y, rowOf P y ⊆ rowOf F y := fun y x hx => mem_rowOf.2 (hP (mem_rowOf.1 hx))
  have hhop : ∀ y, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ rowOf P y, ∀ x' ∈ rowOf P y, k * t ≤ up (rowOf P y) x x' →
      k * D < x' - x := fun y => hop ht fun x hx x' hx' hlt hup =>
    (h3 _ (mem_rowOf.1 hx)).2 x' (hrow y hx') hlt (hup.trans (up_subset (hrow y) _ _))
  let Suc : ℤ × ℤ → Finset ℤ := fun p => (rowOf P p.2).filter fun x =>
    p.1 < x ∧ 3 * t ≤ up (rowOf P p.2) p.1 x ∧ up (rowOf P p.2) p.1 x ≤ 4 * t - 1
  let Pre : ℤ × ℤ → Finset ℤ := fun p => (colOf F p.1).filter fun y =>
    y < p.2 ∧ 1 ≤ dn (colOf F p.1) y p.2 ∧ dn (colOf F p.1) y p.2 ≤ v
  have hsucc : ∀ p ∈ P', 8 * t ≤ #{x ∈ rowOf P p.2 | p.1 < x} := fun p hp =>
    not_lt.1 (mem_filter.1 hp).2
  have cS : ∀ p ∈ P', #(Suc p) = t := fun p hp => by
    have := card_up (rowOf P p.2) p.1 (i := 3 * t) (j := 4 * t - 1) (by omega)
      (by have := hsucc p hp; omega)
    simp only [Suc]; omega
  have cP : ∀ p ∈ P', #(Pre p) = v := fun p hp => by
    have := card_dn (colOf F p.1) p.2 (i := 1) le_rfl (h2 p (mem_filter.1 hp).1)
    simpa using this
  let E := P'.sigma fun p => Suc p ×ˢ Pre p
  have cE : #E = #P' * (t * v) := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p hp => by rw [card_product, cS p hp, cP p hp]
  have hE : ∀ d ∈ E, d.1 ∈ P' ∧ (d.2.1, d.1.2) ∈ P ∧ d.1.1 < d.2.1 ∧
      3 * t ≤ up (rowOf P d.1.2) d.1.1 d.2.1 ∧ up (rowOf P d.1.2) d.1.1 d.2.1 ≤ 4 * t - 1 ∧
      (d.1.1, d.2.2) ∈ F ∧ d.2.2 < d.1.2 ∧ dn (colOf F d.1.1) d.2.2 d.1.2 ≤ v := by
    intro d hd
    obtain ⟨k1, k2⟩ := mem_sigma.1 hd
    obtain ⟨k3, k4⟩ := mem_product.1 k2
    obtain ⟨k5, k6, k7, k7'⟩ := mem_filter.1 k3
    obtain ⟨k8, k9, -, k11⟩ := mem_filter.1 k4
    exact ⟨k1, mem_rowOf.1 k5, k6, k7, k7', mem_colOf.1 k8, k9, k11⟩
  let φ : (Σ _ : ℤ × ℤ, ℤ × ℤ) → ℤ × ℤ × ℤ := fun d => (d.2.2, d.2.1, d.1.2)
  have c1 : #E ≤ (4 * t) * #(E.image φ) := by
    refine card_le_mul_card_image _ _ fun τ hτ => ?_
    obtain ⟨d₀, hd₀, rfl⟩ := mem_image.1 hτ
    have hx : d₀.2.1 ∈ rowOf P d₀.1.2 := mem_rowOf.2 (hE _ hd₀).2.1
    refine le_trans ?_ (card_up_fiber (rowOf P d₀.1.2) hx (4 * t))
    refine card_le_card_of_injOn (fun d => d.1.1) (fun d hd => ?_) fun d hd d' hd' h => ?_
    · obtain ⟨hd, he⟩ := mem_filter.1 hd
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hE d hd
      simp only [φ, Prod.mk.injEq] at he
      rw [he.2.1, he.2.2] at k5
      rw [he.2.1] at k3
      refine mem_filter.2 ⟨mem_rowOf.2 ?_, k3, by simp only; omega⟩
      rw [← he.2.2]; exact (mem_filter.1 k1).1
    · have e1 := (mem_filter.1 hd).2
      have e2 := (mem_filter.1 hd').2
      simp only [φ, Prod.mk.injEq] at e1 e2 h
      obtain ⟨⟨a, b⟩, c, e⟩ := d
      obtain ⟨⟨a', b'⟩, c', e'⟩ := d'
      simp only at e1 e2 h
      obtain ⟨rfl, rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl, rfl⟩ := e2
      rw [h]
  have c2 : #(E.image φ) ≤ N * #(F.image Prod.snd) := by
    refine (card_le_mul_card_image (f := fun τ => τ.1) _ N fun y hy => ?_).trans
      (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))
    swap
    · obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hx
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hτ
      exact mem_image.2 ⟨_, (hE d hd).2.2.2.2.2.1, rfl⟩
    set T := (E.image φ).filter fun τ => τ.1 = y with hT
    -- here `τ = (y, x', y₀)`
    have hT' : ∀ τ ∈ T, ∃ x, (x, τ.2.2) ∈ F ∧ (x, y) ∈ F ∧ (τ.2.1, τ.2.2) ∈ F ∧ y < τ.2.2 ∧
        τ.2.2 - y < 2 * D ∧ 3 * D < τ.2.1 - x ∧ ∃ z, (z, τ.2.2) ∈ F ∧ 3 * D < z - τ.2.1 := by
      intro τ hτ
      obtain ⟨h4, rfl⟩ := mem_filter.1 hτ
      obtain ⟨d, hd, rfl⟩ := mem_image.1 h4
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hE d hd
      have k1' := (mem_filter.1 k1).1
      refine ⟨d.1.1, hP k1', k6, hP k2, k7, (h3 _ k1').1 _ (mem_colOf.2 k6) k7 k8, ?_, ?_⟩
      · have := hhop d.1.2 3 (by norm_num) d.1.1 (mem_rowOf.2 k1') _ (mem_rowOf.2 k2) k4
        simpa using this
      · have h8 := hsucc _ k1
        have h9 := card_up (rowOf P d.1.2) d.1.1 (i := 8 * t) (by omega) h8
        obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #{s ∈ rowOf P d.1.2 | d.1.1 < s ∧
          8 * t ≤ up (rowOf P d.1.2) d.1.1 s ∧ up (rowOf P d.1.2) d.1.1 s ≤ 8 * t} by omega)
        obtain ⟨z1, z2, z3, z4⟩ := mem_filter.1 hz
        refine ⟨z, hP (mem_rowOf.1 z1), ?_⟩
        have z5 : d.2.1 ≤ z := by
          by_contra h7
          push Not at h7
          have := up_mono_right (S := rowOf P d.1.2) (a := d.1.1) h7.le
          omega
        have z6 := up_add (S := rowOf P d.1.2) k3.le z5
        have := hhop d.1.2 3 (by norm_num) d.2.1 (mem_rowOf.2 k2) z z1 (by omega)
        simpa using this
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · simp [hTe]
    -- the fixed link
    set Z := F.filter fun p => y ≤ p.2 ∧ p.2 ≤ y + 2 * D with hZ
    have hZne : Z.Nonempty := by
      obtain ⟨τ, hτ⟩ := hTne
      obtain ⟨x, k1, k2, -⟩ := hT' τ hτ
      exact ⟨_, mem_filter.2 ⟨k2, le_rfl, by simp; omega⟩⟩
    obtain ⟨u, hu, humax⟩ := exists_max_image Z Prod.fst hZne
    obtain ⟨huF, hu1, hu2⟩ := mem_filter.1 hu
    have hu3 : ∀ τ ∈ T, 3 * D < u.1 - τ.2.1 := by
      intro τ hτ
      obtain ⟨x, -, -, -, k4, k5, -, z, k7, k8⟩ := hT' τ hτ
      have := humax _ (mem_filter.2 ⟨k7, by simp; omega, by simp; omega⟩)
      simp only at this; omega
    let X : ℤ → ℤ := fun y₀ =>
      if h : ((rowOf F y₀) ∩ (rowOf F y)).Nonempty then ((rowOf F y₀) ∩ (rowOf F y)).min' h else 0
    let Y : ℤ → ℤ := fun x' =>
      if h : ((colOf F x').filter fun z => y ≤ z ∧ z ≤ y + 2 * D).Nonempty then
        ((colOf F x').filter fun z => y ≤ z ∧ z ≤ y + 2 * D).min' h else 0
    have hX : ∀ x y₀, (x, y₀) ∈ F → (x, y) ∈ F → (X y₀, y₀) ∈ F ∧ (X y₀, y) ∈ F ∧ X y₀ ≤ x := by
      intro x y₀ k1 k2
      have k3 : x ∈ (rowOf F y₀) ∩ (rowOf F y) := mem_inter.2 ⟨mem_rowOf.2 k1, mem_rowOf.2 k2⟩
      have k4 : ((rowOf F y₀) ∩ (rowOf F y)).Nonempty := ⟨_, k3⟩
      simp only [X, dite_eq_left k4]
      have k5 := mem_inter.1 (min'_mem _ k4)
      exact ⟨mem_rowOf.1 k5.1, mem_rowOf.1 k5.2, min'_le _ _ k3⟩
    have hY : ∀ x' y₀, (x', y₀) ∈ F → y ≤ y₀ → y₀ ≤ y + 2 * D →
        (x', Y x') ∈ F ∧ y ≤ Y x' ∧ Y x' ≤ y + 2 * D := by
      intro x' y₀ k1 k2 k2'
      have k4 : ((colOf F x').filter fun z => y ≤ z ∧ z ≤ y + 2 * D).Nonempty :=
        ⟨y₀, mem_filter.2 ⟨mem_colOf.2 k1, k2, k2'⟩⟩
      simp only [Y, dite_eq_left k4]
      have k5 := mem_filter.1 (min'_mem _ k4)
      exact ⟨mem_colOf.1 k5.1, k5.2⟩
    have hval : ∀ τ ∈ T, K - (τ.2.2 - y) - (u.1 - τ.2.1) + 4 * s ∈
        Len ({(X τ.2.2, τ.2.2), (X τ.2.2, y)} ∪ {(τ.2.1, Y τ.2.1)} ∪ {u}) := by
      intro τ hτ
      obtain ⟨x, k1, k2, k3, k4, k5, k6, -⟩ := hT' τ hτ
      obtain ⟨m1, m2, m3⟩ := hX _ _ k1 k2
      obtain ⟨m4, m5, m6⟩ := hY _ _ k3 k4.le (by omega)
      have m7 := hu3 τ hτ
      have := hF.four _ m1 _ m2 _ m4 _ huF (by simp; omega)
        (by simp only [abs_lt]; constructor <;> linarith) (by simp only; linarith)
        (by simp only; linarith)
      have e : ({(X τ.2.2, τ.2.2), (X τ.2.2, y)} ∪ {(τ.2.1, Y τ.2.1)} ∪ {u} : Finset (ℤ × ℤ)) =
          {(X τ.2.2, τ.2.2), (X τ.2.2, y), (τ.2.1, Y τ.2.1), u} := by
        ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
      rw [e]; exact this
    have hcard : #T = #(T.image fun τ => K - (τ.2.2 - y) - (u.1 - τ.2.1) + 4 * s) := by
      refine (card_image_of_injOn fun τ hτ τ' hτ' h => ?_).symm
      obtain ⟨-, -, -, k4, -⟩ := hT' τ hτ
      obtain ⟨-, -, -, k4', -⟩ := hT' τ' hτ'
      have := hinj k4 k4' (by simp only at h ⊢; linarith)
      exact Prod.ext ((mem_filter.1 hτ).2.trans (mem_filter.1 hτ').2.symm) this
    have hFx : ∀ τ ∈ T, τ.2.1 ∈ F.image Prod.fst ∧ τ.2.2 ∈ F.image Prod.snd := by
      intro τ hτ
      obtain ⟨-, -, -, k4, -⟩ := hT' τ hτ
      exact ⟨mem_image.2 ⟨_, k4, rfl⟩, mem_image.2 ⟨_, k4, rfl⟩⟩
    have hres := hN (T.image fun τ => τ.2.2) (T.image fun τ => τ.2.1)
      (fun y₀ => {(X y₀, y₀), (X y₀, y)}) (fun x' => {(x', Y x')}) {u}
      ((card_le_card (image_subset_iff.2 fun τ hτ => (hFx τ hτ).2)).trans hS)
      ((card_le_card (image_subset_iff.2 fun τ hτ => (hFx τ hτ).1)).trans hR)
      (by simp) (singleton_subset_iff.2 huF) ?_ ?_
      (T.image fun τ => K - (τ.2.2 - y) - (u.1 - τ.2.1) + 4 * s) ?_
    · rw [← hcard] at hres; exact hres
    · intro y₀ hy₀
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hy₀
      obtain ⟨x, k1, k2, -⟩ := hT' τ hτ
      obtain ⟨m1, m2, m3⟩ := hX _ _ k1 k2
      refine ⟨card_le_two, ?_⟩
      intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact m1
      · rw [mem_singleton.1 hq]; exact m2
    · intro x' hx'
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hx'
      obtain ⟨x, k1, k2, k3, k4, k5, -⟩ := hT' τ hτ
      refine ⟨by simp, singleton_subset_iff.2 (hY _ _ k3 k4.le (by omega)).1⟩
    · intro l hl
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hl
      exact ⟨_, mem_image_of_mem _ hτ, _, mem_image_of_mem _ hτ, hval τ hτ⟩
  have h4 : #P' * (t * v) ≤ 4 * t * (N * #(F.image Prod.snd)) :=
    cE ▸ c1.trans (Nat.mul_le_mul_left _ c2)
  refine le_trans (Nat.mul_le_mul_right _ cP') ?_
  refine le_of_mul_le_mul_right ?_ (show 0 < t by omega)
  calc #P' * v * t = #P' * (t * v) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- A point that is not near is far at some dyadic scale. -/
private lemma exists_scale (hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) F) {t v Λ : ℕ}
    (hv : 1 ≤ v) (hΛ : ∀ p ∈ F, ∀ q ∈ F, p.2 - q.2 < 2 ^ Λ) {p : ℤ × ℤ} (hp : p ∈ F)
    (h2 : 2 * v ≤ #{y ∈ colOf F p.1 | y < p.2}) (h : ¬ Near F t v p) :
    ∃ i < Λ, Far F t v (2 ^ i) p := by
  unfold Near at h
  push Not at h
  obtain ⟨x, hx, hpx, hxt, y, hy, hyp, hyv, hgap⟩ := h
  have hxF := mem_rowOf.1 hx
  have hyF := mem_colOf.1 hy
  have hgap' : p.2 - y < x - p.1 := by
    refine lt_of_le_of_ne hgap fun he => ?_
    have := hinj hxF hyF (by simp only; linarith)
    simp only [Prod.mk.injEq] at this
    omega
  have h3 := card_dn (colOf F p.1) p.2 (i := v) (j := v) hv (by omega)
  obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #{s ∈ colOf F p.1 | s < p.2 ∧
    v ≤ dn (colOf F p.1) s p.2 ∧ dn (colOf F p.1) s p.2 ≤ v} by omega)
  obtain ⟨z1, z2, z3, z4⟩ := mem_filter.1 hz
  have hyz : y ≤ z := by
    by_contra h5
    push Not at h5
    have := dn_lt (S := colOf F p.1) z1 z2 h5
    omega
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = p.2 - z := ⟨(p.2 - z).toNat, by omega⟩
  have hB0 : B ≠ 0 := by omega
  have hlog1 := Nat.pow_log_le_self 2 hB0
  have hlog2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
  refine ⟨Nat.log 2 B, ?_, ?_, ?_⟩
  · have h6 := hΛ p hp _ (mem_colOf.1 z1)
    simp only at h6
    rw [← hB] at h6
    have h7 : B < 2 ^ Λ := by exact_mod_cast h6
    exact Nat.log_lt_of_lt_pow hB0 h7
  · intro y' hy' hlt hdn
    have h6 : z ≤ y' := by
      by_contra h5
      push Not at h5
      have := dn_lt (S := colOf F p.1) hy' hlt h5
      omega
    have h7 : (B : ℤ) < 2 ^ (Nat.log 2 B + 1) := by exact_mod_cast hlog2
    rw [pow_succ] at h7
    linarith
  · intro x' hx' hlt hup
    have h6 : x ≤ x' := by
      by_contra h5
      push Not at h5
      have := up_lt (S := rowOf F p.2) hx hpx h5
      omega
    have h7 : (2 : ℤ) ^ Nat.log 2 B ≤ B := by exact_mod_cast hlog1
    linarith

/-- **Estimate (1) of `ENDPOINTS.md`.** A family of `m` links whose left endpoints are distinct,
with `R` values of `x` and `S` values of `y`, satisfies `m ^ 2 ≤ 16000 Λ R S (N + Q)`. Here `N`
bounds the number of lengths forced by pairs of objects and `2 ^ Λ` bounds the coordinates. -/
theorem incidence_bound (hF : Forcing F Len K s) (hN : FewLengths F Len Q N)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) F)
    (hR : #(F.image Prod.fst) ≤ Q) (hS : #(F.image Prod.snd) ≤ Q) {Λ : ℕ} (hΛ1 : 1 ≤ Λ)
    (hΛ : ∀ p ∈ F, ∀ q ∈ F, p.2 - q.2 < 2 ^ Λ) :
    #F ^ 2 ≤ 16000 * Λ * (#(F.image Prod.fst) * #(F.image Prod.snd)) * (N + Q) := by
  classical
  set m := #F with hm
  set R := #(F.image Prod.fst) with hRdef
  set S := #(F.image Prod.snd) with hSdef
  have hmRS : m ≤ R * S := by
    rw [hm, hRdef, hSdef, ← card_product]
    exact card_le_card fun p hp =>
      mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · simp [h0]
  have hRpos : 0 < R := Nat.pos_of_ne_zero fun h => by simp [h] at hmRS; omega
  have hSpos : 0 < S := Nat.pos_of_ne_zero fun h => by simp [h] at hmRS; omega
  set t := m / (1000 * Λ * S) with ht
  set v := m / (32 * R) with hv
  by_cases ht0 : t = 0
  · have h1 : m < 1000 * Λ * S := by
      rw [ht, Nat.div_eq_zero_iff] at ht0
      exact ht0.resolve_left (by positivity)
    calc m ^ 2 = m * m := sq m
      _ ≤ (1000 * Λ * S) * (R * S) := Nat.mul_le_mul h1.le hmRS
      _ ≤ (1000 * Λ * Q) * (R * S) := by gcongr
      _ = 1000 * Λ * (R * S) * Q := by ring
      _ ≤ _ := by gcongr <;> omega
  by_cases hv0 : v = 0
  · have h1 : m < 32 * R := by
      rw [hv, Nat.div_eq_zero_iff] at hv0
      exact hv0.resolve_left (by positivity)
    calc m ^ 2 = m * m := sq m
      _ ≤ (32 * R) * (R * S) := Nat.mul_le_mul h1.le hmRS
      _ ≤ (32 * Λ * Q) * (R * S) := by gcongr; nlinarith
      _ = 32 * Λ * (R * S) * Q := by ring
      _ ≤ _ := by gcongr <;> omega
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv0
  have t1 : t * (1000 * Λ * S) ≤ m := Nat.div_mul_le_self _ _
  have t2 : m < t * (2000 * Λ * S) := by
    have := Nat.lt_div_mul_add (a := m) (b := 1000 * Λ * S) (by positivity)
    rw [← ht] at this
    nlinarith
  have v1 : v * (32 * R) ≤ m := Nat.div_mul_le_self _ _
  have v2 : m < v * (64 * R) := by
    have := Nat.lt_div_mul_add (a := m) (b := 32 * R) (by positivity)
    rw [← hv] at this
    nlinarith
  -- discard the points with few neighbours
  set F₁ := F.filter fun p => ¬ #{x ∈ rowOf F p.2 | p.1 < x} < t ∧
    ¬ #{y ∈ colOf F p.1 | y < p.2} < 2 * v with hF₁
  have hF₁F : F₁ ⊆ F := filter_subset _ _
  have cF₁ : m ≤ #F₁ + t * S + 2 * v * R := by
    have k1 := card_lost_row F t
    have k2 := card_lost_col F (2 * v)
    rw [← hSdef] at k1
    rw [← hRdef] at k2
    have k3 : F ⊆ F₁ ∪ (F.filter fun p => #{x ∈ rowOf F p.2 | p.1 < x} < t) ∪
        F.filter fun p => #{y ∈ colOf F p.1 | y < p.2} < 2 * v := by
      intro p hp
      simp only [mem_union, mem_filter, hF₁, hp, true_and]
      tauto
    have k4 := (card_le_card k3).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have a1 : 1000 * (t * S) ≤ m := by nlinarith [Nat.mul_le_mul_left (t * S * 1000) hΛ1]
  have a2 : 16 * (2 * v * R) ≤ m := by nlinarith
  have hsucc : ∀ p ∈ F₁, t ≤ #{x ∈ rowOf F p.2 | p.1 < x} ∧
      2 * v ≤ #{y ∈ colOf F p.1 | y < p.2} := fun p hp =>
    ⟨not_lt.1 (mem_filter.1 hp).2.1, not_lt.1 (mem_filter.1 hp).2.2⟩
  by_cases hnear : m ≤ 4 * #(F₁.filter fun p => Near F t v p)
  · have h1 := near_case hF hN hinj hR hS hv1 (P := F₁.filter fun p => Near F t v p)
      ((filter_subset _ _).trans hF₁F) (fun p hp => (hsucc p (mem_filter.1 hp).1).1)
      (fun p hp => (hsucc p (mem_filter.1 hp).1).2) fun p hp => (mem_filter.1 hp).2
    have h2 : m * t ≤ 8 * (N * R) := by nlinarith
    calc m ^ 2 = m * m := sq m
      _ ≤ m * (t * (2000 * Λ * S)) := Nat.mul_le_mul_left _ t2.le
      _ = m * t * (2000 * Λ * S) := by ring
      _ ≤ 8 * (N * R) * (2000 * Λ * S) := Nat.mul_le_mul_right _ h2
      _ = 16000 * Λ * (R * S) * N := by ring
      _ ≤ _ := by gcongr; omega
  · push Not at hnear
    set F₂ := F₁.filter fun p => ¬ Near F t v p with hF₂
    have cF₂ : m ≤ 2 * #F₂ := by
      have : #(F₁.filter fun p => Near F t v p) + #F₂ = #F₁ := by
        rw [hF₂]
        convert card_filter_add_card_filter_not (s := F₁) fun p => Near F t v p
      omega
    have hsc : ∀ p ∈ F₂, ∃ i ∈ range Λ, Far F t v (2 ^ i) p := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      obtain ⟨i, hi, h3⟩ := exists_scale hinj hv1 hΛ (hF₁F h1) (hsucc p h1).2 h2
      exact ⟨i, mem_range.2 hi, h3⟩
    obtain ⟨i, hi, h3⟩ : ∃ i ∈ range Λ, #F₂ ≤ Λ * #(F₂.filter fun p => Far F t v (2 ^ i) p) := by
      have h4 : F₂ ⊆ (range Λ).biUnion fun i => F₂.filter fun p => Far F t v (2 ^ i) p := by
        intro p hp
        obtain ⟨i, hi, h5⟩ := hsc p hp
        exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hp, h5⟩⟩
      have h5 := (card_le_card h4).trans card_biUnion_le
      by_contra hcon
      push Not at hcon
      have h6 : Λ * ∑ i ∈ range Λ, #(F₂.filter fun p => Far F t v (2 ^ i) p) < Λ * #F₂ := by
        rw [mul_sum]
        calc _ < ∑ _i ∈ range Λ, #F₂ :=
              sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) hcon
          _ = _ := by simp
      exact absurd (Nat.mul_le_mul_left Λ h5) (not_le.2 h6)
    set P := F₂.filter fun p => Far F t v (2 ^ i) p with hP
    have hPF₁ : P ⊆ F₁ := (filter_subset _ _).trans (filter_subset _ _)
    have h4 := far_case hF hN hinj hR hS ht1 (D := 2 ^ i) (by positivity) (P := P)
      (hPF₁.trans hF₁F) (fun p hp => by have := (hsucc p (hPF₁ hp)).2; omega)
      fun p hp => (mem_filter.1 hp).2
    have h5 : m ≤ 4 * Λ * (#P - 8 * t * S) := by
      have h6 : m ≤ 2 * (Λ * #P) := cF₂.trans (Nat.mul_le_mul_left 2 h3)
      have h7 : 125 * (Λ * (8 * t * S)) ≤ m := le_trans (le_of_eq (by ring)) t1
      have h8 : Λ * #P ≤ Λ * (#P - 8 * t * S) + Λ * (8 * t * S) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have h9 : 4 * Λ * (#P - 8 * t * S) = 4 * (Λ * (#P - 8 * t * S)) := by ring
      rw [h9]; omega
    calc m ^ 2 = m * m := sq m
      _ ≤ (4 * Λ * (#P - 8 * t * S)) * (v * (64 * R)) := Nat.mul_le_mul h5 v2.le
      _ = 256 * Λ * R * ((#P - 8 * t * S) * v) := by ring
      _ ≤ 256 * Λ * R * (4 * (N * S)) := Nat.mul_le_mul_left _ h4
      _ = 1024 * Λ * (R * S) * N := by ring
      _ ≤ _ := by gcongr <;> omega

end

end Erdos84CycleSets
