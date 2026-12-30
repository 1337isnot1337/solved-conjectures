import Conjectures.OrderedStarCliques.Exact
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Model systems, distances and deviations
-/

namespace OrderedStarCliques

open Finset

/-- The model system of a map `p` into `h` parts: layers in `I` are complete multipartite with the
classes of `p` as parts, all other layers are complete. -/
def modelSys {V ι : Type*} {h : ℕ} (p : V → Fin h) (I : Finset ι) (i : ι) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (i ∈ I → p x ≠ p y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hi => (h.2 hi).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The parts of `p` differ in size by at most one. -/
def Balanced {V : Type*} [Fintype V] {h : ℕ} (p : V → Fin h) : Prop :=
  ∀ a b, (univ.filter fun x => p x = a).card ≤ (univ.filter fun x => p x = b).card + 1

/-- The total size of the symmetric differences of the layers. -/
noncomputable def sysDist {V ι : Type*} [Fintype ι] (G H : ι → SimpleGraph V) : ℕ :=
  ∑ i, (symmDiff (G i).edgeSet (H i).edgeSet).ncard

section dist
variable {V : Type*} [Fintype V]

/-- Size of the symmetric difference of two graphs. -/
noncomputable def gDist (G H : SimpleGraph V) : ℕ := (symmDiff G.edgeSet H.edgeSet).ncard

open scoped Classical in
theorem two_mul_gDist (G H : SimpleGraph V) :
    2 * gDist G H = (univ.filter fun z : V × V => ¬ (G.Adj z.1 z.2 ↔ H.Adj z.1 z.2)).card := by
  let X : SimpleGraph V :=
    { Adj := fun x y => ¬ (G.Adj x y ↔ H.Adj x y)
      symm := ⟨fun x y h => by rw [G.adj_comm, H.adj_comm]; exact h⟩
      loopless := ⟨fun x h => h (by simp)⟩ }
  have hX : X.edgeSet = symmDiff G.edgeSet H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Set.mem_symmDiff, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
      change ¬ (G.Adj x y ↔ H.Adj x y) ↔ _
      tauto
  rw [gDist, ← hX, two_mul_edges, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by congr

omit [Fintype V] in
theorem gDist_comm (G H : SimpleGraph V) : gDist G H = gDist H G := by
  rw [gDist, gDist, symmDiff_comm]

theorem gDist_triangle (G H K : SimpleGraph V) : gDist G K ≤ gDist G H + gDist H K := by
  have := Set.toFinite (symmDiff G.edgeSet H.edgeSet ∪ symmDiff H.edgeSet K.edgeSet)
  exact (Set.ncard_le_ncard (symmDiff_triangle _ _ _) this).trans (Set.ncard_union_le _ _)

theorem edges_le_add_gDist (G H : SimpleGraph V) :
    G.edgeSet.ncard ≤ H.edgeSet.ncard + gDist G H := by
  refine (Set.ncard_le_ncard (t := H.edgeSet ∪ symmDiff G.edgeSet H.edgeSet) ?_
    (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  intro e he
  by_cases h : e ∈ H.edgeSet
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨he, h⟩)

end dist

/-! ### Balancing a partition -/

/-- Balanced sizes. -/
def sz (h n : ℕ) (i : Fin h) : ℕ := n / h + if i.val < n % h then 1 else 0

theorem sum_sz {h : ℕ} (hh : 1 ≤ h) (n : ℕ) : ∑ i, sz h n i = n := by
  unfold sz
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter]
  have h1 : (univ.filter fun i : Fin h => i.val < n % h).card = n % h := by
    have h2 : (univ.filter fun i : Fin h => i.val < n % h).map Fin.valEmbedding = range (n % h) := by
      ext j
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj; exact ⟨⟨j, hj.trans (Nat.mod_lt _ hh)⟩, hj, rfl⟩
    rw [← card_map Fin.valEmbedding, h2, card_range]
  rw [h1]; exact Nat.div_add_mod n h

theorem le_mul_sz {h : ℕ} (hh : 1 ≤ h) (n : ℕ) (i : Fin h) : n ≤ h * sz h n i + h := by
  have h1 := Nat.div_add_mod n h
  have h2 := Nat.mod_lt n hh
  have h3 : h * (n / h) ≤ h * sz h n i := Nat.mul_le_mul_left _ (by unfold sz; omega)
  omega

open scoped Classical in
/-- A partition can be balanced by moving only the excess vertices. -/
theorem exists_balanced {V : Type*} [Fintype V] {h : ℕ} (hh : 1 ≤ h) (p₀ : V → Fin h) :
    ∃ p : V → Fin h, Balanced p ∧ (univ.filter fun x => p x ≠ p₀ x).card ≤
      ∑ i, ((univ.filter fun x => p₀ x = i).card - sz h (Fintype.card V) i) := by
  set n := Fintype.card V
  let F : Fin h → Finset V := fun i => univ.filter fun x => p₀ x = i
  have hK : ∀ i, ∃ K ⊆ F i, K.card = min (F i).card (sz h n i) := fun i =>
    exists_subset_card_eq (min_le_left _ _)
  choose K hKF hKc using hK
  have hKmem : ∀ i x, x ∈ K i → p₀ x = i := fun i x hx => (mem_filter.1 (hKF i hx)).2
  let L : Finset V := univ.filter fun x => x ∉ K (p₀ x)
  have hsumF : ∑ i, (F i).card = n := by
    rw [← card_eq_sum_card_fiberwise (f := p₀) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    exact card_univ
  have hLi : ∀ i, (L.filter fun x => p₀ x = i).card = (F i).card - sz h n i := by
    intro i
    have : (L.filter fun x => p₀ x = i) = F i \ K i := by
      ext x
      simp only [L, F, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1⟩
    rw [this, card_sdiff_of_subset (hKF i), hKc]; omega
  have hL : L.card = ∑ i, ((F i).card - sz h n i) := by
    rw [card_eq_sum_card_fiberwise (f := p₀) (s := L) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun i _ => hLi i
  have hL2 : L.card = Fintype.card (Σ i, Fin (sz h n i - (F i).card)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ i, ((F i).card - sz h n i) + ∑ i, sz h n i =
        ∑ i, (sz h n i - (F i).card) + ∑ i, (F i).card := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by omega
    rw [sum_sz hh, hsumF] at h1; omega
  let e : L ≃ Σ i, Fin (sz h n i - (F i).card) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]; exact hL2)
  let p : V → Fin h := fun x => if hx : x ∈ L then (e ⟨x, hx⟩).1 else p₀ x
  have hpsz : ∀ i, (univ.filter fun x => p x = i).card = sz h n i := by
    intro i
    rw [← card_filter_add_card_filter_not (s := univ.filter fun x => p x = i) (fun x => x ∈ L)]
    have h1 : ((univ.filter fun x => p x = i).filter fun x => x ∉ L) = K i := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [p, h2, dite_false] at h1
        simp only [L, mem_filter, mem_univ, true_and, not_not] at h2
        rw [h1] at h2; exact h2
      · intro hx
        have h3 := hKmem i x hx
        have h2 : x ∉ L := by simp [L, h3, hx]
        exact ⟨by simp only [p, h2, dite_false]; exact h3, h2⟩
    have h2 : ((univ.filter fun x => p x = i).filter fun x => x ∈ L).card =
        sz h n i - (F i).card := by
      rw [← Fintype.card_fin (sz h n i - (F i).card), ← card_univ]
      symm
      refine card_bij (fun a _ => ((e.symm ⟨i, a⟩ : L) : V)) ?_ ?_ ?_
      · intro a _
        have hm := (e.symm ⟨i, a⟩).2
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, hm⟩
        simp only [p, hm, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]
      · intro a _ b _ hab
        have h3 := e.symm.injective (Subtype.ext hab)
        simpa using h3
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        obtain ⟨hx1, hx2⟩ := hx
        simp only [p, hx2, dite_true] at hx1
        subst hx1
        exact ⟨(e ⟨x, hx2⟩).2, mem_univ _, by simp⟩
    rw [h1, h2, hKc]; omega
  refine ⟨p, fun a b => ?_, ?_⟩
  · rw [hpsz, hpsz]; unfold sz; split_ifs <;> omega
  · rw [← hL]
    refine card_le_card fun x hx => ?_
    by_contra hxL
    simp only [mem_filter, mem_univ, true_and, p, hxL, dite_false] at hx
    exact hx rfl

/-! ### Mean square deviation -/

section deviation
variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] [Fintype ι] [DecidableEq ι] in
/-- Pulling back along any map keeps the system pattern-free. -/
theorem not_hasOrderedPattern_comap {q : ℕ} {G : ι → SimpleGraph V} (hG : ¬ HasOrderedPattern q G)
    {W : Type*} (π : W → V) : ¬ HasOrderedPattern q fun i => (G i).comap π := by
  rintro ⟨w, c, -, hc, h⟩
  refine hG ⟨π ∘ w, c, ?_, hc, h⟩
  have hadj : ∀ i j : Fin (q + 1), i < j → π (w i) ≠ π (w j) := by
    intro i j hij
    have hiq : i.val < q := by have := j.2; have : i.val < j.val := hij; omega
    have h2 : (G _).Adj _ _ := h ⟨i, hiq⟩ j hij
    exact h2.ne
  intro i j hij
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd hij (hadj _ _ h')
  · exact h'
  · exact absurd hij.symm (hadj _ _ h')

/-- With `q` colors the deficits exceed one on average, for every integral weight. -/
theorem weighted_nonneg {q : ℕ} (hq : 1 ≤ q) (hι : Fintype.card ι = q) {G : ι → SimpleGraph V}
    (hG : ¬ HasOrderedPattern q G) (m : V → ℕ) :
    0 ≤ ∑ x, ∑ y, (m x : ℤ) * m y * ((dfc (pal G) x y : ℤ) - 1) := by
  classical
  let W := Σ x : V, Fin (m x)
  let π : W → V := Sigma.fst
  have hfree : PatFree q (pal fun i => (G i).comap π) := by
    by_contra h; exact not_hasOrderedPattern_comap hG π (hasOrderedPattern_iff.2 h)
  obtain ⟨h1, -⟩ := dsum_bound hq hι.ge hfree (pal_comm _) (pal_self _) _ univ card_univ
  rw [hι] at h1
  have h2 : Fintype.card W ^ 2 ≤ dsum (pal fun i => (G i).comap π) univ := by
    have := Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  have h3 : dsum (pal fun i => (G i).comap π) univ = ∑ x, ∑ y, m x * m y * dfc (pal G) x y := by
    have h4 : ∀ a b : W, dfc (pal fun i => (G i).comap π) a b = dfc (pal G) a.1 b.1 := fun _ _ => rfl
    simp only [dsum, h4]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun x _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fintype.sum_sigma, mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have h5 : Fintype.card W = ∑ x, m x := by simp [W, Fintype.card_sigma]
  rw [h3, h5, sq, sum_mul_sum] at h2
  have h6 : ∑ x, ∑ y, (m x : ℤ) * m y ≤ ∑ x, ∑ y, (m x : ℤ) * m y * dfc (pal G) x y := by
    exact_mod_cast h2
  have h7 : ∑ x, ∑ y, (m x : ℤ) * m y * ((dfc (pal G) x y : ℤ) - 1) =
      ∑ x, ∑ y, (m x : ℤ) * m y * dfc (pal G) x y - ∑ x, ∑ y, (m x : ℤ) * m y := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
  rw [h7]; linarith

/-- The mean square deviation is at most the mean deviation, up to a factor. -/
theorem sum_sq_deviation {q : ℕ} (hq : 1 ≤ q) (hι : Fintype.card ι = q) {G : ι → SimpleGraph V}
    (hG : ¬ HasOrderedPattern q G) :
    ∑ r, (∑ x, ((dfc (pal G) x r : ℤ) - 1)) ^ 2 ≤
      q * Fintype.card V * ∑ r, ∑ x, ((dfc (pal G) x r : ℤ) - 1) := by
  classical
  set a : V → V → ℤ := fun x y => (dfc (pal G) x y : ℤ) - 1 with ha
  set N : ℤ := (Fintype.card V : ℤ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hsym : ∀ x y, a x y = a y x := fun x y => by
    simp only [ha, dfc_comm (pal_comm G) x y]
  have habs : ∀ x y, |a x y| ≤ q := by
    intro x y
    have h1 : dfc (pal G) x y ≤ q := hι ▸ card_le_univ _
    have h2 : (dfc (pal G) x y : ℤ) ≤ q := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ dfc (pal G) x y := Nat.cast_nonneg _
    have h4 : (1 : ℤ) ≤ q := by exact_mod_cast hq
    simp only [ha]; rw [abs_le]; constructor <;> linarith
  set f : V → ℤ := fun r => ∑ x, a x r with hf
  have hfle : ∀ r, f r ≤ q * N := by
    intro r
    calc f r ≤ ∑ _x : V, (q : ℤ) := sum_le_sum fun x _ => (le_abs_self _).trans (habs x r)
      _ = _ := by simp [hN, mul_comm]
  have h1 := weighted_nonneg hq hι hG (fun x => (q * N - f x).toNat)
  have hcast : ∀ x, (((q * N - f x).toNat : ℕ) : ℤ) = q * N - f x := fun x =>
    Int.toNat_of_nonneg (by linarith [hfle x])
  simp only [hcast] at h1
  change 0 ≤ ∑ x, ∑ y, (q * N - f x) * (q * N - f y) * a x y at h1
  have h2 : ∑ x, ∑ y, (q * N - f x) * (q * N - f y) * a x y =
      (q * N) ^ 2 * ∑ x, f x - 2 * (q * N) * ∑ x, f x ^ 2 + ∑ x, ∑ y, f x * f y * a x y := by
    have e1 : ∀ x y, (q * N - f x) * (q * N - f y) * a x y =
        (q * N) ^ 2 * a x y - (q * N) * (f x * a x y) - (q * N) * (f y * a x y) +
        f x * f y * a x y := fun x y => by ring
    simp_rw [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have e2 : ∑ x, ∑ y, a x y = ∑ x, f x := by rw [sum_comm]
    have e3 : ∑ x, f x * ∑ y, a x y = ∑ x, f x ^ 2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sq]; congr 1; exact sum_congr rfl fun y _ => hsym x y
    have e4 : ∑ x, ∑ y, f y * a x y = ∑ x, f x ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, sq]
    rw [e2, e3, e4]; ring
  have h3 : ∑ x, ∑ y, f x * f y * a x y ≤ q * N * ∑ x, f x ^ 2 := by
    calc _ ≤ ∑ x, ∑ y, (|f x| * |f y|) * q := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (habs x y) (by positivity)
      _ = q * (∑ x, |f x|) ^ 2 := by
          rw [sq, sum_mul_sum, mul_sum]
          exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ ≤ q * (N * ∑ x, |f x| ^ 2) := by
          have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => |f x|)
          rw [card_univ] at this
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by simp only [sq_abs]; ring
  rw [h2] at h1
  rcases hN0.eq_or_lt with h0 | h0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by rw [hN] at h0; exact_mod_cast h0.symm)
    simp
  · have hqN : (0 : ℤ) < q * N := mul_pos (by exact_mod_cast hq) h0
    have h4 : (q * N) * ∑ x, f x ^ 2 ≤ (q * N) * (q * N * ∑ x, f x) := by nlinarith
    exact le_of_mul_le_mul_left h4 hqN

theorem phi_le (q n : ℕ) : phi q n ≤ q ^ 2 := by
  unfold phi
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [sq]; exact Nat.mul_le_mul (Nat.mod_lt _ hq).le (Nat.sub_le _ _)

/-- Near-extremality in terms of deviations. -/
theorem sum_deviation {q : ℕ} (hq : 1 ≤ q) (hι : Fintype.card ι = q) (G : ι → SimpleGraph V) :
    ∑ r, ∑ x, ((dfc (pal G) x r : ℤ) - 1) =
      2 * (q * SimpleGraph.turanNumber (Fintype.card V) q : ℤ) - 2 * totalEdges G +
        phi q (Fintype.card V) := by
  classical
  have h1 := dsum_univ G
  have h2 := two_mul_turan hq (Fintype.card V)
  rw [hι] at h1
  have h3 : ∑ r, ∑ x, ((dfc (pal G) x r : ℤ) - 1) = (dsum (pal G) univ : ℤ) -
      (Fintype.card V : ℤ) ^ 2 := by
    simp only [sum_sub_distrib, dsum]
    rw [sum_comm]; push_cast; simp [sq]
  rw [h3]
  zify at h1 h2
  linarith

end deviation

end OrderedStarCliques
