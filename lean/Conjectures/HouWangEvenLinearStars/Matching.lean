import Conjectures.HouWangSharedNeighbors.Triangles

/-!
# Weighted graphs with bounded degree and matching number

The Abbott–Hanson–Sauer bound for odd maximum degree `2l + 1`, in a weighted form, and the large
component of a graph attaining it on more than `4l + 3` vertices.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors
open GeneralPositionNordhausGaddum (comps compOf comps_closed comps_subset comps_disjoint
  compOf_mem_comps self_mem_compOf)

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of all weights inside `C`. -/
def inside (w : V → V → ℕ) (C : Finset V) : ℕ := ∑ a ∈ C, ∑ b ∈ C, w a b

/-- Splitting the total weight along a barrier. -/
lemma weight_split {L : SimpleGraph V} {w : V → V → ℕ} (h0 : ∀ a b, ¬ L.Adj a b → w a b = 0)
    (hs : ∀ a b, w a b = w b a) (A : Finset V) :
    ∑ a, ∑ b, w a b ≤ 2 * ∑ a ∈ A, ∑ b, w a b + ∑ C ∈ comps L (univ \ A), inside w C := by
  have h1 : ∑ a, ∑ b, w a b = ∑ a ∈ A, ∑ b, w a b + ∑ a ∈ univ \ A, ∑ b, w a b := by
    rw [add_comm, sum_sdiff (subset_univ A)]
  have h2 : ∑ a ∈ univ \ A, ∑ b, w a b =
      ∑ a ∈ univ \ A, ∑ b ∈ univ \ A, w a b + ∑ a ∈ univ \ A, ∑ b ∈ A, w a b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => (sum_sdiff (subset_univ A)).symm
  have h3 : ∑ a ∈ univ \ A, ∑ b ∈ A, w a b ≤ ∑ a ∈ A, ∑ b, w a b := by
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [sum_congr rfl fun a _ => hs a b]
    exact sum_le_sum_of_subset (subset_univ _)
  have h4 : ∑ a ∈ univ \ A, ∑ b ∈ univ \ A, w a b = ∑ C ∈ comps L (univ \ A), inside w C := by
    have hU : univ \ A = (comps L (univ \ A)).biUnion (fun C => C) := by
      ext v; simp only [mem_biUnion]
      exact ⟨fun h => ⟨_, compOf_mem_comps h, self_mem_compOf h⟩,
        fun ⟨C, hC, hv⟩ => comps_subset hC hv⟩
    rw [sum_congr hU (fun _ _ => rfl),
      sum_biUnion (fun C hC C' hC' hne => comps_disjoint hC hC' hne)]
    refine sum_congr rfl fun C hC => sum_congr rfl fun a ha => ?_
    refine (sum_subset (comps_subset hC) fun b hb hbC => h0 a b fun h => hbC ?_).symm
    exact comps_closed hC ha hb h
  omega

/-- The allowance of a component with `n` vertices. -/
def allow (c l n : ℕ) : ℕ :=
  2 * (c * (2 * l + 1)) * (n / 2) + if n % 2 = 1 ∧ 2 * l + 3 ≤ n then c * (2 * l + 1) else 0

lemma inside_le {w : V → V → ℕ} {c l : ℕ} (hc : ∀ a b, w a b ≤ c) (hd0 : ∀ a, w a a = 0)
    (hd : ∀ a, ∑ b, w a b ≤ c * (2 * l + 1)) (C : Finset V) : inside w C ≤ allow c l C.card := by
  have s1 : inside w C ≤ C.card * (c * (2 * l + 1)) := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun a _ => (sum_le_sum_of_subset (subset_univ _)).trans (hd a)
  have s2 : inside w C ≤ C.card * ((C.card - 1) * c) := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a ha => ?_
    rw [← card_erase_of_mem ha, ← smul_eq_mul, ← add_sum_erase _ _ ha, hd0, zero_add]
    exact sum_le_card_nsmul _ _ _ fun b _ => hc a b
  unfold allow
  obtain ⟨i, hi | hi⟩ : ∃ i, C.card = 2 * i ∨ C.card = 2 * i + 1 := ⟨C.card / 2, by omega⟩
  · rw [hi] at s1 ⊢
    rw [show 2 * i / 2 = i by omega]
    refine le_trans ?_ (Nat.le_add_right _ _)
    calc _ ≤ _ := s1
      _ = _ := by ring
  · rw [hi] at s1 s2 ⊢
    rw [show (2 * i + 1) / 2 = i by omega]
    by_cases hl : l + 1 ≤ i
    · rw [ite_eq_left ⟨by omega, by omega⟩]
      calc _ ≤ _ := s1
        _ = _ := by ring
    · refine le_trans ?_ (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel] at s2
      calc _ ≤ _ := s2
        _ = 2 * (c * (2 * i + 1)) * i := by ring
        _ ≤ _ := by gcongr; omega

/-- The odd components with at least `2l + 3` vertices. -/
def large (L : SimpleGraph V) (l : ℕ) (A : Finset V) : Finset (Finset V) :=
  (comps L (univ \ A)).filter fun C => C.card % 2 = 1 ∧ 2 * l + 3 ≤ C.card

lemma sum_allow (L : SimpleGraph V) (c l : ℕ) (A : Finset V) :
    ∑ C ∈ comps L (univ \ A), allow c l C.card =
      2 * (c * (2 * l + 1)) * ∑ C ∈ comps L (univ \ A), C.card / 2 +
        (large L l A).card * (c * (2 * l + 1)) := by
  simp only [allow, sum_add_distrib, ← mul_sum]
  rw [large, ← sum_filter, sum_const, smul_eq_mul]

lemma large_le (L : SimpleGraph V) (l : ℕ) (A : Finset V) :
    (large L l A).card * (l + 1) ≤ ∑ C ∈ comps L (univ \ A), C.card / 2 := by
  rw [← smul_eq_mul]
  refine (card_nsmul_le_sum (large L l A) (fun C => C.card / 2) (l + 1) fun C hC => ?_).trans
    (sum_le_sum_of_subset (filter_subset _ _))
  have := (mem_filter.mp hC).2
  omega

/-- **The weighted bound.** Weights at most `c`, supported on a graph without `h + 1` disjoint
edges, of weighted degree at most `c (2l + 1)`. -/
theorem weighted_bound {L : SimpleGraph V} {w : V → V → ℕ} {c l h : ℕ}
    (h0 : ∀ a b, ¬ L.Adj a b → w a b = 0) (hs : ∀ a b, w a b = w b a) (hc : ∀ a b, w a b ≤ c)
    (hd : ∀ a, ∑ b, w a b ≤ c * (2 * l + 1)) (hh : h ≤ 2 * l + 1)
    (hν : ¬ HasMatching L (h + 1)) (hV : 2 * (h + 1) ≤ Fintype.card V) :
    ∑ a, ∑ b, w a b ≤ 2 * (c * (2 * l + 1)) * h + if l + 1 ≤ h then c * (2 * l + 1) else 0 := by
  obtain ⟨A, hA⟩ := barrier_data hν hV
  have h1 := weight_split h0 hs A
  have h2 := sum_le_card_nsmul A _ _ (fun a _ => hd a)
  have h3 := sum_le_sum fun C (_ : C ∈ comps L (univ \ A)) =>
    inside_le hc (fun a => h0 a a L.irrefl) hd C
  rw [sum_allow] at h3
  rw [smul_eq_mul] at h2
  have h4 := large_le L l A
  have h5 := Nat.mul_le_mul_left (2 * (c * (2 * l + 1))) hA
  have h6 : (large L l A).card * (c * (2 * l + 1)) ≤ if l + 1 ≤ h then c * (2 * l + 1) else 0 := by
    split_ifs with hlh
    · have : (large L l A).card ≤ 1 := by
        by_contra hcon; push Not at hcon
        have := Nat.mul_le_mul_right (l + 1) (show 2 ≤ (large L l A).card from hcon)
        omega
      simpa using Nat.mul_le_mul_right (c * (2 * l + 1)) this
    · have : (large L l A).card = 0 := by
        by_contra hcon
        have := Nat.mul_le_mul_right (l + 1) (show 1 ≤ (large L l A).card by omega)
        omega
      rw [this, zero_mul]
  have h7 : 2 * (c * (2 * l + 1)) * (A.card + ∑ C ∈ comps L (univ \ A), C.card / 2) =
      2 * (A.card * (c * (2 * l + 1))) +
        2 * (c * (2 * l + 1)) * ∑ C ∈ comps L (univ \ A), C.card / 2 := by ring
  omega

/-- The indicator weights of a graph. -/
def ind (L : SimpleGraph V) (a b : V) : ℕ := if L.Adj a b then 1 else 0

lemma ind_sum (L : SimpleGraph V) (C : Finset V) (a : V) :
    ∑ b ∈ C, ind L a b = (nbIn L C a).card := by
  simp only [ind, nbIn, card_filter]

lemma ind_sum_univ (L : SimpleGraph V) (a : V) : ∑ b, ind L a b = (nb L a).card := by
  simp only [ind, nb, card_filter]

lemma ind_symm (L : SimpleGraph V) (a b : V) : ind L a b = ind L b a := by
  simp only [ind, L.adj_comm]

/-- **The edge bound** for odd maximum degree. -/
theorem edge_le {L : SimpleGraph V} {l h : ℕ} (hd : ∀ v, (nb L v).card ≤ 2 * l + 1)
    (hh : h ≤ 2 * l + 1) (hν : ¬ HasMatching L (h + 1)) (hV : 2 * (h + 1) ≤ Fintype.card V) :
    (prs L).card ≤ (2 * l + 1) * h + if l + 1 ≤ h then l else 0 := by
  have h1 := weighted_bound (L := L) (w := ind L) (c := 1) (l := l) (h := h)
    (fun a b h => ite_eq_right h) (ind_symm L) (fun a b => by unfold ind; split_ifs <;> omega)
    (fun a => by rw [ind_sum_univ, one_mul]; exact hd a) hh hν hV
  simp only [ind_sum_univ, handshake, one_mul] at h1
  have h2 : 2 * (2 * l + 1) * h = 2 * ((2 * l + 1) * h) := by ring
  rw [h2] at h1
  split_ifs at h1 ⊢ <;> omega

/-- A graph attaining the bound for matching number `2l + 1` has an almost regular odd component. -/
theorem exists_component {L : SimpleGraph V} {l : ℕ} (hl : 1 ≤ l)
    (hd : ∀ v, (nb L v).card ≤ 2 * l + 1)
    (hν : ¬ HasMatching L (2 * l + 2)) (hV : 2 * (2 * l + 2) ≤ Fintype.card V)
    (he : (prs L).card = (2 * l + 1) * (2 * l + 1) + l) :
    ∃ (C : Finset V) (q : ℕ), C.card = 2 * q + 1 ∧ l + 1 ≤ q ∧ q ≤ 2 * l + 1 ∧
      (2 * l + 1) * (2 * q + 1) ≤ ∑ v ∈ C, (nbIn L C v).card + 1 ∧
      (q = 2 * l + 1 → ∀ x y, L.Adj x y → x ∈ C) := by
  obtain ⟨A, hA⟩ := barrier_data (j := 2 * l + 1) hν hV
  have h0 : ∀ a b, ¬ L.Adj a b → ind L a b = 0 := fun a b h => ite_eq_right h
  have h1 := weight_split h0 (ind_symm L) A
  simp only [ind_sum_univ, handshake, he] at h1
  have h2 := sum_le_card_nsmul A _ _ (fun a _ => hd a)
  rw [smul_eq_mul] at h2
  have hin : ∀ C : Finset V, inside (ind L) C ≤ allow 1 l C.card := fun C =>
    inside_le (fun a b => by unfold ind; split_ifs <;> omega) (fun a => h0 a a L.irrefl)
      (fun a => by rw [ind_sum_univ, one_mul]; exact hd a) C
  have h3 := sum_le_sum fun C (_ : C ∈ comps L (univ \ A)) => hin C
  rw [sum_allow] at h3
  have h4 := large_le L l A
  have h5 := Nat.mul_le_mul_left (2 * (1 * (2 * l + 1))) hA
  rw [mul_add] at h5
  have e1 : 2 * (1 * (2 * l + 1)) * A.card = 2 * (A.card * (2 * l + 1)) := by ring
  have e2 : 2 * (1 * (2 * l + 1)) * (2 * l + 1) = 2 * ((2 * l + 1) * (2 * l + 1)) := by ring
  rw [e1, e2] at h5
  have hb1 : (large L l A).card = 1 := by
    have h6 : (large L l A).card ≤ 1 := by
      by_contra hcon; push Not at hcon
      have := Nat.mul_le_mul_right (l + 1) (show 2 ≤ (large L l A).card from hcon)
      omega
    have h7 : (large L l A).card ≠ 0 := fun h => by
      rw [h, zero_mul] at h3; omega
    omega
  obtain ⟨C, hC⟩ := card_eq_one.mp hb1
  have mC : C ∈ large L l A := by rw [hC]; simp
  obtain ⟨hCc, hC1, hC2⟩ := mem_filter.mp mC
  have h6 := sum_erase_add _ (fun C : Finset V => C.card / 2) hCc
  have h7 := sum_erase_add _ (inside (ind L)) hCc
  have h8 : ∑ D ∈ (comps L (univ \ A)).erase C, inside (ind L) D ≤
      ∑ D ∈ (comps L (univ \ A)).erase C, 2 * (2 * l + 1) * (D.card / 2) := by
    refine sum_le_sum fun D hD => (hin D).trans ?_
    have : ¬ (D.card % 2 = 1 ∧ 2 * l + 3 ≤ D.card) := fun h => by
      have : D ∈ large L l A := mem_filter.mpr ⟨mem_of_mem_erase hD, h⟩
      rw [hC, mem_singleton] at this; exact ne_of_mem_erase hD this
    rw [allow, ite_eq_right this, add_zero, one_mul]
  rw [← mul_sum] at h8
  set σ := ∑ D ∈ (comps L (univ \ A)).erase C, D.card / 2 with hσ
  obtain ⟨q, hq⟩ : ∃ q, C.card = 2 * q + 1 := ⟨C.card / 2, by omega⟩
  rw [show C.card / 2 = q by omega] at h6
  have hins : inside (ind L) C = ∑ v ∈ C, (nbIn L C v).card := sum_congr rfl fun v _ => ind_sum L C v
  refine ⟨C, q, hq, by omega, by omega, ?_, fun hq' x y hxy => ?_⟩
  · have h9 : 2 * (2 * l + 1) * (A.card + σ + q) ≤ 2 * (2 * l + 1) * (2 * l + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hins]
    nlinarith
  · have hA0 : A = ∅ := card_eq_zero.mp (by omega)
    have hσ0 : σ = 0 := by omega
    have hx : x ∈ univ \ A := by simp [hA0]
    have hy : y ∈ univ \ A := by simp [hA0]
    have hDc := compOf_mem_comps (J := L) hx
    have hxD : x ∈ compOf L (univ \ A) x := self_mem_compOf hx
    have hyD := comps_closed hDc hxD hy hxy
    by_contra hxC
    have h9 := (sum_eq_zero_iff.mp hσ0) _ (mem_erase.mpr ⟨fun h => hxC (h ▸ hxD), hDc⟩)
    have : 1 < (compOf L (univ \ A) x).card := one_lt_card.mpr ⟨x, hxD, y, hyD, hxy.ne⟩
    omega

/-- With more than `(2l + 1)² + l - (2l + 1)` edges there are `2l + 1` disjoint edges. -/
theorem matching_of_edges {L : SimpleGraph V} {l : ℕ} (hd : ∀ v, (nb L v).card ≤ 2 * l + 1)
    (hV : 2 * (2 * l + 1) ≤ Fintype.card V)
    (he : (2 * l + 1) * (2 * l + 1) + l ≤ (prs L).card) : HasMatching L (2 * l + 1) := by
  by_contra h
  have := edge_le hd (h := 2 * l) (by omega) h hV
  have e : (2 * l + 1) * (2 * l + 1) = (2 * l + 1) * (2 * l) + (2 * l + 1) := by ring
  split_ifs at this <;> omega

section triangles

variable {L : SimpleGraph V}

/-- Ordered pairs of adjacent vertices inside `C` weighted by their common neighbours. -/
lemma common_le_tri (C : Finset V) :
    ∑ x ∈ C, ∑ y ∈ nbIn L C x, (nbIn L C x ∩ nbIn L C y).card ≤ 6 * (tri L).card := by
  have h1 : ∀ x, ∑ y ∈ nb L x, (nbIn L (nb L x) y).card = 2 * (prsIn L (nb L x)).card :=
    fun x => handshakeIn L _
  have h2 := sum_link_edges L
  calc _ ≤ ∑ x ∈ C, ∑ y ∈ nb L x, (nbIn L (nb L x) y).card := by
        refine sum_le_sum fun x _ => (sum_le_sum fun y _ => ?_).trans
          (sum_le_sum_of_subset nbIn_subset_nb)
        refine card_le_card fun z hz => ?_
        obtain ⟨a, b⟩ := mem_inter.mp hz
        exact mem_filter.mpr ⟨nbIn_subset_nb a, (mem_filter.mp b).2⟩
    _ ≤ ∑ x, ∑ y ∈ nb L x, (nbIn L (nb L x) y).card := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, h2]; ring

/-- Sums over ordered adjacent pairs. -/
lemma sum_pairs_swap (C : Finset V) (f : V → ℕ) :
    ∑ x ∈ C, ∑ y ∈ nbIn L C x, f y = ∑ x ∈ C, (nbIn L C x).card * f x := by
  have h : ∀ x ∈ C, ∑ y ∈ nbIn L C x, f y = ∑ y ∈ C, if L.Adj x y then f y else 0 := fun x _ => by
    rw [nbIn, sum_filter]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 2
  ext x; simp only [nbIn, mem_filter, L.adj_comm]

/-- An almost regular part gives many triangles. -/
lemma tri_ge_of_part {C : Finset V} {d q e : ℕ} (hC : C.card = 2 * q + 1)
    (hd : ∀ v, (nbIn L C v).card ≤ d) (he : ∑ v ∈ C, (nbIn L C v).card = e)
    (h : d * (2 * q + 1) ≤ e + 1) :
    2 * d * (2 * q + 1) * d ≤ 6 * (tri L).card + (2 * q + 1) * e + 4 * d := by
  have h1 := common_le_tri (L := L) C
  have h2 : ∑ x ∈ C, ∑ y ∈ nbIn L C x, ((nbIn L C x).card + (nbIn L C y).card) ≤
      ∑ x ∈ C, ∑ y ∈ nbIn L C x, (nbIn L C x ∩ nbIn L C y).card + (2 * q + 1) * e := by
    rw [← he, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← card_union_add_card_inter, add_comm, ← hC]
    exact Nat.add_le_add_left (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) _
  have h3 : ∑ x ∈ C, ∑ y ∈ nbIn L C x, ((nbIn L C x).card + (nbIn L C y).card) =
      2 * ∑ x ∈ C, (nbIn L C x).card * (nbIn L C x).card := by
    simp only [sum_add_distrib, sum_const, smul_eq_mul]
    rw [sum_pairs_swap C (fun y => (nbIn L C y).card)]; ring
  have h4 : 2 * d * e ≤ ∑ x ∈ C, (nbIn L C x).card * (nbIn L C x).card + (2 * q + 1) * (d * d) := by
    rw [← he, ← hC, mul_sum, ← smul_eq_mul (a := C.card), ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (hd x)
    rw [hs]; nlinarith
  have h5 := Nat.mul_le_mul_left d h
  nlinarith

/-- **Many triangles.** A graph attaining the edge bound without an odd component of `4l + 3`
vertices has more than `l²` triangles, and at least two if `l = 1`. -/
theorem many_triangles {l : ℕ} (hl : 1 ≤ l) (hd : ∀ v, (nb L v).card ≤ 2 * l + 1)
    (hν : ¬ HasMatching L (2 * l + 2)) (hV : 2 * (2 * l + 2) ≤ Fintype.card V)
    (he : (prs L).card = (2 * l + 1) * (2 * l + 1) + l)
    (hs : ¬ ∃ C : Finset V, C.card = 4 * l + 3 ∧ ∀ x y, L.Adj x y → x ∈ C) :
    l * l + 1 ≤ (tri L).card := by
  obtain ⟨C, q, hC, h1, h2, h3, h4⟩ := exists_component hl hd hν hV he
  have hq : q ≤ 2 * l := by
    by_contra h
    have : q = 2 * l + 1 := by omega
    exact hs ⟨C, by omega, h4 this⟩
  have hdC : ∀ v, (nbIn L C v).card ≤ 2 * l + 1 := fun v =>
    (card_le_card nbIn_subset_nb).trans (hd v)
  have h5 := tri_ge_of_part hC hdC rfl h3
  have h6 : ∑ v ∈ C, (nbIn L C v).card ≤ (2 * q + 1) * (2 * l + 1) := by
    rw [← hC, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun v _ => hdC v
  -- the degree sum is even, the full sum odd
  have h7 : ∑ v ∈ C, (nbIn L C v).card + 1 = (2 * l + 1) * (2 * q + 1) := by
    rw [handshakeIn] at h3 h6 ⊢
    have : (2 * l + 1) * (2 * q + 1) = 2 * (2 * l * q + l + q) + 1 := by ring
    have : (2 * q + 1) * (2 * l + 1) = 2 * (2 * l * q + l + q) + 1 := by ring
    omega
  set e := ∑ v ∈ C, (nbIn L C v).card
  obtain ⟨p, hp⟩ : ∃ p, 2 * l = q + p := ⟨2 * l - q, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, q = l + 1 + j := ⟨q - (l + 1), by omega⟩
  obtain rfl : l = 1 + j + p := by omega
  have he' : e = 2 * (2 * (1 + j + p) * (1 + j + p + 1 + j) + (1 + j + p) + (1 + j + p + 1 + j)) := by
    nlinarith
  rw [he'] at h5
  nlinarith [Nat.zero_le (j * p), Nat.zero_le (j * j * p), Nat.zero_le (j * p * p)]

end triangles

end

end HouWangEvenLinearStars
