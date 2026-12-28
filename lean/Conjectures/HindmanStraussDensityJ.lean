import Conjectures.EssentialCrMatrixPreimages.CSets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Hindman–Strauss Question 5.7: the matrix and the block obstruction

This is the matrix of (2) and the argument under “Why no image fits” in
`results/hindman-strauss-density-j/JSETS.md`. The first-entries argument uses the
layer construction from `EssentialCrMatrixPreimages`. The obstruction works for
every sequence of blocks satisfying the two tests and the spacing bounds.
Using the union-idempotent ultrafilter from `JSetsPrescribedDifferences`, we
construct such a sequence of blocks whose union is a J-set. We enumerate
the sums themselves instead of subtracting a common minimum. The B-set
criterion is a separate theorem and is not covered here.
-/

open Matrix Filter EssentialCrMatrixPreimages

namespace HindmanStraussDensityJ

/-- Columns in the order z, y, x, w. Row (i,j) is the j-th term of progression i. -/
def A : Matrix (Fin 4 × Fin 3) (Fin 4) ℚ :=
  Matrix.of fun r => ![![0, 0, 1, (r.2.val : ℚ)], ![0, 1, 2, (r.2.val : ℚ)],
    ![1, 2, 4, (r.2.val : ℚ)], ![1, 3, 5, (r.2.val : ℚ)]] r.1

/-- The signed preimage (x,y,z,w) = (1,-1,-1,0), in column order. -/
theorem integral_preimage : ∃ z : Fin 4 → ℤ, (A *ᵥ fun i => (z i : ℚ)) = 1 := by
  refine ⟨![-1, -1, 1, 0], ?_⟩
  funext r
  rcases r with ⟨i,j⟩
  fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_four]

def layer (r : Fin 4 × Fin 3) : ℕ := ![2, 1, 0, 0] r.1

def unitCol (l : ℕ) (j : Fin 4) : ℚ := if j.val = l then 1 else 0

/-- Every leading entry is one. Earlier columns vanish. -/
theorem first_entries (l : ℕ) (r : Fin 4 × Fin 3) :
    (layer r = l → (A *ᵥ unitCol l) r = 1) ∧
    (l < layer r → (A *ᵥ unitCol l) r = 0) := by
  have hr : layer r < 3 := by
    rcases r with ⟨i,j⟩
    fin_cases i <;> norm_num [layer]
  by_cases hl : 2 < l
  · exact ⟨fun h => by omega, fun h => by omega⟩
  rcases r with ⟨i,j⟩
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [layer, A, unitCol, mulVec, dotProduct, Fin.sum_univ_four]

/-- Both requirements of Hindman and Strauss's condition (h). -/
theorem condition_h : ImagePartitionRegular A ∧
    ∃ z : Fin 4 → ℤ, (A *ᵥ fun i => (z i : ℚ)) = 1 := by
  refine ⟨?_, integral_preimage⟩
  intro r χ
  obtain ⟨p, hp, -, hCR⟩ := (regular_isCR (G := ℕ+)).exists_idempotent ⊤
    (fun V hV => by rw [mem_top.1 hV]; exact isCR_univ)
    (fun V hV => by rw [mem_top.1 hV]; simp)
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (p : Filter ℕ+)) (p := fun n => ∃ a, χ n = a) fun n => ⟨_, rfl⟩)
  have hP : χ ⁻¹' {a} ∈ p := ha
  have hcol : ∀ l j, 0 ≤ unitCol l j := by
    intro l j
    unfold unitCol
    split <;> norm_num
  have hbound : ∀ i, layer i < 3 := by
    rintro ⟨i,j⟩
    fin_cases i <;> norm_num [layer]
  obtain ⟨b, H, -, -, hb, -, -, hit⟩ :=
    layers_hit hcol first_entries hp (fun B hB => (hCR B hB).isJSet) (k := 1) le_rfl
      (fun _ _ => 0) hbound 3 0 (by decide) _ hP 1 one_pos 0 1
  choose v hv using fun j => Scalar.exists_toInt (S := ℕ+) (b j)
    (by have := hb j; push_cast at this; omega)
  refine ⟨a, ?_⟩
  rw [solPNat_eq]
  refine ⟨v, ?_⟩
  change Hits A _ (fun j => Scalar.toInt (v j))
  rw [funext hv]
  intro i
  simpa using hit 0 i (Nat.zero_le _)

/-- Differences from two earlier blocks, each with at most h elements. -/
def earlier (B : ℕ → Finset ℕ) (k h : ℕ) : Set ℕ :=
  {s | ∃ i j, i < j ∧ j < k ∧ (B i).card ≤ h ∧ (B j).card ≤ h ∧
    ∃ a ∈ B i, ∃ b ∈ B j, s = b - a}

/-- Geometric consequences of (3) and the two placement tests.
The differences are unchanged by translating the finite patterns. -/
structure Rules (B : ℕ → Finset ℕ) : Prop where
  thin : ∀ i, ∀ a ∈ B i, ∀ b ∈ B i, 10 * b < 11 * a
  apart : ∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B j, 10 * a < b
  divides : ∀ i, ∀ a ∈ B i, ∀ b ∈ B i, a < b → 2 ^ (B i).card ∣ b - a
  avoids : ∀ k, ∀ a ∈ B k, ∀ b ∈ B k, a < b → ∀ c ∈ B k, ∀ d ∈ B k, c < d →
    d - c ∉ earlier B k ((b - a).factorization 2)

def blocks (B : ℕ → Finset ℕ) : Set ℕ+ := {x | ∃ i, (x : ℕ) ∈ B i}

variable {B : ℕ → Finset ℕ}

theorem Rules.same (h : Rules B) {i j a b : ℕ} (ha : a ∈ B i) (hb : b ∈ B j)
    (hab : a ≤ b) (hba : b ≤ 2 * a) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := h.apart i j hlt a ha b hb
    omega
  · exact heq
  · have := h.apart j i hgt b hb a ha
    omega

theorem Rules.before (h : Rules B) {i j a b : ℕ} (ha : a ∈ B i) (hb : b ∈ B j)
    (hab : 2 * a < b) : i < j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact hlt
  · subst j
    have := h.thin i a ha b hb
    omega
  · have := h.apart j i hgt b hb a ha
    omega

/-- Three terms force a single block, whose cardinality is bounded by the
two-adic valuation of their common difference. -/
theorem Rules.progression (h : Rules B) {a w : ℕ} (hw : 0 < w)
    (ha : ∃ i, a ∈ B i) (hb : ∃ i, a + w ∈ B i) (hc : ∃ i, a + 2 * w ∈ B i) :
    ∃ i, a ∈ B i ∧ a + w ∈ B i ∧ a + 2 * w ∈ B i ∧
      (B i).card ≤ w.factorization 2 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  have hjk := h.same hj hk (by omega) (by omega)
  subst k
  have ht := h.thin j _ hj _ hk
  have hij := h.same hi hj (by omega) (by omega)
  subst j
  have hd := h.divides i _ hi _ hj (by omega)
  rw [Nat.add_sub_cancel_left] at hd
  exact ⟨i, hi, hj, hk, (Nat.prime_two.pow_dvd_iff_le_factorization hw.ne').mp hd⟩

/-- The first terms a,b,c,d, expanded in z,y,x. -/
def start (x : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![x 2, x 1 + 2 * x 2, x 0 + 2 * x 1 + 4 * x 2, x 0 + 3 * x 1 + 5 * x 2]

theorem row_value (x : Fin 4 → ℕ) (i : Fin 4) (j : Fin 3) :
    (A *ᵥ fun t => (x t : ℚ)) (i,j) = ((start x i + j.val * x 3 : ℕ) : ℚ) := by
  fin_cases i <;> norm_num [A, start, mulVec, dotProduct, Fin.sum_univ_four]

/-- No positive input has all twelve outputs in the union of admissible blocks. -/
theorem no_image (h : Rules B) : solPNat A (blocks B) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  let x : Fin 4 → ℕ := fun i => (v i : ℕ)
  have hx (i : Fin 4) : 0 < x i := (v i).property
  have hrow (i : Fin 4) (j : Fin 3) : ∃ k, start x i + j.val * x 3 ∈ B k := by
    obtain ⟨n, hn, he⟩ := hv (i,j)
    change (A *ᵥ fun t => (x t : ℚ)) (i,j) = ((n : ℕ) : ℚ) at he
    rw [row_value] at he
    have he' : start x i + j.val * x 3 = (n : ℕ) := by exact_mod_cast he
    rw [he']
    exact hn
  have hp (i : Fin 4) := h.progression (a := start x i) (hx 3)
    (by simpa using hrow i 0) (by simpa using hrow i 1) (by simpa using hrow i 2)
  obtain ⟨i, ha, -, -, hi⟩ := hp 0
  obtain ⟨j, hb, -, -, hj⟩ := hp 1
  obtain ⟨k, hc, hw, -, -⟩ := hp 2
  obtain ⟨l, hd, -, -, -⟩ := hp 3
  have hx0 := hx 0
  have hx1 := hx 1
  have hx3 := hx 3
  have hij := h.before ha hb (by norm_num [start]; omega)
  have hjk := h.before hb hc (by norm_num [start]; omega)
  have hcd : start x 2 < start x 3 := by norm_num [start]; omega
  have hkl := h.same hc hd hcd.le (by norm_num [start]; omega)
  subst l
  have hbad := h.avoids k _ hc _ hw (by omega) _ hc _ hd hcd
  rw [Nat.add_sub_cancel_left] at hbad
  exact hbad ⟨i, j, hij, hjk, hi, hj, _, ha, _, hb, by norm_num [start]; omega⟩

open Finset JSetsPrescribedDifferences

/-- All cross-block differences from blocks with at most h points. -/
def cross (B : ℕ → Finset ℕ) (h : ℕ) : Set ℕ := {s | ∃ k, s ∈ earlier B k h}

theorem cross_mono {h h' : ℕ} (hh : h ≤ h') : cross B h ⊆ cross B h' := by
  rintro s ⟨k,i,j,hij,hjk,hi,hj,hab⟩
  exact ⟨k,i,j,hij,hjk,hi.trans hh,hj.trans hh,hab⟩

/-- A point specified by its position in a fixed enumeration of its block. -/
def located (P : Finset ℕ) (a n : ℕ) : Prop := ∃ ha : a ∈ P, (P.equivFin ⟨a,ha⟩).val = n

theorem located_unique {P : Finset ℕ} {a b n : ℕ}
    (ha : located P a n) (hb : located P b n) : a = b := by
  obtain ⟨ha, h1⟩ := ha
  obtain ⟨hb, h2⟩ := hb
  exact congrArg Subtype.val (P.equivFin.injective (Fin.ext (h1.trans h2.symm)))

/-- Comparing differences of similar size forces a common upper point.
The gap between the lower points then bounds the larger lower point. -/
theorem Rules.compare (hB : Rules B) {i j k l a b u v m n : ℕ}
    (hij : i < j) (hkl : k < l) (ha : located (B i) a m) (hb : located (B j) b n)
    (hu : located (B k) u m) (hv : located (B l) v n)
    (h1 : (b : ℤ) - a < v - (u : ℤ)) (h2 : (v : ℤ) - u ≤ 2 * (b - (a : ℤ))) :
    (v : ℤ) - u - (b - (a : ℤ)) ≤ a ∧
      (a : ℤ) ≤ 2 * (v - (u : ℤ) - (b - (a : ℤ))) := by
  have ha' := Exists.choose ha
  have hb' := Exists.choose hb
  have hu' := Exists.choose hu
  have hv' := Exists.choose hv
  have hab := hB.apart i j hij _ ha' _ hb'
  have huv := hB.apart k l hkl _ hu' _ hv'
  have hjl : j = l := by
    rcases lt_trichotomy j l with h | h | h
    · have := hB.apart j l h _ hb' _ hv'
      omega
    · exact h
    · have := hB.apart l j h _ hv' _ hb'
      omega
  subst l
  have he := located_unique hb hv
  rcases lt_trichotomy k i with h | h | h
  · have := hB.apart k i h _ hu' _ ha'
    omega
  · subst k
    have := located_unique ha hu
    omega
  · have := hB.apart i k h _ ha' _ hu'
    omega

/-- No bounded-size cross-block difference set contains a translate of all
nonempty finite sums of a sequence of positive integers. -/
theorem Rules.no_translate (hB : Rules B) (h : ℕ) (c : ℤ) (x : ℕ → ℕ)
    (hx : ∀ i, 0 < x i) : ¬ ContainsTranslate (cross B h) c x := by
  intro hall
  obtain ⟨p, hp⟩ := exists_unionIdem
  let S (H : Finset ℕ) := ∑ t ∈ H, (x t : ℤ)
  have hS {H K : Finset ℕ} (hd : Disjoint H K) : S (H ∪ K) = S H + S K :=
    sum_union hd
  have hpos : ∀ᶠ H : Finset ℕ in p, 0 < S H :=
    hp.ne.mono fun H hH => sum_pos (fun i _ => by exact_mod_cast hx i) hH
  have hlarge (n : ℕ) : ∀ᶠ H : Finset ℕ in p, (n : ℤ) < S H := by
    induction n with
    | zero => simpa using hpos
    | succ n ih =>
      apply (hp.idem _).2
      filter_upwards [ih, (hp.idem fun _ => True).1 (Eventually.of_forall fun _ => trivial)]
        with H hH hd
      filter_upwards [hpos,hd] with K hK hdK
      exact ⟨hdK.1, by rw [hS hdK.1]; omega⟩
  let W (q : Fin h × Fin h) (H : Finset ℕ) := ∃ i j a b, i < j ∧
    located (B i) a q.1.val ∧ located (B j) b q.2.val ∧ (b : ℤ) - a = c + S H
  have hcolor : ∀ᶠ H : Finset ℕ in p, ∃ q, W q H := by
    filter_upwards [hp.ne] with H hH
    obtain ⟨s, ⟨_,i,j,hij,_,hi,hj,a,ha,b,hb,rfl⟩, he⟩ := hall H hH
    have hlt := hB.apart _ _ hij _ ha _ hb
    refine ⟨(⟨_,lt_of_lt_of_le ((B i).equivFin ⟨a,ha⟩).isLt hi⟩,
      ⟨_,lt_of_lt_of_le ((B j).equivFin ⟨b,hb⟩).isLt hj⟩), i,j,a,b,hij,
      ⟨ha,rfl⟩, ⟨hb,rfl⟩, ?_⟩
    change ((b - a : ℕ) : ℤ) = c + S H at he
    omega
  obtain ⟨q,hq⟩ := Ultrafilter.eventually_exists_iff.1 hcolor
  have hnext := (hp.idem (W q)).1 hq
  obtain ⟨H,hH,hH'⟩ := (hpos.and hnext).exists
  obtain ⟨K,hK,hK'⟩ := ((hlarge (2 * S H).toNat).and hnext).exists
  obtain ⟨T,⟨hT,hT'⟩,⟨hHT,hHT'⟩,hKT,hKT'⟩ :=
    (((hlarge (S K - c).toNat).and hq).and (hH'.and hK')).exists
  obtain ⟨i,j,a,b,hij,ha,hb,he⟩ := hT'
  obtain ⟨u,v,d,e,huv,hd,hee,he'⟩ := hHT'
  obtain ⟨u',v',d',e',huv',hd',hee',he''⟩ := hKT'
  rw [hS hHT] at he'
  rw [hS hKT] at he''
  have hsmall := (hB.compare hij huv ha hb hd hee (by omega) (by omega)).2
  have hbig := (hB.compare hij huv' ha hb hd' hee' (by omega) (by omega)).1
  omega

variable {p : Ultrafilter (Finset ℕ)}

theorem sum_dvd (hp : UnionIdem p) (g : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ H : Finset ℕ in p, (n : ℤ) ∣ ∑ i ∈ H, g i :=
  multiples_mem (hp.map_sum g) n hn

/-- On a disjoint union we can keep the valuation of one difference fixed,
and apply the translated-sums obstruction to the other difference. -/
theorem Rules.pass_pair (hB : Rules B) (hp : UnionIdem p) (f g : ℕ → ℤ) :
    ∀ᶠ H : Finset ℕ in p, ∀ r s : ℕ, 0 < r → 0 < s →
      (r : ℤ) = ∑ i ∈ H, f i → (s : ℤ) = ∑ i ∈ H, g i →
      s ∉ cross B (r.factorization 2) := by
  let bad (H : Finset ℕ) := ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
    (r : ℤ) = ∑ i ∈ H, f i ∧ (s : ℤ) = ∑ i ∈ H, g i ∧ s ∈ cross B (r.factorization 2)
  suffices h : ¬ ∀ᶠ H : Finset ℕ in p, bad H by
    filter_upwards [Ultrafilter.eventually_not.2 h] with H hH
    exact fun r s hr hs he he' hmem => hH ⟨r,s,hr,hs,he,he',hmem⟩
  intro h
  obtain ⟨H,⟨r,s,hr,_,he,he',-⟩,hH⟩ := (h.and ((hp.idem bad).1 h)).exists
  let m := r.factorization 2
  have hav := hp.eventually_avoid (cross B m) (s : ℤ) (hB.no_translate m s) g
  obtain ⟨K,⟨u,v,_,hv,hu',hv',-⟩,⟨hd,⟨a,b,ha,_,ha',hb',hb⟩⟩,hdiv,hav'⟩ :=
    (h.and (hH.and ((sum_dvd hp f (2 ^ (m+1)) (by positivity)).and hav))).exists
  rw [sum_union hd, ← he, ← hu'] at ha'
  rw [sum_union hd, ← he'] at hb'
  rw [← hu'] at hdiv
  have hdu : 2 ^ (m+1) ∣ u := by exact_mod_cast hdiv
  have hm : a.factorization 2 ≤ m := by
    by_contra! hlt
    have hda := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr
      (show m + 1 ≤ a.factorization 2 from hlt)
    have hr' : a = r + u := by omega
    rw [hr'] at hda
    have hdr := (Nat.dvd_add_iff_left hdu).mpr hda
    have hcontra : m + 1 ≤ m :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hr.ne').mp hdr
    omega
  exact hav' (by omega) b (cross_mono hm hb) hb'

/-- Both tests for a proposed pattern. E is the family of forbidden
cross-block differences available at the time of the test. -/
def GoodPattern (E : ℕ → Set ℕ) (P : Finset ℕ) : Prop :=
  (∀ a ∈ P, ∀ b ∈ P, a < b → 2 ^ P.card ∣ b - a) ∧
  (∀ a ∈ P, ∀ b ∈ P, a < b → ∀ c ∈ P, ∀ d ∈ P, c < d →
    d - c ∉ E ((b - a).factorization 2))

/-- Simultaneous admissibility for the finite set of column sums. -/
theorem Rules.good_sums (hB : Rules B) {k : ℕ} (f : ℕ → Fin k → ℕ) :
    ∃ H : Finset ℕ, H.Nonempty ∧
      GoodPattern (cross B) (univ.image fun j => ∑ i ∈ H, f i j) := by
  obtain ⟨p, hp⟩ := exists_unionIdem
  let D (q : Fin k × Fin k) (i : ℕ) : ℤ := (f i q.2 : ℤ) - f i q.1
  have h1 : ∀ᶠ H : Finset ℕ in p, ∀ j : Fin k,
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ H, (f i j : ℤ) :=
    eventually_all.2 fun j => sum_dvd hp (fun i => (f i j : ℤ)) (2 ^ k) (by positivity)
  have h2 : ∀ᶠ H : Finset ℕ in p, ∀ q q' : Fin k × Fin k,
      ∀ r s : ℕ, 0 < r → 0 < s → (r : ℤ) = ∑ i ∈ H, D q i →
        (s : ℤ) = ∑ i ∈ H, D q' i → s ∉ cross B (r.factorization 2) :=
    eventually_all.2 fun q => eventually_all.2 fun q' => hB.pass_pair hp (D q) (D q')
  obtain ⟨H,hH,hdiv,hpass⟩ := (hp.ne.and (h1.and h2)).exists
  let S (j : Fin k) := ∑ i ∈ H, f i j
  have hd (j : Fin k) : 2 ^ k ∣ S j := by
    have : ((2 ^ k : ℕ) : ℤ) ∣ (S j : ℤ) := by
      rw [show (S j : ℤ) = ∑ i ∈ H, (f i j : ℤ) from Nat.cast_sum _ _]
      exact hdiv j
    exact_mod_cast this
  have he (i j : Fin k) (h : S i < S j) :
      ((S j - S i : ℕ) : ℤ) = ∑ t ∈ H, D (i,j) t := by
    rw [Nat.cast_sub h.le]
    simp only [S, Nat.cast_sum, D, sum_sub_distrib]
  refine ⟨H,hH,?_,?_⟩
  · intro a ha b hb _
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have hc : (univ.image S).card ≤ k := by
      simpa using (card_image_le (f := S) (s := univ))
    exact (Nat.pow_dvd_pow 2 hc).trans (Nat.dvd_sub (hd j) (hd i))
  · intro a ha b hb hab c hc d hd' hcd
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp hc
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
    exact hpass (i,j) (u,v) _ _ (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt hcd)
      (he i j hab) (he u v hcd)

/-- Translation preserves both tests. -/
theorem GoodPattern.shift {E : ℕ → Set ℕ} {P : Finset ℕ} (hg : GoodPattern E P) (T : ℕ) :
    GoodPattern E (P.image (T + ·)) := by
  constructor
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he),
      show T + y - (T + x) = y - x by omega]
    exact hg.1 _ hx _ hy (by omega)
  · intro a ha b hb hab c hc d hd hcd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [show T + y - (T + x) = y - x by omega, show T + v - (T + u) = v - u by omega]
    exact hg.2 _ hx _ hy (by omega) _ hu _ hv (by omega)

theorem earlier_congr {B' : ℕ → Finset ℕ} {k : ℕ} (he : ∀ i < k, B i = B' i) :
    earlier B k = earlier B' k := by
  funext h
  ext s
  constructor
  · rintro ⟨i,j,hij,hjk,hi,hj,a,ha,b,hb,hs⟩
    rw [he i (hij.trans hjk)] at hi ha
    rw [he j hjk] at hj hb
    exact ⟨i,j,hij,hjk,hi,hj,a,ha,b,hb,hs⟩
  · rintro ⟨i,j,hij,hjk,hi,hj,a,ha,b,hb,hs⟩
    rw [← he i (hij.trans hjk)] at hi ha
    rw [← he j hjk] at hj hb
    exact ⟨i,j,hij,hjk,hi,hj,a,ha,b,hb,hs⟩

open Classical in
/-- Enumerate all finite sets directly, without subtracting their minima.
A rejected pattern contributes an empty block. -/
noncomputable def place (e : ℕ → Finset ℕ) (k : ℕ) : Finset ℕ :=
  let past := fun i => if _h : i < k then place e i else ∅
  let T := 1 + 10 * ((e k).sup id + (range k).sup fun i => (past i).sup id)
  if GoodPattern (earlier past k) (e k) then (e k).image (T + ·) else ∅
termination_by k

open Classical in
theorem place_spec (e : ℕ → Finset ℕ) (k : ℕ) :
    ∃ T, 0 < T ∧ 10 * (e k).sup id < T ∧ (∀ i < k, ∀ a ∈ place e i, 10 * a < T) ∧
      place e k = if GoodPattern (earlier (place e) k) (e k) then
        (e k).image (T + ·) else ∅ := by
  let past := fun i => if i < k then place e i else ∅
  have he (i : ℕ) (hi : i < k) : past i = place e i := ite_eq_left hi
  let M := (range k).sup fun i => (past i).sup id
  refine ⟨1 + 10 * ((e k).sup id + M), by omega, by omega, ?_, ?_⟩
  · intro i hi a ha
    have h1 : a ≤ (past i).sup id := by
      rw [he i hi]
      exact Finset.le_sup (f := id) ha
    have h2 : (past i).sup id ≤ M := Finset.le_sup (f := fun j => (past j).sup id)
      (mem_range.mpr hi)
    omega
  · rw [place, ← earlier_congr he]
    simp only [M, past, dite_eq_ite]

theorem place_rules (e : ℕ → Finset ℕ) : Rules (place e) := by
  classical
  have hgood (k : ℕ) : GoodPattern (earlier (place e) k) (place e k) := by
    obtain ⟨T,_,_,_,he⟩ := place_spec e k
    rw [he]
    split
    · rename_i hg
      exact hg.shift T
    · simp [GoodPattern]
  refine ⟨?_, ?_, fun k => (hgood k).1, fun k => (hgood k).2⟩
  · intro k a ha b hb
    obtain ⟨T,_,ht,_,he⟩ := place_spec e k
    rw [he] at ha hb
    split at ha
    · rename_i hg
      rw [ite_eq_left hg] at hb
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      have hv' : v ≤ (e k).sup id := Finset.le_sup (f := id) hv
      omega
    · simp at ha
  · intro i k hik a ha b hb
    obtain ⟨T,_,_,ht,he⟩ := place_spec e k
    rw [he] at hb
    split at hb
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      have := ht i hik a ha
      omega
    · simp at hb

/-- Each pattern passing both tests for the full sequence occurs up to a
positive shift. Testing against the past only makes the test weaker. -/
theorem place_contains {e : ℕ → Finset ℕ} {k : ℕ} (hg : GoodPattern (cross (place e)) (e k)) :
    ∃ T, 0 < T ∧ ∀ a ∈ e k, T + a ∈ place e k := by
  classical
  obtain ⟨T,hT,_,_,he⟩ := place_spec e k
  have h : GoodPattern (earlier (place e) k) (e k) :=
    ⟨hg.1, fun a ha b hb hab c hc d hd hcd hmem =>
      hg.2 a ha b hb hab c hc d hd hcd ⟨k,hmem⟩⟩
  refine ⟨T,hT,fun a ha => ?_⟩
  rw [he, ite_eq_left h]
  exact mem_image_of_mem _ ha

/-- An admissible sequence of blocks whose union is a J-set. -/
theorem exists_blocks_j : ∃ B : ℕ → Finset ℕ, Rules B ∧
    EssentialCrMatrixPreimages.IsJSet (blocks B) := by
  obtain ⟨e,he⟩ := exists_list (Finset ℕ)
  refine ⟨place e, place_rules e, ?_⟩
  intro k _ x
  obtain ⟨H,hH,hg⟩ := (place_rules e).good_sums (fun t j => (x t j : ℕ))
  obtain ⟨n,_,hn⟩ := he (univ.image fun j => ∑ t ∈ H, (x t j : ℕ)) 0
  rw [← hn] at hg
  obtain ⟨T,hT,hmem⟩ := place_contains hg
  let t : ℕ+ := ⟨T,hT⟩
  refine ⟨t,H,hH,fun j => ⟨n,?_⟩⟩
  have hsum : ((shiftSum t (fun i => x i j) H : ℕ+) : ℕ) = T + ∑ i ∈ H, (x i j : ℕ) := by
    have h := toInt_shiftSum t (fun i => x i j) H
    change (((shiftSum t (fun i => x i j) H : ℕ+) : ℕ) : ℤ) =
      (T : ℤ) + ∑ i ∈ H, ((x i j : ℕ) : ℤ) at h
    exact_mod_cast h
  rw [hsum]
  apply hmem
  rw [hn]
  exact mem_image_of_mem _ (mem_univ j)

/-- The J-set part of Question 5.7: this matrix satisfies (h), yet even
existence of a positive input fails for a J-set. -/
theorem jset_counterexample :
    ImagePartitionRegular A ∧ (∃ z : Fin 4 → ℤ, (A *ᵥ fun i => (z i : ℚ)) = 1) ∧
    ∃ C : Set ℕ+, EssentialCrMatrixPreimages.IsJSet C ∧ solPNat A C = ∅ := by
  obtain ⟨B,hB,hJ⟩ := exists_blocks_j
  exact ⟨condition_h.1, condition_h.2, blocks B, hJ, no_image hB⟩

/-- Both J-set implications fail for this same target. -/
theorem fails_preservation : ∃ C : Set ℕ+, EssentialCrMatrixPreimages.IsJSet C ∧
    solPNat A C = ∅ ∧ ¬ EssentialCrMatrixPreimages.IsJSet (solPNat A C) := by
  obtain ⟨C,hC,hsol⟩ := jset_counterexample.2.2
  refine ⟨C,hC,hsol,?_⟩
  rw [hsol]
  intro h
  obtain ⟨a,H,_,hh⟩ := h 1 le_rfl (fun _ _ _ => 1)
  exact hh 0

end HindmanStraussDensityJ
