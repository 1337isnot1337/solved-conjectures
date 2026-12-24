import Conjectures.Erdos866PairwiseSums.Seven

/-!
# Erdős 866, an explicit finite quartet and separation test

Finite steps from sections 1 and 2 of the rigidity note (#1537).
Uses Farzan Ahmed Hossain's #2688 definitions and adapts his
`exists_quartet`, counting both orientations over a fixed midpoint here.
-/

namespace Erdos866PairwiseSums
open Finset

/-- More than four ordered endpoints per forbidden value, plus the four
endpoints of two initial pairs, suffice. -/
lemma rich_midpoint {R : Finset ℤ} {a p q : ℤ}
    (hR : ∀ x ∈ R, x % 2 = a ∧ p ≤ x ∧ x ≤ q) (hpq : p ≤ q) (k : ℕ)
    (hbig : (q - p + 1) * k < (R.card : ℤ) * (R.card - 1)) :
    ∃ (P : ℤ) (D : Finset ℤ), k < D.card ∧ ∀ x ∈ D, x ∈ R ∧ P - x ∈ R ∧ x ≠ P - x := by
  let mid (t : ℤ × ℤ) := (t.1 + t.2) / 2
  have key : ∀ t ∈ R.offDiag, mid t ∈ Icc p q ∧ t.1 + t.2 = 2 * mid t := by
    intro t ht
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp ht
    have := hR _ hx
    have := hR _ hy
    rw [mem_Icc]
    unfold mid
    omega
  have hbound : (Icc p q).card * k < R.offDiag.card := by
    have hc : ((Icc p q).card : ℤ) = q - p + 1 := by rw [Int.card_Icc]; omega
    have ho : (R.offDiag.card : ℤ) = (R.card : ℤ) * (R.card - 1) := by
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
    exact_mod_cast (show ((Icc p q).card : ℤ) * k < R.offDiag.card by rwa [hc, ho])
  obtain ⟨m, _, hm⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun t ht => (key t ht).1) hbound
  let S := R.offDiag.filter fun t => mid t = m
  have sub (t : ℤ × ℤ) (ht : t ∈ S) : 2*m - t.1 = t.2 := by
    obtain ⟨h, h'⟩ := mem_filter.mp ht
    have := (key _ h).2
    omega
  refine ⟨2*m, S.image Prod.fst, ?_, ?_⟩
  · have inj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) := by
      intro t ht u hu he
      exact Prod.ext he (by rw [← sub _ ht, ← sub _ hu, he])
    rwa [card_image_of_injOn inj]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    rw [sub _ ht]
    exact mem_offDiag.mp (mem_filter.mp ht).1

/-- If (x, P−x) is the third ordered pair, each forbidden quartet value
rules out at most four choices of x. -/
lemma pick_three {P : ℤ} {D : Finset ℤ} (B : Finset ℤ)
    (hD : 4 * B.card + 4 < D.card) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x ≠ y ∧ x ≠ P-y ∧
      z ≠ x ∧ z ≠ y ∧ z ≠ P-x ∧ z ≠ P-y ∧
      ∀ b ∈ B, b ≠ x+y+z-P ∧ b ≠ x-y-z+P ∧ b ≠ y-x-z+P ∧ b ≠ z-x-y+P := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,P-x} : Finset ℤ).card < D.card from card_le_two.trans_lt (by omega))
  let bad (b : ℤ) : Finset ℤ := {b-x-y+P, x-y+P-b, y-x+P-b, b+x+y-P}
  have hbad : (B.biUnion bad).card ≤ 4 * B.card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _b ∈ B, 4 := sum_le_sum fun _ _ => card_le_four
      _ = _ := by simp [mul_comm]
  have hc : ((B.biUnion bad) ∪ {x,y,P-x,P-y}).card < D.card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add hbad card_le_four).trans_lt hD)
  obtain ⟨z, hz, hnz⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hny hnz
  refine ⟨x,hx,y,hy,z,hz,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro b hb
  have h : z ∉ bad b := fun h => hnz.1 (mem_biUnion.mpr ⟨b,hb,h⟩)
  simp only [bad, mem_insert, mem_singleton] at h
  omega

/-- A quartet avoiding all prescribed values, in the full interval
[2p−q,2q−p]. No asymptotic lower bound on a threshold is required. -/
theorem quartet_avoiding {N : ℕ} {A : Finset ℤ} {a p q : ℤ} (R B : Finset ℤ)
    (hR : ∀ x ∈ R, x ∈ Eset N A ∧ x % 2 = a ∧ p ≤ x ∧ x ≤ q) (hpq : p ≤ q)
    (hbig : (q - p + 1) * (4 * (B.card : ℤ) + 4) < (R.card : ℤ) * (R.card - 1)) :
    ∃ Q : Finset ℤ, Q.card = 4 ∧ (∀ b ∈ Q, 2*p-q ≤ b ∧ b ≤ 2*q-p ∧ b % 2 = a) ∧
      Disjoint Q B ∧ ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → b + b' ∈ A := by
  obtain ⟨P0, D, hc, hD⟩ := rich_midpoint (R := R) (a := a) (fun x hx => (hR x hx).2)
    hpq (4 * B.card + 4) (by push_cast; exact hbig)
  obtain ⟨x1,h1,x2,h2,x3,h3,h12,h12',h31,h32,h31',h32',forb⟩ :=
    pick_three (P := P0) B hc
  obtain ⟨hx1,hy1,hn1⟩ := hD x1 h1
  obtain ⟨hx2,hy2,hn2⟩ := hD x2 h2
  obtain ⟨hx3,hy3,hn3⟩ := hD x3 h3
  have rx1 := hR _ hx1
  have rx2 := hR _ hx2
  have rx3 := hR _ hx3
  have ry1 := hR _ hy1
  have ry2 := hR _ hy2
  have ry3 := hR _ hy3
  have A1 := (mem_Eset.1 rx1.1).2.2; have A2 := (mem_Eset.1 rx2.1).2.2
  have A3 := (mem_Eset.1 rx3.1).2.2; have B1 := (mem_Eset.1 ry1.1).2.2
  have B2 := (mem_Eset.1 ry2.1).2.2; have B3 := (mem_Eset.1 ry3.1).2.2
  set b1 := x1 + x2 + x3 - P0 with hb1
  refine ⟨{b1, 2 * x1 - b1, 2 * x2 - b1, 2 * x3 - b1}, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · omega
    · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  · intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> omega
  · rw [disjoint_left]
    intro b hb hbad
    have := forb b hbad
    simp only [mem_insert, mem_singleton] at hb
    omega
  · intro b hb b' hb' hbb
    simp only [mem_insert, mem_singleton] at hb hb'
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hbb
      | (apply mem_of_eq' _ A1; linarith)
      | (apply mem_of_eq' _ A2; linarith)
      | (apply mem_of_eq' _ A3; linarith)
      | (apply mem_of_eq' _ B1; linarith)
      | (apply mem_of_eq' _ B2; linarith)
      | (apply mem_of_eq' _ B3; linarith)

/-- The three translated sets of odd holes exhaust the bad quartet
entries. This is the cross-interval obstruction in §1 of rigidity.md. -/
theorem cross_obstruction {N : ℕ} {A : Finset ℤ} (hav : Avoids false 7 A)
    {a p q : ℤ} (R : Finset ℤ)
    (hR : ∀ x ∈ R, x ∈ Eset N A ∧ x % 2 = a ∧ p ≤ x ∧ x ≤ q) (hpq : p ≤ q)
    (hbig : (q - p + 1) * (12 * ((Mset N A).card : ℤ) + 4) <
      (R.card : ℤ) * (R.card - 1))
    (T : Finset ℤ) (hT : T.card = 3)
    (ht : ∀ t ∈ T, t % 2 ≠ a ∧ 2 ≤ 2*p-q+t ∧ 2*q-p+t ≤ 2*N)
    (hs : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x + y ∈ A) : False := by
  let B := ((Mset N A) ×ˢ T).image (fun t => t.1 - t.2)
  have hb : B.card ≤ (Mset N A).card * 3 := by
    refine card_image_le.trans ?_
    rw [card_product, hT]
  obtain ⟨Q,hQc,hQ,hd,hQQ⟩ := quartet_avoiding R B hR hpq (by
    apply lt_of_le_of_lt _ hbig
    exact mul_le_mul_of_nonneg_left (by omega) (by omega))
  have hcross : ∀ b ∈ Q, ∀ x ∈ T, b + x ∈ A := by
    intro b hq x hx
    by_contra hc
    have hq' := hQ b hq
    have hx' := ht x hx
    have hm : b + x ∈ Mset N A := mem_Mset.mpr ⟨by omega, by omega, by omega, hc⟩
    exact disjoint_left.mp hd hq (mem_image.mpr ⟨(b+x,x), mem_product.mpr ⟨hm,hx⟩,
      by simp⟩)
  have hd' : Disjoint Q T :=
    disjoint_left.mpr fun x hx hy => (ht x hy).1 (hQ x hx).2.2
  apply hav (Q ∪ T)
  refine ⟨by rw [card_union_of_disjoint hd', hQc, hT], (by simp [InD]), ?_⟩
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hQQ _ hx _ hy hxy
  · exact hcross _ hx _ hy
  · rw [add_comm]; exact hcross _ hy _ hx
  · exact hs _ hx _ hy hxy

/-- The exact interval test. Either the least or the largest translated
endpoint must fall outside [2,2N]. This statement needs only 2q−p ≤ w. -/
theorem endpoint_spacing {N : ℕ} {A : Finset ℤ} (hav : Avoids false 7 A)
    {a p q w : ℤ} (R : Finset ℤ)
    (hR : ∀ x ∈ R, x ∈ Eset N A ∧ x % 2 = a ∧ p ≤ x ∧ x ≤ q)
    (hpq : p ≤ q)
    (hbig : (q-p+1) * (12 * ((Mset N A).card : ℤ) + 4) <
      (R.card : ℤ) * (R.card - 1))
    (hw : w ∈ Eset N A) (hwpar : w % 2 ≠ a) (hor : 2*q-p ≤ w)
    {u v : ℤ} (hu : u ∈ Eset N A) (hv : v ∈ Eset N A)
    (hupar : u % 2 = a) (hvpar : v % 2 = a)
    (hne : u ≠ v) (htop : w+2 ≤ 2*p-q+u+v) :
    min (w+(2*p-q)-2) (2*N-w-(2*q-p)) < |u-v| := by
  by_contra! h
  obtain ⟨hu₁,hu₂,Au⟩ := mem_Eset.mp hu
  obtain ⟨hv₁,hv₂,Av⟩ := mem_Eset.mp hv
  obtain ⟨hw₁,hw₂,Aw⟩ := mem_Eset.mp hw
  have hup := le_abs_self (u-v)
  have hvp := neg_le_abs (u-v)
  rw [le_min_iff] at h
  let T : Finset ℤ := {u+v-w, u+w-v, v+w-u}
  apply cross_obstruction hav R hR hpq hbig T
  · unfold T
    rw [card_insert_of_notMem, card_pair]
    · omega
    · simp only [mem_insert, mem_singleton]; omega
  · intro t ht
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> omega
  · intro x hx y hy hxy
    simp only [T, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | (apply mem_of_eq' _ Au; ring1)
      | (apply mem_of_eq' _ Av; ring1)
      | (apply mem_of_eq' _ Aw; ring1)

/-- In the orientation w ≥ 2p, the top cross interval costs at most
(2q−p) ≤ 51w/100, leaving 49w/100 for the gap between u and v.
The cutoff on u+v may be used directly, without rounding each point. -/
theorem mixed_spacing {N : ℕ} {A : Finset ℤ} (hav : Avoids false 7 A)
    {a p q w : ℤ} (R : Finset ℤ)
    (hR : ∀ x ∈ R, x ∈ Eset N A ∧ x % 2 = a ∧ p ≤ x ∧ x ≤ q)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hband : 100*(q-p) ≤ p)
    (hbig : (q-p+1) * (12 * ((Mset N A).card : ℤ) + 4) <
      (R.card : ℤ) * (R.card - 1))
    (hw : w ∈ Eset N A) (hwpar : w % 2 ≠ a) (hor : 2*p ≤ w)
    {u v : ℤ} (hu : u ∈ Eset N A) (hv : v ∈ Eset N A)
    (hupar : u % 2 = a) (hvpar : v % 2 = a)
    (hne : u ≠ v) (htop : w+2 ≤ 2*p-q+u+v) :
    49*w < 100*|u-v| := by
  have hgap := endpoint_spacing hav R hR hpq hbig hw hwpar (by omega)
    hu hv hupar hvpar hne htop
  have := (mem_Eset.mp hw).2.1
  rw [min_lt_iff] at hgap
  omega

/-- Packing with the full endpoint spacing, which can exceed 49w/100. -/
theorem tail_packing {N : ℕ} {A : Finset ℤ} (hav : Avoids false 7 A)
    {a p q w : ℤ} (R : Finset ℤ)
    (hR : ∀ x ∈ R, x ∈ Eset N A ∧ x % 2 = a ∧ p ≤ x ∧ x ≤ q)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hband : 100*(q-p) ≤ p)
    (hbig : (q-p+1) * (12 * ((Mset N A).card : ℤ) + 4) <
      (R.card : ℤ) * (R.card - 1))
    (hw : w ∈ Eset N A) (hwpar : w % 2 ≠ a) (hor : 2*p ≤ w)
    {L : ℤ} (hL : L ≤ N) (hcut : w+2 ≤ 2*p-q+2*L) :
    let s := min (w+(2*p-q)-2) (2*N-w-(2*q-p)) + 1
    ((((Eset N A).filter fun u => u % 2 = a ∧ L ≤ u).card) : ℤ) ≤
      (N-L)/s + 1 := by
  intro s
  have hwN := (mem_Eset.mp hw).2.1
  have hs : 0 < s := by unfold s; omega
  let U := (Eset N A).filter fun u => u % 2 = a ∧ L ≤ u
  have hu : U.card ≤ (Icc (0 : ℤ) ((N-L)/s)).card := by
    apply card_le_card_of_injOn (fun u => (u-L)/s)
    · intro u h
      obtain ⟨he,_,hl⟩ := mem_filter.mp (show u ∈ U from h)
      have := (mem_Eset.mp he).2.1
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hs.le,
        Int.ediv_le_ediv hs (by omega)⟩
    · intro u hu v hv he
      obtain ⟨heu,hpu,hlu⟩ := mem_filter.mp (show u ∈ U from hu)
      obtain ⟨hev,hpv,hlv⟩ := mem_filter.mp (show v ∈ U from hv)
      by_contra hne
      have hgap := endpoint_spacing hav R hR hpq hbig hw hwpar (by omega)
        heu hev hpu hpv hne (by omega)
      have hu' := Int.emod_add_mul_ediv (u-L) s
      change (u-L)/s = (v-L)/s at he
      rw [he] at hu'
      have hv' := Int.emod_add_mul_ediv (v-L) s
      have h1 := Int.emod_nonneg (u-L) hs.ne'
      have h2 := Int.emod_nonneg (v-L) hs.ne'
      have h3 := Int.emod_lt_of_pos (u-L) hs
      have h4 := Int.emod_lt_of_pos (v-L) hs
      have : |u-v| < s := abs_lt.mpr (by constructor <;> omega)
      unfold s at this
      omega
  rw [Int.card_Icc] at hu
  change (U.card : ℤ) ≤ _
  have := Int.ediv_nonneg (show 0 ≤ (N : ℤ) - L by omega) hs.le
  omega

end Erdos866PairwiseSums
