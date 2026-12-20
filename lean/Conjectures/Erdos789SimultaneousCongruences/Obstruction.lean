import Conjectures.Erdos789SimultaneousCongruences.Layers
import Conjectures.Erdos789SimultaneousCongruences.Sums

/-!
# Erdős 789: the layered lists obstruct every modular certificate

Section 4 of `results/erdos-789-simultaneous-congruences/PROOF.md`: for the layered set,
`ρ(A) < k`, for arbitrary composite moduli.
-/

namespace Erdos789SimultaneousCongruences

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Two labels in different groups of a certificate never divide one another. -/
theorem not_dvd_of_ne_parts {b : ι → ℤ} {S : Finset ι} {P : Finpartition S}
    {q : Finset ι → ℕ} {r : Finset ι → ℤ} (hc : IsCertificate b S P q r) {G G' : Finset ι}
    (hG : G ∈ P.parts) (hG' : G' ∈ P.parts) (hne : G ≠ G') {x y : ι} (hx : x ∈ G)
    (hy : y ∈ G') : ¬ b x ∣ b y := by
  intro hd
  have hxS : x ∈ S := P.le hG hx
  have hxG' : x ∉ G' := fun h => hne (P.eq_of_mem_parts hG hG' hx h)
  have h1 := hc.dvd_out G' hG' x hxS hxG'
  have h2 : (q G' : ℤ) ∣ b y := h1.trans hd
  have h3 : (q G' : ℤ) ∣ r G' - b y := (hc.cong G' hG' y hy).dvd
  have h4 : (q G' : ℤ) ∣ r G' := by
    have := dvd_add h3 h2; simpa using this
  have h5 : Int.gcd (q G' : ℤ) (r G') = q G' := by
    have := Int.gcd_eq_left (by positivity) h4
    exact_mod_cast this
  have h6 := hc.card_lt G' hG'
  have hq := hc.two_le G' hG'
  rw [resOrder, h5, Nat.div_self (by omega)] at h6
  have : 0 < G'.card := Finset.card_pos.2 ⟨y, hy⟩
  omega

/-- The list takes injectively the values `M_{tl i} · ul i` of the layered set. -/
structure LayeredList (k F : ℕ) (b : ι → ℤ) (tl ul : ι → ℕ) : Prop where
  inj : Function.Injective b
  tl_lt : ∀ i, tl i < F
  ul_mem : ∀ i, ul i ∈ units k
  eq : ∀ i, b i = ((mult k F (tl i) * ul i : ℕ) : ℤ)

theorem val_le_of_dvd_sub {p a c X Y : ℕ} (hca : c ≤ a) (hXY : ((p ^ a : ℕ) : ℤ) ∣ (X : ℤ) - Y)
    (hX : p ^ c ∣ X) : p ^ c ∣ Y := by
  have h1 : ((p ^ c : ℕ) : ℤ) ∣ (X : ℤ) - Y :=
    (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow p hca)).trans hXY
  have h2 : ((p ^ c : ℕ) : ℤ) ∣ (X : ℤ) := Int.natCast_dvd_natCast.2 hX
  have h3 : ((p ^ c : ℕ) : ℤ) ∣ (Y : ℤ) := by
    have := dvd_sub h2 h1; simpa using this
  exact Int.natCast_dvd_natCast.1 h3

theorem nU_mul_sixteen_le (k : ℕ) : 16 * nU k ≤ k ^ 2 := by
  unfold nU; have := Nat.div_mul_le_self (k ^ 2) 16; omega

omit [DecidableEq ι] in
/-- **A single group cannot reach size `k`** (Section 4, arbitrary composite moduli). -/
theorem single_group_card_lt {k F : ℕ} (hk : 2 ≤ k) (hF : 8 * F ≤ k) {b : ι → ℤ}
    {tl ul : ι → ℕ} (hL : LayeredList k F b tl ul) (G : Finset ι) (q : ℕ) (r : ℤ)
    (hq : 2 ≤ q) (hcong : ∀ i ∈ G, b i ≡ r [ZMOD (q : ℤ)]) (hcard : G.card < resOrder q r) :
    G.card < k := by
  by_contra hcon
  push Not at hcon
  set s := resOrder q r with hsdef
  set g := Int.gcd (q : ℤ) r with hgdef
  set n := nU k with hn
  have hks : k < s := by omega
  have hgq : g ∣ q := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left _ _)
  have hsg : s * g = q := Nat.div_mul_cancel hgq
  have hg0 : g ≠ 0 := by intro h; rw [h] at hsg; omega
  have hs0 : s ≠ 0 := by omega
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  have hps_le : p ≤ s := Nat.le_of_dvd (by omega) hps
  set val : ι → ℕ := fun i => mult k F (tl i) * ul i with hval
  have hval0 : ∀ i, val i ≠ 0 := fun i =>
    mul_ne_zero (mult_ne_zero _ _ _) (units_ne_zero (hL.ul_mem i))
  have hbval : ∀ i, b i = (val i : ℤ) := hL.eq
  set a := q.factorization p with ha
  have hpa_q : p ^ a ∣ q := Nat.ordProj_dvd q p
  -- (i) valuations below `a`
  have hlt : ∀ x ∈ G, (val x).factorization p < a := by
    intro x hx
    by_contra h
    push Not at h
    have h1 : p ^ a ∣ val x := (hp.pow_dvd_iff_le_factorization (hval0 x)).2 h
    have h3 : (q : ℤ) ∣ r - b x := (hcong x hx).dvd
    have h4 : ((p ^ a : ℕ) : ℤ) ∣ r := by
      have e1 : ((p ^ a : ℕ) : ℤ) ∣ r - b x := (Int.natCast_dvd_natCast.2 hpa_q).trans h3
      have e2 : ((p ^ a : ℕ) : ℤ) ∣ b x := by rw [hbval]; exact Int.natCast_dvd_natCast.2 h1
      have := dvd_add e1 e2; simpa using this
    have h5 : p ^ a ∣ g := Int.dvd_gcd (Int.natCast_dvd_natCast.2 hpa_q) h4
    have h6 : a ≤ g.factorization p := (hp.pow_dvd_iff_le_factorization hg0).1 h5
    have h7 : 1 ≤ s.factorization p := hp.factorization_pos_of_dvd hs0 hps
    have h8 : q.factorization p = s.factorization p + g.factorization p := by
      rw [← hsg, Nat.factorization_mul hs0 hg0]; rfl
    omega
  -- (ii) equal valuations
  have hpaxy : ∀ x ∈ G, ∀ y ∈ G, ((p ^ a : ℕ) : ℤ) ∣ (val x : ℤ) - val y := by
    intro x hx y hy
    have : (q : ℤ) ∣ b x - b y := by
      have h1 := (hcong x hx).dvd
      have h2 := (hcong y hy).dvd
      have := dvd_sub h2 h1; rw [show r - b y - (r - b x) = b x - b y by ring] at this
      exact this
    rw [hbval, hbval] at this
    exact (Int.natCast_dvd_natCast.2 hpa_q).trans this
  have hle : ∀ x ∈ G, ∀ y ∈ G, (val x).factorization p ≤ (val y).factorization p := by
    intro x hx y hy
    have := val_le_of_dvd_sub (hlt x hx).le (hpaxy x hx y hy) (Nat.ordProj_dvd (val x) p)
    exact (hp.pow_dvd_iff_le_factorization (hval0 y)).1 this
  have heq : ∀ x ∈ G, ∀ y ∈ G, (val x).factorization p = (val y).factorization p :=
    fun x hx y hy => le_antisymm (hle x hx y hy) (hle y hy x hx)
  -- (iii) per-layer bound
  have hlayer : ∀ t, (G.filter (fun i => tl i = t)).card ≤ n / s + 1 := by
    intro t
    set Gt := G.filter (fun i => tl i = t) with hGt
    have hinj : Set.InjOn ul Gt := by
      intro i hi j hj h
      rw [Finset.coe_filter] at hi hj
      apply hL.inj
      rw [hbval, hbval]; simp only [val, hi.2, hj.2, h]
    have hcongs : ∀ i ∈ Gt, ∀ j ∈ Gt, (s : ℤ) ∣ (ul i : ℤ) - ul j := by
      intro i hi j hj
      rw [hGt, Finset.mem_filter] at hi hj
      set M := mult k F t with hM
      set d : ℤ := (ul i : ℤ) - ul j with hd
      have hqMd : (q : ℤ) ∣ (M : ℤ) * d := by
        have h1 := (hcong i hi.1).dvd
        have h2 := (hcong j hj.1).dvd
        have := dvd_sub h2 h1
        rw [show r - b j - (r - b i) = b i - b j by ring, hbval, hbval] at this
        simp only [val, hi.2, hj.2, ← hM] at this
        push_cast at this
        rw [hd, mul_sub]; exact this
      set gt := Int.gcd (q : ℤ) (M : ℤ) with hgt
      have hgt_r : (gt : ℤ) ∣ r := by
        have e1 : (gt : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_left _ _
        have e2 : (gt : ℤ) ∣ (M : ℤ) := Int.gcd_dvd_right _ _
        have e3 : (gt : ℤ) ∣ b i := by
          rw [hbval]; simp only [val, hi.2, ← hM]; push_cast
          exact e2.mul_right _
        have e4 := e1.trans (hcong i hi.1).dvd
        have := dvd_add e4 e3; simpa using this
      have hgt_g : gt ∣ g := Int.dvd_gcd (Int.gcd_dvd_left _ _) hgt_r
      obtain ⟨h, hh⟩ := hgt_g
      have hq1 : q ∣ gt * d.natAbs := by
        have := Int.dvd_gcd (dvd_mul_right (q : ℤ) d) hqMd
        rwa [Int.gcd_mul_right] at this
      have hgt0 : 0 < gt := by
        rcases Nat.eq_zero_or_pos gt with h0 | h0
        · rw [h0, zero_mul] at hh; exact absurd hh hg0
        · exact h0
      have hq2 : gt * (s * h) ∣ gt * d.natAbs := by
        have : q = gt * (s * h) := by rw [← hsg, hh]; ring
        rw [← this]; exact hq1
      have hq3 : s ∣ d.natAbs :=
        (dvd_mul_right s h).trans (Nat.dvd_of_mul_dvd_mul_left hgt0 hq2)
      exact Int.natCast_dvd.2 hq3
    have hZ := card_le_of_pairwise_modEq (Gt.image ul) n s
      (by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨i, _, rfl⟩ := hz
        exact (mem_units.1 (hL.ul_mem i)).2.1)
      (by
        intro z hz z' hz'
        rw [Finset.mem_image] at hz hz'
        obtain ⟨i, hi, rfl⟩ := hz
        obtain ⟨j, hj, rfl⟩ := hz'
        have := (Nat.modEq_iff_dvd).2 (hcongs i hi j hj)
        exact this.symm)
    rwa [Finset.card_image_of_injOn hinj] at hZ
  -- (iv) sum over occupied layers
  set O := G.image tl with hO
  have hsum : G.card ≤ O.card * (n / s + 1) := by
    rw [Finset.card_eq_sum_card_image tl G]
    calc ∑ t ∈ O, (G.filter (fun i => tl i = t)).card ≤ ∑ _t ∈ O, (n / s + 1) :=
          Finset.sum_le_sum fun t _ => hlayer t
      _ = O.card * (n / s + 1) := by simp
  have hn16 := nU_mul_sixteen_le k
  have hk0 : 0 < k := by omega
  have hnk : (n / k) * 16 ≤ k := by
    have h1 : n / k * k ≤ n := Nat.div_mul_le_self n k
    have : n / k * 16 * k ≤ k * k := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hk0
  have hns : n / s ≤ n / k := Nat.div_le_div_left hks.le hk0
  -- (v) cases on the size of `p`
  by_cases hpk : p ≤ k
  · have hO1 : O.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      rw [hO, Finset.mem_image] at ht₁ ht₂
      obtain ⟨x, hx, rfl⟩ := ht₁
      obtain ⟨y, hy, rfl⟩ := ht₂
      have h1 := val_small_bounds (F := F) (t := tl x) (hL.ul_mem x) hp hpk
      have h2 := val_small_bounds (F := F) (t := tl y) (hL.ul_mem y) hp hpk
      have he := heq x hx y hy
      simp only [val] at he
      rw [he] at h1
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt'
      · have : 4 * (tl x + 1) * Nat.log p k ≤ 4 * tl y * Nat.log p k :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have : 4 * (tl y + 1) * Nat.log p k ≤ 4 * tl x * Nat.log p k :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have : G.card ≤ n / s + 1 := by nlinarith
    omega
  · push Not at hpk
    have hOF : O.card ≤ F := by
      have : O ⊆ range F := by
        intro t ht
        rw [hO, Finset.mem_image] at ht
        obtain ⟨x, _, rfl⟩ := ht
        exact Finset.mem_range.2 (hL.tl_lt x)
      simpa using Finset.card_le_card this
    obtain ⟨J, hJ⟩ : ∃ J, J = p / (2 * k) := ⟨_, rfl⟩
    have hOJ : O.card ≤ J + 1 := by
      by_cases hpB : p ∈ bigPrimes k F
      · have hval_eq : ∀ x ∈ G, (val x).factorization p = 2 * k * tl x / p := by
          intro x _
          simp only [val]; rw [val_big (hL.ul_mem x) hp hpk]; simp [hpB]
        have hspread : ∀ t₁ ∈ O, ∀ t₂ ∈ O, t₁ ≤ t₂ → t₂ - t₁ ≤ J := by
          intro t₁ ht₁ t₂ ht₂ h12
          rw [hO, Finset.mem_image] at ht₁ ht₂
          obtain ⟨x, hx, rfl⟩ := ht₁
          obtain ⟨y, hy, rfl⟩ := ht₂
          have he := heq x hx y hy
          rw [hval_eq x hx, hval_eq y hy] at he
          set c := 2 * k * tl x / p
          have h1 : c * p ≤ 2 * k * tl x := Nat.div_mul_le_self _ _
          have h2 : 2 * k * tl y < (2 * k * tl y / p) * p + p := Nat.lt_div_mul_add hp.pos
          rw [← he] at h2
          rw [hJ, Nat.le_div_iff_mul_le (by omega)]
          have : (tl y - tl x) * (2 * k) = 2 * k * tl y - 2 * k * tl x := by
            rw [Nat.sub_mul]; ring_nf
          omega
        rcases O.eq_empty_or_nonempty with hOe | hOne
        · rw [hOe]; simp
        · set t0 := O.min' hOne
          have hsub : O ⊆ Icc t0 (t0 + J) := by
            intro t ht
            have h0 : t0 ≤ t := O.min'_le t ht
            have := hspread t0 (O.min'_mem hOne) t ht h0
            rw [Finset.mem_Icc]; omega
          have := Finset.card_le_card hsub
          rw [Nat.card_Icc] at this; omega
      · have hp2 : 2 * k * F < p := by
          by_contra h; push Not at h
          exact hpB (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hpk, h⟩, hp⟩)
        have : F ≤ J := by rw [hJ, Nat.le_div_iff_mul_le (by omega)]; nlinarith
        omega
    have hnp : n / s ≤ n / p := Nat.div_le_div_left hps_le hp.pos
    have hJn : J * (n / p) ≤ n / (2 * k) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : J * (2 * k) ≤ p := hJ ▸ Nat.div_mul_le_self p (2 * k)
      have h2 : n / p * p ≤ n := Nat.div_mul_le_self n p
      calc J * (n / p) * (2 * k) = (J * (2 * k)) * (n / p) := by ring
        _ ≤ p * (n / p) := Nat.mul_le_mul_right _ h1
        _ = n / p * p := by ring
        _ ≤ n := h2
    have hn2k : (n / (2 * k)) * 32 ≤ k := by
      have h1 : n / (2 * k) * (2 * k) ≤ n := Nat.div_mul_le_self n (2 * k)
      have : n / (2 * k) * 32 * k ≤ k * k := by nlinarith
      exact Nat.le_of_mul_le_mul_right this hk0
    have hfin : G.card ≤ F + n / (2 * k) + n / k := by
      calc G.card ≤ O.card * (n / s + 1) := hsum
        _ = O.card * (n / s) + O.card := by ring
        _ ≤ (J + 1) * (n / s) + F := Nat.add_le_add (Nat.mul_le_mul_right _ hOJ) hOF
        _ = J * (n / s) + n / s + F := by ring
        _ ≤ J * (n / p) + n / k + F :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hnp) hns) le_rfl
        _ ≤ n / (2 * k) + n / k + F := by omega
        _ = F + n / (2 * k) + n / k := by ring
    omega

/-- **Obstruction (Section 4).** For `k ≥ 2` and `8F ≤ k`, every injective list with values in
the layered set `A` has no certified selection of size `k`, i.e. `ρ < k`. -/
theorem layered_certFails {k F : ℕ} (hk : 2 ≤ k) (hF : 8 * F ≤ k) {b : ι → ℤ}
    {tl ul : ι → ℕ} (hL : LayeredList k F b tl ul) : CertFails b k := by
  intro S hS
  obtain ⟨P, q, r, hc⟩ := hS
  by_contra hcon
  push Not at hcon
  by_cases hone : ∃ t, ∀ i ∈ S, tl i = t
  · obtain ⟨t, ht⟩ := hone
    have hadm := (show HasCertificate b S from ⟨P, q, r, hc⟩).isAdmissible
    have hinj : Set.InjOn ul S := by
      intro i hi j hj h
      apply hL.inj
      rw [hL.eq, hL.eq, ht i hi, ht j hj, h]
    have hsq := card_sq_le_of_admissible ul S hinj (nU k)
      (fun i _ => (mem_units.1 (hL.ul_mem i)).2.1)
      (by
        intro A hA B hB hAB
        apply hadm A hA B hB
        have hsumA : ∑ i ∈ A, b i = (mult k F t : ℤ) * ∑ i ∈ A, (ul i : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hL.eq, ht i (hA hi)]; push_cast; ring
        have hsumB : ∑ i ∈ B, b i = (mult k F t : ℤ) * ∑ i ∈ B, (ul i : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hL.eq, ht i (hB hi)]; push_cast; ring
        rw [hsumA, hsumB]
        exact_mod_cast congrArg (fun z : ℕ => (mult k F t : ℤ) * (z : ℤ)) hAB)
    have hn16 := nU_mul_sixteen_le k
    nlinarith
  · push Not at hone
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j0, hj0⟩ := hSne
    obtain ⟨i0, hi0, hne0⟩ := hone (tl j0)
    -- obtain i, j ∈ S with tl i < tl j
    obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S, ∃ j ∈ S, tl i < tl j := by
      rcases Nat.lt_or_gt_of_ne hne0 with h | h
      · exact ⟨i0, hi0, j0, hj0, h⟩
      · exact ⟨j0, hj0, i0, hi0, h⟩
    have hD : ∀ x y, tl x < tl y → b x ∣ b y := by
      intro x y hxy
      rw [hL.eq x, hL.eq y]
      exact Int.natCast_dvd_natCast.2 (mult_dvd_of_lt (hL.ul_mem x) (hL.ul_mem y) hxy)
    set G := P.part j with hG
    have hGp : G ∈ P.parts := P.part_mem.2 hj
    have hjG : j ∈ G := P.mem_part_self.2 hj
    have hiG : i ∈ G := by
      by_contra hiG
      have hne : P.part i ≠ G := fun h => hiG (h ▸ P.mem_part_self.2 hi)
      exact not_dvd_of_ne_parts hc (P.part_mem.2 hi) hGp hne (P.mem_part_self.2 hi) hjG
        (hD i j hij)
    have hSG : S ⊆ G := by
      intro z hz
      by_contra hzG
      have hne : P.part z ≠ G := fun h => hzG (h ▸ P.mem_part_self.2 hz)
      by_cases hzj : tl z < tl j
      · exact not_dvd_of_ne_parts hc (P.part_mem.2 hz) hGp hne (P.mem_part_self.2 hz) hjG
          (hD z j hzj)
      · push Not at hzj
        exact not_dvd_of_ne_parts hc hGp (P.part_mem.2 hz) (Ne.symm hne) hiG
          (P.mem_part_self.2 hz) (hD i z (by omega))
    have hGS : G = S := le_antisymm (P.le hGp) hSG
    have := single_group_card_lt hk hF hL G (q G) (r G) (hc.two_le G hGp) (hc.cong G hGp)
      (hc.card_lt G hGp)
    rw [hGS] at this
    omega

end Erdos789SimultaneousCongruences
