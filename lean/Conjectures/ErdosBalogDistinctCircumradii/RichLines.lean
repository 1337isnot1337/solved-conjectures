import Conjectures.ErdosBalogDistinctCircumradii.Segments
import Conjectures.ErdosBalogDistinctCircumradii.Consecutive

/-!
# Lines with many points

An incidence bound of Szemerédi–Trotter strength for nonvertical lines. At most
`4096 v ^ 2 / k ^ 3 + 16 v / k` nonvertical lines contain at least `k` of `v` points.
A nonvertical line `y = m x + b` is the pair `(m, b)`.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

open Classical in
/-- The points of `P` on the line `y = l.1 * x + l.2`. -/
def onLine (P : Finset (ℝ × ℝ)) (l : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  P.filter fun z => z.2 = l.1 * z.1 + l.2

theorem mem_onLine {P : Finset (ℝ × ℝ)} {l z : ℝ × ℝ} :
    z ∈ onLine P l ↔ z ∈ P ∧ z.2 = l.1 * z.1 + l.2 := by
  classical
  simp [onLine]

/-- The segment of the line `l` over a pair of abscissas. -/
def segOf (l p : ℝ × ℝ) : Seg := ⟨l.1, l.2, p.1, p.2⟩

open Classical in
/-- The segments joining consecutive points of `P` on the lines of `L`. -/
def lineSegs (P L : Finset (ℝ × ℝ)) : Finset Seg :=
  L.biUnion fun l => (consec ((onLine P l).image Prod.fst)).image (segOf l)

theorem mem_lineSegs {P L : Finset (ℝ × ℝ)} {e : Seg} (he : e ∈ lineSegs P L) :
    (e.m, e.b) ∈ L ∧ (e.l, e.r) ∈ consec ((onLine P (e.m, e.b)).image Prod.fst) := by
  classical
  obtain ⟨l, hl, h⟩ := mem_biUnion.mp he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp h
  exact ⟨hl, hp⟩

theorem mem_abscissas {P : Finset (ℝ × ℝ)} {l : ℝ × ℝ} {x : ℝ} :
    x ∈ (onLine P l).image Prod.fst ↔ (x, l.1 * x + l.2) ∈ P := by
  classical
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    obtain ⟨h1, h2⟩ := mem_onLine.mp hz
    rwa [← h2]
  · intro h
    exact mem_image.mpr ⟨_, mem_onLine.mpr ⟨h, rfl⟩, rfl⟩

theorem card_abscissas (P : Finset (ℝ × ℝ)) (l : ℝ × ℝ) :
    ((onLine P l).image Prod.fst).card = (onLine P l).card := by
  classical
  apply card_image_of_injOn
  intro z hz w hw h
  have h1 := (mem_onLine.mp hz).2
  have h2 := (mem_onLine.mp hw).2
  exact Prod.ext h (by rw [h1, h2, h])

theorem lineSegs_drawing (P L : Finset (ℝ × ℝ)) : Drawing P (lineSegs P L) := by
  classical
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he z hz h1 h2 h3 => ?_⟩
  · exact (mem_consec.mp (mem_lineSegs he).2).2.2.1
  · exact mem_abscissas.mp (mem_consec.mp (mem_lineSegs he).2).1
  · exact mem_abscissas.mp (mem_consec.mp (mem_lineSegs he).2).2.1
  · have hz' : z.1 ∈ (onLine P (e.m, e.b)).image Prod.fst :=
      mem_image.mpr ⟨z, mem_onLine.mpr ⟨hz, h3⟩, rfl⟩
    exact absurd ((mem_consec.mp (mem_lineSegs he).2).2.2.2 z.1 hz' h1) (not_le.mpr h2)

theorem lineSegs_unique {P L : Finset (ℝ × ℝ)} {e f : Seg} (he : e ∈ lineSegs P L)
    (hf : f ∈ lineSegs P L) (hm : e.m = f.m) (hb : e.b = f.b) {x : ℝ} (h1 : e.l < x) (h2 : x < e.r)
    (h3 : f.l < x) (h4 : x < f.r) : e = f := by
  have e1 := (mem_lineSegs he).2
  have f1 := (mem_lineSegs hf).2
  rw [← hm, ← hb] at f1
  have := consec_unique e1 f1 h1 h2.le h3 h4.le
  exact Seg.ext hm hb (congrArg Prod.fst this) (congrArg Prod.snd this)

theorem line_eq_of_two {e f : Seg} {x y : ℝ} (hxy : x ≠ y) (hx : e.val x = f.val x)
    (hy : e.val y = f.val y) : e.m = f.m ∧ e.b = f.b := by
  unfold Seg.val at hx hy
  have h : (e.m - f.m) * (x - y) = 0 := by linear_combination hx - hy
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hxy))
  exact ⟨hm, by rw [hm] at hx; linarith⟩

theorem card_lineSegs {P L : Finset (ℝ × ℝ)} {k : ℕ} (hk : ∀ l ∈ L, k ≤ (onLine P l).card) :
    (k - 1) * L.card ≤ (lineSegs P L).card := by
  classical
  unfold lineSegs
  rw [card_biUnion, mul_comm, ← smul_eq_mul]
  · refine card_nsmul_le_sum _ _ _ fun l hl => ?_
    rw [card_image_of_injective _ (fun p q h => Prod.ext (congrArg Seg.l h) (congrArg Seg.r h))]
    have h1 := card_le_consec ((onLine P l).image Prod.fst)
    rw [card_abscissas] at h1
    have := hk l hl
    omega
  · intro l _ l' _ hne
    refine disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨p, -, rfl⟩ := mem_image.mp he
    obtain ⟨q, -, h⟩ := mem_image.mp he'
    exact hne (Prod.ext (congrArg Seg.m h).symm (congrArg Seg.b h).symm)

theorem card_crossings_lineSegs (P L : Finset (ℝ × ℝ)) :
    (crossings (lineSegs P L)).card ≤ L.card ^ 2 := by
  classical
  rw [pow_two, ← card_product]
  refine card_le_card_of_injOn (fun x => ((x.1.m, x.1.b), (x.2.m, x.2.b))) ?_ ?_
  · intro x hx
    obtain ⟨h, -⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp h
    exact mem_product.mpr ⟨(mem_lineSegs h1).1, (mem_lineSegs h2).1⟩
  · intro x hx y hy hxy
    obtain ⟨h, hne, u, hu⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp h
    obtain ⟨h', hne', w, hw⟩ := mem_filter.mp hy
    obtain ⟨h1', h2'⟩ := mem_product.mp h'
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hxy
    have huw : u = w := by
      by_contra hc
      have : x.1.val w = x.2.val w := by
        have := hw.2.2.2.2
        unfold Seg.val at this ⊢
        rw [a1, a2, a3, a4]; exact this
      obtain ⟨g1, g2⟩ := line_eq_of_two hc hu.2.2.2.2 this
      exact hne (lineSegs_unique h1 h2 g1 g2 hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1)
    subst huw
    exact Prod.ext (lineSegs_unique h1 h1' a1 a2 hu.1 hu.2.1 hw.1 hw.2.1)
      (lineSegs_unique h2 h2' a3 a4 hu.2.2.1 hu.2.2.2.1 hw.2.2.1 hw.2.2.2.1)

/-- The cubic incidence estimate with a free sampling density. -/
theorem rich_lines_sampling {P L : Finset (ℝ × ℝ)} {k : ℕ}
    (hk : ∀ l ∈ L, k ≤ (onLine P l).card) (c : ℕ) (hc : 0 < c) :
    c ^ 2 * ((k - 1) * L.card) ≤ 4 * c ^ 3 * P.card + L.card ^ 2 := by
  classical
  set F := lineSegs P L with hF
  have hD := lineSegs_drawing P L
  rw [← hF] at hD
  let T : Seg → Finset P := fun e => univ.filter fun v => v.1 = e.left ∨ v.1 = e.right
  have hTmem : ∀ e (S : Finset P), T e ⊆ S → ∀ v : P, (v.1 = e.left ∨ v.1 = e.right) → v ∈ S :=
    fun e S h v hv => h (by simp [T, hv])
  have hTc : ∀ e ∈ F, (T e).card = 2 := by
    intro e he
    have : T e = {⟨e.left, hD.left_mem e he⟩, ⟨e.right, hD.right_mem e he⟩} := by
      ext v; simp [T, Subtype.ext_iff]
    rw [this, card_pair]
    intro h
    exact (hD.lt e he).ne (congrArg (fun z : P => z.1.1) h)
  have hU : ∀ x ∈ crossings F, (T x.1 ∪ T x.2).card = 4 := by
    intro x hx
    obtain ⟨h, hne, u, hu1, hu2, hu3, hu4, hu5⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp h
    rw [card_union_of_disjoint, hTc _ h1, hTc _ h2]
    rw [disjoint_left]
    intro v hv hv'
    simp only [T, mem_filter, mem_univ, true_and] at hv hv'
    have key : ∀ y, y ≠ u → x.1.val y = x.2.val y → False := by
      intro y hy hv
      obtain ⟨g1, g2⟩ := line_eq_of_two hy hv hu5
      exact hne (lineSegs_unique h1 h2 g1 g2 hu1 hu2 hu3 hu4)
    have hv1 : v.1.1 ≠ u ∧ v.1.2 = x.1.val v.1.1 := by
      rcases hv with hv | hv <;> rw [hv]
      · exact ⟨hu1.ne, rfl⟩
      · exact ⟨hu2.ne', rfl⟩
    have hv2 : v.1.2 = x.2.val v.1.1 := by
      rcases hv' with hv | hv <;> rw [hv] <;> rfl
    exact key _ hv1.1 (hv1.2.symm.trans hv2)
  have h := sampling F (crossings F) T (fun x => T x.1 ∪ T x.2) hTc hU ?_ c hc
  · rw [Fintype.card_coe] at h
    calc c ^ 2 * ((k - 1) * L.card) ≤ c ^ 2 * F.card := Nat.mul_le_mul_left _ (card_lineSegs hk)
      _ ≤ _ := h
      _ ≤ _ := Nat.add_le_add_left (card_crossings_lineSegs P L) _
  · intro S
    have hd : Drawing (S.image Subtype.val) (F.filter fun e => T e ⊆ S) := by
      refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he z hz h1 h2 => ?_⟩
      all_goals obtain ⟨he, hT⟩ := mem_filter.mp he
      · exact hD.lt e he
      · exact mem_image.mpr ⟨⟨_, hD.left_mem e he⟩, hTmem e S hT _ (Or.inl rfl), rfl⟩
      · exact mem_image.mpr ⟨⟨_, hD.right_mem e he⟩, hTmem e S hT _ (Or.inr rfl), rfl⟩
      · obtain ⟨w, -, rfl⟩ := mem_image.mp hz
        exact hD.avoid e he w.1 w.2 h1 h2
    have h1 := drawing_card hd
    rw [card_image_of_injective _ Subtype.val_injective] at h1
    refine h1.trans (Nat.add_le_add_left (card_le_card ?_) _)
    intro x hx
    obtain ⟨h, hc⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp h
    obtain ⟨h1, h1'⟩ := mem_filter.mp h1
    obtain ⟨h2, h2'⟩ := mem_filter.mp h2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, hc⟩, union_subset h1' h2'⟩

/-- At most `4096 v ^ 2 / k ^ 3 + 16 v / k` nonvertical lines contain `k ≥ 2` of `v` points. -/
theorem rich_lines_card {P L : Finset (ℝ × ℝ)} {k : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ l ∈ L, k ≤ (onLine P l).card) :
    (L.card : ℝ) ≤ 4096 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + 16 * P.card / k := by
  set N : ℝ := (L.card : ℝ) with hN
  set v : ℝ := (P.card : ℝ) with hv
  set κ : ℝ := (k : ℝ) with hκ
  have hκ2 : 2 ≤ κ := by rw [hκ]; exact_mod_cast hk2
  have hκ0 : 0 < κ := by linarith
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have main : ∀ c : ℕ, 0 < c → (c : ℝ) ^ 2 * (κ * N / 2) ≤ 4 * (c : ℝ) ^ 3 * v + N ^ 2 := by
    intro c hc
    have h := rich_lines_sampling hk c hc
    have h' : (c : ℝ) ^ 2 * (((k - 1 : ℕ) : ℝ) * N) ≤ 4 * (c : ℝ) ^ 3 * v + N ^ 2 := by
      rw [hN, hv]; exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h'
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h'
    nlinarith
  have hA : 0 ≤ 4096 * v ^ 2 / κ ^ 3 := by positivity
  have hB : 0 ≤ 16 * v / κ := by positivity
  rcases le_or_gt (4 * N) κ with h1 | h1
  · have := main 1 one_pos
    norm_num at this
    have : N * κ ≤ 16 * v := by nlinarith
    have := (le_div_iff₀ hκ0).mpr this
    linarith
  · have hNpos : 0 < N := by linarith
    set s := √(4 * N / κ) with hs
    have hs1 : 1 ≤ s := by
      rw [hs]; apply Real.one_le_sqrt.mpr; rw [le_div_iff₀ hκ0]; linarith
    have hs2 : s ^ 2 = 4 * N / κ := Real.sq_sqrt (by positivity)
    have hs2' : s ^ 2 * κ = 4 * N := by rw [hs2]; field_simp
    set c := ⌈s⌉₊ with hc
    have hc0 : 0 < c := Nat.ceil_pos.mpr (by linarith)
    have c1 : s ≤ c := Nat.le_ceil s
    have c2 : (c : ℝ) ≤ 2 * s := by
      have := Nat.ceil_lt_add_one (show 0 ≤ s by linarith)
      linarith
    have h2 := main c hc0
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
    have h3 : N ^ 2 ≤ (c : ℝ) ^ 2 * (κ * N / 4) := by
      have : 4 * N ≤ (c : ℝ) ^ 2 * κ := by
        rw [← hs2']; gcongr
      nlinarith
    have h4 : (c : ℝ) ^ 2 * (κ * N / 4) ≤ (c : ℝ) ^ 2 * (4 * c * v) := by nlinarith
    have h5 : κ * N / 4 ≤ 4 * c * v := le_of_mul_le_mul_left h4 (by positivity)
    have h6 : κ * N ≤ 32 * s * v := by nlinarith
    have h7 : (κ * N) ^ 2 ≤ (32 * s * v) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    have h8 : N * κ ^ 3 ≤ 4096 * v ^ 2 := by
      have : (32 * s * v) ^ 2 * κ = 4096 * N * v ^ 2 := by
        linear_combination (1024 * v ^ 2) * hs2'
      have h9 : N * (N * κ ^ 3) ≤ N * (4096 * v ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h9 hNpos
    have := (le_div_iff₀ (by positivity : 0 < κ ^ 3)).mpr h8
    linarith

end

end ErdosBalogDistinctCircumradii
