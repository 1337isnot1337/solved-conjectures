import Conjectures.DistinctSizeFractionalFamilies.Block

/-!
# The family built from many blocks (Sections 6.3 and 6.4)
-/

namespace DistinctSizeFractionalFamilies

open Finset

/-- The numerical estimate for one block. Here `B` is the base, `q = λ / t`, `d` bounds the
offsets `D_k`, and `S = m t H`. -/
theorem block_estimate {a g t H L B q d S : ℕ} (hB : B ≤ 2 * S)
    (hq1 : q * (a * (t + 1) * L) ≤ g * B) (hq2 : g * B ≤ (q + 1) * (a * (t + 1) * L))
    (hd : t * d ≤ 4 * g * S) (hS1 : t * (t + 1) * a * L ≤ S) (hS2 : t * (t * H) ≤ S) :
    a * (t * q * (H * L)) + t * H * (g * (B + d + t * H)) ≤
      t * H * (a * (t * q * L)) + H * S * (5 * g + 4 * g ^ 2 + 1) := by
  have k1 : a * (t * q * L) ≤ g * B :=
    le_trans (by nlinarith [Nat.zero_le (a * q * L)]) hq1
  have k2 : g * B ≤ g * (2 * S) := Nat.mul_le_mul_left g hB
  -- `t (g B - a λ L) ≤ g B + t (t + 1) a L`
  have k3 : t * (g * B) ≤ t * (a * (t * q * L)) + g * B + t * (t + 1) * a * L := by
    nlinarith [Nat.mul_le_mul_left t hq2]
  have k4 := Nat.mul_le_mul_left H k3
  have k5 := Nat.mul_le_mul_left H (k1.trans k2)
  have k6 := Nat.mul_le_mul_left H k2
  have k7 := Nat.mul_le_mul_left H hS1
  have k8 := Nat.mul_le_mul_left (H * g) hd
  have k9 := Nat.mul_le_mul_left (H * g) hS2
  nlinarith

section
variable {t : ℕ} (T : Tower t) (a g m : ℕ)

/-- The base `B` of block number `b`. -/
def base (b : ℕ) : ℕ := (m + b) * (t * Fintype.card T.V)

/-- The multiplicity `λ_B` of block number `b`. -/
def lamOf (b : ℕ) : ℕ := t * (g * base T m b / (a * (t + 1) * T.L))

/-- The sizes in all blocks. -/
noncomputable def allSize (v : Fin m × Fin t × T.V) : ℕ :=
  T.nodeSize (base T m v.1) (lamOf T a g m v.1) v.2.1 v.2.2

/-- The incidences in all blocks. -/
def allInc (y : Fin m × T.Atom) (v : Fin m × Fin t × T.V) : Prop := y.1 = v.1 ∧ T.Inc y.2 v.2

/-- The numbers of units in all blocks. -/
noncomputable def allNum (y : Fin m × T.Atom) : ℕ :=
  T.num (base T m y.1) (lamOf T a g m y.1) y.2

variable {T a g m}

theorem mult_all (b : Fin m) (S : Finset (Fin t × T.V)) (hS : S.Nonempty)
    (S' : Finset (Fin m × Fin t × T.V)) (hS' : ∀ v, v ∈ S' ↔ v.1 = b ∧ v.2 ∈ S) :
    mult (allNum T a g m) (allInc T m) S' =
      mult (T.num (base T m b) (lamOf T a g m b)) T.Inc S := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  rw [mult, mult, sum_filter, sum_filter, Fintype.sum_prod_type, sum_eq_single b]
  · refine sum_congr rfl fun y _ => ?_
    have e : (∀ v ∈ S', allInc T m (b, y) v) ↔ ∀ v ∈ S, T.Inc y v := by
      constructor
      · intro h v hv; exact (h (b, v) ((hS' _).2 ⟨rfl, hv⟩)).2
      · intro h v hv
        obtain ⟨h1, h2⟩ := (hS' _).1 hv
        exact ⟨h1.symm, h _ h2⟩
    simp only [e]
    rfl
  · intro b' _ hb'
    refine sum_eq_zero fun y _ => ite_eq_right fun h => hb' ?_
    exact (h (b, v₀) ((hS' _).2 ⟨rfl, hv₀⟩)).1
  · intro h; exact absurd (mem_univ _) h

theorem lamOf_mono {b b' : ℕ} (h : b ≤ b') : lamOf T a g m b ≤ lamOf T a g m b' :=
  Nat.mul_le_mul_left t (Nat.div_le_div_right (Nat.mul_le_mul_left g
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left h m))))

/-- The sizes of all sets are distinct. -/
theorem allSize_injective : Function.Injective (allSize T a g m) := by
  have hdvd : ∀ (b : Fin m) (k : ℕ),
      t ∣ base T m b + dd T.G (t * Fintype.card T.V) (lamOf T a g m b) k := fun b k =>
    dvd_add ((dvd_mul_right t _).mul_left _) (dvd_dd (dvd_mul_right t _) (dvd_mul_right t _) k)
  have hlt : ∀ (b b' : Fin m) (k : Fin t) (c c' : T.V), b < b' →
      allSize T a g m (b, k, c) < allSize T a g m (b', k, c') := by
    intro b b' k c c' hb
    have h1 := Tower.level_offset_lt k.2 c
    have h2 := dd_mono (G := T.G) (h := t * Fintype.card T.V)
      (lamOf_mono (T := T) (a := a) (g := g) (m := m) (show b.val ≤ b'.val from hb.le)) k
    have h3 : base T m b + t * Fintype.card T.V ≤ base T m b' := by
      have : (m + b.val + 1) * (t * Fintype.card T.V) ≤ base T m b' :=
        Nat.mul_le_mul_right _ (by have : b.val < b'.val := hb; omega)
      unfold base at this ⊢
      linarith
    simp only [allSize, Tower.nodeSize]
    omega
  rintro ⟨b, k, c⟩ ⟨b', k', c'⟩ h
  have hk : k = k' := by
    have h' := congrArg (· % t) h
    obtain ⟨u, hu⟩ := hdvd b k
    obtain ⟨u', hu'⟩ := hdvd b' k'
    simp only [allSize, Tower.nodeSize, hu, hu'] at h'
    have e : ∀ x y z : ℕ, (t * x + (y + t * z)) % t = y % t := by
      intro x y z
      rw [show t * x + (y + t * z) = y + t * (x + z) by ring, Nat.add_mul_mod_self_left]
    rw [e, e, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h'
    exact Fin.ext h'
  subst hk
  rcases lt_trichotomy b b' with hb | hb | hb
  · exact absurd h (hlt b b' k c c' hb).ne
  · subst hb
    simp only [allSize, Tower.nodeSize] at h
    have h1 : t * (Fintype.equivFin T.V c).val = t * (Fintype.equivFin T.V c').val := by omega
    have h2 := Nat.eq_of_mul_eq_mul_left k.pos h1
    rw [(Fintype.equivFin T.V).injective (Fin.ext h2)]
  · exact absurd h (hlt b' b k c' c hb).ne'

/-- Two nodes of a common unit, ordered by size, lie in one block and are ordered by level. -/
theorem level_lt {p q : Fin m × Fin t × T.V} (hs : allSize T a g m p < allSize T a g m q)
    {y : Fin m × T.Atom} (hp : allInc T m y p) (hq : allInc T m y q) :
    p.1 = q.1 ∧ p.2.1 < q.2.1 := by
  obtain ⟨b, j, c⟩ := p
  obtain ⟨b', k, c'⟩ := q
  have hb : b = b' := hp.1.symm.trans hq.1
  subst hb
  refine ⟨rfl, ?_⟩
  obtain ⟨x, hx⟩ := Tower.exists_path y.2 ⟨_, hp.2⟩
  have h1 := hx _ hp.2
  have h2 := hx _ hq.2
  rcases lt_trichotomy j k with h | h | h
  · exact h
  · subst h
    have : c = c' := h1.symm.trans h2
    subst this
    exact absurd hs (lt_irrefl _)
  · exact absurd hs (Tower.nodeSize_lt h j.2 c' c).le.not_gt

/-- **Section 6.4.** A tower with the growth of Lemma 5 gives, for all large `m`, a family of
`S = m t H` sets of distinct sizes on at most `K S² / t` points. It is closed for every `r`. -/
theorem tower_family (ha : 0 < a) (hg : 0 < g) (ht : 2 ≤ t) {R : ℕ}
    (hR : R = 3 * t * (t + 1).factorial) (hL : 1 ≤ T.L) (hG1 : ∀ i, 1 ≤ i → i < t → 1 ≤ T.G i)
    (hG : ∀ i, 1 ≤ i → i + 1 < t → R * T.G i ≤ T.G (i + 1)) (hGL : R * T.G (t - 1) ≤ T.L)
    (hm : a * (2 * R * Fintype.card T.V + 1) * (t + 1) * T.L ≤ m) (hH : 1 ≤ Fintype.card T.V) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (F : Finset (Finset Ω)),
      F.card = m * (t * Fintype.card T.V) ∧ DistinctSizes F ∧
      (∀ r, IsClosedIntersecting ((a : ℚ) / ((a + g : ℕ) : ℚ)) r F) ∧
      t * Fintype.card Ω ≤ (5 * g + 4 * g ^ 2 + 1 + a * (2 + 4 * g)) *
        (m * (t * Fintype.card T.V)) ^ 2 := by
  classical
  set H := Fintype.card T.V with hHdef
  set S := m * (t * H) with hS
  have ht0 : 0 < t := by omega
  have hRpos : 0 < R := by rw [hR]; positivity
  have hfac : 3 * t.factorial ≤ R := by
    rw [hR]
    calc 3 * t.factorial ≤ 3 * (t + 1).factorial :=
          Nat.mul_le_mul_left 3 (Nat.factorial_le (Nat.le_succ t))
      _ ≤ 3 * t * (t + 1).factorial := Nat.mul_le_mul_right _ (by omega)
  have htR : t ≤ R := by
    rw [hR]
    have : 1 ≤ (t + 1).factorial := Nat.factorial_pos _
    nlinarith
  set c := a * (t + 1) * T.L with hc
  have hcpos : 0 < c := by positivity
  have hm1 : (2 * R * H + 1) * c ≤ m := by rw [hc]; refine le_trans (le_of_eq ?_) hm; ring
  have hcm : c ≤ m := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hm1
  have htc : t ≤ c := by
    rw [hc]
    calc t ≤ 1 * (t + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) hL
  have hth : 1 ≤ t * H := Nat.mul_pos ht0 hH
  have hmS : m ≤ S := Nat.le_mul_of_pos_right _ hth
  have hbase : ∀ b : Fin m, m ≤ base T m b ∧ base T m b + t * H ≤ 2 * S := by
    intro b
    refine ⟨?_, ?_⟩
    · exact (Nat.le_add_right m b).trans (Nat.le_mul_of_pos_right _ hth)
    · have : (m + b.val + 1) * (t * H) ≤ (2 * m) * (t * H) :=
        Nat.mul_le_mul_right _ (by have := b.2; omega)
      calc base T m b + t * H = (m + b.val + 1) * (t * H) := by unfold base; ring
        _ ≤ _ := this
        _ = 2 * S := by rw [hS]; ring
  set q : ℕ → ℕ := fun b => g * base T m b / c with hq
  have hlamq : ∀ b, lamOf T a g m b = t * q b := fun b => rfl
  have hq1 : ∀ b, q b * c ≤ g * base T m b := fun b => Nat.div_mul_le_self _ _
  have hq2 : ∀ b, g * base T m b ≤ (q b + 1) * c := fun b => by
    rw [mul_comm (q b + 1)]; exact (Nat.lt_mul_div_succ _ hcpos).le
  have hlam : ∀ b : Fin m, 2 * (t * H) * R ≤ lamOf T a g m b := by
    intro b
    have h1 : 2 * R * H ≤ q b := by
      refine (Nat.le_div_iff_mul_le hcpos).2 ?_
      calc 2 * R * H * c ≤ (2 * R * H + 1) * c := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ m := hm1
        _ ≤ base T m b := (hbase b).1
        _ ≤ g * base T m b := Nat.le_mul_of_pos_left _ hg
    calc 2 * (t * H) * R = t * (2 * R * H) := by ring
      _ ≤ _ := Nat.mul_le_mul_left t h1
  have hlamL : ∀ b : Fin m, a * (lamOf T a g m b * T.L) ≤ g * base T m b := by
    intro b
    refine le_trans ?_ (hq1 b)
    rw [hlamq, hc]
    nlinarith [Nat.zero_le (a * q b * T.L)]
  set d : Fin m → ℕ := fun b => dd T.G (t * H) (lamOf T a g m b) (t - 1) with hd
  have hd1 : ∀ b, t * d b ≤ 4 * g * S := by
    intro b
    have h1 : d b ≤ 2 * (lamOf T a g m b * T.G (t - 1)) :=
      dd_le hRpos hfac (hlam b) hG1 hG (t - 1) (by omega)
    calc t * d b ≤ R * d b := Nat.mul_le_mul_right _ htR
      _ ≤ R * (2 * (lamOf T a g m b * T.G (t - 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 * lamOf T a g m b * (R * T.G (t - 1)) := by ring
      _ ≤ 2 * lamOf T a g m b * T.L := Nat.mul_le_mul_left _ hGL
      _ ≤ 2 * (a * (lamOf T a g m b * T.L)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ ha)
      _ ≤ 2 * (g * (2 * S)) := Nat.mul_le_mul_left 2 ((hlamL b).trans
          (Nat.mul_le_mul_left g (by have := (hbase b).2; omega)))
      _ = 4 * g * S := by ring
  have hsize : ∀ v : Fin m × Fin t × T.V,
      allSize T a g m v ≤ base T m v.1 + d v.1 + t * H := by
    rintro ⟨b, l, x⟩
    have h1 : l.val + t * (Fintype.equivFin T.V x).val < t * H := Tower.level_offset_lt l.2 x
    have h2 : dd T.G (t * H) (lamOf T a g m b) l ≤ d b := by
      rcases eq_or_lt_of_le (show l.val ≤ t - 1 by omega) with e | e
      · rw [e]
      · have := dd_add_le (G := T.G) (h := t * H) (lam := lamOf T a g m b) e
        simp only [hd]; omega
    change base T m b + dd T.G (t * H) (lamOf T a g m b) l +
      (l.val + t * (Fintype.equivFin T.V x).val) ≤ base T m b + d b + t * H
    omega
  have hsizeM : ∀ v, allSize T a g m v ≤ (2 + 4 * g) * S := by
    intro v
    have h1 := hsize v
    have h2 := (hbase v.1).2
    have h3 : d v.1 ≤ 4 * g * S := (Nat.le_mul_of_pos_left _ ht0).trans (hd1 v.1)
    calc _ ≤ 2 * S + 4 * g * S := by omega
      _ = _ := by ring
  have hbaseSize : ∀ v : Fin m × Fin t × T.V, base T m v.1 ≤ allSize T a g m v := by
    intro v
    simp only [allSize, Tower.nodeSize]
    omega
  have hone : ∀ v : Fin m × Fin t × T.V, mult (allNum T a g m) (allInc T m) {v} =
      mult (T.num (base T m v.1) (lamOf T a g m v.1)) T.Inc {v.2} := fun v =>
    mult_all v.1 {v.2} ⟨_, mem_singleton_self _⟩ {v} fun w => by
      rw [mem_singleton, mem_singleton, Prod.ext_iff]
  obtain ⟨Ω, i1, i2, A, hA1, hA2, hA3⟩ := realize a g (allSize T a g m) (allNum T a g m)
    (allInc T m) ((2 + 4 * g) * S) hsizeM allSize_injective (by
      -- pairs
      rintro p r hpr ⟨y, hy1, hy2⟩
      obtain ⟨e1, e2⟩ := level_lt hpr hy1 hy2
      obtain ⟨b, j, u⟩ := p
      obtain ⟨b', k, w⟩ := r
      simp only at e1 e2
      subst e1
      rw [mult_all b {(j, u), (k, w)} ⟨_, mem_insert_self _ _⟩ {(b, j, u), (b, k, w)} (by
        rintro ⟨b₁, v⟩
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        tauto)]
      obtain ⟨x, hx⟩ := Tower.exists_path y.2 ⟨_, hy1.2⟩
      exact Tower.mult_pair hG1 e2 ⟨x, hx _ hy1.2, hx _ hy2.2⟩) (by
      -- triples
      rintro p r w hpr hrw ⟨y, hy1, hy2, hy3⟩ z hz1 hz2
      obtain ⟨e1, e2⟩ := level_lt hpr hy1 hy2
      obtain ⟨e3, e4⟩ := level_lt hrw hy2 hy3
      exact ⟨hz2.1.trans e3,
        Tower.inc_of_inc e2 e4 ⟨y.2, hy1.2, hy2.2, hy3.2⟩ z.2 hz1.2 hz2.2⟩) (by
      -- room for the units
      intro v
      rw [hone]
      have h1 := (Tower.mult_single (B := base T m v.1) hR (hlam v.1) hG1 hG v.2).2
      have h2 := hq1 v.1
      have h3 : t * (a * mult (T.num (base T m v.1) (lamOf T a g m v.1)) T.Inc {v.2}) ≤
          t * (g * base T m v.1) := by
        calc _ = a * (t * mult (T.num (base T m v.1) (lamOf T a g m v.1)) T.Inc {v.2}) := by ring
          _ ≤ a * ((t + 1) * (lamOf T a g m v.1 * T.L)) := Nat.mul_le_mul_left a h1
          _ = t * (q v.1 * c) := by rw [hlamq, hc]; ring
          _ ≤ _ := Nat.mul_le_mul_left t h2
      exact (Nat.le_of_mul_le_mul_left h3 ht0).trans (Nat.mul_le_mul_left g (hbaseSize v)))
  obtain ⟨hF1, hF2, hF3⟩ := family_of_index a (a + g) (by omega) (allSize T a g m)
    allSize_injective A hA1 hA3
  refine ⟨Ω, i1, i2, univ.image A, ?_, hF2, hF3, ?_⟩
  · rw [hF1, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- the number of points
  set K₁ := 5 * g + 4 * g ^ 2 + 1 with hK₁
  have hblock : ∀ b : Fin m, a * ∑ y, allNum T a g m (b, y) + ∑ v, g * allSize T a g m (b, v) ≤
      ∑ v, a * mult (allNum T a g m) (allInc T m) {(b, v)} + H * S * K₁ := by
    intro b
    have h1 := Tower.sum_num_le (T := T) (base T m b) (lamOf T a g m b) ht0
    have h2 : ∑ v, g * allSize T a g m (b, v) ≤
        t * H * (g * (base T m b + d b + t * H)) := by
      refine (sum_le_card_nsmul univ _ _ fun v _ =>
        (Nat.mul_le_mul_left g (hsize (b, v)) :
          _ ≤ g * (base T m b + d b + t * H))).trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have h3 := block_estimate (a := a) (g := g) (t := t) (H := H) (L := T.L)
      (B := base T m b) (q := q b) (d := d b) (S := S)
      (by have := (hbase b).2; omega) (hq1 b) (hq2 b) (hd1 b)
      (by
        calc t * (t + 1) * a * T.L = c * t := by rw [hc]; ring
          _ ≤ m * (t * H) := Nat.mul_le_mul hcm (Nat.le_mul_of_pos_right _ hH))
      (Nat.mul_le_mul_right _ (htc.trans hcm))
    have h4 : ∑ v, a * mult (allNum T a g m) (allInc T m) {(b, v)} =
        a * ∑ v, mult (T.num (base T m b) (lamOf T a g m b)) T.Inc {v} := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [hone]
    have h5 : ∑ y, allNum T a g m (b, y) =
        ∑ y, T.num (base T m b) (lamOf T a g m b) y := rfl
    rw [h4, h5]
    have h6 := Nat.mul_le_mul_left a h1
    rw [mul_add, mul_add, hlamq] at h6
    rw [hlamq]
    have h7 : a * (t * H * (t * q b * T.L)) = t * H * (a * (t * q b * T.L)) := by ring
    rw [← hHdef, h7] at h6
    rw [← hK₁] at h3
    omega
  have hsum := sum_le_sum fun (b : Fin m) (_ : b ∈ univ) => hblock b
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← Fintype.sum_prod_type,
    ← Fintype.sum_prod_type (fun v => g * allSize T a g m v),
    ← Fintype.sum_prod_type (fun v => a * mult (allNum T a g m) (allInc T m) {v}),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have htot : Fintype.card Ω ≤ a * ((2 + 4 * g) * S) + m * (H * S * K₁) := by omega
  have htS : t ≤ S := (htc.trans hcm).trans hmS
  calc t * Fintype.card Ω ≤ t * (a * ((2 + 4 * g) * S) + m * (H * S * K₁)) :=
        Nat.mul_le_mul_left t htot
    _ = a * (2 + 4 * g) * (t * S) + K₁ * (m * (t * H) * S) := by ring
    _ ≤ a * (2 + 4 * g) * (S * S) + K₁ * (S * S) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S htS)) le_rfl
    _ = _ := by ring

end

end DistinctSizeFractionalFamilies
