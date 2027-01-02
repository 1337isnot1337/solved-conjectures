import Conjectures.AckelsbergRichterStability.FinStep
import Conjectures.AckelsbergRichterStability.Limits

/-!
# The cyclic input

`cyclic_input` is the sequential inverse theorem of Section 1 of the written proof, along an
arbitrary ultrafilter.  It is deduced from Griesmer's theorem by a finite descent through
subgroups of bounded index.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology

local notation "𝕋" => UnitAddCircle

variable {ι : Type*}

/-- The hypotheses of the cyclic input: subsets `X`, `Y` of `[0, Q)` of densities tending to `a`
and `b`, with a cyclic sum of density at most `a + b + o(1)`, such that `Y` meets every class of
bounded modulus dividing `Q`. -/
structure CycIn (W : Filter ι) (Q : ι → ℕ) (X Y : ι → Finset ℕ) (a b : ℝ) : Prop where
  top : Tendsto Q W atTop
  subX : ∀ᶠ w in W, X w ⊆ range (Q w)
  subY : ∀ᶠ w in W, Y w ⊆ range (Q w)
  limX : Tendsto (fun w => (#(X w) : ℝ) / Q w) W (𝓝 a)
  limY : Tendsto (fun w => (#(Y w) : ℝ) / Q w) W (𝓝 b)
  sum : ∀ ε > 0, ∀ᶠ w in W, (#(cyc (Q w) (X w) (Y w)) : ℝ) ≤ (a + b + ε) * Q w
  meets : ∀ q > 0, ∀ᶠ w in W, q ∣ Q w → ∀ r < q, ∃ y ∈ Y w, y % q = r

/-- The conclusion of the cyclic input. With `u = h a` and `v = h b - h + 1`: the set `X` lies in
`x` modulo `h`, the set `Y` misses few points outside `y` modulo `h`, and if `v > 0` then `X` and
the remaining part of `Y` lie in parallel arcs of lengths tending to `u` and `v`. -/
structure CycOut (W : Filter ι) (Q : ι → ℕ) (X Y : ι → Finset ℕ) (a b : ℝ) (h x y : ℕ) :
    Prop where
  hx : x < h
  hy : y < h
  dvd : ∀ᶠ w in W, h ∣ Q w
  classX : ∀ᶠ w in W, ∀ t ∈ X w, t % h = x
  miss : Tendsto (fun w => (#((range (Q w)).filter fun t => t % h ≠ y ∧ t ∉ Y w) : ℝ) / Q w) W (𝓝 0)
  nonneg : 0 ≤ h * b - h + 1
  arcs : 0 < h * b - h + 1 → ∃ (θ : ι → 𝕋) (c e : 𝕋), (∀ᶠ w in W, Q w • θ w = 0) ∧
    (∀ k > 0, ∀ᶠ w in W, (k * h) • θ w ≠ 0) ∧ ∀ η > 0, ∀ᶠ w in W,
      (∀ t ∈ X w, ‖t • θ w - c‖ ≤ h * a / 2 + η) ∧
      ∀ t ∈ Y w, t % h = y → ‖t • θ w - e‖ ≤ (h * b - h + 1) / 2 + η

/-- The section of `S ⊆ [0, Q)` in the class of `x` modulo `h`, rescaled to `[0, Q / h)`. -/
def sect (Q h x : ℕ) (S : Finset ℕ) : Finset ℕ := (range (Q / h)).filter fun j => x + h * j ∈ S

theorem mem_sect {Q h x j : ℕ} {S : Finset ℕ} : j ∈ sect Q h x S ↔ j < Q / h ∧ x + h * j ∈ S := by
  simp [sect]

theorem lt_div_of_class {Q h x j : ℕ} (hQ : h ∣ Q) (hx : x < h) :
    j < Q / h ↔ x + h * j < Q := by
  obtain ⟨m, rfl⟩ := hQ
  rw [Nat.mul_div_cancel_left _ (by omega)]
  constructor
  · intro h1
    have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt h1)
    rw [Nat.mul_succ] at this
    omega
  · intro h1
    by_contra h2
    have := Nat.mul_le_mul_left h (not_lt.1 h2)
    omega

theorem card_sect {Q h x : ℕ} {S : Finset ℕ} (hQ : h ∣ Q) (hx : x < h) (hS : S ⊆ range Q) :
    #(sect Q h x S) = #(S.filter fun t => t % h = x) := by
  refine card_nbij' (fun j => x + h * j) (fun t => t / h) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_sect.1 (mem_coe.1 hj)
    refine mem_coe.2 (mem_filter.2 ⟨this.2, ?_⟩)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    have h3 : x + h * (t / h) = t := by rw [← h2, Nat.mod_add_div]
    refine mem_coe.2 (mem_sect.2 ⟨(lt_div_of_class hQ hx).2 ?_, ?_⟩)
    · rw [h3]; exact mem_range.1 (hS h1)
    · rw [h3]; exact h1
  · intro j _
    change (x + h * j) / h = j
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    change x + h * (t / h) = t
    rw [← h2, Nat.mod_add_div]

/-- The sections have a sum that embeds in the original sum. -/
theorem card_cyc_sect {Q h x y : ℕ} {X Y : Finset ℕ} (hQ0 : 0 < Q) (hQ : h ∣ Q) (hyh : y < h) :
    #(cyc (Q / h) (sect Q h x X) (sect Q h y Y)) ≤ #(cyc Q X (Y.filter fun t => t % h = y)) := by
  have hh : 0 < h := by omega
  obtain ⟨m, rfl⟩ := hQ
  rw [Nat.mul_div_cancel_left _ hh]
  have hm : 0 < m := Nat.pos_of_mul_pos_left hQ0
  refine card_le_card_of_injOn (fun j => (x + y + h * j) % (h * m)) ?_ ?_
  · intro z hz
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_cyc.1 (mem_coe.1 hz)
    have hi := mem_sect.1 hi
    have hj := mem_sect.1 hj
    refine mem_coe.2 (mem_cyc.2 ⟨_, hi.2, _, mem_filter.2 ⟨hj.2, ?_⟩, ?_⟩)
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyh]
    · have h1 : x + h * i + (y + h * j) = x + y + h * (i + j) := by ring
      change _ = (x + y + h * ((i + j) % m)) % (h * m)
      rw [h1, ← Nat.mul_mod_mul_left h (i + j) m, Nat.add_mod_mod]
  · intro i hi j hj hij
    have hi := mem_range.1 (cyc_subset hm _ _ (mem_coe.1 hi))
    have hj := mem_range.1 (cyc_subset hm _ _ (mem_coe.1 hj))
    have h1 : x + y + h * i ≡ x + y + h * j [MOD h * m] := hij
    have h2 := Nat.ModEq.mul_left_cancel' (by omega) (Nat.ModEq.add_left_cancel' _ h1)
    exact Nat.ModEq.eq_of_lt_of_lt h2 hi hj

/-- The number of points of `[0, Q)` outside a class. -/
theorem card_outside {Q h y : ℕ} (hQ : h ∣ Q) (hy : y < h) :
    (#((range Q).filter fun t => t % h ≠ y) : ℝ) = Q - Q / h := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have h1 := card_sect (S := range Q) hQ hy le_rfl
  have h2 : sect Q h y (range Q) = range (Q / h) := by
    ext j
    rw [mem_sect, mem_range, mem_range, ← lt_div_of_class hQ hy, and_self]
  rw [h2, card_range] at h1
  have h3 := card_filter_add_card_filter_not (s := range Q) (fun t => t % h = y)
  rw [← h1, card_range] at h3
  have h4 : ((Q / h : ℕ) : ℝ) + #((range Q).filter fun t => t % h ≠ y) = Q := by exact_mod_cast h3
  rw [Nat.cast_div hQ hh] at h4
  linarith

/-- The circle is divisible. -/
theorem exists_nsmul_eq {h : ℕ} (hh : 0 < h) (θ : 𝕋) : ∃ φ : 𝕋, h • φ = θ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨((s / h : ℝ) : 𝕋), ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hh.ne')]

theorem eventually_forall_lt {W : Filter ι} {p : ι → ℕ → Prop} (n : ℕ)
    (h : ∀ q < n, ∀ᶠ w in W, p w q) : ∀ᶠ w in W, ∀ q < n, p w q := by
  have := (Filter.eventually_all_finset (l := W) (range n) (p := fun q w => p w q)).2
    fun q hq => h q (mem_range.1 hq)
  filter_upwards [this] with w hw q hq
  exact hw q (mem_range.2 hq)

/-- The descent to a section. -/
theorem CycOut.of_sect {W : Ultrafilter ι} {Q : ι → ℕ} {X Y : ι → Finset ℕ} {a b : ℝ}
    {h x y h' x' y' : ℕ} (hQ : ∀ᶠ w in (W : Filter ι), 0 < Q w ∧ h ∣ Q w)
    (hY : ∀ᶠ w in (W : Filter ι), Y w ⊆ range (Q w)) (hXs : ∀ᶠ w in (W : Filter ι), X w ⊆ range (Q w))
    (hx : x < h) (hy : y < h) (hX : ∀ᶠ w in (W : Filter ι), ∀ t ∈ X w, t % h = x)
    (hmiss : Tendsto (fun w => (#((range (Q w)).filter fun t => t % h ≠ y ∧ t ∉ Y w) : ℝ) / Q w)
      W (𝓝 0))
    (H : CycOut W (fun w => Q w / h) (fun w => sect (Q w) h x (X w))
      (fun w => sect (Q w) h y (Y w)) (h * a) (h * b - h + 1) h' x' y') :
    CycOut W Q X Y a b (h * h') (x + h * x') (y + h * y') := by
  have hh : 0 < h := by omega
  have hh' : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have hcls : ∀ {S : Finset ℕ} {Q' z t : ℕ}, h ∣ Q' → z < h → S ⊆ range Q' → t ∈ S → t % h = z →
      t / h ∈ sect Q' h z S ∧ t = z + h * (t / h) := by
    intro S Q' z t h1 h2 h3 h4 h5
    have h6 : z + h * (t / h) = t := by rw [← h5, Nat.mod_add_div]
    exact ⟨mem_sect.2 ⟨(lt_div_of_class h1 h2).2 (by rw [h6]; exact mem_range.1 (h3 h4)),
      by rwa [h6]⟩, h6.symm⟩
  have hmod : ∀ {z z' j : ℕ}, z < h → ((z + h * j) % (h * h') = z + h * z' ↔ j % h' = z') := by
    intro z z' j hz
    rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz, Nat.add_mul_div_left _ _ hh,
      Nat.div_eq_of_lt hz, zero_add]
    constructor
    · intro h1; exact Nat.eq_of_mul_eq_mul_left hh (by omega)
    · rintro rfl; rfl
  have hv : ((h * h' : ℕ) : ℝ) * b - (h * h' : ℕ) + 1 = h' * (h * b - h + 1) - h' + 1 := by
    push_cast; ring
  have hlt : ∀ {z z' : ℕ}, z < h → z' < h' → z + h * z' < h * h' := by
    intro z z' h1 h2
    have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt h2)
    rw [Nat.mul_succ] at this
    omega
  refine ⟨hlt hx H.hx, hlt hy H.hy, ?_, ?_, ?_, by rw [hv]; exact H.nonneg, ?_⟩
  · filter_upwards [hQ, H.dvd] with w h1 h2
    obtain ⟨m, hm⟩ := h1.2
    rw [hm, Nat.mul_div_cancel_left _ hh] at h2
    rw [hm]; exact Nat.mul_dvd_mul_left h h2
  · filter_upwards [hQ, hXs, hX, H.classX] with w h1 h2 h3 h4 t ht
    obtain ⟨h5, h6⟩ := hcls h1.2 hx h2 ht (h3 t ht)
    rw [h6]; exact (hmod hx).2 (h4 _ h5)
  · have hs := hmiss.add H.miss
    rw [add_zero] at hs
    refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ hs
    filter_upwards [hQ] with w h1
    have h2 : #((range (Q w)).filter fun t => t % (h * h') ≠ y + h * y' ∧ t ∉ Y w)
        ≤ #((range (Q w)).filter fun t => t % h ≠ y ∧ t ∉ Y w)
          + #((range (Q w / h)).filter fun t => t % h' ≠ y' ∧ t ∉ sect (Q w) h y (Y w)) := by
      have hsub : (range (Q w)).filter (fun t => t % (h * h') ≠ y + h * y' ∧ t ∉ Y w)
          ⊆ (range (Q w)).filter (fun t => t % h ≠ y ∧ t ∉ Y w)
            ∪ ((range (Q w / h)).filter fun t => t % h' ≠ y' ∧ t ∉ sect (Q w) h y (Y w)).image
              fun j => y + h * j := by
        intro t ht
        obtain ⟨h3, h4, h5⟩ := mem_filter.1 ht
        by_cases h6 : t % h = y
        · have h7 : y + h * (t / h) = t := by rw [← h6, Nat.mod_add_div]
          refine mem_union_right _ (mem_image.2 ⟨t / h, mem_filter.2 ⟨?_, ?_, ?_⟩, h7⟩)
          · rw [mem_range, lt_div_of_class h1.2 hy, h7]; exact mem_range.1 h3
          · intro h8; rw [← h7] at h4; exact h4 ((hmod hy).2 h8)
          · intro h8; have := (mem_sect.1 h8).2; rw [h7] at this; exact h5 this
        · exact mem_union_left _ (mem_filter.2 ⟨h3, h6, h5⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
    have hQ0 : (0 : ℝ) < Q w := Nat.cast_pos.2 h1.1
    have h3 : (#((range (Q w)).filter fun t => t % (h * h') ≠ y + h * y' ∧ t ∉ Y w) : ℝ)
        ≤ #((range (Q w)).filter fun t => t % h ≠ y ∧ t ∉ Y w)
          + #((range (Q w / h)).filter fun t => t % h' ≠ y' ∧ t ∉ sect (Q w) h y (Y w)) := by
      exact_mod_cast h2
    refine (div_le_div_of_nonneg_right h3 hQ0.le).trans ?_
    rw [add_div]
    gcongr
    · exact Nat.cast_pos.2 (Nat.div_pos (Nat.le_of_dvd h1.1 h1.2) hh)
    · exact Nat.div_le_self _ _
  · intro hpos
    rw [hv] at hpos
    obtain ⟨θ, c, e, t1, t2, t3⟩ := H.arcs hpos
    choose φ hφ using fun w => exists_nsmul_eq hh (θ w)
    obtain ⟨cx, hcx⟩ := exists_lim W fun w => x • φ w
    obtain ⟨cy, hcy⟩ := exists_lim W fun w => y • φ w
    have hsm : ∀ w z j, (z + h * j) • φ w = z • φ w + j • θ w := by
      intro w z j; rw [add_nsmul, mul_comm h j, mul_nsmul', hφ]
    refine ⟨φ, cx + c, cy + e, ?_, fun k hk => ?_, fun η hη => ?_⟩
    · filter_upwards [hQ, t1] with w h1 h2
      rw [← Nat.div_mul_cancel h1.2, mul_nsmul', hφ, h2]
    · filter_upwards [t2 k hk] with w h1
      rwa [show k * (h * h') = k * h' * h by ring, mul_nsmul', hφ]
    · have key : ∀ {z : ℕ} {cz g : 𝕋} {w : ι} {j : ℕ} {l : ℝ}, dist (z • φ w) cz < η / 2 →
          ‖j • θ w - g‖ ≤ l + η / 2 → ‖(z + h * j) • φ w - (cz + g)‖ ≤ l + η := by
        intro z cz g w j l h1 h2
        rw [dist_eq_norm] at h1
        rw [hsm, add_sub_add_comm]
        exact (norm_add_le _ _).trans (by linarith)
      filter_upwards [hQ, hXs, hX, hY, t3 (η / 2) (half_pos hη),
        Metric.tendsto_nhds.1 hcx (η / 2) (half_pos hη),
        Metric.tendsto_nhds.1 hcy (η / 2) (half_pos hη)] with w h1 h2 h3 h4 h5 h6 h7
      constructor
      · intro t ht
        obtain ⟨h8, h9⟩ := hcls h1.2 hx h2 ht (h3 t ht)
        have := key h6 (h5.1 _ h8)
        rw [← h9] at this
        convert this using 3
        push_cast; ring
      · intro t ht hty
        have hty' : t % h = y := by
          have := congrArg (· % h) hty
          simpa [Nat.mod_mul_right_mod, Nat.mod_eq_of_lt hy] using this
        obtain ⟨h8, h9⟩ := hcls h1.2 hy h4 ht hty'
        rw [h9] at hty
        have := key h7 (h5.2 _ h8 ((hmod hy).1 hty))
        rw [← h9] at this
        rw [hv]; exact this

/-- **The cyclic input.** -/
theorem cyclic_input (hG : GriesmerTheorem) (W : Ultrafilter ι) (n : ℕ) :
    ∀ (Q : ι → ℕ) (X Y : ι → Finset ℕ) (a b : ℝ), CycIn W Q X Y a b → 0 < a → 0 < b → a + b < 1 →
      1 < 2 ^ n * a → ∃ h x y, CycOut W Q X Y a b h x y := by
  induction n with
  | zero => intro Q X Y a b _ h1 h2 h3 h4; rw [pow_zero, one_mul] at h4; linarith
  | succ n ih =>
  intro Q X Y a b H ha hb hab hn
  have hQpos : ∀ᶠ w in (W : Filter ι), 0 < Q w := H.top.eventually_gt_atTop 0
  obtain ⟨ε₀, hε₀, e1, e2, e3⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < a ∧ ε₀ < b ∧ ε₀ < 1 - a - b := by
    refine ⟨min a (min b (1 - a - b)) / 2, ?_, ?_, ?_, ?_⟩
    · have : 0 < min a (min b (1 - a - b)) := lt_min ha (lt_min hb (by linarith))
      linarith
    all_goals
      have h0 : 0 < min a (min b (1 - a - b)) := lt_min ha (lt_min hb (by linarith))
      have h1 : min a (min b (1 - a - b)) ≤ a := min_le_left _ _
      have h2 : min a (min b (1 - a - b)) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : min a (min b (1 - a - b)) ≤ 1 - a - b := (min_le_right _ _).trans (min_le_right _ _)
      linarith
  set ε : ℕ → ℝ := fun k => ε₀ / (k + 1)
  have hεpos : ∀ k, 0 < ε k := fun k => by positivity
  have hεle : ∀ k, ε k ≤ ε₀ := fun k => div_le_self hε₀.le (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₀
    simpa [ε, div_eq_mul_inv] using this
  have hstep : ∀ k, ∀ᶠ w in (W : Filter ι), ArcOutcome (Q w) (X w) (Y w) (ε k) ∨
      ClassOutcome (Q w) (X w) (Y w) (ε k) := by
    intro k
    obtain ⟨δ, hδ, d, hd⟩ := fin_step hG (hεpos k)
    have hm := eventually_forall_lt (W := (W : Filter ι)) (p := fun w q => 0 < q → q ∣ Q w →
      ∀ r < q, ∃ y ∈ Y w, y % q = r) (d + 1) (fun q _ => by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · exact Eventually.of_forall fun w h => by omega
        · exact (H.meets q h0).mono fun w hw _ => hw)
    filter_upwards [hQpos, H.subX, H.subY, H.limX.eventually_const_lt ((hεle k).trans_lt e1),
      H.limY.eventually_const_lt ((hεle k).trans_lt e2),
      H.limX.eventually_const_lt (show a - δ / 4 < a by linarith),
      H.limY.eventually_const_lt (show b - δ / 4 < b by linarith),
      H.sum (min (δ / 4) ((1 - a - b - ε₀) / 2)) (lt_min (by linarith) (by linarith)), hm]
      with w h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hQ : (0 : ℝ) < Q w := Nat.cast_pos.2 h1
    rw [lt_div_iff₀ hQ] at h4 h5 h6 h7
    have m1 : min (δ / 4) ((1 - a - b - ε₀) / 2) ≤ δ / 4 := min_le_left _ _
    have m2 : min (δ / 4) ((1 - a - b - ε₀) / 2) ≤ (1 - a - b - ε₀) / 2 := min_le_right _ _
    refine hd _ _ _ h1 h2 h3 h4 h5 ?_ ?_ fun q hq hqQ =>
      h9 q (by omega) (Nat.pos_of_dvd_of_pos hqQ h1) hqQ
    · have := mul_le_mul_of_nonneg_right m1 hQ.le
      nlinarith
    · have := mul_le_mul_of_nonneg_right m2 hQ.le
      have := mul_le_mul_of_nonneg_right (hεle k) hQ.le
      nlinarith
  obtain ⟨k, hk1, -, hk2⟩ := diag (W : Filter ι) H.top hstep
  have hεk : Tendsto (fun w => ε (k w)) W (𝓝 0) := hεlim.comp hk1
  rcases Ultrafilter.eventually_or.1 hk2 with harc | hcls
  · choose! θ c e N hN using fun w (hw : ArcOutcome (Q w) (X w) (Y w) (ε (k w))) => hw
    obtain ⟨c₀, hc₀⟩ := exists_lim W c
    obtain ⟨e', he'⟩ := exists_lim W e
    refine ⟨1, 0, 0, one_pos, one_pos, Eventually.of_forall fun _ => one_dvd _,
      Eventually.of_forall fun _ _ _ => Nat.mod_one _, ?_, by push_cast; linarith, fun _ =>
      ⟨θ, c₀, e', ?_, fun q hq => ?_, fun η hη => ?_⟩⟩
    · simp [Nat.mod_one]
    · filter_upwards [harc] with w hw
      exact ((hN w hw).2.1 _).2 (hN w hw).1
    · by_contra hcon
      rw [← Ultrafilter.eventually_not] at hcon
      have hm := eventually_forall_lt (W := (W : Filter ι)) (p := fun w q => 0 < q → q ∣ Q w →
        ∀ r < q, ∃ y ∈ Y w, y % q = r) (q + 1) (fun q _ => by
          rcases Nat.eq_zero_or_pos q with h0 | h0
          · exact Eventually.of_forall fun w h => by omega
          · exact (H.meets q h0).mono fun w hw _ => hw)
      have hlim := H.limY.add hεk
      have : (1 : ℝ) ≤ b + 0 := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [harc, hcon, hm, hQpos] with w h1 h2 h3 h4
        rw [not_not, mul_one] at h2
        have h5 := ((hN w h1).2.1 _).1 h2
        exact (hN w h1).2.2.2.2 (h3 _ (Nat.lt_succ_of_le (Nat.le_of_dvd hq h5))
          (Nat.pos_of_dvd_of_pos (hN w h1).1 h4) (hN w h1).1)
      linarith
    · have l1 := (H.limX.add hεk).eventually_lt_const (show a + 0 < a + η by linarith)
      have l2 := (H.limY.add hεk).eventually_lt_const (show b + 0 < b + η by linarith)
      filter_upwards [harc, l1, l2, Metric.tendsto_nhds.1 hc₀ (η / 2) (half_pos hη),
        Metric.tendsto_nhds.1 he' (η / 2) (half_pos hη)] with w h1 h2 h3 h4 h5
      rw [dist_eq_norm] at h4 h5
      refine ⟨fun t ht => ?_, fun t ht _ => ?_⟩
      · have h6 := (hN w h1).2.2.1 t ht
        rw [← sub_add_sub_cancel _ (c w)]
        refine (norm_add_le _ _).trans ?_
        push_cast; linarith
      · have h6 := (hN w h1).2.2.2.1 t ht
        rw [← sub_add_sub_cancel _ (e w)]
        refine (norm_add_le _ _).trans ?_
        push_cast; linarith
  · choose! h x y hN using fun w (hw : ClassOutcome (Q w) (X w) (Y w) (ε (k w))) => hw
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / a)
    have hbd : ∀ᶠ w in (W : Filter ι), (h w, x w, y w) ∈
        ((range M ×ˢ range M ×ˢ range M : Finset _) : Set (ℕ × ℕ × ℕ)) := by
      filter_upwards [hcls, hQpos, H.subX, H.limX.eventually_const_lt (show a / 2 < a by linarith)]
        with w h1 h2 h3 h4
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := hN w h1
      have hQ : (0 : ℝ) < Q w := Nat.cast_pos.2 h2
      have hh : (0 : ℝ) < h w := Nat.cast_pos.2 (by omega)
      have b1 : #(X w) ≤ Q w / h w := by
        have := card_sect a2 a3 h3
        rw [filter_true_of_mem a5] at this
        rw [← this]
        exact (card_filter_le _ _).trans_eq (card_range _)
      have b2 : (#(X w) : ℝ) ≤ Q w / h w := by
        rw [← Nat.cast_div a2 hh.ne']; exact_mod_cast b1
      have b3 : (h w : ℝ) < M := by
        refine lt_trans ?_ hM
        rw [lt_div_iff₀ hQ] at h4
        have b4 := h4.trans_le b2
        rw [lt_div_iff₀ hh] at b4
        rw [lt_div_iff₀ ha]
        have : a * h w * Q w < 2 * Q w := by nlinarith
        have := lt_of_mul_lt_mul_right this hQ.le
        linarith
      have b5 : h w < M := by exact_mod_cast b3
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    obtain ⟨⟨h₀, x₀, y₀⟩, -, hc⟩ := exists_const W (Finset.finite_toSet _) hbd
    have hout : ∀ᶠ w in (W : Filter ι), 2 ≤ h₀ ∧ h₀ ∣ Q w ∧ x₀ < h₀ ∧ y₀ < h₀ ∧
        (∀ t ∈ X w, t % h₀ = x₀) ∧
        (#((range (Q w)).filter fun t => t % h₀ ≠ y₀ ∧ t ∉ Y w) : ℝ) ≤ ε (k w) * Q w ∧
        (#(cyc (Q w) (X w) ((Y w).filter fun t => t % h₀ = y₀)) : ℝ)
          ≤ #(X w) + #((Y w).filter fun t => t % h₀ = y₀) + ε (k w) * Q w := by
      filter_upwards [hcls, hc] with w h1 h2
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact hN w h1
    obtain ⟨h2, -, hx, hy, -⟩ := hout.exists.choose_spec
    have hh : (0 : ℝ) < h₀ := Nat.cast_pos.2 (by omega)
    have hmiss : Tendsto (fun w => (#((range (Q w)).filter fun t => t % h₀ ≠ y₀ ∧ t ∉ Y w) : ℝ)
        / Q w) W (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ hεk
      filter_upwards [hout, hQpos] with w h3 h4
      rw [div_le_iff₀ (Nat.cast_pos.2 h4)]
      exact h3.2.2.2.2.2.1
    have hclassX : ∀ᶠ w in (W : Filter ι), ∀ t ∈ X w, t % h₀ = x₀ :=
      hout.mono fun w hw => hw.2.2.2.2.1
    have hcardY : ∀ᶠ w in (W : Filter ι), (#(sect (Q w) h₀ y₀ (Y w)) : ℝ) = #(Y w)
        - (Q w - Q w / h₀ - #((range (Q w)).filter fun t => t % h₀ ≠ y₀ ∧ t ∉ Y w)) := by
      filter_upwards [hout, H.subY] with w h3 h4
      rw [card_sect h3.2.1 hy h4]
      have c1 := card_filter_add_card_filter_not (s := Y w) (fun t => t % h₀ = y₀)
      have c2 := card_filter_add_card_filter_not
        (s := (range (Q w)).filter fun t => t % h₀ ≠ y₀) (fun t => t ∉ Y w)
      have c3 := card_outside h3.2.1 hy
      rw [filter_filter, filter_filter] at c2
      have c4 : (range (Q w)).filter (fun t => t % h₀ ≠ y₀ ∧ ¬ t ∉ Y w)
          = (Y w).filter fun t => ¬ t % h₀ = y₀ := by
        ext t
        simp only [mem_filter, not_not]
        exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h4 h.1, h.2, h.1⟩⟩
      rw [c4] at c2
      have c1' : (#((Y w).filter fun t => t % h₀ = y₀) : ℝ)
          + #((Y w).filter fun t => ¬ t % h₀ = y₀) = #(Y w) := by exact_mod_cast c1
      have c2' : (#((range (Q w)).filter fun t => t % h₀ ≠ y₀ ∧ t ∉ Y w) : ℝ)
          + #((Y w).filter fun t => ¬ t % h₀ = y₀)
          = #((range (Q w)).filter fun t => t % h₀ ≠ y₀) := by exact_mod_cast c2
      linarith
    have hlimY : Tendsto (fun w => (#(sect (Q w) h₀ y₀ (Y w)) : ℝ) / (Q w / h₀ : ℕ)) W
        (𝓝 (h₀ * b - h₀ + 1)) := by
      have l1 := ((H.limY.sub_const (1 - 1 / (h₀ : ℝ))).add hmiss).const_mul (h₀ : ℝ)
      have l2 : (h₀ : ℝ) * (b - (1 - 1 / h₀) + 0) = h₀ * b - h₀ + 1 := by field_simp; ring
      rw [l2] at l1
      refine l1.congr' ?_
      filter_upwards [hcardY, hout, hQpos] with w h3 h4 h5
      have hQ : (0 : ℝ) < Q w := Nat.cast_pos.2 h5
      rw [h3, Nat.cast_div h4.2.1 hh.ne']
      field_simp
      ring
    have hlimX : Tendsto (fun w => (#(sect (Q w) h₀ x₀ (X w)) : ℝ) / (Q w / h₀ : ℕ)) W
        (𝓝 (h₀ * a)) := by
      refine (H.limX.const_mul (h₀ : ℝ)).congr' ?_
      filter_upwards [hout, hQpos, H.subX, hclassX] with w h4 h5 h6 h7
      have hQ : (0 : ℝ) < Q w := Nat.cast_pos.2 h5
      rw [card_sect h4.2.1 hx h6, filter_true_of_mem h7, Nat.cast_div h4.2.1 hh.ne']
      field_simp
    have hv0 : 0 ≤ h₀ * b - h₀ + 1 :=
      ge_of_tendsto hlimY (Eventually.of_forall fun w => by positivity)
    rcases hv0.eq_or_lt with hv | hv
    · exact ⟨h₀, x₀, y₀, hx, hy, hout.mono fun w hw => hw.2.1, hclassX, hmiss, hv0,
        fun h => (h.ne hv).elim⟩
    · have hIn : CycIn W (fun w => Q w / h₀) (fun w => sect (Q w) h₀ x₀ (X w))
          (fun w => sect (Q w) h₀ y₀ (Y w)) (h₀ * a) (h₀ * b - h₀ + 1) := by
        refine ⟨?_, Eventually.of_forall fun w => filter_subset _ _,
          Eventually.of_forall fun w => filter_subset _ _, hlimX, hlimY, fun η hη => ?_,
          fun q hq => ?_⟩
        · exact (Nat.tendsto_div_const_atTop (by omega)).comp H.top
        · have l1 := (hlimX.add hlimY).add (hεk.const_mul (h₀ : ℝ))
          have l2 := l1.eventually_lt_const (show h₀ * a + (h₀ * b - h₀ + 1) + h₀ * 0
            < h₀ * a + (h₀ * b - h₀ + 1) + η by linarith)
          filter_upwards [hout, hQpos, H.subX, H.subY, hclassX, l2] with w h3 h4 h5 h6 h7 h8
          have hQ : (0 : ℝ) < (Q w / h₀ : ℕ) :=
            Nat.cast_pos.2 (Nat.div_pos (Nat.le_of_dvd h4 h3.2.1) (by omega))
          have c1 : (#(cyc (Q w / h₀) (sect (Q w) h₀ x₀ (X w)) (sect (Q w) h₀ y₀ (Y w))) : ℝ)
              ≤ #(cyc (Q w) (X w) ((Y w).filter fun t => t % h₀ = y₀)) := by
            exact_mod_cast card_cyc_sect h4 h3.2.1 hy
          have c2 := h3.2.2.2.2.2.2
          have c3 := card_sect h3.2.1 hx h5
          rw [filter_true_of_mem h7] at c3
          rw [← c3, ← card_sect h3.2.1 hy h6] at c2
          have c4 : (Q w : ℝ) = h₀ * (Q w / h₀ : ℕ) := by
            rw [Nat.cast_div h3.2.1 hh.ne']; field_simp
          rw [c4] at c2
          refine (c1.trans c2).trans ?_
          rw [← add_div, div_add' _ _ _ hQ.ne', div_lt_iff₀ hQ] at h8
          linarith
        · filter_upwards [H.meets (h₀ * q) (by positivity), hout, H.subY] with w h3 h4 h5 h6 r hr
          obtain ⟨m, hm⟩ := h4.2.1
          rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h6
          have h7 : y₀ + h₀ * r < h₀ * q := by
            have := Nat.mul_le_mul_left h₀ (Nat.succ_le_of_lt hr)
            rw [Nat.mul_succ] at this
            omega
          obtain ⟨t, ht, ht'⟩ := h3 (hm ▸ Nat.mul_dvd_mul_left h₀ h6) _ h7
          rw [Nat.mod_mul] at ht'
          have h8 : t % h₀ = y₀ := by
            have := congrArg (· % h₀) ht'
            simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy] using this
          have h9 : y₀ + h₀ * (t / h₀) = t := by rw [← h8, Nat.mod_add_div]
          refine ⟨t / h₀, mem_sect.2 ⟨(lt_div_of_class h4.2.1 hy).2 ?_, ?_⟩, ?_⟩
          · rw [h9]; exact mem_range.1 (h5 ht)
          · rw [h9]; exact ht
          · rw [h8] at ht'
            exact Nat.eq_of_mul_eq_mul_left (show 0 < h₀ by omega) (Nat.add_left_cancel ht')
      have h2' : (2 : ℝ) ≤ h₀ := by exact_mod_cast h2
      obtain ⟨h', x', y', H'⟩ := ih _ _ _ _ _ hIn (by positivity) hv (by nlinarith) (by
        have : 2 ^ (n + 1) * a = 2 ^ n * (2 * a) := by ring
        rw [this] at hn
        refine hn.trans_le ?_
        gcongr)
      exact ⟨_, _, _, CycOut.of_sect (hQpos.and (hout.mono fun w hw => hw.2.1)) H.subY H.subX hx hy
        hclassX hmiss H'⟩

end AckelsbergRichterStability
