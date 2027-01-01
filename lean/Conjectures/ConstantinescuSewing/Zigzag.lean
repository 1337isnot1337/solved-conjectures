import Conjectures.ConstantinescuSewing.CutStrip
import Conjectures.ConstantinescuSewing.Compare

/-!
# Partial domains

The zigzag is given by three sequences `u, v, g : ℤ → ℝ`, as in the written proof. Here `Dm c d J`
is the slit strip with the cells of index `k ∈ J` added. The cell `W k` has its gap
`(v k, v k + g k)` on the upper line, and the cell `V (k + 1) - 2 π i` has its gap
`(u (k + 1) - g k, u (k + 1))` on the lower line. We record the facts about the boundary values of
the conformal maps that the construction uses.
-/

open Set Filter Topology Metric Complex MeasureTheory

namespace ConstantinescuSewing

local notation "π" => Real.pi

/-- The three sequences that define a zigzag. -/
structure Data where
  /-- The vertices on the line of depth one. -/
  u : ℤ → ℝ
  /-- The vertices on the line of depth zero. -/
  v : ℤ → ℝ
  /-- The widths of the gaps. -/
  g : ℤ → ℝ

/-- The conditions (1) of the written proof. -/
structure Data.Zig (d : Data) : Prop where
  hu : Exh d.u
  hv : Exh d.v
  hg : ∀ k, 0 < d.g k
  hug : ∀ k, d.u k + d.g k < d.u (k + 1)
  hvg : ∀ k, d.v k + d.g k < d.v (k + 1)

/-- The sequence `…, a k, a k + g k, a (k + 1), …`. -/
def lo (a g : ℤ → ℝ) (j : ℤ) : ℝ := if Even j then a (j / 2) else a (j / 2) + g (j / 2)

/-- The sequence `…, a k, a (k + 1) - g k, a (k + 1), …`. -/
def hi (a g : ℤ → ℝ) (j : ℤ) : ℝ := if Even j then a (j / 2) else a (j / 2 + 1) - g (j / 2)

section Seq

variable {a g p : ℤ → ℝ}

@[simp] lemma lo_even (k : ℤ) : lo a g (2 * k) = a k := by simp [lo]
@[simp] lemma lo_odd (k : ℤ) : lo a g (2 * k + 1) = a k + g k := by
  have : (2 * k + 1) / 2 = k := by omega
  simp [lo, this]
@[simp] lemma hi_even (k : ℤ) : hi a g (2 * k) = a k := by simp [hi]
@[simp] lemma hi_odd (k : ℤ) : hi a g (2 * k + 1) = a (k + 1) - g k := by
  have : (2 * k + 1) / 2 = k := by omega
  simp [hi, this]

lemma Exh.of_between (ha : Exh a) (hp : StrictMono p) (h1 : ∀ k, a k ≤ p (2 * k))
    (h2 : ∀ k, p (2 * k) ≤ a k) : Exh p where
  mono := hp
  bot := by
    rw [tendsto_order]
    constructor
    · intro b hb
      refine Eventually.of_forall fun j => hb.trans ?_
      exact (ha.pos (j / 2)).trans_le ((h1 _).trans (hp.monotone (by omega)))
    · intro b hb
      obtain ⟨i, hi⟩ := (ha.bot.eventually (gt_mem_nhds hb)).exists
      filter_upwards [eventually_le_atBot (2 * i)] with j hj
      exact ((hp.monotone hj).trans (h2 i)).trans_lt hi
  top := by
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨i, hi⟩ := (ha.top.eventually_ge_atTop b).exists
    filter_upwards [eventually_ge_atTop (2 * i)] with j hj
    exact hi.trans ((h1 i).trans (hp.monotone hj))

lemma strictMono_of_pairs (h1 : ∀ k, p (2 * k) < p (2 * k + 1))
    (h2 : ∀ k, p (2 * k + 1) < p (2 * (k + 1))) : StrictMono p := by
  refine strictMono_int_of_lt_succ fun j => ?_
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
  · exact h1 k
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]; exact h2 k

lemma Exh.shift (hp : Exh p) : Exh fun j => p (j + 1) where
  mono := fun _ _ h => hp.mono (by omega)
  bot := hp.bot.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  top := hp.top.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

end Seq

namespace Data

variable {d d' : Data}

/-- The four sequences of the upper and of the lower comb. -/
def p (d : Data) : ℤ → ℝ := lo d.v d.g
/-- See `Data.p`. -/
def q (d : Data) : ℤ → ℝ := hi d.u d.g
/-- See `Data.p`. -/
def p' (d : Data) : ℤ → ℝ := fun j => hi d.u d.g (j + 1)
/-- See `Data.p`. -/
def q' (d : Data) : ℤ → ℝ := fun j => lo d.v d.g (j + 1)

@[simp] lemma p_even (k : ℤ) : d.p (2 * k) = d.v k := lo_even k
@[simp] lemma p_odd (k : ℤ) : d.p (2 * k + 1) = d.v k + d.g k := lo_odd k
@[simp] lemma q_even (k : ℤ) : d.q (2 * k) = d.u k := hi_even k
@[simp] lemma q_odd (k : ℤ) : d.q (2 * k + 1) = d.u (k + 1) - d.g k := hi_odd k
@[simp] lemma p'_even (k : ℤ) : d.p' (2 * k) = d.u (k + 1) - d.g k := hi_odd k
@[simp] lemma p'_odd (k : ℤ) : d.p' (2 * k + 1) = d.u (k + 1) := by
  rw [p', show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hi_even]
@[simp] lemma q'_even (k : ℤ) : d.q' (2 * k) = d.v k + d.g k := lo_odd k
@[simp] lemma q'_odd (k : ℤ) : d.q' (2 * k + 1) = d.v (k + 1) := by
  rw [q', show 2 * k + 1 + 1 = 2 * (k + 1) by ring, lo_even]

lemma Zig.exh_p (h : d.Zig) : Exh d.p := by
  refine h.hv.of_between (strictMono_of_pairs (fun k => ?_) fun k => ?_) (by simp) (by simp)
  · simpa using h.hg k
  · simpa using h.hvg k

lemma Zig.exh_q (h : d.Zig) : Exh d.q := by
  refine h.hu.of_between (strictMono_of_pairs (fun k => ?_) fun k => ?_) (by simp) (by simp)
  · rw [q_even, q_odd]; linarith [h.hug k]
  · simpa using h.hg k

lemma Zig.exh_p' (h : d.Zig) : Exh d.p' := h.exh_q.shift
lemma Zig.exh_q' (h : d.Zig) : Exh d.q' := h.exh_p.shift

/-- The partial domain with the cells `k ∈ J`. -/
def Dm (c : ℝ) (d : Data) (J : Set ℤ) : Set ℂ := Dom c d.p d.q d.p' d.q' J

/-- The boundary curve of the partial domain. -/
noncomputable def sg (c : ℝ) (d : Data) (J : Set ℤ) : ℝ → ℂ := sig c d.p d.q d.p' d.q' J

/-- The two gaps of the cells `W k` and `V (k + 1) - 2 π i`, as sets of parameters. -/
def gap (d : Data) (k : ℤ) : Set ℝ :=
  Ioo (d.u (k + 1) - d.g k) (d.u (k + 1)) ∪ Ioo (-1 - (d.v k + d.g k)) (-1 - d.v k)

/-- The two data agree for the cells in `J`. -/
def Agree (d d' : Data) (J : Set ℤ) : Prop :=
  ∀ k ∈ J, d.u k = d'.u k ∧ d.u (k + 1) = d'.u (k + 1) ∧ d.v k = d'.v k ∧
    d.v (k + 1) = d'.v (k + 1) ∧ d.g k = d'.g k

end Data

lemma Reg_congr {p q p₁ q₁ : ℤ → ℝ} {J : Set ℤ} (h : ∀ k ∈ J, p (2 * k) = p₁ (2 * k) ∧
    p (2 * k + 1) = p₁ (2 * k + 1) ∧ q (2 * k) = q₁ (2 * k) ∧ q (2 * k + 1) = q₁ (2 * k + 1)) :
    Reg p q J = Reg p₁ q₁ J := by
  ext x
  simp only [Reg, mem_ofPred_eq, ln]
  refine or_congr_right (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun k =>
    and_congr_right fun hk => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := h k hk
  rw [h1, h2, h3, h4]

lemma st_congr {p q p₁ q₁ : ℤ → ℝ} {J : Set ℤ} (hp : Exh p) (hp₁ : Exh p₁)
    (h : ∀ k ∈ J, p (2 * k) = p₁ (2 * k) ∧
    p (2 * k + 1) = p₁ (2 * k + 1) ∧ q (2 * k) = q₁ (2 * k) ∧ q (2 * k + 1) = q₁ (2 * k + 1)) :
    st p q J = st p₁ q₁ J := by
  ext1 τ
  by_cases hτ : ∃ k ∈ J, τ ∈ Ioo (p (2 * k)) (p (2 * k + 1))
  · obtain ⟨k, hk, h5⟩ := hτ
    obtain ⟨h1, h2, h3, h4⟩ := h k hk
    rw [st_gap hp hk h5.1.le h5.2.le, st_gap hp₁ hk (h1 ▸ h5.1.le) (h2 ▸ h5.2.le), h1, h2, h3, h4]
  · push Not at hτ
    rw [st_of_notMem hτ, st_of_notMem]
    intro k hk
    obtain ⟨h1, h2, -, -⟩ := h k hk
    rw [← h1, ← h2]; exact hτ k hk

/-- Adding cells does not change the boundary curve away from the new gaps. -/
lemma st_agree {p q : ℤ → ℝ} {J J' : Set ℤ} (hp : Exh p) (hJ : J ⊆ J') {τ : ℝ} (h0 : 0 < τ)
    (hv : τ ∉ Vx p) (hg : ∀ k ∈ J' \ J, τ ∉ Ioo (p (2 * k)) (p (2 * k + 1))) :
    ∀ᶠ s in 𝓝 τ, st p q J s = st p q J' s := by
  obtain ⟨k, hk⟩ := exists_Iz hp h0
  have hn : Iz p k ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hk
  by_cases h1 : k ∈ J
  · filter_upwards [hn] with s hs
    rw [st_eq_detour hp h1 hs.1.le hs.2.le, st_eq_detour hp (hJ h1) hs.1.le hs.2.le]
  by_cases h2 : k ∈ J'
  swap
  · filter_upwards [hn] with s hs
    rw [st_flat hp h1 hs, st_flat hp h2 hs]
  have m3 := hp.mono (by omega : 2 * k < 2 * k + 1)
  have hne : τ ≠ p (2 * k) ∧ τ ≠ p (2 * k + 1) := by
    constructor <;> rintro rfl <;> exact hv (mem_iUnion.2 ⟨k, by simp⟩)
  have h3 := hg k ⟨h2, h1⟩
  have h4 : τ < p (2 * k) ∨ p (2 * k + 1) < τ := by
    by_contra hcon
    push Not at hcon
    exact h3 ⟨lt_of_le_of_ne hcon.1 hne.1.symm, lt_of_le_of_ne hcon.2 hne.2⟩
  rcases h4 with h4 | h4
  · filter_upwards [hn, gt_mem_nhds h4] with s hs hs2
    rw [st_flat hp h1 hs, st_eq_detour hp h2 hs.1.le hs.2.le, detour_left m3 hs2.le]
  · filter_upwards [hn, lt_mem_nhds h4] with s hs hs2
    rw [st_flat hp h1 hs, st_eq_detour hp h2 hs.1.le hs.2.le, detour_right m3 hs2.le]

namespace Data

variable {d d' : Data} {c : ℝ} {J J' : Set ℤ}

lemma Dm_mono (h : J ⊆ J') : Dm c d J ⊆ Dm c d J' := fun _ hw =>
  ⟨hw.1, Reg_mono h hw.2.1, Reg_mono h hw.2.2⟩

lemma sg_agree (h : d.Zig) (hJ : J ⊆ J') {τ : ℝ} (hQ : τ ∉ Ex d.p d.p')
    (hg : ∀ k ∈ J' \ J, τ ∉ d.gap k) : ∀ᶠ s in 𝓝 τ, sg c d J s = sg c d J' s := by
  simp only [Ex, mem_union, mem_insert_iff, mem_singleton_iff, mem_image, not_or] at hQ
  obtain ⟨⟨n0, n1⟩, nV', nV⟩ := hQ
  rcases lt_or_gt_of_ne n0 with h0 | h0
  swap
  · have := st_agree (q := d.q') h.exh_p' hJ h0 nV' fun k hk hτ =>
      hg k hk (Or.inl (by simpa using hτ))
    filter_upwards [this, lt_mem_nhds h0] with s hs hs2
    rw [sg, sg, sig_lower hs2.le, sig_lower hs2.le, hs]
  rcases lt_or_gt_of_ne n1 with h1 | h1
  · have := st_agree (q := d.q) h.exh_p hJ (by linarith : 0 < -1 - τ)
      (fun h => nV ⟨_, h, by ring⟩) fun k hk hτ => hg k hk (Or.inr (by
        rw [p_even, p_odd] at hτ
        exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
    have h2 : Tendsto (fun s : ℝ => -1 - s) (𝓝 τ) (𝓝 (-1 - τ)) :=
      (by fun_prop : Continuous fun s : ℝ => -1 - s).tendsto τ
    filter_upwards [h2.eventually this, gt_mem_nhds h1] with s hs hs2
    rw [sg, sg, sig_upper hs2, sig_upper hs2, hs]
  · filter_upwards [lt_mem_nhds h1, gt_mem_nhds h0] with s hs hs2
    rw [sg, sg, sig_edge h.exh_p' hs.le hs2.le, sig_edge h.exh_p' hs.le hs2.le]

lemma Agree.reg (h : Agree d d' J) : (∀ k ∈ J, d.p (2 * k) = d'.p (2 * k) ∧
    d.p (2 * k + 1) = d'.p (2 * k + 1) ∧ d.q (2 * k) = d'.q (2 * k) ∧
    d.q (2 * k + 1) = d'.q (2 * k + 1)) ∧ (∀ k ∈ J, d.p' (2 * k) = d'.p' (2 * k) ∧
    d.p' (2 * k + 1) = d'.p' (2 * k + 1) ∧ d.q' (2 * k) = d'.q' (2 * k) ∧
    d.q' (2 * k + 1) = d'.q' (2 * k + 1)) := by
  constructor <;> intro k hk <;> obtain ⟨h1, h2, h3, h4, h5⟩ := h k hk <;>
    simp [h1, h2, h3, h4, h5]

lemma Dm_congr (h : Agree d d' J) : Dm c d J = Dm c d' J := by
  simp only [Dm, Dom, Reg_congr h.reg.1, Reg_congr h.reg.2]

lemma sg_congr (hd : d.Zig) (hd' : d'.Zig) (h : Agree d d' J) : sg c d J = sg c d' J := by
  ext1 τ
  simp only [sg, sig, st_congr hd.exh_p hd'.exh_p h.reg.1, st_congr hd.exh_p' hd'.exh_p' h.reg.2]

/-- The base point. -/
noncomputable def z₀ (c : ℝ) : ℂ :=
  ⟨1 / (1 + c * 1), 1 + 1 / 2 * (2 * π - 1 / (1 + 1))⟩

lemma z₀_mem (hc : 0 ≤ c) : z₀ c ∈ Dm c d J :=
  Dom_of_et hc one_pos one_half_pos one_half_lt_one

open Classical in
/-- The boundary values of the conformal map of a domain `D` onto the upper half-plane. -/
noncomputable def bval (D : Set ℂ) (σ : ℝ → ℂ) (z : ℂ) : ℝ → ℝ :=
  if h : ∃ X Q Φ F, Q.Countable ∧ HMap D σ Q z Φ F X then h.choose else id

/-- The boundary values for the partial domain with the cells `k ∈ J`. -/
noncomputable def bX (c : ℝ) (d : Data) (J : Set ℤ) : ℝ → ℝ := bval (Dm c d J) (sg c d J) (z₀ c)

lemma bX_spec (hc : 0 ≤ c) (h : d.Zig) :
    ∃ Q Φ F, Q.Countable ∧ HMap (Dm c d J) (sg c d J) Q (z₀ c) Φ F (bX c d J) := by
  have hcd := cutDomain (J := J) hc h.exh_p h.exh_q h.exh_p' h.exh_q'
  obtain ⟨Φ, F, X, hX⟩ := hcd.exists_hMap (z₀_mem hc)
  have h1 : ∃ X Q Φ F, Q.Countable ∧ HMap (Dm c d J) (sg c d J) Q (z₀ c) Φ F X :=
    ⟨X, _, Φ, F, countable_Ex, hX⟩
  rw [bX, bval, dite_eq_left h1]
  exact h1.choose_spec

lemma bX_congr (hd : d.Zig) (hd' : d'.Zig) (h : Agree d d' J) : bX c d J = bX c d' J := by
  rw [bX, bX, Dm_congr h, sg_congr hd hd' h]

/-- The boundary values for any countable exceptional set are the same. -/
lemma bX_unique (hc : 0 ≤ c) (h : d.Zig) {Q : Set ℝ} {Φ F : ℂ → ℂ} {X : ℝ → ℝ} (hQ : Q.Countable)
    (hX : HMap (Dm c d J) (sg c d J) Q (z₀ c) Φ F X) : X = bX c d J := by
  obtain ⟨Q', Φ', F', hQ', hX'⟩ := bX_spec (J := J) hc h
  ext1 τ
  have := ang_close hX' hX (z₀_mem hc) subset_rfl hQ' hQ (G := ∅) MeasurableSet.empty
    (fun _ _ _ _ => Eventually.of_forall fun _ => rfl) (δ := 0) le_rfl (by simp) τ
  have h1 : ang X τ = ang (bX c d J) τ := by
    have := abs_nonpos_iff.1 this; linarith
  exact Real.arctan_injective h1

lemma isOpen_gap (k : ℤ) : IsOpen (d.gap k) := isOpen_Ioo.union isOpen_Ioo

/-- Lemma 2 (i) of the written proof. -/
lemma bX_close (hc : 0 ≤ c) (h : d.Zig) (hJ : J ⊆ J') {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : volume (ang (bX c d J) '' ⋃ k ∈ J' \ J, d.gap k) ≤ ENNReal.ofReal δ) (τ : ℝ) :
    |ang (bX c d J') τ - ang (bX c d J) τ| ≤ δ := by
  obtain ⟨Q, Φ, F, hQ, hX⟩ := bX_spec (J := J) hc h
  obtain ⟨Q', Φ', F', hQ', hX'⟩ := bX_spec (J := J') hc h
  have hE := countable_Ex (p := d.p) (p' := d.p')
  have e : HMap (Dm c d J) (sg c d J) (Q ∪ Ex d.p d.p') (z₀ c) Φ F (bX c d J) :=
    { hX with reg := fun τ hτ => hX.reg τ fun h => hτ (Or.inl h) }
  refine ang_close e hX' (z₀_mem hc) (Dm_mono hJ) (hQ.union hE) hQ'
    (isOpen_biUnion fun k _ => isOpen_gap k).measurableSet (fun τ hG hq _ => ?_) hδ hv τ
  exact sg_agree h hJ (fun h => hq (Or.inr h)) fun k hk hk2 => hG (mem_biUnion hk hk2)

lemma bX_grow (hc : 0 ≤ c) (h : d.Zig) (hJ : J ⊆ J') {a b : ℝ} (hab : a ≤ b)
    (hv : ∀ k ∈ J' \ J, ∀ τ ∈ Ioo a b, τ ∉ d.gap k) :
    ang (bX c d J) b - ang (bX c d J) a ≤ ang (bX c d J') b - ang (bX c d J') a := by
  obtain ⟨Q, Φ, F, hQ, hX⟩ := bX_spec (J := J) hc h
  obtain ⟨Q', Φ', F', hQ', hX'⟩ := bX_spec (J := J') hc h
  have hE := countable_Ex (p := d.p) (p' := d.p')
  have e : HMap (Dm c d J) (sg c d J) (Q ∪ Ex d.p d.p') (z₀ c) Φ F (bX c d J) :=
    { hX with reg := fun τ hτ => hX.reg τ fun h => hτ (Or.inl h) }
  refine ang_grow e hX' (z₀_mem hc) (Dm_mono hJ) (hQ.union hE) hQ'
    (isOpen_biUnion fun k (_ : k ∈ J' \ J) => isOpen_gap (d := d) k).measurableSet
    (fun τ hG hq _ => ?_) hab fun τ hτ hG => ?_
  · exact sg_agree h hJ (fun h => hq (Or.inr h)) fun k hk hk2 => hG (mem_biUnion hk hk2)
  · obtain ⟨k, hk, hk2⟩ := mem_iUnion₂.1 hG
    exact hv k hk τ hτ hk2

lemma bX_cont (hc : 0 ≤ c) (h : d.Zig) : Continuous (bX c d J) := by
  obtain ⟨Q, Φ, F, hQ, hX⟩ := bX_spec (J := J) hc h; exact hX.X_cont
lemma bX_mono (hc : 0 ≤ c) (h : d.Zig) : StrictMono (bX c d J) := by
  obtain ⟨Q, Φ, F, hQ, hX⟩ := bX_spec (J := J) hc h; exact hX.X_mono
lemma bX_surj (hc : 0 ≤ c) (h : d.Zig) : Function.Surjective (bX c d J) := by
  obtain ⟨Q, Φ, F, hQ, hX⟩ := bX_spec (J := J) hc h; exact hX.X_surj

end Data

end ConstantinescuSewing
