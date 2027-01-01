import Conjectures.MinimalSpanningForests.BranchPoints
import Conjectures.MinimalSpanningForests.LowerBound

/-!
# Dangerous blobs

The exits of a finite connected set `W` of vertices in the sheets that meet `W`, and the lemmas of
Section 8 of the written proof. The second coordinate `x.right` of a vertex `x` is the value of the
retraction to the modular group, so for each sheet the set of bridges with an endpoint in the image
of `W` is given by the same subset `RH W` of the modular group.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

/-! ## Positive words -/

/-- Products of at least one of the two elements `c₁` and `c₂`. -/
inductive Pos : Lam → Prop
  | one (d : Bool) : Pos (cc d)
  | cons (d : Bool) {μ : Lam} (h : Pos μ) : Pos (cc d * μ)

lemma Pos.mul_mem {μ ν : Lam} (h : Pos μ) (hν : Cl ν) : μ * ν ∈ Bd := by
  induction h with
  | one d => exact cc_mul_mem d hν
  | cons d _ ih => rw [mul_assoc]; exact cc_mul_mem d (.of_mem ih)

lemma Pos.mem {μ : Lam} (h : Pos μ) : μ ∈ Bd := by
  have := h.mul_mem cl_one; rwa [mul_one] at this

lemma Pos.snoc {μ : Lam} (h : Pos μ) (e : Bool) : Pos (μ * cc e) := by
  induction h with
  | one d => exact .cons d (.one e)
  | cons d _ ih => rw [mul_assoc]; exact .cons d ih

lemma cc_inv (d : Bool) : (cc d)⁻¹ = sg * cc (!d) * sg := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mul_assoc, ← mul_assoc, cc_sg_not, sg_mul_sg]

lemma Pos.inv {μ : Lam} (h : Pos μ) : Pos (sg * μ⁻¹ * sg) := by
  have e : ∀ d, sg * (cc d)⁻¹ * sg = cc (!d) := fun d ↦ by
    rw [cc_inv]; simp only [mul_assoc]; rw [sg_mul_sg, mul_one, ← mul_assoc, sg_mul_sg, one_mul]
  induction h with
  | one d => rw [e]; exact .one _
  | @cons d μ _ ih =>
    have : sg * (cc d * μ)⁻¹ * sg = sg * μ⁻¹ * sg * (sg * (cc d)⁻¹ * sg) := by
      rw [mul_inv_rev]; simp only [mul_assoc]; rw [← mul_assoc sg sg, sg_mul_sg, one_mul]
    rw [this, e]; exact ih.snoc _

/-- An element of `Bd` is a positive word or the reverse of one. -/
lemma pos_or {δ : Lam} (h : δ ∈ Bd) : Pos δ ∨ Pos (δ * sg) := by
  have key : ∀ n, ∀ δ ∈ Bd, nrm δ ≤ n → Pos δ ∨ Pos (δ * sg) := by
    intro n
    induction n with
    | zero => intro δ h hn; rcases bd_cases h with h | h <;> omega
    | succ n ih =>
      intro δ h hn
      obtain ⟨d, h1, h2⟩ : ∃ d, Cl ((cc d)⁻¹ * δ) ∧ nrm ((cc d)⁻¹ * δ) < nrm δ := by
        rcases bd_cases h with h | h
        exacts [⟨true, h⟩, ⟨false, h⟩]
      have e : δ = cc d * ((cc d)⁻¹ * δ) := (mul_inv_cancel_left _ _).symm
      rcases h1 with h1 | h1 | h1
      · rw [h1, mul_one] at e; rw [e]; exact Or.inl (.one d)
      · rw [h1] at e; rw [e, mul_assoc, sg_mul_sg, mul_one]; exact Or.inr (.one d)
      · rw [e]
        rcases ih _ h1 (by omega) with h | h
        · exact Or.inl (.cons d h)
        · right; rw [mul_assoc]; exact .cons d h
  exact key _ δ h le_rfl

lemma cc_sg_cc_cl (d e : Bool) : Cl (cc d * sg * cc e) := by
  by_cases h : e = d
  · subst h
    have := cc_sg_cc (!e)
    rw [Bool.not_not] at this
    rw [this, ← mul_one (cc _)]; exact .of_mem (cc_mul_mem _ cl_one)
  · have : e = !d := by cases e <;> cases d <;> simp_all
    rw [this, cc_sg_not]; exact cl_sg

/-- A neighbour of a bridge beyond `1` is `1` or beyond `1`. -/
lemma cl_child {β : Lam} (h : β ∈ Bd) (e : Bool) : Cl (β * cc e) := by
  rcases pos_or h with h | h
  · refine .of_mem (h.mul_mem ?_)
    have := cc_mul_mem e cl_one; rw [mul_one] at this; exact .of_mem this
  · have key : ∀ {μ}, Pos μ → Cl (μ * sg * cc e) := by
      intro μ h
      induction h with
      | one d => exact cc_sg_cc_cl d e
      | cons d _ ih => rw [mul_assoc, mul_assoc]; rw [mul_assoc] at ih; exact .of_mem (cc_mul_mem d ih)
    have := key h
    rwa [mul_assoc β, sg_mul_sg, mul_one] at this

/-- If two directed bridges point away from each other then the parts beyond them are disjoint. -/
lemma beyond_disjoint {s t μ ν : Lam} (h1 : s⁻¹ * t ∉ Bd) (h2 : t⁻¹ * s ∉ Bd) (h3 : t ≠ s)
    (h4 : t ≠ s * sg) (hμ : μ ∈ Bd) (hν : ν ∈ Bd) : s * μ ≠ t * ν := by
  intro e
  have h5 : sg * (s⁻¹ * t) ∈ Bd := by
    rcases trichotomy (s⁻¹ * t) with h | h | h | h
    · exact (h3 (inv_mul_eq_one.1 h).symm).elim
    · exact (h4 (inv_mul_eq_iff_eq_mul.1 h)).elim
    · exact (h1 h).elim
    · exact h
  have h6 : μ = s⁻¹ * t * ν := by rw [mul_assoc, ← e, inv_mul_cancel_left]
  have h7 : sg * μ = sg * (s⁻¹ * t) * ν := by rw [h6]; simp only [mul_assoc]
  rcases pos_or h5 with h | h
  · exact sg_mul_notMem hμ (h7 ▸ h.mul_mem (.of_mem hν))
  · have h8 := h.inv.mem
    have e8 : sg * (sg * (s⁻¹ * t) * sg)⁻¹ * sg = t⁻¹ * s := by
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, sg_inv, inv_inv, ← mul_assoc, sg_mul_sg, one_mul,
        mul_assoc, sg_mul_sg, mul_one]
    exact h2 (e8 ▸ h8)

/-! ## Exits -/

variable {B : Type} [Group B]

/-- The bridges with an endpoint in the image of `W` under the retraction to a sheet. -/
def RH (W : Finset (Gam B)) : Set Lam := {μ | ∃ y ∈ W, y.right = μ ∨ y.right = μ * sg}

/-- The exits of `W`, directed away from the polygons. -/
def Exits (W : Finset (Gam B)) : Set (Gam B) :=
  {x | (∃ y ∈ W, y.left = x.left) ∧ x.right ∉ RH W ∧ ∃ d, x.right * sg * cc d ∈ RH W}

lemma RH_mul_sg {W : Finset (Gam B)} {μ : Lam} : μ * sg ∈ RH W ↔ μ ∈ RH W := by
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [mul_assoc, sg_mul_sg, mul_one]; exact or_comm

lemma RH_finite (W : Finset (Gam B)) : (RH W).Finite := by
  refine ((W.finite_toSet.image fun y ↦ y.right).union
    (W.finite_toSet.image fun y ↦ y.right * sg)).subset ?_
  rintro μ ⟨y, hy, rfl | h⟩
  · exact Or.inl ⟨y, hy, rfl⟩
  · exact Or.inr ⟨y, hy, by dsimp only; rw [h, mul_assoc, sg_mul_sg, mul_one]⟩

/-- The sets of vertices that contain `W` and are closed in `W`. -/
lemma conn_induction {W : Finset (Gam B)} (hW : ((Gr B).induce (W : Set (Gam B))).Connected)
    {P : Gam B → Prop} (h : ∀ a ∈ W, ∀ b ∈ W, (Gr B).Adj a b → P a → P b) {a b : Gam B} (ha : a ∈ W)
    (hb : b ∈ W) (hP : P a) : P b :=
  reach_induction (P := fun y : (W : Set (Gam B)) ↦ P y)
    (fun c d hcd hc ↦ h c c.2 d d.2 hcd hc) (hW.preconnected ⟨a, ha⟩ ⟨b, hb⟩) hP

/-- The whole image of `W` is on the inner side of an exit. -/
lemma exit_notMem {W : Finset (Gam B)} (hW : ((Gr B).induce (W : Set (Gam B))).Connected)
    {x : Gam B} (hx : x ∈ Exits W) {μ : Lam} (hμ : μ ∈ RH W) : x.right⁻¹ * μ ∉ Bd := by
  obtain ⟨-, h1, d, h2⟩ := hx
  have hsb : ∀ {ν}, x.right⁻¹ * ν ∈ Bd → x.right⁻¹ * (ν * sg) ∈ Bd := fun h ↦ by
    rw [← mul_assoc]; exact mul_sg_mem_Bd h
  -- the vertices of `W` beyond `x` are closed in `W`
  have hstep : ∀ a ∈ W, ∀ b ∈ W, (Gr B).Adj a b → x.right⁻¹ * a.right ∈ Bd →
      x.right⁻¹ * b.right ∈ Bd := by
    intro a ha b hb hab h
    rcases gr_adj.1 hab with ⟨-, g, n, c, hs, e⟩ | rfl
    · have hn : n = 0 ∨ n = 1 ∨ n = -1 := by
        rcases hs with ⟨-, h⟩ | ⟨h, -⟩
        exacts [h, Or.inl h]
      have e : b.right = a.right * gm ^ n := by
        rw [← mul_av_right a g n c, ← e, mul_inv_cancel_left]
      rw [e, ← mul_assoc]
      have hbW : x.right⁻¹ * a.right * gm ^ n ≠ 1 := fun h' ↦ h1 ⟨b, hb, Or.inl (by
        rw [e]; rw [mul_assoc, inv_mul_eq_one] at h'; exact h'.symm)⟩
      have hbW' : x.right⁻¹ * a.right * gm ^ n ≠ sg := fun h' ↦ h1 ⟨b, hb, Or.inr (by
        rw [e]; rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h'; exact h')⟩
      rcases fr_or h with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
      · exact h n
      · rw [h, ← zpow_add] at hbW ⊢
        rw [zpow_mem_Bd]
        by_contra hk'
        refine hbW ?_
        rw [show k + n = 0 by omega, zpow_zero]
      · rw [h, mul_assoc, ← zpow_add] at hbW' ⊢
        rw [sg_zpow_mem_Bd]
        by_contra hk'
        refine hbW' ?_
        rw [show k + n = 0 by omega, zpow_zero, mul_one]
    · exact hsb h
  have h3 : ∀ {ν}, x.right⁻¹ * ν ∈ Bd → ν ∈ RH W → ∃ y ∈ W, x.right⁻¹ * y.right ∈ Bd := by
    rintro ν hν ⟨y, hy, h | h⟩
    · exact ⟨y, hy, h ▸ hν⟩
    · exact ⟨y, hy, h ▸ hsb hν⟩
  intro hcon
  obtain ⟨y, hy, hy'⟩ := h3 hcon hμ
  obtain ⟨z, hz, hz'⟩ := h2
  have h4 := conn_induction hW hstep hy hz hy'
  have h5 : x.right⁻¹ * (x.right * sg * cc d) ∈ Bd := by
    rcases hz' with h | h
    · rwa [h] at h4
    · rw [h] at h4
      have := hsb h4
      rwa [mul_assoc (x.right * sg * cc d), sg_mul_sg, mul_one] at this
  rw [mul_assoc, inv_mul_cancel_left] at h5
  have := cc_mul_mem d cl_one
  rw [mul_one] at this
  exact sg_mul_notMem this h5

/-- The first claim in the proof of **Lemma 10**. -/
lemma notMem_Fresh_of_mem {W : Finset (Gam B)}
    (hW : ((Gr B).induce (W : Set (Gam B))).Connected) {x y : Gam B} (hx : x ∈ Exits W)
    (hy : y ∈ W) : y ∉ Fresh x := by
  have hl : ∀ v ∈ W, v.left = x.left → v ∉ Fresh x := by
    intro v hv hvl h
    obtain ⟨μ, rfl⟩ : ∃ μ, v = mv x μ := ⟨_, eq_mv hvl⟩
    refine exit_notMem hW hx ⟨_, hv, Or.inl rfl⟩ ?_
    rw [mv_right, inv_mul_cancel_left]; exact (mem_Fresh_mv.1 h).mem
  obtain ⟨z, hz, hz'⟩ := hx.1
  refine conn_induction hW (P := fun v ↦ v ∉ Fresh x) ?_ hz hy (hl z hz hz')
  intro a ha b hb hab h
  rcases gr_adj.1 hab with h' | rfl
  · exact fun h'' ↦ h ((Fresh_congr (fc_eq_of_SA h')).2 h'')
  · by_cases hal : a.left = x.left
    · exact hl _ hb ((brg_left a).trans hal)
    · rintro ⟨μ, h1, h2⟩
      exact h ⟨μ, h1, by rw [← h2, lab_mul_brg hal]⟩

lemma exits_same {W : Finset (Gam B)} (hW : ((Gr B).induce (W : Set (Gam B))).Connected)
    {x x' : Gam B} (hx : x ∈ Exits W) (hx' : x' ∈ Exits W) :
    x.right⁻¹ * x'.right ∉ Bd ∧ x'.right ≠ x.right * sg := by
  obtain ⟨-, h1, d, h2⟩ := hx'
  constructor
  · intro h
    have h3 := cl_child (mul_sg_mem_Bd h) d
    have e : x.right⁻¹ * x'.right * sg * cc d = x.right⁻¹ * (x'.right * sg * cc d) := by
      simp only [mul_assoc]
    rw [e] at h3
    rcases h3 with h3 | h3 | h3
    · rw [inv_mul_eq_one] at h3
      exact hx.2.1 (h3 ▸ h2)
    · rw [inv_mul_eq_iff_eq_mul] at h3
      rw [h3] at h2
      exact hx.2.1 (RH_mul_sg.1 h2)
    · exact exit_notMem hW hx h2 h3
  · intro h
    rw [h, mul_assoc x.right, sg_mul_sg, mul_one] at h2
    refine exit_notMem hW hx h2 ?_
    rw [inv_mul_cancel_left, ← mul_one (cc d)]; exact cc_mul_mem d cl_one

lemma Fresh_sheet {x v v' : Gam B} (h : v.left = v'.left) (h' : v'.left ≠ x.left) :
    v ∈ Fresh x ↔ v' ∈ Fresh x := by
  refine exists_congr fun μ ↦ ?_
  rw [lab_sheet h h']

/-- **Lemma 10.** Different exits of `W` satisfy the hypotheses of Lemma 6. -/
theorem exits_Fresh {W : Finset (Gam B)} (hW : ((Gr B).induce (W : Set (Gam B))).Connected)
    {x x' : Gam B} (hx : x ∈ Exits W) (hx' : x' ∈ Exits W) (hne : x ≠ x') :
    Disjoint (Fresh x) (Fresh x') ∧ x ∉ Fresh x' ∧ x * brg ∉ Fresh x' := by
  by_cases hl : x.left = x'.left
  · obtain ⟨h1, h2⟩ := exits_same hW hx hx'
    obtain ⟨h1', -⟩ := exits_same hW hx' hx
    have hne' : x'.right ≠ x.right := fun h ↦ hne (SemidirectProduct.ext hl h.symm)
    have hc : ∀ {y}, y ∈ Fresh x' → y.left = x'.left → x'.right⁻¹ * y.right ∈ Bd := by
      intro y hy hyl
      rw [eq_mv hyl] at hy
      exact (mem_Fresh_mv.1 hy).mem
    refine ⟨disjoint_left.2 ?_, fun h ↦ h1' (hc h hl), fun h ↦ ?_⟩
    · rintro v ⟨μ, hμ, e⟩ ⟨ν, hν, e'⟩
      rw [hl, e'] at e
      obtain ⟨k, hk⟩ := cu_eq.1 e
      rw [mul_assoc x'.right] at hk
      exact beyond_disjoint h1 h1' hne' h2 hμ.mem (hν k) hk
    · have h3 := mul_sg_mem_Bd (hc h ((brg_left x).trans hl))
      rw [mul_brg_right, ← mul_assoc, mul_assoc (x'.right⁻¹ * x.right), sg_mul_sg, mul_one] at h3
      exact h1' h3
  · obtain ⟨y, hy, hyl⟩ := hx.1
    obtain ⟨y', hy', hyl'⟩ := hx'.1
    have n1 : x ∉ Fresh x' := fun h ↦
      notMem_Fresh_of_mem hW hx' hy ((Fresh_sheet hyl hl).2 h)
    have n2 : x' ∉ Fresh x := fun h ↦
      notMem_Fresh_of_mem hW hx hy' ((Fresh_sheet hyl' (Ne.symm hl)).2 h)
    refine ⟨disjoint_left.2 fun v hv hv' ↦ n1 ?_, n1, fun h ↦ n1 ?_⟩
    · obtain ⟨μ, hμ, e⟩ := hv
      have h1 : lab x.left v ≠ lab x.left x' := fun h ↦ n2 ⟨μ, hμ, by rw [← h, e]⟩
      have h2 := lab_other hl rfl rfl h1
      obtain ⟨ν, hν, e'⟩ := hv'
      exact ⟨ν, hν, by rw [← h2, e']⟩
    · exact (Fresh_sheet (brg_left x) hl).1 h

end MinimalSpanningForests
