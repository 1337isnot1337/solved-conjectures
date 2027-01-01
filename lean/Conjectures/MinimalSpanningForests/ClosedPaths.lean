import Conjectures.MinimalSpanningForests.UpperBound

/-!
# Separating paths of closed bridges

A two-sided infinite path of closed bridges in the dual tree separates the two sides of `G[p]`. For
`p < 1 / 2` there is an infinite path of closed bridges beyond a given bridge with probability at
least `(1 - 2 p) / (1 - p) ^ 2`. Both facts are used for the lower bound in Lemma 4 (d).
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B] {p : ℝ}

/-! ## Separation by a path of closed bridges -/

/-- The side of a vertex. The function `side` gives the sides of the cusps of the sheet of `x`. -/
def sd (x : Gam B) (side : Lam → Prop) (v : Gam B) : Prop :=
  ∃ μ, lab x.left v = cu (x.right * μ) ∧ side μ

lemma side_congr {side : Lam → Prop} (h : ∀ μ, side (μ * gm) ↔ side μ) {μ ν : Lam}
    (hc : cu μ = cu ν) : side μ ↔ side ν := by
  obtain ⟨k, rfl⟩ := cu_eq.1 hc
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, mul_one]
  | succ n ih => rw [zpow_add_one, ← mul_assoc, h]; exact ih (cu_mul_zpow _ _).symm
  | pred n ih =>
    rw [zpow_sub_one, ← mul_assoc, ← h (μ * gm ^ (-(n : ℤ)) * gm⁻¹), inv_mul_cancel_right]
    exact ih (cu_mul_zpow _ _).symm

lemma sd_iff (x : Gam B) {side : Lam → Prop} (h : ∀ μ, side (μ * gm) ↔ side μ) {v : Gam B}
    {μ : Lam} (hv : lab x.left v = cu (x.right * μ)) : sd x side v ↔ side μ := by
  refine ⟨fun ⟨ν, h1, h2⟩ ↦ ?_, fun h' ↦ ⟨μ, hv, h'⟩⟩
  rw [hv, cu_mul_left] at h1
  exact (side_congr h h1).2 h2

lemma sd_mv (x : Gam B) {side : Lam → Prop} (h : ∀ μ, side (μ * gm) ↔ side μ) (μ : Lam) :
    sd x side (mv x μ) ↔ side μ := sd_iff x h (lab_mv x μ)

/-- Edges of `G` between the two sides are bridges of the path. -/
lemma sd_adj (x : Gam B) {side : Lam → Prop} (h : ∀ μ, side (μ * gm) ↔ side μ) {u v : Gam B}
    (huv : (Gr B).Adj u v) :
    (sd x side u ↔ sd x side v) ∨ ∃ μ, u = mv x μ ∧ v = u * brg ∧ ¬ (side (μ * sg) ↔ side μ) := by
  rcases gr_adj.1 huv with h' | rfl
  · left; unfold sd; rw [lab_fc _ (fc_eq_of_SA h')]
  · by_cases hl : u.left = x.left
    · obtain ⟨μ, rfl⟩ : ∃ μ, u = mv x μ := ⟨_, eq_mv hl⟩
      by_cases hs : side (μ * sg) ↔ side μ
      · left; rw [mul_brg_eq, mv_mv, sd_mv x h, sd_mv x h, hs]
      · exact Or.inr ⟨μ, rfl, rfl, hs⟩
    · left; unfold sd; rw [lab_mul_brg hl]

/-- No open path joins the two sides of a path of closed bridges. -/
lemma sd_reachable (x : Gam B) {side : Lam → Prop} (h : ∀ μ, side (μ * gm) ↔ side μ) {ω : Om B}
    (hc : ∀ μ, ¬ (side (μ * sg) ↔ side μ) → p < (ω (bE (mv x μ)) : ℝ)) {u v : Gam B}
    (huv : (openGraph ω p).Reachable u v) : sd x side u ↔ sd x side v := by
  refine reach_induction (P := fun v ↦ sd x side u ↔ sd x side v) (fun a b hab ha ↦ ?_) huv .rfl
  rcases sd_adj x h hab.1 with h' | ⟨μ, rfl, rfl, hs⟩
  · exact ha.trans h'
  · exact ((hc μ hs).not_ge hab.2).elim

/-! ## Infinite paths of closed bridges -/

/-- There is a path of `n` closed bridges beyond `y`. -/
def Surv (ω : Om B) (p : ℝ) : ℕ → Gam B → Prop
  | 0, _ => True
  | n + 1, y => ∃ d, p < (ω (bE (mv y (cc d))) : ℝ) ∧ Surv ω p n (mv y (cc d))

lemma Surv.anti {ω : Om B} {n : ℕ} : ∀ {y : Gam B}, Surv ω p (n + 1) y → Surv ω p n y := by
  induction n with
  | zero => exact fun _ ↦ trivial
  | succ n ih => rintro y ⟨d, h1, h2⟩; exact ⟨d, h1, ih h2⟩

lemma Surv.exists_child {ω : Om B} {y : Gam B} (h : ∀ n, Surv ω p n y) :
    ∃ d, p < (ω (bE (mv y (cc d))) : ℝ) ∧ ∀ n, Surv ω p n (mv y (cc d)) := by
  have hanti : ∀ {y : Gam B} {m n}, m ≤ n → Surv ω p n y → Surv ω p m y := by
    intro y m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact id
    | succ n _ ih => exact fun h ↦ ih h.anti
  by_contra hcon
  push Not at hcon
  have hA : ∀ d, ∃ n, ¬ (p < (ω (bE (mv y (cc d))) : ℝ) ∧ Surv ω p n (mv y (cc d))) := by
    intro d
    by_cases hd : p < (ω (bE (mv y (cc d))) : ℝ)
    · obtain ⟨n, hn⟩ := hcon d hd; exact ⟨n, fun h ↦ hn h.2⟩
    · exact ⟨0, fun h ↦ hd h.1⟩
  choose N hN using hA
  obtain ⟨d, h1, h2⟩ := h (max (N true) (N false) + 1)
  refine hN d ⟨h1, hanti ?_ h2⟩
  cases d
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- If there are arbitrarily long paths of closed bridges then there is an infinite one. -/
lemma Surv.exists_path {ω : Om B} {y : Gam B} (h : ∀ n, Surv ω p n y) :
    ∃ f : ℕ → Bool, ∀ n, p < (ω (bE (mv y (wd f (n + 1)))) : ℝ) := by
  have hstep : ∀ μ : Lam, ∃ d, (∀ n, Surv ω p n (mv y μ)) →
      p < (ω (bE (mv y (μ * cc d))) : ℝ) ∧ ∀ n, Surv ω p n (mv y (μ * cc d)) := by
    intro μ
    by_cases hμ : ∀ n, Surv ω p n (mv y μ)
    · obtain ⟨d, hd⟩ := Surv.exists_child hμ
      rw [mv_mv] at hd; exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨true, fun h ↦ (hμ h).elim⟩
  choose D hD using hstep
  let g : ℕ → Lam := fun n ↦ Nat.rec 1 (fun _ μ ↦ μ * cc (D μ)) n
  have hg : ∀ n, g n = wd (fun n ↦ D (g n)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change g n * cc (D (g n)) = wd (fun n ↦ D (g n)) n * cc (D (g n))
      rw [← ih]
  have hS : ∀ n, ∀ m, Surv ω p m (mv y (g n)) := by
    intro n
    induction n with
    | zero => change ∀ m, Surv ω p m (mv y 1); rw [mv_one]; exact h
    | succ n ih => exact (hD _ ih).2
  refine ⟨fun n ↦ D (g n), fun n ↦ ?_⟩
  rw [← hg]; exact (hD _ (hS n)).1

/-- The bridges of the sheet of `y` with coordinates in `S`. -/
def bs (y : Gam B) (S : Set Lam) : Set (Gr B).edgeSet := (fun μ ↦ bE (mv y μ)) '' S

lemma bE_mv_inj {y : Gam B} {μ ν : Lam} (h : (bE (mv y μ) : (Gr B).edgeSet) = bE (mv y ν)) :
    μ = ν ∨ μ = ν * sg := by
  have h : s(mv y μ, mv y μ * brg) = s(mv y ν, mv y ν * brg) := congrArg Subtype.val h
  rw [mul_brg_eq, mul_brg_eq, mv_mv, mv_mv] at h
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl (mv_inj.1 h)
  · exact Or.inr (mv_inj.1 h)

lemma bs_disjoint (y : Gam B) {S T : Set Lam} (h : ∀ μ ∈ S, ∀ ν ∈ T, μ ≠ ν)
    (hT : ∀ ν ∈ T, ν * sg ∈ T) : Disjoint (bs y S) (bs y T) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨μ, hμ, rfl⟩ ⟨ν, hν, he⟩
  rcases bE_mv_inj he.symm with h' | h'
  · exact h μ hμ ν hν h'
  · exact h μ hμ _ (hT ν hν) h'

lemma bs_mv (y : Gam B) (μ : Lam) (S : Set Lam) : bs (mv y μ) S = bs y ((μ * ·) '' S) := by
  unfold bs; rw [image_image]; simp only [mv_mv]

lemma closed_dependsOn (x : Gam B) :
    DependsOn (· ∈ {ω : Om B | p < (ω (bE x) : ℝ)}) {bE x} := fun ω ω' h ↦ by
  change (p < (ω _ : ℝ)) = (p < (ω' _ : ℝ)); rw [h _ rfl]

lemma Surv_dependsOn (n : ℕ) : ∀ y : Gam B, DependsOn (· ∈ {ω : Om B | Surv ω p n y}) (bs y Bd) := by
  induction n with
  | zero => exact fun _ _ _ _ ↦ rfl
  | succ n ih =>
    intro y ω ω' h
    refine propext (exists_congr fun d ↦ and_congr ?_ ?_)
    · rw [h _ ⟨cc d, ?_, rfl⟩]
      have := cc_mul_mem d cl_one; rwa [mul_one] at this
    · refine (ih (mv y (cc d)) fun e he ↦ h e ?_).to_iff
      rw [bs_mv] at he
      refine image_mono ?_ he
      rintro _ ⟨μ, hμ, rfl⟩; exact cc_mul_mem d (.of_mem hμ)

lemma measurableSet_Surv [Finite B] (n : ℕ) :
    ∀ y : Gam B, MeasurableSet {ω : Om B | Surv ω p n y} := by
  induction n with
  | zero => intro y; exact .univ
  | succ n ih =>
    intro y
    have : {ω : Om B | Surv ω p (n + 1) y} = ⋃ d, {ω | p < (ω (bE (mv y (cc d))) : ℝ)} ∩
        {ω | Surv ω p n (mv y (cc d))} := by ext; simp [Surv]
    rw [this]; exact .iUnion fun d ↦ (measurableSet_closed _).inter (ih _)

/-- The product formula in terms of real numbers. -/
lemma real_inter {S T : Set (Gr B).edgeSet} (hST : Disjoint S T) {E F : Set (Om B)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hES : DependsOn (· ∈ E) S)
    (hFT : DependsOn (· ∈ F) T) :
    (law (Gr B)).real (E ∩ F) = (law (Gr B)).real E * (law (Gr B)).real F := by
  have := measure_inter_of_disjoint (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
    hST hE hF hES hFT
  change law (Gr B) _ = law (Gr B) _ * law (Gr B) _ at this
  rw [measureReal_def, this, ENNReal.toReal_mul]; rfl

lemma real_closed (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : (Gr B).edgeSet) :
    (law (Gr B)).real {ω | p < (ω e : ℝ)} = 1 - p := by
  have := law_closed (G := Gr B) h0 h1 {e}
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
  rw [measureReal_def, this, ENNReal.toReal_ofReal (by linarith)]

/-- The bound for the probability of an infinite path of closed bridges. -/
noncomputable def surv (p : ℝ) : ℝ := (1 - 2 * p) / (1 - p) ^ 2

section Fin

variable [Finite B]

/-- A closed bridge with a path of `n` closed bridges beyond it. -/
lemma real_closed_Surv (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (y : Gam B) :
    (law (Gr B)).real ({ω | p < (ω (bE y) : ℝ)} ∩ {ω | Surv ω p n y}) =
      (1 - p) * (law (Gr B)).real {ω : Om B | Surv ω p n y} := by
  rw [real_inter (S := {bE y}) (T := bs y Bd) ?_ (measurableSet_closed _) (measurableSet_Surv n y)
    (closed_dependsOn y) (Surv_dependsOn n y), real_closed h0 h1]
  rw [disjoint_singleton_left]
  rintro ⟨μ, hμ, h⟩
  nth_rewrite 2 [← mv_one y] at h
  rcases bE_mv_inj h with rfl | h
  · exact one_notMem_Bd hμ
  · rw [one_mul] at h; rw [h] at hμ; exact sg_notMem_Bd hμ

lemma Surv_real_ge (h0 : 0 ≤ p) (h1 : p < 1 / 2) (n : ℕ) :
    ∀ y : Gam B, surv p ≤ (law (Gr B)).real {ω : Om B | Surv ω p n y} := by
  have hq : (0 : ℝ) < (1 - p) ^ 2 := by have : 0 < 1 - p := by linarith
                                        positivity
  induction n with
  | zero =>
    intro y
    have : {ω : Om B | Surv ω p 0 y} = univ := rfl
    rw [this, probReal_univ, surv, div_le_one hq]; nlinarith
  | succ n ih =>
    intro y
    let A : Bool → Set (Om B) := fun d ↦ {ω | p < (ω (bE (mv y (cc d))) : ℝ)} ∩
      {ω | Surv ω p n (mv y (cc d))}
    have hAm : ∀ d, MeasurableSet (A d) := fun d ↦
      (measurableSet_closed _).inter (measurableSet_Surv n _)
    have hAd : ∀ d, DependsOn (· ∈ A d) (bs y ((cc d * ·) '' {ν | Cl ν})) := by
      intro d ω ω' h
      refine propext (and_congr ?_ ?_)
      · refine (closed_dependsOn (mv y (cc d)) fun e he ↦ h e ?_).to_iff
        rw [mem_singleton_iff.1 he]
        exact ⟨cc d, ⟨1, cl_one, mul_one _⟩, rfl⟩
      · refine (Surv_dependsOn n (mv y (cc d)) fun e he ↦ h e ?_).to_iff
        rw [bs_mv] at he
        exact image_mono (image_mono fun _ h ↦ Cl.of_mem h) he
    have hA : ∀ d, (1 - p) * surv p ≤ (law (Gr B)).real (A d) := by
      intro d
      rw [real_closed_Surv h0 (by linarith)]
      exact mul_le_mul_of_nonneg_left (ih _) (by linarith)
    have hind := real_inter (bs_disjoint y (S := (cc true * ·) '' {ν | Cl ν})
      (T := (cc false * ·) '' {ν | Cl ν})
      (by rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩; exact cc_ne true hμ hν)
      (by rintro _ ⟨ν, hν, rfl⟩; exact ⟨_, Cl.mul_sg hν, (mul_assoc _ _ _).symm⟩))
      (hAm true) (hAm false) (hAd true) (hAd false)
    have e : {ω : Om B | Surv ω p (n + 1) y} = A true ∪ A false := by
      ext ω
      constructor
      · rintro ⟨d, hd⟩
        cases d
        exacts [Or.inr hd, Or.inl hd]
      · rintro (h | h)
        exacts [⟨_, h⟩, ⟨_, h⟩]
    have hu := measureReal_union_add_inter (μ := law (Gr B)) (s := A true) (hAm false)
    rw [hind] at hu
    rw [e]
    have b1 : (law (Gr B)).real (A true) ≤ 1 := measureReal_le_one
    have b2 : (law (Gr B)).real (A false) ≤ 1 := measureReal_le_one
    have a1 := hA true
    have a2 := hA false
    have hs : (1 - p) * surv p ≤ 1 := a1.trans b1
    have key : 2 * ((1 - p) * surv p) - ((1 - p) * surv p) ^ 2 = surv p := by
      have : (1 - p) ≠ 0 := by linarith
      unfold surv; field_simp; ring
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b2), mul_nonneg (sub_nonneg.2 a2)
      (sub_nonneg.2 hs)]

/-- The event that the bridge of `y` is closed and there is an infinite path of closed bridges
beyond `y`. -/
def SI (p : ℝ) (y : Gam B) : Set (Om B) := {ω | p < (ω (bE y) : ℝ) ∧ ∀ n, Surv ω p n y}

lemma SI_real_ge (h0 : 0 ≤ p) (h1 : p < 1 / 2) (y : Gam B) :
    (1 - p) * surv p ≤ (law (Gr B)).real (SI p y) := by
  have e : SI p y = ⋂ n, {ω | p < (ω (bE y) : ℝ)} ∩ {ω | Surv ω p n y} := by
    ext ω; simp [SI, forall_and]
  have hanti : Antitone fun n ↦ {ω : Om B | p < (ω (bE y) : ℝ)} ∩ {ω | Surv ω p n y} :=
    antitone_nat_of_succ_le fun n ω h ↦ ⟨h.1, Surv.anti h.2⟩
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (μ := law (Gr B))
    (fun n ↦ ((measurableSet_closed (bE y)).inter (measurableSet_Surv n y)).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩)
  rw [e]
  refine ge_of_tendsto' hlim fun n ↦ ?_
  change _ ≤ (law (Gr B)).real ({ω | p < (ω (bE y) : ℝ)} ∩ {ω | Surv ω p n y})
  rw [real_closed_Surv h0 (by linarith)]
  exact mul_le_mul_of_nonneg_left (Surv_real_ge h0 h1 n y) (by linarith)

end Fin

lemma SI_dependsOn (y : Gam B) : DependsOn (· ∈ SI p y) (bs y {ν | Cl ν}) := by
  intro ω ω' h
  refine propext (and_congr ?_ (forall_congr' fun n ↦ ?_))
  · refine (closed_dependsOn y fun e he ↦ h e ?_).to_iff
    rw [mem_singleton_iff.1 he]; exact ⟨1, cl_one, by dsimp only; rw [mv_one]⟩
  · exact (Surv_dependsOn n y fun e he ↦ h e (image_mono (fun _ h ↦ Cl.of_mem h) he)).to_iff

lemma measurableSet_SI [Finite B] (y : Gam B) : MeasurableSet (SI p y) := by
  have e : SI p y = {ω | p < (ω (bE y) : ℝ)} ∩ ⋂ n, {ω | Surv ω p n y} := by
    ext ω; simp [SI]
  rw [e]; exact (measurableSet_closed _).inter (.iInter fun n ↦ measurableSet_Surv n y)

end MinimalSpanningForests
