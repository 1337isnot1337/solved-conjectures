import Conjectures.UniquenessThresholdSpanningTrees.Cross

/-!
# Chains of bad vertices and weak nodes

The face is `A`. Its edges in the complexes of the sheets `a Λ` are the nodes `nd t a`, which are the
cosets `a ⟨η⟩` and `a ⟨η'⟩`. A node is weak if one of its endpoints in `A` is bad, or if the edge is
closed, or if one of its endpoints in the other face is bad, or if the other face can be crossed
without touching its large cluster.

The theorem `chain` is the deterministic part of Lemma 8: a cluster in the bush of `A` that does not
contain a vertex of an infinite open `A`-cluster of `A` gives a path in the graph `Hw`, whose vertices
are the bad vertices of `A` and the weak nodes.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (ltr idx idx_one idx_cons idx_ltr fp_induction)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-! ## Nodes -/

/-- The nodes: the cosets of `⟨η⟩` and of `⟨η'⟩` in `A`. -/
abbrev Nod := (t : Bool) × (A ⧸ (aC.comp (ltr t)).range)

/-- The node of type `t` that contains `a`. -/
noncomputable def nd (t : Bool) (a : A) : Nod := ⟨t, QuotientGroup.mk a⟩

lemma nd_mul (t : Bool) (a : A) (v : Z3) : nd t (a * aC (ltr t v)) = nd t a :=
  Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 ⟨v⁻¹, by
    rw [MonoidHom.comp_apply, map_inv, map_inv]; group⟩))

/-- A representative of a node. -/
noncomputable def rp (z : Nod) : A := z.2.out

lemma nd_rp (z : Nod) : nd z.1 (rp z) = z := Sigma.ext rfl (heq_of_eq (Quotient.out_eq' z.2))

lemma rp_nd (t : Bool) (a : A) : ∃ v, rp (nd t a) = a * aC (ltr t v) := by
  have : a⁻¹ * rp (nd t a) ∈ (aC.comp (ltr t)).range :=
    QuotientGroup.eq.1 (Quotient.out_eq' (QuotientGroup.mk a : A ⧸ (aC.comp (ltr t)).range)).symm
  obtain ⟨v, hv⟩ := this
  exact ⟨v, by rw [show aC (ltr t v) = _ from hv, mul_inv_cancel_left]⟩

lemma jL_si (t : Bool) (v : Z3) : jL (ltr t v) * om (si t) = om (si t) * jL (ltr (!t) v) := by
  cases t
  · rw [jL_false, Bool.not_false, jL_true, si, Bool.cond_false, om_neg]; group
  · rw [jL_true, Bool.not_true, jL_false, si, Bool.cond_true, om_neg]; group

lemma sw_comm (t : Bool) (v : Z3) : gA (aC (ltr t v)) * sw t = sw t * gA (aC (ltr (!t) v)) := by
  rw [← gL_jL, ← gL_jL, sw, ← map_mul, ← map_mul, jL_si]

lemma la_gA (a b : A) : la (gA a) (gA b) = ve 1 := by
  have := la_self (gA a) (a⁻¹ * b)
  rwa [← map_mul, mul_inv_cancel_left] at this

lemma la_mul_aC (a : A) (c : C) (x : G) :
    la (gA (a * aC c)) x = (jL c)⁻¹ • la (gA a) x := by
  rw [la, map_mul, mul_inv_rev, mul_assoc, ← gL_jL, ← map_inv, lab_gL_mul]; rfl

lemma la_mul_aC_eq_one {a : A} {c : C} {x : G} :
    la (gA (a * aC c)) x = ve 1 ↔ la (gA a) x = ve 1 := by
  rw [la_mul_aC, inv_smul_eq_iff, smul_ve, mul_one, ← one_mul (jL c), ve_mul_jL]

lemma gA_notMem_Sh {a : A} (ha : a ∉ aC.range) : gA a ∉ Sh := fun ⟨y, hy⟩ ↦ by
  obtain ⟨c, hc, -⟩ := gA_eq_gL hy.symm
  exact ha ⟨c, hc.symm⟩

/-- The sheet `a Λ` is the only sheet of the face in which the vertex `x` is not in the bush of the
face. -/
lemma la_or {a a' : A} (h : a⁻¹ * a' ∉ aC.range) (x : G) :
    la (gA a) x = ve 1 ∨ la (gA a') x = ve 1 := by
  have h' : a'⁻¹ * a ∉ aC.range := fun h1 ↦ h (by
    have := inv_mem h1; rwa [mul_inv_rev, inv_inv] at this)
  have key : ∀ b b' : A, b'⁻¹ * b ∉ aC.range → ∀ y, la (gA b') (gA b * gL y) = ve 1 := by
    intro b b' hb y
    rw [la, ← mul_assoc, ← map_inv, ← map_mul, lab_mul_gL (gA_notMem_Sh hb)]
    have := lab_mul_gA 1 (b'⁻¹ * b)
    rwa [one_mul, ← map_one gL, lab_gL] at this
  have hst : ∀ b : A, ∀ x y, la (gA b) (x * gL y) = la (gA b) x ∨ ∃ z, x = gA b * gL z := by
    intro b x y
    by_cases hx : (gA b)⁻¹ * x ∈ Sh
    · obtain ⟨z, hz⟩ := hx
      exact Or.inr ⟨z, by rw [hz, mul_inv_cancel_left]⟩
    · left; rw [la, ← mul_assoc, lab_mul_gL hx]; rfl
  induction x using g_induction with
  | h1 => left; rw [← map_one gA]; exact la_gA _ _
  | h2 x b ih => rwa [la_mul_gA, la_mul_gA]
  | h3 x y ih =>
    rcases hst a x y with h1 | ⟨z, rfl⟩
    · rcases hst a' x y with h2 | ⟨z, rfl⟩
      · rwa [h1, h2]
      · left; rw [mul_assoc, ← map_mul]; exact key _ _ h _
    · right; rw [mul_assoc, ← map_mul]; exact key _ _ h' _

/-- The bush of the other face of a node. -/
def Bu (z : Nod) : Set G := {x | la (gA (rp z)) x = vv z.1}

lemma vv_smul (t : Bool) (v : Z3) : jL (ltr t v) • vv t = vv t := by
  rw [vv, smul_ve, jL_si, ve_mul_jL]

lemma mem_Bu {t : Bool} {a : A} {x : G} : x ∈ Bu (nd t a) ↔ la (gA a) x = vv t := by
  obtain ⟨v, hv⟩ := rp_nd t a
  change la _ x = vv t ↔ _
  rw [hv, la_mul_aC, inv_smul_eq_iff, vv_smul]

lemma si_inj : ∀ {t t' : Bool}, si t = si t' → t = t' := by unfold si; decide

/-- The bushes of the other faces of different nodes are disjoint. -/
lemma Bu_disjoint {z z' : Nod} (h : z ≠ z') : Disjoint (Bu z) (Bu z') := by
  refine disjoint_left.2 fun x hx hx' ↦ h ?_
  obtain ⟨a, t, rfl⟩ : ∃ a t, z = nd t a := ⟨_, _, (nd_rp z).symm⟩
  obtain ⟨a', t', rfl⟩ : ∃ a t, z' = nd t a := ⟨_, _, (nd_rp z').symm⟩
  rw [mem_Bu] at hx hx'
  by_cases hc : a⁻¹ * a' ∈ aC.range
  · obtain ⟨c, hc⟩ := hc
    obtain rfl : a' = a * aC c := by rw [hc, mul_inv_cancel_left]
    rw [la_mul_aC, hx, inv_smul_eq_iff, vv, vv, smul_ve] at hx'
    have h1 : t = t' := by
      have := ix_of_ve hx'
      rw [ix_mul, ix_jL, ix_om, ix_om, zero_add] at this
      exact si_inj this
    subst h1
    obtain ⟨u, hu⟩ : ∃ u, c = ltr t u := by
      cases t
      · obtain ⟨u, hu⟩ := eq_mul_et hx' (by
          rw [si, Bool.cond_false, mul_assoc, ← om_add, neg_add_cancel, om_zero, mul_one,
            ← one_mul (jL c), ve_mul_jL])
        refine ⟨u, jL_injective ?_⟩
        rw [jL_false, ← mul_left_inj (om (-1))]
        rw [si, Bool.cond_false] at hu
        rw [hu, om_neg]; group
      · obtain ⟨u, hu⟩ := eq_mul_et (x := 1) (y := jL c) (by rw [← one_mul (jL c), ve_mul_jL]) (by
          rw [one_mul]; exact hx')
        exact ⟨u, jL_injective (by rw [hu, one_mul, jL_true])⟩
    rw [hu, nd_mul]
  · rcases la_or hc x with h1 | h1
    · exact (vv_ne t (hx.symm.trans h1)).elim
    · exact (vv_ne t' (hx'.symm.trans h1)).elim

/-! ## Weak nodes -/

/-- The endpoints of the bridges of a node in the face `A`. -/
noncomputable def eF (t : Bool) (a : A) (u : Z3) : G := gA (a * aC (ltr t u))

/-- The endpoints of the bridges of a node in the other face. -/
noncomputable def eG (t : Bool) (a : A) (u : Z3) : G := eF t a u * sw t

lemma eF_mul (t : Bool) (a : A) (v u : Z3) : eF t (a * aC (ltr t v)) u = eF t a (v * u) := by
  rw [eF, eF, map_mul (ltr t), map_mul aC, mul_assoc]

lemma eG_eq (t : Bool) (a : A) (u : Z3) : eG t a u = gA a * sw t * gA (aC (ltr (!t) u)) := by
  rw [eG, eF, map_mul, mul_assoc, sw_comm, mul_assoc]

/-- The node is closed, or has a bad endpoint in the other face, or the other face can be crossed
without touching its large cluster. -/
def Wg (R : ℕ) (p : ℝ) (N : ℕ) (t : Bool) (a : A) : Set (Om R) :=
  {ω | (∀ u, ¬ (openGraph ω p).Adj (eF t a u) (eG t a u)) ∨ (∃ u, ¬ good ω p (eG t a u)) ∨
    ω ∈ CrN R p N (gA a * sw t) (!t)}

/-- The weak nodes. -/
def Wk (R : ℕ) (p : ℝ) (N : ℕ) (t : Bool) (a : A) : Set (Om R) :=
  {ω | (∃ u, ¬ good ω p (eF t a u)) ∨ ω ∈ Wg R p N t a}

lemma Wg_mul (N : ℕ) (t : Bool) (a : A) (v : Z3) :
    Wg R p N t (a * aC (ltr t v)) = Wg R p N t a := by
  ext ω
  have hG : ∀ u, eG t (a * aC (ltr t v)) u = eG t a (v * u) := fun u ↦ by rw [eG, eF_mul]; rfl
  refine or_congr ?_ (or_congr ?_ ?_)
  · simp only [hG, eF_mul]
    exact (Equiv.mulLeft v).forall_congr_left (p := fun u ↦
      ¬ (openGraph ω p).Adj (eF t a (v * u)) (eG t a (v * u))) |>.trans (by simp)
  · simp only [hG]
    exact (Equiv.mulLeft v).exists_congr_left (p := fun u ↦ ¬ good ω p (eG t a (v * u))) |>.trans
      (by simp)
  · rw [map_mul, mul_assoc, sw_comm, ← mul_assoc, CrN_ltr]

lemma Wk_mul (N : ℕ) (t : Bool) (a : A) (v : Z3) :
    Wk R p N t (a * aC (ltr t v)) = Wk R p N t a := by
  ext ω
  refine or_congr ?_ (by rw [Wg_mul])
  simp only [eF_mul]
  exact (Equiv.mulLeft v).exists_congr_left (p := fun u ↦ ¬ good ω p (eF t a (v * u))) |>.trans
    (by simp)

/-! ## The graph of bad vertices and weak nodes -/

/-- The vertices of the face and the nodes. -/
abbrev VN := A ⊕ Nod

/-- The possible steps of a chain. -/
inductive Lk (R : ℕ) : VN → VN → Prop
  | ed (a s : A) (h : s ∈ Ball R) : Lk R (.inl a) (.inl (a * s))
  | vn (t : Bool) (a : A) : Lk R (.inl a) (.inr (nd t a))
  | nn (t : Bool) (a : A) : Lk R (.inr (nd t a)) (.inr (nd (!t) a))

/-- The vertex is bad, or the node is weak. -/
def EV (R : ℕ) (p : ℝ) (N : ℕ) : VN → Set (Om R)
  | .inl a => {ω | ¬ good ω p (gA a)}
  | .inr z => Wk R p N z.1 (rp z)

lemma EV_nd (N : ℕ) (t : Bool) (a : A) : EV R p N (.inr (nd t a)) = Wk R p N t a := by
  obtain ⟨v, hv⟩ := rp_nd t a
  change Wk R p N t _ = _
  rw [hv, Wk_mul]

/-- The graph of the bad vertices and the weak nodes. -/
def Hw (R : ℕ) (p : ℝ) (N : ℕ) (ω : Om R) : SimpleGraph VN where
  Adj x y := (x ≠ y ∧ (Lk R x y ∨ Lk R y x)) ∧ ω ∈ EV R p N x ∧ ω ∈ EV R p N y
  symm := ⟨fun _ _ ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1.symm, h2.symm⟩, h4, h3⟩⟩
  loopless := ⟨fun _ h ↦ h.1.1 rfl⟩

lemma Hw_of_Lk {N : ℕ} {ω : Om R} {x y : VN} (h : Lk R x y ∨ Lk R y x) (hx : ω ∈ EV R p N x)
    (hy : ω ∈ EV R p N y) : (Hw R p N ω).Reachable x y := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.Adj.reachable ⟨⟨hxy, h⟩, hx, hy⟩

/-- All nodes between two vertices of the same sheet are weak. Then the vertices are joined. -/
lemma jump {N : ℕ} {ω : Om R} {a : A} {c : C} (h1 : ω ∈ EV R p N (.inl a))
    (h2 : ω ∈ EV R p N (.inl (a * aC c)))
    (hw : ∀ π t, pt t π⁻¹ ≠ pt t (π⁻¹ * c) → ω ∈ Wk R p N t (a * aC π)) :
    (Hw R p N ω).Reachable (.inl a) (.inl (a * aC c)) := by
  have key : ∀ w : C, ∀ π, c = π * w → (w ≠ 1 → idx π⁻¹ ≠ idx w) → ∀ z : VN, ω ∈ EV R p N z →
      (z = .inl (a * aC π) ∨ ∃ i, idx w ≠ some i ∧ z = .inr (nd i (a * aC π))) →
      (Hw R p N ω).Reachable z (.inl (a * aC c)) := by
    intro w
    induction w using fp_induction with
    | h1 =>
      intro π hπ _ z hz hzz
      rw [mul_one] at hπ
      subst hπ
      rcases hzz with rfl | ⟨i, -, rfl⟩
      · rfl
      · exact Hw_of_Lk (Or.inr (.vn _ _)) hz h2
    | h2 j m w hm hj ih =>
      intro π hπ hi z hz hzz
      have hne : ltr j m * w ≠ 1 := fun h ↦ by
        have := idx_cons hm hj; rw [h, idx_one] at this; cases this
      have hi := hi hne
      rw [idx_cons hm hj] at hi
      have hW : ω ∈ EV R p N (.inr (nd j (a * aC π))) := by
        rw [EV_nd]
        refine hw π j ?_
        rw [hπ, inv_mul_cancel_left, pt_of_idx hi, pt_ltr_mul, pt_of_idx hj, mul_one]
        exact fun h ↦ hm h.symm
      have hs : (Hw R p N ω).Reachable z (.inr (nd j (a * aC π))) := by
        rcases hzz with rfl | ⟨i, hij, rfl⟩
        · exact Hw_of_Lk (Or.inl (.vn _ _)) hz hW
        · rw [idx_cons hm hj] at hij
          have : j = !i := by
            have : j ≠ i := fun h ↦ hij (by rw [h])
            exact Bool.eq_not.2 this
          rw [this] at hW ⊢
          exact Hw_of_Lk (Or.inl (.nn _ _)) hz hW
      refine hs.trans (ih (π * ltr j m) (by rw [hπ, mul_assoc]) (fun _ ↦ ?_) _ hW
        (Or.inr ⟨j, hj, ?_⟩))
      · rw [mul_inv_rev, ← map_inv, idx_cons (inv_ne_one.2 hm) hi]; exact fun h ↦ hj h.symm
      · rw [map_mul, ← mul_assoc, nd_mul]
  refine key c 1 (one_mul c).symm (fun hc h ↦ hc ?_) _ h1 (Or.inl (by rw [map_one, mul_one]))
  rw [inv_one, idx_one] at h
  exact MinimalSpanningForests.idx_eq_none.1 h.symm

/-- A node whose other face has been crossed is weak. -/
lemma Wk_of_Xd {N n : ℕ} (hn : n ≤ N) {ω : Om R} (hU : Un ω p) {x₀ : G}
    (hK : ∀ u, fc u = fc 1 → good ω p u → ¬ (hb (Sh : Set G)ᶜ ω p).Reachable x₀ u)
    {a : A} (ha : a ∉ aC.range) {t : Bool}
    (hX : Xd R p (fun x ↦ (hb (Sh : Set G)ᶜ ω p).Reachable x₀ x) (gA a) t n ω) :
    ω ∈ Wk R p N t a := by
  rcases hX with h | ⟨x, u, hx, hl, hu, gu, hr⟩
  · exact Or.inr (Or.inr (Or.inr (CrN_mono hn _ _ h)))
  by_contra hcon
  simp only [Wk, Wg, mem_ofPred, not_or, not_exists, not_forall, not_not] at hcon
  obtain ⟨h1, ⟨v, hv⟩, h2, -⟩ := hcon
  have h3 : (hb (Sh : Set G)ᶜ ω p).Reachable x₀ u := hx.trans (hb_restrict (S' := (Sh : Set G)ᶜ) (closed_la _ _)
    (fun y _ (hy : la (gA a) y = vv t) hyS ↦ by
      obtain ⟨z, rfl⟩ := hyS
      refine vv_ne t (hy.symm.trans ?_)
      rw [la, lab_mul_gL (fun h ↦ gA_notMem_Sh ha (by have := inv_mem h; rwa [inv_inv] at this)),
        ← map_inv]
      have := lab_mul_gA 1 a⁻¹
      rwa [one_mul, ← map_one gL, lab_gL] at this) hl hr)
  have h4 : fc (eG t a v) = fc (gA a * sw t) := by rw [eG_eq, fc_mul_gA]
  have h5 := (hU u _ (hu.trans h4.symm) gu (h2 v)).mono (hb_mono (empty_subset (Sh : Set G)ᶜ) ω p)
  have h6 : eF t a v ∉ Sh := gA_notMem_Sh fun h ↦ ha
    ((Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨_, rfl⟩)).1 h)
  have h7 : al R (Sh : Set G)ᶜ (eF t a v) (eG t a v) := by
    cases t
    · have e : eG false a v * wG = eF false a v := by
        rw [eG, sw, si, Bool.cond_false, om_neg, map_inv, wG, inv_mul_cancel_right]
      refine Or.inr (Or.inr ⟨e.symm, fun h ↦ h6 ?_⟩)
      rw [← e]; exact mul_mem h (gL_mem _)
    · exact Or.inr (Or.inl ⟨rfl, h6⟩)
  refine hK _ ?_ (h1 v) ((h3.trans h5).trans (SimpleGraph.Adj.reachable ⟨hv.symm, al_symm h7⟩))
  rw [eF, ← one_mul (gA _), fc_mul_gA]

lemma al_out {x y : G} (h : al R (Sh : Set G)ᶜ x y) :
    ad R x y ∨ ∃ s : ZMod nn, s ≠ 0 ∧ x ∉ Sh ∧ y = x * gL (om s) := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨1, by decide, h, rfl⟩
  · refine Or.inr ⟨-1, by decide, fun h' ↦ h ((Subgroup.mul_mem_cancel_right _ (gL_mem _)).1 h'), ?_⟩
    rw [om_neg, map_inv, wG, mul_inv_cancel_right]

/-- **The deterministic part of Lemma 8.** A cluster in the bush of `A` that contains no vertex of an
infinite open `A`-cluster of `A` gives chains of bad vertices and weak nodes. -/
theorem chain {N n : ℕ} (hn : n ≤ N + 1) {ω : Om R} (hU : Un ω p) {a₀ a : A}
    (hK : ∀ u, fc u = fc 1 → good ω p u → ¬ (hb (Sh : Set G)ᶜ ω p).Reachable (gA a₀) u)
    (hr : Rn (Sh : Set G)ᶜ ω p n (gA a₀) (gA a)) :
    (Hw R p N ω).Reachable (.inl a₀) (.inl a) := by
  let K : G → Prop := fun x ↦ (hb (Sh : Set G)ᶜ ω p).Reachable (gA a₀) x
  have hbad : ∀ b, K (gA b) → ω ∈ EV R p N (.inl b) := fun b hb hg ↦ hK _ (by
    rw [← one_mul (gA b), fc_mul_gA]) hg hb
  have key : ∀ n ≤ N + 1, ∀ y, Rn (Sh : Set G)ᶜ ω p n (gA a₀) y →
      (∃ b, y = gA b ∧ (Hw R p N ω).Reachable (.inl a₀) (.inl b)) ∨
      (∃ b ∉ aC.range, (Hw R p N ω).Reachable (.inl a₀) (.inl b) ∧ K (gA b) ∧
        la (gA b) y ≠ ve 1 ∧ ∃ m, m + 1 ≤ n ∧ ∀ π t, St R p K (gA (b * aC π)) t (pt t π⁻¹) m ω y) := by
    intro n
    induction n with
    | zero => intro _ y hy; exact Or.inl ⟨a₀, (show gA a₀ = y from hy).symm, .rfl⟩
    | succ n ih =>
      intro hn y hy
      rcases hy with hy | ⟨x, hx, hxy⟩
      · refine (ih (by omega) y hy).imp_right ?_
        rintro ⟨b, h1, h2, h3, h4, m, h5, h6⟩
        exact ⟨b, h1, h2, h3, h4, m, by omega, h6⟩
      · have hKx : K x := hx.reachable
        have hKy : K y := hKx.trans hxy.reachable
        rcases ih (by omega) x hx with ⟨b, rfl, h1⟩ | ⟨b, h1, h2, h3, h4, m, h5, h6⟩
        · rcases al_out hxy.2 with ⟨s, hs, -, rfl⟩ | ⟨s, hs, hSh, rfl⟩
          · refine Or.inl ⟨b * s, (map_mul _ _ _).symm, h1.trans ?_⟩
            rw [← map_mul] at hKy
            exact Hw_of_Lk (Or.inl (.ed _ _ hs)) (hbad _ hKx) (hbad _ hKy)
          · right
            have hb : b ∉ aC.range := by
              rintro ⟨c, rfl⟩; exact hSh (by rw [← gL_jL]; exact gL_mem _)
            have e : ∀ π, gA b * gL (om s) = gA (b * aC π) * gL (jL π⁻¹ * om s) := fun π ↦ by
              rw [map_mul, map_mul, gL_jL, map_inv, map_inv, mul_assoc, mul_inv_cancel_left]
            have hl : ∀ π, la (gA (b * aC π)) (gA b * gL (om s)) ≠ ve 1 := fun π h ↦ by
              rw [e π, la_gL] at h
              have := ix_of_ve h
              rw [ix_mul, ix_jL, ix_om, zero_add] at this
              exact hs this
            refine ⟨b, hb, h1, hKx, ?_, 0, by omega, fun π t ↦ ?_⟩
            · have := hl 1; rwa [map_one, mul_one] at this
            · have h3 := hl π
              rw [e π] at h3 ⊢
              exact St.enter (pa_jL t π⁻¹) h3
        · have hxy' : (hb univ ω p).Adj x y := ⟨hxy.1, al_mono (subset_univ _) hxy.2⟩
          have hstep := fun π t ↦ (h6 π t).step (by rwa [Ne, la_mul_aC_eq_one]) hKx hxy'
          by_cases hl : la (gA b) y = ve 1
          · left
            obtain ⟨c, hc⟩ : ∃ c, y = gA (b * aC c) := by
              rcases hstep 1 true with h | ⟨c, hc, -⟩
              · exact (h.1 (la_mul_aC_eq_one.2 hl)).elim
              · exact ⟨c, by rw [hc, map_one, mul_one, map_mul]⟩
            refine ⟨_, hc, h2.trans (jump (hbad _ h3) (hbad _ (hc ▸ hKy)) fun π t hpt ↦ ?_)⟩
            rcases hstep π t with h | ⟨c', hc', h⟩
            · exact (h.1 (la_mul_aC_eq_one.2 hl)).elim
            · have e : c' = π⁻¹ * c := by
                rw [hc, ← map_mul] at hc'
                have := gA_injective hc'
                rw [mul_assoc, mul_right_inj, ← map_mul] at this
                rw [aC_injective this, inv_mul_cancel_left]
              rw [e] at h
              refine Wk_of_Xd (show m + 1 ≤ N by omega) hU hK (fun h' ↦ h1
                ((Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨_, rfl⟩)).1 h'))
                (h.resolve_right fun h' ↦ hpt h'.symm)
          · right
            refine ⟨b, h1, h2, h3, hl, m + 1, by omega, fun π t ↦ ?_⟩
            rcases hstep π t with h | ⟨c, hc, -⟩
            · exact h.2
            · refine (hl ?_).elim
              rw [← la_mul_aC_eq_one (c := π), hc, la_self]
  rcases key n hn _ hr with ⟨b, h1, h2⟩ | ⟨b, -, -, -, h, -⟩
  · rw [gA_injective h1]; exact h2
  · exact (h (la_gA _ _)).elim

end UniquenessThresholdSpanningTrees
