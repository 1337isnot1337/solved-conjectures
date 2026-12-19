import Conjectures.JointWordComparison

/-! Independent cuts on a single circuit of a signed family. Quantitative
bounds require only the change in the observable to be bounded, so the same
argument works for the number of cycles and for bounded statistics. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical Fin.NatCast
noncomputable section

namespace Circuits

variable {I A V C : Type*} [Fintype I] {c : Circuits I A} {target : A → Bool}
  (ht : ∀ a, target (c.flip a) = !target a)
  (b : {a // target a = true}) (g : {a // target a = true} → Perm V)
  {len : I → ℕ} {s : c.Starts} {i : I} {n : ℕ} [NeZero n]

omit [Fintype I] in
private theorem switches_agree {w : Fin n → Bool} {x y z t : Fin n → V}
    (hx : ∀ k, w k = true → x k = z k) (hy : ∀ k, w k = true → y k = t k)
    (k : ℕ) : switches w true x y k = switches w true z t k := by
  induction k with
  | zero => simp [switches]
  | succ k ih =>
    rw [switches,switches,ih]
    split
    · next he => rw [hx _ he,hy _ he]
    · rfl

theorem Roots.align_marks (h : c.Roots len) (hi : s.base i = i) (hn : len i = n) :
    ∃ e : Fin n ↪ I, (∀ k, s.base (e k) = i) ∧ ∀ u v,
      walk ht (change g b u v) i n = walk ht g i n * switches (c.mask (n := n) b i) true
        (sample ht b g s e u) (sample ht b g s e v) n := by
  obtain ⟨e,he⟩ := h.align hn b
  refine ⟨e,?_,?_⟩
  · intro k
    obtain ⟨j,hj⟩ := (he k).2
    rw [hj]
    exact base_walk hi j.val
  · have aux (u : V) (k : Fin n) (hk : c.mask b i k = true) :
        sample ht b g s e u k = marks ht g b s i u k := by
      have hh : c.hit b (c.phase i k) := of_decide_eq_true hk
      rw [sample,Function.comp_apply,(he k).1 hh,lifted_source ht b g s u hh]
      rfl
    intro u v
    rw [h.switched_word ht g b hi hn u v,switches_agree (aux u) (aux v)]

variable [Fintype V]

def actual (i : I) (n : ℕ) (F : Perm V → ℝ) : ℝ :=
  pairMean fun u v => F (walk ht (change g b u v) i n) - F (walk ht g i n)

def reference (i : I) (n : ℕ) [NeZero n] (F : Perm V → ℝ) : ℝ :=
  pairMean (cutChange F (c.mask (n := n) b i) true (walk ht g i n))

omit [Fintype I] in
theorem mean_actual [Fintype A] (i : I) (n : ℕ) (F : Perm V → ℝ) :
    uniformMean (fun f => actual ht b f i n F) = 0 := by
  have h (u v : V) : uniformMean (fun f =>
      F (walk ht (change f b u v) i n) - F (walk ht f i n)) = 0 := by
    rw [mean_sub]
    exact sub_eq_zero.mpr (mean_equiv (Function.Involutive.toPerm _ (change_twice b u v))
      (fun f => F (walk ht f i n)))
  unfold actual pairMean
  rw [mean_comm]
  have he (u : V) : uniformMean (fun f => uniformMean (fun v =>
      F (walk ht (change f b u v) i n) - F (walk ht f i n))) = 0 := by
    rw [mean_comm]
    simp_rw [h]
    simp [uniformMean]
  simp_rw [he]
  simp [uniformMean]

variable [Nonempty V] [Fintype C]

omit [Fintype I] [Fintype V] [Fintype C] in
theorem allowed_single (s : c.Starts) (d : V → C) (len : I → ℕ) {B : ℕ}
    (E : Finset V) (hb : E.card ≤ B)
    (he : ∀ v ∉ E, d (walk ht g i (len i) v) = d v) :
    ∃ colors, colors i = d ∧ Allowed ht g len s (fun _ => 1) colors B := by
  let colors := fun j => if j = i then d else fun _ => d (Classical.arbitrary V)
  refine ⟨colors,by simp [colors],?_⟩
  intro j
  refine ⟨E,hb,fun v hv => ?_⟩
  by_cases hj : s.base j = i
  · simpa [colors,hj] using he v hv
  · simp [colors,hj]

def exceptionalRow (C : Type*) [Fintype C] (B : ℕ) (τ : ℝ) : Prop :=
  ∃ x : V → I → C, Follows ht g (fun _ => 1) x (B + B) ∧ τ ≤ distance (empirical x)

theorem Roots.good (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {F : Perm V → ℝ} {B : ℕ} {M β η τ : ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ β) (hη : 0 ≤ η)
    (hF : BoundedChange (c.mask (n := n) b i) true M F)
    (hc : CutCover C (c.mask (n := n) b i) true B β η F (walk ht g i n))
    (hx : ¬ exceptionalRow ht g C B τ) :
    |reference ht b g i n F - actual ht b g i n F| ≤ cutCost n M β η τ := by
  obtain ⟨d,E,hE,hd,hthin,hstable⟩ := hc
  have hd' : ∀ v ∉ E, d (walk ht g i (len i) v) = d v := by rw [hn]; exact hd
  obtain ⟨colors,hcolor,ha⟩ := allowed_single ht g s d len E hE hd'
  obtain ⟨e,he,hs⟩ := h.align_marks ht b g hi hn
  have near : error ht b g s colors < τ := by
    apply lt_of_not_ge
    intro hfar
    have hf := (ha.steps h).shifted b
    have heq : c.shiftedTwist b (wrap len s (fun _ => (1 : Perm C))) = fun _ => 1 := by
      funext k
      simp [shiftedTwist,restore,wrap,← Perm.inv_def]
    rw [heq] at hf
    exact hx ⟨_,hf,hfar⟩
  rw [← hcolor] at hthin hstable
  have hh := sample_estimate ht b g s colors e he hM hη hb hthin (hF (walk ht g i n)) hstable
  have hd : (fun a b : Fin n => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [Fintype.card_fin,hd] at hh
  unfold actual reference
  simp_rw [hs]
  rw [abs_sub_comm]
  refine hh.trans ?_
  unfold cutCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left near.le (by positivity))

theorem Roots.pointwise (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {F : Perm V → ℝ} {B : ℕ} {M β η τ : ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ β) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hF : BoundedChange (c.mask (n := n) b i) true M F)
    (hc : CutCover C (c.mask (n := n) b i) true B β η F (walk ht g i n)) :
    |reference ht b g i n F - actual ht b g i n F| ≤ cutCost n M β η τ +
      2 * M * (if exceptionalRow ht g C B τ then 1 else 0) := by
  by_cases hx : exceptionalRow ht g C B τ
  · rw [ite_eq_left hx,mul_one]
    have ha : |actual ht b g i n F| ≤ M := by
      unfold actual
      refine pairMean_bound ?_
      intro u v
      rw [h.switched_word ht g b hi hn u v]
      exact hF _ _ _
    have hr : |reference ht b g i n F| ≤ M := pairMean_bound (hF _)
    have cost : 0 ≤ cutCost n M β η τ := by unfold cutCost; positivity
    exact (abs_sub _ _).trans (by linarith only [ha,hr,cost])
  rw [ite_eq_right hx,mul_zero,add_zero]
  exact h.good ht b g hi hn hM hb hη hF hc hx

variable [Fintype A]

def drift (i : I) (n : ℕ) [NeZero n] (F : Perm V → ℝ) :=
  uniformMean (fun f => reference ht b f i n F)

theorem Roots.drift_bound (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {F : Perm V → ℝ} {B : ℕ} {M β η τ : ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ β) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hF : BoundedChange (c.mask (n := n) b i) true M F)
    (hc : ∀ W, CutCover C (c.mask (n := n) b i) true B β η F W) :
    |drift ht b i n F| ≤ cutCost n M β η τ +
      2 * M * fails V ht (fun _ => (1 : Perm C)) (B+B) τ := by
  have hh := mean_mono fun f => h.pointwise ht b f hi hn hM hb hη hτ hF (hc _)
  rw [mean_add, mean_const, mean_smul, mean_event] at hh
  have hn' := (mean_abs _).trans hh
  rw [mean_sub,mean_actual,sub_zero] at hn'
  exact hn'

omit [Fintype V] [Nonempty V] [Fintype C] in
/-- The signed circuit may belong to a larger family. The cut mask
includes both signs of b. Only its number of hits enters the kernel. -/
theorem Roots.drift_limit (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {F : (N : ℕ) → Perm (Fin N) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ᶠ N in atTop, BoundedChange (c.mask (n := n) b i) true M (F N))
    (hc : FineCovers (c.mask (n := n) b i) true F) :
    Tendsto (fun N => drift ht b i n (F N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := 1 + 2 * M * (2 * (n : ℝ))^2 + 4 * M + 2 * M
  have hk : 0 < K := by unfold K; positivity
  let ρ := ε / (2 * K)
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨m,B,hm,he⟩ := hc ρ hp
  have : NeZero m := ⟨hm.ne'⟩
  have hlim := h.follows_limit ht (fun _ => (1 : Perm (Fin m))) (B+B) hp
  filter_upwards [he,hF,hlim.eventually (gt_mem_nhds hp),eventually_gt_atTop (0 : ℕ)]
    with N hcover hchange hl hN
  have : NeZero N := ⟨hN.ne'⟩
  rw [Real.dist_eq,sub_zero]
  refine (h.drift_bound ht b hi hn hM hp.le hp.le hp.le hchange hcover).trans_lt ?_
  calc
    _ ≤ cutCost n M ρ ρ ρ + 2 * M * ρ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hl.le (by positivity))
    _ = K * ρ := by unfold cutCost K; ring
    _ = ε / 2 := by unfold ρ; field_simp
    _ < ε := half_lt_self hε
end Circuits

end
end FerayNonpower.Joint
