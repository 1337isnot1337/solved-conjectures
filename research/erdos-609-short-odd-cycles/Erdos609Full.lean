import Conjectures.Erdos609ShortOddCycles.Construction
import Conjectures.Erdos609ShortOddCycles.Cauchy
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Erdos609Estimates
import Erdos609Weights

/-!
# A monochromatic odd cycle of length at most 64 k²

The graph and matrix construction and the final Cauchy factorisation are
adapted from the repository's Erdős 609 proof at revision 771568fb.
The proof also applies to covers with overlapping colour classes.
-/

namespace Erdos609ShortOddCycles
open Matrix Finset SimpleGraph Erdos609Moment Real
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

omit [Fintype V] in
/-- Without odd cycles, parity from a component representative separates the ends
of each edge. Pick one representative per component by extensional choice. -/
private lemma parity_bit [Nonempty V] (G : SimpleGraph V)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → False) :
    ∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y := by
  classical
  let S (x z : V) := PR G false x z ∨ PR G true x z
  let r (x) := Classical.epsilon (S x)
  have hr (x) : S x (r x) :=
    Classical.epsilon_spec (show ∃ z, S x z from ⟨x, Or.inl (PR_self x).1⟩)
  refine ⟨fun x => decide (PR G false x (r x)), ?_⟩
  intro x y h hbit
  have hs : S x = S y := by
    funext z
    apply propext
    unfold S
    rw [PR_adj (b := false) h, PR_adj (b := true) h]
    exact or_comm
  have he : r y = r x := congrArg Classical.epsilon hs.symm
  dsimp only at hbit
  rw [he] at hbit
  have heq : PR G false x (r x) ↔ PR G true x (r x) := by
    rw [← show PR G false y (r x) ↔ PR G true x (r x) from PR_adj h.symm]
    simpa using hbit
  have both := (hr x).elim (fun hx => And.intro hx (heq.mp hx))
    (fun hx => And.intro (heq.mpr hx) hx)
  let L := pd G false x (r x) + pd G true x (r x)
  exact lt_irrefl L (pd_sum_gt (L := L)
    (fun v c hc ho => (hno v c hc ho).elim) both.1 both.2)

private lemma small_cover (hk : 1 ≤ k) (hl : k < 14)
    (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (hno : ∀ i v (c : (G i).Walk v v), c.IsCycle → Odd c.length →
      64 * k ^ 2 < c.length) : False := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  have h (i : Fin k) (v) (c : (G i).Walk v v) (hc : c.IsCycle) (ho : Odd c.length) :
      False := by
    have ht := hc.isPath_tail.length_lt
    rw [Walk.length_tail, hV] at ht
    have hlen := hno i v c hc ho
    have hs := small_order hk hl
    omega
  choose b hb using fun i => parity_bit (G i) (h i)
  have hi : Function.Injective (fun x i => b i x) := by
    intro x y he
    by_contra hne
    obtain ⟨i, hi⟩ := hcover x y hne
    exact hb i x y hi (congrFun he i)
  have := Fintype.card_le_of_injective _ hi
  simp [hV] at this

/-- Clipping below at the far-distance bound keeps every coordinate positive,
including those in another component of the graph. -/
private def coeff (G : SimpleGraph V) (p δ : ℝ) (x z : V) : ℝ :=
  max δ (pw G p false x z ^ 2 + pw G p true x z ^ 2)

private lemma coeff_bounds (G : SimpleGraph V) (p : ℝ) (hp : 0 < p) (x z : V)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length →
      2 * (32 * k ^ 2) < c.length) (hp1 : p ≤ 1) (l : V → ℝ)
    (hsmall : (l z) ^ 2 * p ^ (2 * (32 * k ^ 2)) ≤ 1 / 400) :
    Fv G p l true x z ^ 2 + Fv G p l false x z ^ 2 ≤
      (l z) ^ 2 * coeff G p (p ^ (2 * (32 * k ^ 2))) x z ∧
    (l z) ^ 2 * coeff G p (p ^ (2 * (32 * k ^ 2))) x z ≤
      |uv G p l x z| + 1 / 200 := by
  have h := pw_small hp.le hp1 hno x z
  set δ := p ^ (2 * (32 * k ^ 2))
  set a := pw G p false x z ^ 2
  set b := pw G p true x z ^ 2
  have hm : max δ (a + b) ≤ |a - b| + 2 * δ := by
    have hδ : 0 ≤ δ := by positivity
    refine max_le (by linarith [abs_nonneg (a - b)]) ?_
    rcases h with h | h
    · linarith [neg_le_abs (a - b)]
    · linarith [le_abs_self (a - b)]
  constructor
  · rw [Fv_sq, Fv_sq, ← mul_add, add_comm (pw G p true x z ^ 2)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
  · rw [uv, abs_mul, abs_of_nonneg (sq_nonneg (l z))]
    unfold coeff
    linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg (l z))]

private lemma row_bound {n : ℕ} (e : V ≃ Fin (n + 1)) (G : SimpleGraph V) (x : V)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length →
      2 * (32 * k ^ 2) < c.length)
    (l : V → ℝ) (hl : ∀ z, 1 ≤ l z)
    (hsmall : ∀ z, (l z) ^ 2 * p ^ (2 * (32 * k ^ 2)) ≤ 1 / 400)
    (w u : Fin (n + 1) → ℝ) (hw : ∀ j, 0 < w j) (hu : ∀ j, 0 < u j)
    (hw' : ∀ z, (w (e z)) ^ 2 = coeff G p (p ^ (2 * (32 * k ^ 2))) x z)
    (hl' : ∀ z, l z = (u (e z))⁻¹)
    (r : ℝ) (hr : ∀ z, |uv G p l x z| ≤ r) :
    0 < r ∧ (∑ z, (Fv G p l true x z ^ 2 + Fv G p l false x z ^ 2)) / r ≤
        200 / 199 * score w u := by
  set δ := p ^ (2 * (32 * k ^ 2))
  let a (z) := (l z) ^ 2 * coeff G p δ x z
  have ha (z) : a z = (w (e z) / u (e z)) ^ 2 := by
    rw [div_pow, hw', div_eq_mul_inv, ← inv_pow, mul_comm, ← hl']
  obtain ⟨z, hz, hsum⟩ := score_max e hw hu a ha
  have hx : 1 ≤ a x := by
    have he : pw G p false x x = 1 := by
      obtain ⟨h₀, h₁⟩ := PR_self (G := G) x
      simp [pw, h₀, h₁]
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hl x))
    apply le_trans _ (le_max_right _ _)
    rw [he]
    nlinarith [sq_nonneg (pw G p true x x)]
  have hb (y) := coeff_bounds G p hp x y hno hp1 l (hsmall y)
  have hgap : a z ≤ r + 1 / 200 := (hb z).2.trans (add_le_add (hr z) le_rfl)
  have hr0 : 0 < r := by linarith [hz x]
  have hm : a z ≤ 200 / 199 * r := by linarith [hz x]
  have hy : 0 ≤ score w u := by
    unfold score ratio
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨hr0, (div_le_iff₀ hr0).mpr ?_⟩
  calc
    _ ≤ ∑ y, a y := sum_le_sum fun y _ => (hb y).1
    _ = _ := hsum
    _ ≤ (200 / 199 * r) * score w u := mul_le_mul_of_nonneg_right hm hy
    _ = _ := by ring

private lemma choose_rows (hk : 14 ≤ k) (hV : Fintype.card V = 2 ^ k + 1)
    (G : Fin k → SimpleGraph V) (hno : ∀ i v (c : (G i).Walk v v),
      c.IsCycle → Odd c.length → 2 * (32 * k ^ 2) < c.length) :
    ∃ l : Fin k → V → ℝ, (∀ i x, 0 < nn G (decay k) l i x) ∧
      ∀ x, (∑ i, (∑ z, (Fv (G i) (decay k) (l i) true x z ^ 2 +
        Fv (G i) (decay k) (l i) false x z ^ 2)) / nn G (decay k) l i x) ≤
          200 / 199 * (17 * k / 4) := by
  let e := Fintype.equivFinOfCardEq hV
  set p := decay k
  set δ := p ^ (2 * (32 * k ^ 2))
  set d := exp (-(k : ℝ))
  have hp : 0 < p := decay_pos k
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 0 < d := exp_pos _
  have hd1 : d ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let w (i : Fin k) (x : V) (j : Fin (2 ^ k + 1)) :=
    Real.sqrt (coeff (G i) p δ x (e.symm j))
  have hw (i x j) : 0 < w i x j :=
    Real.sqrt_pos.2 (lt_of_lt_of_le hδ (le_max_left _ _))
  have hw' (i x z) : w i x (e z) ^ 2 = coeff (G i) p δ x z := by
    simp only [w, Equiv.symm_apply_apply]
    exact Real.sq_sqrt (hδ.le.trans (le_max_left _ _))
  obtain ⟨u, hu, hscore⟩ := choose_uniforms w hw hd hd1
    (by push_cast; exact truncation_loss hk)
    (by rw [hV]; push_cast; exact moment_budget hk)
  have hu' (i j) : d < u i j ∧ u i j ≤ 1 := hu i j (Set.mem_univ j)
  have hpos (i j) := hd.trans (hu' i j).1
  let l (i : Fin k) (z : V) := (u i (e z))⁻¹
  have hl (i z) : 1 ≤ l i z := (one_le_inv₀ (hpos i (e z))).mpr (hu' i (e z)).2
  have hs (i z) : l i z ^ 2 * δ ≤ 1 / 400 := by
    have hu2 := pow_le_pow_left₀ hd.le (hu' i (e z)).1.le 2
    have hlow : δ ≤ d ^ 2 / 400 := far_term hk
    unfold l
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos (hpos i (e z)) 2)]
    linarith
  have rows (i x) := row_bound e (G i) x hp (decay_le k) (hno i)
    (l i) (hl i) (hs i) (w i x) (u i) (hw i x) (hpos i) (hw' i x)
    (fun _ => rfl) (nn G p l i x) (by
      intro z
      apply Real.abs_le_sqrt
      exact Finset.single_le_sum (f := fun z => uv (G i) p (l i) x z ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ z))
  refine ⟨l, fun i x => (rows i x).1, ?_⟩
  intro x
  refine (sum_le_sum fun i _ => (rows i x).2).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hscore x) (by norm_num)

/-- Covering form of the coefficient-64 theorem. -/
theorem exists_short_odd_cycle_of_cover_64 (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (G i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 64 * k ^ 2 := by
  by_contra hcon
  have hno : ∀ i v (c : (G i).Walk v v), c.IsCycle → Odd c.length →
      64 * k ^ 2 < c.length := by
    intro i v c hc ho
    exact lt_of_not_ge fun h => hcon ⟨i, v, c, hc, ho, h⟩
  rcases lt_or_ge k 14 with hl | hl
  · exact small_cover hk hl hV G hcover hno
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  set p := decay k
  have hp0 : 0 < p := decay_pos k
  have hp1 : p ≤ 1 := decay_le k
  set βc := (1 - p ^ 2) / p with hβdef
  have hβ0 : 0 ≤ βc := div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0.le hp1)) hp0.le
  have hβle : βc ≤ 2 * (1001 / 1000) / (26 * k) := beta_cost hl
  obtain ⟨lv, hn, hsum⟩ := choose_rows hl hV G (by
    intro i v c hc ho
    have := hno i v c hc ho
    omega)
  -- the Cauchy factorization
  obtain ⟨M, B, hB⟩ := cauchy_factor_all (fun i x => nn G p lv i x) (fun i x => hn i x)
  set Bs : Fin k → Fin M → V → ℝ := fun i j x => Real.sqrt βc * B i j x with hBsdef
  have hBs : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y := by
    intro i x y
    rw [div_eq_mul_one_div, hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Real.mul_self_sqrt hβ0
    simp only [hBsdef]
    rw [← hβdef]
    linear_combination (B i j x * B i j y) * this.symm
  have hcost : ∀ x, ∑ i, rr G p lv Bs i x ≤ 1 / 6 := by
    intro x
    let F (i : Fin k) := (∑ z, (Fv (G i) p (lv i) true x z ^ 2 +
      Fv (G i) p (lv i) false x z ^ 2)) / nn G p lv i x
    have hF (i) : rr G p lv Bs i x = βc / 2 * F i := by
      rw [rr_eq hBs, ← hβdef]
      unfold F
      ring
    simp_rw [hF]
    rw [← Finset.mul_sum]
    have hsum' : ∑ i, F i ≤ 200 / 199 * (17 * k / 4) := hsum x
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      _ ≤ βc / 2 * (200 / 199 * (17 * k / 4)) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
      _ ≤ (2 * (1001 / 1000) / (26 * k)) / 2 * (200 / 199 * (17 * k / 4)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1309 / 7960 := by field_simp; ring
      _ ≤ 1 / 6 := by norm_num
  have hcard := card_le_of_factorization (ι := Fin k) (I := Idx V M) (V := V)
    (fun i x y => (G i).Adj x y) hcover (OmS V M)
    (by simp [OmS]) (PP G p lv M) (AA G p lv Bs) (BB G p lv Bs)
    (rr G p lv Bs) (PP_transpose hn) (PP_idem hn) (PP_supp hn) (PP_trace hn)
    (fun i x y h => PP_edge hn hp0 hBs i h) (bnd_AA) (bnd_BB) (rr_nonneg) hcost
  rw [Fintype.card_fin, hV] at hcard
  omega

/-- Every k-edge-colouring of the complete graph on 2 ^ k + 1 vertices has a
monochromatic odd cycle of length at most 64 k². -/
theorem erdos609_short_odd_cycle_64 (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (C : TopEdgeLabeling V (Fin k)) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 64 * k ^ 2 :=
  exists_short_odd_cycle_of_cover_64 k hk hV (fun i => C.labelGraph i)
    (fun x y hxy => ⟨C.get x y hxy, (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩)

end
end Erdos609ShortOddCycles

#print axioms Erdos609ShortOddCycles.exists_short_odd_cycle_of_cover_64
#print axioms Erdos609ShortOddCycles.erdos609_short_odd_cycle_64
