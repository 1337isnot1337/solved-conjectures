import Conjectures.Erdos609ShortOddCycles.Construction
import Conjectures.Erdos609ShortOddCycles.Cauchy
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Erdos609Estimates
import Erdos609Weights
import Erdos609Centered

/-!
# A monochromatic odd cycle of length at most 32 k²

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

private lemma small_cover (hk : 1 ≤ k) (hl : k < 13)
    (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (hno : ∀ i v (c : (G i).Walk v v), c.IsCycle → Odd c.length →
      min (32 * k ^ 2) (24 * k ^ 2 + 104 * k) < c.length) : False := by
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

/-- The two parity distances have large sum. Bound the product of the
two weighted terms, so the loss from squaring their difference is small. -/
private lemma pair_product {L : ℕ} {G : SimpleGraph V} {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → L < c.length)
    (x z : V) (l : V → ℝ) (hs : l z ^ 2 * p ^ L ≤ 1 / 3) :
    (l z ^ 2 * pw G p false x z ^ 2) * (l z ^ 2 * pw G p true x z ^ 2) ≤ 1 / 9 := by
  have h : pw G p false x z * pw G p true x z ≤ p ^ L := by
    by_cases h0 : PR G false x z
    · by_cases h1 : PR G true x z
      · simp only [pw, h0, h1, ite_true, ← pow_add]
        exact pow_le_pow_of_le_one hp.le hp1 (pd_sum_gt hno h0 h1).le
      · simp [pw, h1, hp.le]
    · simp [pw, h0, hp.le]
  have h0 := pw_nonneg (G := G) hp.le false x z
  have h1 := pw_nonneg (G := G) hp.le true x z
  have h' := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left h (sq_nonneg (l z))).trans hs) 2
  linarith

private lemma large_difference {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b ≤ 1 / 9) (h : 9 / 10 ≤ a ∨ 9 / 10 ≤ b) :
    4 / 9 ≤ (a - b) ^ 2 := by
  rcases h with h | h
  · have hm : 2 / 3 ≤ a - b := by nlinarith
    nlinarith
  · have hm : 2 / 3 ≤ b - a := by nlinarith
    nlinarith

/-- Every weighted sum of the two parity terms is bounded by the norm of
the entire signed row. A distinct coordinate pays for the cross term. -/
private lemma row_dominates {L : ℕ} {G : SimpleGraph V} {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hp2 : 9 / 10 ≤ p ^ 2)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → L < c.length)
    (x z : V) (l : V → ℝ) (hl : ∀ y, 1 ≤ l y) (hs : ∀ y, l y ^ 2 * p ^ L ≤ 1 / 3)
    (r : ℝ) (hr : 0 ≤ r) (hr2 : r ^ 2 = ∑ y, uv G p l x y ^ 2) :
    l z ^ 2 * coeff G p (p ^ L) x z ≤ r := by
  let a (y) := l y ^ 2 * pw G p false x y ^ 2
  let b (y) := l y ^ 2 * pw G p true x y ^ 2
  have huv (y) : uv G p l x y = a y - b y := by rw [uv, mul_sub]
  have hab (y) : a y * b y ≤ 1 / 9 := pair_product hp hp1 hno x y l (hs y)
  have hx : 1 ≤ a x := by
    obtain ⟨h₀, h₁⟩ := PR_self (G := G) x
    simpa [a, pw, h₀, h₁] using (one_le_pow₀ (hl x) (n := 2))
  have hlarge (y) (h : 9 / 10 ≤ a y ∨ 9 / 10 ≤ b y) : 4 / 9 ≤ uv G p l x y ^ 2 := by
    rw [huv]
    exact large_difference (by unfold a; positivity) (by unfold b; positivity) (hab y) h
  have hsingle (y) : uv G p l x y ^ 2 ≤ r ^ 2 := by
    rw [hr2]
    exact single_le_sum (f := fun u => uv G p l x u ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ y)
  have hxx : 4 / 9 ≤ uv G p l x x ^ 2 := hlarge x (Or.inl (by linarith))
  rw [coeff, mul_max_of_nonneg _ _ (sq_nonneg _), mul_add]
  refine max_le ((hs z).trans (by nlinarith [hsingle x])) ?_
  change a z + b z ≤ r
  have hpair (y) (hne : z ≠ y) (hy : 4 / 9 ≤ uv G p l x y ^ 2) : a z + b z ≤ r := by
    have hsum : uv G p l x z ^ 2 + uv G p l x y ^ 2 ≤ r ^ 2 := by
      rw [hr2, ← sum_pair (f := fun u => uv G p l x u ^ 2) hne]
      exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [huv z] at hsum
    have hh : (a z + b z) ^ 2 ≤ r ^ 2 := by nlinarith [hab z]
    nlinarith
  by_cases he : z = x
  · subst z
    by_cases h : PR G true x x
    · obtain ⟨n, hn, w, hw⟩ := h
      cases w with
      | nil => simp at hw; subst n; simp at hn
      | cons h w =>
        rename_i y
        have h1 : pw G p true x y = p := by
          have h0 := (PR_self (G := G) y).1
          have hp' : PR G true x y := (PR_adj (b := false) h.symm).mp h0
          have hdist : pd G true x y = 1 := by
            have hd := pd_adj h.symm h0
            simp only [Bool.not_false, (PR_self (G := G) y).2] at hd
            omega
          simp [pw, hp', hdist]
        refine hpair y h.ne (hlarge y (Or.inr ?_))
        unfold b
        rw [h1]
        exact hp2.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hl y)))
    · have hb : b x = 0 := by simp [b, pw, h]
      have h := hsingle x
      rw [huv, hb] at h
      rw [hb]
      nlinarith
  · exact hpair x he hxx

private lemma row_bound {n : ℕ} (e : V ≃ Fin (n + 1)) (G : SimpleGraph V) (x : V)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hp2 : 9 / 10 ≤ p ^ 2)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length →
      24 * k ^ 2 + 104 * k < c.length)
    (l : V → ℝ) (hl : ∀ z, 1 ≤ l z)
    (hsmall : ∀ z, (l z) ^ 2 * p ^ (24 * k ^ 2 + 104 * k) ≤ 1 / 3)
    (w u : Fin (n + 1) → ℝ) (hw : ∀ j, 0 < w j) (hu : ∀ j, 0 < u j)
    (hw' : ∀ z, (w (e z)) ^ 2 = coeff G p (p ^ (24 * k ^ 2 + 104 * k)) x z)
    (hl' : ∀ z, l z = (u (e z))⁻¹)
    (r : ℝ) (hr : 0 ≤ r) (hr2 : r ^ 2 = ∑ y, uv G p l x y ^ 2) :
    0 < r ∧ (∑ z, (Fv G p l true x z ^ 2 + Fv G p l false x z ^ 2)) / r ≤
        score w u := by
  set δ := p ^ (24 * k ^ 2 + 104 * k)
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
  have hm : a z ≤ r := row_dominates hp hp1 hp2 hno x z l hl hsmall r hr hr2
  have hr0 : 0 < r := by linarith [hz x]
  have hy : 0 ≤ score w u := by
    unfold score ratio
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨hr0, (div_le_iff₀ hr0).mpr ?_⟩
  calc
    _ ≤ ∑ y, a y := by
      refine sum_le_sum fun y _ => ?_
      rw [Fv_sq, Fv_sq, ← mul_add, add_comm (pw G p true x y ^ 2)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
    _ = _ := hsum
    _ ≤ r * score w u := mul_le_mul_of_nonneg_right hm hy
    _ = _ := by ring

private lemma choose_rows (hk : 13 ≤ k) (hV : Fintype.card V = 2 ^ k + 1)
    (G : Fin k → SimpleGraph V) (hno : ∀ i v (c : (G i).Walk v v),
      c.IsCycle → Odd c.length → 24 * k ^ 2 + 104 * k < c.length) :
    ∃ l : Fin k → V → ℝ, (∀ i x, 0 < nn G (decay k) l i x) ∧
      ∀ x, (∑ i, (∑ z, (Fv (G i) (decay k) (l i) true x z ^ 2 +
        Fv (G i) (decay k) (l i) false x z ^ 2)) / nn G (decay k) l i x) ≤
          419 * k / 100 := by
  let e := Fintype.equivFinOfCardEq hV
  set p := decay k
  set δ := p ^ (24 * k ^ 2 + 104 * k)
  set d := cutoff k
  have hp : 0 < p := decay_pos k
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 0 < d := cutoff_pos k
  have hd1 : d ≤ 1 := cutoff_le k
  let w (i : Fin k) (x : V) (j : Fin (2 ^ k + 1)) :=
    Real.sqrt (coeff (G i) p δ x (e.symm j))
  have hw (i x j) : 0 < w i x j :=
    Real.sqrt_pos.2 (lt_of_lt_of_le hδ (le_max_left _ _))
  have hw' (i x z) : w i x (e z) ^ 2 = coeff (G i) p δ x z := by
    simp only [w, Equiv.symm_apply_apply]
    exact Real.sq_sqrt (hδ.le.trans (le_max_left _ _))
  obtain ⟨u, hu, hscore⟩ := choose_uniforms w hw hd hd1
    (by push_cast; exact truncation_loss k)
    (by rw [hV]; push_cast; exact moment_budget hk)
  have hu' (i j) : d < u i j ∧ u i j ≤ 1 := hu i j (Set.mem_univ j)
  have hpos (i j) := hd.trans (hu' i j).1
  let l (i : Fin k) (z : V) := (u i (e z))⁻¹
  have hl (i z) : 1 ≤ l i z := (one_le_inv₀ (hpos i (e z))).mpr (hu' i (e z)).2
  have hs (i z) : l i z ^ 2 * δ ≤ 1 / 3 := by
    have hu2 := pow_le_pow_left₀ hd.le (hu' i (e z)).1.le 2
    have hlow : δ ≤ d ^ 2 / 3 := far_term hk
    unfold l
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos (hpos i (e z)) 2)]
    linarith
  have rows (i x) := row_bound e (G i) x hp (decay_le k) (decay_lower hk) (hno i)
    (l i) (hl i) (hs i) (w i x) (u i) (hw i x) (hpos i) (hw' i x)
    (fun _ => rfl) (nn G p l i x) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  exact ⟨l, fun i x => (rows i x).1,
    fun x => (sum_le_sum fun i _ => (rows i x).2).trans (hscore x)⟩

/-- A uniform bound and a smaller leading coefficient for large k, for graph covers. -/
theorem exists_short_odd_cycle_of_cover_refined (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (G i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ min (32 * k ^ 2) (24 * k ^ 2 + 104 * k) := by
  by_contra hcon
  have hno : ∀ i v (c : (G i).Walk v v), c.IsCycle → Odd c.length →
      min (32 * k ^ 2) (24 * k ^ 2 + 104 * k) < c.length := by
    intro i v c hc ho
    exact lt_of_not_ge fun h => hcon ⟨i, v, c, hc, ho, h⟩
  rcases lt_or_ge k 13 with hl | hl
  · exact small_cover hk hl hV G hcover hno
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  set p := decay k
  have hp0 : 0 < p := decay_pos k
  have hp1 : p ≤ 1 := decay_le k
  set βc := (1 - p ^ 2) / p with hβdef
  have hβ0 : 0 ≤ βc := div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0.le hp1)) hp0.le
  have hβle : βc ≤ 2 * (1001 / 1000) / (17 * k) := beta_cost hl
  obtain ⟨lv, hn, hsum⟩ := choose_rows hl hV G (by
    intro i v c hc ho
    have hmin : 24 * k ^ 2 + 104 * k ≤ 32 * k ^ 2 := by nlinarith
    simpa only [min_eq_right hmin] using hno i v c hc ho)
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
  have hcost : ∀ x, ∑ i, rr G p lv Bs i x ≤ 617 / 2500 := by
    intro x
    let F (i : Fin k) := (∑ z, (Fv (G i) p (lv i) true x z ^ 2 +
      Fv (G i) p (lv i) false x z ^ 2)) / nn G p lv i x
    have hF (i) : rr G p lv Bs i x = βc / 2 * F i := by
      rw [rr_eq hBs, ← hβdef]
      unfold F
      ring
    simp_rw [hF]
    rw [← Finset.mul_sum]
    have hsum' : ∑ i, F i ≤ 419 * k / 100 := hsum x
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      _ ≤ βc / 2 * (419 * k / 100) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
      _ ≤ (2 * (1001 / 1000) / (17 * k)) / 2 * (419 * k / 100) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 419419 / 1700000 := by field_simp; ring
      _ ≤ 617 / 2500 := by norm_num
  have hcard := card_le_of_centered_factorization (ι := Fin k) (I := Idx V M) (V := V)
    (fun i x y => (G i).Adj x y) hcover (OmS V M)
    (by simp [OmS]) (PP G p lv M) (AA G p lv Bs) (BB G p lv Bs)
    (rr G p lv Bs) (PP_transpose hn) (PP_idem hn) (PP_supp hn) (PP_trace hn)
    (fun i x y h => PP_edge hn hp0 hBs i h) (bnd_AA) (bnd_BB) (rr_nonneg) hcost
  rw [Fintype.card_fin, hV] at hcard
  omega

/-- Every k-edge-colouring of the complete graph on 2 ^ k + 1 vertices has a
monochromatic odd cycle satisfying both bounds. -/
theorem erdos609_short_odd_cycle_refined (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (C : TopEdgeLabeling V (Fin k)) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ min (32 * k ^ 2) (24 * k ^ 2 + 104 * k) :=
  exists_short_odd_cycle_of_cover_refined k hk hV (fun i => C.labelGraph i)
    (fun x y hxy => ⟨C.get x y hxy, (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩)

/-- The uniform quadratic bound for graph covers. -/
theorem exists_short_odd_cycle_of_cover_32 (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (G i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 32 * k ^ 2 := by
  obtain ⟨i, v, c, hc, ho, h⟩ := exists_short_odd_cycle_of_cover_refined k hk hV G hcover
  exact ⟨i, v, c, hc, ho, h.trans (min_le_left _ _)⟩

/-- The uniform quadratic bound for edge colourings. -/
theorem erdos609_short_odd_cycle_32 (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (C : TopEdgeLabeling V (Fin k)) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 32 * k ^ 2 := by
  obtain ⟨i, v, c, hc, ho, h⟩ := erdos609_short_odd_cycle_refined k hk hV C
  exact ⟨i, v, c, hc, ho, h.trans (min_le_left _ _)⟩

end
end Erdos609ShortOddCycles

#print axioms Erdos609ShortOddCycles.exists_short_odd_cycle_of_cover_32
#print axioms Erdos609ShortOddCycles.erdos609_short_odd_cycle_32

#print axioms Erdos609ShortOddCycles.exists_short_odd_cycle_of_cover_refined
#print axioms Erdos609ShortOddCycles.erdos609_short_odd_cycle_refined
