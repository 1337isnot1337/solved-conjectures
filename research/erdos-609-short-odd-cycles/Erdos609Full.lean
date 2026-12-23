import Conjectures.Erdos609ShortOddCycles.Construction
import Conjectures.Erdos609ShortOddCycles.Cauchy
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Erdos609Estimates
import Erdos609Rows
import Erdos609Centered

/-!
# A monochromatic odd cycle of length at most 23 k²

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

private lemma small_cover (hk : 1 ≤ k) (hl : k < 12)
    (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (hno : ∀ i v (c : (G i).Walk v v), c.IsCycle → Odd c.length →
      23 * k ^ 2 < c.length) : False := by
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

/-- One array of weights works in every row of every graph. -/
private lemma choose_rows (hk : 12 ≤ k) (hV : Fintype.card V = 2 ^ k + 1)
    (G : Fin k → SimpleGraph V) (hno : ∀ i v (c : (G i).Walk v v),
      c.IsCycle → Odd c.length → 23 * k ^ 2 < c.length) :
    ∃ l : Fin k → V → ℝ, (∀ i x, 0 < nn G (decay k) l i x) ∧
      ∀ x, (∑ i, (∑ z, (Fv (G i) (decay k) (l i) true x z ^ 2 +
        Fv (G i) (decay k) (l i) false x z ^ 2)) / nn G (decay k) l i x) ≤
          10001 / 10000 * (817 * k / 200) := by
  have hcard : Fintype.card V = 64 * slots k + 1 := by rw [hV, slots_eq hk]
  let s (i : Fin k) := Classical.choice (sparse_centers (G i) hcard)
  set p := decay k
  set δ := p ^ (23 * k ^ 2)
  set d := cutoff k
  have hp : 0 < p := decay_pos k
  have hδ : 0 < δ := pow_pos hp _
  have hd : 0 < d := cutoff_pos k
  let w (i : Fin k) := (s i).boxWeight p δ
  have hw (i x j) : 0 < w i x j := (s i).boxWeight_pos p hδ x j
  obtain ⟨u, hu, hscore⟩ := choose_uniforms w hw hd (cutoff_le hk)
    (truncation_loss hk) (by rw [hV]; push_cast; exact moment_budget hk)
  have hu' (i j) : d < u i j ∧ u i j ≤ 1 := hu i j (Set.mem_univ j)
  have hpos (i j) := hd.trans (hu' i j).1
  let l (i : Fin k) := (s i).label (u i)
  have hs (i j) : (u i j)⁻¹ ^ 2 * δ ≤ 1 / 9 := by
    have hu2 := pow_le_pow_left₀ hd.le (hu' i j).1.le 2
    have hlow : δ ≤ d ^ 2 / 9 := far_term hk
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos (hpos i j) 2)]
    linarith
  have rows (i x) := (s i).row_bound x hp (decay_le k) (near_term hk)
    (far_small hk) (hno i) (u i) (hpos i) (fun j => (hu' i j).2) (hs i)
    (nn G p l i x) (Real.sqrt_nonneg _) (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨l, fun i x => (rows i x).1, ?_⟩
  intro x
  refine (sum_le_sum fun i _ => (rows i x).2).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hscore x) (by norm_num)

/-- The uniform coefficient-23 theorem for covers by k simple graphs. -/
theorem exists_short_odd_cycle_of_cover_23 (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (G i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 23 * k ^ 2 := by
  by_contra hcon
  have hno : ∀ i v (c : (G i).Walk v v), c.IsCycle → Odd c.length →
      23 * k ^ 2 < c.length := by
    intro i v c hc ho
    exact lt_of_not_ge fun h => hcon ⟨i, v, c, hc, ho, h⟩
  rcases lt_or_ge k 12 with hl | hl
  · exact small_cover hk hl hV G hcover hno
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  set p := decay k
  have hp0 : 0 < p := decay_pos k
  have hp1 : p ≤ 1 := decay_le k
  set βc := (1 - p ^ 2) / p with hβdef
  have hβ0 : 0 ≤ βc := div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0.le hp1)) hp0.le
  have hβle : βc ≤ 2 * (1001 / 1000) * 50 / (829 * k) := beta_cost hl
  obtain ⟨lv, hn, hsum⟩ := choose_rows hl hV G hno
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
    have hsum' : ∑ i, F i ≤ 10001 / 10000 * (817 * k / 200) := hsum x
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      _ ≤ βc / 2 * (10001 / 10000 * (817 * k / 200)) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
      _ ≤ (2 * (1001 / 1000) * 50 / (829 * k)) / 2 * (10001 / 10000 * (817 * k / 200)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8178987817 / 33160000000 := by field_simp; ring
      _ ≤ 617 / 2500 := by norm_num
  have hcard := card_le_of_centered_factorization (ι := Fin k) (I := Idx V M) (V := V)
    (fun i x y => (G i).Adj x y) hcover (OmS V M)
    (by simp [OmS]) (PP G p lv M) (AA G p lv Bs) (BB G p lv Bs)
    (rr G p lv Bs) (PP_transpose hn) (PP_idem hn) (PP_supp hn) (PP_trace hn)
    (fun i x y h => PP_edge hn hp0 hBs i h) (bnd_AA) (bnd_BB) (rr_nonneg) hcost
  rw [Fintype.card_fin, hV] at hcard
  omega

/-- Every k-edge-colouring of the complete graph on 2 ^ k + 1 vertices has a
monochromatic odd cycle of length at most 23 k². -/
theorem erdos609_short_odd_cycle_23 (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (C : TopEdgeLabeling V (Fin k)) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 23 * k ^ 2 :=
  exists_short_odd_cycle_of_cover_23 k hk hV (fun i => C.labelGraph i)
    (fun x y hxy => ⟨C.get x y hxy, (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩)

end
end Erdos609ShortOddCycles

#print axioms Erdos609ShortOddCycles.exists_short_odd_cycle_of_cover_23
#print axioms Erdos609ShortOddCycles.erdos609_short_odd_cycle_23
