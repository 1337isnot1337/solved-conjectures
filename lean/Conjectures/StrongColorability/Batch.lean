import Conjectures.StrongColorability.CellSampling
import Conjectures.StrongColorability.Hits

/-!
# One batch of colors

Every color of a batch takes an independent sample of the uncolored vertices, with each distribution of
the local sampling theorem used equally often. The local lemma gives an outcome in which every part and
every neighborhood receives enough hits. No bound depends on the number of vertices.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

section Setup
variable {V ι : Type} [Fintype V]

/-- The vertices of `A` in the part `i`. -/
def piece (part : V → ι) (A : Finset V) (i : ι) : Finset V := A.filter fun v => part v = i

/-- The sets whose hits are tested: the vertices of `A` in a part or in a neighborhood. -/
def tst (G : SimpleGraph V) (part : V → ι) (A : Finset V) : ι ⊕ V → Finset V :=
  Sum.elim (piece part A) fun v => A.filter (G.Adj v)

/-- The part at which a test is anchored. -/
def anc (part : V → ι) : ι ⊕ V → ι := Sum.elim id part

omit [Fintype V] in
lemma mem_piece {part : V → ι} {A : Finset V} {i : ι} {v : V} :
    v ∈ piece part A i ↔ v ∈ A ∧ part v = i := mem_filter

variable {G : SimpleGraph V} {part : V → ι} {A : Finset V} {k : ℕ}

omit [Fintype V] in
lemma tst_sub (x : ι ⊕ V) : tst G part A x ⊆ A := by
  rcases x with i | v <;> exact filter_subset _ _

omit [Fintype V] in
lemma tst_mono {A' : Finset V} (h : A' ⊆ A) (x : ι ⊕ V) : tst G part A' x ⊆ tst G part A x := by
  rcases x with i | v <;> exact filter_subset_filter _ h

lemma tst_card (hk : ∀ i, (piece part univ i).card ≤ k) (hG : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (x : ι ⊕ V) : (tst G part A x).card ≤ k := by
  refine (card_le_card (tst_mono (subset_univ A) x)).trans ?_
  rcases x with i | v
  · exact hk i
  · exact hG v

lemma tst_near {x : ι ⊕ V} {v : V} (hv : v ∈ tst G part A x) :
    part v ∈ ball (cellG G (piece part univ)) 1 (anc part x) := by
  rcases x with i | u
  · rw [(mem_piece.1 hv).2]; exact self_mem_ball
  · have h : G.Adj u v := (mem_filter.1 hv).2
    by_cases e : part v = part u
    · rw [e]; exact self_mem_ball
    · exact adj_mem_ball ⟨Ne.symm e, u, mem_piece.2 ⟨mem_univ _, rfl⟩, v, mem_piece.2 ⟨mem_univ _, rfl⟩, h⟩
        le_rfl

variable [Fintype ι]

lemma cell_deg (hk : ∀ i, (piece part univ i).card ≤ k)
    (hG : ∀ v, (univ.filter (G.Adj v)).card ≤ k) (i : ι) :
    (univ.filter ((cellG G (piece part univ)).Adj i)).card ≤ k * k := by
  have sub : univ.filter ((cellG G (piece part univ)).Adj i) ⊆
      (piece part univ i).biUnion fun u => (univ.filter (G.Adj u)).image part := by
    intro j hj
    obtain ⟨-, u, hu, v, hv, e⟩ := (mem_filter.1 hj).2
    exact mem_biUnion.2 ⟨u, hu, mem_image.2 ⟨v, by simpa using e, (mem_piece.1 hv).2⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun u _ =>
    card_image_le.trans (hG u)).trans ?_)
  exact Nat.mul_le_mul_right _ (hk i)

lemma near_tests (hk : ∀ i, (piece part univ i).card ≤ k)
    (hG : ∀ v, (univ.filter (G.Adj v)).card ≤ k) (r : ℕ) (i : ι) :
    (univ.filter fun y : ι ⊕ V => anc part y ∈ ball (cellG G (piece part univ)) r i).card ≤
      (k * k + 1) ^ r * (k + 1) := by
  have sub : (univ.filter fun y : ι ⊕ V => anc part y ∈ ball (cellG G (piece part univ)) r i) ⊆
      (ballF (cellG G (piece part univ)) r i).biUnion fun j =>
        insert (Sum.inl j) ((piece part univ j).image Sum.inr) := by
    intro y hy
    have hy := (mem_filter.1 hy).2
    refine mem_biUnion.2 ⟨_, mem_ballF.2 hy, ?_⟩
    rcases y with j | v
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.2 ⟨v, mem_piece.2 ⟨mem_univ _, rfl⟩, rfl⟩)
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (k + 1) fun j _ =>
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (hk j)) 1)).trans ?_)
  exact Nat.mul_le_mul_right _ (card_ballF_le _ (cell_deg hk hG) r i)

end Setup

lemma prob_apply {W Ω : Type} [Fintype W] [Fintype Ω] (μ : W → Ω → ℝ) (A : (W → Ω) → Prop)
    [DecidablePred A] : prob μ A = ∑ ω, wt μ ω * if A ω then (1 : ℝ) else 0 := by
  refine sum_congr rfl fun ω _ => ?_
  unfold wt
  by_cases h : A ω <;> simp [h]

/-- The mean of `F (F - 1)` for the number `F` of selected vertices in `S`. -/
lemma pair_mean {V W Ω : Type} [Fintype W] [Fintype Ω] {μ : W → Ω → ℝ}
    (T : (W → Ω) → Finset V) {r : ℝ}
    (h : ∀ P : Finset V, prob μ (fun ω => P ⊆ T ω) ≤ r ^ P.card) (S : Finset V) {k : ℕ}
    (hS : S.card ≤ k) :
    ∑ ω, wt μ ω * (((S ∩ T ω).card : ℝ) * ((S ∩ T ω).card - 1)) ≤ (k * r) ^ 2 := by
  have e : ∀ ω, ((S ∩ T ω).card : ℝ) * ((S ∩ T ω).card - 1) =
      ∑ p ∈ S.offDiag, if ({p.1, p.2} : Finset V) ⊆ T ω then (1 : ℝ) else 0 := by
    intro ω
    rw [sum_boole]
    have : S.offDiag.filter (fun p => ({p.1, p.2} : Finset V) ⊆ T ω) = (S ∩ T ω).offDiag := by
      ext p
      simp only [mem_filter, mem_offDiag, insert_subset_iff, singleton_subset_iff, mem_inter]
      tauto
    rw [this, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  have e2 : ∑ ω, wt μ ω * (((S ∩ T ω).card : ℝ) * ((S ∩ T ω).card - 1)) =
      ∑ p ∈ S.offDiag, prob μ fun ω => ({p.1, p.2} : Finset V) ⊆ T ω := by
    simp only [e, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => (prob_apply μ _).symm
  rw [e2]
  have b : ∀ p ∈ S.offDiag, prob μ (fun ω => ({p.1, p.2} : Finset V) ⊆ T ω) ≤ r ^ 2 := fun p hp => by
    have := h {p.1, p.2}
    rwa [card_pair (mem_offDiag.1 hp).2.2] at this
  refine (sum_le_card_nsmul _ _ _ b).trans ?_
  rw [nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
  rw [offDiag_card]
  have h1 : S.card * S.card - S.card ≤ k * k :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul hS hS)
  have h2 : ((S.card * S.card - S.card : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := Nat.cast_le.2 h1
  refine h2.trans_eq ?_
  push_cast; ring

/-- **One batch.** The numbers `s`, `R` and `M` depend only on `ε` and `δ`. -/
theorem batch {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ s R M : ℕ, 0 < s ∧ 0 < M ∧ ∀ (V ι : Type) [Fintype V] [Fintype ι] (G : SimpleGraph V)
      (part : V → ι) (A : Finset V) (u k d n B : ℕ) (m : ℝ), 0 < u →
      (∀ i, u ≤ (piece part A i).card) → (∀ i, ((piece part A i).card : ℝ) ≤ m) →
      (∀ i, (piece part univ i).card ≤ k) → (∀ v, (univ.filter (G.Adj v)).card ≤ k) →
      (2 + ε) * d ≤ u → (∀ v, (A.filter (G.Adj v)).card ≤ d) →
      0 < B → (k * (s / u) : ℝ) ^ 2 ≤ δ * B →
      4 * (((k * k + 1) ^ (2 * R + 2) * (k + 1) : ℕ) + 1) *
        Real.exp (-(δ ^ 2 * (M * n : ℕ) / (4 * B ^ 2))) ≤ 1 →
      ∃ T : Fin M × Fin n → Finset V, (∀ c, CellPit G (piece part A) (T c)) ∧
        ∀ x, (tst G part A x).card *
            ((M * n : ℕ) * ((1 - δ) / m) - ((M * n : ℕ) / u : ℝ) ^ 2 / 2) - 2 * δ * (M * n : ℕ) ≤
          ((tst G part A x).filter fun v => ∃ c, v ∈ T c).card := by
  obtain ⟨s, R, M, hs, hM, H⟩ := cell_sampling hε hδ hδ1
  refine ⟨s, R, M, hs, hM, ?_⟩
  intro V ι _ _ G part A u k d n B m hu hlow hm hk hG hd hdeg hB hQ hL
  have hdis : ∀ i j v, v ∈ piece part A i → v ∈ piece part A j → i = j := fun i j v h h' =>
    (mem_piece.1 h).2.symm.trans (mem_piece.1 h').2
  obtain ⟨Ω, _, μ, T₀, hμ, pit, loc, joint, marg⟩ := H V ι G (piece part A) u d hdis hu hlow hd
    fun i v _ => (card_le_card fun w hw => by
      obtain ⟨h1, j, h2⟩ := (mem_filter.1 hw).2
      exact mem_filter.2 ⟨(mem_piece.1 h2).1, h1⟩).trans (hdeg v)
  have hu' : (0 : ℝ) < u := Nat.cast_pos.2 hu
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let Q := cellG G (piece part univ)
  have hQ' : cellG G (piece part A) ≤ Q := by
    rintro i j ⟨h, a, ha, b, hb, e⟩
    exact ⟨h, a, mem_piece.2 ⟨mem_univ _, (mem_piece.1 ha).2⟩, b,
      mem_piece.2 ⟨mem_univ _, (mem_piece.1 hb).2⟩, e⟩
  let T : Fin M × Fin n → (ι → Ω) → Finset V := fun c => T₀ c.1
  let w : (Fin M × Fin n) → (ι → Ω) → ℝ := piW fun _ => μ
  have hw : IsProb w := piW_prob fun _ => hμ
  let W : (Fin M × Fin n) × ι → Ω → ℝ := fun p => μ p.2
  have hW : IsProb W := ⟨fun p => hμ.nonneg p.2, fun p => hμ.total p.2⟩
  let cur : ((Fin M × Fin n) × ι → Ω) → Fin M × Fin n → ι → Ω := fun ω c i => ω (c, i)
  have hcard : Fintype.card (Fin M × Fin n) = M * n := by simp
  let bound : ι ⊕ V → ℝ := fun x => (tst G part A x).card *
    ((M * n : ℕ) * ((1 - δ) / m) - ((M * n : ℕ) / u : ℝ) ^ 2 / 2) -
      2 * δ * Fintype.card (Fin M × Fin n)
  let Z : ι ⊕ V → Set ((Fin M × Fin n) × ι → Ω) := fun x =>
    {ω | ((hit T (tst G part A x) (cur ω)).card : ℝ) < bound x}
  have total : ∀ v ∈ A, ∑ c, ∑ a, w c a * (if v ∈ T c a then (1 : ℝ) else 0) =
      (M * n : ℕ) * ((1 - δ) / (piece part A (part v)).card) := by
    intro v hv
    have h := marg (part v) v (mem_piece.2 ⟨hv, rfl⟩)
    rw [div_eq_iff hM'] at h
    have e : ∀ c : Fin M × Fin n, ∑ a, w c a * (if v ∈ T c a then (1 : ℝ) else 0) =
        prob μ fun ω => v ∈ T₀ c.1 ω := fun c => (prob_apply μ _).symm
    rw [sum_congr rfl fun c _ => e c, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, h]
    push_cast; ring
  have rare : ∀ x, Pr W (Z x) ≤ Real.exp (-(δ ^ 2 * (M * n : ℕ) / (4 * B ^ 2))) := by
    intro x
    have h := few_hits hw T (tst G part A x) (lo := (M * n : ℕ) * ((1 - δ) / m))
      (hi := (M * n : ℕ) / u) hB hδ hδ1.le
      (fun v hv => by
        rw [total v (tst_sub x hv)]
        have h1 : (0 : ℝ) < (piece part A (part v)).card := Nat.cast_pos.2 (hu.trans_le (hlow _))
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by linarith) h1 (hm _)) (Nat.cast_nonneg _))
      (fun v hv => by
        rw [total v (tst_sub x hv), ← mul_one_div ((M * n : ℕ) : ℝ) (u : ℝ)]
        have h2 : (u : ℝ) ≤ (piece part A (part v)).card := Nat.cast_le.2 (hlow _)
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact div_le_div₀ zero_le_one (by linarith) hu' h2)
      (fun c => (pair_mean (T c) (joint c.1) _ (tst_card hk hG x)).trans hQ)
    rw [hcard] at h
    refine le_trans (le_of_eq ?_) h
    unfold Pr
    rw [Ex_piW]
    congr 1
    funext ω
    have e : (ω ∈ Z x) ↔ (cur ω ∈ {ω | ((hit T (tst G part A x) ω).card : ℝ) <
        (tst G part A x).card * ((M * n : ℕ) * ((1 - δ) / m) - ((M * n : ℕ) / u : ℝ) ^ 2 / 2) -
          2 * δ * (M * n : ℕ)}) := by
      show ((hit T (tst G part A x) (cur ω)).card : ℝ) < bound x ↔
        ((hit T (tst G part A x) (cur ω)).card : ℝ) < _
      simp only [bound, hcard]
    by_cases h : ω ∈ Z x
    · exact (ite_eq_left h).trans (ite_eq_left (e.1 h)).symm
    · exact (ite_eq_right h).trans (ite_eq_right (mt e.2 h)).symm
  obtain ⟨ω, hω⟩ := symmetric_lll hW Z (fun x => univ ×ˢ ballF Q (R + 1) (anc part x))
    (fun x ω ω' h => by
      have : hit T (tst G part A x) (cur ω) = hit T (tst G part A x) (cur ω') := by
        refine filter_congr fun v hv => exists_congr fun c => ?_
        refine loc c.1 (part v) v (mem_piece.2 ⟨tst_sub x hv, rfl⟩) _ _ fun j hj => ?_
        refine h (c, j) (mem_product.2 ⟨mem_univ _, mem_ballF.2 ?_⟩)
        rw [Nat.add_comm]
        exact ball_trans (tst_near hv) (ball_mono hQ' le_rfl hj)
      exact congrArg (fun h : Finset V => (h.card : ℝ) < bound x) this)
    (fun x => univ.filter fun y => anc part y ∈ ball Q (2 * R + 2) (anc part x))
    (fun x y hy => by
      refine disjoint_left.2 fun p hp hp' => hy (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h1 := mem_ballF.1 (mem_product.1 hp).2
      have h2 := ball_symm (mem_ballF.1 (mem_product.1 hp').2)
      exact ball_mono le_rfl (by omega) (ball_trans h1 h2))
    _ (fun x => near_tests hk hG _ _) fun x =>
      (mul_le_mul_of_nonneg_left (rare x) (by positivity)).trans hL
  refine ⟨fun c => T c (cur ω c), fun c => pit _ _, fun x => ?_⟩
  have h := hω x
  have h' : bound x ≤ ((hit T (tst G part A x) (cur ω)).card : ℝ) := not_lt.1 h
  simp only [bound, hcard] at h'
  exact h'

end
end StrongColorability
