import Conjectures.FoxWigdersonRemovalThresholds.Embed
import Conjectures.FoxWigdersonRemovalThresholds.Shatter

/-!
# Tools for the upper bounds on the chromatic threshold

Greedy cliques in weighted graphs, colourings of unions of graphs, projections of dense sets in a
product of clusters, and the embedding of a graph into regular clusters.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

/-! ## Cliques in weighted graphs -/

open Classical in
/-- If the non-neighbours of every vertex have weight at most `μ`, a clique can be chosen greedily,
with the `a`-th vertex in a given set of weight more than `a μ`. -/
theorem exists_clique {κ : Type*} [Fintype κ] {R : SimpleGraph κ} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {μ : ℝ} (hμ : ∀ i, ∑ j with ¬ R.Adj i j, w j ≤ μ) : ∀ (m : ℕ) (A : Fin m → Finset κ),
    (∀ a : Fin m, ((a : ℕ) : ℝ) * μ < ∑ j ∈ A a, w j) →
    ∃ q : Fin m → κ, (∀ a, q a ∈ A a) ∧ ∀ a b, a ≠ b → R.Adj (q a) (q b) := by
  intro m
  induction m with
  | zero => exact fun A _ => ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ m ih =>
    intro A hA
    obtain ⟨q, h1, h2⟩ := ih (fun a => A a.castSucc) fun a => by simpa using hA a.castSucc
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ A (Fin.last m), ∀ a, R.Adj (q a) x := by
      by_contra! hcon
      have h3 : ∑ x ∈ A (Fin.last m), w x ≤
          ∑ x ∈ A (Fin.last m), ∑ a, if ¬ R.Adj (q a) x then w x else 0 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨a, ha⟩ := hcon x hx
        refine le_trans ?_ (single_le_sum (f := fun a => if ¬ R.Adj (q a) x then w x else 0)
          (fun a _ => ?_) (mem_univ a))
        · simp [ha]
        · split_ifs
          · exact le_rfl
          · exact hw x
      rw [sum_comm] at h3
      have h4 : ∀ a, (∑ x ∈ A (Fin.last m), if ¬ R.Adj (q a) x then w x else 0) ≤ μ := by
        intro a
        refine le_trans ?_ (hμ (q a))
        rw [sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ?_
        split_ifs
        · exact le_rfl
        · exact hw x
      have h5 := h3.trans (sum_le_card_nsmul _ _ _ fun a _ => h4 a)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      have h6 := hA (Fin.last m)
      rw [Fin.val_last] at h6
      linarith
    refine ⟨Fin.snoc q x, fun a => ?_, fun a b => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · simpa using hx
      · simpa using h1 a
    · refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
      · exact fun h => absurd rfl h
      · intro _; simpa using (hx' b).symm
      · intro _; simpa using hx' a
      · intro h
        simpa using h2 a b fun h' => h (congrArg _ h')

/-! ## Colourings of unions -/

/-- If every edge of `G` lies in one of the graphs `X i`, and `G` has large chromatic number, then
one of these graphs has large chromatic number. -/
theorem exists_not_colorable_of_edge_cover {V ι : Type*} [Fintype ι] {G : SimpleGraph V}
    (X : ι → SimpleGraph V) (hX : ∀ x y, G.Adj x y → ∃ i, (X i).Adj x y) {n : ℕ}
    (h : ¬ G.Colorable (n ^ Fintype.card ι)) : ∃ i, ¬ (X i).Colorable n := by
  classical
  by_contra! hcon
  refine h ?_
  have h1 : G.Coloring (ι → Fin n) := Coloring.mk (fun x i => (hcon i).some x) fun {x y} hxy he => by
    obtain ⟨i, hi⟩ := hX x y hxy
    exact (hcon i).some.valid hi (congrFun he i)
  simpa using h1.colorable

theorem not_colorable_induce_univ {V : Type*} {G : SimpleGraph V} {n : ℕ} (h : ¬ G.Colorable n) :
    ¬ (G.induce Set.univ).Colorable n := fun ⟨c⟩ =>
  h ⟨Coloring.mk (fun x => c ⟨x, trivial⟩) fun {x y} hxy =>
    c.valid (show (G.induce Set.univ).Adj ⟨x, trivial⟩ ⟨y, trivial⟩ from hxy)⟩

/-! ## Dense subsets of clusters and of products of clusters -/

theorem card_filter_coe {V : Type*} (Q : Finset V) (P : V → Prop) [DecidablePred P] :
    (univ.filter fun v : Q => P v).card = (Q.filter P).card := by
  classical
  refine card_bij (fun v _ => v.1) (fun v hv => ?_) (fun v _ w _ h => Subtype.ext h) fun v hv => ?_
  · exact mem_filter.2 ⟨v.2, (mem_filter.1 hv).2⟩
  · exact ⟨⟨v, (mem_filter.1 hv).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩, rfl⟩

/-- A projection of a dense set in a product of finite sets is dense. -/
theorem density_pi {V : Type*} {m : ℕ} (Q : Fin m → Finset V) (hQ : ∀ k, (Q k).Nonempty)
    (R : Finset (∀ k, Q k)) {c : ℝ} (hR : c * Fintype.card (∀ k, Q k) ≤ ‖R‖) (k : Fin m)
    (P : V → Prop) [DecidablePred P] (hP : ∀ p ∈ R, P (p k)) :
    c * ‖Q k‖ ≤ ‖(Q k).filter P‖ := by
  classical
  have h1 : R ⊆ Fintype.piFinset fun j => if j = k then univ.filter fun v : Q j => P v else univ := by
    intro p hp
    refine Fintype.mem_piFinset.2 fun j => ?_
    split_ifs with h
    · subst h
      exact mem_filter.2 ⟨mem_univ _, hP p hp⟩
    · exact mem_univ _
  have h2 := card_le_card h1
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ k), ite_eq_left rfl,
    card_filter_coe] at h2
  have h3 : ∏ j ∈ univ.erase k, (if j = k then univ.filter fun v : Q j => P v else univ).card =
      ∏ j ∈ univ.erase k, (Q j).card := by
    refine prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (ne_of_mem_erase hj), card_univ, Fintype.card_coe]
  rw [h3] at h2
  rw [Fintype.card_pi, ← mul_prod_erase univ _ (mem_univ k)] at hR
  simp only [Fintype.card_coe] at hR
  have h4 : (0 : ℝ) < ((∏ j ∈ univ.erase k, (Q j).card : ℕ) : ℝ) := by
    exact_mod_cast prod_pos fun j _ => (hQ j).card_pos
  have h5 : ‖R‖ ≤ ‖(Q k).filter P‖ * ((∏ j ∈ univ.erase k, (Q j).card : ℕ) : ℝ) := by
    exact_mod_cast h2
  refine le_of_mul_le_mul_right ?_ h4
  push_cast at hR h5 ⊢
  linarith

/-! ## Embedding into clusters -/

open Classical in
/-- Embedding a graph into regular clusters. The vertices in `S` have fixed images. Every other
vertex `v` belongs to the cluster `Q (f v)`, where the images of its neighbours in `S` are joined to
a dense subset `A (f v)`. -/
theorem embed_clusters (ι : Type) [Fintype ι] (h : ℕ) {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    (hd1 : d ≤ 1) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ M : ℕ, 0 < M → ∃ n₀ : ℕ, ∀ (W V : Type) [Fintype W]
    [Fintype V] (H : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (φ : W → V) (f : W → ι)
    (Q A : ι → Finset V) (Γ : SimpleGraph ι) (ε : ℝ), Fintype.card W = h → n₀ ≤ Fintype.card V →
    0 < Fintype.card V → ε ≤ ε₀ →
    (∀ i j, Γ.Adj i j → LowerReg G ε d (Q i) (Q j)) → (∀ i, A i ⊆ Q i) →
    (∀ i, ρ * ‖Q i‖ ≤ ‖A i‖) → (∀ i, (Fintype.card V : ℝ) ≤ 2 * M * ‖Q i‖) →
    Set.InjOn φ S → (∀ u ∈ S, ∀ v ∈ S, H.Adj u v → G.Adj (φ u) (φ v)) →
    (∀ u ∈ S, ∀ v ∉ S, H.Adj u v → ∀ a ∈ A (f v), G.Adj (φ u) a) →
    (∀ u ∉ S, ∀ v ∉ S, H.Adj u v → Γ.Adj (f u) (f v)) → H ⊑ G := by
  let e := Fintype.equivFin ι
  set m := Fintype.card ι with hm
  obtain ⟨ε₀, hε₀, c, hc, hcount⟩ := count_tuples m hd hd1 hρ
  refine ⟨ε₀, hε₀, fun M hM => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨n₀, hn₀⟩ := exists_embedding h m (β := c * (1 / (2 * M)) ^ m) (by positivity)
  refine ⟨n₀, fun W V _ _ H G S φ f Q A Γ ε hW hn hn' hε h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  refine hn₀ W V H G S φ (fun u => e (f u)) (fun s => (∀ i, s (e i) ∈ A i) ∧
    ∀ i j, Γ.Adj i j → G.Adj (s (e i)) (s (e j))) hW hn hn' h5 h6
    (fun s hs u hu v hv huv => h7 u hu v hv huv _ (hs.1 _))
    (fun u hu v hv huv he => (h8 u hu v hv huv).ne (e.injective he))
    (fun s hs u hu v hv huv => hs.2 _ _ (h8 u hu v hv huv))
    ⟨_, fun s hs => ?_, le_trans ?_ (hcount V G (fun a => Q (e.symm a)) (fun a => A (e.symm a))
      (fun a b => Γ.Adj (e.symm a) (e.symm b)) ε hε (fun a b _ hab => h1 _ _ hab)
      (fun a => h2 _) fun a => h3 _)⟩
  · obtain ⟨g1, g2⟩ := (mem_filter.1 hs).2
    refine ⟨fun i => by simpa using g1 (e i), fun i j hij => ?_⟩
    have hne : e i ≠ e j := fun h => hij.ne (e.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact g2 _ _ h (by simpa using hij)
    · exact (g2 _ _ h (by simpa using hij.symm)).symm
  · rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h9 : ∀ a : Fin m, 1 / (2 * M) * (Fintype.card V : ℝ) ≤ ‖Q (e.symm a)‖ := fun a => by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact h4 _
    calc _ = ∏ _a : Fin m, 1 / (2 * M) * (Fintype.card V : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun a _ => h9 a

end FoxWigdersonRemovalThresholds
