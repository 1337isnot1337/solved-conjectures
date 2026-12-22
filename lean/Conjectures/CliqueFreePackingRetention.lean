import Conjectures.CliqueFreePackingLocal
import Conjectures.CliqueFreePackingSampling

/-! Delete both ends of each sampled conflict. The event that a board
misses a critical rectangle depends only on its closed neighborhood.
Thus the square of the neighborhood size bounds its dependency degree. -/

namespace CliqueFreePacking.Sampling

open Finset
open scoped Classical
noncomputable section

variable {B V : Type*} {k d : ℕ} {G : SimpleGraph V}
    {D : B → Board k V} {near : B → Finset B}

abbrev Cell (B : Type*) (k : ℕ) (V : Type*) := B × Fin k × V

/-- The input retained predicate specifies the available cells. -/
def keep (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B)
    (ω : Cell B k V → Bool) (b : B) (i : Fin k) (v : V) :=
  (D b).retained i v ∧ ω (b,i,v) ∧
    ∀ c ∈ near b, b ≠ c → ∀ u ∈ (D c).cols, i ∈ (D c).rows →
      (D c).retained i u → G.Adj v u → ¬ω (c,i,u)

private theorem subset_allowed {ω : Cell B k V → Bool} {b : B} {i : Fin k} {v : V}
    (h : (sampled (D b) (keep G D near ω b)).Allowed i v) : (D b).Allowed i v := by
  unfold Board.Allowed at h ⊢
  by_cases hi : i ∈ (D b).rows
  · rw [dite_eq_left (show i ∈ (sampled (D b) (keep G D near ω b)).rows from hi)] at h
    rw [dite_eq_left hi]
    exact ⟨h.1,h.2.1⟩
  · rw [dite_eq_right (show i ∉ (sampled (D b) (keep G D near ω b)).rows from hi)] at h
    rw [dite_eq_right hi]
    exact h

/-- Old choices are assumed conflict-free with all allowed choices
on other boards. Every possible conflict is local to the given sets. -/
def LocalConflicts (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B) :=
  ∀ b c, b ≠ c → ∀ i v u, (D b).Allowed i v → (D c).Allowed i u →
    G.Adj v u → i ∈ (D b).rows ∧ i ∈ (D c).rows ∧ c ∈ near b

theorem compatible (h : LocalConflicts G D near) (ω : Cell B k V → Bool)
    (b c : B) (hne : b ≠ c) (i : Fin k) (v u : V)
    (hv : (sampled (D b) (keep G D near ω b)).Allowed i v)
    (hu : (sampled (D c) (keep G D near ω c)).Allowed i u) : ¬ G.Adj v u := by
  intro he
  obtain ⟨hb,hc,hn⟩ := h b c hne i v u (subset_allowed hv) (subset_allowed hu) he
  rw [Board.Allowed,dite_eq_left (show i ∈ (sampled (D b) (keep G D near ω b)).rows from hb)] at hv
  rw [Board.Allowed,dite_eq_left (show i ∈ (sampled (D c) (keep G D near ω c)).rows from hc)] at hu
  exact hv.2.2.2 c hn hne u hu.1 hc hu.2.1 he hu.2.2.1

private theorem determined (self : ∀ b, b ∈ near b) (b : B)
    (ω ω' : Cell B k V → Bool) (he : ∀ j, j.1 ∈ near b → ω j = ω' j) :
    successful D (keep G D near) b ω ↔ successful D (keep G D near) b ω' := by
  have eq : keep G D near ω b = keep G D near ω' b := by
    funext i v
    apply propext
    have hself := he (b,i,v) (self b)
    unfold keep
    rw [hself]
    constructor
    · rintro ⟨hv,hok,h⟩
      refine ⟨hv,hok,fun c hc hne u hu hi ha hed => ?_⟩
      rw [← he (c,i,u) hc]
      exact h c hc hne u hu hi ha hed
    · rintro ⟨hv,hok,h⟩
      refine ⟨hv,hok,fun c hc hne u hu hi ha hed => ?_⟩
      rw [he (c,i,u) hc]
      exact h c hc hne u hu hi ha hed
  unfold successful
  rw [eq]

variable [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]

theorem distant (G : SimpleGraph V) (D : B → Board k V) (p : Cell B k V → ℝ)
    (self : ∀ b, b ∈ near b) (sym : ∀ b c, b ∈ near c → c ∈ near b)
    (b : B) (T : Finset B) (hd : Disjoint T ((near b).biUnion near)) :
    prob (law p) (bad (successful D (keep G D near)) b ∩ avoid (successful D (keep G D near)) T) =
      prob (law p) (bad (successful D (keep G D near)) b) *
        prob (law p) (avoid (successful D (keep G D near)) T) := by
  apply law_independent p (univ.filter fun j => j.1 ∈ near b)
  · intro ω ω' he h
    have eq := determined (G:=G) (D:=D) self b ω ω'
      (fun j hj => he j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    simp only [bad,mem_filter,mem_univ,true_and] at h ⊢
    exact fun h' => h (eq.mpr h')
  · intro ω ω' he h
    rw [mem_avoid] at h ⊢
    intro c hc
    refine (determined self c ω ω' ?_).mp (h c hc)
    intro j hj
    apply he
    intro hmem
    exact disjoint_left.mp hd hc (mem_biUnion.mpr ⟨j.1,(mem_filter.mp hmem).2,sym _ _ hj⟩)

/-- The simultaneous completion step reduces to an unconditional
failure bound for each individual board under the independent flags. -/
theorem retention (G : SimpleGraph V) (D : B → Board k V)
    (parts : ∀ v, ∃! b, v ∈ (D b).part)
    (p : Cell B k V → ℝ) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (self : ∀ b, b ∈ near b) (sym : ∀ b c, b ∈ near c → c ∈ near b)
    (hc : LocalConflicts G D near) (degree : ∀ b, (near b).card ≤ d)
    (rare : ∀ b, 4 * (((d*d:ℕ):ℝ)+1) *
      prob (law p) (bad (successful D (keep G D near)) b) ≤ 1) :
    ∃ T : Fin k → Set V, (∀ v, ∃! i, v ∈ T i) ∧
      (∀ i b, ∃! v, v ∈ T i ∧ v ∈ (D b).part) ∧
      (∀ i, (T i).Pairwise fun v u => ¬ G.Adj v u) ∧
      ∀ b i, (D b).old i ∈ T i.val := by
  apply completion G D parts (keep G D near) (law_nonneg hp hp') (law_sum p)
    (fun b => (near b).biUnion near) (d*d) _ (fun b T _ h => by
      convert distant G D p self sym b T h using 1
      congr 1
      ext ω
      simp only [mem_inter])
    rare (compatible hc)
  intro b
  exact (card_biUnion_le_card_mul _ _ d (fun c _ => degree c)).trans
    (Nat.mul_le_mul_right _ (degree b))

end
end CliqueFreePacking.Sampling
