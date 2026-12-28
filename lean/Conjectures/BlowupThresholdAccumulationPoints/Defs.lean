import Conjectures.BlowupThresholdInterval.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Ring

/-!
# The graphs `H m k`

The blowup threshold itself is defined in `Conjectures.BlowupThresholdInterval.Defs`. This file
defines the graphs `H_{m,k}` of the written proof, and shows that they are connected, have
chromatic number `m + 1` and contain `K m k` disjoint copies of the complete graph on `m + 1`
vertices.
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph

/-- The number `K = (m-1)(k-1) + k`. -/
def K (m k : ℕ) : ℕ := (m - 1) * (k - 1) + k

lemma K_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : K m k = m * (k - 1) + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  simp only [K, Nat.add_sub_cancel]
  ring

/-- The vertices of `H m k`: the `2K+1` vertices `u i a` of each of the `m-1` independent sets
`U_i`, the ends `f j b` of the `k` disjoint edges `f_j`, and the vertices `q i x` of the
`(m-1)(k-1)` complete graphs `Q_i` on `m+1` vertices. All indices start at `0`. -/
inductive HV (m k : ℕ) : Type
  | u (i : Fin (m - 1)) (a : Fin (2 * K m k + 1))
  | f (j : Fin k) (b : Bool)
  | q (i : Fin ((m - 1) * (k - 1))) (x : Fin (m + 1))
  deriving DecidableEq, Fintype

/-- The edges of `H m k`, each listed in at least one direction. The vertex `w` of the written
proof is the first vertex of the first set `U_i`; it is joined to the first vertex of each `Q_i`. -/
def HRel {m k : ℕ} : HV m k → HV m k → Prop
  | .u i _, .u i' _ => i ≠ i'
  | .u _ _, .f _ _ => True
  | .f j b, .f j' b' => j = j' ∧ b ≠ b'
  | .q i x, .q i' x' => i = i' ∧ x ≠ x'
  | .u i a, .q _ x => i.val = 0 ∧ a.val = 0 ∧ x.val = 0
  | _, _ => False

/-- The graph `H_{m,k}` of the written proof. -/
def H (m k : ℕ) : SimpleGraph (HV m k) := SimpleGraph.fromRel HRel

variable {m k : ℕ}

lemma H_adj {a b : HV m k} (h : HRel a b) (hne : a ≠ b) : (H m k).Adj a b :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩

lemma H_isContained {V : Type*} {G : SimpleGraph V} (g : HV m k → V)
    (hg : Function.Injective g) (h : ∀ a b, HRel a b → G.Adj (g a) (g b)) : H m k ⊑ G := by
  refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
  intro a b hab
  rcases (SimpleGraph.fromRel_adj _ _ _).1 hab with ⟨-, h1 | h1⟩
  · exact h _ _ h1
  · exact (h _ _ h1).symm

/-- A proper colouring of `H m k` with `m+1` colours. -/
def Hcol : HV m k → ℕ
  | .u i _ => i.val
  | .f _ b => if b then m - 1 else m
  | .q _ x => if x.val = m then 0 else x.val + 1

lemma Hcol_lt (a : HV m k) : Hcol a < m + 1 := by
  rcases a with ⟨i, a⟩ | ⟨j, b⟩ | ⟨i, x⟩
  · simp only [Hcol]; omega
  · simp only [Hcol]; split_ifs <;> omega
  · simp only [Hcol]; split_ifs <;> omega

lemma Hcol_ne (hm : 2 ≤ m) {a b : HV m k} (h : (H m k).Adj a b) : Hcol a ≠ Hcol b := by
  have key : ∀ a b : HV m k, HRel a b → Hcol a ≠ Hcol b := by
    rintro (⟨i, a⟩ | ⟨j, b⟩ | ⟨i, x⟩) (⟨i', a'⟩ | ⟨j', b'⟩ | ⟨i', x'⟩) h <;>
      simp only [HRel] at h <;> simp only [Hcol]
    · exact fun e => h (Fin.ext e)
    · split_ifs <;> omega
    · split_ifs <;> omega
    · obtain ⟨-, h⟩ := h
      cases b <;> cases b' <;> simp_all <;> omega
    · obtain ⟨-, h⟩ := h
      have : x.val ≠ x'.val := fun e => h (Fin.ext e)
      split_ifs <;> omega
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨-, h1 | h1⟩
  · exact key _ _ h1
  · exact (key _ _ h1).symm

lemma H_colorable (hm : 2 ≤ m) : (H m k).Colorable (m + 1) :=
  ⟨SimpleGraph.Coloring.mk (fun a => (⟨Hcol a, Hcol_lt a⟩ : Fin (m + 1)))
    fun h e => Hcol_ne hm h (congrArg Fin.val e)⟩

lemma Nindex_pos (hm : 2 ≤ m) (hk : 2 ≤ k) : 0 < (m - 1) * (k - 1) :=
  Nat.mul_pos (by omega) (by omega)

/-- `H m k` has chromatic number `m+1`. -/
theorem H_chromaticNumber (hm : 2 ≤ m) (hk : 2 ≤ k) : (H m k).chromaticNumber = (m + 1 : ℕ) := by
  refine le_antisymm (H_colorable hm).chromaticNumber_le ?_
  let g : Fin (m + 1) ↪ HV m k := ⟨fun x => .q ⟨0, Nindex_pos hm hk⟩ x, fun x y h => by
    simpa using h⟩
  have hc : (H m k).IsClique ((Finset.univ.map g : Finset (HV m k)) : Set (HV m k)) := by
    intro a ha b hb hab
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact H_adj ⟨rfl, fun e => hab (by rw [e])⟩ hab
  have := hc.card_le_chromaticNumber
  simpa using this

/-- `H m k` is connected. -/
theorem H_connected (hm : 2 ≤ m) (hk : 1 ≤ k) : (H m k).Connected := by
  let w : HV m k := .u ⟨0, by omega⟩ ⟨0, by omega⟩
  have hf : ∀ i a j b, (H m k).Adj (.u i a) (.f j b) := fun i a j b => H_adj trivial (by simp)
  have key : ∀ a : HV m k, (H m k).Reachable w a := by
    rintro (⟨i, a⟩ | ⟨j, b⟩ | ⟨i, x⟩)
    · exact (hf _ _ ⟨0, hk⟩ false).reachable.trans (hf i a ⟨0, hk⟩ false).symm.reachable
    · exact (hf _ _ j b).reachable
    · have h0 : (H m k).Reachable w (.q i ⟨0, by omega⟩) :=
        SimpleGraph.Adj.reachable (H_adj ⟨rfl, rfl, rfl⟩ (by simp [w]))
      by_cases hx : (⟨0, by omega⟩ : Fin (m + 1)) = x
      · rw [← hx]; exact h0
      · exact h0.trans (SimpleGraph.Adj.reachable (H_adj ⟨rfl, hx⟩ (by simpa using hx)))
  have : Nonempty (HV m k) := ⟨w⟩
  exact SimpleGraph.Connected.mk fun a b => (key a).symm.trans (key b)

/-- The vertices of `k + (m-1)(k-1)` disjoint complete graphs on `m+1` vertices in `H m k`: each
edge `f_j` with one vertex of each `U_i`, and the graphs `Q_i`. -/
def tr : Fin k ⊕ Fin ((m - 1) * (k - 1)) → Fin (m + 1) → HV m k
  | .inl j, x => if hx : x.val < m - 1 then .u ⟨x, hx⟩ ⟨j, by unfold K; omega⟩
      else .f j (decide (x.val = m))
  | .inr i, x => .q i x

lemma tr_adj (i : Fin k ⊕ Fin ((m - 1) * (k - 1))) {x y : Fin (m + 1)} (h : x ≠ y) :
    (H m k).Adj (tr i x) (tr i y) := by
  have h' : x.val ≠ y.val := fun e => h (Fin.ext e)
  rcases i with j | i
  · simp only [tr]
    split_ifs with h1 h2 h2
    · exact H_adj (by simpa [HRel] using h') (by simpa using h')
    · exact H_adj trivial (by simp)
    · refine SimpleGraph.Adj.symm (H_adj ?_ ?_)
      · trivial
      · simp
    · have : decide (x.val = m) ≠ decide (y.val = m) := by
        rw [Ne, decide_eq_decide]; omega
      exact H_adj ⟨rfl, this⟩ (by simpa using this)
  · exact H_adj ⟨rfl, h⟩ (by simpa [tr] using h)

lemma tr_inj {i j : Fin k ⊕ Fin ((m - 1) * (k - 1))} {x y : Fin (m + 1)}
    (h : tr i x = tr j y) : i = j := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [tr] at h
  · split_ifs at h
    · simp only [HV.u.injEq, Fin.mk.injEq] at h
      rw [Fin.ext h.2]
    · simp only [HV.f.injEq] at h
      rw [h.1]
  · split_ifs at h
  · split_ifs at h
  · simp only [HV.q.injEq] at h; rw [h.1]

end BlowupThresholdAccumulationPoints
