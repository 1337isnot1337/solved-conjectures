import BoyerForts
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Sort

/-!
# Counting blocked sets on paths

We prove the path coefficient formula of Boyer et al., Proposition 5,
using fort certificates. In increasing order, moving the i-th chosen vertex
left by i positions (numbering from one) removes the prescribed gaps.
-/

namespace Boyer
open Finset SimpleGraph

variable {n k : ℕ}

/-- Every vertex outside a fort on a path lies between two vertices of the
fort. Propagate this property from a vertex of the nonempty fort. -/
private theorem fort_neighbours {F : Finset (Fin n)} (hF : IsFort (pathGraph n) F)
    (v : Fin n) : v ∈ F ∨ ∃ a ∈ F, ∃ b ∈ F, a.val + 1 = v.val ∧ v.val + 1 = b.val := by
  obtain ⟨w, hw⟩ := hF.1
  have reach := (reachable_iff_reflTransGen w v).mp (preconnected_pathGraph n w v)
  induction reach with
  | refl => exact Or.inl hw
  | @tail x y _ edge ih =>
    by_cases hy : y ∈ F
    · exact Or.inl hy
    have hx : x ∈ F := by
      rcases ih with hx | ⟨a, ha, b, hb, hax, hxb⟩
      · exact hx
      have adj := pathGraph_adj.mp edge
      have h : y = a ∨ y = b := by omega
      rcases h with rfl | rfl <;> contradiction
    have pos : 0 < #((pathGraph n).neighborFinset y ∩ F) :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_neighborFinset ..).mpr edge.symm, hx⟩⟩
    have ne := hF.2 y hy
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 <
      #((pathGraph n).neighborFinset y ∩ F) by omega)
    simp only [mem_inter, mem_neighborFinset, pathGraph_adj] at ha hb
    right
    rcases ha.1 with h | h
    · exact ⟨b, hb.2, a, ha.2, by omega, h⟩
    · exact ⟨a, ha.2, b, hb.2, h, by omega⟩

/-- The blocked sets are precisely the independent sets of interior vertices. -/
private theorem path_blocked_iff (hn : 0 < n) (S : Finset (Fin n)) :
    Blocked (pathGraph n) S ↔
      ∀ x ∈ S, 0 < x.val ∧ x.val + 1 < n ∧ ∀ y ∈ S, x.val + 1 ≠ y.val := by
  constructor
  · rintro ⟨F, hF, hd⟩ x hx
    obtain ⟨a, _, b, hb, ha', hb'⟩ := (fort_neighbours hF x).resolve_left
      (disjoint_left.mp hd hx)
    refine ⟨by omega, by omega, ?_⟩
    intro y hy hxy
    have h : y = b := Fin.ext (hxy.symm.trans hb')
    exact disjoint_left.mp hd hy (h.symm ▸ hb)
  intro h
  refine ⟨Sᶜ, ⟨?_, ?_⟩, disjoint_compl_right⟩
  · refine ⟨⟨0, hn⟩, mem_compl.mpr fun hx => ?_⟩
    exact (Nat.lt_irrefl 0) (h _ hx).1
  intro x hx
  have hxS : x ∈ S := by simpa using hx
  obtain ⟨hlo, hhi, gap⟩ := h x hxS
  let a : Fin n := ⟨x.val - 1, by omega⟩
  let b : Fin n := ⟨x.val + 1, hhi⟩
  have ha : a.val + 1 = x.val := Nat.sub_add_cancel hlo
  have hb : x.val + 1 = b.val := rfl
  apply ne_of_gt
  apply one_lt_card.mpr
  refine ⟨a, ?_, b, ?_, by omega⟩
  · exact mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (pathGraph_adj.mpr (Or.inr ha)),
      mem_compl.mpr fun haS => (h a haS).2.2 x hxS ha⟩
  · exact mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (pathGraph_adj.mpr (Or.inl hb)),
      mem_compl.mpr fun hbS => gap b hbS hb⟩

/-- Insert the left margin and the gaps between consecutive choices. -/
private def spread (n : ℕ) (f : Fin k → Fin (n - k - 1)) (i : Fin k) : Fin n :=
  ⟨(f i).val + i.val + 1, by have := (f i).isLt; omega⟩

private theorem spread_strict (n : ℕ) {f : Fin k → Fin (n - k - 1)} (hf : StrictMono f) :
    StrictMono (spread n f) := by
  intro i j hij
  have := hf hij
  simp only [Fin.lt_def, spread]
  omega

private theorem spread_blocked (hn : 0 < n) {f : Fin k → Fin (n - k - 1)} (hf : StrictMono f) :
    univ.image (spread n f) ∈ blockedSets (pathGraph n) k := by
  refine (mem_blockedSets ..).mpr ⟨?_, (path_blocked_iff hn _).mpr ?_⟩
  · rw [card_image_of_injective _ (spread_strict n hf).injective, card_univ, Fintype.card_fin]
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have := (f i).isLt
  refine ⟨by simp [spread], by simp only [spread]; omega, ?_⟩
  intro y hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  simp only [spread]
  rcases lt_or_ge i j with hij | hji
  · have := hf hij
    omega
  · have := hf.monotone hji
    omega

/-- Compress the gaps. The difference between the selected position and
the index increases strictly, so its first and last values bound its range. -/
private theorem compress {S : Finset (Fin n)} (hn : 0 < n)
    (c : S.card = k) (hs : Blocked (pathGraph n) S) :
    ∃ f : Fin k → Fin (n - k - 1), StrictMono f ∧ spread n f = ⇑(S.orderEmbOfFin c) := by
  cases k with
  | zero => exact ⟨Fin.elim0, fun {i} => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
  | succ k =>
    let g := S.orderEmbOfFin c
    have spec (i : Fin (k + 1)) := (path_blocked_iff hn _).mp hs (g i) (S.orderEmbOfFin_mem c i)
    let a (i : Fin (k + 1)) : ℤ := (g i).val - (i.val : ℤ) - 1
    have inc : StrictMono a := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have step := g.strictMono (Fin.castSucc_lt_succ (i := i))
      have gap := (spec i.castSucc).2.2 (g i.succ) (S.orderEmbOfFin_mem c i.succ)
      simp only [a, Fin.val_succ, Fin.val_castSucc]
      omega
    have bounds (i : Fin (k + 1)) : 0 ≤ a i ∧ a i < ↑(n - (k + 1) - 1 : ℕ) := by
      have lo := inc.monotone (Fin.zero_le i)
      have hi := inc.monotone (Fin.le_last i)
      have left := (spec 0).1
      have right := (spec (Fin.last k)).2.1
      simp only [a, Fin.val_last, Fin.val_zero] at lo hi ⊢
      omega
    let f (i : Fin (k + 1)) : Fin (n - (k + 1) - 1) :=
      ⟨(a i).toNat, by have := bounds i; omega⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      have := inc hij
      have := (bounds i).1
      simp only [Fin.lt_def, f]
      omega
    · funext i
      apply Fin.ext
      have lo := (bounds i).1
      change (spread n f i).val = (g i).val
      simp only [spread, f, a] at lo ⊢
      omega

/-- The exact number of blocked `k`-sets on a nonempty path, including
the empty set at size zero and the zero coefficients for large `k`. -/
theorem path_count {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (blockedSets (pathGraph n) k).card = (n - k - 1).choose k := by
  have total : #(powersetCard k (univ : Finset (Fin (n - k - 1)))) =
      (n - k - 1).choose k := by simp
  rw [← total]
  symm
  refine card_bij (fun A ha =>
    univ.image (spread n (A.orderEmbOfFin (mem_powersetCard_univ.mp ha)))) ?_ ?_ ?_
  · intro A ha
    exact spread_blocked hn (A.orderEmbOfFin (mem_powersetCard_univ.mp ha)).strictMono
  · -- An increasing enumeration is determined by its range.
    intro A ha B hb eq
    have ca := mem_powersetCard_univ.mp ha
    have cb := mem_powersetCard_univ.mp hb
    have fa := spread_strict n (A.orderEmbOfFin ca).strictMono
    have fb := spread_strict n (B.orderEmbOfFin cb).strictMono
    have same := (fa.range_inj_of_wellFoundedLT fb).mp (by
      simpa using congrArg (fun C : Finset (Fin n) => (C : Set (Fin n))) eq)
    have original : ⇑(A.orderEmbOfFin ca) = ⇑(B.orderEmbOfFin cb) := by
      funext i
      have hi := congrFun same i
      simp only [spread, Fin.mk.injEq, Nat.add_left_inj] at hi
      exact Fin.ext hi
    rw [← A.image_orderEmbOfFin_univ ca, original, image_orderEmbOfFin_univ]
  · -- The compressed enumeration recovers a preimage.
    intro S hs
    obtain ⟨c, hS⟩ := (mem_blockedSets ..).mp hs
    obtain ⟨f, hf, eq⟩ := compress hn c hS
    have cf : (univ.image f).card = k := by
      rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
    refine ⟨univ.image f, mem_powersetCard_univ.mpr cf, ?_⟩
    have hf' := orderEmbOfFin_unique cf (fun i => mem_image_of_mem f (mem_univ i)) hf
    rw [← hf', eq, image_orderEmbOfFin_univ]

end Boyer
