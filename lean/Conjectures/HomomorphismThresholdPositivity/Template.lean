import Conjectures.HomomorphismThresholdPositivity.Basic
import Conjectures.HomomorphismThresholdPositivity.Ramsey
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Window graphs and the template

The vertices of a window graph are the increasing `r`-tuples below `N`. Every vertex `v` of a
graph `H` has an offset `a v`, and two tuples are adjacent if they overlap like two windows at the
offsets of the ends of an edge of `H`. A walk in the window graph gives a list of edges of `H`
whose offset differences add up to the shift between its ends (`walk_shift`).

With distinct powers of the odd girth `g` of `H` as offsets, a closed walk shorter than `g` has even
length. This gives the template `lemma_four`.
-/

namespace HomomorphismThresholdPositivity

open Finset SimpleGraph

/-- The increasing `r`-tuples of integers below `N`. -/
abbrev Tup (r N : ℕ) := {x : Fin r → Fin N // StrictMono x}

/-- The window at the offset `i` of an increasing tuple. -/
def twin {r R N : ℕ} (z : Fin R → Fin N) (hz : StrictMono z) (i : ℕ) (h : i + r ≤ R) : Tup r N :=
  ⟨win z i h, fun p q hpq => hz (by simpa [win] using hpq)⟩

/-- Two tuples are adjacent if they overlap like windows at the offsets of two adjacent vertices
of `H`. -/
def windowGraph {W : Type*} (H : SimpleGraph W) (a : W → ℕ) (r N : ℕ) : SimpleGraph (Tup r N) where
  Adj x y := x ≠ y ∧ ∃ u v, H.Adj u v ∧ ∀ p q : Fin r, (q : ℤ) = p + (a v - a u) → y.1 p = x.1 q
  symm := ⟨fun x y ⟨hne, u, v, h, hs⟩ =>
    ⟨hne.symm, v, u, h.symm, fun p q hq => (hs q p (by omega)).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {W : Type*} {H : SimpleGraph W} {a : W → ℕ} {r N : ℕ}

/-- Windows of one sequence are adjacent if their offsets differ like those of an edge. -/
theorem windowGraph_adj {R : ℕ} (hr : 0 < r) {u v : W} (h : H.Adj u v) (hne : a u ≠ a v)
    {z : Fin R → Fin N} (hz : StrictMono z) {i j : ℕ} (hi : i + r ≤ R) (hj : j + r ≤ R)
    (hij : (j : ℤ) - i = a v - a u) :
    (windowGraph H a r N).Adj (twin z hz i hi) (twin z hz j hj) := by
  refine ⟨fun he => ?_, u, v, h, fun p q hq => ?_⟩
  · have h1 := congrFun (congrArg Subtype.val he) ⟨0, hr⟩
    have h2 := hz.injective h1
    simp only [Fin.mk.injEq] at h2
    omega
  · simp only [twin, win]
    congr 2
    omega

/-- The offset difference of an arc. -/
def diff (a : W → ℕ) (q : W × W) : ℤ := (a q.2 : ℤ) - a q.1

theorem abs_sum_diff_le {A : ℕ} (hA : ∀ u, a u ≤ A) (l : List (W × W)) :
    |(l.map (diff a)).sum| ≤ l.length * A := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have h1 := hA q.1
    have h2 := hA q.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, diff,
      add_mul, one_mul] at *
    rw [abs_le] at *
    constructor <;> omega

/-- The end of a walk is the start shifted by the sum of the offset differences of a list of arcs
of `H`, one for each step. -/
theorem walk_shift {A : ℕ} (hA : ∀ u, a u ≤ A) {x y : Tup r N}
    (w : (windowGraph H a r N).Walk x y) :
    ∃ l : List (W × W), (∀ q ∈ l, H.Adj q.1 q.2) ∧ l.length = w.length ∧
      ∀ p q : Fin r, w.length * A ≤ p → p + w.length * A < r →
        (q : ℤ) = p + (l.map (diff a)).sum → y.1 p = x.1 q := by
  induction w with
  | nil => exact ⟨[], by simp, rfl, fun p q _ _ h => by
      simp only [List.map_nil, List.sum_nil, add_zero, Nat.cast_inj] at h
      rw [Fin.ext h]⟩
  | cons h w ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    have h0 := h
    obtain ⟨-, u, v, huv, hs⟩ := h0
    refine ⟨(u, v) :: l, by simpa using ⟨huv, fun a b h => h1 (a, b) h⟩, by simp [h2], ?_⟩
    intro p q hp hp' hq
    have h4 := abs_sum_diff_le hA l
    rw [h2, abs_le] at h4
    have hu := hA u
    have hv := hA v
    simp only [List.map_cons, List.sum_cons, Walk.length_cons, add_mul, one_mul, diff] at *
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = p + (l.map (diff a)).sum :=
      Int.eq_ofNat_of_zero_le (a := p + (l.map (diff a)).sum) (by omega) |>.imp
        fun _ h => h.symm
    have hmr : m < r := by omega
    rw [h3 p ⟨m, hmr⟩ (by omega) (by omega) hm]
    exact hs ⟨m, hmr⟩ q (by simp only; omega)

/-- In a closed walk that is short for `r` the offset differences add up to zero. -/
theorem closed_walk_shift {A : ℕ} (hA : ∀ u, a u ≤ A) {x : Tup r N}
    (w : (windowGraph H a r N).Walk x x) (hr : 2 * (w.length * A) < r) :
    ∃ l : List (W × W), (∀ q ∈ l, H.Adj q.1 q.2) ∧ l.length = w.length ∧
      (l.map (diff a)).sum = 0 := by
  obtain ⟨l, h1, h2, h3⟩ := walk_shift hA w
  refine ⟨l, h1, h2, ?_⟩
  have h4 := abs_sum_diff_le hA l
  rw [h2, abs_le] at h4
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (w.length * A : ℕ) + (l.map (diff a)).sum :=
    Int.eq_ofNat_of_zero_le (a := (w.length * A : ℕ) + (l.map (diff a)).sum)
      (by push_cast at *; omega) |>.imp fun _ h => h.symm
  have hmr : m < r := by push_cast at *; omega
  have h5 := x.2.injective (h3 ⟨w.length * A, by omega⟩ ⟨m, hmr⟩ le_rfl (by simp only; omega) hm)
  rw [Fin.mk.injEq] at h5
  omega

/-- For large `N`, a map from the `r`-tuples that identifies two windows with offsets
`a u ≠ a v` in every increasing `R`-tuple identifies two windows at distance `d`. -/
theorem exists_twins {W : Type*} [Finite W] {a : W → ℕ} {R : ℕ} (ha : Function.Injective a)
    (hR : ∀ v, a v + r ≤ R) (d : ℕ) :
    ∃ N, ∀ (X : Type*) (f : Tup r N → X), (∀ (z : Fin R → Fin N) (hz : StrictMono z),
      ∃ u v, u ≠ v ∧ f (twin z hz (a u) (hR u)) = f (twin z hz (a v) (hR v))) →
    ∃ (z : Fin (d + r) → Fin N) (hz : StrictMono z),
      f (twin z hz 0 (by omega)) = f (twin z hz d le_rfl) := by
  classical
  obtain ⟨N, hN⟩ := exists_equal_windows ha hR d
  refine ⟨N, fun X f hf => ?_⟩
  let f' : (Fin r → ℕ) → Option X := fun x =>
    if h : StrictMono x ∧ ∀ i, x i < N then some (f ⟨fun i => ⟨x i, h.2 i⟩, h.1⟩) else none
  have hf' : ∀ {R : ℕ} (z : Fin R → Fin N) (hz : StrictMono z) (i : ℕ) (hi : i + r ≤ R),
      f' (win (fun j => (z j : ℕ)) i hi) = some (f (twin z hz i hi)) := by
    intro R z hz i hi
    simp only [f']
    rw [dite_eq_left ⟨fun p q hpq => hz (by simpa using hpq), fun p => (z _).2⟩]
    rfl
  obtain ⟨z, hz, hzN, he⟩ := hN (Setoid.ker f') (by
    intro z hz hzN
    obtain ⟨u, v, huv, h⟩ := hf (fun i => ⟨z i, hzN i⟩) hz
    refine ⟨u, v, huv, ?_⟩
    have h1 := hf' (fun i => ⟨z i, hzN i⟩) hz
    exact (h1 _ (hR u)).trans ((congrArg some h).trans (h1 _ (hR v)).symm))
  have hz' : StrictMono fun i : Fin (d + r) => (⟨z i, (hz i.2).trans hzN⟩ : Fin N) :=
    fun i j h => hz h
  refine ⟨_, hz', Option.some.inj ?_⟩
  rw [← hf' _ hz' 0 (by omega), ← hf' _ hz' d le_rfl]
  have h0 : (fun p : Fin r => z p) =
      win (fun i : Fin (d + r) => z i) 0 (by omega) := by
    funext p
    simp [win]
  exact (congrArg f' h0).symm.trans he

/-! ## Balanced lists of arcs -/

/-- A combination of powers of `B` with small coefficients vanishes only trivially. -/
theorem eq_zero_of_sum_pow {B : ℤ} : ∀ (m : ℕ) (c : Fin m → ℤ), (∀ i, |c i| < B) →
    ∑ i, c i * B ^ (i : ℕ) = 0 → c = 0 := by
  intro m
  induction m with
  | zero => exact fun c _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro c hc h
    have hB : 0 < B := (abs_nonneg _).trans_lt (hc 0)
    rw [Fin.sum_univ_succ] at h
    have h1 : ∑ i : Fin m, c i.succ * B ^ ((i.succ : Fin (m + 1)) : ℕ) =
        B * ∑ i : Fin m, c i.succ * B ^ (i : ℕ) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]
      ring
    rw [h1, Fin.val_zero, pow_zero, mul_one] at h
    have h0 : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ⟨-∑ i : Fin m, c i.succ * B ^ (i : ℕ), by rw [mul_neg]; omega⟩ (hc 0)
    rw [h0, zero_add] at h
    have h2 := ih (fun i => c i.succ) (fun i => hc _)
      ((mul_eq_zero.1 h).resolve_left hB.ne')
    funext i
    refine Fin.cases h0 (fun j => congrFun h2 j) i

variable [Fintype W] [DecidableEq W]

/-- The number of arcs into `w` minus the number of arcs out of `w`. -/
def flow (l : List (W × W)) (w : W) : ℤ :=
  (l.map fun q => (if q.2 = w then 1 else 0) - (if q.1 = w then 1 else 0)).sum

omit [Fintype W] in
theorem abs_flow_le (l : List (W × W)) (w : W) : |flow l w| ≤ l.length := by
  induction l with
  | nil => simp [flow]
  | cons q l ih =>
    simp only [flow, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [abs_le] at *
    push_cast
    split_ifs <;> constructor <;> omega

theorem sum_flow (l : List (W × W)) (h : W → ℤ) :
    (l.map fun q => h q.2 - h q.1).sum = ∑ w, flow l w * h w := by
  induction l with
  | nil => simp [flow]
  | cons q l ih =>
    simp only [flow, List.map_cons, List.sum_cons, add_mul, sum_add_distrib, sub_mul,
      sum_sub_distrib] at *
    simp [ih]

/-- The offsets of the template: distinct powers of `B`. -/
noncomputable def powOff (B : ℕ) (w : W) : ℕ := B ^ (Fintype.equivFin W w : ℕ)

omit [DecidableEq W] in
theorem powOff_injective {B : ℕ} (hB : 2 ≤ B) : Function.Injective (powOff (W := W) B) :=
  fun _ _ h => (Fintype.equivFin W).injective (Fin.ext (Nat.pow_right_injective hB h))

omit [DecidableEq W] in
theorem powOff_le {B : ℕ} (hB : 2 ≤ B) (w : W) : powOff B w ≤ B ^ Fintype.card W :=
  Nat.pow_le_pow_right (by omega) (Fin.is_lt _).le

/-- If the offset differences of fewer than `B` arcs add up to zero, the arcs are balanced. -/
theorem flow_eq_zero {B : ℕ} {l : List (W × W)} (hl : l.length < B)
    (h : (l.map (diff (powOff B))).sum = 0) : flow l = 0 := by
  have h1 := sum_flow l fun w => (powOff B w : ℤ)
  rw [show (l.map fun q => (powOff B q.2 : ℤ) - powOff B q.1).sum = 0 from h] at h1
  rw [← (Fintype.equivFin W).symm.sum_comp] at h1
  have h2 := eq_zero_of_sum_pow (B := B) _ (fun i => flow l ((Fintype.equivFin W).symm i))
    (fun i => (abs_flow_le l _).trans_lt (by exact_mod_cast hl)) (by
      rw [h1]
      refine sum_congr rfl fun i _ => ?_
      simp [powOff])
  funext w
  simpa using congrFun h2 (Fintype.equivFin W w)

/-- A balanced list of arcs that is shorter than all odd cycles has even length. -/
theorem even_of_balanced {g : ℕ} (hH : NoOdd H g) {l : List (W × W)}
    (hl : ∀ q ∈ l, H.Adj q.1 q.2) (hlg : l.length ≤ g) (h : flow l = 0) : Even l.length := by
  -- the graph of the arcs has at most `g` edges and hence no odd cycle
  let G : SimpleGraph W := fromEdgeSet {e | e ∈ l.map fun q => s(q.1, q.2)}
  have hG : ∀ q ∈ l, G.Adj q.1 q.2 := fun q hq => by
    rw [fromEdgeSet_adj]
    exact ⟨List.mem_map.2 ⟨q, hq, rfl⟩, (hl q hq).ne⟩
  have hle : G ≤ H := by
    intro x y hxy
    rw [fromEdgeSet_adj] at hxy
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hxy.1
    have := hl q hq
    rwa [← mem_edgeSet, he, mem_edgeSet] at this
  have hcol : G.Colorable 2 := by
    rw [two_colorable_iff_forall_loop_even]
    intro u w
    by_contra hw
    obtain ⟨b, c, h1, h2, -⟩ := exists_odd_cycle w (Nat.not_even_iff_odd.1 hw)
    have h3 := hH _ (c.mapLe hle) (by simpa using h2)
    have h4 : c.edges ⊆ l.map fun q => s(q.1, q.2) := fun e he => by
      have := c.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at this
      exact this.1
    have h5 := (h1.isCircuit.isTrail.edges_nodup.subperm h4).length_le
    simp only [Walk.length_edges, List.length_map, Walk.length_mapLe] at h5 h3
    omega
  obtain ⟨c⟩ := hcol
  have h1 := sum_flow l fun w => ((c w : ℕ) : ℤ)
  simp only [h, Pi.zero_apply, zero_mul, sum_const_zero] at h1
  have h2 : ∀ l' : List (W × W), (∀ q ∈ l', G.Adj q.1 q.2) →
      (Even (l'.map fun q => ((c q.2 : ℕ) : ℤ) - ((c q.1 : ℕ) : ℤ)).sum ↔ Even l'.length) := by
    intro l'
    induction l' with
    | nil => simp
    | cons q l' ih =>
      intro h
      have h3 := c.valid (h q (by simp))
      have h4 := ih fun q hq => h q (by simp [hq])
      have h5 := (c q.1).2
      have h6 := (c q.2).2
      have h7 : (c q.1 : ℕ) ≠ c q.2 := fun h => h3 (Fin.ext h)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Int.even_add, h4, Nat.even_add_one]
      have : ¬ Even (((c q.2 : ℕ) : ℤ) - ((c q.1 : ℕ) : ℤ)) := by
        rw [Int.even_iff]
        omega
      tauto
  exact (h2 l hG).1 (by rw [h1]; exact Even.zero)

omit [Fintype W] [DecidableEq W] in
/-- **Lemma 4.** For every finite graph `H` of odd girth `g` there is a finite graph `T` of odd
girth `g` such that every graph with a homomorphism from `T` contains `H`. -/
theorem lemma_four [Finite W] {g : ℕ} (hH : IsOddGirth H g) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), IsOddGirth T g ∧
      ∀ (X : Type) (F : SimpleGraph X), Nonempty (T →g F) → H ⊑ F := by
  classical
  have := Fintype.ofFinite W
  have hg := hH.three_le
  obtain ⟨-, ⟨b, c, hc, hcg⟩, hno⟩ := isOddGirth_iff.1 hH
  obtain ⟨u₀, v₀, huv⟩ : ∃ u v, H.Adj u v := by
    cases c with
    | nil => simp at hc
    | cons h _ => exact ⟨_, _, h⟩
  have hinj := powOff_injective (W := W) (B := g) (by omega)
  obtain ⟨u₁, v₁, huv₁, hlt⟩ : ∃ u v, H.Adj u v ∧ powOff g u < powOff g v := by
    rcases lt_or_gt_of_ne (hinj.ne huv.ne) with h | h
    · exact ⟨_, _, huv, h⟩
    · exact ⟨_, _, huv.symm, h⟩
  let A := g ^ Fintype.card W
  have hA : ∀ w : W, powOff g w ≤ A := powOff_le (by omega)
  let r := 2 * (g * A) + 1
  have hr : 0 < r := by omega
  have hR : ∀ w : W, powOff g w + r ≤ A + r := fun w => Nat.add_le_add_right (hA w) r
  obtain ⟨N, hN⟩ := exists_twins hinj hR (powOff g v₁ - powOff g u₁)
  let T := windowGraph H (powOff g) r N
  have himg : ∀ (X : Type) (F : SimpleGraph X), Nonempty (T →g F) → H ⊑ F := by
    rintro X F ⟨f⟩
    by_contra hF
    obtain ⟨z, hz, h⟩ := hN X f (by
      intro z hz
      by_contra hne
      push Not at hne
      exact hF ⟨⟨⟨fun w => f (twin z hz _ (hR w)), fun h =>
        f.map_adj (windowGraph_adj hr h (hinj.ne h.ne) hz _ _ rfl)⟩, fun u v h => by
          by_contra huv
          exact hne u v huv h⟩⟩)
    refine (f.map_adj (windowGraph_adj hr huv₁ hlt.ne hz (by omega) le_rfl ?_)).ne h
    omega
  refine ⟨_, inferInstance, T, isOddGirth_iff.2 ⟨hH.odd, ?_, ?_⟩, himg⟩
  · obtain ⟨f⟩ := himg _ T ⟨Hom.id⟩
    exact ⟨_, c.map f.toHom, hc.map f.injective, by simpa using hcg⟩
  · intro x w hw
    by_contra hlen
    have h1 : w.length ≤ g - 1 := not_lt.1 hlen
    have h2 : w.length * A ≤ g * A := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨l, h3, h4, h5⟩ := closed_walk_shift hA w (by omega)
    have h6 := even_of_balanced hno h3 (by omega) (flow_eq_zero (by omega) h5)
    rw [h4] at h6
    exact Nat.not_even_iff_odd.2 hw h6

end HomomorphismThresholdPositivity
