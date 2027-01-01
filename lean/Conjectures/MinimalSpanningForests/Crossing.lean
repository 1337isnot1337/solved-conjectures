import Conjectures.MinimalSpanningForests.Barrier
import Conjectures.MinimalSpanningForests.Uniqueness

/-!
# Passing a face without touching its large cluster

`Cr x` is the event of Section 6: some open path in the bush of the face of `x` joins two vertices of
the line of `x` on different sides of `x`, and it is not joined to the infinite open `A`-cluster of
the face. The events `CrN N x` restrict the length of the path. This file contains the deterministic
part of Lemma 8. If `CrN (N + 1) x` holds then there is a path in the face that consists of steps
between bad vertices and of steps along the `z`-direction between weak vertices.
-/

open Set
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

/-! ## Walks with a length bound -/

/-- There is a walk of length `n` in `S`. -/
inductive Wk {V : Type*} (H : SimpleGraph V) (S : Set V) : ℕ → V → V → Prop
  | nil (a : V) (h : a ∈ S) : Wk H S 0 a a
  | snoc {n : ℕ} {a b c : V} (h : Wk H S n a b) (hbc : H.Adj b c) (hc : c ∈ S) : Wk H S (n + 1) a c

namespace Wk

variable {V : Type*} {H : SimpleGraph V} {S : Set V}

lemma reachable {n : ℕ} {a b : V} (h : Wk H S n a b) : H.Reachable a b := by
  induction h with
  | nil a _ => exact .rfl
  | snoc _ h _ ih => exact ih.trans h.reachable

lemma right_mem {n : ℕ} {a b : V} (h : Wk H S n a b) : b ∈ S := by
  cases h <;> assumption

lemma cons {n : ℕ} {a b c : V} (hab : H.Adj a b) (ha : a ∈ S) (h : Wk H S n b c) :
    Wk H S (n + 1) a c := by
  induction h with
  | nil b h => exact .snoc (.nil a ha) hab h
  | snoc _ h hc ih => exact .snoc (ih hab) h hc

lemma symm {n : ℕ} {a b : V} (h : Wk H S n a b) : Wk H S n b a := by
  induction h with
  | nil a h => exact .nil a h
  | snoc _ h hc ih => exact .cons h.symm hc ih

lemma exists_of_reachable {a b : V} (h : H.Reachable a b) : ∃ n, Wk H univ n a b :=
  reach_induction (P := fun b ↦ ∃ n, Wk H univ n a b)
    (fun _ _ hbc ⟨n, hn⟩ ↦ ⟨n + 1, .snoc hn hbc trivial⟩) h ⟨0, .nil a trivial⟩

end Wk

variable {B : Type} [Group B]

/-- The vertices that are not in the sheet of `x`. -/
def Ro (x : Gam B) : Set (Gam B) := {v | v.left ≠ x.left}

/-- The cluster of `a` contains a good vertex of the face of `a`. -/
def Jn (R : Set (Gam B)) (ω : Om B) (p : ℝ) (a : Gam B) : Prop :=
  ∃ u, fc u = fc a ∧ good ω p u ∧ (hg R ω p).Reachable a u

/-- The event `Cr x` with paths of length at most `N`. -/
def CrN (p : ℝ) (N : ℕ) (x : Gam B) : Set (Om B) :=
  {ω | ∃ n m : ℤ, n < 0 ∧ 0 < m ∧ (∃ k ≤ N, Wk (hg (Ro x) ω p) univ k (mv x (gm ^ n)) (mv x (gm ^ m)))
    ∧ ¬ Jn (Ro x) ω p (mv x (gm ^ n))}

/-- The event `Cr x` of Section 6. -/
def Cr (p : ℝ) (x : Gam B) : Set (Om B) :=
  {ω | ∃ n m : ℤ, n < 0 ∧ 0 < m ∧ (hg (Ro x) ω p).Reachable (mv x (gm ^ n)) (mv x (gm ^ m)) ∧
    ¬ Jn (Ro x) ω p (mv x (gm ^ n))}

lemma Cr_eq (p : ℝ) (x : Gam B) : Cr p x = ⋃ N, CrN p N x := by
  ext ω
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, m, hn, hm, h, h'⟩
    obtain ⟨N, hN⟩ := Wk.exists_of_reachable h
    exact ⟨N, n, m, hn, hm, ⟨N, le_rfl, hN⟩, h'⟩
  · rintro ⟨N, n, m, hn, hm, ⟨k, -, h⟩, h'⟩
    exact ⟨n, m, hn, hm, h.reachable, h'⟩

lemma Jn.trans {R : Set (Gam B)} {ω : Om B} {p : ℝ} {a b : Gam B} (h : Jn R ω p b)
    (hf : fc a = fc b) (hab : (hg R ω p).Reachable a b) : Jn R ω p a := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, h1.trans hf.symm, h2, hab.trans h3⟩

/-- A vertex `y` is weak if it is bad, or its bridge is closed, or the other endpoint of the bridge
is bad, or the bush beyond the bridge can be passed without touching its large cluster. -/
def Weak (ω : Om B) (p : ℝ) (N : ℕ) (y : Gam B) : Prop :=
  ¬ good ω p y ∨ p < (ω (bE y) : ℝ) ∨ ¬ good ω p (y * brg) ∨ ω ∈ CrN p N (y * brg)

/-- The steps between bad vertices and the steps in the `z`-direction between weak vertices. -/
def KG (ω : Om B) (p : ℝ) (N : ℕ) : SimpleGraph (Gam B) where
  Adj a b := (a⁻¹ * b ∈ SA B ∧ ¬ good ω p a ∧ ¬ good ω p b) ∨
    ((b = a * av 1 1 1 ∨ a = b * av 1 1 1) ∧ Weak ω p N a ∧ Weak ω p N b)
  symm := ⟨fun a b h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      refine ⟨?_, h3, h2⟩
      have := SA_inv h1
      rwa [mul_inv_rev, inv_inv] at this
    · exact Or.inr ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun a h ↦ by
    have h1 : (av 1 1 1 : Gam B) ≠ 1 := fun e ↦ by
      have := congrArg SemidirectProduct.right e
      have h2 : gm ^ (1 : ℤ) = gm ^ (0 : ℤ) := this
      exact one_ne_zero (gm_zpow_injective h2)
    rcases h with ⟨h, -⟩ | ⟨h | h, -⟩
    · rw [inv_mul_cancel] at h; exact h.1 rfl
    · exact h1 (left_eq_mul.1 h)
    · exact h1 (left_eq_mul.1 h)⟩

lemma KG_run {ω : Om B} {p : ℝ} {N : ℕ} (k : ℕ) (u : Gam B)
    (h : ∀ j : ℕ, j ≤ k → Weak ω p N (mv u (gm ^ (j : ℤ)))) :
    (KG ω p N).Reachable u (mv u (gm ^ (k : ℤ))) := by
  induction k with
  | zero => change (KG ω p N).Reachable u (mv u (gm ^ (0 : ℤ))); rw [zpow_zero, mv_one]
  | succ k ih =>
    refine (ih fun j hj ↦ h j (by omega)).trans (SimpleGraph.Adj.reachable
      (Or.inr ⟨Or.inl ?_, h k (by omega), h (k + 1) le_rfl⟩))
    rw [← mv_zpow, mv_mv, ← zpow_add]; rfl

/-! ## Labels of a sheet -/

lemma lab_sheet {w : Nor B} {v v' : Gam B} (h : v.left = v'.left) (h' : v'.left ≠ w) :
    lab w v = lab w v' := by
  rw [lab, lab, h]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt idx_eq_none.1 (show w⁻¹ * v'.left ≠ 1 from
    fun e ↦ h' (inv_mul_eq_one.1 e).symm))
  rw [hy]; rfl

lemma zpow_mul_sg_eq {i k : ℤ} (h : gm ^ i * sg = sg * gm ^ k) : i = 0 := by
  rw [gm_zpow, gm_zpow, sg, mat_mul, mat_mul, mat_eq_iff] at h; omega

lemma cu_ne_sg (μ : Lam) : cu μ ≠ cu (μ * sg) := fun h ↦ by
  obtain ⟨k, hk⟩ := cu_eq.1 h
  exact zpow_ne_sg k (mul_left_cancel hk).symm

@[simp] lemma brg_left (y : Gam B) : (y * brg).left = y.left := mv_left y sg

/-- The bush of `y σ`, seen from the sheet of `y`. -/
def Gbr (y : Gam B) : Set (Gam B) := {v | lab y.left v = cu (y.right * sg)}

/-- The bush of `y σ` does not contain vertices of another sheet at the face of `y`. -/
lemma left_ne_of_Gbr {x y v : Gam B} (hxy : fc x = fc y) (hl : y.left ≠ x.left) (hv : v ∈ Gbr y) :
    v.left ≠ x.left := by
  intro h
  have h1 : lab y.left v = lab y.left y := by rw [lab_sheet h hl.symm, lab_fc _ hxy]
  rw [lab_self, hv] at h1
  exact cu_ne_sg _ h1.symm

/-- A step that starts in the bush of `y σ` and does not use a bridge of the sheet of `y`. -/
lemma Gbr_step {y a b : Gam B} {ω : Om B} {p : ℝ} (h : (hg (Ro (y * brg)) ω p).Adj a b)
    (ha : a ∈ Gbr y) : b ∈ Gbr y := by
  rcases h.2 with h | ⟨rfl, h, -⟩
  · exact (lab_fc _ (fc_eq_of_SA h)).symm.trans ha
  · have h : a.left ≠ y.left := by have := h; rwa [Ro, mem_ofPred, brg_left] at this
    exact (lab_mul_brg h).trans ha

lemma reachable_of_Gbr {x y a b : Gam B} {ω : Om B} {p : ℝ} (hxy : fc x = fc y)
    (hl : y.left ≠ x.left) (ha : a ∈ Gbr y) (h : (hg (Ro (y * brg)) ω p).Reachable a b) :
    (hg (Ro x) ω p).Reachable a b := by
  refine (reach_induction (P := fun b ↦ b ∈ Gbr y ∧ (hg (Ro x) ω p).Reachable a b) ?_ h
    ⟨ha, .rfl⟩).2
  rintro b c hbc ⟨h1, h2⟩
  refine ⟨Gbr_step hbc h1, h2.trans (SimpleGraph.Adj.reachable ⟨hbc.1, hbc.2.imp_right ?_⟩)⟩
  exact fun h ↦ ⟨h.1, left_ne_of_Gbr hxy hl h1, left_ne_of_Gbr hxy hl (Gbr_step hbc h1)⟩

/-! ## Crossing the bush of a face -/

/-- The path passes the bush of the face of `y σ`. -/
def Pass (H : SimpleGraph (Gam B)) (ω : Om B) (p : ℝ) (y a : Gam B) (N : ℕ) : Prop :=
  ∃ s k : ℤ, 0 < s ∧ k < 0 ∧ (∃ n ≤ N, Wk (hg (Ro (y * brg)) ω p) univ n (mv (y * brg) (gm ^ s))
    (mv (y * brg) (gm ^ k))) ∧ H.Reachable a (mv (y * brg) (gm ^ s))

/-- A path in the sheet and the bushes of the faces other than the face of `y` that starts beyond `y`
stays beyond `y`, or is in the bush of `y σ`, or has passed this bush. -/
lemma pass_aux {x y a b : Gam B} {ω : Om B} {p : ℝ} {n : ℕ} (ha : a ∈ Fresh y)
    (h : Wk (hg (Ro x) ω p) {v | lab y.left v ≠ cu y.right} n a b) :
    b ∈ Fresh y ∨ (b ∈ Gbr y ∧ ∃ s : ℤ, 0 < s ∧ (∃ k ≤ n, Wk (hg (Ro (y * brg)) ω p) univ k
      (mv (y * brg) (gm ^ s)) b) ∧ (hg (Ro x) ω p).Reachable a (mv (y * brg) (gm ^ s))) ∨
      Pass (hg (Ro x) ω p) ω p y a n := by
  induction h with
  | nil => exact Or.inl ha
  | @snoc n a b c hw hbc hc ih =>
    rcases ih ha with hb | ⟨hb, s, hs, ⟨k, hk, hk'⟩, hr⟩ | ⟨s, k, hs, hk, ⟨m, hm, hm'⟩, hr⟩
    · rcases hbc.2 with h | ⟨rfl, -, -⟩
      · exact Or.inl ((Fresh_congr (fc_eq_of_SA h)).1 hb)
      · by_cases hl : b.left = y.left
        · obtain ⟨μ, rfl⟩ : ∃ μ, b = mv y μ := ⟨_, eq_mv hl⟩
          have hμ := mul_sg_mem_Bd (mem_Fresh_mv.1 hb).mem
          rw [mul_brg_eq, mv_mv] at hc hbc ⊢
          rcases fr_or hμ with h | ⟨k, -, h⟩ | ⟨k, hk, h⟩
          · exact Or.inl (mem_Fresh_mv.2 h)
          · refine (hc ?_).elim
            rw [lab_mv, h]
            have := cu_mul_zpow y.right k
            exact this
          · right; left
            have e : mv y (μ * sg) = mv (y * brg) (gm ^ k) := by rw [h, mul_brg_eq, mv_mv]
            rw [e] at hbc ⊢
            refine ⟨?_, k, hk, ⟨0, Nat.zero_le _, .nil _ trivial⟩, hw.reachable.trans hbc.reachable⟩
            rw [Gbr, mem_ofPred, mul_brg_eq, mv_mv, lab_mv, ← mul_assoc, cu_mul_zpow]
        · left
          obtain ⟨μ, h1, h2⟩ := hb
          exact ⟨μ, h1, (lab_mul_brg hl).trans h2⟩
    · by_cases hl : c = b * brg ∧ b.left = y.left
      · obtain ⟨rfl, hl⟩ := hl
        have hf : fc (y * brg) = fc b := by
          obtain ⟨μ, rfl⟩ : ∃ μ, b = mv y μ := ⟨_, eq_mv hl⟩
          rw [Gbr, mem_ofPred, lab_mv, cu_mul_left] at hb
          exact fc_mv.2 hb.symm
        obtain ⟨j, hj⟩ := exists_zpow_of_same (fc_eq.1 hf) ((brg_left y).trans hl.symm)
        rw [← mv_zpow] at hj
        subst hj
        rcases lt_trichotomy j 0 with hj | rfl | hj
        · exact Or.inr (Or.inr ⟨s, j, hs, hj, ⟨k, by omega, hk'⟩, hr⟩)
        · refine (hc ?_).elim
          rw [zpow_zero, mv_one, mul_brg_brg, lab_self]
        · left
          have e : mv (y * brg) (gm ^ j) * brg = mv y (sg * gm ^ j * sg) := by
            rw [mul_brg_eq, mul_brg_eq, mv_mv, mv_mv, mul_assoc]
          rw [e] at hc ⊢
          rw [mem_Fresh_mv]
          rcases fr_or (mul_sg_mem_Bd (sg_zpow_mem_Bd.2 hj)) with h | ⟨i, -, h⟩ | ⟨i, -, h⟩
          · exact h
          · refine (hc ?_).elim
            rw [lab_mv, h]; exact cu_mul_zpow y.right i
          · rw [mul_assoc, mul_right_inj] at h
            refine (zpow_ne_sg (-j + i) ?_).elim
            rw [zpow_add, ← h, zpow_neg, inv_mul_cancel_left]
      · have hb' : (hg (Ro (y * brg)) ω p).Adj b c := by
          refine ⟨hbc.1, hbc.2.imp_right fun ⟨h, _, _⟩ ↦ ⟨h, ?_, ?_⟩⟩
          · rw [Ro, mem_ofPred, brg_left]; exact fun h' ↦ hl ⟨h, h'⟩
          · rw [Ro, mem_ofPred, brg_left, h, brg_left]; exact fun h' ↦ hl ⟨h, h'⟩
        exact Or.inr (Or.inl ⟨Gbr_step hb' hb, s, hs, ⟨k + 1, by omega, .snoc hk' hb' trivial⟩, hr⟩)
    · exact Or.inr (Or.inr ⟨s, k, hs, hk, ⟨m, by omega, hm'⟩, hr⟩)

/-- An excursion from `y γ^{-i} σ` to `y γ^j σ` passes the bush of the face of `y σ`. -/
lemma pass_of_excursion {x y : Gam B} {ω : Om B} {p : ℝ} {n : ℕ} {i j : ℤ} (hi : i < 0) (hj : 0 < j)
    (h : Wk (hg (Ro x) ω p) {v | lab y.left v ≠ cu y.right} n (mv y (gm ^ i * sg))
      (mv y (gm ^ j * sg))) :
    Pass (hg (Ro x) ω p) ω p y (mv y (gm ^ i * sg)) n := by
  have h1 : Fr (gm ^ i * sg) := by
    rcases fr_or (mul_sg_mem_Bd (zpow_mem_Bd.2 hi)) with h | ⟨k, -, h⟩ | ⟨k, hk, h⟩
    · exact h
    · refine (zpow_ne_sg (-i + k) ?_).elim
      rw [zpow_add, ← h, zpow_neg, inv_mul_cancel_left]
    · exact (hi.ne (zpow_mul_sg_eq h)).elim
  have h2 : ¬ Fr (gm ^ j * sg) := fun h ↦ by
    have := mul_sg_mem_Bd h.mem
    rw [mul_assoc, sg_mul_sg, mul_one, zpow_mem_Bd] at this
    omega
  have h3 : mv y (gm ^ j * sg) ∉ Gbr y := fun h ↦ by
    rw [Gbr, mem_ofPred, lab_mv, cu_mul_left] at h
    obtain ⟨k, hk⟩ := cu_eq.1 h.symm
    exact hj.ne' (zpow_mul_sg_eq hk)
  rcases pass_aux (mem_Fresh_mv.2 h1) h with h | ⟨h, -⟩ | h
  · exact (h2 (mem_Fresh_mv.1 h)).elim
  · exact (h3 h).elim
  · exact h

/-- The vertices between the two ends of an excursion are weak. -/
lemma run_of_excursion {x u : Gam B} {ω : Om B} {p : ℝ} {N m l : ℕ} (hU : Un ω p)
    (hf : fc u = fc x) (hl : u.left ≠ x.left) (nj : ¬ Jn (Ro x) ω p u)
    (h1 : (hg (Ro x) ω p).Adj u (u * brg)) (bu : ¬ good ω p u)
    (bt : ¬ good ω p (mv u (gm ^ (l : ℤ)))) (hm : m ≤ N)
    (h : Wk (hg (Ro x) ω p) {v | lab u.left v ≠ cu u.right} m (u * brg)
      (mv u (gm ^ (l : ℤ)) * brg)) :
    (KG ω p N).Reachable u (mv u (gm ^ (l : ℤ))) := by
  refine KG_run l u fun j hj ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · left; change ¬ good ω p (mv u (gm ^ (0 : ℤ))); rwa [zpow_zero, mv_one]
  rcases hj.eq_or_lt with rfl | hjl
  · exact Or.inl bt
  by_contra hw
  unfold Weak at hw
  push Not at hw
  obtain ⟨w1, w2, w3, w4⟩ := hw
  set y := mv u (gm ^ (j : ℤ)) with hy
  have hyl : y.left = u.left := mv_left _ _
  have hyf : fc x = fc y := by
    rw [← hf, ← mv_one u, hy, mv_one]; have := fc_mv_zpow u 1 j
    rw [one_mul, mv_one] at this; exact this.symm
  have hS : {v | lab u.left v ≠ cu u.right} = {v | lab y.left v ≠ cu y.right} := by
    rw [hyl]; have : cu y.right = cu u.right := cu_mul_zpow _ _
    rw [this]
  have e1 : u * brg = mv y (gm ^ (-(j : ℤ)) * sg) := by
    rw [hy, mv_mv, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, mul_brg_eq]
  have e2 : mv u (gm ^ (l : ℤ)) * brg = mv y (gm ^ ((l : ℤ) - j) * sg) := by
    rw [hy, mv_mv, ← mul_assoc, ← zpow_add, add_sub_cancel, mul_brg_eq, mv_mv]
  rw [hS, e1, e2] at h
  obtain ⟨s, k, hs, hk, ⟨n, hn, hw⟩, hr⟩ := pass_of_excursion (by omega) (by omega) h
  rw [← e1] at hr
  have hyl' : y.left ≠ x.left := by rw [hyl]; exact hl
  have hG : mv (y * brg) (gm ^ s) ∈ Gbr y := by
    rw [Gbr, mem_ofPred, mul_brg_eq, mv_mv, lab_mv, ← mul_assoc, cu_mul_zpow]
  have hfz : ∀ i : ℤ, fc (mv (y * brg) (gm ^ i)) = fc (y * brg) := fun i ↦ by
    have := fc_mv_zpow (y * brg) 1 i
    rwa [one_mul, mv_one] at this
  have hj : Jn (Ro (y * brg)) ω p (mv (y * brg) (gm ^ k)) := by
    by_contra hcon
    exact w4 ⟨k, s, hk, hs, ⟨n, hn.trans hm, hw.symm⟩, hcon⟩
  obtain ⟨w, hwf, hwg, hwr⟩ := hj.trans ((hfz s).trans (hfz k).symm) hw.reachable
  have r1 := reachable_of_Gbr hyf hyl' hG hwr
  have r2 := (hU w (y * brg) (hwf.trans (hfz s)) hwg w3).mono (hg_mono (empty_subset (Ro x)) ω p)
  have r3 : (hg (Ro x) ω p).Adj y (y * brg) :=
    ⟨⟨gr_adj.2 (Or.inr rfl), w2⟩, Or.inr ⟨rfl, hyl', by rw [Ro, mem_ofPred, brg_left]; exact hyl'⟩⟩
  exact nj ⟨y, hyf.symm.trans hf.symm, w1,
    h1.reachable.trans (hr.trans (r1.trans (r2.trans r3.symm.reachable)))⟩

/-- A path in the bush of the face of `x` gives a path in the face. -/
lemma KG_of_walk {x a b : Gam B} {ω : Om B} {p : ℝ} {N n : ℕ} (hU : Un ω p) (hf : fc a = fc x)
    (nj : ¬ Jn (Ro x) ω p a) (h : Wk (hg (Ro x) ω p) univ n a b) (hn : n ≤ N + 1) :
    (fc b = fc x ∧ (KG ω p N).Reachable a b) ∨ ∃ u, fc u = fc x ∧ u.left ≠ x.left ∧
      (KG ω p N).Reachable a u ∧ (hg (Ro x) ω p).Reachable a u ∧
      (hg (Ro x) ω p).Adj u (u * brg) ∧ ∃ m < n,
        Wk (hg (Ro x) ω p) {v | lab u.left v ≠ cu u.right} m (u * brg) b := by
  have hbad : ∀ c, fc c = fc x → (hg (Ro x) ω p).Reachable a c → ¬ good ω p c :=
    fun c hc hr hgd ↦ nj ⟨c, hc.trans hf.symm, hgd, hr⟩
  induction h with
  | nil => exact Or.inl ⟨hf, .rfl⟩
  | @snoc n a b c hw hbc _ ih =>
    rcases ih hf nj (by omega) hbad with ⟨hb, hr⟩ | ⟨u, hu, hl, hr, hr', hadj, m, hm, hex⟩
    · rcases hbc.2 with h | ⟨rfl, h, -⟩
      · have hc := (fc_eq_of_SA h).symm.trans hb
        refine Or.inl ⟨hc, hr.trans (SimpleGraph.Adj.reachable (Or.inl ⟨h, hbad b hb hw.reachable,
          hbad c hc (hw.reachable.trans hbc.reachable)⟩))⟩
      · refine Or.inr ⟨b, hb, h, hr, hw.reachable, hbc, 0, Nat.succ_pos _, .nil _ ?_⟩
        rw [mem_ofPred, mul_brg_eq, lab_mv]; exact (cu_ne_sg _).symm
    · by_cases hc : lab u.left c = cu u.right
      swap
      · exact Or.inr ⟨u, hu, hl, hr, hr', hadj, m + 1, by omega, .snoc hex hbc hc⟩
      left
      have hb : lab u.left b ≠ cu u.right := hex.right_mem
      obtain ⟨rfl, hbl⟩ : c = b * brg ∧ b.left = u.left := by
        rcases hbc.2 with h | ⟨rfl, -, -⟩
        · exact (hb ((lab_fc _ (fc_eq_of_SA h)).trans hc)).elim
        · refine ⟨rfl, ?_⟩
          by_contra h
          exact hb ((lab_mul_brg h).symm.trans hc)
      have hcf : fc u = fc (b * brg) := by
        obtain ⟨μ, hμ⟩ : ∃ μ, b * brg = mv u μ := ⟨_, eq_mv ((brg_left b).trans hbl)⟩
        rw [hμ, lab_mv, ← mul_one u.right, mul_assoc, cu_mul_left, one_mul] at hc
        rw [hμ, ← mv_one u]; rw [mv_one]
        have := fc_mv (x := u).2 hc
        rw [mv_one] at this; exact this.symm
      have hr2 := hw.reachable.trans hbc.reachable
      have nju : ∀ c, fc c = fc x → (hg (Ro x) ω p).Reachable a c → ¬ Jn (Ro x) ω p c :=
        fun c hc hr hj ↦ nj (hj.trans (hf.trans hc.symm) hr)
      refine ⟨hcf.symm.trans hu, hr.trans ?_⟩
      obtain ⟨k, hk⟩ := exists_zpow_of_same (fc_eq.1 hcf) (hbl.symm.trans (brg_left b).symm)
      rw [← mv_zpow] at hk
      have hcb : b * brg * brg = b := mul_brg_brg b
      obtain ⟨l, rfl | rfl⟩ := k.eq_nat_or_neg
      · rw [hk]
        refine run_of_excursion hU hu hl (nju u hu hr') hadj (hbad u hu hr') ?_
          (by omega : m ≤ N) ?_
        · rw [← hk]; exact hbad _ (hcf.symm.trans hu) hr2
        · rw [← hk, hcb]; exact hex
      · have hk' : u = mv (b * brg) (gm ^ (l : ℤ)) := by
          rw [hk, mv_mv, ← zpow_add, neg_add_cancel, zpow_zero, mv_one]
        have hS : {v | lab u.left v ≠ cu u.right} =
            {v | lab (b * brg).left v ≠ cu (b * brg).right} := by
          have e1 : (b * brg).left = u.left := (brg_left b).trans hbl
          have e2 : cu u.right = cu (b * brg).right := by
            conv_lhs => rw [hk']
            exact cu_mul_zpow _ _
          rw [e1, e2]
        refine SimpleGraph.Reachable.symm ?_
        rw [hS] at hex
        have hex := hex.symm
        rw [hk'] at hex
        rw [hk']
        refine run_of_excursion hU (hcf.symm.trans hu) ((brg_left b).trans hbl ▸ hl)
          (nju _ (hcf.symm.trans hu) hr2) ?_ (hbad _ (hcf.symm.trans hu) hr2) ?_
          (by omega : m ≤ N) ?_
        · rw [hcb]; exact hbc.symm
        · rw [← hk']; exact hbad u hu hr'
        · rw [hcb]; exact hex

/-- The first part of the proof of **Lemma 8**. -/
theorem CrN_succ {x : Gam B} {ω : Om B} {p : ℝ} {N : ℕ} (hU : Un ω p) (h : ω ∈ CrN p (N + 1) x) :
    ∃ n m : ℤ, n < 0 ∧ 0 < m ∧ (KG ω p N).Reachable (mv x (gm ^ n)) (mv x (gm ^ m)) ∧
      ¬ good ω p (mv x (gm ^ n)) ∧ ¬ good ω p (mv x (gm ^ m)) := by
  obtain ⟨n, m, hn, hm, ⟨k, hk, hw⟩, nj⟩ := h
  have hf : ∀ i : ℤ, fc (mv x (gm ^ i)) = fc x := fun i ↦ by
    have := fc_mv_zpow x 1 i
    rwa [one_mul, mv_one] at this
  refine ⟨n, m, hn, hm, ?_, fun h ↦ nj ⟨_, rfl, h, .rfl⟩, fun h ↦ nj ⟨_, (hf m).trans (hf n).symm, h,
    hw.reachable⟩⟩
  rcases KG_of_walk hU (hf n) nj hw hk with ⟨-, h⟩ | ⟨u, hu, hl, -, -, -, i, -, h⟩
  · exact h
  · refine (h.right_mem ?_).elim
    rw [lab_fc _ ((hf m).trans hu.symm), lab_self]

lemma CrN_zero (p : ℝ) (x : Gam B) : CrN p 0 x = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ω ⟨n, m, hn, hm, ⟨k, hk, hw⟩, -⟩
  obtain rfl : k = 0 := by omega
  generalize hu : mv x (gm ^ n) = u at hw
  generalize hv : mv x (gm ^ m) = v at hw
  cases hw
  have := gm_zpow_injective (mv_inj.1 (hu.trans hv.symm))
  omega

end MinimalSpanningForests
