import Conjectures.BallTouchingBlowups.Fat
import Conjectures.BallTouchingBlowups.Treewidth
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# The order is best possible

`grid_le` shows that the balls of radius `1/2` at the points of a grid need bags of order
`n ^ (1 - 1/d)` for every bound on the treewidth.
-/

namespace BallTouchingBlowups

open Real Metric Relation
open scoped Classical

/-- A small set `Z` of grid points leaves a point from which more than half of the grid can be reached
along grid lines. -/
lemma exists_large_part {d N : ℕ} (hd : 0 < d) {R : (Fin d → Fin N) → (Fin d → Fin N) → Prop}
    (hR : ∀ p i (a b : Fin N), (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
      R (Function.update p i a) (Function.update p i b))
    (Z : Finset (Fin d → Fin N)) (hZ : 2 * (d * (Z.card * N)) < N ^ d) :
    ∃ p, p ∉ Z ∧ N ^ d < 2 * (Finset.univ.filter fun q =>
      ReflTransGen (fun a b => R a b ∧ b ∉ Z) p q).card := by
  -- the corners of the path from `p` to `q` that changes one coordinate after the other
  let h : (Fin d → Fin N) → (Fin d → Fin N) → ℕ → Fin d → Fin N :=
    fun p q i j => if j.val < i then q j else p j
  let bad : Fin d → (Fin d → Fin N) → Finset ((Fin d → Fin N) × (Fin d → Fin N)) := fun i z =>
    Finset.univ.filter fun x => ∃ c, z = Function.update (h x.1 x.2 i) i c
  have hcard : Fintype.card (Fin d → Fin N) = N ^ d := by simp
  have hbad : ∀ i z, (bad i z).card ≤ N ^ d * N := by
    intro i z
    have h1 : (Finset.univ : Finset ((Fin d → Fin N) × Fin N)).card = N ^ d * N := by simp
    rw [← h1]
    refine Finset.card_le_card_of_injOn
      (fun x => (fun j => if j ≤ i then x.1 j else x.2 j, x.2 i)) (fun _ _ => by simp) ?_
    rintro ⟨p, q⟩ hx ⟨p', q'⟩ hx' he
    obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨c', hc'⟩ := (Finset.mem_filter.1 hx').2
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    have e1 : ∀ j, j ≠ i → h p q i j = h p' q' i j := fun j hj => by
      have h2 := congrFun (hc.symm.trans hc') j
      rwa [Function.update_of_ne hj, Function.update_of_ne hj] at h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · rcases lt_trichotomy j i with hj | hj | hj
      · have h2 := congrFun he1 j
        simpa [hj.le] using h2
      · have h2 := congrFun he1 j
        simpa [hj.le] using h2
      · have h2 := e1 j hj.ne'
        have h3 : ¬ j.val < i.val := not_lt.2 (Fin.le_def.1 hj.le)
        simpa [h, h3] using h2
    · rcases lt_trichotomy j i with hj | hj | hj
      · have h2 := e1 j hj.ne
        have h3 : j.val < i.val := hj
        simpa [h, h3] using h2
      · rw [hj]; exact he2
      · have h2 := congrFun he1 j
        simpa [not_le.2 hj] using h2
  -- one line
  have hline : ∀ p i, (∀ c, Function.update p i c ∉ Z) → ∀ a b : Fin N,
      ReflTransGen (fun a b => R a b ∧ b ∉ Z) (Function.update p i a) (Function.update p i b) := by
    intro p i hp
    have h1 : ∀ m, ∀ a b : Fin N, a.val + m = b.val →
        ReflTransGen (fun a b => R a b ∧ b ∉ Z) (Function.update p i a) (Function.update p i b) ∧
        ReflTransGen (fun a b => R a b ∧ b ∉ Z) (Function.update p i b) (Function.update p i a) := by
      intro m
      induction m with
      | zero =>
        intro a b hab
        obtain rfl : a = b := Fin.ext (by omega)
        exact ⟨.refl, .refl⟩
      | succ m ih =>
        intro a b hab
        obtain ⟨h2, h3⟩ := ih a ⟨a.val + m, by omega⟩ rfl
        exact ⟨h2.tail ⟨hR p i _ b (.inl (by simp; omega)), hp b⟩,
          .head ⟨hR p i b _ (.inr (by simp; omega)), hp _⟩ h3⟩
    intro a b
    rcases le_total a.val b.val with hab | hab
    · exact (h1 (b.val - a.val) a b (by omega)).1
    · exact (h1 (a.val - b.val) b a (by omega)).2
  -- the whole path
  have hpath : ∀ p q, (∀ i, ∀ z ∈ Z, (p, q) ∉ bad i z) →
      ReflTransGen (fun a b => R a b ∧ b ∉ Z) p q := by
    intro p q hpq
    have h1 : ∀ i ≤ d, ReflTransGen (fun a b => R a b ∧ b ∉ Z) p (h p q i) := by
      intro i
      induction i with
      | zero =>
        intro _
        have : h p q 0 = p := funext fun j => by simp [h]
        rw [this]
      | succ i ih =>
        intro hi
        have h2 := hline (h p q i) ⟨i, hi⟩ (fun c hc => hpq ⟨i, hi⟩ _ hc
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, c, rfl⟩)) (p ⟨i, hi⟩) (q ⟨i, hi⟩)
        have e1 : Function.update (h p q i) ⟨i, hi⟩ (p ⟨i, hi⟩) = h p q i := by
          rw [Function.update_eq_self_iff]; simp [h]
        have e2 : Function.update (h p q i) ⟨i, hi⟩ (q ⟨i, hi⟩) = h p q (i + 1) := by
          funext j
          by_cases hj : j = ⟨i, hi⟩
          · subst hj; simp [h]
          · have hj' : j.val ≠ i := fun h3 => hj (Fin.ext h3)
            rw [Function.update_of_ne hj]
            have : j.val < i ↔ j.val < i + 1 := by omega
            simp only [h, this]
        rw [e1, e2] at h2
        exact (ih (by omega)).trans h2
    have h2 : h p q d = q := funext fun j => by simp [h]
    exact h2 ▸ h1 d le_rfl
  -- counting
  let B : (Fin d → Fin N) → Finset (Fin d → Fin N) := fun p =>
    Finset.univ.filter fun q => ∃ i, ∃ z ∈ Z, (p, q) ∈ bad i z
  have hsum : ∑ p, (B p).card ≤ d * (Z.card * N) * N ^ d := by
    have h1 : ∑ p, (B p).card ≤ ∑ i : Fin d, ∑ z ∈ Z, (bad i z).card := by
      rw [← Finset.card_sigma]
      refine le_trans ?_ (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le)
      refine le_trans ?_ Finset.card_biUnion_le
      refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) (fun x hx => ?_) ?_
      · obtain ⟨i, z, hz, h2⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_biUnion.2 ⟨z, hz, h2⟩⟩
      · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rfl
    refine h1.trans ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => hbad i z).trans
      (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  obtain ⟨p, hp⟩ : ∃ p, 2 * (B p).card < N ^ d := by
    by_contra hcon
    have h1 : ∀ p, N ^ d ≤ 2 * (B p).card := fun p => not_lt.1 fun h2 => hcon ⟨p, h2⟩
    have h2 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => h1 p
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, ← Finset.mul_sum] at h2
    have h3 : 0 < N ^ d := by omega
    nlinarith
  have hgood : (Finset.univ.filter fun q => q ∉ B p).card + (B p).card = N ^ d := by
    rw [← hcard, ← Finset.card_univ, add_comm]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun q => q ∈ B p
    simpa using this
  have hsub : ∀ q, q ∉ B p → ReflTransGen (fun a b => R a b ∧ b ∉ Z) p q := fun q hq =>
    hpath p q fun i z hz h1 => hq (Finset.mem_filter.2 ⟨Finset.mem_univ q, i, z, hz, h1⟩)
  refine ⟨p, fun hpZ => ?_, ?_⟩
  · -- if `p` is in `Z`, then all paths from `p` are bad
    obtain ⟨q, hq⟩ : (Finset.univ.filter fun q => q ∉ B p).Nonempty :=
      Finset.card_pos.1 (by omega)
    refine (Finset.mem_filter.1 hq).2 (Finset.mem_filter.2 ⟨Finset.mem_univ q, ?_⟩)
    refine ⟨⟨0, hd⟩, p, hpZ, Finset.mem_filter.2 ⟨Finset.mem_univ _, p ⟨0, hd⟩, ?_⟩⟩
    have : h p q 0 = p := funext fun j => by simp [h]
    change p = Function.update (h p q 0) _ _
    rw [this, Function.update_eq_self]
  · have h1 : (Finset.univ.filter fun q => q ∉ B p).card ≤ (Finset.univ.filter fun q =>
        ReflTransGen (fun a b => R a b ∧ b ∉ Z) p q).card :=
      Finset.card_le_card fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ q,
        hsub q (Finset.mem_filter.1 hq).2⟩
    omega

/-- The point of `ℝ^d` with integer coordinates that belongs to a grid point. -/
noncomputable def gridPoint {d N : ℕ} (p : Fin d → Fin N) : Space d :=
  WithLp.toLp 2 fun j => ((p j).val : ℝ)

lemma one_le_dist_gridPoint {d N : ℕ} {p q : Fin d → Fin N} (h : p ≠ q) :
    1 ≤ dist (gridPoint p) (gridPoint q) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have h1 : dist ((p j).val : ℝ) (q j).val ≤ dist (gridPoint p) (gridPoint q) :=
    PiLp.dist_apply_le (p := 2) (gridPoint p) (gridPoint q) j
  refine le_trans ?_ h1
  rw [Real.dist_eq]
  have h2 : ((p j).val : ℤ) - (q j).val ≠ 0 := fun h3 => hj (Fin.ext (by omega))
  have h3 : (1 : ℝ) ≤ |(((p j).val : ℤ) : ℝ) - (((q j).val : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs h2
  exact h3

lemma dist_gridPoint_update {d N : ℕ} (p : Fin d → Fin N) (i : Fin d) {a b : Fin N}
    (h : a.val + 1 = b.val ∨ b.val + 1 = a.val) :
    dist (gridPoint (Function.update p i a)) (gridPoint (Function.update p i b)) = 1 := by
  have h1 : dist (a.val : ℝ) b.val = 1 := by
    rw [Real.dist_eq]
    rcases h with h | h <;> rw [← h] <;> push_cast <;> norm_num
  rw [EuclideanSpace.dist_eq, Finset.sum_eq_single i]
  · simp only [gridPoint, Function.update_self]
    rw [h1]; norm_num
  · intro j _ hj
    simp [gridPoint, Function.update_of_ne hj]
  · simp

/-- **The order `n ^ (1 - 1/d)` is best possible** for every bound `w` on the treewidth. For all
`d, N ≥ 1` there are `n = N ^ d` balls of radius `1/2` in dimension `d` with disjoint interiors such
that the following holds. If their touching graph is contained in the strong product of a graph `H` of
treewidth at most `w` and a complete graph with `b` vertices, then
`n ^ (1 - 1/d) ≤ 2 * d * (w + 1) * b`. -/
theorem grid_le (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ x : Fin (N ^ d) → Space d,
      (Pairwise fun i j => Disjoint (ball (x i) (1 / 2)) (ball (x j) (1 / 2))) ∧
      ∀ (w q b : ℕ) (H : SimpleGraph (Fin q)) (f : Fin (N ^ d) → Fin q), TreewidthLE H w →
        (∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) →
        (∀ i j, (closedBall (x i) (1 / 2) ∩ closedBall (x j) (1 / 2)).Nonempty →
          f i = f j ∨ H.Adj (f i) (f j)) →
        ((N ^ d : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ 2 * d * (w + 1) * b := by
  let e : (Fin d → Fin N) ≃ Fin (N ^ d) := finFunctionFinEquiv
  refine ⟨fun i => gridPoint (e.symm i), fun i j hij => ball_disjoint_ball ?_, ?_⟩
  · have := one_le_dist_gridPoint (e.symm.injective.ne hij)
    linarith
  intro w q b H f hH hb hf
  obtain ⟨ι, _, T, β, hβ, hw⟩ := hH
  have hpow : ((N ^ d : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) = (N : ℝ) ^ (d - 1) := by
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg N), ← rpow_natCast,
      Nat.cast_sub hd]
    congr 1; field_simp; simp
  rw [hpow]
  by_contra hcon
  have hcon : 2 * d * (w + 1) * b < N ^ (d - 1) := by exact_mod_cast not_le.1 hcon
  let R : (Fin d → Fin N) → (Fin d → Fin N) → Prop := fun p q =>
    p ≠ q ∧ (closedBall (gridPoint p) (1 / 2) ∩ closedBall (gridPoint q) (1 / 2)).Nonempty
  let G : SimpleGraph (Fin d → Fin N) :=
    { Adj := R
      symm := ⟨fun p q h => ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
      loopless := ⟨fun p h => h.1 rfl⟩ }
  have hR : ∀ p i (a b : Fin N), (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
      R (Function.update p i a) (Function.update p i b) := by
    intro p i a b hab
    have h1 := dist_gridPoint_update p i hab
    refine ⟨fun h2 => ?_, midpoint ℝ (gridPoint (Function.update p i a))
      (gridPoint (Function.update p i b)), ?_, ?_⟩
    · rw [h2, dist_self] at h1; exact zero_ne_one h1
    · rw [mem_closedBall, dist_midpoint_left, h1]; norm_num
    · rw [mem_closedBall, dist_midpoint_right, h1]; norm_num
  let Z : ι → Finset (Fin d → Fin N) := fun t => Finset.univ.filter fun p => f (e p) ∈ β t
  have hZ : ∀ t, (Z t).card ≤ (w + 1) * b := by
    intro t
    have h1 : Z t ⊆ (β t).biUnion fun j => (Finset.univ.filter fun i => f i = j).map
        e.symm.toEmbedding := fun p hp => Finset.mem_biUnion.2 ⟨f (e p), (Finset.mem_filter.1 hp).2,
      Finset.mem_map.2 ⟨e p, by simp, by simp⟩⟩
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ b fun j _ => ?_).trans
      (Nat.mul_le_mul_right b (hw t)))
    rw [Finset.card_map]; exact hb j
  have hlarge := fun t => exists_large_part hd hR (Z t) (by
    have h1 : N ^ d = N ^ (d - 1) * N := by rw [← pow_succ]; congr 1; omega
    rw [h1]
    calc 2 * (d * ((Z t).card * N)) ≤ 2 * (d * ((w + 1) * b * N)) := by gcongr; exact hZ t
      _ = 2 * d * (w + 1) * b * N := by ring
      _ < N ^ (d - 1) * N := Nat.mul_lt_mul_of_pos_right hcon hN)
  choose p hp hp2 using hlarge
  have hmem : ∀ t v, v ∈ Z t ↔ t ∈ {t | f (e v) ∈ β t} := fun t v => by simp [Z]
  obtain ⟨t, t', h⟩ := exists_bag_of_tree hβ.isTree (G := G) (S := fun v => {t | f (e v) ∈ β t})
    (fun v => hβ.cover _) (fun v => hβ.conn _) (fun u v huv => by
      rcases hf (e u) (e v) (by simpa using huv.2) with h1 | h1
      · obtain ⟨t, ht⟩ := hβ.cover (f (e u))
        exact ⟨t, ht, by rw [Set.mem_ofPred_eq, ← h1]; exact ht⟩
      · exact hβ.edge _ _ h1) p (fun t => by rw [← hmem]; exact hp t)
  have h1 := Finset.card_union_add_card_inter
    (Finset.univ.filter fun q => ReflTransGen (fun a b => R a b ∧ b ∉ Z t) (p t) q)
    (Finset.univ.filter fun q => ReflTransGen (fun a b => R a b ∧ b ∉ Z t') (p t') q)
  have h2 := Finset.card_le_univ
    ((Finset.univ.filter fun q => ReflTransGen (fun a b => R a b ∧ b ∉ Z t) (p t) q) ∪
    (Finset.univ.filter fun q => ReflTransGen (fun a b => R a b ∧ b ∉ Z t') (p t') q))
  have h3 : Fintype.card (Fin d → Fin N) = N ^ d := by simp
  have h4 := hp2 t
  have h5 := hp2 t'
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 <
    ((Finset.univ.filter fun q => ReflTransGen (fun a b => R a b ∧ b ∉ Z t) (p t) q) ∩
    (Finset.univ.filter fun q => ReflTransGen (fun a b => R a b ∧ b ∉ Z t') (p t') q)).card)
  obtain ⟨h6, h7⟩ := Finset.mem_inter.1 hv
  have h6 := (Finset.mem_filter.1 h6).2
  have h7 := (Finset.mem_filter.1 h7).2
  simp only [hmem] at h6 h7
  exact h v ⟨h6, h7⟩

end BallTouchingBlowups
