import Conjectures.CodegreeRigidity.Dense
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Choose.Cast

/-!
# Rigidity from a rigid quotient, and Theorem 2

`isRigid_of_quotient` is the theorem (T2) of Krivelevich, Lew and Michaeli.  Together with a random
colouring and the rigidity of dense graphs it gives Theorem 2: a graph in which all codegrees are at
least `k` is `⌊k / 16⌋`-rigid.
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Rank and nullity -/

/-- The infinitesimal motions of an edge set. -/
def mot (p : Cfg d V) (E : Set (Sym2 V)) : Submodule ℝ (V × Fin d → ℝ) where
  carrier := {m | ∀ e ∈ E, row p e ⬝ᵥ m = 0}
  add_mem' ha hb e he := by rw [dotProduct_add, ha e he, hb e he, add_zero]
  zero_mem' _ _ := dotProduct_zero _
  smul_mem' c a ha e he := by rw [dotProduct_smul, ha e he, smul_zero]

theorem rk_add_mot (p : Cfg d V) (E : Set (Sym2 V)) :
    rk p E + finrank ℝ (mot p E) = Fintype.card V * d := by
  obtain ⟨f, hf, hs, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (row p '' E)
  let A : Matrix (Fin (finrank ℝ (span ℝ (row p '' E)))) (V × Fin d) ℝ := Matrix.of f
  have h1 : LinearMap.ker A.mulVecLin = mot p E := by
    ext m
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h e he
      have h2 : row p e ∈ span ℝ (Set.range f) := by rw [hs]; exact subset_span ⟨e, he, rfl⟩
      refine (mem_span_iff_dot _ _).1 h2 m ?_
      rintro _ ⟨i, rfl⟩
      exact congrFun h i
    · intro h
      ext i
      obtain ⟨e, he, hfe⟩ := hf i
      change f i ⬝ᵥ m = 0
      rw [← hfe]
      exact h e he
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [h1] at h2
  have h3 : finrank ℝ (LinearMap.range A.mulVecLin) = rk p E := by
    have : A.rank = Fintype.card (Fin (finrank ℝ (span ℝ (row p '' E)))) :=
      LinearIndependent.rank_matrix (M := A) hli
    rw [Fintype.card_fin] at this
    exact this
  rw [h3] at h2
  rw [h2]
  simp

theorem eq_zero_of_dot {ι : Type*} [Fintype ι] {w : ι → Fin d → ℝ} (hw : LinearIndependent ℝ w)
    (hc : Fintype.card ι = d) {x : Fin d → ℝ} (h : ∀ i, w i ⬝ᵥ x = 0) : x = 0 := by
  have h1 : span ℝ (Set.range w) = ⊤ :=
    hw.span_eq_top_of_card_eq_finrank' (by rw [hc]; simp)
  have h2 : x ∈ span ℝ (Set.range w) := h1 ▸ mem_top
  have h3 := (mem_span_iff_dot _ _).1 h2 x (by rintro _ ⟨i, rfl⟩; exact h i)
  exact dotProduct_self_eq_zero.1 h3

/-! ## Quotients -/

/-- The quotient of `G` by a colouring: two colours are adjacent if there is an edge between the
colour classes. -/
def quot {ι : Type*} (G : SimpleGraph V) (c : V → ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ u v, c u = i ∧ c v = j ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨h, u, v, hu, hv, huv⟩ => ⟨h.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The bipartite graph of the edges of `G` between the colour classes of `i` and `j`. -/
def between {ι : Type*} (G : SimpleGraph V) (c : V → ι) (i j : ι) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (c a = i ∧ c b = j ∨ c a = j ∧ c b = i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **(T2)** (Krivelevich, Lew and Michaeli, Theorem 7.1).  Let the vertices be partitioned into at
least `d + 1` classes such that the quotient is `d`-rigid, and such that every two different vertices of a
class `i` are connected by edges between the classes `i` and `j` for at least `d` indices `j ≠ i`.
Then `G` is `d`-rigid. -/
theorem isRigid_of_quotient {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph V)
    (c : V → ι) (hc : Function.Surjective c) (hι : d + 1 ≤ Fintype.card ι)
    (hr : IsRigid d (quot G c))
    (hconn : ∀ u v, u ≠ v → c u = c v → ∃ J : Finset ι, d ≤ J.card ∧ c u ∉ J ∧
      ∀ j ∈ J, (between G c (c u) j).Reachable u v) : IsRigid d G := by
  obtain ⟨q, hq⟩ := exists_isGen d ι
  obtain ⟨p, hp⟩ := exists_isGen d V
  set P : Cfg d V := q ∘ c with hP
  -- motions are constant on the classes
  have hconst : ∀ m ∈ mot P G.edgeSet, ∀ u v, c u = c v → ∀ k, m (u, k) = m (v, k) := by
    intro m hm u v huv
    by_cases hne : u = v
    · rw [hne]; exact fun _ => rfl
    obtain ⟨J, hJ, hcJ, hJr⟩ := hconn u v hne huv
    obtain ⟨J', hJ', hJc⟩ := Finset.exists_subset_card_eq hJ
    have h0 : ((fun k => m (u, k)) - fun k => m (v, k)) = 0 := by
      refine eq_zero_of_dot (gen_indep hq (fun h => hcJ (hJ' h)) hJc.le) (by simp [hJc]) ?_
      rintro ⟨j, hj⟩
      have key : ∀ a, (between G c (c u) j).Reachable u a →
          (q (c u) - q j) ⬝ᵥ (fun k => m (u, k)) = (q (c u) - q j) ⬝ᵥ (fun k => m (a, k)) := by
        rintro a ⟨w⟩
        have : ∀ x y, (between G c (c u) j).Walk x y →
            (q (c u) - q j) ⬝ᵥ (fun k => m (x, k)) = (q (c u) - q j) ⬝ᵥ (fun k => m (y, k)) := by
          intro x y w
          induction w with
          | nil => rfl
          | @cons x y z hxy _ ih =>
            rw [← ih]
            have h1 := hm s(x, y) hxy.1
            rw [row_mk, rowFun_dot, dotProduct_sub] at h1
            rcases hxy.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · simp only [hP, Function.comp_apply, hx, hy] at h1
              linarith
            · simp only [hP, Function.comp_apply, hx, hy] at h1
              rw [← neg_sub (q (c u)) (q j), neg_dotProduct, neg_dotProduct] at h1
              linarith
        exact this u a w
      change (q (c u) - q j) ⬝ᵥ _ = 0
      rw [dotProduct_sub, key v (hJr j (hJ' hj)), sub_self]
    intro k
    exact sub_eq_zero.1 (congrFun h0 k)
  -- so they come from motions of the quotient
  let L : (ι × Fin d → ℝ) →ₗ[ℝ] (V × Fin d → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun x : V × Fin d => (c x.1, x.2))
  have hle : mot P G.edgeSet ≤ (mot q (quot G c).edgeSet).map L := by
    intro m hm
    choose g hg using hc
    refine ⟨fun x => m (g x.1, x.2), ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        obtain ⟨-, u, v, rfl, rfl, huv⟩ := he
        have h1 := hm s(u, v) huv
        rw [row_mk, rowFun_dot] at h1 ⊢
        have e1 : (fun k => m (g (c u), k)) = fun k => m (u, k) :=
          funext fun k => hconst m hm _ _ (hg _) k
        have e2 : (fun k => m (g (c v), k)) = fun k => m (v, k) :=
          funext fun k => hconst m hm _ _ (hg _) k
        simp only [e1, e2]
        exact h1
    · ext ⟨u, k⟩
      exact hconst m hm _ _ (hg _) k
  have h1 := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le L _)
  have h2 := rk_add_mot P G.edgeSet
  have h3 := rk_add_mot q (quot G c).edgeSet
  rw [(isRigid_iff_rk _ hq).1 hr] at h3
  have h4 : rk P G.edgeSet ≤ rk p G.edgeSet := rk_le_gen hp P _
  have h5 : rk p G.edgeSet ≤ R d (Fintype.card V) := by
    rw [← Finset.card_univ]; exact rk_le_R p (by rw [clq_univ]; exact Set.subset_univ _)
  have h6 := R_large (d := d) (n := Fintype.card ι) (by omega)
  have h7 := R_large (d := d) (n := Fintype.card V)
    ((Nat.le_succ d).trans (hι.trans (Fintype.card_le_of_surjective c hc)))
  rw [isRigid_iff_rk G hp]
  apply le_antisymm h5
  nlinarith

/-! ## A colouring -/

theorem choose_le_pow (N s : ℕ) : (N.choose s : ℝ) ≤ (6 / 5) ^ N * 5 ^ s := by
  rcases lt_or_ge N s with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]; positivity
  · have h1 : ((1 : ℝ) / 5) ^ s * 1 ^ (N - s) * N.choose s ≤ (1 / 5 + 1) ^ N := by
      rw [add_pow]
      exact Finset.single_le_sum (f := fun m => ((1 : ℝ) / 5) ^ m * 1 ^ (N - m) * N.choose m)
        (fun m _ => (by positivity : (0 : ℝ) ≤ (1 / 5) ^ m * 1 ^ (N - m) * N.choose m)) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    rw [one_pow, mul_one, div_pow, one_pow] at h1
    have h2 : (0 : ℝ) < 5 ^ s := by positivity
    have h3 : (1 : ℝ) / 5 ^ s * N.choose s * 5 ^ s = N.choose s := by field_simp
    rw [← h3]
    refine mul_le_mul_of_nonneg_right (h1.trans_eq ?_) h2.le
    norm_num

theorem numeric {d s : ℕ} (hd : 16 ≤ d) (hs : 3 * s ≤ 2 * d + 3) :
    (d : ℝ) ^ 6 / 2 * (5 ^ s * (5 / 6) ^ (12 * d)) < 1 := by
  have h1 : ∀ n : ℕ, 16 ≤ n → (n : ℝ) ^ 18 * 125 * (353 / 10000) ^ n < 8 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : ((n : ℝ) + 1) ^ 18 ≤ (17 / 16 * n) ^ 18 := by gcongr; linarith
      rw [mul_pow] at h2
      have h3 : ((17 : ℝ) / 16) ^ 18 ≤ 3 := by norm_num
      have h4 : (0 : ℝ) ≤ (353 / 10000) ^ n := by positivity
      have h5 : ((n : ℝ) + 1) ^ 18 ≤ 3 * (n : ℝ) ^ 18 := h2.trans (by gcongr)
      push_cast
      calc ((n : ℝ) + 1) ^ 18 * 125 * (353 / 10000) ^ (n + 1)
          ≤ (3 * (n : ℝ) ^ 18) * 125 * (353 / 10000) ^ (n + 1) := by gcongr
        _ = (3 * 353 / 10000 : ℝ) * (n ^ 18 * 125 * (353 / 10000) ^ n) := by ring
        _ ≤ 1 * (n ^ 18 * 125 * (353 / 10000) ^ n) := by gcongr; norm_num
        _ < 8 := by rw [one_mul]; exact ih
  set x : ℝ := (d : ℝ) ^ 6 / 2 * (5 ^ s * (5 / 6) ^ (12 * d)) with hx
  have hx0 : 0 ≤ x := by positivity
  have h2 : x ^ 3 < 1 := by
    have e1 : x ^ 3 = (d : ℝ) ^ 18 / 8 * (5 ^ (3 * s) * ((5 / 6) ^ 36) ^ d) := by
      rw [hx, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm s 3,
        show 12 * d * 3 = 36 * d by ring]
      norm_num
    have e2 : (5 : ℝ) ^ (3 * s) ≤ 125 * 25 ^ d := by
      refine (pow_le_pow_right₀ (by norm_num) hs).trans_eq ?_
      rw [pow_add, pow_mul]; norm_num; ring
    have e3 : (125 * 25 ^ d : ℝ) * ((5 / 6) ^ 36) ^ d ≤ 125 * (353 / 10000) ^ d := by
      rw [mul_assoc, ← mul_pow]
      gcongr
      norm_num
    rw [e1]
    calc (d : ℝ) ^ 18 / 8 * (5 ^ (3 * s) * ((5 / 6) ^ 36) ^ d)
        ≤ (d : ℝ) ^ 18 / 8 * (125 * 25 ^ d * ((5 / 6) ^ 36) ^ d) := by gcongr
      _ ≤ (d : ℝ) ^ 18 / 8 * (125 * (353 / 10000) ^ d) := by gcongr
      _ = (d ^ 18 * 125 * (353 / 10000) ^ d) / 8 := by ring
      _ < 1 := by rw [div_lt_one (by norm_num)]; exact h1 d hd
  by_contra hcon
  push Not at hcon
  exact absurd (one_le_pow₀ (n := 3) hcon) (not_le.2 h2)

/-- The common neighbours of a pair, written as a set of two vertices. -/
noncomputable def cn (G : SimpleGraph V) (e : Finset V) : Finset V :=
  open Classical in Finset.univ.filter fun w => ∀ u ∈ e, G.Adj u w

/-- There is a colouring with `4 d` colours in which at most `⌊2 d / 3⌋` colours are missing at the
common neighbours of any two vertices. -/
theorem exists_colouring (hd : 16 ≤ d) (G : SimpleGraph V) (hn : Fintype.card V < d ^ 3)
    (hG : MinCodegree G (16 * d)) : ∃ c : V → Fin (4 * d), ∀ u v, u ≠ v →
      4 * d ≤ ((nbh G u ∩ nbh G v).image c).card + 2 * d / 3 := by
  classical
  set s := 2 * d / 3 + 1 with hs
  set N := 4 * d with hN
  have hNr : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 4 * d)
  have hsN : s ≤ N := by omega
  -- the colourings that avoid the colours `S` at the common neighbours of `e`
  let bad : Finset V × Finset (Fin N) → Finset (V → Fin N) := fun x =>
    Fintype.piFinset fun w : V => (if w ∈ cn G x.1 then x.2ᶜ else Finset.univ : Finset (Fin N))
  set I := (Finset.univ : Finset V).powersetCard 2 ×ˢ (Finset.univ : Finset (Fin N)).powersetCard s with hI
  have hbad : ∀ x ∈ I, ((bad x).card : ℝ) ≤ (N : ℝ) ^ Fintype.card V * (5 / 6) ^ (16 * d) := by
    rintro ⟨e, S⟩ hx
    rw [hI, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hx
    obtain ⟨⟨-, he⟩, -, hS⟩ := hx
    simp only at he hS
    have hcard : 16 * d ≤ (cn G e).card := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he
      have := hG u v huv
      rw [ncard_commonNeighbors] at this
      refine this.trans (Finset.card_le_card fun w hw => ?_)
      simp only [cn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      simpa using hw
    have hfac : ∀ w : V, (((if w ∈ cn G e then Sᶜ else Finset.univ : Finset (Fin N)).card : ℕ) : ℝ) ≤
        N * (if w ∈ cn G e then 5 / 6 else 1) := by
      intro w
      split_ifs
      · rw [Finset.card_compl, Fintype.card_fin, hS, Nat.cast_sub hsN]
        have : (2 * d : ℝ) ≤ 3 * s := by
          have : 2 * d ≤ 3 * s := by omega
          exact_mod_cast this
        rw [hN]; push_cast; linarith
      · simp
    calc ((bad (e, S)).card : ℝ)
        = ∏ w : V, (((if w ∈ cn G e then Sᶜ else Finset.univ : Finset (Fin N)).card : ℕ) : ℝ) := by
          simp only [bad, Fintype.card_piFinset]
          push_cast
          rfl
      _ ≤ ∏ w : V, ((N : ℝ) * (if w ∈ cn G e then 5 / 6 else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun w _ => hfac w
      _ = N ^ Fintype.card V * (5 / 6) ^ (cn G e).card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem,
            Finset.univ_inter, Finset.prod_const]
      _ ≤ _ := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hIc : (I.card : ℝ) ≤ (d : ℝ) ^ 6 / 2 * ((6 / 5) ^ N * 5 ^ s) := by
    rw [hI, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin]
    push_cast
    refine mul_le_mul ?_ (choose_le_pow N s) (Nat.cast_nonneg _) (by positivity)
    rw [Nat.cast_choose_two]
    have h1 : (Fintype.card V : ℝ) ≤ d ^ 3 := by exact_mod_cast hn.le
    have h0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have h2 : (Fintype.card V : ℝ) * (Fintype.card V - 1) ≤ d ^ 6 := by nlinarith
    linarith
  have hlt : (I.biUnion bad).card < (Finset.univ : Finset (V → Fin N)).card := by
    have h1 : ((I.biUnion bad).card : ℝ) < (N : ℝ) ^ Fintype.card V := by
      calc ((I.biUnion bad).card : ℝ) ≤ ∑ x ∈ I, ((bad x).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ x ∈ I, (N : ℝ) ^ Fintype.card V * (5 / 6) ^ (16 * d) := Finset.sum_le_sum hbad
        _ = I.card * ((N : ℝ) ^ Fintype.card V * (5 / 6) ^ (16 * d)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) ^ 6 / 2 * ((6 / 5) ^ N * 5 ^ s) *
            ((N : ℝ) ^ Fintype.card V * (5 / 6) ^ (16 * d)) := by gcongr
        _ = (N : ℝ) ^ Fintype.card V * ((d : ℝ) ^ 6 / 2 * (5 ^ s * (5 / 6) ^ (12 * d))) := by
            have : (6 / 5 : ℝ) ^ N * (5 / 6) ^ (16 * d) = (5 / 6) ^ (12 * d) := by
              rw [show 16 * d = N + 12 * d by omega, pow_add, ← mul_assoc, ← mul_pow]
              norm_num
            rw [← this]; ring
        _ < (N : ℝ) ^ Fintype.card V * 1 := by
            have := numeric hd (s := s) (by omega)
            gcongr
        _ = _ := mul_one _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun u v huv => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : s ≤ (((nbh G u ∩ nbh G v).image c)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq h1
  apply hc
  rw [Finset.mem_biUnion]
  refine ⟨({u, v}, S), ?_, ?_⟩
  · rw [hI, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, Finset.card_pair huv⟩, Finset.subset_univ _, hSc⟩
  · simp only [bad, Fintype.mem_piFinset]
    intro w
    split_ifs with hw
    · rw [Finset.mem_compl]
      intro hwS
      have h2 := Finset.mem_compl.1 (hS hwS)
      apply h2
      refine Finset.mem_image_of_mem c ?_
      simpa [cn] using hw
    · exact Finset.mem_univ _

/-! ## Theorem 2 -/

theorem isRigid_small (hd : 16 ≤ d) (G : SimpleGraph V) (hn : Fintype.card V < d ^ 3)
    (hG : MinCodegree G (16 * d)) {a b : V} (hab : a ≠ b) : IsRigid d G := by
  classical
  obtain ⟨c, hc⟩ := exists_colouring hd G hn hG
  set I : Finset (Fin (4 * d)) := Finset.univ.image c with hI
  let c' : V → I := fun v => ⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩
  have hsurj : Function.Surjective c' := by
    rintro ⟨i, hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨v, rfl⟩
  -- the colours at the common neighbours of `u` and `v`, without the colour of `u`
  let J : V → V → Finset I := fun u v => ((nbh G u ∩ nbh G v).image c').erase (c' u)
  have hJc : ∀ u v, u ≠ v → 4 * d ≤ (J u v).card + 1 + 2 * d / 3 := by
    intro u v huv
    have h1 := hc u v huv
    have h2 : (nbh G u ∩ nbh G v).image c = ((nbh G u ∩ nbh G v).image c').image Subtype.val := by
      rw [Finset.image_image]; rfl
    rw [h2, Finset.card_image_of_injective _ Subtype.val_injective] at h1
    have h3 := Finset.pred_card_le_card_erase (s := (nbh G u ∩ nbh G v).image c') (a := c' u)
    simp only [J]
    omega
  have hIc : Fintype.card I = I.card := Fintype.card_coe I
  have hJI : (J a b).card + 1 ≤ I.card := by
    rw [← hIc]
    have h1 : insert (c' a) (J a b) ⊆ Finset.univ := Finset.subset_univ _
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.card_univ] at h2
  have hI4 : I.card ≤ 4 * d := by
    have := Finset.card_le_univ I
    rwa [Fintype.card_fin] at this
  have hJab := hJc a b hab
  refine isRigid_of_quotient G c' hsurj (by omega) ?_ ?_
  · refine isRigid_of_dense (by omega) _ (t := I.card - (4 * d - 2 * d / 3)) ?_ (by omega)
    intro i
    obtain ⟨u, rfl⟩ := hsurj i
    obtain ⟨v, huv⟩ : ∃ v, u ≠ v := by
      by_cases h : u = a
      · exact ⟨b, h ▸ hab⟩
      · exact ⟨a, h⟩
    have h1 : J u v ⊆ nbh (quot G c') (c' u) := by
      intro j hj
      rw [Finset.mem_erase, Finset.mem_image] at hj
      obtain ⟨hj1, w, hw, rfl⟩ := hj
      rw [mem_nbh]
      exact ⟨hj1.symm, u, w, rfl, rfl, mem_nbh.1 (Finset.mem_inter.1 hw).1⟩
    have h2 := Finset.card_le_card h1
    have h3 := hJc u v huv
    omega
  · intro u v h huv
    refine ⟨J u v, by have := hJc u v h; omega, Finset.notMem_erase _ _, fun j hj => ?_⟩
    rw [Finset.mem_erase, Finset.mem_image] at hj
    obtain ⟨hj1, w, hw, rfl⟩ := hj
    rw [Finset.mem_inter, mem_nbh, mem_nbh] at hw
    have h1 : (between G c' (c' u) (c' w)).Adj u w := ⟨hw.1, Or.inl ⟨rfl, rfl⟩⟩
    have h2 : (between G c' (c' u) (c' w)).Adj w v := ⟨hw.2.symm, Or.inr ⟨rfl, huv.symm⟩⟩
    exact h1.reachable.trans h2.reachable

theorem isRigid_zero (G : SimpleGraph V) : IsRigid 0 G := fun _ _ _ _ _ _ => by simp [dotProduct]

/-- **Theorem 2.**  A graph in which every two vertices have at least `k` common neighbours is
`⌊k / 16⌋`-rigid. -/
theorem isRigid_div (k : ℕ) (G : SimpleGraph V) (hG : MinCodegree G k) : IsRigid (k / 16) G := by
  rcases Nat.eq_zero_or_pos (k / 16) with h0 | hpos
  · rw [h0]; exact isRigid_zero G
  set d := k / 16 with hd
  have hk : 16 * d ≤ k := Nat.mul_div_le k 16
  have hG' : MinCodegree G (16 * d) := fun u v h => hk.trans (hG u v h)
  have hGd : MinCodegree G d := fun u v h => (by omega : d ≤ k).trans (hG u v h)
  by_cases hV : ∃ a b : V, a ≠ b
  · obtain ⟨a, b, hab⟩ := hV
    rcases le_or_gt (d ^ 3) (Fintype.card V) with hn | hn
    · exact isRigid_of_minCodegree hpos G hn hGd
    rcases le_or_gt 16 d with h16 | h16
    · exact isRigid_small h16 G hn hG' hab
    · obtain ⟨p, hp⟩ := exists_isGen d V
      refine isRigid_of_closure hp ?_
      refine (closed_closure p G).complete_of_degree hp hpos (hGd.mono (le_closure p G)) ?_
      intro v
      have h1 := (hG'.mono (le_closure p G)).degree (by omega) hab v
      refine le_trans ?_ h1
      nlinarith
  · push Not at hV
    intro p _ m _ u v
    rw [hV u v]
    simp

end CodegreeRigidity
