import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleStabHelpers
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Nearly bipartite compatible edge families (`PROOF.md` §1, `EXACT.md` §2.1)

Formalizes the typical alternating cross-path builder (`exists_typ_cross_path`),
the 7-cycle-to-odd-`ℓ`-cycle upgrade (`compatible_odd_of_seven_cycle_with_typ_edge`),
and the two compatible edge families (`nearly_bipartite_case1_family`, `nearly_bipartite_case2_family`).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section NearlyBipartite

variable {V : Type*} [DecidableEq V]

private lemma exists_common_neighbor_dec (G : SimpleGraph V) (S F : Finset V) (u v : V)
    (hcard : S.card + F.card < (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card) :
    ∃ w ∈ S \ F, G.Adj u w ∧ G.Adj v w := by
  let Su := S.filter (G.Adj u)
  let Sv := S.filter (G.Adj v)
  have hU : (Su ∪ Sv).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hI := Finset.card_union_add_card_inter Su Sv
  have hlt : F.card < (Su ∩ Sv).card := by dsimp only [Su, Sv] at hI hU ⊢; omega
  have hne : ((Su ∩ Sv) \ F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨w, hw⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Su, Sv] at hw
  exact ⟨w, Finset.mem_sdiff.mpr ⟨hw.1.1.1, hw.2⟩, hw.1.1.2, hw.1.2.2⟩

/-- Alternating simple cross-path of odd length `L ≥ 3` between `u ∈ P_typ` and `v ∈ Q_typ`
with all internal vertices in `(P_typ ∪ Q_typ) \ Forb`. -/
private lemma exists_typ_cross_path (G : SimpleGraph V) (P_typ Q_typ Forb : Finset V) (M : ℕ)
    (hPQ : Disjoint P_typ Q_typ)
    (hP : ∀ x ∈ P_typ, Q_typ.card ≤ (Q_typ.filter (G.Adj x)).card + M)
    (hQ : ∀ y ∈ Q_typ, P_typ.card ≤ (P_typ.filter (G.Adj y)).card + M)
    {L : ℕ} (hL3 : 3 ≤ L) (hLodd : Odd L)
    (hsizeP : 2 * M + Forb.card + L + 2 < P_typ.card)
    (hsizeQ : 2 * M + Forb.card + L + 2 < Q_typ.card)
    {u v : V} (hu : u ∈ P_typ) (hv : v ∈ Q_typ) :
    ∃ p : Fin (L + 1) → V,
      IsSimplePath G L u v p ∧
      ∀ i : Fin (L + 1), i ≠ 0 → i ≠ Fin.last L → p i ∈ (P_typ ∪ Q_typ) \ Forb := by
  -- Induction on `t` where `L = 2 * t + 3`.
  obtain ⟨t, ht⟩ : ∃ t, L = 2 * t + 3 := by
    rcases hLodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  subst ht
  clear hL3 hLodd
  induction t generalizing u Forb with
  | zero =>
      -- Length 3: pick `y ∈ (N(u) ∩ Q_typ) \ (Forb ∪ {v})`, then common neighbor `x ∈ P_typ` of `y, v`!
      let F1 := insert v Forb
      have hF1 : F1.card ≤ Forb.card + 1 := Finset.card_insert_le _ _
      have hdu := hP u hu
      have hne1 : ((Q_typ.filter (G.Adj u)) \ F1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      obtain ⟨y, hy⟩ := hne1
      rw [Finset.mem_sdiff, Finset.mem_filter] at hy
      have hyQ : y ∈ Q_typ := hy.1.1
      have huy : G.Adj u y := hy.1.2
      have hyv : y ≠ v := fun h => hy.2 (by simp [F1, h])
      have hyF : y ∉ Forb := fun h => hy.2 (by simp [F1, h])
      let F2 := insert u Forb
      have hF2 : F2.card ≤ Forb.card + 1 := Finset.card_insert_le _ _
      have hdy := hQ y hyQ
      have hdv := hQ v hv
      obtain ⟨x, hx, hyx, hvx⟩ := exists_common_neighbor_dec G P_typ F2 y v (by omega)
      rw [Finset.mem_sdiff] at hx
      have hxP : x ∈ P_typ := hx.1
      have hxu : x ≠ u := fun h => hx.2 (by simp [F2, h])
      have hxF : x ∉ Forb := fun h => hx.2 (by simp [F2, h])
      have hux_disj : u ≠ y := fun h => Finset.disjoint_left.mp hPQ hu (h ▸ hyQ)
      have huv_disj : u ≠ v := fun h => Finset.disjoint_left.mp hPQ hu (h ▸ hv)
      have hxy_disj : x ≠ y := fun h => Finset.disjoint_left.mp hPQ hxP (h ▸ hyQ)
      have hxv_disj : x ≠ v := fun h => Finset.disjoint_left.mp hPQ hxP (h ▸ hv)
      let p : Fin 4 → V := ![u, y, x, v]
      refine ⟨p, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
        · exact absurd hij hux_disj
        · exact absurd hij.symm hxu
        · exact absurd hij huv_disj
        · exact absurd hij.symm hux_disj
        · exact absurd hij.symm hxy_disj
        · exact absurd hij hyv
        · exact absurd hij hxu
        · exact absurd hij hxy_disj
        · exact absurd hij hxv_disj
        · exact absurd hij.symm huv_disj
        · exact absurd hij.symm hyv
        · exact absurd hij.symm hxv_disj
      · intro i; fin_cases i
        · exact huy
        · exact hyx
        · exact hvx.symm
      · intro i hi0 hi3
        fin_cases i
        · exact absurd rfl hi0
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hyQ, hyF⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxP, hxF⟩
        · exact absurd rfl hi3
  | succ t ih =>
      -- Take two greedy steps `u → y ∈ Q_typ → u' ∈ P_typ` avoiding `Forb ∪ {u, v}`
      let F1 := insert v Forb
      have hF1 : F1.card ≤ Forb.card + 1 := Finset.card_insert_le _ _
      have hdu := hP u hu
      have hne1 : ((Q_typ.filter (G.Adj u)) \ F1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      obtain ⟨y, hy⟩ := hne1
      rw [Finset.mem_sdiff, Finset.mem_filter] at hy
      have hyQ : y ∈ Q_typ := hy.1.1
      have huy : G.Adj u y := hy.1.2
      have hyv : y ≠ v := fun h => hy.2 (by simp [F1, h])
      have hyF : y ∉ Forb := fun h => hy.2 (by simp [F1, h])
      let F2 := insert u Forb
      have hF2 : F2.card ≤ Forb.card + 1 := Finset.card_insert_le _ _
      have hdy := hQ y hyQ
      have hne2 : ((P_typ.filter (G.Adj y)) \ F2).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      obtain ⟨u', hu'⟩ := hne2
      rw [Finset.mem_sdiff, Finset.mem_filter] at hu'
      have hu'P : u' ∈ P_typ := hu'.1.1
      have hyu' : G.Adj y u' := hu'.1.2
      have hu'u : u' ≠ u := fun h => hu'.2 (by simp [F2, h])
      have hu'F : u' ∉ Forb := fun h => hu'.2 (by simp [F2, h])
      let Forb' := insert u (insert y Forb)
      have hForb' : Forb'.card ≤ Forb.card + 2 :=
        (Finset.card_insert_le _ _).trans (by linarith [Finset.card_insert_le y Forb])
      obtain ⟨q, hq, hqint⟩ := ih (Forb := Forb') (u := u') hu'P (by omega) (by omega)
      have hq_no_y : ∀ i : Fin (2 * t + 3 + 1), q i ≠ y := by
        intro i heq
        by_cases h0 : i = 0
        · subst h0; rw [hq.2.1] at heq; exact Finset.disjoint_left.mp hPQ hu'P (heq ▸ hyQ)
        · by_cases hl : i = Fin.last (2 * t + 3)
          · subst hl; rw [hq.2.2.1] at heq; exact hyv heq.symm
          · exact (Finset.mem_sdiff.mp (hqint i h0 hl)).2 (heq ▸ by simp [Forb'])
      have hq_no_u : ∀ i : Fin (2 * t + 3 + 1), q i ≠ u := by
        intro i heq
        by_cases h0 : i = 0
        · subst h0; rw [hq.2.1] at heq; exact hu'u heq
        · by_cases hl : i = Fin.last (2 * t + 3)
          · subst hl; rw [hq.2.2.1] at heq; exact Finset.disjoint_left.mp hPQ hu (heq ▸ hv)
          · exact (Finset.mem_sdiff.mp (hqint i h0 hl)).2 (heq ▸ by simp [Forb'])
      have h1 := isSimplePath_cons hyu' hq hq_no_y
      have h1_no_u : ∀ i : Fin (2 * t + 3 + 1 + 1), Fin.cons (α := fun _ => V) y q i ≠ u := by
        intro i
        refine Fin.cases ?_ (fun i' => hq_no_u i') i
        exact fun h => Finset.disjoint_left.mp hPQ hu (h ▸ hyQ)
      have h2 := isSimplePath_cons huy h1 h1_no_u
      refine ⟨Fin.cons u (Fin.cons y q), h2, ?_⟩
      intro i hi0 hil
      refine Fin.cases (fun h _ => absurd rfl h) (fun i' _ hil' => ?_) i hi0 hil
      refine Fin.cases (fun _ => ?_) (fun i'' hil'' => ?_) i' hil'
      · simp only [Fin.cons_succ, Fin.cons_zero]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hyQ, hyF⟩
      · simp only [Fin.cons_succ]
        by_cases h0 : i'' = 0
        · subst h0; rw [hq.2.1]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu'P, hu'F⟩
        · have hl' : i'' ≠ Fin.last (2 * t + 3) := fun h => hil'' (by subst h; rfl)
          have hm := Finset.mem_sdiff.mp (hqint i'' h0 hl')
          exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hm.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩

/-- Upgrading a simple 7-cycle containing `e₁, e₂` and a third typical cross edge `s(x, y)`
(`x ∈ P_typ, y ∈ Q_typ`) to a simple `ℓ`-cycle for any odd `7 ≤ ℓ`. -/
private lemma compatible_odd_of_seven_cycle_with_typ_edge (G : SimpleGraph V)
    (P_typ Q_typ : Finset V) (M : ℕ)
    (hPQ : Disjoint P_typ Q_typ)
    (hP : ∀ x ∈ P_typ, Q_typ.card ≤ (Q_typ.filter (G.Adj x)).card + M)
    (hQ : ∀ y ∈ Q_typ, P_typ.card ≤ (P_typ.filter (G.Adj y)).card + M)
    {ℓ : ℕ} (hℓ7 : 7 ≤ ℓ) (hℓodd : Odd ℓ)
    (hsizeP : 2 * M + ℓ + 2 < P_typ.card)
    (hsizeQ : 2 * M + ℓ + 2 < Q_typ.card)
    {e₁ e₂ : Sym2 V} {c : Fin 7 → V} (hc : IsSimpleCycle G 7 c)
    {i₁ i₂ k : Fin 7} (hi₁ : cycleEdge c i₁ = e₁) (hi₂ : cycleEdge c i₂ = e₂)
    (hki₁ : k ≠ i₁) (hki₂ : k ≠ i₂)
    (htyp : (c k ∈ P_typ ∧ c (finNext k) ∈ Q_typ) ∨ (c k ∈ Q_typ ∧ c (finNext k) ∈ P_typ)) :
    Compatible G ℓ e₁ e₂ := by
  by_cases h7 : ℓ = 7
  · subst h7; exact ⟨c, hc, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
  · have hℓ9 : 9 ≤ ℓ := by rcases hℓodd with ⟨t, ht⟩; omega
    have hLodd : Odd (ℓ - 6) := by rcases hℓodd with ⟨t, ht⟩; exact ⟨t - 3, by omega⟩
    let u := c k
    let v := c (finNext k)
    let F : Finset V := (Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k)).image c
    have hFc : F.card ≤ 5 := by
      have h1 : F.card ≤ (Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k)).card :=
        Finset.card_image_le
      have hfk : finNext k ≠ k := finNext_ne_self (by omega) k
      have h2 : (Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k)).card = 5 := by
        have heq : Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k) =
            Finset.univ \ {k, finNext k} := by ext j; simp
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hfk.symm]; simp
      omega
    -- Build path `p₂` of length `ℓ - 6` from `u` to `v` avoiding `F`
    have hp₂_ex : ∃ p₂ : Fin (ℓ - 6 + 1) → V,
        IsSimplePath G (ℓ - 6) u v p₂ ∧
        ∀ j : Fin (ℓ - 6 + 1), j ≠ 0 → j ≠ Fin.last (ℓ - 6) → p₂ j ∉ F := by
      rcases htyp with ⟨huP, hvQ⟩ | ⟨huQ, hvP⟩
      · obtain ⟨p₂, hp₂, hp₂int⟩ := exists_typ_cross_path G P_typ Q_typ F M hPQ hP hQ
          (by omega) hLodd (by omega) (by omega) huP hvQ
        exact ⟨p₂, hp₂, fun j hj0 hjl => (Finset.mem_sdiff.mp (hp₂int j hj0 hjl)).2⟩
      · obtain ⟨p₂, hp₂, hp₂int⟩ := exists_typ_cross_path G P_typ Q_typ F M hPQ hP hQ
          (by omega) hLodd (by omega) (by omega) hvP huQ
        let q₂ : Fin (ℓ - 6 + 1) → V := fun j => p₂ j.rev
        refine ⟨q₂, ⟨hp₂.1.comp Fin.rev_injective, by simp [q₂, hp₂.2.2.1, u],
          by simp [q₂, hp₂.2.1, v], fun i => ?_⟩, fun j hj0 hjl => ?_⟩
        · dsimp only [q₂]
          have h1 : i.succ.rev = i.rev.castSucc := by ext; simp
          have h2 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
          rw [h1, h2]; exact (hp₂.2.2.2 i.rev).symm
        · have hj0' : j.rev ≠ 0 := fun h => hjl (by
            have := congrArg Fin.rev h; simpa using this)
          have hjl' : j.rev ≠ Fin.last (ℓ - 6) := fun h => hj0 (by
            have := congrArg Fin.rev h; simpa using this)
          exact (Finset.mem_sdiff.mp (hp₂int j.rev hj0' hjl')).2
    obtain ⟨p₂, hp₂, hp₂F⟩ := hp₂_ex
    -- Glue with the 6-edge path `p₁` from `v` to `u` along `c`
    let step7 : ℕ → Fin 7 := fun t => ⟨(k.val + 1 + t) % 7, Nat.mod_lt _ (by omega)⟩
    let p₁ : Fin 7 → V := fun t => c (step7 t.val)
    have hstep_inj : Function.Injective (fun t : Fin 7 => step7 t.val) := by
      intro t₁ t₂ heq; have hv := congrArg Fin.val heq; dsimp only [step7] at hv; omega
    have hp₁ : IsSimplePath G 6 v u p₁ := by
      refine ⟨hc.2.1.comp hstep_inj, ?_, ?_, ?_⟩
      · simp [p₁, step7, v, finNext]
      · dsimp only [p₁, step7, u]; congr 1; ext
        show (k.val + 1 + 6) % 7 = k.val
        rw [show k.val + 1 + 6 = k.val + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · intro i
        have hnxt : finNext (step7 i.castSucc.val) = step7 i.succ.val := by
          ext; simp only [finNext, step7, Fin.val_castSucc, Fin.val_succ, Nat.mod_add_mod, Nat.add_assoc]
        dsimp only [p₁]; rw [← hnxt]; exact hc.2.2 _
    have huv : v ≠ u := (hc.2.2 k).ne.symm
    have hdisj : ∀ (i : Fin 7) (j : Fin (ℓ - 6 + 1)),
        i ≠ 0 → i ≠ Fin.last 6 → j ≠ 0 → j ≠ Fin.last (ℓ - 6) → p₁ i ≠ p₂ j := by
      intro i j hi0 hi6 hj0 hjl heq
      have hmem : p₁ i ∈ F := by
        refine Finset.mem_image.mpr ⟨step7 i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · intro h; have hv := congrArg Fin.val h; dsimp only [step7] at hv
          have : i.val ≠ 6 := fun h6 => hi6 (Fin.ext h6); omega
        · intro h; have hv := congrArg Fin.val h; dsimp only [step7, finNext] at hv
          have : i.val ≠ 0 := fun h0 => hi0 (Fin.ext h0); omega
      exact hp₂F j hj0 hjl (heq ▸ hmem)
    obtain ⟨c', hc', h1, _⟩ := isSimpleCycle_of_two_paths (L₁ := 6) (L₂ := ℓ - 6) (ℓ := ℓ)
      (by omega) (by omega) (by omega) (by omega) huv hp₁ hp₂ hdisj
    have hfind : ∀ m : Fin 7, m ≠ k → ∃ t : Fin 6, s(p₁ t.castSucc, p₁ t.succ) = cycleEdge c m := by
      intro m hmk
      let tv : ℕ := (m.val + 7 - (k.val + 1) % 7) % 7
      have htv_lt6 : tv < 6 := by dsimp only [tv]; omega
      refine ⟨⟨tv, htv_lt6⟩, ?_⟩
      have hst : step7 tv = m := by ext; dsimp only [step7, tv]; omega
      have hnxt : step7 (tv + 1) = finNext m := by ext; simp only [step7, finNext, tv]; omega
      simp only [p₁, cycleEdge, Fin.val_castSucc, Fin.val_succ, hst, hnxt]
    obtain ⟨t₁, ht₁⟩ := hfind i₁ hki₁.symm
    obtain ⟨t₂, ht₂⟩ := hfind i₂ hki₂.symm
    obtain ⟨j₁, hj₁⟩ := h1 t₁
    obtain ⟨j₂, hj₂⟩ := h1 t₂
    exact ⟨c', hc', ⟨j₁, hj₁.trans (ht₁.trans hi₁)⟩, ⟨j₂, hj₂.trans (ht₂.trans hi₂)⟩⟩

omit [DecidableEq V] in
/-- Helper: constructing an explicit 7-cycle from 7 pairwise distinct vertices with cyclic edges. -/
private lemma isSimpleCycle_seven {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 : V}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h56 : v5 ≠ v6)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e60 : G.Adj v6 v0) :
    IsSimpleCycle G 7 ![v0, v1, v2, v3, v4, v5, v6] := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  · intro i
    fin_cases i <;> simpa [finNext]

variable [Fintype V]

/-- Case 1 of `PROOF.md` §1: given an internal edge `u ~ v` in `P` whose common typical
neighbors `S ⊆ Q_typ` are large, all edges from `P_typ \ {u, v}` to `S` form an `ℓ`-compatible family. -/
theorem nearly_bipartite_case1_family (G : SimpleGraph V)
    (P Q P_typ Q_typ : Finset V) (M : ℕ)
    (hPQ : Disjoint P Q) (hPt : P_typ ⊆ P) (hQt : Q_typ ⊆ Q)
    (hP : ∀ x ∈ P_typ, Q_typ.card ≤ (Q_typ.filter (G.Adj x)).card + M)
    (hQ : ∀ y ∈ Q_typ, P_typ.card ≤ (P_typ.filter (G.Adj y)).card + M)
    {ℓ : ℕ} (hℓ7 : 7 ≤ ℓ) (hℓodd : Odd ℓ)
    (hsizeP : 2 * M + ℓ + 4 < P_typ.card)
    (hsizeQ : 2 * M + ℓ + 4 < Q_typ.card)
    {u v : V} (huP : u ∈ P) (hvP : v ∈ P) (huv : G.Adj u v)
    (S : Finset V) (hSQ : S ⊆ Q_typ) (hS_adj : ∀ s ∈ S, G.Adj u s ∧ G.Adj v s)
    (hS_size : M + 4 < S.card) :
    IsCompatibleFamily G ℓ (crossEdgeFinset G ((P_typ.erase u).erase v) S) := by
  have hPtQt : Disjoint P_typ Q_typ := hPQ.mono hPt hQt
  have hdisj_PS : Disjoint ((P_typ.erase u).erase v) S :=
    hPQ.mono ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hPt)) (hSQ.trans hQt)
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro e₁ h1 e₂ h2 hne
  rw [crossEdgeFinset, Finset.mem_filter] at h1 h2
  rcases h1 with ⟨he1, a, ha, b, hb, rfl⟩
  rcases h2 with ⟨he2, c, hc, d, hd, rfl⟩
  have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he1
  have hcd : G.Adj c d := SimpleGraph.mem_edgeFinset.mp he2
  rw [Finset.mem_erase, Finset.mem_erase] at ha hc
  have haPt : a ∈ P_typ := ha.2.2
  have hcPt : c ∈ P_typ := hc.2.2
  have hbQt : b ∈ Q_typ := hSQ hb
  have hdQt : d ∈ Q_typ := hSQ hd
  have haP : a ∈ P := hPt haPt
  have hcP : c ∈ P := hPt hcPt
  have hbQ : b ∈ Q := hQt hbQt
  have hdQ : d ∈ Q := hQt hdQt
  have hPneQ : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hPQ hx (h ▸ hy)
  by_cases hac : a = c
  · -- Subcase 1b: `a = c`, `b ≠ d` (`u, s, c', b, a, d, v, u`)
    subst hac
    have hbd : b ≠ d := fun h => hne (by rw [h])
    -- Pick `s ∈ S \ {b, d}`
    have hs_ne : (S \ {b, d}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have h2 : ({b, d} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    obtain ⟨s, hs⟩ := hs_ne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have hsS : s ∈ S := hs.1
    have hsQ : s ∈ Q := hQt (hSQ hsS)
    -- Pick `x ∈ P_typ \ {u, v, a}` common neighbor of `s, b`
    let Fp : Finset V := {u, v, a}
    have hFp : Fp.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := v) (b := a)])
    have hds := hQ s (hSQ hsS)
    have hdb := hQ b hbQt
    obtain ⟨x, hx, hsx, hbx⟩ := exists_common_neighbor_dec G P_typ Fp s b (by omega)
    rw [Finset.mem_sdiff] at hx
    have hxPt : x ∈ P_typ := hx.1
    have hxP : x ∈ P := hPt hxPt
    have hxu : x ≠ u := fun h => hx.2 (by simp [Fp, h])
    have hxv : x ≠ v := fun h => hx.2 (by simp [Fp, h])
    have hxa : x ≠ a := fun h => hx.2 (by simp [Fp, h])
    let cyc : Fin 7 → V := ![u, s, x, b, a, d, v]
    have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
      (hPneQ u huP s hsQ) hxu.symm (hPneQ u huP b hbQ) ha.2.1.symm (hPneQ u huP d hdQ) huv.ne
      (hPneQ x hxP s hsQ).symm hs.2.1 (hPneQ a haP s hsQ).symm hs.2.2 (hPneQ v hvP s hsQ).symm
      (hPneQ x hxP b hbQ) hxa (hPneQ x hxP d hdQ) hxv
      (hPneQ a haP b hbQ).symm hbd (hPneQ v hvP b hbQ).symm
      (hPneQ a haP d hdQ) ha.1
      (hPneQ v hvP d hdQ).symm
      (hS_adj s hsS).1 hsx hbx.symm hab.symm hcd (hS_adj d hd).2.symm huv.symm
    exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
      hℓ7 hℓodd (by omega) (by omega) hcyc
      (i₁ := 3) (i₂ := 4) (k := 1)
      (by simp [cyc, cycleEdge, finNext, Sym2.eq_swap])
      (by simp [cyc, cycleEdge, finNext])
      (by decide) (by decide) (Or.inr ⟨hSQ hsS, hxPt⟩)
  · by_cases hbd : b = d
    · -- Subcase 1c: `a ≠ c`, `b = d` (`u, s, a, b, c, t, v, u`)
      subst hbd
      -- Pick `s ∈ S \ {b}` adjacent to `a`
      have ha_adj_S : S.card ≤ (S.filter (G.Adj a)).card + M := by
        have haQ := hP a haPt
        have hsub : S \ S.filter (G.Adj a) ⊆ Q_typ \ Q_typ.filter (G.Adj a) := by
          intro y hy; rw [Finset.mem_sdiff, Finset.mem_filter] at hy ⊢
          exact ⟨hSQ hy.1, fun h => hy.2 ⟨hy.1, h.2⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
        have h1 : (S.filter (G.Adj a)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (Q_typ.filter (G.Adj a)).card ≤ Q_typ.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have hs_ne : (S.filter (G.Adj a) \ {b}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); simp at this; omega
      obtain ⟨s, hs⟩ := hs_ne
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at hs
      -- Pick `t ∈ S \ {b, s}` adjacent to `c`
      have hc_adj_S : S.card ≤ (S.filter (G.Adj c)).card + M := by
        have hcQ := hP c hcPt
        have hsub : S \ S.filter (G.Adj c) ⊆ Q_typ \ Q_typ.filter (G.Adj c) := by
          intro y hy; rw [Finset.mem_sdiff, Finset.mem_filter] at hy ⊢
          exact ⟨hSQ hy.1, fun h => hy.2 ⟨hy.1, h.2⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
        have h1 : (S.filter (G.Adj c)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (Q_typ.filter (G.Adj c)).card ≤ Q_typ.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have ht_ne : (S.filter (G.Adj c) \ {b, s}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have h2 : ({b, s} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      obtain ⟨t, ht⟩ := ht_ne
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hsQ : s ∈ Q := hQt (hSQ hs.1.1)
      have htQ : t ∈ Q := hQt (hSQ ht.1.1)
      let cyc : Fin 7 → V := ![u, s, a, b, c, t, v]
      have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
        (hPneQ u huP s hsQ) ha.2.1.symm (hPneQ u huP b hbQ) hc.2.1.symm (hPneQ u huP t htQ) huv.ne
        (hPneQ a haP s hsQ).symm hs.2 (hPneQ c hcP s hsQ).symm (Ne.symm ht.2.2) (hPneQ v hvP s hsQ).symm
        (hPneQ a haP b hbQ) hac (hPneQ a haP t htQ) ha.1
        (hPneQ c hcP b hbQ).symm (Ne.symm ht.2.1) (hPneQ v hvP b hbQ).symm
        (hPneQ c hcP t htQ) hc.1
        (hPneQ v hvP t htQ).symm
        (hS_adj s hs.1.1).1 hs.1.2.symm hab hcd.symm ht.1.2 (hS_adj t ht.1.1).2.symm huv.symm
      exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
        hℓ7 hℓodd (by omega) (by omega) hcyc
        (i₁ := 2) (i₂ := 3) (k := 1)
        (by simp [cyc, cycleEdge, finNext])
        (by simp [cyc, cycleEdge, finNext, Sym2.eq_swap])
        (by decide) (by decide) (Or.inr ⟨hSQ hs.1.1, haPt⟩)
    · -- Subcase 1a: `ab, cd` disjoint (`u, v, b, a, t, c, d, u`)
      let Fq : Finset V := {b, d}
      have hFq : Fq.card ≤ 2 := Finset.card_le_two
      have hda := hP a haPt
      have hdc := hP c hcPt
      obtain ⟨t, ht, hat, hct⟩ := exists_common_neighbor_dec G Q_typ Fq a c (by omega)
      rw [Finset.mem_sdiff] at ht
      have htQt : t ∈ Q_typ := ht.1
      have htQ : t ∈ Q := hQt htQt
      have htb : t ≠ b := fun h => ht.2 (by simp [Fq, h])
      have htd : t ≠ d := fun h => ht.2 (by simp [Fq, h])
      let cyc : Fin 7 → V := ![u, v, b, a, t, c, d]
      have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
        huv.ne (hPneQ u huP b hbQ) ha.2.1.symm (hPneQ u huP t htQ) hc.2.1.symm (hPneQ u huP d hdQ)
        (hPneQ v hvP b hbQ) ha.1.symm (hPneQ v hvP t htQ) hc.1.symm (hPneQ v hvP d hdQ)
        (hPneQ a haP b hbQ).symm htb.symm (hPneQ c hcP b hbQ).symm hbd
        (hPneQ a haP t htQ) hac (hPneQ a haP d hdQ)
        (hPneQ c hcP t htQ).symm htd
        (hPneQ c hcP d hdQ)
        huv (hS_adj b hb).2 hab.symm hat hct.symm hcd (hS_adj d hd).1.symm
      exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
        hℓ7 hℓodd (by omega) (by omega) hcyc
        (i₁ := 2) (i₂ := 5) (k := 3)
        (by simp [cyc, cycleEdge, finNext, Sym2.eq_swap])
        (by simp [cyc, cycleEdge, finNext])
        (by decide) (by decide) (Or.inl ⟨haPt, htQt⟩)

/-- Case 2 of `PROOF.md` §1: given a vertex `x ∈ P` with large typical neighborhoods
`S ⊆ P_typ \ {x}` and `T ⊆ Q_typ`, all cross edges between `P_typ \ {x}` and `Q_typ`
incident with `S ∪ T` form an `ℓ`-compatible family. -/
theorem nearly_bipartite_case2_family (G : SimpleGraph V)
    (P Q P_typ Q_typ : Finset V) (M : ℕ)
    (hPQ : Disjoint P Q) (hPt : P_typ ⊆ P) (hQt : Q_typ ⊆ Q)
    (hP : ∀ z ∈ P_typ, Q_typ.card ≤ (Q_typ.filter (G.Adj z)).card + M)
    (hQ : ∀ y ∈ Q_typ, P_typ.card ≤ (P_typ.filter (G.Adj y)).card + M)
    {ℓ : ℕ} (hℓ7 : 7 ≤ ℓ) (hℓodd : Odd ℓ)
    (hsizeP : 2 * M + ℓ + 6 < P_typ.card)
    (hsizeQ : 2 * M + ℓ + 6 < Q_typ.card)
    {x : V} (hxP : x ∈ P)
    (S T : Finset V) (hSP : S ⊆ P_typ.erase x) (hTQ : T ⊆ Q_typ)
    (hS_adj : ∀ s ∈ S, G.Adj x s) (hT_adj : ∀ t ∈ T, G.Adj x t)
    (hS_size : M + 4 < S.card) (hT_size : M + 4 < T.card) :
    IsCompatibleFamily G ℓ ((crossEdgeFinset G (P_typ.erase x) Q_typ).filter
      (fun e => ∃ a ∈ P_typ.erase x, ∃ b ∈ Q_typ, e = s(a, b) ∧ (a ∈ S ∨ b ∈ T))) := by
  have hPtQt : Disjoint P_typ Q_typ := hPQ.mono hPt hQt
  have hPneQ : ∀ u ∈ P, ∀ v ∈ Q, u ≠ v := fun u hu v hv h => Finset.disjoint_left.mp hPQ hu (h ▸ hv)
  have hS_adj_from : ∀ y ∈ Q_typ, S.card ≤ (S.filter (G.Adj y)).card + M := by
    intro y hy
    have hyP := hQ y hy
    have hSsub : S ⊆ P_typ := hSP.trans (Finset.erase_subset _ _)
    have hsub : S \ S.filter (G.Adj y) ⊆ P_typ \ P_typ.filter (G.Adj y) := by
      intro z hz; rw [Finset.mem_sdiff, Finset.mem_filter] at hz ⊢
      exact ⟨hSsub hz.1, fun h => hz.2 ⟨hz.1, h.2⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
    have h1 : (S.filter (G.Adj y)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (P_typ.filter (G.Adj y)).card ≤ P_typ.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hT_adj_from : ∀ z ∈ P_typ, T.card ≤ (T.filter (G.Adj z)).card + M := by
    intro z hz
    have hzQ := hP z hz
    have hsub : T \ T.filter (G.Adj z) ⊆ Q_typ \ Q_typ.filter (G.Adj z) := by
      intro y hy; rw [Finset.mem_sdiff, Finset.mem_filter] at hy ⊢
      exact ⟨hTQ hy.1, fun h => hy.2 ⟨hy.1, h.2⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
    have h1 : (T.filter (G.Adj z)).card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Q_typ.filter (G.Adj z)).card ≤ Q_typ.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  refine ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_⟩
  intro e₁ h1 e₂ h2 hne
  rw [Finset.mem_filter] at h1 h2
  rcases h1 with ⟨h1c, a, ha, b, hb, rfl, hmark1⟩
  rcases h2 with ⟨h2c, c, hc, d, hd, rfl, hmark2⟩
  have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp h1c).1
  have hcd : G.Adj c d := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp h2c).1
  rw [Finset.mem_erase] at ha hc
  have hax : a ≠ x := ha.1; have haPt : a ∈ P_typ := ha.2; have haP : a ∈ P := hPt haPt
  have hcx : c ≠ x := hc.1; have hcPt : c ∈ P_typ := hc.2; have hcP : c ∈ P := hPt hcPt
  have hbQ : b ∈ Q := hQt hb; have hdQ : d ∈ Q := hQt hd
  by_cases hac : a = c
  · -- Subcase 2c: adjacent sharing `a = c ∈ P_typ \ {x}`, `b ≠ d ∈ Q_typ` (`a, b, s, x, r, p, d, a`)
    subst hac
    have hbd : b ≠ d := fun h => hne (by rw [h])
    -- Pick `s ∈ S \ {a}` adjacent to `b`
    have hs_ne : (S.filter (G.Adj b) \ {a}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have := hS_adj_from b hb; simp at *; omega
    obtain ⟨s, hs⟩ := hs_ne
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at hs
    have hsS : s ∈ S := hs.1.1; have hbs : G.Adj b s := hs.1.2; have hsa : s ≠ a := hs.2
    have hs_er := Finset.mem_erase.mp (hSP hsS)
    have hsx : s ≠ x := hs_er.1; have hsP : s ∈ P := hPt hs_er.2
    -- Pick `r ∈ T \ {b, d}`
    have hr_ne : (T \ {b, d}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have h2 : ({b, d} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    obtain ⟨r, hr⟩ := hr_ne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have hrT : r ∈ T := hr.1; have hrQt : r ∈ Q_typ := hTQ hrT; have hrQ : r ∈ Q := hQt hrQt
    -- Pick `p ∈ P_typ \ {x, a, s}` common neighbor of `r, d`
    let Fp : Finset V := {x, a, s}
    have hFp : Fp.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := a) (b := s)])
    have hdr := hQ r hrQt; have hdd := hQ d hd
    obtain ⟨p, hp, hrp, hdp⟩ := exists_common_neighbor_dec G P_typ Fp r d (by omega)
    rw [Finset.mem_sdiff] at hp
    have hpPt : p ∈ P_typ := hp.1; have hpP : p ∈ P := hPt hpPt
    have hpx : p ≠ x := fun h => hp.2 (by simp [Fp, h])
    have hpa : p ≠ a := fun h => hp.2 (by simp [Fp, h])
    have hps : p ≠ s := fun h => hp.2 (by simp [Fp, h])
    let cyc : Fin 7 → V := ![a, b, s, x, r, p, d]
    have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
      (hPneQ a haP b hbQ) hsa.symm hax (hPneQ a haP r hrQ) hpa.symm (hPneQ a haP d hdQ)
      (hPneQ s hsP b hbQ).symm (hPneQ x hxP b hbQ).symm (Ne.symm hr.2.1) (hPneQ p hpP b hbQ).symm hbd
      hsx (hPneQ s hsP r hrQ) hps.symm (hPneQ s hsP d hdQ)
      (hPneQ x hxP r hrQ) hpx.symm (hPneQ x hxP d hdQ)
      (hPneQ p hpP r hrQ).symm hr.2.2
      (hPneQ p hpP d hdQ)
      hab hbs (hS_adj s hsS).symm (hT_adj r hrT) hrp hdp.symm hcd.symm
    exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
      hℓ7 hℓodd (by omega) (by omega) hcyc
      (i₁ := 0) (i₂ := 6) (k := 4)
      (by simp [cyc, cycleEdge, finNext])
      (by simp [cyc, cycleEdge, finNext, Sym2.eq_swap])
      (by decide) (by decide) (Or.inr ⟨hrQt, hpPt⟩)
  · by_cases hbd : b = d
    · -- Subcase 2b: adjacent sharing `b = d ∈ Q_typ`, `a ≠ c ∈ P_typ \ {x}` (`b, a, r, x, s, t, c, b`)
      subst hbd
      -- Pick `r ∈ T \ {b}` adjacent to `a`
      have hr_ne : (T.filter (G.Adj a) \ {b}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have := hT_adj_from a haPt; simp at *; omega
      obtain ⟨r, hr⟩ := hr_ne
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at hr
      have hrT : r ∈ T := hr.1.1; have har : G.Adj a r := hr.1.2; have hrb : r ≠ b := hr.2
      have hrQ : r ∈ Q := hQt (hTQ hrT)
      -- Pick `s ∈ S \ {a, c}`
      have hs_ne : (S \ {a, c}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have h2 : ({a, c} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      obtain ⟨s, hs⟩ := hs_ne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have hsS : s ∈ S := hs.1
      have hs_er := Finset.mem_erase.mp (hSP hsS)
      have hsx : s ≠ x := hs_er.1; have hsPt : s ∈ P_typ := hs_er.2; have hsP : s ∈ P := hPt hsPt
      -- Pick `t ∈ Q_typ \ {b, r}` common neighbor of `s, c`
      let Fq : Finset V := {b, r}
      have hFq : Fq.card ≤ 2 := Finset.card_le_two
      have hds := hP s hsPt; have hdc := hP c hcPt
      obtain ⟨t, ht, hst, hct⟩ := exists_common_neighbor_dec G Q_typ Fq s c (by omega)
      rw [Finset.mem_sdiff] at ht
      have htQt : t ∈ Q_typ := ht.1; have htQ : t ∈ Q := hQt htQt
      have htb : t ≠ b := fun h => ht.2 (by simp [Fq, h])
      have htr : t ≠ r := fun h => ht.2 (by simp [Fq, h])
      let cyc : Fin 7 → V := ![b, a, r, x, s, t, c]
      have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
        (hPneQ a haP b hbQ).symm hrb.symm (hPneQ x hxP b hbQ).symm (hPneQ s hsP b hbQ).symm htb.symm (hPneQ c hcP b hbQ).symm
        (hPneQ a haP r hrQ) hax (Ne.symm hs.2.1) (hPneQ a haP t htQ) hac
        (hPneQ x hxP r hrQ).symm (hPneQ s hsP r hrQ).symm htr.symm (hPneQ c hcP r hrQ).symm
        hsx.symm (hPneQ x hxP t htQ) hcx.symm
        (hPneQ s hsP t htQ) hs.2.2
        (hPneQ c hcP t htQ).symm
        hab.symm har (hT_adj r hrT).symm (hS_adj s hsS) hst hct.symm hcd
      exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
        hℓ7 hℓodd (by omega) (by omega) hcyc
        (i₁ := 0) (i₂ := 6) (k := 4)
        (by simp [cyc, cycleEdge, finNext, Sym2.eq_swap])
        (by simp [cyc, cycleEdge, finNext])
        (by decide) (by decide) (Or.inl ⟨hsPt, htQt⟩)
    · -- Subcase 2a: disjoint edges `a ≠ c`, `b ≠ d`! Split on marks `(a ∈ S ∨ b ∈ T)` and `(c ∈ S ∨ d ∈ T)`.
      -- Helper for opposite-side marks: `a' ∈ S` and `d' ∈ T`
      have hopp : ∀ (a' c' : V) (ha'x : a' ≠ x) (ha'Pt : a' ∈ P_typ) (hc'x : c' ≠ x) (hc'Pt : c' ∈ P_typ)
          (b' d' : V) (hb'Qt : b' ∈ Q_typ) (hd'Qt : d' ∈ Q_typ)
          (ha'c' : a' ≠ c') (hb'd' : b' ≠ d')
          (he1 : G.Adj a' b') (he2 : G.Adj c' d') (ha'S : a' ∈ S) (hd'T : d' ∈ T),
          Compatible G ℓ s(a', b') s(c', d') := by
        intro a' c' ha'x ha'Pt hc'x hc'Pt b' d' hb'Qt hd'Qt ha'c' hb'd' he1 he2 ha'S hd'T
        have ha'P := hPt ha'Pt; have hc'P := hPt hc'Pt
        have hb'Q := hQt hb'Qt; have hd'Q := hQt hd'Qt
        -- Pick `p ∈ (P_typ.filter (G.Adj b')) \ {x, a', c'}`
        let Fp : Finset V := {x, a', c'}
        have hFp : Fp.card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := a') (b := c')])
        have hdb' := hQ b' hb'Qt
        have hp_ne : (P_typ.filter (G.Adj b') \ Fp).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
        obtain ⟨p, hp⟩ := hp_ne
        rw [Finset.mem_sdiff, Finset.mem_filter] at hp
        have hpPt : p ∈ P_typ := hp.1.1; have hb'p : G.Adj b' p := hp.1.2; have hpP : p ∈ P := hPt hpPt
        have hpx : p ≠ x := fun h => hp.2 (by simp [Fp, h])
        have hpa' : p ≠ a' := fun h => hp.2 (by simp [Fp, h])
        have hpc' : p ≠ c' := fun h => hp.2 (by simp [Fp, h])
        -- Pick `q ∈ Q_typ \ {b', d'}` common neighbor of `p, c'`
        let Fq : Finset V := {b', d'}
        have hFq : Fq.card ≤ 2 := Finset.card_le_two
        have hdp := hP p hpPt; have hdc' := hP c' hc'Pt
        obtain ⟨q, hq, hpq, hc'q⟩ := exists_common_neighbor_dec G Q_typ Fq p c' (by omega)
        rw [Finset.mem_sdiff] at hq
        have hqQt : q ∈ Q_typ := hq.1; have hqQ : q ∈ Q := hQt hqQt
        have hqb' : q ≠ b' := fun h => hq.2 (by simp [Fq, h])
        have hqd' : q ≠ d' := fun h => hq.2 (by simp [Fq, h])
        let cyc : Fin 7 → V := ![x, a', b', p, q, c', d']
        have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
          ha'x.symm (hPneQ x hxP b' hb'Q) hpx.symm (hPneQ x hxP q hqQ) hc'x.symm (hPneQ x hxP d' hd'Q)
          (hPneQ a' ha'P b' hb'Q) hpa'.symm (hPneQ a' ha'P q hqQ) ha'c' (hPneQ a' ha'P d' hd'Q)
          (hPneQ p hpP b' hb'Q).symm hqb'.symm (hPneQ c' hc'P b' hb'Q).symm hb'd'
          (hPneQ p hpP q hqQ) hpc' (hPneQ p hpP d' hd'Q)
          (hPneQ c' hc'P q hqQ).symm hqd'
          (hPneQ c' hc'P d' hd'Q)
          (hS_adj a' ha'S) he1 hb'p hpq hc'q.symm he2 (hT_adj d' hd'T).symm
        exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
          hℓ7 hℓodd (by omega) (by omega) hcyc
          (i₁ := 1) (i₂ := 5) (k := 3)
          (by simp [cyc, cycleEdge, finNext])
          (by simp [cyc, cycleEdge, finNext])
          (by decide) (by decide) (Or.inl ⟨hpPt, hqQt⟩)
      rcases hmark1 with haS | hbT <;> rcases hmark2 with hcS | hdT
      · -- Both marks in `P`: `a ∈ S, c ∈ S` (`x, a, b, p, d, c, t, x`)
        let Fp : Finset V := {x, a, c}
        have hFp : Fp.card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := a) (b := c)])
        have hdb := hQ b hb; have hdd := hQ d hd
        obtain ⟨p, hp, hbp, hdp⟩ := exists_common_neighbor_dec G P_typ Fp b d (by omega)
        rw [Finset.mem_sdiff] at hp
        have hpPt : p ∈ P_typ := hp.1; have hpP : p ∈ P := hPt hpPt
        have hpx : p ≠ x := fun h => hp.2 (by simp [Fp, h])
        have hpa : p ≠ a := fun h => hp.2 (by simp [Fp, h])
        have hpc : p ≠ c := fun h => hp.2 (by simp [Fp, h])
        have ht_ne : (T.filter (G.Adj c) \ {b, d}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have h2 : ({b, d} : Finset V).card ≤ 2 := Finset.card_le_two
          have := hT_adj_from c hcPt; omega
        obtain ⟨t, ht⟩ := ht_ne
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        have htT : t ∈ T := ht.1.1; have hct : G.Adj c t := ht.1.2; have htQ : t ∈ Q := hQt (hTQ htT)
        let cyc : Fin 7 → V := ![x, a, b, p, d, c, t]
        have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
          hax.symm (hPneQ x hxP b hbQ) hpx.symm (hPneQ x hxP d hdQ) hcx.symm (hPneQ x hxP t htQ)
          (hPneQ a haP b hbQ) hpa.symm (hPneQ a haP d hdQ) hac (hPneQ a haP t htQ)
          (hPneQ p hpP b hbQ).symm hbd (hPneQ c hcP b hbQ).symm (Ne.symm ht.2.1)
          (hPneQ p hpP d hdQ) hpc (hPneQ p hpP t htQ)
          (hPneQ c hcP d hdQ).symm (Ne.symm ht.2.2)
          (hPneQ c hcP t htQ)
          (hS_adj a haS) hab hbp hdp.symm hcd.symm hct (hT_adj t htT).symm
        exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
          hℓ7 hℓodd (by omega) (by omega) hcyc
          (i₁ := 1) (i₂ := 4) (k := 2)
          (by simp [cyc, cycleEdge, finNext])
          (by simp [cyc, cycleEdge, finNext, Sym2.eq_swap])
          (by decide) (by decide) (Or.inr ⟨hb, hpPt⟩)
      · exact hopp a c hax haPt hcx hcPt b d hb hd hac hbd hab hcd haS hdT
      · exact (hopp c a hcx hcPt hax haPt d b hd hb (Ne.symm hac) (Ne.symm hbd) hcd hab hcS hbT).symm
      · -- Both marks in `Q`: `b ∈ T, d ∈ T` (`x, b, a, q, c, d, s, x`)
        let Fq : Finset V := {b, d}
        have hFq : Fq.card ≤ 2 := Finset.card_le_two
        have hda := hP a haPt; have hdc := hP c hcPt
        obtain ⟨q, hq, haq, hcq⟩ := exists_common_neighbor_dec G Q_typ Fq a c (by omega)
        rw [Finset.mem_sdiff] at hq
        have hqQt : q ∈ Q_typ := hq.1; have hqQ : q ∈ Q := hQt hqQt
        have hqb : q ≠ b := fun h => hq.2 (by simp [Fq, h])
        have hqd : q ≠ d := fun h => hq.2 (by simp [Fq, h])
        have hs_ne : (S.filter (G.Adj d) \ {a, c}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have h2 : ({a, c} : Finset V).card ≤ 2 := Finset.card_le_two
          have := hS_adj_from d hd; omega
        obtain ⟨s, hs⟩ := hs_ne
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        have hsS : s ∈ S := hs.1.1; have hds : G.Adj d s := hs.1.2
        have hs_er := Finset.mem_erase.mp (hSP hsS)
        have hsx : s ≠ x := hs_er.1; have hsP : s ∈ P := hPt hs_er.2
        let cyc : Fin 7 → V := ![x, b, a, q, c, d, s]
        have hcyc : IsSimpleCycle G 7 cyc := isSimpleCycle_seven
          (hPneQ x hxP b hbQ) hax.symm (hPneQ x hxP q hqQ) hcx.symm (hPneQ x hxP d hdQ) hsx.symm
          (hPneQ a haP b hbQ).symm hqb.symm (hPneQ c hcP b hbQ).symm hbd (hPneQ s hsP b hbQ).symm
          (hPneQ a haP q hqQ) hac (hPneQ a haP d hdQ) (Ne.symm hs.2.1)
          (hPneQ c hcP q hqQ).symm hqd (hPneQ s hsP q hqQ).symm
          (hPneQ c hcP d hdQ) (Ne.symm hs.2.2)
          (hPneQ s hsP d hdQ).symm
          (hT_adj b hbT) hab.symm haq hcq.symm hcd hds (hS_adj s hsS).symm
        exact compatible_odd_of_seven_cycle_with_typ_edge G P_typ Q_typ M hPtQt hP hQ
          hℓ7 hℓodd (by omega) (by omega) hcyc
          (i₁ := 1) (i₂ := 4) (k := 2)
          (by simp [cyc, cycleEdge, finNext, Sym2.eq_swap])
          (by simp [cyc, cycleEdge, finNext])
          (by decide) (by decide) (Or.inl ⟨haPt, hqQt⟩)


end NearlyBipartite

end RainbowSevenCycle
