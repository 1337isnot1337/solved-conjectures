import Conjectures.CodegreeRigidity.Cone
import Conjectures.CodegreeRigidity.Large
import Mathlib.Logic.Equiv.Fintype

/-!
# Dense graphs are rigid

If every vertex of a graph on `m ≥ 2 d + 3 t` vertices has at most `t` non-neighbours, then the
graph is `d`-rigid.  This replaces the theorem of Jordán, Liu and Villányi (minimum degree at least
`m / 2 + d - 1`) in the proof of Theorem 2.  The proof is a simplified form of their argument: it
compares the rank of the cone of a vertex-deleted closed graph with its own rank.
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Bridges -/

@[simp] theorem rk_empty (p : Cfg d V) : rk p (∅ : Set (Sym2 V)) = 0 := by
  rw [rk, rs, Set.image_empty, span_empty, finrank_bot]

theorem star_empty (v : V) : star v ∅ = ∅ := by simp [star]

theorem rk_union_le (p : Cfg d V) (E : Set (Sym2 V)) (Q : Finset (Sym2 V)) :
    rk p (E ∪ Q) ≤ rk p E + Q.card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert e Q he ih =>
    have h1 : E ∪ ((insert e Q : Finset (Sym2 V)) : Set (Sym2 V)) = (E ∪ Q) ∪ {e} := by
      ext x; simp [or_comm]
    rw [h1, Finset.card_insert_of_notMem he]
    by_cases h : row p e ∈ rs p (E ∪ Q)
    · rw [rk_insert_of_mem h]; omega
    · rw [rk_insert_of_notMem h]; omega

theorem rk_bridges (p : Cfg d V) (E : Set (Sym2 V)) (Q : Finset (Sym2 V))
    (h : ∀ e ∈ Q, row p e ∉ rs p (E ∪ (Q.erase e : Finset (Sym2 V)))) :
    rk p (E ∪ Q) = rk p E + Q.card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert e Q he ih =>
    have h1 : E ∪ ((insert e Q : Finset (Sym2 V)) : Set (Sym2 V)) = (E ∪ Q) ∪ {e} := by
      ext x; simp [or_comm]
    have h2 := h e (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert he] at h2
    rw [h1, Finset.card_insert_of_notMem he, rk_insert_of_notMem h2, ih, add_assoc]
    intro f hf hm
    refine h f (Finset.mem_insert_of_mem hf) (rs_mono p ?_ hm)
    exact Set.union_subset_union_right _ (by
      exact_mod_cast Finset.erase_subset_erase f (Finset.subset_insert _ _))

/-- The star as a finite set. -/
def fstar (v : V) (N : Finset V) : Finset (Sym2 V) := N.image fun u => s(v, u)

theorem coe_fstar (v : V) (N : Finset V) : (fstar v N : Set (Sym2 V)) = star v N := by
  simp [fstar, star]

theorem mk_injective (v : V) : Function.Injective fun u : V => s(v, u) :=
  fun _ _ h => Sym2.congr_right.1 h

theorem card_fstar (v : V) (N : Finset V) : (fstar v N).card = N.card :=
  Finset.card_image_of_injective _ (mk_injective v)

theorem fstar_erase (v u : V) (N : Finset V) :
    (fstar v N).erase s(v, u) = fstar v (N.erase u) :=
  (Finset.image_erase (mk_injective v) N u).symm

theorem rk_star_bridges (p : Cfg d V) (E : Set (Sym2 V)) (v : V) (N : Finset V)
    (h : ∀ u ∈ N, row p s(v, u) ∉ rs p (E ∪ star v (N.erase u))) :
    rk p (E ∪ star v N) = rk p E + N.card := by
  rw [← coe_fstar, ← card_fstar v N]
  apply rk_bridges
  intro e he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
  rw [fstar_erase, coe_fstar]
  exact h u hu

theorem bridge_of_rk {p : Cfg d V} {E : Set (Sym2 V)} {v : V} {N : Finset V}
    (h : rk p (E ∪ star v N) = rk p E + N.card) {u : V} (hu : u ∈ N) :
    row p s(v, u) ∉ rs p (E ∪ star v (N.erase u)) := by
  intro hm
  have h1 : E ∪ star v N ⊆ (E ∪ star v (N.erase u)) ∪ {s(v, u)} := by
    rintro e (he | ⟨w, hw, rfl⟩)
    · exact Or.inl (Or.inl he)
    · by_cases hwu : w = u
      · rw [hwu]; exact Or.inr rfl
      · exact Or.inl (Or.inr (mem_star (Finset.mem_erase.2 ⟨hwu, by exact_mod_cast hw⟩)))
  have h2 := rk_mono p h1
  rw [rk_insert_of_mem hm, h] at h2
  have h3 := rk_star_le p v E (N.erase u)
  rw [Finset.card_erase_of_mem hu] at h3
  have := Finset.card_pos.2 ⟨u, hu⟩
  omega

/-- A star contains a subset of its edges that are bridges and have the same span. -/
theorem exists_basis_star (p : Cfg d V) (E : Set (Sym2 V)) (v : V) (T : Finset V) :
    ∃ U ⊆ T, rk p (E ∪ star v U) = rk p E + U.card ∧ rk p (E ∪ star v T) = rk p E + U.card := by
  classical
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image
    (T.powerset.filter fun U => rk p (E ∪ star v U) = rk p E + U.card) Finset.card
    ⟨∅, by simp [star_empty]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hU
  refine ⟨U, hU.1, hU.2, ?_⟩
  rw [← hU.2]
  refine le_antisymm (Submodule.finrank_mono ?_)
    (rk_mono p (Set.union_subset_union_right _ (star_mono v hU.1)))
  rw [rs_le]
  rintro e (he | ⟨u, hu, rfl⟩)
  · exact row_mem (Or.inl he)
  · by_contra hn
    have huU : u ∉ U := fun h => hn (row_mem (Or.inr (mem_star h)))
    have h1 : E ∪ star v (insert u U) = (E ∪ star v U) ∪ {s(v, u)} := by
      ext x; simp [star, Set.image_insert_eq, or_left_comm]
    have h2 := hmax (insert u U) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset (by exact_mod_cast hu) hU.1), by
        rw [h1, rk_insert_of_notMem hn, hU.2, Finset.card_insert_of_notMem huU, add_assoc]⟩)
    rw [Finset.card_insert_of_notMem huU] at h2
    omega

/-! ## Relabelling -/

theorem row_comp (p : Cfg d V) (σ : Equiv.Perm V) (e : Sym2 V) (x : V × Fin d) :
    row (p ∘ σ) e x = row p (e.map σ) (σ x.1, x.2) := by
  induction e using Sym2.ind with
  | _ a b => simp [rowFun, σ.injective.eq_iff]

theorem isGen_comp {p : Cfg d V} (hp : IsGen p) (σ : Equiv.Perm V) : IsGen (p ∘ σ) :=
  AlgebraicIndependent.comp hp (fun x : V × Fin d => (σ x.1, x.2)) (fun a b h => by
    simp only [Prod.mk.injEq, σ.injective.eq_iff] at h
    exact Prod.ext h.1 h.2)

theorem Loose.of_map {E : Set (Sym2 V)} {e : Sym2 V} (σ : Equiv.Perm V)
    (h : Loose d (Sym2.map σ '' E) (e.map σ)) : Loose d E e := by
  obtain ⟨p, hp⟩ := exists_isGen d V
  rw [loose_iff (isGen_comp hp σ)]
  intro hm
  apply h p hp
  let L : (V × Fin d → ℝ) →ₗ[ℝ] (V × Fin d → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun x : V × Fin d => (σ.symm x.1, x.2))
  have hL : ∀ f : Sym2 V, L (row (p ∘ σ) f) = row p (f.map σ) := by
    intro f
    ext x
    simp [L, LinearMap.funLeft_apply, row_comp]
  rw [← hL]
  have : rs (p ∘ σ) E ≤ (rs p (Sym2.map σ '' E)).comap L := by
    rw [rs_le]
    intro f hf
    rw [Submodule.mem_comap, hL]
    exact row_mem ⟨f, hf, rfl⟩
  exact this hm

/-! ## Sets of edges that are independent in a lower dimension -/

theorem indep_mono {p : Cfg d V} {C D : Finset (Sym2 V)} (hCD : C ⊆ D)
    (hD : rk p (D : Set (Sym2 V)) = D.card) : rk p (C : Set (Sym2 V)) = C.card := by
  have h1 := rk_union_le p (C : Set (Sym2 V)) (D \ C)
  have h2 : (C : Set (Sym2 V)) ∪ ((D \ C : Finset (Sym2 V)) : Set (Sym2 V)) = D := by
    rw [← Finset.coe_union, Finset.union_sdiff_of_subset hCD]
  rw [h2, hD, Finset.card_sdiff_of_subset hCD] at h1
  have h3 := rk_union_le p (∅ : Set (Sym2 V)) C
  rw [Set.empty_union, rk_empty] at h3
  have := Finset.card_le_card hCD
  omega

/-- If the edges from `v` to `U` are bridges over `C`, then `C` is independent, in dimension
`d + 1` and also in dimension `d`. -/
theorem indep_of_bridges {P : Cfg (d + 1) V} (hP : IsGen P) {p : Cfg d V} (hp : IsGen p)
    {v : V} {U : Finset V} (hv : v ∉ U) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, ¬ e.IsDiag)
    (hCU : (C : Set (Sym2 V)) ⊆ clq U)
    (h : ∀ u ∈ U, row P s(v, u) ∉ rs P ((C : Set (Sym2 V)) ∪ star v (U.erase u))) :
    rk P (C : Set (Sym2 V)) = C.card ∧ rk p (C : Set (Sym2 V)) = C.card := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    have key : rk P (C : Set (Sym2 V)) = C.card → rk p (C : Set (Sym2 V)) = C.card := by
      intro h1
      have h2 := rk_star_bridges P (C : Set (Sym2 V)) v U h
      rw [rk_cone hP hp hv hCU, h1] at h2
      omega
    have h1 : rk P (C : Set (Sym2 V)) = C.card := by
      rcases C.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · simp
      · induction e using Sym2.ind with
        | _ a b =>
          have haU : a ∈ U := (mem_clq.1 (hCU he)).1
          set C' := C.filter fun f => a ∉ f with hC'
          have hsub : C' ⊆ C := Finset.filter_subset _ _
          have hlt : C'.card < C.card := Finset.card_lt_card
            (Finset.filter_ssubset.2 ⟨_, he, by simp⟩)
          have h2 := (ih C'.card (hn ▸ hlt) C' (fun f hf => hC f (hsub hf))
            (fun f hf => hCU (hsub hf)) (fun u hu hm => h u hu
              (rs_mono P (Set.union_subset_union_left _ (by exact_mod_cast hsub)) hm)) rfl).2
          have h3 : (C' : Set (Sym2 V)) ⊆ clq (U.erase a) := by
            intro f hf x hx
            have hf' := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
            exact Finset.mem_erase.2 ⟨fun e => hf'.2 (e ▸ hx), hCU hf'.1 x hx⟩
          have h4 := rk_cone hP hp (Finset.notMem_erase a U) h3
          rw [h2, ← coe_fstar, ← Finset.coe_union] at h4
          have h5 : (C' ∪ fstar a (U.erase a)).card = C'.card + (U.erase a).card := by
            rw [Finset.card_union_of_disjoint, card_fstar]
            rw [Finset.disjoint_left]
            intro f hf hf'
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hf'
            exact (Finset.mem_filter.1 hf).2 (by simp)
          refine indep_mono ?_ (h4.trans h5.symm)
          intro f hf
          rw [Finset.mem_union]
          by_cases haf : a ∈ f
          · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 haf
            refine Or.inr (Finset.mem_image.2 ⟨u, Finset.mem_erase.2 ⟨?_, ?_⟩, rfl⟩)
            · have := hC _ hf
              simpa [eq_comm] using this
            · exact (mem_clq.1 (hCU hf)).2
          · exact Or.inl (Finset.mem_filter.2 ⟨hf, haf⟩)
    exact ⟨hn ▸ h1, hn ▸ key h1⟩

/-! ## The upper bound -/

/-- The number of bridges at a new vertex `v` over the graph without `v`. -/
theorem cone_upper {P : Cfg (d + 1) V} (hP : IsGen P) (G : SimpleGraph V) (v : V)
    {t : ℕ} (ht : ∀ u, Fintype.card V ≤ (nbh G u).card + 1 + t) {U : Finset V}
    (hU : U ⊆ Finset.univ.erase v) (hUd : d ≤ U.card) (hV : d + 1 ≤ Fintype.card V)
    (hb : rk P (ind G (Finset.univ.erase v) ∪ star v U) =
      rk P (ind G (Finset.univ.erase v)) + U.card) :
    U.card * Fintype.card V + (d + 1) * (d + 1) ≤
      (d + 1) * Fintype.card V + U.card * (t + (d + 1)) := by
  classical
  obtain ⟨p, hp⟩ := exists_isGen d V
  set T := Finset.univ.erase v with hT
  have hvU : v ∉ U := fun h => Finset.notMem_erase v _ (hU h)
  have hbr := fun u hu => bridge_of_rk hb (u := u) hu
  -- edges inside `U`
  set B : Finset (Sym2 V) := Finset.univ.filter fun e => e ∈ ind G U with hBdef
  have hBc : (B : Set (Sym2 V)) = ind G U := by ext e; simp [hBdef]
  have hBT : ind G U ⊆ ind G T := Set.inter_subset_inter_right _ (clq_mono hU)
  obtain ⟨hB1, hB2⟩ := indep_of_bridges hP hp hvU B
    (fun e he => by
      have : e ∈ ind G U := by rw [← hBc]; exact he
      exact G.not_isDiag_of_mem_edgeSet this.1)
    (by rw [hBc]; exact Set.inter_subset_right)
    (fun u hu hm => hbr u hu (rs_mono P (Set.union_subset_union_left _ (hBc ▸ hBT)) hm))
  have hB3 : B.card ≤ R d U.card := by
    rw [← hB2]; exact rk_le_R p (by rw [hBc]; exact Set.inter_subset_right)
  -- edges between `U` and the other vertices
  set Z := T \ U with hZ
  set S : Finset (V × V) := (Z ×ˢ U).filter fun x => G.Adj x.1 x.2 with hS
  set Q : Finset (Sym2 V) := S.image fun x => s(x.1, x.2) with hQ
  have hQc : Q.card = S.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' he
    simp only [hS, Finset.coe_filter, Finset.mem_product, hZ, Finset.mem_sdiff,
      Set.mem_ofPred_eq] at hab hab'
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have h1 : a = b' := h1
      exact absurd (by rw [h1]; exact hab'.1.2) hab.1.1.2
  have hQT : (Q : Set (Sym2 V)) ⊆ ind G T := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    simp only [hS, Finset.mem_filter, Finset.mem_product, hZ, Finset.mem_sdiff] at hab
    exact ⟨hab.2, mem_clq.2 ⟨hab.1.1.1, hU hab.1.2⟩⟩
  have hBQ : rk P ((B : Set (Sym2 V)) ∪ Q) = B.card + Q.card := by
    rw [rk_bridges P _ Q, hB1]
    intro e he
    obtain ⟨⟨z, u⟩, hzu, rfl⟩ := Finset.mem_image.1 he
    simp only [hS, Finset.mem_filter, Finset.mem_product, hZ, Finset.mem_sdiff] at hzu
    obtain ⟨⟨⟨hzT, hzU⟩, huU⟩, hadj⟩ := hzu
    have hzv : z ≠ v := (Finset.mem_erase.1 hzT).1
    have huv : u ≠ v := fun h => hvU (h ▸ huU)
    have huz : u ≠ z := fun h => hzU (h ▸ huU)
    refine Loose.of_map (Equiv.swap z v) ?_ P hP
    have hmap : Sym2.map (Equiv.swap z v) s(z, u) = s(v, u) := by
      simp [Equiv.swap_apply_of_ne_of_ne huz huv]
    simp only [] at *
    rw [hmap, loose_iff hP]
    refine fun hm => hbr u huU (rs_mono P ?_ hm)
    have hfix : ∀ w ∈ U, Equiv.swap z v w = w := fun w hw =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hzU (h ▸ hw)) (fun h => hvU (h ▸ hw))
    rintro _ ⟨e, he | he, rfl⟩
    · rw [hBc] at he
      induction e using Sym2.ind with
      | _ a b =>
        have h := mem_clq.1 he.2
        rw [Sym2.map_mk, hfix a h.1, hfix b h.2]
        exact Or.inl (hBT he)
    · have he' := Finset.mem_erase.1 (Finset.mem_coe.1 he)
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he'.2
      have h2 : s(a, b) ∈ ind G T := hQT (Finset.mem_coe.2 he'.2)
      simp only [hS, Finset.mem_filter, Finset.mem_product, hZ, Finset.mem_sdiff] at hab
      rw [Sym2.map_mk, hfix b hab.1.2]
      by_cases haz : a = z
      · subst haz
        rw [Equiv.swap_apply_left]
        exact Or.inr (mem_star (Finset.mem_erase.2 ⟨fun h => he'.1 (by rw [h]), hab.1.2⟩))
      · rw [Equiv.swap_apply_of_ne_of_ne haz (Finset.mem_erase.1 hab.1.1.1).1]
        exact Or.inl h2
  -- the degrees
  have hdeg : ∀ u ∈ U, Fintype.card V ≤ (U ∩ nbh G u).card + (Z ∩ nbh G u).card + 2 + t := by
    intro u _
    have h1 := ht u
    have h2 : nbh G u ⊆ insert v ((U ∩ nbh G u) ∪ (Z ∩ nbh G u)) := by
      intro w hw
      by_cases hwv : w = v
      · simp [hwv]
      · by_cases hwU : w ∈ U
        · simp [hwU, mem_nbh.1 hw]
        · simp [hZ, hT, hwU, hwv, mem_nbh.1 hw]
    have h3 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
    have h4 := Finset.card_union_le (U ∩ nbh G u) (Z ∩ nbh G u)
    omega
  have hsumZ : ∑ u ∈ U, (Z ∩ nbh G u).card = S.card := by
    have : S = (Z ×ˢ U).filter fun x => G.Adj x.1 x.2 := rfl
    rw [this, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext w
    simp [SimpleGraph.adj_comm]
  have hsumU : ∑ u ∈ U, (U ∩ nbh G u).card ≤ 2 * B.card := by
    have h1 : ∑ u ∈ U, (U ∩ nbh G u).card =
        ((U ×ˢ U).filter fun x => G.Adj x.1 x.2).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp
    rw [h1]
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun x : V × V => s(x.1, x.2)) ?_ 2 ?_
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hab.2, mem_clq.2 hab.1⟩
    · intro e _
      induction e using Sym2.ind with
      | _ a b =>
        refine (Finset.card_le_card (t := {(a, b), (b, a)}) ?_).trans Finset.card_le_two
        rintro ⟨x, y⟩ hxy
        simpa using (Finset.mem_filter.1 hxy).2
  have hsum := Finset.sum_le_sum hdeg
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at hsum
  rw [hsumZ, ← hQc] at hsum
  -- the rank
  have hr1 : B.card + Q.card ≤ rk P (ind G T) := by
    rw [← hBQ]
    exact rk_mono P (Set.union_subset (hBc ▸ hBT) hQT)
  have hr2 : rk P (ind G T) + U.card ≤ R (d + 1) (Fintype.card V) := by
    rw [← hb, ← Finset.card_univ]
    exact rk_le_R P (by rw [clq_univ]; exact Set.subset_univ _)
  have e1 := R_large hV
  have e2 := R_large hUd
  nlinarith

/-- A graph on `m ≥ 2 d + 3 t` vertices in which each vertex has at most `t` non-neighbours is
`d`-rigid. -/
theorem isRigid_of_dense (hd : 1 ≤ d) (G : SimpleGraph V) {t : ℕ}
    (ht : ∀ u, Fintype.card V ≤ (nbh G u).card + 1 + t) (hm : 2 * d + 3 * t ≤ Fintype.card V) :
    IsRigid d G := by
  classical
  obtain ⟨p, hp⟩ := exists_isGen d V
  refine isRigid_of_closure hp ?_
  set H := closure p G with hH
  have hc : Closed p H := closed_closure p G
  have hsub : ∀ u, nbh G u ⊆ nbh H u := fun u w hw => mem_nbh.2 (le_closure p G (mem_nbh.1 hw))
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, hab, hn⟩ := hcon
  -- the vertex with the most non-neighbours
  let X : V → Finset V := fun u => Finset.univ \ insert u (nbh H u)
  have hX : ∀ u, (X u).card + ((nbh H u).card + 1) = Fintype.card V := by
    intro u
    rw [← Finset.card_insert_of_notMem (notMem_nbh H u), Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ _), Finset.card_univ]
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun u => (X u).card) ⟨a, Finset.mem_univ a⟩
  have hs1 : 1 ≤ (X v).card := by
    refine le_trans ?_ (hv a (Finset.mem_univ a))
    exact Finset.card_pos.2 ⟨b, by simp [X, hab.symm, hn]⟩
  obtain ⟨s, hs⟩ : ∃ s, (X v).card = s + 1 := ⟨(X v).card - 1, by omega⟩
  have hst : s + 1 ≤ t := by
    have h1 := ht v
    have h2 := hX v
    have h3 := Finset.card_le_card (hsub v)
    omega
  have hH' : ∀ u, Fintype.card V ≤ (nbh H u).card + 1 + (s + 1) := by
    intro u
    have h1 := hX u
    have h2 := hv u (Finset.mem_univ u)
    omega
  -- pass to dimension `D = d + s`
  obtain ⟨e, he⟩ : ∃ e, d + s = e + 1 := ⟨d + s - 1, by omega⟩
  obtain ⟨P, hP⟩ := exists_isGen (e + 1) V
  set T := Finset.univ.erase v with hT
  have hXT : X v ⊆ T := by
    intro w hw
    simp only [X, Finset.mem_sdiff, Finset.mem_insert, not_or] at hw
    exact Finset.mem_erase.2 ⟨hw.2.1, Finset.mem_univ _⟩
  have hE : H.edgeSet = ind H T ∪ star v (T ∩ nbh H v) := by
    rw [hT, ← ind_insert H (Finset.notMem_erase v _), Finset.insert_erase (Finset.mem_univ v),
      ind_univ]
  have hNT : T ∩ nbh H v = nbh H v := by
    refine Finset.inter_eq_right.2 fun w hw => ?_
    exact Finset.mem_erase.2 ⟨(mem_nbh.1 hw).ne.symm, Finset.mem_univ _⟩
  -- the edges from `v` to its non-neighbours are bridges in dimension `d + s`
  have hbr : rk P (H.edgeSet ∪ star v (X v)) = rk P H.edgeSet + (X v).card := by
    apply rk_star_bridges
    intro x hx
    have hx' : v ≠ x ∧ ¬ H.Adj v x := by
      simp only [X, Finset.mem_sdiff, Finset.mem_insert, not_or, mem_nbh] at hx
      exact ⟨fun h => hx.2.1 h.symm, hx.2.2⟩
    have h1 : Loose d H.edgeSet s(v, x) :=
      (loose_iff hp).2 fun hm => hx'.2 (hc v x hx'.1 hm)
    have h2 := h1.add_stars (fun e he => H.not_isDiag_of_mem_edgeSet he) ((X v).erase x)
      (fun h => (Finset.mem_erase.1 (hXT (Finset.mem_of_mem_erase h))).1 rfl)
      (Finset.notMem_erase _ _)
    rw [Finset.card_erase_of_mem hx, hs, Nat.add_sub_cancel, he] at h2
    refine (h2.mono ?_) P hP
    refine Set.union_subset_union_right _ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (X v).erase x := by exact_mod_cast hy
    exact ⟨y, hy', v, fun h => (Finset.mem_erase.1 (hXT (Finset.mem_of_mem_erase hy'))).1 h.symm,
      Sym2.eq_swap⟩
  have hlow : rk P (ind H T) + (e + 1) ≤ rk P H.edgeSet := by
    have h1 := rk_star_min hP (avoids_ind H (Finset.notMem_erase v Finset.univ)) (notMem_nbh H v)
    have h2 := hX v
    rw [min_eq_right (by omega)] at h1
    rwa [hE, hNT]
  have hcone : rk P (H.edgeSet ∪ star v (X v)) ≤ rk P (ind H T ∪ star v T) := by
    apply rk_mono
    rw [hE]
    rintro f ((hf | hf) | hf)
    · exact Or.inl hf
    · exact Or.inr (star_mono v Finset.inter_subset_left hf)
    · exact Or.inr (star_mono v hXT hf)
  obtain ⟨U, hUT, hU1, hU2⟩ := exists_basis_star P (ind H T) v T
  rw [hU2, hbr] at hcone
  have hUc : e + 1 + (s + 1) ≤ U.card := by omega
  have hup := cone_upper hP H v hH' hUT (by omega) (by omega) hU1
  obtain ⟨k, hk⟩ : ∃ k, U.card = e + 1 + (s + 1) + k := ⟨U.card - (e + 1 + (s + 1)), by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card V = 2 * d + 3 * (s + 1) + r :=
    ⟨Fintype.card V - (2 * d + 3 * (s + 1)), by omega⟩
  rw [hk, hr] at hup
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have he' : e = d' + s := by omega
  subst he'
  nlinarith

end CodegreeRigidity
