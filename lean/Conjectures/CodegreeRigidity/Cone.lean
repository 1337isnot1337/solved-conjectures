import Conjectures.CodegreeRigidity.Extension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-!
# The coning theorem

If a vertex `y` is joined to all vertices of a set `T` that carries the edge set `E`, then the rank
in dimension `d + 1` is the rank of `E` in dimension `d` plus `|T|` (Whiteley).
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The central projection of a configuration from the point of `y`. -/
noncomputable def proj (P : Cfg (d + 1) V) (y : V) : Cfg d V :=
  fun u i => (P u i.succ - P y i.succ) / (P u 0 - P y 0)

/-- The linear map that carries the rows of the projection to the rows of the cone, up to the rows
at `y`. -/
noncomputable def lift (l : V → ℝ) (y : V) (T : Finset V) :
    (V × Fin d → ℝ) →ₗ[ℝ] (V × Fin (d + 1) → ℝ) where
  toFun w := fun x => Fin.cases 0 (fun i => if x.1 = y then - ∑ u ∈ T, w (u, i) / l u else
    if x.1 ∈ T then w (x.1, i) / l x.1 else 0) x.2
  map_add' a b := by
    ext ⟨v, k⟩
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp only [Fin.cases_succ, Pi.add_apply]
      split_ifs
      · simp only [add_div, Finset.sum_add_distrib]; ring
      · ring
      · ring
  map_smul' c a := by
    ext ⟨v, k⟩
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs
      · simp only [mul_div_assoc, ← Finset.mul_sum]; ring
      · ring
      · ring

theorem lift_zero (l : V → ℝ) (y : V) (T : Finset V) (w : V × Fin d → ℝ) (v : V) :
    lift l y T w (v, 0) = 0 := rfl

theorem lift_succ (l : V → ℝ) (y : V) (T : Finset V) (w : V × Fin d → ℝ) (v : V) (i : Fin d) :
    lift l y T w (v, i.succ) = if v = y then - ∑ u ∈ T, w (u, i) / l u else
      if v ∈ T then w (v, i) / l v else 0 := rfl

theorem row_cone (P : Cfg (d + 1) V) {y : V} {T : Finset V} (hy : y ∉ T)
    (hl : ∀ u ∈ T, P u 0 - P y 0 ≠ 0) {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    rowFun P u v = ((P u 0 - P y 0) * (P v 0 - P y 0)) •
        lift (fun u => P u 0 - P y 0) y T (rowFun (proj P y) u v) +
      (((P u 0 - P y 0) - (P v 0 - P y 0)) / (P u 0 - P y 0)) • rowFun P y u +
      (((P v 0 - P y 0) - (P u 0 - P y 0)) / (P v 0 - P y 0)) • rowFun P y v := by
  have hlu := hl u hu
  have hlv := hl v hv
  have huy : u ≠ y := fun h => hy (h ▸ hu)
  have hvy : v ≠ y := fun h => hy (h ▸ hv)
  have hsum : ∀ i : Fin d, ∑ w ∈ T, rowFun (proj P y) u v (w, i) / (P w 0 - P y 0) =
      (proj P y u i - proj P y v i) * (1 / (P u 0 - P y 0) - 1 / (P v 0 - P y 0)) := by
    intro i
    have : ∀ w ∈ T, rowFun (proj P y) u v (w, i) / (P w 0 - P y 0) =
        (if w = u then (proj P y u i - proj P y v i) / (P w 0 - P y 0) else 0) -
        (if w = v then (proj P y u i - proj P y v i) / (P w 0 - P y 0) else 0) := by
      intro w _
      simp only [rowFun]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq' T u,
      Finset.sum_ite_eq' T v, ite_eq_left hu, ite_eq_left hv]
    ring
  ext ⟨w, k⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hwy : w = y
  · subst hwy
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [lift_zero]
      simp only [rowFun, huy.symm, hvy.symm, ite_true, ite_false]
      field_simp
      ring
    · rw [lift_succ, ite_eq_left rfl, hsum]
      simp only [rowFun, huy.symm, hvy.symm, ite_true, ite_false, proj]
      field_simp
      ring
  · by_cases hwT : w ∈ T
    · by_cases hwu : w = u
      · subst hwu
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [lift_zero]
          simp only [rowFun, huv, hwy, ite_true, ite_false]
          field_simp
          ring
        · rw [lift_succ, ite_eq_right hwy, ite_eq_left hwT]
          simp only [rowFun, huv, hwy, ite_true, ite_false, proj]
          field_simp
          ring
      · by_cases hwv : w = v
        · subst hwv
          refine Fin.cases ?_ (fun i => ?_) k
          · rw [lift_zero]
            simp only [rowFun, hwu, hwy, ite_true, ite_false]
            field_simp
            ring
          · rw [lift_succ, ite_eq_right hwy, ite_eq_left hwT]
            simp only [rowFun, hwu, hwy, ite_true, ite_false, proj]
            field_simp
            ring
        · refine Fin.cases ?_ (fun i => ?_) k
          · rw [lift_zero]; simp [rowFun, hwu, hwv, hwy]
          · rw [lift_succ, ite_eq_right hwy, ite_eq_left hwT]; simp [rowFun, hwu, hwv, hwy]
    · have hwu : w ≠ u := fun h => hwT (h ▸ hu)
      have hwv : w ≠ v := fun h => hwT (h ▸ hv)
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [lift_zero]; simp [rowFun, hwu, hwv, hwy]
      · rw [lift_succ, ite_eq_right hwy, ite_eq_right hwT]; simp [rowFun, hwu, hwv, hwy]

/-- The rank of a cone at any configuration whose first coordinates separate `y` from `T`. -/
theorem rk_cone_proj (P : Cfg (d + 1) V) {y : V} {T : Finset V} (hy : y ∉ T)
    (hl : ∀ u ∈ T, P u 0 - P y 0 ≠ 0) {E : Set (Sym2 V)} (hE : E ⊆ clq T) :
    rk P (E ∪ star y T) = rk (proj P y) E + T.card := by
  set l : V → ℝ := fun u => P u 0 - P y 0 with hldef
  set ψ := lift (d := d) l y T with hψ
  have hstar : ∀ u ∈ T, rowFun P y u ∈ rs P (star y T) := fun u hu => row_mem (mem_star hu)
  have hrow : ∀ e ∈ E, ∃ c : ℝ, c ≠ 0 ∧
      row P e - c • ψ (row (proj P y) e) ∈ rs P (star y T) := by
    intro e he
    have h := hE he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_clq] at h
      by_cases huv : u = v
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [huv, row_mk, row_mk, rowFun_self, rowFun_self, map_zero, smul_zero, sub_zero]
        exact zero_mem _
      · refine ⟨_, mul_ne_zero (hl u h.1) (hl v h.2), ?_⟩
        rw [row_mk, row_mk, row_cone P hy hl h.1 h.2 huv, add_assoc, add_sub_cancel_left]
        exact add_mem (smul_mem _ _ (hstar u h.1)) (smul_mem _ _ (hstar v h.2))
  have hspan : rs P (E ∪ star y T) = (rs (proj P y) E).map ψ ⊔ rs P (star y T) := by
    apply le_antisymm
    · rw [rs_le]
      rintro e (he | he)
      · obtain ⟨c, -, hc⟩ := hrow e he
        have : row P e = c • ψ (row (proj P y) e) + (row P e - c • ψ (row (proj P y) e)) := by abel
        rw [this]
        exact add_mem (mem_sup_left (smul_mem _ _ (mem_map_of_mem (row_mem he)))) (mem_sup_right hc)
      · exact mem_sup_right (row_mem he)
    · refine sup_le ?_ (rs_mono P Set.subset_union_right)
      rw [map_le_iff_le_comap, rs_le]
      intro e he
      obtain ⟨c, hc0, hc⟩ := hrow e he
      rw [mem_comap]
      have : ψ (row (proj P y) e) =
          c⁻¹ • (row P e - (row P e - c • ψ (row (proj P y) e))) := by
        rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this]
      exact smul_mem _ _ (sub_mem (row_mem (Or.inl he)) (rs_mono P Set.subset_union_right hc))
  -- the first coordinates at the vertices of `T`
  let π : (V × Fin (d + 1) → ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun w u => w (u.1, 0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker : (rs (proj P y) E).map ψ ≤ LinearMap.ker π := by
    rw [map_le_iff_le_comap]
    intro w _
    rfl
  have hind : LinearIndependent ℝ (fun u : T => π (rowFun P y u)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have h1 := congrFun hc u
    rw [Finset.sum_apply, Finset.sum_eq_single u] at h1
    · have hyu : (u : V) ≠ y := fun h => hy (h ▸ u.2)
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, rowFun, hyu,
        ite_true, ite_false, Pi.zero_apply] at h1
      have h2 := hl u u.2
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd (by linarith) h2
    · intro w _ hw
      have hyu : (u : V) ≠ y := fun h => hy (h ▸ u.2)
      have hwu : (u : V) ≠ w := fun h => hw (Subtype.ext h.symm)
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, rowFun, hyu,
        hwu, ite_false, sub_self, zero_mul, mul_zero]
    · simp
  have hinj : finrank ℝ ↥((rs (proj P y) E).map ψ) = rk (proj P y) E := by
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ h0
    have h0 : ψ w = 0 := h0
    ext ⟨u, i⟩
    change w (u, i) = 0
    by_cases hu : u ∈ T
    · have := congrFun h0 (u, i.succ)
      rw [hψ, lift_succ, ite_eq_right (fun e : u = y => hy (e ▸ hu)), ite_eq_left hu, Pi.zero_apply] at this
      exact (div_eq_zero_iff.1 this).resolve_right (hl u hu)
    · exact congrFun (LinearMap.mem_ker.1 (((avoids_clq hu).mono hE).le_ker (proj P y) hw)) i
  rw [rk, hspan, rs_star, finrank_sup_of_proj π _ hker _ hind, hinj, Fintype.card_coe]

theorem gen_ne {p : Cfg d V} (hp : IsGen p) {u v : V} (huv : u ≠ v) (i : Fin d) :
    p u i - p v i ≠ 0 := by
  intro h
  have := hp.injective (a₁ := (u, i)) (a₂ := (v, i)) (sub_eq_zero.1 h)
  exact huv (congrArg Prod.fst this)

/-- **Coning theorem** (Whiteley). -/
theorem rk_cone {P : Cfg (d + 1) V} (hP : IsGen P) {p : Cfg d V} (hp : IsGen p) {y : V}
    {T : Finset V} (hy : y ∉ T) {E : Set (Sym2 V)} (hE : E ⊆ clq T) :
    rk P (E ∪ star y T) = rk p E + T.card := by
  apply le_antisymm
  · rw [rk_cone_proj P hy (fun u hu => gen_ne hP (fun h : u = y => hy (h ▸ hu)) 0) hE]
    exact Nat.add_le_add_right (rk_le_gen hp _ _) _
  · let Q : Cfg (d + 1) V := fun u => if u = y then 0 else Fin.cons 1 (p u)
    have hQ : ∀ u ∈ T, Q u 0 - Q y 0 ≠ 0 := fun u hu => by
      have : u ≠ y := fun h => hy (h ▸ hu)
      simp [Q, this]
    refine le_trans ?_ (rk_le_gen hP Q _)
    rw [rk_cone_proj Q hy hQ hE]
    apply Nat.add_le_add_right
    apply le_of_eq
    unfold rk rs
    have : row p '' E = row (proj Q y) '' E := by
      refine Set.image_congr fun e he => ?_
      have h := hE he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_clq] at h
        have hu : u ≠ y := fun e => hy (e ▸ h.1)
        have hv : v ≠ y := fun e => hy (e ▸ h.2)
        ext x
        simp [rowFun, proj, Q, hu, hv]
    rw [this]

/-! ## Loose pairs and dimension shifts -/

/-- The pair `e` increases the rank of `E` in the generic `d`-dimensional rigidity matroid. -/
def Loose (d : ℕ) (E : Set (Sym2 V)) (e : Sym2 V) : Prop :=
  ∀ p : Cfg d V, IsGen p → row p e ∉ rs p E

theorem rk_insert_of_mem {p : Cfg d V} {E : Set (Sym2 V)} {e : Sym2 V}
    (h : row p e ∈ rs p E) : rk p (E ∪ {e}) = rk p E := by
  refine le_antisymm (Submodule.finrank_mono ?_) (rk_mono p Set.subset_union_left)
  rw [rs_le]
  rintro f (hf | hf)
  · exact row_mem hf
  · rw [Set.mem_singleton_iff.1 hf]; exact h

theorem loose_iff {p : Cfg d V} (hp : IsGen p) {E : Set (Sym2 V)} {e : Sym2 V} :
    Loose d E e ↔ row p e ∉ rs p E := by
  refine ⟨fun h => h p hp, fun h q hq hmem => ?_⟩
  have h1 := rk_insert_of_notMem h
  have h2 := rk_insert_of_mem hmem
  rw [rk_gen_eq hq hp, rk_gen_eq hq hp] at h2
  omega

theorem Loose.mono {E F : Set (Sym2 V)} {e : Sym2 V} (h : Loose d F e) (hEF : E ⊆ F) :
    Loose d E e := fun p hp hm => h p hp (rs_mono p hEF hm)

theorem Loose.cone {E : Set (Sym2 V)} {e : Sym2 V} (h : Loose d E e) {y : V} {T : Finset V}
    (hy : y ∉ T) (hE : E ⊆ clq T) (he : e ∈ clq T) : Loose (d + 1) (E ∪ star y T) e := by
  obtain ⟨P, hP⟩ := exists_isGen (d + 1) V
  obtain ⟨p, hp⟩ := exists_isGen d V
  rw [loose_iff hP]
  intro hm
  have h1 := rk_insert_of_mem hm
  have h2 := rk_insert_of_notMem ((loose_iff hp).1 h)
  have h3 := rk_cone hP hp hy (E := E ∪ {e})
    (Set.union_subset hE (Set.singleton_subset_iff.2 he))
  rw [Set.union_right_comm, h1, h2, rk_cone hP hp hy hE] at h3
  omega

/-- A loose pair stays loose if all edges at `|F|` further vertices are added and the dimension
grows by `|F|`. -/
theorem Loose.add_stars {E : Set (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {v x : V}
    (h : Loose d E s(v, x)) (F : Finset V) (hv : v ∉ F) (hx : x ∉ F) :
    Loose (d + F.card) (E ∪ {e | ∃ y ∈ F, ∃ u, u ≠ y ∧ e = s(y, u)}) s(v, x) := by
  induction F using Finset.induction_on with
  | empty => simpa using h
  | insert y F hyF ih =>
    simp only [Finset.mem_insert, not_or] at hv hx
    have h1 := ih hv.2 hx.2
    rw [Finset.card_insert_of_notMem hyF, ← add_assoc]
    set E' := E ∪ {e | ∃ y ∈ F, ∃ u, u ≠ y ∧ e = s(y, u)} with hE'
    have h2 : Loose (d + F.card) (E' ∩ clq (Finset.univ.erase y)) s(v, x) :=
      h1.mono Set.inter_subset_left
    refine (h2.cone (Finset.notMem_erase y Finset.univ) Set.inter_subset_right
      (by simp [hv.1, hx.1])).mono ?_
    have key : ∀ e ∈ E', ¬ e.IsDiag → e ∈ E' ∩ clq (Finset.univ.erase y) ∪
        star y (Finset.univ.erase y) := by
      intro e he hd
      by_cases hye : y ∈ e
      · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hye
        exact Or.inr (mem_star (by simpa [eq_comm] using hd))
      · exact Or.inl ⟨he, fun z hz => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact fun h => hye (h ▸ hz)⟩
    rintro e (he | ⟨z, hz, u, hu, rfl⟩)
    · exact key e (Or.inl he) (hE e he)
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inr (mem_star (by simpa using hu))
      · exact key _ (Or.inr ⟨z, hz, u, hu, rfl⟩) (by simpa using hu.symm)

end CodegreeRigidity
