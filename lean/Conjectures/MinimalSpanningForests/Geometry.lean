import Conjectures.MinimalSpanningForests.Perc

/-!
# The part of the graph beyond a directed bridge

A vertex `x` stands for the directed bridge from `x` to `x σ`. The vertices of its sheet are
`mv x μ` with `μ` in the modular group, and the directed bridges beyond `x` are `mv x μ` with
`μ ∈ Bd`. The set `RR x` consists of the vertices whose bridge belongs to `G_x`, `Fresh x` is the
union of the bushes of the fresh faces, and `Reg z` is the union of the bushes of the faces at `z`
and beyond `z`.
-/

open Set

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-- The vertex `x μ` of the sheet of `x`. -/
noncomputable def mv (x : Gam B) (μ : Lam) : Gam B := x * SemidirectProduct.inr μ

@[simp] lemma mv_left (x : Gam B) (μ : Lam) : (mv x μ).left = x.left := by
  rw [mv, SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one, mul_one]

@[simp] lemma mv_right (x : Gam B) (μ : Lam) : (mv x μ).right = x.right * μ := rfl

@[simp] lemma mv_one (x : Gam B) : mv x 1 = x := by rw [mv, map_one, mul_one]

@[simp] lemma mv_mv (x : Gam B) (μ ν : Lam) : mv (mv x μ) ν = mv x (μ * ν) := by
  rw [mv, mv, mv, map_mul, mul_assoc]

lemma mul_brg_eq (x : Gam B) : x * brg = mv x sg := rfl

lemma mul_mv (g x : Gam B) (μ : Lam) : g * mv x μ = mv (g * x) μ := (mul_assoc _ _ _).symm

lemma eq_mv {x v : Gam B} (h : v.left = x.left) : v = mv x (x.right⁻¹ * v.right) :=
  SemidirectProduct.ext (by rw [mv_left, h]) (by rw [mv_right, mul_inv_cancel_left])

lemma mv_inj {x : Gam B} {μ ν : Lam} : mv x μ = mv x ν ↔ μ = ν :=
  ⟨fun h ↦ mul_left_cancel (congrArg SemidirectProduct.right h), fun h ↦ by rw [h]⟩

lemma av_zpow (k : ℤ) : (av 1 k 1 : Gam B) = SemidirectProduct.inr (gm ^ k) :=
  SemidirectProduct.ext (map_one _) rfl

lemma mv_zpow (x : Gam B) (k : ℤ) : mv x (gm ^ k) = x * av 1 k 1 := by rw [av_zpow]; rfl

lemma fc_mv_zpow (x : Gam B) (μ : Lam) (k : ℤ) : fc (mv x (μ * gm ^ k)) = fc (mv x μ) := by
  rw [← mv_mv, mv_zpow, fc_mul_av]

lemma fc_mv {x : Gam B} {μ ν : Lam} : fc (mv x μ) = fc (mv x ν) ↔ cu μ = cu ν := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_zpow_of_same (fc_eq.1 h) (by rw [mv_left, mv_left])
    rw [← mv_zpow, mv_mv, mv_inj] at hk
    exact cu_eq.2 ⟨k, hk⟩
  · intro h
    obtain ⟨k, rfl⟩ := cu_eq.1 h
    exact (fc_mv_zpow _ _ _).symm

lemma fc_brg_ne (x : Gam B) : fc x ≠ fc (x * brg) := fun h ↦ by
  have := fc_eq.1 h
  rw [inv_mul_cancel_left] at this
  exact brg_notMem this

lemma lab_mv (x : Gam B) (μ : Lam) : lab x.left (mv x μ) = cu (x.right * μ) :=
  lab_of_left_eq (mv_left x μ)

lemma lab_fc (w : Nor B) {x y : Gam B} (h : fc x = fc y) : lab w x = lab w y := by
  have := lab_mul_mem w x (fc_eq.1 h)
  rw [mul_inv_cancel_left] at this
  exact this.symm

lemma cu_mul_left {x μ ν : Lam} : cu (x * μ) = cu (x * ν) ↔ cu μ = cu ν := by
  rw [cu_eq, cu_eq]
  exact exists_congr fun k ↦ by rw [mul_assoc, mul_right_inj]

/-! ## The two sides -/

/-- The two children of a directed bridge. `true` stands for the one that has the same initial face,
`false` for the one that has the same final face. -/
def cc : Bool → Lam
  | true => c₁
  | false => c₂

/-- The bridge `y` has the endpoints `mv y (uu d)` and `mv y (uu !d)`. -/
def uu : Bool → Lam
  | true => 1
  | false => sg

lemma cc_mul_mem (d : Bool) {ν : Lam} (h : Cl ν) : cc d * ν ∈ Bd := by
  cases d
  · exact c₂_mul_mem h
  · exact c₁_mul_mem h

lemma Cl.of_mem {ν : Lam} (h : ν ∈ Bd) : Cl ν := Or.inr (Or.inr h)

lemma cl_uu (d : Bool) : Cl (uu d) := by
  cases d
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

lemma cc_pow_mul_cl (d : Bool) (n : ℕ) {ν : Lam} (h : Cl ν) : Cl (cc d ^ n * ν) := by
  induction n with
  | zero => rwa [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc]; exact .of_mem (cc_mul_mem d ih)

lemma cc_pow_mul_mem (d : Bool) {n : ℕ} (hn : 0 < n) {ν : Lam} (h : Cl ν) :
    cc d ^ n * ν ∈ Bd := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', mul_assoc]; exact cc_mul_mem d (cc_pow_mul_cl d m h)

lemma cc_ne (d : Bool) {μ ν : Lam} (h : Cl μ) (h' : Cl ν) : cc d * μ ≠ cc (!d) * ν := by
  cases d
  · exact fun e ↦ c₁_ne_c₂ h' h e.symm
  · exact c₁_ne_c₂ h h'

/-- The outer endpoints `x_j` of the bridges at one of the two faces of the directed bridge. -/
lemma cc_pow_uu (d : Bool) (n : ℕ) : cc d ^ n * uu d = uu d * gm ^ (cond d (-(n : ℤ)) n) := by
  cases d
  · change c₂ ^ n * sg = sg * gm ^ (n : ℤ)
    have : c₂ = sg * gm * sg⁻¹ := by rw [sg_inv]; rfl
    rw [this, conj_pow, sg_inv, mul_assoc _ sg sg, sg_mul_sg, mul_one, zpow_natCast]
  · change c₁ ^ n * 1 = 1 * gm ^ (-(n : ℤ))
    rw [mul_one, one_mul, c₁, inv_pow, zpow_neg, zpow_natCast]

lemma cc_not_uu (d : Bool) : ∃ k : ℤ, cc (!d) * uu (!d) = uu (!d) * gm ^ k := by
  have := cc_pow_uu (!d) 1
  rw [pow_one] at this
  exact ⟨_, this⟩

lemma not_fr_outer (d : Bool) (n : ℕ) : ¬ Fr (cc d ^ n * uu d) := by
  rw [cc_pow_uu]
  cases d
  · exact not_fr_sg_zpow _
  · change ¬ Fr (1 * _); rw [one_mul]; exact not_fr_zpow _

/-- Every element of `Bd` is fresh or an outer endpoint. -/
lemma fr_or_outer {μ : Lam} (h : μ ∈ Bd) : Fr μ ∨ ∃ d, ∃ n : ℕ, 0 < n ∧ μ = cc d ^ n * uu d := by
  rcases fr_or h with h | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨true, k.natAbs, by omega, ?_⟩
    rw [cc_pow_uu]
    change _ = 1 * gm ^ (-(k.natAbs : ℤ))
    rw [one_mul, Int.natCast_natAbs, abs_of_neg hk, neg_neg]
  · refine Or.inr ⟨false, k.natAbs, by omega, ?_⟩
    rw [cc_pow_uu]
    change _ = sg * gm ^ (k.natAbs : ℤ)
    rw [Int.natCast_natAbs, abs_of_pos hk]

/-- After a turn all faces are fresh. -/
lemma fr_turn (d : Bool) {n : ℕ} (hn : 0 < n) {ν : Lam} (h : Cl ν) :
    Fr (cc d ^ n * (cc (!d) * ν)) := by
  have hb := Cl.of_mem (cc_mul_mem (!d) h)
  refine (fr_or_outer (cc_pow_mul_mem d hn hb)).resolve_right ?_
  rintro ⟨d', m, hm, e⟩
  by_cases hd : d' = d
  · subst hd
    rcases lt_or_ge m n with hmn | hmn
    · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
      rw [pow_add, mul_assoc, mul_right_inj] at e
      have h2 := cc_pow_mul_mem d' (show 0 < j by omega) hb
      rw [e] at h2
      cases d'
      · exact sg_notMem_Bd h2
      · exact one_notMem_Bd h2
    · obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩
      rw [pow_add, mul_assoc, mul_right_inj] at e
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [pow_zero, one_mul] at e
        have h2 := cc_mul_mem (!d') h
        rw [e] at h2
        cases d'
        · exact sg_notMem_Bd h2
        · exact one_notMem_Bd h2
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ', mul_assoc] at e
        exact cc_ne d' (cc_pow_mul_cl d' i (cl_uu d')) h e.symm
  · have hd' : d' = !d := by cases d <;> cases d' <;> simp_all
    subst hd'
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc] at e
    exact cc_ne d (cc_pow_mul_cl d i hb) (cc_pow_mul_cl _ j (cl_uu _)) e

/-- The inner endpoint of the bridge number `n` lies in the same face as an endpoint of the next
turned bridge. -/
lemma cu_inner (d : Bool) (n : ℕ) :
    cu (cc d ^ n * (cc (!d) * uu (!d))) = cu (cc d ^ n * uu (!d)) := by
  obtain ⟨k, hk⟩ := cc_not_uu d
  rw [hk, ← mul_assoc, cu_mul_zpow]

lemma Fr.congr {μ ν : Lam} (h : cu μ = cu ν) (hμ : Fr μ) : Fr ν := by
  obtain ⟨k, rfl⟩ := cu_eq.1 h
  exact hμ.mul_zpow k

lemma fr_inner (d : Bool) {n : ℕ} (hn : 0 < n) : Fr (cc d ^ n * uu (!d)) :=
  (fr_turn d hn (cl_uu _)).congr (cu_inner d n)

/-- The third corner of the triangle beyond a directed bridge. -/
lemma cu_third (d : Bool) : cu (cc d * uu (!d)) = cu (cc (!d) * uu d) := by
  have key : c₂ * 1 * gm ^ (1 : ℤ) = c₁ * sg := by
    rw [zpow_one, mul_one, ← ta_mul_sg, mul_assoc, ← ta]
    rw [← ta_sq_mul_sg, mul_assoc, sg_mul_sg, mul_one]
  have h : cu (c₂ * 1) = cu (c₁ * sg) := cu_eq.2 ⟨1, key.symm⟩
  cases d
  · exact h
  · exact h.symm

lemma cu_outer (d : Bool) (n : ℕ) : cu (cc d ^ n * uu d) = cu (uu d) := by
  rw [cc_pow_uu, cu_mul_zpow]

lemma cu_inner_ne (d : Bool) {m n : ℕ} (hmn : m < n) {ν : Lam} (h : Cl ν) :
    cu (cc d ^ m * uu (!d)) ≠ cu (cc d ^ n * (cc (!d) * ν)) := by
  intro e
  obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
  rw [pow_add, mul_assoc, cu_mul_left] at e
  have := (fr_turn d (show 0 < j by omega) h).congr e.symm
  cases d
  · have h2 := not_fr_zpow 0; rw [zpow_zero] at h2; exact h2 this
  · have h2 := not_fr_sg_zpow 0; rw [zpow_zero, mul_one] at h2; exact h2 this

lemma cu_inner_inj (d : Bool) {m n : ℕ} (h : cu (cc d ^ m * uu (!d)) = cu (cc d ^ n * uu (!d))) :
    m = n := by
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact (cu_inner_ne d hmn (cl_uu _) (h.trans (cu_inner d n).symm)).elim
  · exact hmn
  · exact (cu_inner_ne d hmn (cl_uu _) (h.symm.trans (cu_inner d m).symm)).elim

/-! ## Regions -/

/-- The vertices whose bridge may be used in `G_x`. -/
def RR (x : Gam B) : Set (Gam B) := {v | v.left = x.left → x.right⁻¹ * v.right ∈ Bd}

/-- The union of the bushes of the fresh faces of `x`. -/
def Fresh (x : Gam B) : Set (Gam B) := {v | ∃ μ, Fr μ ∧ lab x.left v = cu (x.right * μ)}

/-- The union of the bushes of the faces at `z` or beyond `z`. -/
def Reg (z : Gam B) : Set (Gam B) := {v | ∃ ν, Cl ν ∧ lab z.left v = cu (z.right * ν)}

lemma mem_RR_mv {x : Gam B} {μ : Lam} : mv x μ ∈ RR x ↔ μ ∈ Bd := by
  change ((mv x μ).left = _ → _) ↔ _
  rw [mv_left, mv_right, inv_mul_cancel_left]
  exact ⟨fun h ↦ h rfl, fun h _ ↦ h⟩

lemma mem_RR_of_ne {x v : Gam B} (h : v.left ≠ x.left) : v ∈ RR x := fun h' ↦ (h h').elim

/-- The regions of the bridges beyond `x` are smaller. -/
lemma RR_subset {x : Gam B} {μ : Lam} (h : ∀ ν ∈ Bd, μ * ν ∈ Bd) : RR (mv x μ) ⊆ RR x := by
  intro v hv hl
  have := h _ (hv (hl.trans (mv_left _ _).symm))
  rwa [mv_right, mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this

lemma mem_Fresh_mv {x : Gam B} {μ : Lam} : mv x μ ∈ Fresh x ↔ Fr μ := by
  constructor
  · rintro ⟨ν, hν, h⟩
    rw [lab_mv, cu_mul_left] at h
    exact hν.congr h.symm
  · exact fun h ↦ ⟨μ, h, lab_mv _ _⟩

lemma Fresh_congr {x u v : Gam B} (h : fc u = fc v) : u ∈ Fresh x ↔ v ∈ Fresh x := by
  change (∃ μ, Fr μ ∧ _) ↔ ∃ μ, Fr μ ∧ _
  rw [lab_fc _ h]

lemma Reg_congr {x u v : Gam B} (h : fc u = fc v) : u ∈ Reg x ↔ v ∈ Reg x := by
  change (∃ μ, Cl μ ∧ _) ↔ ∃ μ, Cl μ ∧ _
  rw [lab_fc _ h]

lemma mem_Reg_mv {x : Gam B} {μ : Lam} (h : Cl μ) : mv x μ ∈ Reg x := ⟨μ, h, lab_mv _ _⟩

lemma closed_Reg (z : Gam B) : Closed (RR z) (Reg z) := by
  rintro v hv u (h | ⟨rfl, -, h⟩)
  · exact (Reg_congr (fc_eq_of_SA h)).1 hv
  · by_cases hl : v.left = z.left
    · rw [eq_mv hl, mul_brg_eq, mv_mv] at h ⊢
      exact mem_Reg_mv (.of_mem (mem_RR_mv.1 h))
    · obtain ⟨ν, h1, h2⟩ := hv
      exact ⟨ν, h1, by rw [lab_mul_brg hl, h2]⟩

/-- The directed bridge number `n` at the face number `d` of `x`. -/
noncomputable def sb (x : Gam B) (d : Bool) (n : ℕ) : Gam B := mv x (cc d ^ n)

/-- The outer endpoint of `sb x d n`. -/
noncomputable def ou (x : Gam B) (d : Bool) (n : ℕ) : Gam B := mv x (cc d ^ n * uu d)

/-- The inner endpoint of `sb x d n`. -/
noncomputable def inn (x : Gam B) (d : Bool) (n : ℕ) : Gam B := mv x (cc d ^ n * uu (!d))

/-- The bridge after the turn. -/
noncomputable def tn (x : Gam B) (d : Bool) (n : ℕ) : Gam B := mv x (cc d ^ n * cc (!d))

lemma ou_notMem (x y : Gam B) (d : Bool) (n : ℕ) (h : mv x (uu d) ∉ Fresh y) :
    ou x d n ∉ Fresh y := by
  rwa [ou, ← Fresh_congr (fc_mv.2 (cu_outer d n).symm)]

lemma ou_notMem_self (x : Gam B) (d : Bool) (n : ℕ) : ou x d n ∉ Fresh x := fun h ↦
  not_fr_outer d n (mem_Fresh_mv.1 h)

lemma inn_mem (x : Gam B) (d : Bool) {n : ℕ} (hn : 0 < n) : inn x d n ∈ Fresh x :=
  mem_Fresh_mv.2 (fr_inner d hn)

lemma Reg_tn_subset (x : Gam B) (d : Bool) {n : ℕ} (hn : 0 < n) : Reg (tn x d n) ⊆ Fresh x := by
  rintro v ⟨ν, hν, h⟩
  refine ⟨cc d ^ n * (cc (!d) * ν), fr_turn d hn hν, ?_⟩
  rw [tn, mv_left, mv_right] at h
  rw [h]; congr 1; group

lemma inn_mem_Reg (x : Gam B) (d : Bool) (n : ℕ) : inn x d n ∈ Reg (tn x d n) := by
  refine ⟨uu (!d), cl_uu _, ?_⟩
  rw [tn, mv_left, mv_right, inn, lab_mv, mul_assoc, cu_mul_left, mul_assoc]
  exact (cu_inner d n).symm

lemma inn_notMem_Reg (x : Gam B) (d : Bool) {m n : ℕ} (hmn : m < n) {v : Gam B}
    (hv : fc v = fc (inn x d m)) : v ∉ Reg (tn x d n) := by
  rw [Reg_congr hv]
  rintro ⟨ν, hν, h⟩
  rw [tn, mv_left, mv_right, inn, lab_mv, mul_assoc, cu_mul_left, mul_assoc] at h
  exact cu_inner_ne d hmn hν h

lemma sb_edge (x : Gam B) (d : Bool) (n : ℕ) :
    s(sb x d n, sb x d n * brg) = s(ou x d n, inn x d n) := by
  rw [sb, ou, inn, mul_brg_eq, mv_mv]
  cases d
  · rw [Sym2.eq_swap]; change s(_, mv x (_ )) = s(_, mv x (_ * 1)); rw [mul_one]; rfl
  · change s(mv x _, mv x _) = s(mv x (_ * 1), _); rw [mul_one]; rfl

end MinimalSpanningForests
