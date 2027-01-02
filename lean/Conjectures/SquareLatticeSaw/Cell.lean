import Conjectures.SquareLatticeSaw.Lower

/-!
# Section 2: two boundary ends suffice

For a cell `C = a + Q_w`, an entry vertex `p` on a face of `C` and an exit vertex `q`
on a face of `C`, the walks inside `C` from `p` to `q` have total weight at most
`w^d z_w^{-2}` at `z = z_w`.
-/

namespace SquareLatticeSaw

open Finset

variable {d : ℕ}

/-- Self-avoiding walks from `p` to `q` inside the finite set `S`. -/
noncomputable def pq (S : Finset (Pt d)) (p q : Pt d) : Finset (List (Pt d)) := by
  classical
  exact (sawsIn S p).filter fun γ => γ.getLast? = some q

theorem mem_pq {S : Finset (Pt d)} {p q : Pt d} {γ : List (Pt d)} :
    γ ∈ pq S p q ↔ (IsSAW p γ ∧ ∀ v ∈ γ, v ∈ S) ∧ γ.getLast? = some q := by
  classical
  simp [pq, mem_sawsIn]

/-- Total weight of a finite family of walks. -/
noncomputable def W (z : ℝ) (F : Finset (List (Pt d))) : ℝ := ∑ γ ∈ F, wt z γ

theorem W_nonneg {z : ℝ} (hz : 0 ≤ z) (F : Finset (List (Pt d))) : 0 ≤ W z F :=
  sum_nonneg fun γ _ => wt_nonneg hz γ

theorem W_mono {z : ℝ} (hz : 0 ≤ z) {F G : Finset (List (Pt d))} (h : F ⊆ G) : W z F ≤ W z G :=
  sum_le_sum_of_subset_of_nonneg h fun γ _ _ => wt_nonneg hz γ

/-- Composition of lattice maps. -/
def LatticeMap.comp {d₁ d₂ d₃ : ℕ} (g : LatticeMap d₂ d₃) (f : LatticeMap d₁ d₂) :
    LatticeMap d₁ d₃ where
  toFun := g.toFun ∘ f.toFun
  inj := g.inj.comp f.inj
  adj x y h := g.adj _ _ (f.adj x y h)

theorem len_eq {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) : γ.length = len γ + 1 := by
  have := h.length_pos; unfold len; omega

/-! ## Translated and reversed bridge bounds -/

/-- Weak bridges in a translate of `Q_{2w}` (increasing orientation). -/
theorem gb_up {w : ℕ} {S : Finset (Pt d)} {c : Pt d} (hS : S ⊆ box c (2 * w)) (u v : Pt d)
    (j : Fin d) :
    W (zw d w) ((pq S u v).filter fun γ => ∀ x ∈ γ, u j ≤ x j ∧ x j ≤ v j) ≤ bw d w := by
  classical
  have hz := zw_pos d w
  have key : W (zw d w) ((pq S u v).filter fun γ => ∀ x ∈ γ, u j ≤ x j ∧ x j ≤ v j) ≤
      bridgePoly (2 * w) (u - c) (v - c) j (zw d w) := by
    unfold W bridgePoly
    refine sum_le_sum_of_injOn' (fun γ => γ.map (translate (-c)).toFun) _ _
      (fun _ _ _ _ h => List.map_injective_iff.mpr (translate _).inj h) ?_
      (fun γ _ => by simp [wt, len_map]) (fun γ _ => wt_nonneg hz.le γ)
    intro γ hγ
    obtain ⟨hγ1, hr⟩ := mem_filter.mp hγ
    obtain ⟨⟨hs, hS'⟩, hl⟩ := mem_pq.mp hγ1
    refine mem_bridges.mpr ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := hs.map (translate (-c)); simpa [translate, sub_eq_add_neg] using this
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := mem_box.mp (hS (hS' y hy))
      refine mem_box.mpr fun i => ?_
      have := this i; simp [translate]; omega
    · rw [List.getLast?_map, hl]; simp [translate, sub_eq_add_neg]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hr y hy; simp [translate]; omega
  have h1 := zw_mul_bridgePoly_le (w := w) (u - c) (v - c) j
  calc _ ≤ _ := key
    _ = (zw d w)⁻¹ * (zw d w * bridgePoly (2 * w) (u - c) (v - c) j (zw d w)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]
    _ ≤ (zw d w)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hz.le)
    _ = bw d w := mul_one _

/-- Weak bridges in a translate of `Q_{2w}` (decreasing orientation), via reversal. -/
theorem gb_down {w : ℕ} {S : Finset (Pt d)} {c : Pt d} (hS : S ⊆ box c (2 * w)) (u v : Pt d)
    (j : Fin d) :
    W (zw d w) ((pq S u v).filter fun γ => ∀ x ∈ γ, v j ≤ x j ∧ x j ≤ u j) ≤ bw d w := by
  classical
  refine le_trans ?_ (gb_up hS v u j)
  unfold W
  refine sum_le_sum_of_injOn' List.reverse _ _ (fun _ _ _ _ h => List.reverse_injective h) ?_
    (fun γ _ => by simp [wt, len_reverse]) (fun γ _ => wt_nonneg (zw_pos d w).le γ)
  intro γ hγ
  obtain ⟨hγ1, hr⟩ := mem_filter.mp hγ
  obtain ⟨⟨hs, hS'⟩, hl⟩ := mem_pq.mp hγ1
  refine mem_filter.mpr ⟨mem_pq.mpr ⟨⟨hs.reverse hl, fun x hx => hS' x (List.mem_reverse.mp hx)⟩,
    ?_⟩, fun x hx => hr x (List.mem_reverse.mp hx)⟩
  rw [List.getLast?_reverse, hs.1]

/-- Splitting each walk at a recorded vertex bounds the total weight by a sum of products. -/
theorem split_bound {z : ℝ} (hz : 0 ≤ z) (G : Finset (List (Pt d))) (R : Finset (Pt d))
    (A B : Pt d → Finset (List (Pt d)))
    (h : ∀ γ ∈ G, ∃ r ∈ R, ∃ i, i < γ.length ∧ γ.take (i + 1) ∈ A r ∧ γ.drop i ∈ B r) :
    W z G ≤ ∑ r ∈ R, W z (A r) * W z (B r) := by
  classical
  choose! f hfR i hi hA hB using h
  unfold W
  rw [← sum_fiberwise_of_maps_to hfR]
  refine sum_le_sum fun r _ => ?_
  calc ∑ γ ∈ G with f γ = r, wt z γ
      ≤ ∑ x ∈ A r ×ˢ B r, wt z x.1 * wt z x.2 := by
        refine sum_le_sum_of_injOn' (fun γ => (γ.take (i γ + 1), γ.drop (i γ))) _ _ ?_ ?_ ?_ ?_
        · intro γ hγ γ' hγ' e
          simp only [Prod.mk.injEq] at e
          have h1 := congrArg List.length e.1
          have hγ1 := hi γ (mem_filter.mp hγ).1
          have hγ1' := hi γ' (mem_filter.mp hγ').1
          simp only [List.length_take] at h1
          have hii : i γ = i γ' := by omega
          rw [← List.take_append_drop (i γ) γ, ← List.take_append_drop (i γ') γ', e.2]
          congr 1
          have e1 : γ.take (i γ) = (γ.take (i γ + 1)).take (i γ) := by rw [List.take_take]; simp
          have e2 : γ'.take (i γ') = (γ'.take (i γ' + 1)).take (i γ') := by
            rw [List.take_take]; simp
          rw [e1, e2, e.1, hii]
        · intro γ hγ
          obtain ⟨hγ1, rfl⟩ := mem_filter.mp hγ
          exact mem_product.mpr ⟨hA γ hγ1, hB γ hγ1⟩
        · intro γ hγ
          have := hi γ (mem_filter.mp hγ).1
          simp only [wt, len, List.length_take, List.length_drop, ← pow_add]
          apply le_of_eq; congr 1; omega
        · intro x _; exact mul_nonneg (wt_nonneg hz _) (wt_nonneg hz _)
    _ = W z (A r) * W z (B r) := by rw [sum_product, W, W, sum_mul_sum]

theorem getLast?_take_succ {γ : List (Pt d)} {i : ℕ} (hi : i < γ.length) :
    (γ.take (i + 1)).getLast? = some γ[i] := by
  rw [List.getLast?_take]; simp [hi]

theorem getLast?_drop_of_lt {γ : List (Pt d)} {i : ℕ} (hi : i < γ.length) :
    (γ.drop i).getLast? = γ.getLast? := by
  rw [List.getLast?_drop]; simp; omega

/-- A vertex of maximal `j`-coordinate. -/
theorem exists_max_index {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) (j : Fin d) :
    ∃ i, ∃ hi : i < γ.length, ∀ x ∈ γ, x j ≤ γ[i] j := by
  classical
  have hne : γ.toFinset.Nonempty := ⟨p, List.mem_toFinset.mpr h.mem⟩
  obtain ⟨r, hr, hmax⟩ := exists_max_image γ.toFinset (fun x => x j) hne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hr)
  exact ⟨i, hi, fun x hx => hmax x (List.mem_toFinset.mpr hx)⟩

/-- The reflection `σ` of the pairing argument. -/
def pairMap (j k : Fin d) (q : Pt d) : LatticeMap d d :=
  (reflect j (2 * q j)).comp (reflect k (2 * q k - 1))

theorem pairMap_j {j k : Fin d} (hjk : j ≠ k) (q x : Pt d) : (pairMap j k q).toFun x j = 2 * q j - x j := by
  simp [pairMap, LatticeMap.comp, reflect_apply_ne hjk]

theorem pairMap_k {j k : Fin d} (hjk : j ≠ k) (q x : Pt d) :
    (pairMap j k q).toFun x k = 2 * q k - 1 - x k := by
  simp [pairMap, LatticeMap.comp, reflect_apply_ne hjk.symm]

theorem pairMap_other {j k l : Fin d} (hj : l ≠ j) (hk : l ≠ k) (q x : Pt d) :
    (pairMap j k q).toFun x l = x l := by
  simp [pairMap, LatticeMap.comp, reflect_apply_ne hj, reflect_apply_ne hk]

/-- The family of the pairing argument: walks from `r` to `q` in the cell on the far side of
the exit plane `x_k = q_k`, with `j`-coordinates in the interval symmetric about `q_j`
with endpoint `r_j`. -/
noncomputable def pairFamily (a : Pt d) (w : ℕ) (j k : Fin d) (r q : Pt d) :
    Finset (List (Pt d)) := by
  classical
  exact (pq (box a w) r q).filter fun γ => ∀ x ∈ γ,
    q k ≤ x k ∧ q j - |r j - q j| ≤ x j ∧ x j ≤ q j + |r j - q j|

/-- **Pairing.** `z_w (mass)^2 ≤ z_w^{-1}`, hence the mass is at most `b_w`. -/
theorem pairFamily_le {a : Pt d} {w : ℕ} {j k : Fin d} (hjk : j ≠ k) {r q : Pt d}
    (hr : r ∈ box a w) (hq : q ∈ box a w) :
    W (zw d w) (pairFamily a w j k r q) ≤ bw d w := by
  classical
  set z := zw d w
  have hz := zw_pos d w
  set σ := pairMap j k q
  set D := |r j - q j|
  set c : Pt d := Function.update (Function.update a k (a k - w)) j (q j - D)
  have hD : D ≤ w - 1 := by
    have h1 := (mem_box.mp hr) j; have h2 := (mem_box.mp hq) j
    simp only [D, abs_le]; constructor <;> omega
  have hc : ∀ i, c i = if i = j then q j - D else if i = k then a k - w else a i := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [c]
    · by_cases hik : i = k
      · subst hik; simp [c, hij]
      · simp [c, hij, hik]
  let join : List (Pt d) × List (Pt d) → List (Pt d) := fun x => x.1 ++ (x.2.map σ.toFun).reverse
  set F' := (pq (box c (2 * w)) r (σ.toFun r)).filter fun γ => ∀ x ∈ γ,
    q j - D ≤ x j ∧ x j ≤ q j + D
  have hF' : W z F' ≤ bw d w := by
    rcases le_total (r j) (q j) with h | h
    · have hD' : D = q j - r j := by simp only [D]; rw [abs_of_nonpos (by omega)]; ring
      have e : F' = (pq (box c (2 * w)) r (σ.toFun r)).filter fun γ => ∀ x ∈ γ,
          r j ≤ x j ∧ x j ≤ (σ.toFun r) j := by
        apply filter_congr; intro γ _
        simp only [σ, pairMap_j hjk, hD']
        constructor <;> intro h' x hx <;> have := h' x hx <;> constructor <;> omega
      rw [e]; exact gb_up (subset_refl _) _ _ _
    · have hD' : D = r j - q j := by simp only [D]; rw [abs_of_nonneg (by omega)]
      have e : F' = (pq (box c (2 * w)) r (σ.toFun r)).filter fun γ => ∀ x ∈ γ,
          (σ.toFun r) j ≤ x j ∧ x j ≤ r j := by
        apply filter_congr; intro γ _
        simp only [σ, pairMap_j hjk, hD']
        constructor <;> intro h' x hx <;> have := h' x hx <;> constructor <;> omega
      rw [e]; exact gb_down (subset_refl _) _ _ _
  have hmem : ∀ γ ∈ pairFamily a w j k r q, (IsSAW r γ ∧ ∀ v ∈ γ, v ∈ box a w) ∧
      γ.getLast? = some q ∧ ∀ x ∈ γ, q k ≤ x k ∧ q j - D ≤ x j ∧ x j ≤ q j + D := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := mem_filter.mp hγ
    exact ⟨(mem_pq.mp h1).1, (mem_pq.mp h1).2, h2⟩
  have hbox1 : ∀ x ∈ box a w, q j - D ≤ x j → x j ≤ q j + D → x ∈ box c (2 * w) := by
    intro x hx h1 h2
    refine mem_box.mpr fun i => ?_
    have := (mem_box.mp hx) i
    rw [hc]
    split_ifs with hij hik
    · subst hij; push_cast; constructor <;> omega
    · subst hik; push_cast; constructor <;> omega
    · push_cast; constructor <;> omega
  have hbox2 : ∀ y ∈ box a w, q k ≤ y k → q j - D ≤ y j → y j ≤ q j + D →
      σ.toFun y ∈ box c (2 * w) := by
    intro y hy hk h1 h2
    refine mem_box.mpr fun i => ?_
    have := (mem_box.mp hy) i
    have hqk := (mem_box.mp hq) k
    rw [hc]
    split_ifs with hij hik
    · subst hij; rw [pairMap_j hjk]; push_cast; constructor <;> omega
    · subst hik; rw [pairMap_k hjk]; push_cast; constructor <;> omega
    · rw [pairMap_other hij hik]; push_cast; constructor <;> omega
  have hjoin : ∀ x ∈ pairFamily a w j k r q ×ˢ pairFamily a w j k r q, join x ∈ F' := by
    rintro ⟨γ₁, γ₂⟩ hx
    obtain ⟨h₁, h₂⟩ := mem_product.mp hx
    obtain ⟨⟨hs1, hb1⟩, hl1, hr1⟩ := hmem γ₁ h₁
    obtain ⟨⟨hs2, hb2⟩, hl2, hr2⟩ := hmem γ₂ h₂
    have hs2' : IsSAW (σ.toFun q) (γ₂.map σ.toFun).reverse := by
      refine (hs2.map σ).reverse ?_
      rw [List.getLast?_map, hl2]; rfl
    refine mem_filter.mpr ⟨mem_pq.mpr ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · refine hs1.append hs2' hl1 ?_ ?_
      · refine adj_iff.mpr ⟨k, Or.inr ?_, fun l hl => ?_⟩
        · rw [pairMap_k hjk]; ring
        · by_cases hlj : l = j
          · subst hlj; rw [pairMap_j hjk]; ring
          · exact pairMap_other hlj hl q q
      · intro x hx hx2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx2)
        have := (hr1 _ hx).1; have := (hr2 y hy).1
        rw [pairMap_k hjk] at *; omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hbox1 x (hb1 x hx) (hr1 x hx).2.1 (hr1 x hx).2.2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact hbox2 y (hb2 y hy) (hr2 y hy).1 (hr2 y hy).2.1 (hr2 y hy).2.2
    · obtain ⟨t, ht⟩ := hs2.eq_cons
      simp only [join, ht]
      simp [List.getLast?_append, List.getLast?_reverse]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hr1 x hx).2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        have := hr2 y hy
        rw [pairMap_j hjk]; constructor <;> omega
  have hsq : z * W z (pairFamily a w j k r q) ^ 2 ≤ W z F' := by
    calc z * W z (pairFamily a w j k r q) ^ 2
        = ∑ x ∈ pairFamily a w j k r q ×ˢ pairFamily a w j k r q, wt z (join x) := by
          rw [sum_product, sq, W, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun γ₁ h₁ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun γ₂ h₂ => ?_
          have hs1 := (hmem γ₁ h₁).1.1
          have hs2 := (hmem γ₂ h₂).1.1
          simp only [join, wt]
          rw [len_append (List.ne_nil_of_length_pos hs1.length_pos)
            (by simpa using List.ne_nil_of_length_pos hs2.length_pos), len_reverse, len_map]
          ring
      _ ≤ W z F' := by
          refine sum_le_sum_of_injOn' join _ _ ?_ hjoin (fun _ _ => le_rfl)
            (fun γ _ => wt_nonneg hz.le γ)
          rintro ⟨γ₁, γ₂⟩ hx ⟨γ₁', γ₂'⟩ hx' e
          simp only [mem_coe, mem_product] at hx hx'
          have hr1 := (hmem _ hx.1).2.2; have hr2 := (hmem _ hx.2).2.2
          have hr1' := (hmem _ hx'.1).2.2; have hr2' := (hmem _ hx'.2).2.2
          have key := append_inj_of_pred (fun x : Pt d => q k ≤ x k)
            (fun x hx => (hr1 x hx).1) (fun x hx => (hr1' x hx).1)
            (by
              intro x hx2
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx2)
              have := (hr2 y hy).1; rw [pairMap_k hjk]; omega)
            (by
              intro x hx2
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx2)
              have := (hr2' y hy).1; rw [pairMap_k hjk]; omega) e
          exact Prod.ext key.1 (List.map_injective_iff.mpr σ.inj (List.reverse_injective key.2))
  -- conclude
  have hX := W_nonneg hz.le (pairFamily a w j k r q)
  have hbw : bw d w * z = 1 := by simp only [bw, z]; exact inv_mul_cancel₀ hz.ne'
  have hb0 := bw_pos d w
  have h2 : W z (pairFamily a w j k r q) ^ 2 ≤ bw d w ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hsq.trans hF') hb0.le
    rw [← mul_assoc, hbw, one_mul] at this
    nlinarith
  nlinarith

end SquareLatticeSaw
