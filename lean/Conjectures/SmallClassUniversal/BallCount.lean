import Conjectures.SmallClassUniversal.Neighbors

/-!
# Counting balls in the chains of trees

Two chains whose first `I` trees have the same matchings have the same balls of radius `r`, up to a
small number of cases, if the later trees are large compared with `r`.
-/

namespace SmallClassUniversal

open Set Vtx

variable {h : ℕ → ℕ}

/-- The distance from the path vertex `p_k` within the `k`-th tree. -/
def Vtx.depth (a : Vtx h) : ℕ := h a.k + 1 - a.j

theorem depth_path (k : ℕ) : (path h k).depth = 0 := by simp [depth, path]

theorem depth_root (k : ℕ) : (root h k).depth = 1 := by simp [depth, root]

/-- Along an edge either the tree changes, and then both ends lie on the path, or the depth changes
by at most one. -/
theorem adj_cases {μ : ∀ k, PerfMatching (h k)} {a b : Vtx h} (hab : (chain h μ).Adj a b) :
    (a.depth = 0 ∧ b.depth = 0 ∧ a.k ≤ b.k + 1 ∧ b.k ≤ a.k + 1) ∨
    (a.k = b.k ∧ a.j ≤ b.j + 1 ∧ b.j ≤ a.j + 1) := by
  have key : ∀ a : Vtx h, (a.depth = 0 ∧ a.up.depth = 0 ∧ a.up.k = a.k + 1) ∨
      (a.k = a.up.k ∧ a.up.j = a.j + 1) := by
    intro a
    rcases Nat.lt_or_ge (h a.k) a.j with hc | hc
    · refine Or.inl ⟨by unfold depth; omega, ?_, ?_⟩ <;> rw [up_of_lt hc]
      · exact depth_path _
      · rfl
    · exact Or.inr ⟨(up_of_le hc).1.symm, (up_of_le hc).2.1⟩
  rcases hab with (rfl | rfl) | ⟨h1, h2, h3, -⟩
  · rcases key a with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, by omega, by omega⟩
    · exact Or.inr ⟨h1, by omega, by omega⟩
  · rcases key b with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, by omega, by omega⟩
    · exact Or.inr ⟨h1.symm, by omega, by omega⟩
  · exact Or.inr ⟨h1, by omega, by omega⟩

/-- A walk of length at most `r` from a vertex that has distance at least `r` from the root stays in
its tree. -/
theorem ball_deep {μ : ∀ k, PerfMatching (h k)} {u : Vtx h} {r : ℕ} (hu : u.j + r ≤ h u.k) :
    ∀ i ≤ r, ∀ a ∈ ball (chain h μ) u i, a.k = u.k ∧ a.j ≤ u.j + i ∧ u.j ≤ a.j + i := by
  intro i
  induction i with
  | zero => intro _ a ha; rw [mem_ball_zero.1 ha]; simp
  | succ i ih =>
    intro hi a ha
    rcases mem_ball_succ.1 ha with ha | ⟨b, hb, hba⟩
    · have := ih (by omega) a ha; omega
    · obtain ⟨h1, h2, h3⟩ := ih (by omega) b hb
      rcases adj_cases hba with ⟨h4, -⟩ | ⟨h4, h5, h6⟩
      · unfold depth at h4; rw [h1] at h4; omega
      · exact ⟨by omega, by omega, by omega⟩

/-- A ball that starts near the path does not go deep into the trees with large index. -/
theorem ball_top {μ : ∀ k, PerfMatching (h k)} {u : Vtx h} {I c : ℕ}
    (hu : I ≤ u.k → u.depth ≤ c) :
    ∀ i, ∀ a ∈ ball (chain h μ) u i, (I ≤ a.k → a.depth ≤ c + i) := by
  intro i
  induction i with
  | zero => intro a ha; rw [mem_ball_zero.1 ha]; simpa using hu
  | succ i ih =>
    intro a ha hI
    rcases mem_ball_succ.1 ha with ha | ⟨b, hb, hba⟩
    · have := ih a ha hI; omega
    · rcases adj_cases hba with ⟨-, h4, -⟩ | ⟨h4, h5, h6⟩
      · omega
      · have := ih b hb (by omega)
        unfold depth at this ⊢
        rw [h4] at this; omega

theorem ball_index {μ : ∀ k, PerfMatching (h k)} {u : Vtx h} :
    ∀ i, ∀ a ∈ ball (chain h μ) u i, u.k ≤ a.k + i := by
  intro i
  induction i with
  | zero => intro a ha; rw [mem_ball_zero.1 ha]; simp
  | succ i ih =>
    intro a ha
    rcases mem_ball_succ.1 ha with ha | ⟨b, hb, hba⟩
    · have := ih a ha; omega
    · have := ih b hb
      rcases adj_cases hba with ⟨-, -, h4, -⟩ | ⟨h4, -⟩ <;> omega

/-! ### Vertices deep in a large tree -/

theorem treeLike_deep {μ : ∀ k, PerfMatching (h k)} {u : Vtx h} {r s : ℕ}
    (hrow : RowSystem s (h u.k) (μ u.k).f) (hs : 2 * r + 1 ≤ s - 1) (hu : u.j + r ≤ h u.k) :
    TreeLike (chain h μ) u r := by
  intro p L hL hLr h0 hb hp hnb
  exact matched_walk_ne μ hrow hL (by omega) p (fun i hi => (ball_deep hu r le_rfl _ (hb i hi)).1)
    hp hnb

theorem iso_deep {μ ν : ∀ k, PerfMatching (h k)} {u v : Vtx h} {r s t : ℕ}
    (hrow : RowSystem s (h u.k) (μ u.k).f) (hs : 2 * r + 1 ≤ s - 1) (hu : u.j + r ≤ h u.k)
    (hrow' : RowSystem t (h v.k) (ν v.k).f) (ht : 2 * r + 1 ≤ t - 1) (hv : v.j + r ≤ h v.k)
    (huv : min u.j r = min v.j r) : RootedBallIso (chain h μ) u (chain h ν) v r := by
  refine rootedBallIso_of_labels (treeLike_deep hrow hs hu) (treeLike_deep hrow' ht hv)
    (chain_finite μ) (chain_finite ν) (fun a => (a.j : ℤ) - u.j) (fun a => (a.j : ℤ) - v.j)
    (by simp) ?_
  intro k hk a ha b hb hab l
  obtain ⟨h1, h2, h3⟩ := ball_deep hu k hk.le a ha
  obtain ⟨h4, h5, h6⟩ := ball_deep hv k hk.le b hb
  have ha' : a.j ≤ h a.k := by rw [h1]; omega
  have hb' : b.j ≤ h b.k := by rw [h4]; omega
  have hua : (a.up.j : ℤ) - u.j = a.j - u.j + 1 := by rw [(up_of_le ha').2.1]; push_cast; ring
  have hub : (b.up.j : ℤ) - v.j = a.j - u.j + 1 := by
    rw [(up_of_le hb').2.1]; push_cast; omega
  rcases Nat.eq_zero_or_pos a.j with ha0 | ha0
  · have hb0 : b.j = 0 := by omega
    rw [ncard_leaf μ (fun a => (a.j : ℤ) - u.j) ha0 (x := (a.j : ℤ) - u.j + 1)
        (y := (a.j : ℤ) - u.j) hua (by rw [ha0]; rfl),
      ncard_leaf ν (fun a => (a.j : ℤ) - v.j) hb0 (x := (a.j : ℤ) - u.j + 1)
        (y := (a.j : ℤ) - u.j) hub (by rw [hab, hb0]; rfl)]
  · have hb0 : 1 ≤ b.j := by omega
    rw [ncard_inner μ (fun a => (a.j : ℤ) - u.j) ha0 ha' (x := (a.j : ℤ) - u.j + 1)
        (y := (a.j : ℤ) - u.j - 1) hua (by intro e he; simp only [child]; omega),
      ncard_inner ν (fun a => (a.j : ℤ) - v.j) hb0 hb' (x := (a.j : ℤ) - u.j + 1)
        (y := (a.j : ℤ) - u.j - 1) hub (by intro e he; simp only [child]; omega)]

/-! ### Vertices near the path, far from the small trees -/

theorem treeLike_top {μ : ∀ k, PerfMatching (h k)} {u : Vtx h} {r I : ℕ} (hu : I + r ≤ u.k)
    (hd : u.depth ≤ r) (hh : ∀ k, I ≤ k → 2 * r ≤ h k) : TreeLike (chain h μ) u r := by
  intro p L hL _ _ hb hp hnb
  refine tree_walk_ne hL p (fun i hi => ?_) hnb
  rcases hp i hi with h1 | ⟨-, h1, -⟩
  · exact h1
  · exfalso
    have h2 := ball_index r _ (hb i hi.le)
    have h3 := ball_top (I := I) (fun _ => hd) r _ (hb i hi.le) (by omega)
    have h4 := hh (p i).k (by omega)
    unfold depth at h3
    omega

theorem iso_far {μ ν : ∀ k, PerfMatching (h k)} {u v : Vtx h} {r I : ℕ} (hu : I + r + 1 ≤ u.k)
    (hv : I + r + 1 ≤ v.k) (hd : u.depth ≤ r) (hh : ∀ k, I ≤ k → 2 * r ≤ h k)
    (huv : u.depth = v.depth) : RootedBallIso (chain h μ) u (chain h ν) v r := by
  have key : ∀ (μ : ∀ k, PerfMatching (h k)) (u : Vtx h), I + r + 1 ≤ u.k → u.depth ≤ r →
      ∀ k < r, ∀ a ∈ ball (chain h μ) u k, ∀ l,
      ((chain h μ).neighborSet a ∩ depth ⁻¹' {l}).ncard =
        if a.depth = 0 then (if 0 = l then 1 else 0) + ((if 1 = l then 1 else 0) +
          if 0 = l then 1 else 0)
        else (if a.depth - 1 = l then 1 else 0) + ((if a.depth + 1 = l then 1 else 0) +
          if a.depth + 1 = l then 1 else 0) := by
    intro μ u hu hd k hk a ha l
    have h2 := ball_index k _ ha
    have h3 := ball_top (I := I) (fun _ => hd) k _ ha (by omega)
    have h4 := hh a.k (by omega)
    by_cases h0 : a.depth = 0
    · rw [ite_eq_left h0]
      have h5 : a = path h a.k := eq_path (by unfold depth at h0; omega)
      have h6 : 1 ≤ a.k := by omega
      rw [h5]
      exact ncard_path μ depth h6 depth_path (depth_root _) l
    · rw [ite_eq_right h0]
      have h5 : a.j ≤ h a.k := by unfold depth at h0; omega
      have h6 : 1 ≤ a.j := by unfold depth at h3; omega
      refine ncard_inner μ depth h6 h5 ?_ ?_ l
      · obtain ⟨h7, h8, -⟩ := up_of_le h5
        unfold depth; rw [h7, h8]; omega
      · intro e he
        unfold depth child; simp only; omega
  refine rootedBallIso_of_labels (treeLike_top (by omega) hd hh)
    (treeLike_top (by omega) (huv ▸ hd) hh) (chain_finite μ) (chain_finite ν) depth depth huv ?_
  intro k hk a ha b hb hab l
  rw [key μ u hu hd k hk a ha, key ν v hv (huv ▸ hd) k hk b hb, hab]

/-! ### Vertices near the small trees -/

/-- The automorphism of the `k₀`-th tree that adds `m` to the leaves bitwise. -/
def flip (k₀ m : ℕ) (hm : m < 2 ^ h k₀) (a : Vtx h) : Vtx h :=
  ⟨a.k, a.j, if a.k = k₀ then a.q ^^^ (m / 2 ^ a.j) else a.q, a.hj, by
    split_ifs with hk
    · refine Nat.xor_lt_two_pow a.hq ?_
      rw [hk]
      rcases Nat.lt_or_ge (h k₀) a.j with hj | hj
      · rw [Nat.div_eq_of_lt (hm.trans (Nat.pow_lt_pow_right (by norm_num) hj))]; positivity
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj]; exact hm
    · exact a.hq⟩

theorem flip_flip (k₀ m : ℕ) (hm : m < 2 ^ h k₀) (a : Vtx h) :
    flip k₀ m hm (flip k₀ m hm a) = a := by
  refine Vtx.ext rfl rfl ?_
  simp only [flip]
  split_ifs
  · rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rfl

theorem flip_up (k₀ m : ℕ) (hm : m < 2 ^ h k₀) (a : Vtx h) :
    (flip k₀ m hm a).up = flip k₀ m hm a.up := by
  rcases Nat.lt_or_ge (h a.k) a.j with hc | hc
  · have h1 : (flip k₀ m hm a).up = path h (a.k + 1) := up_of_lt (a := flip k₀ m hm a) hc
    rw [h1, up_of_lt hc]
    refine Vtx.ext rfl rfl ?_
    by_cases hk : a.k + 1 = k₀
    · subst hk
      have h2 : m / 2 ^ (h (a.k + 1) + 1) = 0 :=
        Nat.div_eq_of_lt (hm.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
      simp [flip, path, h2]
    · simp [flip, path, hk]
  · obtain ⟨h1, h2, h3⟩ := up_of_le hc
    obtain ⟨h4, h5, h6⟩ := up_of_le (a := flip k₀ m hm a) hc
    refine Vtx.ext (h4.trans h1.symm) (h5.trans h2.symm) ?_
    rw [h6]
    simp only [flip, h1, h2, h3]
    split_ifs
    · rw [Nat.xor_div_two, Nat.div_div_eq_div_mul, ← pow_succ]
    · rfl

theorem iso_near {μ ν : ∀ k, PerfMatching (h k)} {u v : Vtx h} {r I : ℕ}
    (hμ : ∀ k < I, μ k = ν k) (hh : ∀ k, I ≤ k → 2 * r ≤ h k) (hk : u.k = v.k) (hj : u.j = v.j)
    (hd : I ≤ u.k → u.depth ≤ r) (huv : u.k < I → u = v) :
    RootedBallIso (chain h μ) u (chain h ν) v r := by
  obtain ⟨m, hm, hmI, hmv⟩ : ∃ m, ∃ hm : m < 2 ^ h u.k, (u.k < I → m = 0) ∧
      flip u.k m hm u = v := by
    by_cases hI : u.k < I
    · refine ⟨0, by positivity, fun _ => rfl, ?_⟩
      rw [← huv hI]
      exact Vtx.ext rfl rfl (by simp [flip])
    · have hq := v.hq
      rw [← hk, ← hj] at hq
      have h1 := Nat.xor_lt_two_pow u.hq hq
      rcases Nat.lt_or_ge (h u.k) u.j with hc | hc
      · refine ⟨0, by positivity, fun _ => rfl, ?_⟩
        rw [show h u.k - u.j = 0 by omega, pow_zero] at hq
        have hq' := u.hq
        rw [show h u.k - u.j = 0 by omega, pow_zero] at hq'
        refine Vtx.ext hk hj ?_
        simp only [flip, ite_true, Nat.zero_div, Nat.xor_zero]
        omega
      · refine ⟨(u.q ^^^ v.q) * 2 ^ u.j, ?_, fun h => absurd h hI, ?_⟩
        · calc (u.q ^^^ v.q) * 2 ^ u.j < 2 ^ (h u.k - u.j) * 2 ^ u.j := by gcongr
            _ = 2 ^ h u.k := by rw [← pow_add, Nat.sub_add_cancel hc]
        · refine Vtx.ext hk hj ?_
          simp only [flip, ite_true]
          rw [Nat.mul_div_cancel _ (by positivity), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  let e : Vtx h ≃ Vtx h := ⟨flip u.k m hm, flip u.k m hm, flip_flip _ _ _, flip_flip _ _ _⟩
  have he : ∀ a, e a = flip u.k m hm a := fun _ => rfl
  rw [← hmv, ← he]
  refine rootedBallIso_of_equiv e u r fun a ha b => ?_
  have ht : TreeAdj (e a) (e b) ↔ TreeAdj a b := by
    unfold TreeAdj
    rw [he, he, flip_up, flip_up, ← he, ← he, ← he, ← he, e.injective.eq_iff, e.injective.eq_iff]
  refine or_congr ht ?_
  by_cases hI : I ≤ a.k
  · have h1 := ball_top hd r a ha hI
    have h2 := hh a.k hI
    have h3 : a.j ≠ 0 := by unfold depth at h1; omega
    exact iff_of_false (fun h => h3 h.2.1) (fun h => h3 h.2.1)
  · have hid : ∀ c : Vtx h, c.k = a.k → e c = c := by
      intro c hc
      refine Vtx.ext rfl rfl ?_
      rw [he]
      simp only [flip]
      split_ifs with h4
      · rw [hmI (by omega)]; simp
      · rfl
    have hka : μ a.k = ν a.k := hμ _ (by omega)
    unfold LeafAdj
    rw [hid a rfl, ← hka]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : a.k = b.k := h1
      rw [hid b h1'.symm] at h2
      exact ⟨h1', h2⟩
    · rintro ⟨h1, h2⟩
      rw [hid b h1.symm]
      exact ⟨h1, h2⟩

end SmallClassUniversal
