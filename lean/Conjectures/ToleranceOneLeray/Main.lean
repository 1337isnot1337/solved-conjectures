import Conjectures.ToleranceOneLeray.Blocks
import Conjectures.ToleranceOneLeray.Intersect
import Mathlib.Data.Fintype.Prod

/-!
# The main lemma on the families `E_Y`

The families `missing K Y` (the families `E_Y` of the written proof) and the vanishing of their
relative homology, the main step of Proposition 6.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

/-- Relative exactness does not depend on the signs. -/
theorem RelExact.congr_sign {ε ε' : V → Finset V → k} (hε : Inc ε) (hε' : Inc ε')
    {A : Set (Finset V)} {s : ℕ} (h : RelExact ε A s) : RelExact ε' A s := by
  obtain ⟨c, hc, hcs⟩ := exists_scaling hε hε' (Fintype.card V + 1)
  have key : ∀ f, boundary ε' (c * f) = c * boundary ε f := fun f => by
    funext s
    rw [Pi.mul_apply, boundary_apply, boundary_apply, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [Pi.mul_apply, ← mul_assoc, hcs s v (by simpa using hv) (Nat.lt_succ_of_le (card_le_univ s)),
      mul_assoc]
  intro f hf h0
  have hff : c * (c⁻¹ * f) = f := by funext s; simp [mul_inv_cancel_left₀ (hc s)]
  obtain ⟨g, hg, hgf⟩ := h (c⁻¹ * f) (fun s hs => hf s fun h => hs (by simp [h])) (by
    intro G hG
    have h1 := h0 G hG
    rw [← hff, key, Pi.mul_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hc G))
  refine ⟨c * g, fun s hs => hg s fun h => hs (by simp [h]), fun G hG => ?_⟩
  rw [key, Pi.mul_apply, hgf G hG, ← Pi.mul_apply c, hff]

/-- The family `E_Y`: the sets `F` outside `Y` such that `F ∪ Y` is not a face of `K`, but becomes
a face after the removal of any point of `Y`. -/
def missing (K : Set (Finset V)) (Y : Finset V) : Set (Finset V) :=
  {F | Disjoint F Y ∧ F ∪ Y ∉ K ∧ ∀ y ∈ Y, F ∪ Y.erase y ∈ K}

/-- The main step of Proposition 6: the relative homology of `E_Y` vanishes on the sets with `s`
elements if `s + r (r - 1) > r d`, where `r = |Y|`. -/
theorem relExact_missing {ε : V → Finset V → k} (hε : Inc ε) {K : Set (Finset V)} (hK : Down K)
    {d : ℕ} (h : RegLE ε K d) {Y : Finset V} (hY : Y.Nonempty) (W : Finset V) {s : ℕ}
    (hs : #Y * d < s + #Y * (#Y - 1)) : RelExact ε (res (missing K Y) W) s := by
  obtain ⟨i₀, hi₀⟩ := hY
  let o : LinearOrder (V ⊕ V × V) := LinearOrder.lift' (Fintype.equivFin (V ⊕ V × V))
    (Fintype.equivFin (V ⊕ V × V)).injective
  let ε' : V ⊕ V × V → Finset (V ⊕ V × V) → k := sg k (V ⊕ V × V)
  have hε' : Inc ε' := inc_sg
  let ψ : V ↪ V ⊕ V × V := Function.Embedding.inl
  refine RelExact.congr_sign (inc_pullSign ψ hε') hε ?_
  -- the complexes `K_i` and their intersection
  let φ : V → V ↪ V ⊕ V × V := fun i =>
    ⟨fun u => if u ∈ Y then Sum.inr (i, u) else Sum.inl u, fun u v huv => by
      by_cases h1 : u ∈ Y <;> by_cases h2 : v ∈ Y <;> simp [h1, h2] at huv <;> exact huv⟩
  let q : V → Finset (V ⊕ V × V) → Finset V := fun i S => univ.filter fun v => φ i v ∈ S
  have hq : ∀ i S v, v ∈ q i S ↔ φ i v ∈ S := fun i S v => by simp [q]
  have hφY : ∀ i, ∀ u ∈ Y, φ i u = Sum.inr (i, u) := fun i u hu =>
    (ite_eq_left hu : (if u ∈ Y then Sum.inr (i, u) else Sum.inl u : V ⊕ V × V) = _)
  have hφU : ∀ i, ∀ u ∉ Y, φ i u = Sum.inl u := fun i u hu =>
    (ite_eq_right hu : (if u ∈ Y then Sum.inr (i, u) else Sum.inl u : V ⊕ V × V) = _)
  let X : Set (Finset (V ⊕ V × V)) := {S | ∀ i ∈ Y, S ∈ {S | q i S ∈ K}}
  have hXi : ∀ i, Down {S | q i S ∈ K} := fun i S hS T hT => hK _ hS _ fun v hv => by
    rw [hq] at hv ⊢; exact hT hv
  have hX : Down X := fun S hS T hT i hi => hXi i S (hS i hi) T hT
  have hXreg : RegLE ε' X (#Y * d) := RegLE.iInter hε' Y (fun i _ => hXi i) fun i _ =>
    RegLE.of_preimage hε' (φ i) hK
      ((isLeray_iff (inc_pullSign _ hε') hK).mp ((isLeray_iff hε hK).mpr h))
  -- the blocks
  let P : V → Finset (V ⊕ V × V) := fun i => Y.map ⟨fun y => Sum.inr (i, y), fun a b h => by
    simpa using h⟩
  have hPm : ∀ i x, x ∈ P i ↔ ∃ y ∈ Y, x = Sum.inr (i, y) := fun i x => by
    simp only [P, mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩⟩
  have hPc : ∀ i, #(P i) = #Y := fun i => card_map _
  have hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j) := fun i j hij => disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨y, -, rfl⟩ := (hPm i x).mp h1
    obtain ⟨y', -, h3⟩ := (hPm j _).mp h2
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h3
    exact hij h3.1
  obtain ⟨ω₀, hω₀⟩ := exists_blockCycle (k := k) (P := P) (fun i => Sum.inl i) (Y.erase i₀)
    fun i _ j _ => hPd i j
  obtain ⟨β, hω, hβ⟩ := exists_block_insert (notMem_erase i₀ Y)
    (fun j hj => hPd i₀ j (ne_of_mem_erase hj).symm) hω₀
  rw [insert_erase hi₀] at hω
  set ω := boundary (sg k (V ⊕ V × V)) β with hωdef
  set L : Finset (V ⊕ V × V) := univ.map ψ with hLdef
  have hL : ∀ v, Sum.inl v ∈ L := fun v => by simp [L, ψ]
  have hL' : ∀ v, Sum.inr v ∉ L := fun v => by simp [L, ψ]
  have hPL : ∀ i, Disjoint (P i) L := fun i => disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨y, -, rfl⟩ := (hPm i x).mp h1
    exact hL' _ h2
  have hcut : ∀ (F : Finset V) (G : Finset (V ⊕ V × V)), Disjoint G L →
      (F.map ψ ∪ G) ∩ L = F.map ψ ∧ (F.map ψ ∪ G) \ L = G := fun F G hG => by
    have h1 : F.map ψ ⊆ L := map_subset_map.mpr (subset_univ _)
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr h1, disjoint_iff_inter_eq_empty.mp hG,
        union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint hG]
  have hGL : ∀ G, G ⊆ Y.biUnion P → Disjoint G L := fun G hG =>
    ((disjoint_biUnion_left _ _ _).mpr fun i _ => hPL i).mono_left hG
  have hGm : ∀ G, G ⊆ Y.biUnion P → ∀ v, Sum.inl v ∉ G := fun G hG v hv =>
    disjoint_left.mp (hGL G hG) hv (hL v)
  have hβs : ∀ G, β G ≠ 0 → G ⊆ Y.biUnion P ∧ #G = #Y * (#Y - 1) + 1 := by
    intro G hG
    obtain ⟨x, hx, rfl⟩ := hβ G hG
    have h1 : omitted P (Y.erase i₀) x ⊆ (Y.erase i₀).biUnion P := omitted_subset _ _ _
    refine ⟨union_subset (subset_biUnion_of_mem P hi₀) (h1.trans
      (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))), ?_⟩
    rw [card_union_of_disjoint, card_omitted (fun i _ j _ => hPd i j) hx, hPc]
    · simp only [hPc, sum_const, card_erase_of_mem hi₀, smul_eq_mul]
      obtain ⟨n, hn⟩ : ∃ n, #Y = n + 1 := ⟨#Y - 1, by have := card_pos.mpr ⟨i₀, hi₀⟩; omega⟩
      rw [hn, Nat.add_sub_cancel]; ring
    · exact ((disjoint_biUnion_right _ _ _).mpr fun j hj =>
        hPd i₀ j (ne_of_mem_erase hj).symm).mono_right h1
  -- the preimages of the sets
  have hq1 : ∀ i ∈ Y, ∀ (F : Finset V) G, Disjoint F Y → G ⊆ Y.biUnion P →
      q i (F.map ψ ∪ G) ⊆ F ∪ Y := by
    intro i _ F G _ hG v hv
    rw [hq] at hv
    by_cases h1 : v ∈ Y
    · exact mem_union_right _ h1
    · rw [hφU i v h1] at hv
      rcases mem_union.mp hv with h2 | h2
      · exact mem_union_left _ (by simpa [ψ] using h2)
      · exact absurd h2 (hGm G hG v)
  have hq2 : ∀ i ∈ Y, ∀ (F : Finset V) (x : V → V ⊕ V × V), Disjoint F Y →
      ∀ y ∈ Y, x i = Sum.inr (i, y) → q i (F.map ψ ∪ omitted P Y x) = F ∪ Y.erase y := by
    intro i hi F x hF y hy hxy
    ext v
    rw [hq, mem_union, mem_union]
    by_cases h1 : v ∈ Y
    · rw [hφY i v h1]
      have h2 : v ∉ F := fun h => disjoint_left.mp hF h h1
      have h3 : Sum.inr (i, v) ∉ F.map ψ := by simp [ψ]
      simp only [h2, h3, false_or, omitted, mem_biUnion, mem_erase, h1, and_true]
      constructor
      · rintro ⟨j, hj, h4, h5⟩ rfl
        obtain ⟨y', -, h6⟩ := (hPm j _).mp h5
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        exact h4 hxy.symm
      · intro h4
        refine ⟨i, hi, ?_, (hPm i _).mpr ⟨v, h1, rfl⟩⟩
        rw [hxy]; simpa using h4
    · rw [hφU i v h1]
      have h2 := hGm _ (omitted_subset P Y x) v
      simp [h1, h2, ψ]
  -- the relative cycle
  intro z hz h0
  let z' : Finset (V ⊕ V × V) → k := fun A =>
    if A ⊆ L then z (univ.filter fun v => ψ v ∈ A) else 0
  have hz' : ∀ F, z' (F.map ψ) = z F := fun F => by
    have h1 : F.map ψ ⊆ L := map_subset_map.mpr (subset_univ _)
    have h2 : (univ.filter fun v => ψ v ∈ F.map ψ) = F := by ext; simp
    simp only [z', h1, ite_true, h2]
  have hz's : ∀ A, z' A ≠ 0 → A ⊆ L := fun A hA => by
    by_contra h1
    exact hA (by simp [z', h1])
  have hran : ∀ A ⊆ L, ∃ F : Finset V, A = F.map ψ := fun A hA => by
    obtain ⟨F, -, rfl⟩ := subset_map_iff.mp hA; exact ⟨F, rfl⟩
  have hbz : ∀ F, boundary ε' z' (F.map ψ) = boundary (pullSign ψ ε') z F := fun F => by
    rw [← boundary_map ψ hz's]
    exact congrFun (congrArg _ (funext hz')) F
  let p : Finset (V ⊕ V × V) → Finset (V ⊕ V × V) → k := fun A G => z' A * β G
  let ζ := boundary ε' (cross ε' L p)
  have hζ : ζ = cross ε' L (totalBd ε' p) := boundary_cross L fun A G hAG =>
    ⟨hz's A (left_ne_zero_of_mul hAG), hGL _ (hβs G (right_ne_zero_of_mul hAG)).1⟩
  have hζ' : ∀ A G, totalBd ε' p A G = boundary ε' z' A * β G + (-1) ^ #A * (z' A * ω G) :=
    totalBd_mul ε' z' β
  let W' : Finset (V ⊕ V × V) := (W \ Y).map ψ ∪ Y.biUnion P
  have hζX : ∀ S, ζ S ≠ 0 → S ∈ res X W' := by
    intro S hS
    rw [hζ] at hS
    have h1 := right_ne_zero_of_mul hS
    obtain ⟨F, hF⟩ := hran (S ∩ L) inter_subset_right
    have hSe : S = F.map ψ ∪ S \ L := by rw [← hF, union_comm, sdiff_union_inter]
    rw [hF, hζ', hbz, hz'] at h1
    by_cases hF0 : F ∈ res (missing K Y) W
    · -- a member of the family
      rw [h0 F hF0, zero_mul, zero_add] at h1
      obtain ⟨x, hx, h2⟩ := hω.supp _ (right_ne_zero_of_mul (right_ne_zero_of_mul h1))
      rw [hSe, h2]
      refine ⟨fun i hi => ?_, union_subset_union (map_subset_map.mpr fun u hu =>
        mem_sdiff.mpr ⟨hF0.2 hu, fun h => disjoint_left.mp hF0.1.1 hu h⟩) (omitted_subset _ _ _)⟩
      obtain ⟨y, hy, h3⟩ := (hPm i _).mp (hx i hi)
      rw [Set.mem_ofPred_eq, hq2 i hi F x hF0.1.1 y hy h3]
      exact hF0.1.2.2 y hy
    · have h2 : z F = 0 := by by_contra h2; exact hF0 (hz F h2).1
      rw [h2, zero_mul, mul_zero, add_zero] at h1
      have h3 := (hβs _ (right_ne_zero_of_mul h1)).1
      obtain ⟨u, hu, h4⟩ : ∃ u, u ∉ F ∧ z (insert u F) ≠ 0 := by
        by_contra h5
        push Not at h5
        exact left_ne_zero_of_mul h1 (boundary_eq_zero h5)
      obtain ⟨⟨h5, h6, h7⟩, h8⟩ := (hz _ h4).1
      have h9 : Disjoint F Y := h5.mono_left (subset_insert _ _)
      have h10 : F ∪ Y ∈ K := by
        by_contra h11
        exact hF0 ⟨⟨h9, h11, fun y hy => hK _ (h7 y hy) _
          (union_subset_union_left (subset_insert _ _))⟩, (subset_insert _ _).trans h8⟩
      rw [hSe]
      exact ⟨fun i hi => hK _ h10 _ (hq1 i hi F _ h9 h3),
        union_subset_union (map_subset_map.mpr fun u hu => mem_sdiff.mpr
          ⟨h8 (mem_insert_of_mem hu), fun h => disjoint_left.mp h9 hu h⟩) h3⟩
  have hζc : IsChainOn (res X W') (s + #Y * (#Y - 1)) ζ := by
    refine isChainOn_boundary Set.univ _ (fun S hS => ⟨trivial, ?_⟩) hζX
    have h1 := right_ne_zero_of_mul hS
    obtain ⟨F, hF⟩ := hran (S ∩ L) inter_subset_right
    have h2 := (hβs _ (right_ne_zero_of_mul h1)).2
    have h3 : z F ≠ 0 := by rw [← hz', ← hF]; exact left_ne_zero_of_mul h1
    rw [← card_sdiff_add_card_inter S L, h2, hF, card_map, (hz F h3).2]; ring
  obtain ⟨w, hw, hwζ⟩ := (relExact_iff_exactAt (down_res hX W')).mp (hXreg W' _ hs) ζ hζc
    (boundary_boundary hε' _)
  -- the coefficient of the fixed set `G₀`
  let x₀ : V → V ⊕ V × V := fun i => Sum.inr (i, i)
  let G₀ := omitted P Y x₀
  have hx₀ : ∀ i ∈ Y, x₀ i ∈ P i := fun i hi => (hPm i _).mpr ⟨i, hi, rfl⟩
  have hG₀L : Disjoint G₀ L := hGL _ (omitted_subset _ _ _)
  have hG₀c : #G₀ = #Y * (#Y - 1) := by
    rw [card_omitted (fun i _ j _ => hPd i j) hx₀]
    simp only [hPc, sum_const, smul_eq_mul]
  have hinsert : ∀ F ∈ res (missing K Y) W, ∀ x, x ∉ F.map ψ ∪ G₀ →
      w (insert x (F.map ψ ∪ G₀)) ≠ 0 →
      ∃ u, x = Sum.inl u ∧ insert u F ∈ res (missing K Y) W := by
    intro F hF x hx hwx
    obtain ⟨h1, h2⟩ := (hw _ hwx).1
    rcases mem_union.mp (h2 (mem_insert_self _ _)) with h3 | h3
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp h3
      obtain ⟨huW, huY⟩ := mem_sdiff.mp hu
      have h4 : insert (ψ u) (F.map ψ ∪ G₀) = (insert u F).map ψ ∪ G₀ := by
        rw [map_insert, insert_union]
      have h5 : Disjoint (insert u F) Y := disjoint_insert_left.mpr ⟨huY, hF.1.1⟩
      refine ⟨u, rfl, ⟨h5, fun h6 => hF.1.2.1 (hK _ h6 _
        (union_subset_union_left (subset_insert _ _))), fun y hy => ?_⟩, insert_subset huW hF.2⟩
      have h6 := h1 y hy
      rwa [h4, Set.mem_ofPred_eq, hq2 y hy _ x₀ h5 y hy rfl] at h6
    · exfalso
      obtain ⟨i, hi, h4⟩ := mem_biUnion.mp h3
      obtain ⟨y, hy, rfl⟩ := (hPm i x).mp h4
      have h5 : y = i := by
        by_contra h5
        refine hx (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨?_, h4⟩⟩))
        simpa [x₀] using h5
      subst h5
      refine hF.1.2.1 (hK _ (h1 y hi) _ fun v hv => ?_)
      rw [hq, mem_insert]
      by_cases h6 : v = y
      · subst h6; exact Or.inl (hφY v v hi)
      · refine Or.inr ((hq y _ v).mp ?_)
        rw [hq2 y hi F x₀ hF.1.1 y hi rfl]
        rcases mem_union.mp hv with h7 | h7
        · exact mem_union_left _ h7
        · exact mem_union_right _ (mem_erase.mpr ⟨h6, h7⟩)
  let g₀ : Finset V → k := fun F => crossSign ε' (F.map ψ) G₀ * w (F.map ψ ∪ G₀)
  let c : k := (-1) ^ s * ω G₀
  have hc : c ≠ 0 := mul_ne_zero (by simp) (hω.ne_zero x₀ hx₀)
  refine ⟨restr (res (missing K Y) W) (c⁻¹ • g₀), isChainOn_restr fun F _ hF => ?_, fun F hF => ?_⟩
  · have h1 := (hw _ (right_ne_zero_of_mul (right_ne_zero_of_mul hF))).2
    rw [card_union_of_disjoint (hG₀L.symm.mono_left (map_subset_map.mpr (subset_univ _))), card_map,
      hG₀c] at h1
    omega
  · have hFG : Disjoint (F.map ψ) G₀ := hG₀L.symm.mono_left (map_subset_map.mpr (subset_univ _))
    have h1 : boundary (pullSign ψ ε') (restr (res (missing K Y) W) (c⁻¹ • g₀)) F =
        c⁻¹ * (crossSign ε' (F.map ψ) G₀ * boundary ε' w (F.map ψ ∪ G₀)) := by
      rw [boundary_apply, boundary_apply, mul_sum, mul_sum]
      symm
      refine sum_bij_ne_zero (fun x hx h2 => (hinsert F hF x (mem_compl.mp hx)
        (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h2)))).choose)
        ?_ ?_ ?_ ?_
      · intro x hx h2
        have h3 := (hinsert F hF x (mem_compl.mp hx)
          (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h2)))).choose_spec
        refine mem_compl.mpr fun h4 => mem_compl.mp hx (mem_union_left _ ?_)
        rw [h3.1]; exact mem_map_of_mem ψ h4
      · intro x hx h2 y hy h3 hxy
        have h4 := (hinsert F hF x (mem_compl.mp hx)
          (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h2)))).choose_spec
        have h5 := (hinsert F hF y (mem_compl.mp hy)
          (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h3)))).choose_spec
        rw [h4.1, h5.1, hxy]
      · intro u hu h2
        have h3 : restr (res (missing K Y) W) (c⁻¹ • g₀) (insert u F) ≠ 0 := right_ne_zero_of_mul h2
        have h4 : insert u F ∈ res (missing K Y) W := by
          by_contra h4; exact h3 (restr_notMem h4 _)
        rw [restr_mem h4] at h3
        have h5 : w (insert (ψ u) (F.map ψ ∪ G₀)) ≠ 0 := by
          have := right_ne_zero_of_mul (right_ne_zero_of_mul h3)
          rwa [map_insert, insert_union] at this
        have h6 : ψ u ∈ (F.map ψ ∪ G₀)ᶜ := by
          rw [mem_compl, mem_union, not_or]
          exact ⟨fun h => mem_compl.mp hu (by simpa using h),
            fun h => disjoint_left.mp hG₀L h (hL u)⟩
        have h7 : c⁻¹ * (crossSign ε' (F.map ψ) G₀ * (ε' (ψ u) (F.map ψ ∪ G₀) *
            w (insert (ψ u) (F.map ψ ∪ G₀)))) ≠ 0 :=
          mul_ne_zero (inv_ne_zero hc) (mul_ne_zero (crossSign_ne_zero _ _)
            (mul_ne_zero (hε'.ne _ _ (mem_compl.mp h6)) h5))
        refine ⟨ψ u, h6, h7, ?_⟩
        have := (hinsert F hF (ψ u) (mem_compl.mp h6) h5).choose_spec.1
        exact (Sum.inl_injective this).symm
      · intro x hx h2
        have h3 := (hinsert F hF x (mem_compl.mp hx)
          (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h2)))).choose_spec
        generalize (hinsert F hF x (mem_compl.mp hx)
          (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h2)))).choose = u at h3
        obtain ⟨rfl, h4⟩ := h3
        have h5 : ψ u ∉ F.map ψ := fun h => mem_compl.mp hx (mem_union_left _ h)
        rw [restr_mem h4, Pi.smul_apply, smul_eq_mul]
        simp only [g₀, map_insert, insert_union]
        rw [crossSign_insert_left h5]
        change _ * (_ * (ε' (ψ u) (F.map ψ ∪ G₀) * w (insert (ψ u) (F.map ψ ∪ G₀)))) = _
        have h6 : ε' (ψ u) (F.map ψ ∪ G₀) = ε' (ψ u) (F.map ψ) * ε' (ψ u) G₀ := sg_union hFG _
        rw [h6]
        change _ = ε' (ψ u) (F.map ψ) * _
        ring
    obtain ⟨e1, e2⟩ := hcut F G₀ hG₀L
    have h2 : boundary ε' w (F.map ψ ∪ G₀) =
        crossSign ε' (F.map ψ) G₀ * ((-1) ^ #F * (z F * ω G₀)) := by
      rw [hwζ, hζ, cross, e1, e2, hζ', hbz, hz', h0 F hF, zero_mul, zero_add, card_map]
    have h3 : crossSign ε' (F.map ψ) G₀ * crossSign ε' (F.map ψ) G₀ = 1 := by
      rw [crossSign, ← prod_mul_distrib]; exact prod_eq_one fun a _ => sg_sq a _
    rw [h1, h2, ← mul_assoc (crossSign _ _ _), h3, one_mul]
    by_cases h4 : z F = 0
    · simp [h4]
    · rw [(hz F h4).2]
      have : (-1 : k) ^ s * (z F * ω G₀) = c * z F := by simp only [c]; ring
      rw [this, inv_mul_cancel_left₀ hc]

end ToleranceOneLeray
