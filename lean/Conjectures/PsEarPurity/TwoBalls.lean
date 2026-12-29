import Conjectures.PsEarPurity.TwoBlocks

/-!
# Exactly two balls: the structural reduction

For two balls after the initial sphere, either an explicit pure multicomplex with three boxes
exists, or the h-polynomial has one of the numerical forms collected in `Profile`.
-/

namespace PsEarPurity

open Finset Polynomial

/-- The number of members of a list that are at most `k`. -/
def cnt (k : ℕ) (l : List ℕ) : ℕ := l.countP (· ≤ k)

/-- The numerical data left by the structural argument. The first core has `a` vertices. The other
blocks of the sphere have sizes `bp` and the first entries of `l`, and the boundary blocks of the
first ball have sizes `q`, `cp` and the second entries of `l`. The second core has `u` vertices, and
its boundary blocks have the sizes in `D`. -/
structure Profile (d m a bp cp q u : ℕ) (l : List (ℕ × ℕ)) (D : List ℕ) : Prop where
  a_pos : 0 < a
  cp_pos : 0 < cp
  cp_le : cp ≤ bp
  q_pos : 0 < q
  pairs : ∀ x ∈ l, 0 < x.2 ∧ x.2 ≤ x.1 ∧ 2 ≤ x.1
  D_pos : ∀ x ∈ D, 0 < x
  length_l : l.length + 2 = m
  length_D : D.length = m
  sum_b : a + (bp + (l.map Prod.fst).sum) = d + m
  sum_c : a + (q + (cp + (l.map Prod.snd).sum)) = d + m
  sum_D : u + D.sum = d + m
  core : cp < bp ∧ u = a + cp ∧ (∀ k, cnt k ((bp - cp) :: l.map Prod.snd) ≤ cnt k D) ∨
    cp = bp ∧ u = bp ∧ (∀ k, cnt k (l.map Prod.fst) ≤ cnt k D) ∧
      ∀ K, ∑ k ∈ range K, (cnt k (q :: l.map Prod.snd) - cnt k D) ≤ a

/-- The h-polynomial with the given numerical data. -/
noncomputable def profilePoly (a bp cp q u : ℕ) (l : List (ℕ × ℕ)) (D : List ℕ) : ℤ[X] :=
  br a * (br bp * ((l.map Prod.fst).map br).prod) +
    X ^ a * (br q * (br cp * ((l.map Prod.snd).map br).prod)) + X ^ u * (D.map br).prod

variable {V : Type*} [DecidableEq V]

theorem cnt_toList {ι : Type*} (S : Finset ι) (g : ι → ℕ) (k : ℕ) :
    cnt k (S.toList.map g) = #{i ∈ S | g i ≤ k} := by
  rw [cnt, List.countP_map]
  change S.toList.countP (fun i => decide (g i ≤ k)) = _
  rw [← Multiset.coe_countP, coe_toList, Multiset.countP_eq_card_filter]
  rfl

theorem cnt_cons_toList {ι : Type*} [DecidableEq ι] {S : Finset ι} {p : ι} (hp : p ∉ S)
    (g : ι → ℕ) (k : ℕ) : cnt k (g p :: S.toList.map g) = #{i ∈ insert p S | g i ≤ k} := by
  have h1 := cnt_toList S g k
  rw [cnt] at h1 ⊢
  rw [List.countP_cons, h1, filter_insert]
  split_ifs with h2 h3 h3
  · rw [card_insert_of_notMem (by simp [hp])]
  · simp_all
  · simp_all
  · rfl

theorem cnt_blocks {L : List (Finset V)} (h : Blocks L) (k : ℕ) :
    cnt k (L.map fun B => #B) = #{D ∈ L.toFinset | #D ≤ k} := by
  rw [← cnt_toList]
  exact ((List.toFinset_toList h.nodup).map _).symm.countP_eq _

/-- Capacities of boxes that contain different blocks satisfy the counting inequalities. -/
theorem cnt_le_of_injOn {ι : Type*} {L : List (Finset V)} (h : Blocks L) (S : Finset ι)
    (g : ι → ℕ) (f : ι → Finset V) (hf : ∀ i ∈ S, f i ∈ L) (hinj : Set.InjOn f S)
    (hg : ∀ i ∈ S, #(f i) ≤ g i) (k : ℕ) :
    #{i ∈ S | g i ≤ k} ≤ cnt k (L.map fun B => #B) := by
  rw [cnt_blocks h]
  refine card_le_card_of_injOn f (fun i hi => ?_)
    (hinj.mono fun i hi => (mem_filter.1 hi).1)
  have hi := mem_filter.1 hi
  exact mem_filter.2 ⟨List.mem_toFinset.2 (hf i hi.1), (hg i hi.1).trans hi.2⟩

/-- If different blocks `f i` fit into `A ∪ E i`, the shortage of the capacities `|E i|` is at most
`|A|`. -/
theorem sum_shortage_le {ι : Type*} [DecidableEq ι] {L : List (Finset V)} (h : Blocks L)
    (S : Finset ι) (E : ι → Finset V) (A : Finset V) (f : ι → Finset V) (hf : ∀ i ∈ S, f i ∈ L)
    (hinj : Set.InjOn f S) (hE : ∀ i ∈ S, f i ⊆ A ∪ E i) (K : ℕ) :
    ∑ k ∈ range K, (#{i ∈ S | #(E i) ≤ k} - cnt k (L.map fun B => #B)) ≤ #A := by
  have h1 : ∀ k ∈ range K, #{i ∈ S | #(E i) ≤ k} - cnt k (L.map fun B => #B) ≤
      ∑ i ∈ S, if #(E i) ≤ k ∧ k < #(f i) then 1 else 0 := by
    intro k _
    rw [tsub_le_iff_right, ← card_filter]
    have h2 := cnt_le_of_injOn h S (fun i => #(f i)) f hf hinj (fun _ _ => le_rfl) k
    have h3 : {i ∈ S | #(E i) ≤ k} ⊆
        {i ∈ S | #(E i) ≤ k ∧ k < #(f i)} ∪ {i ∈ S | #(f i) ≤ k} := by
      intro i hi
      simp only [mem_filter, mem_union] at hi ⊢
      rcases lt_or_ge k #(f i) with h4 | h4
      · exact Or.inl ⟨hi.1, hi.2, h4⟩
      · exact Or.inr ⟨hi.1, h4⟩
    have := (card_le_card h3).trans (card_union_le _ _)
    omega
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  have h4 : ∀ i ∈ S, (∑ k ∈ range K, if #(E i) ≤ k ∧ k < #(f i) then 1 else 0) ≤ #(f i ∩ A) := by
    intro i hi
    rw [← card_filter]
    have h5 : {k ∈ range K | #(E i) ≤ k ∧ k < #(f i)} ⊆ Ico #(E i) #(f i) := by
      intro k hk
      exact mem_Ico.2 (mem_filter.1 hk).2
    have h6 := card_le_card h5
    rw [Nat.card_Ico] at h6
    have h7 : f i ⊆ (f i ∩ A) ∪ E i := by
      intro x hx
      rcases mem_union.1 (hE i hi hx) with h | h
      · exact mem_union_left _ (mem_inter.2 ⟨hx, h⟩)
      · exact mem_union_right _ h
    have h8 := (card_le_card h7).trans (card_union_le _ _)
    omega
  refine (sum_le_sum h4).trans ?_
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  · intro i hi j hj hij
    refine ((h.eq_or_disj (hf i hi) (hf j hj) fun e => hij (hinj hi hj e)).mono_left
      inter_subset_left).mono_right inter_subset_left

/-- Separate two of the factors of a product over a finite type. -/
@[to_additive]
theorem prod_split {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] {i j : ι}
    (hij : i ≠ j) (f : ι → M) :
    ∏ k, f k = f i * (f j * (((univ.erase i).erase j).toList.map f).prod) := by
  rw [prod_map_toList, mul_prod_erase _ f (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    mul_prod_erase _ f (mem_univ i)]

section Main

variable {W : Finset V} {L0 : List (Finset V)} {d : ℕ} {A U : Finset V}
  {CL DL : List (Finset V)}

/-- The faces of the sphere and the first ball. -/
theorem notMem_first_iff (h0 : Blocks L0) (hW0 : verts L0 = W) (hB : Blocks (A :: CL))
    (hW : verts (A :: CL) = W) {N : Finset V} (hN : N ⊆ W) :
    N ∉ joinBoundaries L0 ∪ ball A CL ↔ (∃ B ∈ L0, B ⊆ N) ∧ ∃ C ∈ CL, C ⊆ N := by
  rw [mem_union, mem_joinBoundaries h0, mem_ball hB, hW0, hW]
  push Not
  exact ⟨fun h => ⟨h.1 hN, h.2 hN⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

/-- Three nested boxes for the case in which the second core is `A ∪ C_0`. -/
theorem pure_of_three_boxes {H : ℤ[X]} {h : ℕ → ℤ} {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι)
    (b c e : ι → ℕ) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (he : ∀ i, 0 < e i)
    (hcb : ∀ i, i ≠ A → c i ≤ b i) (hec : ∀ i, i ≠ A → e i ≤ c i)
    (hbs : ∑ i, b i = d + Fintype.card ι) (hcs : b A + ∑ i, c i = d + Fintype.card ι)
    (hes : b A + c A + ∑ i, e i = d + Fintype.card ι)
    (hH : H = ∏ i, br (b i) + X ^ b A * ∏ i, br (c i) + X ^ (b A + c A) * ∏ i, br (e i))
    (hh : ∀ j ≤ d, h j = H.coeff j) : IsPureOSequence d h := by
  let c' : ι → ℕ := fun i => if i = A then b A + c i else c i
  let e' : ι → ℕ := fun i => if i = A then b A + c A + e i else e i
  have hcA : c' A = b A + c A := ite_eq_left rfl
  have heA : e' A = b A + c A + e A := ite_eq_left rfl
  have hc' : ∀ i, i ≠ A → c' i = c i := fun i hi => ite_eq_right hi
  have he' : ∀ i, i ≠ A → e' i = e i := fun i hi => ite_eq_right hi
  have hsum : ∀ (f : ι → ℕ) (x : ℕ), ∑ i, (if i = A then x + f i else f i) = x + ∑ i, f i := by
    intro f x
    rw [← add_sum_erase univ _ (mem_univ A), ← add_sum_erase univ f (mem_univ A),
      ite_eq_left rfl, add_assoc]
    congr 2
    exact sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
  have hprod : ∀ (f g : ι → ℕ), (∀ i, i ≠ A → g i = f i) →
      br (f A) * ∏ j ∈ univ.erase A, br (g j) = ∏ i, br (f i) := by
    intro f g hfg
    rw [← mul_prod_erase univ (fun i => br (f i)) (mem_univ A)]
    congr 1
    exact prod_congr rfl fun i hi => by rw [hfg i (ne_of_mem_erase hi)]
  have key : ∀ v : ι → ℕ, (∃ x ∈ ({b, c', e'} : Set (ι → ℕ)), v ∈ box x) ↔
      v ∈ box b ∨ v ∈ box c' ∨ v ∈ box e' := by simp
  refine (isPure_of_boxes (M := box b ∪ (box c' ∪ box e')) {b, c', e'} ⟨b, by simp⟩
    (fun v => by rw [key, mem_union, mem_union]) ?_).isPureOSequence fun j hj => ?_
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hb, hbs⟩
    · refine ⟨fun i => ?_, (hsum c _).trans hcs⟩
      by_cases hi : i = A
      · rw [hi, hcA]
        exact Nat.add_pos_left (hb A) _
      · rw [hc' i hi]
        exact hc i
    · refine ⟨fun i => ?_, (hsum e _).trans hes⟩
      by_cases hi : i = A
      · rw [hi, heA]
        exact Nat.add_pos_right _ (he A)
      · rw [he' i hi]
        exact he i
  · rw [hh j hj, hH]
    congr 1
    have h1 : box b ∪ (box c' ∪ box e') =
        box b ∪ ({v ∈ box c' | b A ≤ v A} ∪ {v ∈ box e' | b A + c A ≤ v A}) := by
      ext v
      simp only [mem_union, mem_filter]
      constructor
      · rintro (hv | hv | hv)
        · exact Or.inl hv
        · by_cases h2 : b A ≤ v A
          · exact Or.inr (Or.inl ⟨hv, h2⟩)
          · refine Or.inl (mem_box.2 fun i => ?_)
            by_cases hi : i = A
            · subst hi
              exact not_le.1 h2
            · exact ((mem_box.1 hv i).trans_eq (hc' i hi)).trans_le (hcb i hi)
        · by_cases h2 : b A + c A ≤ v A
          · exact Or.inr (Or.inr ⟨hv, h2⟩)
          · have h3 : ∀ i, i ≠ A → v i < c i := fun i hi =>
              ((mem_box.1 hv i).trans_eq (he' i hi)).trans_le (hec i hi)
            by_cases h4 : b A ≤ v A
            · refine Or.inr (Or.inl ⟨mem_box.2 fun i => ?_, h4⟩)
              by_cases hi : i = A
              · subst hi
                rw [hcA]
                exact not_le.1 h2
              · rw [hc' i hi]
                exact h3 i hi
            · refine Or.inl (mem_box.2 fun i => ?_)
              by_cases hi : i = A
              · subst hi
                exact not_le.1 h4
              · exact (h3 i hi).trans_le (hcb i hi)
      · tauto
    have h2 : Disjoint {v ∈ box c' | b A ≤ v A} {v ∈ box e' | b A + c A ≤ v A} := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      have h3 := mem_box.1 (mem_filter.1 hv).1 A
      rw [hcA] at h3
      exact absurd (mem_filter.1 hv').2 (not_le.2 h3)
    rw [h1, gf_union, gf_union h2, gf_box, gf_box_ge hcA, gf_box_ge heA, hprod c c' hc',
      hprod e e' he', add_assoc]
    rw [disjoint_union_right, Finset.disjoint_left, Finset.disjoint_left]
    constructor <;>
    · intro v hv hv'
      have h3 := mem_box.1 hv A
      have h4 := (mem_filter.1 hv').2
      omega

/-- **The structural reduction for two balls.** Either the h-vector is a pure O-sequence, or the
h-polynomial has the form of a numerical profile. -/
theorem two_balls_cases {Q : Finset (Finset V) → Prop} {Δ : Finset (Finset V)}
    (h : Ears W L0 Q 2 Δ) (h0 : Blocks L0) (hW0 : verts L0 = W) (hd : #W = d + L0.length)
    (hv : W ⊆ vertices Δ) :
    IsPureOSequence d (hVector d Δ) ∨ ∃ a bp cp q u l D,
      Profile d L0.length a bp cp q u l D ∧ hPoly d Δ = profilePoly a bp cp q u l D := by
  have hcard := h.card_le h0 hW0 hd
  obtain _ | @⟨_, _, U, DL, h, hBU, hWU, hlU, hbdU, -⟩ := h
  obtain _ | @⟨_, _, A, CL, h, hBA, hWA, hlA, hbdA, -⟩ := h
  obtain _ | _ := h
  have hAbd : join (simplexBoundary A) (joinBoundaries CL) ⊆ joinBoundaries L0 := fun s hs => by
    rw [mem_ballBoundary hBA] at hs
    exact (hbdA s hs.1).2 hs.2
  have hA : A ∈ L0 := core_mem_of_boundary h0 hW0 hBA hWA (core_notMem hBA hbdA) hAbd
  obtain ⟨e, he⟩ := exists_matching_of_boundary h0 hW0 hBA hWA hlA hA hAbd
  have hnf := fun N hN => notMem_first_iff (N := N) h0 hW0 hBA hWA hN
  -- the h-polynomial
  have hpoly : hPoly d (joinBoundaries L0 ∪ ball A CL ∪ ball U DL) =
      ∏ i : Var L0, br #i.1 + X ^ #A * ∏ i : Var L0, br #(e i).1 +
        X ^ #U * (DL.map fun B => br #B).prod := by
    rw [hPoly_step hBU hWU hlU hd hbdU, hPoly_step hBA hWA hlA hd hbdA, hPoly_sphere h0 hW0 hd,
      prod_var h0 fun B => br #B, e.prod_comp fun C : Var CL => br #C.1,
      prod_var hBA.tail fun B => br #B]
  have hcoeff : ∀ j ≤ d, hVector d (joinBoundaries L0 ∪ ball A CL ∪ ball U DL) j =
      (hPoly d (joinBoundaries L0 ∪ ball A CL ∪ ball U DL)).coeff j := fun j hj =>
    (coeff_hPoly (fun s hs => (hcard s hs).2) hj).symm
  -- if the second boundary lies in the sphere, use the simultaneous construction
  have hsphere : (∀ s ∈ ball U DL, ¬ U ⊆ s → s ∈ joinBoundaries L0) →
      IsPureOSequence d (hVector d (joinBoundaries L0 ∪ ball A CL ∪ ball U DL)) := by
    intro h1
    refine (Ears.step (Ears.step Ears.base hBA hWA hlA hbdA hAbd) hBU hWU hlU hbdU
      fun s hs => ?_).isPureOSequence h0 hW0 hd
    rw [mem_ballBoundary hBU] at hs
    exact h1 s hs.1 hs.2
  have hsub0 : ∀ B ∈ L0, B ⊆ W := fun B hB => hW0 ▸ subset_verts hB
  have hAW : A ⊆ W := hsub0 A hA
  have hsubC : ∀ i, (e i).1 ⊆ W := fun i => by
    rw [← hWA]
    exact (subset_verts (List.mem_toFinset.1 (e i).2)).trans subset_union_right
  have hAC : ∀ i, Disjoint A (e i).1 := fun i => hBA.disj (List.mem_toFinset.1 (e i).2)
  have hCne : ∀ i, (e i).1.Nonempty := fun i => hBA.tail.1 _ (List.mem_toFinset.1 (e i).2)
  have hCC : ∀ i j x, x ∈ (e i).1 → x ∈ (e j).1 → i = j := fun i j x hi hj =>
    e.injective (Subtype.ext (hBA.tail.eq_of_mem (List.mem_toFinset.1 (e i).2)
      (List.mem_toFinset.1 (e j).2) hi hj))
  have hBB : ∀ (i j : Var L0) (x : V), x ∈ i.1 → x ∈ j.1 → i = j := fun i j x hi hj =>
    Subtype.ext (h0.eq_of_mem (List.mem_toFinset.1 i.2) (List.mem_toFinset.1 j.2) hi hj)
  have hDne : ∀ D ∈ DL, D.Nonempty := hBU.tail.1
  have hUD : ∀ D ∈ DL, Disjoint U D := fun D hD => hBU.disj hD
  -- every nonface of the first two pieces not containing `U` contains a boundary block
  have hex : ∀ N ⊆ W, N ∉ joinBoundaries L0 ∪ ball A CL → ¬ U ⊆ N → ∃ D ∈ DL, D ⊆ N :=
    fun N hN h1 h2 => exists_block_subset hBU hWU hbdU hN h1 h2
  have hAnf : ∀ i, A ∪ (e i).1 ∉ joinBoundaries L0 ∪ ball A CL := fun i =>
    (hnf _ (union_subset hAW (hsubC i))).2 ⟨⟨A, hA, subset_union_left⟩,
      ⟨_, List.mem_toFinset.1 (e i).2, subset_union_right⟩⟩
  have hBnf : ∀ i : Var L0, i.1 ≠ A → i.1 ∉ joinBoundaries L0 ∪ ball A CL := fun i hi =>
    (hnf _ (hsub0 _ (List.mem_toFinset.1 i.2))).2 ⟨⟨i.1, List.mem_toFinset.1 i.2, Subset.rfl⟩,
      ⟨_, List.mem_toFinset.1 (e i).2, he i hi⟩⟩
  let α : Var L0 := ⟨A, List.mem_toFinset.2 hA⟩
  have hne : ∀ i : Var L0, i.1 ≠ A ↔ i ≠ α := fun i =>
    ⟨fun h e => h (e ▸ rfl), fun h e => h (Subtype.ext e)⟩
  have hUW : U ⊆ W := hWU ▸ subset_union_left
  -- the two possible cores
  have hcore : (∃ i, U = A ∪ (e i).1) ∨ ∃ i : Var L0, i.1 ≠ A ∧ U = i.1 := by
    obtain ⟨⟨B, hB, hBU'⟩, C, hC, hCU⟩ := (hnf U hUW).1 (core_notMem hBU hbdU)
    obtain ⟨i, hi⟩ := e.surjective ⟨C, List.mem_toFinset.2 hC⟩
    have hiC : (e i).1 = C := by rw [hi]
    by_cases hBA' : B = A
    · refine Or.inl ⟨i, (core_eq hBU hbdU (union_subset (hBA' ▸ hBU') (hiC ▸ hCU)) ?_).symm⟩
      exact hAnf i
    · refine Or.inr ⟨⟨B, List.mem_toFinset.2 hB⟩, hBA', (core_eq hBU hbdU hBU' ?_).symm⟩
      exact hBnf ⟨B, List.mem_toFinset.2 hB⟩ hBA'
  have hsumB : ∑ i : Var L0, #i.1 = d + L0.length := by rw [card_blocks_sum h0 hW0, hd]
  have hsumC : #A + ∑ i : Var L0, #(e i).1 = d + L0.length := by
    rw [e.sum_comp fun C : Var CL => #C.1, sum_var hBA.tail fun C => #C, ← card_verts_sum hBA.tail,
      ← hd, ← hWA, verts_cons, card_union_of_disjoint hBA.disj_verts]
  have hsumD : #U + (DL.map fun D => #D).sum = d + L0.length := by
    rw [← card_verts_sum hBU.tail, ← hd, ← hWU, verts_cons, card_union_of_disjoint hBU.disj_verts]
  -- a block with one vertex is the first or the second core
  have htwo : ∀ i : Var L0, i.1 ≠ A → i.1 ≠ U → (∃ D ∈ DL, D ⊆ i.1) → 2 ≤ #i.1 := by
    rintro i hi hiU ⟨D, hD, hDi⟩
    have h1 : 0 < #i.1 := (h0.1 _ (List.mem_toFinset.1 i.2)).card_pos
    by_contra hlt
    obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : #i.1 = 1)
    have hDx : D = {x} := by
      rw [hx] at hDi
      exact (subset_singleton_iff.1 hDi).resolve_left (hDne D hD).ne_empty
    have h2 := hv (hsub0 _ (List.mem_toFinset.1 i.2) (hx ▸ mem_singleton_self x))
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.1 h2
    have hxs : {x} ⊆ s := singleton_subset_iff.2 hxs
    have hCx : (e i).1 ⊆ {x} := hx ▸ he i hi
    rcases mem_union.1 hs with hs | hs
    · rcases mem_union.1 hs with hs | hs
      · exact ((mem_joinBoundaries h0).1 hs).2 _ (List.mem_toFinset.1 i.2) (hx ▸ hxs)
      · exact ((mem_ball hBA).1 hs).2 _ (List.mem_toFinset.1 (e i).2) (hCx.trans hxs)
    · exact ((mem_ball hBU).1 hs).2 D hD (hDx ▸ hxs)
  rcases hcore with ⟨p, hU⟩ | ⟨p, hpA, hU⟩
  · have hUc : #U = #A + #(e p).1 := by rw [hU, card_union_of_disjoint (hAC p)]
    -- boundary blocks inside the blocks `C_i`
    have hCi : ∀ i, i ≠ p → ∃ D ∈ DL, D ⊆ (e i).1 := by
      intro i hi
      obtain ⟨D, hD, hDs⟩ := hex _ (union_subset hAW (hsubC i)) (hAnf i) fun h1 => by
        obtain ⟨x, hx⟩ := hCne p
        rcases mem_union.1 (h1 (hU ▸ mem_union_right _ hx)) with h2 | h2
        · exact Finset.disjoint_left.1 (hAC p) h2 hx
        · exact hi (hCC _ _ x h2 hx)
      refine ⟨D, hD, fun x hx => (mem_union.1 (hDs hx)).resolve_left fun h2 => ?_⟩
      exact Finset.disjoint_left.1 (hUD D hD) (hU ▸ mem_union_left _ h2) hx
    by_cases hpA : p = α
    · -- three nested boxes
      left
      obtain ⟨f, hf⟩ := exists_matching (L0 := CL) (L := DL) hBA.tail hBU.tail (hlU.trans hlA.symm)
        (e p).1 fun C hC hne' => by
          obtain ⟨i, hi⟩ := e.surjective ⟨C, List.mem_toFinset.2 hC⟩
          have hiC : (e i).1 = C := by rw [hi]
          rw [← hiC]
          exact hCi i fun h1 => hne' (by rw [← hiC, h1])
      refine pure_of_three_boxes (H := hPoly d (joinBoundaries L0 ∪ ball A CL ∪ ball U DL)) α
        (fun i => #i.1) (fun i => #(e i).1) (fun i => #(f (e i)).1)
        (fun i => (h0.1 _ (List.mem_toFinset.1 i.2)).card_pos) (fun i => (hCne i).card_pos)
        (fun i => (hDne _ (List.mem_toFinset.1 (f (e i)).2)).card_pos)
        (fun i hi => card_le_card (he i ((hne i).2 hi)))
        (fun i hi => card_le_card (hf (e i) fun h1 =>
          hi (hpA ▸ e.injective (Subtype.ext h1)))) ?_ ?_ ?_ ?_ hcoeff
      · rw [hsumB, card_var h0]
      · rw [card_var h0]
        exact hsumC
      · rw [card_var h0, ← hsumD, hUc, hpA, e.sum_comp fun C => #(f C).1,
          f.sum_comp fun D : Var DL => #D.1,
          sum_var hBU.tail fun D => #D]
      · rw [hpoly, hUc, hpA, e.prod_comp fun C => br #(f C).1,
          f.prod_comp fun D : Var DL => br #D.1,
          prod_var hBU.tail fun D => br #D]
    · -- nested second core
      right
      have hpA' : p.1 ≠ A := (hne p).2 hpA
      have hlt : #(e p).1 < #p.1 := by
        refine card_lt_card ((he p hpA').ssubset_of_ne fun h1 => ?_)
        have h2 := core_eq hBU hbdU (N := p.1) (by rw [← h1, hU]; exact subset_union_right)
          (hBnf p hpA')
        obtain ⟨x, hx⟩ := hBA.head
        exact hpA' (h0.eq_of_mem (List.mem_toFinset.1 p.2) hA
          (h2 ▸ hU ▸ mem_union_left _ hx) hx)
      have hBp : ∃ D ∈ DL, D ⊆ p.1 \ (e p).1 := by
        obtain ⟨D, hD, hDs⟩ := hex _ (hsub0 _ (List.mem_toFinset.1 p.2)) (hBnf p hpA') fun h1 => by
          obtain ⟨x, hx⟩ := hBA.head
          exact hpA' (h0.eq_of_mem (List.mem_toFinset.1 p.2) hA
            (h1 (hU ▸ mem_union_left _ hx)) hx)
        refine ⟨D, hD, fun x hx => mem_sdiff.2 ⟨hDs hx, fun h2 => ?_⟩⟩
        exact Finset.disjoint_left.1 (hUD D hD) (hU ▸ mem_union_right _ h2) hx
      have hsel : ∀ i : Var L0, ∃ D ∈ DL, D ⊆ if i = p then p.1 \ (e p).1 else (e i).1 := by
        intro i
        split_ifs with hi
        · exact hBp
        · exact hCi i hi
      choose f hfD hfs using hsel
      let O := (univ.erase α).erase p
      have hpO : p ∉ O := notMem_erase p _
      have hOp : ∀ i ∈ O, i ≠ p := fun i hi => ne_of_mem_erase hi
      have hOA : ∀ i ∈ O, i.1 ≠ A := fun i hi =>
        (hne i).2 (ne_of_mem_erase (mem_of_mem_erase hi))
      have hfB : ∀ i : Var L0, i.1 ≠ A → f i ⊆ i.1 := by
        intro i hi
        have h1 := hfs i
        split_ifs at h1 with hip
        · exact hip ▸ h1.trans sdiff_subset
        · exact h1.trans (he i hi)
      have hinj : Set.InjOn f (insert p O : Finset _) := by
        intro i hi j hj hij
        have h1 : ∀ i ∈ insert p O, i.1 ≠ A := fun i hi => by
          rcases mem_insert.1 hi with rfl | hi
          · exact hpA'
          · exact hOA i hi
        obtain ⟨x, hx⟩ := hDne _ (hfD i)
        exact hBB i j x (hfB i (h1 i hi) hx) (hfB j (h1 j hj) (hij ▸ hx))
      refine ⟨#A, #p.1, #(e p).1, #(e α).1, #U, O.toList.map fun i => (#i.1, #(e i).1),
        DL.map fun D => #D, ⟨hBA.head.card_pos, (hCne p).card_pos, hlt.le, (hCne α).card_pos,
        ?_, ?_, ?_, ?_, ?_, ?_, hsumD, Or.inl ⟨hlt, hUc, fun k => ?_⟩⟩, ?_⟩
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have hi := mem_toList.1 hi
        refine ⟨(hCne i).card_pos, card_le_card (he i (hOA i hi)), htwo i (hOA i hi) ?_
          ⟨f i, hfD i, hfB i (hOA i hi)⟩⟩
        intro h1
        obtain ⟨x, hx⟩ := hBA.head
        exact hOA i hi (h0.eq_of_mem (List.mem_toFinset.1 i.2) hA
          (h1 ▸ hU ▸ mem_union_left _ hx) hx)
      · intro x hx
        obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hx
        exact (hDne D hD).card_pos
      · have h1 := card_var h0
        have h2 : #O + 2 = Fintype.card (Var L0) := by
          have h3 := card_erase_add_one (mem_erase.2 ⟨hpA, mem_univ p⟩)
          have h4 := card_erase_add_one (mem_univ α)
          rw [← card_univ]
          change #((univ.erase α).erase p) + 2 = _
          omega
        rw [List.length_map, length_toList, h2, h1]
      · rw [List.length_map, hlU]
      · rw [List.map_map, ← hsumB]
        exact (sum_split (Ne.symm hpA) fun i : Var L0 => #i.1).symm
      · rw [List.map_map, ← hsumC]
        exact congrArg _ (sum_split (Ne.symm hpA) fun i : Var L0 => #(e i).1).symm
      · have h1 := cnt_cons_toList hpO (fun i => if i = p then #p.1 - #(e p).1 else #(e i).1) k
        have h2 : O.toList.map (fun i => if i = p then #p.1 - #(e p).1 else #(e i).1) =
            O.toList.map fun i => #(e i).1 :=
          List.map_congr_left fun i hi => ite_eq_right (hOp i (mem_toList.1 hi))
        rw [h2, ite_eq_left rfl] at h1
        rw [List.map_map]
        refine h1.trans_le (cnt_le_of_injOn hBU.tail _ _ f (fun i _ => hfD i) hinj
          (fun i _ => ?_) k)
        have h3 := card_le_card (hfs i)
        split_ifs at h3 ⊢ with hi
        · rwa [card_sdiff_of_subset (he p hpA')] at h3
        · exact h3
      · rw [hpoly, profilePoly, prod_split (Ne.symm hpA), prod_split (Ne.symm hpA)]
        simp only [List.map_map]
        rfl
  · -- the second core is a block of the sphere
    have hpα : p ≠ α := (hne p).1 hpA
    have hAp : Disjoint A p.1 := h0.eq_or_disj hA (List.mem_toFinset.1 p.2) (Ne.symm hpA)
    have hBi : ∀ i : Var L0, i.1 ≠ A → i ≠ p → ∃ D ∈ DL, D ⊆ i.1 := by
      intro i hi hip
      refine hex _ (hsub0 _ (List.mem_toFinset.1 i.2)) (hBnf i hi) fun h1 => ?_
      obtain ⟨x, hx⟩ := h0.1 _ (List.mem_toFinset.1 p.2)
      exact hip (hBB i p x (h1 (hU ▸ hx)) hx)
    by_cases hDA : ∃ D ∈ DL, D ⊆ A
    · left
      refine hsphere fun s hs hUs => ?_
      rw [mem_ball hBU, hWU] at hs
      refine (mem_joinBoundaries h0).2 ⟨hW0 ▸ hs.1, fun B hB hBs => ?_⟩
      have key : ∃ D ∈ DL, D ⊆ B := by
        by_cases hBA' : B = A
        · exact hBA' ▸ hDA
        · refine hBi ⟨B, List.mem_toFinset.2 hB⟩ hBA' fun h1 => hUs ?_
          rw [hU, ← h1]
          exact hBs
      obtain ⟨D, hD, hDB⟩ := key
      exact hs.2 D hD (hDB.trans hBs)
    · right
      have hCp : (e p).1 = p.1 := by
        by_contra hCp
        have hCs := (he p hpA).ssubset_of_ne hCp
        obtain ⟨D, hD, hDs⟩ := hex _ (union_subset hAW (hsubC p)) (hAnf p) fun h1 => by
          refine hCs.2 fun x hx => (mem_union.1 (h1 (hU ▸ hx))).resolve_left fun h2 => ?_
          exact Finset.disjoint_left.1 hAp h2 hx
        refine hDA ⟨D, hD, fun x hx => (mem_union.1 (hDs hx)).resolve_right fun h2 => ?_⟩
        exact Finset.disjoint_left.1 (hUD D hD) (hU ▸ he p hpA h2) hx
      have hsel : ∀ i : Var L0, i ≠ p → ∃ D ∈ DL, D ⊆ A ∪ (e i).1 := by
        intro i hi
        refine hex _ (union_subset hAW (hsubC i)) (hAnf i) fun h1 => ?_
        obtain ⟨x, hx⟩ := hCne p
        rcases mem_union.1 (h1 (hU ▸ hCp ▸ hx)) with h2 | h2
        · exact Finset.disjoint_left.1 (hAC p) h2 hx
        · exact hi (hCC _ _ x h2 hx)
      choose! f hfD hfs using hsel
      choose! g hgD hgs using hBi
      let O := (univ.erase α).erase p
      have hαO : α ∉ O := fun h1 => notMem_erase α univ (mem_of_mem_erase h1)
      have hOp : ∀ i ∈ O, i ≠ p := fun i hi => ne_of_mem_erase hi
      have hOA : ∀ i ∈ O, i.1 ≠ A := fun i hi =>
        (hne i).2 (ne_of_mem_erase (mem_of_mem_erase hi))
      have hαOp : ∀ i ∈ insert α O, i ≠ p := fun i hi => by
        rcases mem_insert.1 hi with rfl | hi
        · exact Ne.symm hpα
        · exact hOp i hi
      have hinjg : Set.InjOn g O := by
        intro i hi j hj hij
        obtain ⟨x, hx⟩ := hDne _ (hgD i (hOA i hi) (hOp i hi))
        exact hBB i j x (hgs i (hOA i hi) (hOp i hi) hx)
          (hgs j (hOA j hj) (hOp j hj) (hij ▸ hx))
      have hinjf : Set.InjOn f (insert α O : Finset _) := by
        intro i hi j hj hij
        have hi := hαOp i hi
        have hj := hαOp j hj
        obtain ⟨x, hx, hxA⟩ := not_subset.1 fun h1 => hDA ⟨_, hfD i hi, h1⟩
        exact hCC i j x ((mem_union.1 (hfs i hi hx)).resolve_left hxA)
          ((mem_union.1 (hfs j hj (hij ▸ hx))).resolve_left hxA)
      refine ⟨#A, #p.1, #(e p).1, #(e α).1, #U, O.toList.map fun i => (#i.1, #(e i).1),
        DL.map fun D => #D, ⟨hBA.head.card_pos, (hCne p).card_pos, card_le_card (he p hpA),
        (hCne α).card_pos, ?_, ?_, ?_, ?_, ?_, ?_, hsumD,
        Or.inr ⟨by rw [hCp], by rw [hU], fun k => ?_, fun K => ?_⟩⟩, ?_⟩
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have hi := mem_toList.1 hi
        refine ⟨(hCne i).card_pos, card_le_card (he i (hOA i hi)), htwo i (hOA i hi) ?_
          ⟨g i, hgD i (hOA i hi) (hOp i hi), hgs i (hOA i hi) (hOp i hi)⟩⟩
        exact fun h1 => hOp i hi (Subtype.ext (h1.trans hU))
      · intro x hx
        obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hx
        exact (hDne D hD).card_pos
      · have h1 := card_var h0
        have h2 : #O + 2 = Fintype.card (Var L0) := by
          have h3 := card_erase_add_one (mem_erase.2 ⟨hpα, mem_univ p⟩)
          have h4 := card_erase_add_one (mem_univ α)
          rw [← card_univ]
          change #((univ.erase α).erase p) + 2 = _
          omega
        rw [List.length_map, length_toList, h2, h1]
      · rw [List.length_map, hlU]
      · rw [List.map_map, ← hsumB]
        exact (sum_split (Ne.symm hpα) fun i : Var L0 => #i.1).symm
      · rw [List.map_map, ← hsumC]
        exact congrArg _ (sum_split (Ne.symm hpα) fun i : Var L0 => #(e i).1).symm
      · rw [List.map_map]
        refine (cnt_toList O (fun i => #i.1) k).trans_le (cnt_le_of_injOn hBU.tail _ _ g
          (fun i hi => hgD i (hOA i hi) (hOp i hi)) hinjg (fun i hi => ?_) k)
        exact card_le_card (hgs i (hOA i hi) (hOp i hi))
      · rw [List.map_map]
        have h1 := sum_shortage_le hBU.tail (insert α O) (fun i => (e i).1) A f
          (fun i hi => hfD i (hαOp i hi)) hinjf (fun i hi => hfs i (hαOp i hi)) K
        refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h1
        rw [← cnt_cons_toList hαO (fun i => #(e i).1) k]
        rfl
      · rw [hpoly, profilePoly, prod_split (Ne.symm hpα), prod_split (Ne.symm hpα)]
        simp only [List.map_map]
        rfl

end Main

end PsEarPurity
