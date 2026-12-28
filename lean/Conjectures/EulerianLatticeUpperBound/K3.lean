import Conjectures.EulerianLatticeUpperBound.Complex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The 16-vertex complex

The facets are the images of `{x | x^5 = 1}` and `{0, 1, t, t^2, t^3}` under the affine maps
`x ↦ a x + b` of `𝔽₁₆ = 𝔽₂[t]/(t^4 + t + 1)`.  Field elements are numbers below 16 (bit `i` is the
coefficient of `t^i`), and sets of field elements are bit masks.  The 288 facets are numbered, and
`col v` is the set of facets that contain the vertex `v`, again as a bit mask.  The condition on the
sums over stars and the face numbers are evaluated by the kernel, through a recursion over the
vertices that is proved correct here.
-/

namespace EulerianLatticeUpperBound

open Finset

namespace K3

/-- Product in `𝔽₂[t]/(t^4 + t + 1)`. -/
def times (a b : ℕ) : ℕ :=
  let p := (List.range 4).foldl (fun r i => if b.testBit i then r ^^^ (a <<< i) else r) 0
  [2, 1, 0].foldl (fun r i => if r.testBit (i + 4) then r ^^^ (19 <<< i) else r) p

/-- The fifth roots of unity. -/
def roots : List ℕ := (List.range 16).filter fun x =>
  times (times (times x x) (times x x)) x == 1

/-- The bit mask of the image of a set under `x ↦ a x + b`. -/
def image (s : List ℕ) (a b : ℕ) : ℕ := s.foldl (fun r x => r ||| (1 <<< (times a x ^^^ b))) 0

/-- The images of a set under all maps `x ↦ a x + b` with `a ≠ 0`. -/
def orbit (s : List ℕ) : List ℕ :=
  (List.range 15).flatMap fun a => (List.range 16).map fun b => image s (a + 1) b

/-- The facets, as bit masks in increasing order. -/
def facets : List ℕ :=
  [279, 285, 299, 345, 362, 482, 535, 555, 558, 661, 678, 721, 849, 856, 930, 932, 1095, 1101,
   1110, 1166, 1178, 1208, 1826, 1828, 1921, 2125, 2149, 2164, 2187, 2190, 2217, 2833, 2840, 2882,
   3154, 3156, 3233, 3240, 3364, 3457, 3464, 3608, 3650, 3652, 4142, 4209, 4245, 4262, 4274, 4305,
   4363, 4425, 4426, 4500, 4516, 4528, 4652, 4801, 4929, 4930, 5169, 5196, 5424, 5698, 5700, 5761,
   5889, 5890, 6155, 6158, 6194, 6217, 6220, 6241, 6256, 6278, 6290, 6352, 6724, 6848, 7201, 7425,
   7456, 8221, 8281, 8298, 8305, 8370, 8418, 8476, 8642, 8711, 8792, 8808, 8816, 8837, 8838, 9089,
   9090, 9223, 9229, 9265, 9289, 9313, 9350, 9356, 9362, 9392, 9440, 9608, 9664, 10290, 10380,
   10562, 10625, 10632, 10800, 11009, 11010, 11282, 11778, 11792, 12309, 12330, 12362, 12421,
   12564, 12580, 12824, 12840, 13384, 14468, 16485, 16500, 16523, 16553, 16596, 16616, 16659,
   16836, 16907, 16910, 16915, 16918, 16937, 17000, 17008, 17044, 17096, 17104, 17284, 17422,
   17430, 17434, 17505, 17569, 17632, 17856, 18180, 18304, 18484, 18563, 18705, 18712, 18724,
   18961, 18992, 19476, 19480, 19716, 19720, 20739, 21004, 21128, 21516, 22020, 22144, 22531,
   22562, 22785, 22816, 24856, 24868, 24900, 25864, 25920, 26658, 26690, 26753, 27137, 27168,
   28696, 28706, 28738, 28944, 28960, 29704, 29760, 32839, 32854, 32922, 32952, 32980, 33000,
   33031, 33037, 33046, 33059, 33065, 33128, 33172, 33200, 33220, 33248, 33315, 33480, 33608,
   33848, 33859, 34082, 34096, 34328, 34338, 34340, 34829, 34853, 34857, 34898, 34962, 35024,
   35520, 35592, 35648, 35876, 35880, 36356, 36360, 37400, 37412, 37512, 37905, 37954, 38017,
   38146, 38160, 39428, 39552, 41228, 41284, 41475, 41987, 42001, 42498, 42512, 43020, 43272,
   43328, 45073, 45092, 45185, 45584, 45600, 47108, 47232, 49178, 49189, 49221, 49290, 49426,
   49697, 50241, 50305, 51266, 51330, 53272, 53314, 53384, 53506, 53520, 54336, 54400, 57380,
   57412, 57473, 57857, 57888, 59456, 59520]

/-- The facets are exactly the sets in the two orbits. -/
lemma facets_eq_orbits (m : ℕ) :
    m ∈ facets ↔ m ∈ orbit roots ∨ m ∈ orbit [0, 1, 2, 4, 8] := by
  have h1 : (facets.all fun m => (orbit roots).elem m || (orbit [0, 1, 2, 4, 8]).elem m) = true := by
    decide +kernel
  have h2 : ((orbit roots).all fun m => facets.elem m) = true := by decide +kernel
  have h3 : ((orbit [0, 1, 2, 4, 8]).all fun m => facets.elem m) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.or_eq_true, List.elem_iff] at h1 h2 h3
  exact ⟨h1 m, fun h => h.elim (h2 m) (h3 m)⟩

/-- The incidence columns. -/
def cols : List ℕ :=
  [46630872415893897557473099727739465109018434874133622508440863528085304843565636197071,
   327048744830711048080477934698528956019282527740439067835301641206457100790600123893,
   11656199113549052592568978555369716837445184698809792486459577665172047863472309897027,
   152037879250207116213837347989260724009501031584207593802901759426783050926120378782,
   516527454050199070579647822637405046082056399890865756210334870108821357326375336523,
   66051754358535205861815980831050811148574120847281139139605963369493075547157820392884,
   133143131895642140832172212341896204683473624933775104084178200372450356072297515137080,
   266286279306633559010456459419318942609260834391863930275655703025287601002038993407520,
   728975293391182262413757018530459613117566409738743583011350365020657604702612025407,
   93249060976437294371890866856588355326670732336015985678949279044799105076717657587648,
   2919694778302536425160491540008719194655532758939017072139914705880878055467771691008,
   373015215393307879756241262400788465872314271985207974740859160036408430634010366967808,
   3855012994427032971827981103127598899985228540071003483846767108319895930348400279552,
   493437928267883872342197719974890748504846491099551919125116022704374576643447426383872,
   497323206767011797402436220114383188941099309240277648251035218007154745713562105151488,
   497323236409786642155382247745086329035708581911857194355173326262608748566835166707712]

/-- The facets containing the vertex `v`, as a bit mask of positions in `facets`. -/
def col (v : Fin 16) : ℕ := cols.getD v 0

/-- `S` is contained in the facet number `j`. -/
abbrev Sub (S : Finset (Fin 16)) (j : ℕ) : Prop := ∀ i ∈ S, (col i).testBit j = true

/-- The set of all 288 positions. -/
def allFacets : ℕ := 2 ^ 288 - 1

/-- The faces of the complex: the subsets of the facets. -/
def faces : Finset (Finset (Fin 16)) := {S | ∃ m ∈ facets, ∀ i ∈ S, m.testBit i = true}

lemma facets_length : facets.length = 288 := by decide +kernel

lemma cols_spec : ((List.range 288).all fun j => (List.finRange 16).all fun v =>
    (col v).testBit j == (facets.getD j 0).testBit v) = true := by decide +kernel

lemma mem_faces (S : Finset (Fin 16)) :
    S ∈ faces ↔ ∃ j, allFacets.testBit j = true ∧ Sub S j := by
  have h := cols_spec
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, true_implies, beq_iff_eq] at h
  simp only [faces, mem_filter, mem_univ, true_and, allFacets, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, hS⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    rw [facets_length] at hj
    refine ⟨j, hj, fun i hi => ?_⟩
    rw [h j hj i]
    simpa [List.getD_eq_getElem?_getD, facets_length, hj] using hS i hi
  · rintro ⟨j, hj, hS⟩
    refine ⟨facets.getD j 0, ?_, fun i hi => ?_⟩
    · have hj' : j < facets.length := by rw [facets_length]; exact hj
      have : facets.getD j 0 = facets[j] := by simp [List.getD_eq_getElem?_getD, hj']
      rw [this]; exact List.getElem_mem _
    · rw [← h j hj i]; exact hS i hi

/-- The sum of `w (c + |T|)` over the subsets `T` of `vs` that lie in a facet with number
in `F`. -/
def gs (w : ℕ → ℤ) : List (Fin 16) → ℕ → ℕ → ℤ
  | [], F, c => if F = 0 then 0 else w c
  | v :: vs, F, c => if F = 0 then 0 else gs w vs F c + gs w vs (F &&& col v) (c + 1)

open scoped Classical in
lemma sum_step (w : ℕ → ℤ) (v : Fin 16) (A : Finset (Fin 16)) (hv : v ∉ A) (F : ℕ) (c : ℕ) :
    ∑ T ∈ (insert v A).powerset with ∃ j, F.testBit j = true ∧ Sub T j, w (c + #T) =
      ∑ T ∈ A.powerset with ∃ j, F.testBit j = true ∧ Sub T j, w (c + #T) +
      ∑ T ∈ A.powerset with ∃ j, (F &&& col v).testBit j = true ∧ Sub T j, w (c + 1 + #T) := by
  rw [sum_filter, Finset.sum_powerset_insert hv, sum_filter, sum_filter]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hvT : v ∉ T := fun h => hv (mem_powerset.1 hT h)
  have e : (∃ j, F.testBit j = true ∧ Sub (insert v T) j) ↔
      ∃ j, (F &&& col v).testBit j = true ∧ Sub T j := by
    refine exists_congr fun j => ?_
    rw [Nat.testBit_and, Bool.and_eq_true, Sub, forall_mem_insert]
    tauto
  rw [card_insert_of_notMem hvT, show c + (#T + 1) = c + 1 + #T by ring]
  simp only [e]

open scoped Classical in
lemma gs_eq (w : ℕ → ℤ) (vs : List (Fin 16)) : ∀ (F c : ℕ), vs.Nodup →
    gs w vs F c =
      ∑ T ∈ vs.toFinset.powerset with ∃ j, F.testBit j = true ∧ Sub T j, w (c + #T) := by
  induction vs with
  | nil =>
    intro F c _
    by_cases hF : F = 0
    · simp [gs, hF]
    · obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hF
      have : ∃ j, F.testBit j = true ∧ Sub ∅ j := ⟨j, hj, fun i hi => absurd hi (notMem_empty i)⟩
      rw [gs, ite_eq_right hF, List.toFinset_nil, powerset_empty, sum_filter, sum_singleton,
        ite_eq_left this, card_empty, add_zero]
  | cons v vs ih =>
    intro F c hn
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    by_cases hF : F = 0
    · simp [gs, hF]
    · rw [gs, ite_eq_right hF, ih _ _ h2, ih _ _ h2, List.toFinset_cons,
        sum_step w v _ (by simpa using h1)]

/-- The sign, in a form that evaluates quickly. -/
def sgn (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

lemma sgn_eq (n : ℕ) : sgn n = sg n := by
  rcases Nat.even_or_odd n with h | h
  · simp [sgn, sg, h, Nat.even_iff.1 h]
  · simp [sgn, sg, h, Nat.odd_iff.1 h]

/-- Check of the star sums of all nonempty faces. -/
def chk : List (Fin 16) → List (Fin 16) → ℕ → ℕ → Bool
  | [], acc, F, c => if F = 0 then true else if c = 0 then true else gs sgn acc F c == -1
  | v :: vs, acc, F, c => if F = 0 then true else
    chk vs (v :: acc) F c && chk vs acc (F &&& col v) (c + 1)

open scoped Classical in
lemma chk_spec (vs : List (Fin 16)) : ∀ (acc : List (Fin 16)) (F c : ℕ),
    (vs ++ acc).Nodup → chk vs acc F c = true → ∀ S ⊆ vs.toFinset, c + #S ≠ 0 →
    (∃ j, F.testBit j = true ∧ Sub S j) →
    ∑ T ∈ (acc.toFinset ∪ (vs.toFinset \ S)).powerset with
      ∃ j, F.testBit j = true ∧ Sub S j ∧ Sub T j, sg (c + #S + #T) = -1 := by
  induction vs with
  | nil =>
    intro acc F c hn h S hS hc hF
    have hS0 : S = ∅ := by simpa using hS
    subst hS0
    have hF0 : F ≠ 0 := by rintro rfl; simp at hF
    have h1 : gs sgn acc F c = -1 := by
      simp only [card_empty, add_zero] at hc
      simpa [chk, hc, hF0] using h
    rw [gs_eq sgn acc _ _ (by simpa using hn)] at h1
    have h0 : ∀ j, Sub ∅ j = True := fun j => eq_true fun i hi => absurd hi (notMem_empty i)
    simp only [List.toFinset_nil, sdiff_empty, union_empty, card_empty, add_zero, h0, true_and]
    simpa only [sgn_eq] using h1
  | cons v vs ih =>
    intro acc F c hn h S hS hc hF
    have hF0 : F ≠ 0 := by rintro rfl; simp at hF
    simp only [chk, hF0, ite_false, Bool.and_eq_true] at h
    have hn' : (vs ++ v :: acc).Nodup := by
      refine (List.Perm.nodup_iff ?_).1 hn
      exact (List.perm_middle (l₁ := vs) (l₂ := acc) (a := v)).symm
    have hn2 : (vs ++ acc).Nodup := (List.nodup_cons.1 hn).2
    have hv : v ∉ vs ++ acc := (List.nodup_cons.1 hn).1
    have hv1 : v ∉ vs.toFinset := by simp at hv ⊢; exact hv.1
    by_cases hvS : v ∈ S
    · have key : ∀ j, (F &&& col v).testBit j = true ∧ Sub (S.erase v) j ↔
          F.testBit j = true ∧ Sub S j := by
        intro j
        conv_rhs => rw [← insert_erase hvS]
        rw [Nat.testBit_and, Bool.and_eq_true, Sub, Sub, forall_mem_insert]
        tauto
      have h1 := ih acc _ (c + 1) hn2 h.2 (S.erase v)
        (by
          intro i hi
          obtain ⟨h1, h2⟩ := mem_erase.1 hi
          have := hS h2
          rw [List.toFinset_cons, mem_insert] at this
          exact this.resolve_left h1)
        (by omega)
        (by
          obtain ⟨j, h1⟩ := hF
          exact ⟨j, (key j).2 h1⟩)
      have e1 : (v :: vs).toFinset \ S = vs.toFinset \ S.erase v := by
        ext i
        simp only [List.toFinset_cons, mem_sdiff, mem_insert, mem_erase]
        by_cases hi : i = v
        · subst hi; simp [hvS, hv1]
        · simp [hi]
      have e3 : c + 1 + #(S.erase v) = c + #S := by
        rw [card_erase_of_mem hvS]
        have := card_pos.2 ⟨v, hvS⟩; omega
      rw [e1, ← h1, e3]
      simp only [← and_assoc, key]
    · have h1 := ih (v :: acc) _ c hn' h.1 S
        (by
          intro i hi
          have := hS hi
          rw [List.toFinset_cons, mem_insert] at this
          exact this.resolve_left (by rintro rfl; exact hvS hi)) hc hF
      have e1 : acc.toFinset ∪ ((v :: vs).toFinset \ S) =
          (v :: acc).toFinset ∪ (vs.toFinset \ S) := by
        ext i
        simp only [List.toFinset_cons, mem_sdiff, mem_insert, mem_union]
        by_cases hi : i = v
        · subst hi; simp [hvS]
        · simp [hi]
      rw [e1, ← h1]

lemma facets_chk : chk (List.finRange 16) [] allFacets 0 = true := by decide +kernel

lemma facets_card : facets.all (fun m => decide (#{i : Fin 16 | m.testBit i} = 5)) = true := by
  decide +kernel

/-- Weight of the sets with `j` elements. -/
def wt (j n : ℕ) : ℤ := if n = j then 1 else 0

lemma facets_count : ([1, 2, 3, 4, 5].map fun j => gs (wt j) (List.finRange 16) allFacets 0) =
    [16, 120, 560, 720, 288] := by decide +kernel

lemma finRange_toFinset : (List.finRange 16).toFinset = univ := by ext; simp

lemma data : SimplicialData (Fin 16) 4 faces where
  down := by
    intro S hS T hT
    obtain ⟨m, h1, h2⟩ := (mem_filter.1 hS).2
    exact mem_filter.2 ⟨mem_univ _, m, h1, fun i hi => h2 i (hT hi)⟩
  empty := by
    have : facets ≠ [] := fun h => by have := facets_length; rw [h] at this; simp at this
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ this
    exact mem_filter.2 ⟨mem_univ _, m, hm, fun i hi => absurd hi (notMem_empty i)⟩
  pure := by
    intro S hS
    obtain ⟨m, h1, h2⟩ := (mem_filter.1 hS).2
    refine ⟨univ.filter fun i : Fin 16 => m.testBit i, mem_filter.2 ⟨mem_univ _, m, h1, ?_⟩, ?_, ?_⟩
    · intro i hi; exact (mem_filter.1 hi).2
    · intro i hi; exact mem_filter.2 ⟨mem_univ _, h2 i hi⟩
    · exact of_decide_eq_true (List.all_eq_true.1 facets_card m h1)
  upper := by
    classical
    intro S hS h0
    have h1 := chk_spec (List.finRange 16) [] _ 0 (by simp [List.nodup_finRange])
      facets_chk S (by rw [finRange_toFinset]; exact subset_univ _)
      (by have := card_pos.2 (nonempty_iff_ne_empty.2 h0); omega) ((mem_faces S).1 hS)
    rw [finRange_toFinset] at h1
    have h5 : sg (4 + 1) = -1 := by simp [sg]
    rw [h5, ← h1]
    refine sum_nbij' (fun T => T \ S) (fun R => S ∪ R) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hT, hST⟩ := mem_filter.1 hT
      obtain ⟨j, m1, m2⟩ := (mem_faces T).1 hT
      refine mem_filter.2 ⟨?_, j, m1, fun i hi => m2 i (hST hi), fun i hi => m2 i (mem_sdiff.1 hi).1⟩
      simp only [List.toFinset_nil, empty_union, mem_powerset]
      exact sdiff_subset_sdiff (subset_univ _) le_rfl
    · intro R hR
      obtain ⟨-, j, m1, m2, m3⟩ := mem_filter.1 hR
      refine mem_filter.2 ⟨(mem_faces _).2 ⟨j, m1, fun i hi => ?_⟩, subset_union_left⟩
      rcases mem_union.1 hi with hi | hi
      exacts [m2 i hi, m3 i hi]
    · intro T hT
      exact union_sdiff_of_subset (mem_filter.1 hT).2
    · intro R hR
      have h2 := (mem_filter.1 hR).1
      simp only [List.toFinset_nil, empty_union, mem_powerset] at h2
      have : Disjoint S R := by
        rw [disjoint_left]; intro a ha hb
        exact (mem_sdiff.1 (h2 hb)).2 ha
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint this.symm]
    · intro T hT
      have := card_sdiff_add_card_eq_card (mem_filter.1 hT).2
      congr 1; omega

lemma count (j : ℕ) : gs (wt j) (List.finRange 16) allFacets 0 = #{S ∈ faces | #S = j} := by
  classical
  rw [gs_eq _ _ _ _ (List.nodup_finRange 16), finRange_toFinset, powerset_univ]
  have e : (univ.filter fun S : Finset (Fin 16) => ∃ i, allFacets.testBit i = true ∧ Sub S i) =
      faces := by
    ext S; rw [mem_faces]; simp only [mem_filter, mem_univ, true_and]
  rw [e]
  simp only [zero_add, wt]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- The 16-vertex complex. -/
abbrev K : EulerianComplex 4 := EulerianComplex.ofFaces data

lemma K_f : K.f 0 = 16 ∧ K.f 1 = 120 ∧ K.f 2 = 560 ∧ K.f 3 = 720 ∧ K.f 4 = 288 := by
  have h := facets_count
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, count] at h
  simp only [EulerianComplex.ofFaces_f]
  norm_num
  exact_mod_cast h

lemma K_chi : K.chi = 24 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := K_f
  simp [EulerianComplex.chi, sum_range_succ, h0, h1, h2, h3, h4]

end K3

end EulerianLatticeUpperBound
