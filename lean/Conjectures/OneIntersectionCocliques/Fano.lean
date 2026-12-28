import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort
import Conjectures.OneIntersectionCocliques.Graph

/-!
# The excluded case: triples of a 7-set

For `k = 3` and `n = 7` there are largest cocliques of a second kind: the four triples inside a
4-set together with the complementary triple. A kernel-checked search over five triples, coded as
7-bit masks, shows that these and the 2-stars are the only ones. There are 35 and 21 of them.
-/

namespace OneIntersectionCocliques

open Finset

/-- The triples inside `Q`, together with `Qᶜ` if that is a triple. -/
def quadFamily (Q : Finset (Fin 7)) : Finset (KSet (Fin 7) 3) :=
  univ.filter fun K => K.1 ⊆ Q ∨ K.1 = Qᶜ

/-! ### The search -/

/-- The set of positions of the ones of a mask. -/
def dec (m : ℕ) : Finset (Fin 7) := univ.filter fun i => m.testBit i

/-- The mask of a set. -/
def enc (K : Finset (Fin 7)) : ℕ := ∑ i ∈ K, 2 ^ (i : ℕ)

/-- The masks below 128 with `c` ones. -/
def masks (c : ℕ) : List ℕ := (List.range 128).filter fun m => (dec m).card == c

/-- The two masks do not have exactly one common one. -/
def compat (a b : ℕ) : Bool := (a &&& b) == 0 || (a &&& b) &&& ((a &&& b) - 1) != 0

/-- The five masks have two common ones, or lie in a set `q` of four or equal its complement. -/
def good (Q : List ℕ) (l : List ℕ) : Bool :=
  ((List.finRange 7).any fun a => (List.finRange 7).any fun b =>
    a != b && l.all fun m => m.testBit a && m.testBit b) ||
  Q.any fun q => l.all fun m => (m &&& q) == m || m == 127 - q

/-- Every increasing chain of five pairwise compatible masks is good. -/
def search (M Q : List ℕ) : Bool :=
  M.all fun a => (M.filter fun x => Nat.blt a x && compat a x) |> fun A =>
  A.all fun b => (A.filter fun x => Nat.blt b x && compat b x) |> fun B =>
  B.all fun c => (B.filter fun x => Nat.blt c x && compat c x) |> fun C =>
  C.all fun d => (C.filter fun x => Nat.blt d x && compat d x) |> fun D =>
  D.all fun e => good Q [a, b, c, d, e]

theorem search_true : search (masks 3) (masks 4) = true := by decide +kernel

theorem dec_enc : ∀ K : Finset (Fin 7), dec (enc K) = K := by decide +kernel

theorem enc_mem : ∀ K : Finset (Fin 7), K.card = 3 → enc K ∈ masks 3 := by decide +kernel

theorem compat_of : ∀ a ∈ masks 3, ∀ b ∈ masks 3, (dec a ∩ dec b).card ≠ 1 → compat a b = true := by
  decide +kernel

theorem quad_of : ∀ q ∈ masks 4, ∀ m ∈ masks 3, ((m &&& q) == m || m == 127 - q) = true →
    dec m ⊆ dec q ∨ dec m = (dec q)ᶜ := by decide +kernel

theorem quadFamily_card : ∀ Q : Finset (Fin 7), Q.card = 4 → (quadFamily Q).card = 5 := by
  decide +kernel

theorem quadFamily_indep : ∀ Q : Finset (Fin 7), Q.card = 4 →
    ∀ K ∈ quadFamily Q, ∀ L ∈ quadFamily Q, (K.1 ∩ L.1).card ≠ 1 := by decide +kernel

/-- Five triples, no two of them with exactly one common point, form a 2-star or a family of the
second kind. -/
theorem classify {I : Finset (KSet (Fin 7) 3)} (hc : I.card = 5)
    (hI : ∀ K ∈ I, ∀ L ∈ I, (K.1 ∩ L.1).card ≠ 1) :
    (∃ a b, a ≠ b ∧ ∀ K ∈ I, a ∈ K.1 ∧ b ∈ K.1) ∨
      ∃ Q : Finset (Fin 7), Q.card = 4 ∧ ∀ K ∈ I, K.1 ⊆ Q ∨ K.1 = Qᶜ := by
  have hinj : Function.Injective fun K : KSet (Fin 7) 3 => enc K.1 := by
    intro K L h
    apply Subtype.ext
    rw [← dec_enc K.1, ← dec_enc L.1]
    exact congrArg dec h
  have hJ : (I.image fun K => enc K.1).card = 5 := by rw [card_image_of_injective _ hinj, hc]
  set J := I.image fun K => enc K.1 with hJdef
  let f := J.orderEmbOfFin hJ
  have hf : ∀ i, ∃ K ∈ I, enc K.1 = f i := fun i => mem_image.1 (J.orderEmbOfFin_mem hJ i)
  have hm : ∀ i, f i ∈ masks 3 := by
    intro i
    obtain ⟨K, _, h⟩ := hf i
    rw [← h]
    exact enc_mem K.1 K.2
  have hcomp : ∀ i j, i < j → (Nat.blt (f i) (f j) && compat (f i) (f j)) = true := by
    intro i j hij
    have h1 : f i < f j := f.strictMono hij
    rw [Bool.and_eq_true]
    refine ⟨by simpa [Nat.blt_eq] using h1, compat_of _ (hm i) _ (hm j) ?_⟩
    obtain ⟨K, hK, h⟩ := hf i
    obtain ⟨L, hL, h'⟩ := hf j
    rw [← h, ← h', dec_enc, dec_enc]
    exact hI K hK L hL
  have hs := search_true
  simp only [search, List.all_eq_true, List.mem_filter] at hs
  have hg := hs (f 0) (hm 0) (f 1) ⟨hm 1, hcomp 0 1 (by decide)⟩
    (f 2) ⟨⟨hm 2, hcomp 0 2 (by decide)⟩, hcomp 1 2 (by decide)⟩
    (f 3) ⟨⟨⟨hm 3, hcomp 0 3 (by decide)⟩, hcomp 1 3 (by decide)⟩, hcomp 2 3 (by decide)⟩
    (f 4) ⟨⟨⟨⟨hm 4, hcomp 0 4 (by decide)⟩, hcomp 1 4 (by decide)⟩, hcomp 2 4 (by decide)⟩,
      hcomp 3 4 (by decide)⟩
  have hl : ∀ K ∈ I, enc K.1 ∈ [f 0, f 1, f 2, f 3, f 4] := by
    intro K hK
    have : enc K.1 ∈ Set.range f := by
      rw [J.range_orderEmbOfFin hJ]
      exact mem_coe.2 (mem_image_of_mem _ hK)
    obtain ⟨i, hi⟩ := this
    rw [← hi]
    fin_cases i <;> simp
  generalize [f 0, f 1, f 2, f 3, f 4] = l at hg hl
  rw [good, Bool.or_eq_true] at hg
  rcases hg with hg | hg
  · left
    simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hg
    obtain ⟨a, _, b, _, hab, h⟩ := hg
    refine ⟨a, b, hab, fun K hK => ?_⟩
    have := h _ (hl K hK)
    rw [← dec_enc K.1]
    simpa [dec] using this
  · right
    rw [List.any_eq_true] at hg
    obtain ⟨q, hq, h⟩ := hg
    rw [List.all_eq_true] at h
    refine ⟨dec q, ?_, fun K hK => ?_⟩
    · simpa [masks] using (List.mem_filter.1 hq).2
    · have := quad_of q hq _ (enc_mem K.1 K.2) (h _ (hl K hK))
      rwa [dec_enc] at this

/-! ### Statement and count -/

theorem seven_three_indepNum : (oneGraph (Fin 7) 3).indepNum = 5 :=
  indepNum_eq (α := Fin 7) (k := 3) le_rfl rfl

/-- The largest cocliques for `k = 3`, `n = 7` have five members. They are the 2-stars and the
families of all triples inside a 4-set together with the complementary triple. -/
theorem isMaximumIndepSet_seven_three_iff (I : Finset (KSet (Fin 7) 3)) :
    (oneGraph (Fin 7) 3).IsMaximumIndepSet I ↔
      (∃ a b, a ≠ b ∧ I = twoStar 3 a b) ∨ ∃ Q : Finset (Fin 7), Q.card = 4 ∧ I = quadFamily Q := by
  have hstar : ∀ a b : Fin 7, a ≠ b → (twoStar 3 a b).card = 5 := fun a b h =>
    card_twoStar (by omega) h
  constructor
  · intro h
    have hc : I.card = 5 :=
      ((oneGraph (Fin 7) 3).maximumIndepSet_card_eq_indepNum I h).trans seven_three_indepNum
    rcases classify hc ((isIndepSet_iff (by omega) I).1 h.isIndepSet) with
      ⟨a, b, hab, h⟩ | ⟨Q, hQ, h⟩
    · exact Or.inl ⟨a, b, hab, eq_of_subset_of_card_le (fun K hK => mem_twoStar.2 (h K hK))
        (by rw [hc, hstar a b hab])⟩
    · exact Or.inr ⟨Q, hQ, eq_of_subset_of_card_le
        (fun K hK => mem_filter.2 ⟨mem_univ _, h K hK⟩) (by rw [hc, quadFamily_card Q hQ])⟩
  · have hle : ∀ J : Finset (KSet (Fin 7) 3),
        (oneGraph (Fin 7) 3).IsIndepSet (J : Set (KSet (Fin 7) 3)) → J.card ≤ 5 := fun J hJ =>
      card_le_of_isIndepSet (α := Fin 7) (k := 3) le_rfl rfl hJ
    rintro (⟨a, b, hab, rfl⟩ | ⟨Q, hQ, rfl⟩)
    · exact ⟨twoStar_isIndepSet (by omega) hab, fun J hJ => by rw [hstar a b hab]; exact hle J hJ⟩
    · exact ⟨(isIndepSet_iff (by omega) _).2 (quadFamily_indep Q hQ),
        fun J hJ => by rw [quadFamily_card Q hQ]; exact hle J hJ⟩

/-- The 2-star of a pair, or the family of the second kind of any other set. -/
def famOf (S : Finset (Fin 7)) : Finset (KSet (Fin 7) 3) :=
  if S.card = 2 then univ.filter fun K => S ⊆ K.1 else quadFamily S

/-- The points that lie in at least two members. -/
def heavy (I : Finset (KSet (Fin 7) 3)) : Finset (Fin 7) :=
  univ.filter fun x => 2 ≤ (I.filter fun K => x ∈ K.1).card

theorem heavy_famOf : ∀ S : Finset (Fin 7), S.card = 2 ∨ S.card = 4 → heavy (famOf S) = S := by
  decide +kernel

theorem famOf_pair {a b : Fin 7} (hab : a ≠ b) : famOf {a, b} = twoStar 3 a b := by
  ext K
  simp [famOf, card_pair hab, insert_subset_iff]

theorem ncard_famOf (T : Finset (Finset (Fin 7))) (hT : ∀ S ∈ T, S.card = 2 ∨ S.card = 4) :
    (famOf '' (T : Set (Finset (Fin 7)))).ncard = T.card := by
  rw [Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro S hS S' hS' h
  rw [← heavy_famOf S (hT S hS), h, heavy_famOf S' (hT S' hS')]

/-- There are 21 2-stars of triples in a 7-set. -/
theorem ncard_twoStars :
    {I : Finset (KSet (Fin 7) 3) | ∃ a b, a ≠ b ∧ I = twoStar 3 a b}.ncard = 21 := by
  have h := ncard_famOf (univ.powersetCard 2) fun S hS => Or.inl (mem_powersetCard.1 hS).2
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg Set.ncard ?_) h
  ext I
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨{a, b}, by simp [card_pair hab], famOf_pair hab⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 (mem_coe.1 hS)).2
    exact ⟨a, b, hab, famOf_pair hab⟩

/-- There are 35 families of the second kind. -/
theorem ncard_quadFamilies :
    {I : Finset (KSet (Fin 7) 3) | ∃ Q : Finset (Fin 7), Q.card = 4 ∧ I = quadFamily Q}.ncard
      = 35 := by
  have h := ncard_famOf (univ.powersetCard 4) fun S hS => Or.inr (mem_powersetCard.1 hS).2
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg Set.ncard ?_) h
  ext I
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q, by simp [hQ], by simp [famOf, hQ]⟩
  · rintro ⟨S, hS, rfl⟩
    have := (mem_powersetCard.1 (mem_coe.1 hS)).2
    exact ⟨S, this, by simp [famOf, this]⟩

/-- There are 56 largest cocliques for `k = 3`, `n = 7`. -/
theorem ncard_maximum_seven_three :
    {I : Finset (KSet (Fin 7) 3) | (oneGraph (Fin 7) 3).IsMaximumIndepSet I}.ncard = 56 := by
  have e : {I : Finset (KSet (Fin 7) 3) | (oneGraph (Fin 7) 3).IsMaximumIndepSet I} =
      {I | ∃ a b, a ≠ b ∧ I = twoStar 3 a b} ∪
        {I | ∃ Q : Finset (Fin 7), Q.card = 4 ∧ I = quadFamily Q} := by
    ext I
    exact isMaximumIndepSet_seven_three_iff I
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), ncard_twoStars,
    ncard_quadFamilies]
  rw [Set.disjoint_left]
  rintro I ⟨a, b, hab, rfl⟩ ⟨Q, hQ, h⟩
  have h1 := heavy_famOf {a, b} (Or.inl (card_pair hab))
  have h2 := heavy_famOf Q (Or.inr hQ)
  rw [famOf_pair hab, h, show quadFamily Q = famOf Q by simp [famOf, hQ], h2] at h1
  rw [h1, card_pair hab] at hQ
  omega

end OneIntersectionCocliques
