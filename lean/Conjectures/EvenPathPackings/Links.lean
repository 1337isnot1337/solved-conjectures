import Conjectures.EvenPathPackings.Stages
import Conjectures.EvenPathPackings.Extract
import Conjectures.EvenPathPackings.Pattern
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Few second-stage paths end at a heavy vertex (Lemma 3 and Proposition 4)
-/

namespace EvenPathPackings

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {f : V → ℕ} {M n : ℕ}

/-- The combined statement of the case analysis for paths of length `4`, `6` and `8`. -/
lemma pattern (hn : n = 4 ∨ n = 6 ∨ n = 8) (J S : ℕ → Bool) (hJ : ∀ j, n ≤ j → J j = false)
    (hS : ∀ j, n ≤ j → S j = false) (hJ0 : J 0 = true) (hS0 : S 0 = true)
    (hS1 : S (n - 1) = true) (hp : patOk n J S = true) :
    ∃ l, pathOk n J l = true ∧ ruleOk n S l = true := by
  have key : ∀ (T : ℕ → Bool), (∀ j, n ≤ j → T j = false) →
      T = ofList ((List.range n).map T) := by
    intro T hT
    funext j
    unfold ofList
    by_cases hj : j < n
    · simp [List.getD_eq_getElem?_getD, hj]
    · rw [hT j (by omega)]
      simp [List.getD_eq_getElem?_getD, hj]
  have eJ := key J hJ
  have eS := key S hS
  rcases hn with rfl | rfl | rfl
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, hJ0, hS0] at eJ eS
    rw [show S 3 = true from hS1] at eS
    rw [eJ, eS] at hp ⊢
    obtain ⟨l, -, hl⟩ := List.any_eq_true.mp (pattern4 _ _ _ _ _ hp)
    exact ⟨l, by simpa using hl⟩
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, hJ0, hS0] at eJ eS
    rw [show S 5 = true from hS1] at eS
    rw [eJ, eS] at hp ⊢
    obtain ⟨l, -, hl⟩ := List.any_eq_true.mp (pattern6 _ _ _ _ _ _ _ _ _ hp)
    exact ⟨l, by simpa using hl⟩
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, hJ0, hS0] at eJ eS
    rw [show S 7 = true from hS1] at eS
    rw [eJ, eS] at hp ⊢
    obtain ⟨l, -, hl⟩ := List.any_eq_true.mp (pattern8 _ _ _ _ _ _ _ _ _ _ _ _ _ hp)
    exact ⟨l, by simpa using hl⟩

/-- Three links with common positions `J` and heavy positions `S` contradict the three rules, if
the pattern `(J, S)` has a path that violates a rule. -/
lemma no_three_links (h : NoGood F f M n) (hn : 2 ≤ n) (hM : n ≤ M) (P : Fin 3 × ℕ → V)
    (J S : ℕ → Bool) (hadj : ∀ i j, j + 1 < n → F.Adj (P (i, j)) (P (i, j + 1)))
    (hcore : ∀ i i' j, J j = true → P (i, j) = P (i', j))
    (hdisj : ∀ c d : Fin 3 × ℕ, c.2 < n → d.2 < n → P c = P d → nrm J c = nrm J d)
    (hS : ∀ c : Fin 3 × ℕ, c.2 < n → (S c.2 = true ↔ Heavy F f M (P c)))
    (l : List (Fin 3 × ℕ)) (hl : pathOk n J l = true) (hr : ruleOk n S l = true) : False := by
  simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
  obtain ⟨⟨hchain, hnod⟩, hlt⟩ := hl
  have hstep : ∀ c d : Fin 3 × ℕ, c.2 < n → d.2 < n → stepOk J c d = true → F.Adj (P c) (P d) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hc hd hs
    simp only [stepOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs hc hd
    have up : ∀ (i i' : Fin 3) (j : ℕ), j + 1 < n → ((i = i' ∨ J j = true) ∨ J (j + 1) = true) →
        F.Adj (P (i, j)) (P (i', j + 1)) := by
      intro i i' j hj hs
      rcases hs with (rfl | hs) | hs
      · exact hadj i j hj
      · rw [hcore i i' j hs]; exact hadj i' j hj
      · rw [← hcore i i' (j + 1) hs]; exact hadj i j hj
    obtain ⟨rfl | rfl, hs⟩ := hs
    · exact up i i' j hd hs
    · exact (up i' i j' hc (by tauto)).symm
  have hpath : ∀ m, l.length = m + 1 → PathList F m (l.map P) := by
    intro m hm
    refine ⟨?_, ?_, by rw [List.length_map, hm]⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_map] at hi
      simp only [List.getElem_map]
      exact hstep _ _ (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))
        (List.isChain_iff_getElem.mp hchain i hi)
    · refine (List.Nodup.of_map _ hnod).map_on fun c hc d hd e => ?_
      exact List.inj_on_of_nodup_map hnod hc hd (hdisj c d (hlt c hc) (hlt d hd) e)
  unfold ruleOk at hr
  split at hr
  · rename_i a b ha hb
    have ha' : (l.map P).head? = some (P a) := by rw [List.head?_map, ha]; rfl
    have hb' : (l.map P).getLast? = some (P b) := by rw [List.getLast?_map, hb]; rfl
    have sa := hS a (hlt a (List.mem_of_mem_head? ha))
    have sb := hS b (hlt b (List.mem_of_mem_getLast? hb))
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
    rcases hr with (⟨⟨e, h1⟩, h2⟩ | ⟨⟨e, h1⟩, h2⟩) | ⟨⟨e, h1⟩, h2⟩
    · rcases h.p0 (hpath n e) ha' hb' with h3 | h3
      · rw [sa.mpr h3] at h1; exact Bool.noConfusion h1
      · rw [sb.mpr h3] at h2; exact Bool.noConfusion h2
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have := sb.mpr (h.p1 hM (hpath n e) ha' hb' (sa.mp h1))
      rw [this] at h2; exact Bool.noConfusion h2
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact h.p2 hM (hpath n (by omega)) ha' hb' (sa.mp h1) (sb.mp h2)
  · exact Bool.noConfusion hr

/-- The number of links that are selected before the heavy positions are compared. -/
def linkBound (n : ℕ) : ℕ := 2 * 2 ^ n + 1

/-- The constant `N_k` of Proposition 4 for paths of length `n = 2 * k`. -/
def endBound (n : ℕ) : ℕ :=
  (linkBound n + n + 1) * (linkBound n * (n * n) + 1) ^ (n - 1)

/-- **Lemma 3 and Proposition 4.** Let `F` have no good path of length `n ∈ {4, 6, 8}`. Then at
most `endBound n * d` edge-disjoint paths of length `n` end at a heavy vertex `x` with an edge
directed into `x`. -/
theorem card_bad_le (hn : n = 4 ∨ n = 6 ∨ n = 8) {d : ℕ} (hd : 1 ≤ d)
    (hout : ∀ v, (univ.filter fun w => F.Adj v w ∧ f v < f w).card ≤ d)
    (hf : Function.Injective f) (h : NoGood F f (n * d) n) {C : Finset (List V)}
    (hC : Pack F n C) {x : V} (hx : Heavy F f (n * d) x) :
    (C.filter (InEnd f x)).card ≤ endBound n * d := by
  by_contra hcon
  push Not at hcon
  have hMn : n ≤ n * d := Nat.le_mul_of_pos_right _ hd
  have hn4 : 4 ≤ n := by omega
  set T := C.filter (InEnd f x) with hT
  -- orient every path so that it starts at `x`
  let o : List V → List V := fun l => if InHead f x l then l else l.reverse
  have ho : ∀ l ∈ T, InHead f x (o l) ∧ PathList F n (o l) ∧
      ∀ e, e ∈ listEdges (o l) ↔ e ∈ listEdges l := by
    intro l hl
    obtain ⟨hl, he⟩ := mem_filter.mp hl
    by_cases hi : InHead f x l
    · rw [show o l = l from ite_eq_left hi]
      exact ⟨hi, hC.path l hl, fun _ => Iff.rfl⟩
    · rw [show o l = l.reverse from ite_eq_right hi]
      exact ⟨he.resolve_left hi, (hC.path l hl).reverse, fun _ => mem_listEdges_reverse⟩
  let p : {l // l ∈ T} → Fin n → V := fun l j =>
    (o l.1)[j.1]'(by have := (ho l.1 l.2).2.1.len; omega)
  have hpinj : ∀ l, Function.Injective (p l) := fun l j j' e =>
    Fin.ext ((ho l.1 l.2).2.1.nodup.getElem_inj_iff.mp e)
  have hpedge : ∀ (l) (j : ℕ) (hj : j + 1 < n),
      s(p l ⟨j, by omega⟩, p l ⟨j + 1, hj⟩) ∈ listEdges l.1 := by
    intro l j hj
    rw [← (ho l.1 l.2).2.2]
    exact mem_listEdges.mpr ⟨j, by have := (ho l.1 l.2).2.1.len; omega, rfl⟩
  have hpadj : ∀ (l) (j : ℕ) (hj : j + 1 < n), F.Adj (p l ⟨j, by omega⟩) (p l ⟨j + 1, hj⟩) :=
    fun l j hj => (hC.path l.1 (mem_filter.mp l.2).1).adj (hpedge l j hj)
  have hp0 : ∀ l, p l ⟨0, by omega⟩ = x := by
    intro l
    obtain ⟨y, t, e, -⟩ := (ho l.1 l.2).1
    simp only [p, e, List.getElem_cons_zero]
  have hplast : ∀ l, Heavy F f (n * d) (p l ⟨n - 1, by omega⟩) := by
    intro l
    have hl := (ho l.1 l.2).2.1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hdrop : PathList F k (o l.1).dropLast :=
      ⟨hl.chain.prefix (List.dropLast_prefix _), hl.nodup.sublist (List.dropLast_sublist _), by
        rw [List.length_dropLast, hl.len]; rfl⟩
    refine h.p1 hMn hdrop (a := x) ?_ ?_ hx
    · obtain ⟨y, t, e, -⟩ := (ho l.1 l.2).1
      rw [e]; rfl
    · rw [List.getLast?_eq_getElem?, hdrop.len, List.getElem?_eq_getElem (by rw [hdrop.len]; omega)]
      simp only [List.getElem_dropLast]
      rfl
  -- select links with a common core
  have hroom : linkBound n + n * d + d ≤ (linkBound n + n + 1) * d := by
    have : linkBound n ≤ linkBound n * d := Nat.le_mul_of_pos_right _ hd
    calc linkBound n + n * d + d ≤ linkBound n * d + n * d + d := by omega
      _ = _ := by ring
  obtain ⟨t, -, J, hJ0, htc, hagree, hdis, hshare⟩ := exists_core (linkBound n)
    (linkBound n + n * d + d) (n * d + d) (by omega) (by omega) p hpinj (n - 1) univ
    {⟨0, by omega⟩} (by
      rw [card_sdiff_of_subset (subset_univ _), card_singleton, card_univ, Fintype.card_fin])
    (fun l _ l' _ j hj => by rw [mem_singleton.mp hj, hp0, hp0]) (by
      rw [card_univ, Fintype.card_coe]
      refine lt_of_le_of_lt ?_ hcon
      unfold endBound
      calc _ ≤ (linkBound n + n + 1) * d * (linkBound n * (n * n) + 1) ^ (n - 1) :=
            Nat.mul_le_mul_right _ hroom
        _ = _ := by ring)
  have h0J : (⟨0, by omega⟩ : Fin n) ∈ J := hJ0 (mem_singleton_self _)
  -- the common vertices are heavy
  have hheavy : ∀ l ∈ t, ∀ j ∈ J, Heavy F f (n * d) (p l j) := by
    intro l hl j hj
    by_cases hj0 : j = ⟨0, by omega⟩
    · rw [hj0, hp0]; exact hx
    obtain ⟨u, -, hu, hu'⟩ := hshare j hj (fun h => hj0 (mem_singleton.mp h))
    set z := p l j with hz
    have hcard : u.card ≤ (univ.filter fun w => F.Adj z w).card := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_of_edges hC.disj ?_ z _ ?_
      · intro l' hl'
        obtain ⟨a, -, rfl⟩ := mem_map.mp hl'
        exact (mem_filter.mp a.2).1
      · intro l' hl'
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hl'
        obtain ⟨j, hjn⟩ := j
        have hj1 : j ≠ 0 := fun h => hj0 (Fin.ext h)
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj1
        have e : p a ⟨i + 1, hjn⟩ = z := hu' a ha l hl
        refine ⟨p a ⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [← e]; exact (hpadj a i hjn).symm
        · rw [← e, Sym2.eq_swap]; exact hpedge a i hjn
    have hsplit : (univ.filter fun w => F.Adj z w).card ≤ (inNbrs F f z).card + d := by
      refine le_trans ?_ (Nat.add_le_add_left (hout z) _)
      refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
      have hw := (mem_filter.mp hw).2
      rcases Nat.lt_or_gt_of_ne (fun e => hw.ne (hf e)) with hlt | hlt
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hw, hlt⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hw, hlt⟩)
    unfold Heavy
    omega
  -- three of the links have the same heavy positions
  obtain ⟨A, -, hA⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := t)
    (t := (univ : Finset (Finset (Fin n))))
    (f := fun l => univ.filter fun j => Heavy F f (n * d) (p l j)) (n := 2)
    (fun _ _ => mem_univ _) (by
      rw [htc, card_univ, Fintype.card_finset, Fintype.card_fin]
      unfold linkBound; omega)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hA
  have hAiff : ∀ l ∈ t.filter (fun l => (univ.filter fun j => Heavy F f (n * d) (p l j)) = A),
      l ∈ t ∧ ∀ j, j ∈ A ↔ Heavy F f (n * d) (p l j) := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_filter.mp hl
    refine ⟨h1, fun j => ?_⟩
    rw [← h2]
    simp
  let q : Fin 3 → {l // l ∈ T} := ![a, b, c]
  have hq : ∀ i, q i ∈ t ∧ ∀ j, j ∈ A ↔ Heavy F f (n * d) (p (q i) j) := by
    intro i
    fin_cases i
    · exact hAiff a ha
    · exact hAiff b hb
    · exact hAiff c hc
  have hqinj : ∀ i i', i ≠ i' → q i ≠ q i' := by
    intro i i' hne
    fin_cases i <;> fin_cases i' <;>
      first | exact absurd rfl hne | assumption | exact Ne.symm (by assumption)
  let P : Fin 3 × ℕ → V := fun c => if hj : c.2 < n then p (q c.1) ⟨c.2, hj⟩ else x
  have hP : ∀ i j (hj : j < n), P (i, j) = p (q i) ⟨j, hj⟩ := fun i j hj => by
    simp only [P, hj, dite_true]
  let Jb : ℕ → Bool := fun j => decide (∃ hj : j < n, (⟨j, hj⟩ : Fin n) ∈ J)
  let Sb : ℕ → Bool := fun j => decide (∃ hj : j < n, (⟨j, hj⟩ : Fin n) ∈ A)
  have hJb : ∀ j (hj : j < n), Jb j = true ↔ (⟨j, hj⟩ : Fin n) ∈ J := fun j hj => by simp [Jb, hj]
  have hSb : ∀ j (hj : j < n), Sb j = true ↔ (⟨j, hj⟩ : Fin n) ∈ A := fun j hj => by simp [Sb, hj]
  obtain ⟨l, hl, hr⟩ := pattern hn Jb Sb
    (fun j hj => by simp [Jb, Nat.not_lt.mpr hj]) (fun j hj => by simp [Sb, Nat.not_lt.mpr hj])
    ((hJb 0 (by omega)).mpr h0J)
    ((hSb 0 (by omega)).mpr (((hq 0).2 _).mpr (hheavy _ (hq 0).1 _ h0J)))
    ((hSb (n - 1) (by omega)).mpr (((hq 0).2 _).mpr (hplast _))) (by
      simp only [patOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro j hj
      constructor
      · by_cases h1 : Jb j = true
        · exact Or.inr ((hSb j hj).mpr
            (((hq 0).2 _).mpr (hheavy _ (hq 0).1 _ ((hJb j hj).mp h1))))
        · exact Or.inl (by simpa using h1)
      · by_contra hcon2
        simp only [not_or, Bool.not_eq_false] at hcon2
        obtain ⟨h1, h2⟩ := hcon2
        have hj1 : j + 1 < n := by
          simp only [Jb, decide_eq_true_eq] at h2
          exact h2.1
        have e1 := hagree _ (hq 0).1 _ (hq 1).1 _ ((hJb j hj).mp h1)
        have e2 := hagree _ (hq 0).1 _ (hq 1).1 _ ((hJb (j + 1) hj1).mp h2)
        have m0 := hpedge (q 0) j hj1
        have m1 := hpedge (q 1) j hj1
        rw [← e1, ← e2] at m1
        exact hC.disj _ (mem_filter.mp (q 0).2).1 _ (mem_filter.mp (q 1).2).1
          (fun e => hqinj 0 1 (by decide) (Subtype.ext e)) _ m0 m1)
  refine no_three_links h (by omega) hMn P Jb Sb ?_ ?_ ?_ ?_ l hl hr
  · intro i j hj
    rw [hP i j (by omega), hP i (j + 1) hj]
    exact hpadj (q i) j hj
  · intro i i' j hj
    have hj' : j < n := by
      simp only [Jb, decide_eq_true_eq] at hj
      exact hj.1
    rw [hP i j hj', hP i' j hj']
    exact hagree _ (hq i).1 _ (hq i').1 _ ((hJb j hj').mp hj)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hj hj' e
    simp only at hj hj'
    rw [hP i j hj, hP i' j' hj'] at e
    by_cases hii : i = i'
    · subst hii
      have := Fin.mk.inj_iff.mp (hpinj _ e)
      rw [this]
    · obtain ⟨h1, h2⟩ := hdis _ (hq i).1 _ (hq i').1 (hqinj i i' hii) _ _ e
      have e2 : p (q i') ⟨j, hj⟩ = p (q i') ⟨j', hj'⟩ :=
        (hagree _ (hq i').1 _ (hq i).1 _ h1).trans e
      have := Fin.mk.inj_iff.mp (hpinj _ e2)
      subst this
      simp only [nrm, (hJb j hj).mpr h1, ite_true]
  · rintro ⟨i, j⟩ hj
    simp only at hj
    rw [hP i j hj, hSb j hj]
    exact (hq i).2 _

end EvenPathPackings
