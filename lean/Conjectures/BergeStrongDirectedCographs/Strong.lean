import Conjectures.BergeStrongDirectedCographs.Nested
import Conjectures.BergeStrongDirectedCographs.Coloring

/-!
# The strong statement is preserved by the three operations

* `DisjUnion.strong` and `OrdJoin.strong` are Section 2 of the written proof, with the truncated
  cost identity `OrdJoin.piCost_eq`.
* `BiJoin.strong` is Section 3. It needs the strong statement only for the larger side `A`.
* `CographOn.strong` is the resulting theorem for all directed cographs.
-/

set_option linter.unusedSectionVars false

namespace BergeStrongDirectedCographs

variable {V : Type*} [DecidableEq V] {G : Digraph V} {S A B : Finset V}
  {L M : List (List V)} {k t : ℕ}

/-! ### Disjoint unions -/

lemma cost_inside : cost k (inside A L) + cost k (outside A L) = cost k L := by
  rw [← cost_append, cost_perm inside_outside_perm]

/-- Section 2, disjoint unions. -/
lemma DisjUnion.strong (hU : DisjUnion G A B) (hA : Strong G A) (hB : Strong G B) :
    Strong G (A ∪ B) := by
  intro k L hL
  obtain ⟨h1, h2⟩ := hL.1.inside hU
  have hc := cost_inside (k := k) (A := A) (L := L)
  have o1 : IsOpt G A k (inside A L) := ⟨h1, fun M hM => by
    have := hL.2 _ (hM.append_disj h2 hU.disj)
    rw [cost_append] at this
    omega⟩
  have o2 : IsOpt G B k (outside A L) := ⟨h2, fun M hM => by
    have := hL.2 _ (h1.append_disj hM hU.disj)
    rw [cost_append] at this
    omega⟩
  obtain ⟨a, ha, ha'⟩ := hA k _ o1
  obtain ⟨b, hb, hb'⟩ := hB k _ o2
  have eA : ∀ v ∈ A, (if v ∈ A then a v else b v) = a v := fun v hv => by simp [hv]
  have eB : ∀ v ∈ B, (if v ∈ A then a v else b v) = b v := fun v hv => by
    simp [Finset.disjoint_right.1 hU.disj hv]
  refine ⟨fun v => if v ∈ A then a v else b v, ?_, ?_⟩
  · intro u hu v hv huv hk
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · simp only [eA u hu, eA v hv] at huv hk
      exact ha u hu v hv huv hk
    · exact hU.no_fwd u hu v hv
    · exact hU.no_back v hv u hu
    · simp only [eB u hu, eB v hv] at huv hk
      exact hb u hu v hv huv hk
  · intro p hp
    rw [← inside_outside_perm.mem_iff (a := p) (l₂ := L) (l₁ := inside A L ++ outside A L),
      List.mem_append] at hp
    rcases hp with hp | hp
    · rw [seen_congr fun v hv => eA v (h1.sub v (List.mem_flatten.2 ⟨p, hp, hv⟩))]
      exact ha' p hp
    · rw [seen_congr fun v hv => eB v (h2.sub v (List.mem_flatten.2 ⟨p, hp, hv⟩))]
      exact hb' p hp

/-! ### Ordered joins -/

/-- The minimum truncated cost `π_k` of a path partition of `G[S]`. -/
noncomputable def piCost (G : Digraph V) (S : Finset V) (k : ℕ) : ℕ :=
  sInf {n | ∃ L, IsFull G S L ∧ cost k L = n}

lemma IsOpt.eq_piCost (h : IsOpt G S k L) : cost k L = piCost G S k := by
  apply le_antisymm
  · obtain ⟨M, hM, e⟩ := Nat.sInf_mem (s := {n | ∃ L, IsFull G S L ∧ cost k L = n})
      ⟨_, L, h.1, rfl⟩
    exact (h.2 M hM).trans_eq e
  · exact Nat.sInf_le ⟨L, h.1, rfl⟩

lemma IsFull.piCost_le (h : IsFull G S L) : piCost G S k ≤ cost k L := Nat.sInf_le ⟨L, h, rfl⟩

lemma sum_le_and_eq {α : Type*} {f g : α → ℕ} {l : List α} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum ∧
      ((l.map g).sum ≤ (l.map f).sum → ∀ x ∈ l, f x = g x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (by simp [hx])
    have h3 := h a (by simp)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun h4 x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact h2 (by omega) x hx

/-- Splitting `k = j + (k - j)` colors over an ordered join costs at most the original cost, and
equality forces equality on each path. -/
lemma cost_proj_le (hd : Disjoint A B) (hL : IsPack G (A ∪ B) L) {j : ℕ} (hj : j ≤ k) :
    cost j (proj A L) + cost (k - j) (proj B L) ≤ cost k L ∧
      (cost k L ≤ cost j (proj A L) + cost (k - j) (proj B L) → ∀ p ∈ L,
        min j (p.filter (· ∈ A)).length + min (k - j) (p.filter (· ∈ B)).length =
          min k p.length) := by
  have h := sum_le_and_eq (l := L)
    (f := fun p => min j (p.filter (· ∈ A)).length + min (k - j) (p.filter (· ∈ B)).length)
    (g := fun p => min k p.length) (by
      intro p hp
      have := length_filter_add hd fun v hv => hL.sub v (List.mem_flatten.2 ⟨p, hp, hv⟩)
      omega)
  have e : (L.map fun p => min j (p.filter (· ∈ A)).length +
      min (k - j) (p.filter (· ∈ B)).length).sum =
      cost j (proj A L) + cost (k - j) (proj B L) := by
    simp only [cost, proj, List.map_map, List.sum_map_add]
    rfl
  rw [e] at h
  exact h

/-- A minimizer `t` of `kt - f t - g t` minimizes both parts for a suitable split of `k`. -/
lemma exists_budget_split {f g : ℕ → ℕ} (hf : Concave f) (hg : Concave g) (mf : Monotone f)
    (mg : Monotone g) (h : ∀ u, k * t + (f u + g u) ≤ k * u + (f t + g t)) :
    ∃ j ≤ k, (∀ u, j * t + f u ≤ j * u + f t) ∧ ∀ u, (k - j) * t + g u ≤ (k - j) * u + g t := by
  have h1 := h (t + 1)
  rw [Nat.mul_succ] at h1
  have m1 := mf (Nat.le_add_right t 1)
  have m2 := mg (Nat.le_add_right t 1)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨f (0 + 1) - f 0, by omega, hf.budget (by omega) (by omega),
      hg.budget (by omega) (by omega)⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h2 := h s
    rw [Nat.mul_succ] at h2
    have c1 : f s + f (s + 1 + 1) ≤ f (s + 1) + f (s + 1) := hf s
    have c2 : g s + g (s + 1 + 1) ≤ g (s + 1) + g (s + 1) := hg s
    have m3 := mf (Nat.le_add_right s 1)
    have m4 := mg (Nat.le_add_right s 1)
    refine ⟨max (f (s + 1 + 1) - f (s + 1)) (k - (g (s + 1) - g s)), by omega,
      hf.budget (by omega) ?_, hg.budget (by omega) ?_⟩ <;>
    · intro u hu
      obtain rfl : u = s := by omega
      omega

/-- For an optimal partition of an ordered join some split of the colors makes both projections
optimal, with no loss of cost. -/
lemma OrdJoin.exists_split (hJ : OrdJoin G A B) (cA : Concave (lam G A))
    (cB : Concave (lam G B)) (hL : IsOpt G (A ∪ B) k L) :
    ∃ j ≤ k, IsOpt G A j (proj A L) ∧ IsOpt G B (k - j) (proj B L) ∧
      cost k L = cost j (proj A L) + cost (k - j) (proj B L) := by
  obtain ⟨-, hb⟩ := hL.long
  generalize (long k L).length = t at hb
  obtain ⟨j, hj, bA, bB⟩ := exists_budget_split (k := k) (t := t) cA cB
    (fun _ _ h => lam_mono h) (fun _ _ h => lam_mono h) (by
      intro u
      have := hb u
      rw [hJ.lam_eq, hJ.lam_eq] at this
      exact this)
  obtain ⟨fA, fB⟩ := hL.1.proj hJ.disj hJ.no_back
  have h1 := (cost_proj_le hJ.disj hL.1.toIsPack hj).1
  have h2 := hL.cost_le t
  rw [hJ.lam_eq, Finset.card_union_of_disjoint hJ.disj] at h2
  have h3 := IsBudget.le_cost bA fA
  have h4 := IsBudget.le_cost bB fB
  have h5 : k * t = j * t + (k - j) * t := by rw [← Nat.add_mul]; congr 1; omega
  refine ⟨j, hj, ⟨fA, fun M hM => ?_⟩, ⟨fB, fun M hM => ?_⟩, by omega⟩
  · have := IsBudget.le_cost bA hM
    omega
  · have := IsBudget.le_cost bB hM
    omega

/-- **The truncated-cost identity for ordered joins** (Section 2):
`π_k(A → B) = max_{0 ≤ j ≤ k} (π_j(A) + π_{k-j}(B))` when both factors have concave packing
numbers, in particular for directed cographs. -/
theorem OrdJoin.piCost_eq (hJ : OrdJoin G A B) (cA : Concave (lam G A))
    (cB : Concave (lam G B)) (k : ℕ) :
    (∀ j ≤ k, piCost G A j + piCost G B (k - j) ≤ piCost G (A ∪ B) k) ∧
      ∃ j ≤ k, piCost G (A ∪ B) k = piCost G A j + piCost G B (k - j) := by
  obtain ⟨L, hL⟩ := exists_isOpt G (A ∪ B) k
  constructor
  · intro j hj
    obtain ⟨fA, fB⟩ := hL.1.proj hJ.disj hJ.no_back
    have h1 := (cost_proj_le hJ.disj hL.1.toIsPack hj).1
    have h2 := fA.piCost_le (k := j)
    have h3 := fB.piCost_le (k := k - j)
    rw [← hL.eq_piCost]
    omega
  · obtain ⟨j, hj, oA, oB, e⟩ := hJ.exists_split cA cB hL
    exact ⟨j, hj, by rw [← hL.eq_piCost, ← oA.eq_piCost, ← oB.eq_piCost, e]⟩

/-- Section 2, ordered joins. -/
lemma OrdJoin.strong (hJ : OrdJoin G A B) (cA : Concave (lam G A)) (cB : Concave (lam G B))
    (hA : Strong G A) (hB : Strong G B) : Strong G (A ∪ B) := by
  intro k L hL
  obtain ⟨j, hj, oA, oB, e⟩ := hJ.exists_split cA cB hL
  have hterm := (cost_proj_le hJ.disj hL.1.toIsPack hj).2 e.le
  obtain ⟨a, ha, ha'⟩ := hA j _ oA
  obtain ⟨b, hb, hb'⟩ := hB (k - j) _ oB
  let c : V → ℕ := fun v => if v ∈ A then (if a v < j then a v else k) else j + b v
  have eA : ∀ v ∈ A, c v = if a v < j then a v else k := fun v hv => by simp [c, hv]
  have eB : ∀ v ∈ B, c v = j + b v := fun v hv => by
    simp [c, Finset.disjoint_right.1 hJ.disj hv]
  have lA : ∀ v ∈ A, c v < k → c v = a v ∧ a v < j := by
    intro v hv h
    rw [eA v hv] at h ⊢
    split_ifs at h ⊢ with h'
    · exact ⟨rfl, h'⟩
    · omega
  refine ⟨c, ?_, ?_⟩
  · intro u hu v hv huv hk
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · have h1 := lA u hu hk
      have h2 := lA v hv (huv ▸ hk)
      exact ha u hu v hv (by omega) h1.2
    · have h1 := lA u hu hk
      have h2 := eB v hv
      omega
    · exact hJ.no_back v hv u hu
    · have h1 := eB u hu
      have h2 := eB v hv
      exact hb u hu v hv (by omega) (by omega)
  · intro p hp
    have h1 := ha' _ (List.mem_map.2 ⟨p, hp, rfl⟩ : p.filter (· ∈ A) ∈ proj A L)
    have h2 := hb' _ (List.mem_map.2 ⟨p, hp, rfl⟩ : p.filter (· ∈ B) ∈ proj B L)
    have hsub : seen a j (p.filter (· ∈ A)) ∪
        (seen b (k - j) (p.filter (· ∈ B))).image (j + ·) ⊆ seen c k p := by
      intro i hi
      rcases Finset.mem_union.1 hi with hi | hi
      · obtain ⟨⟨v, hv, rfl⟩, hlt⟩ := mem_seen.1 hi
        rw [List.mem_filter] at hv
        refine mem_seen.2 ⟨⟨v, hv.1, ?_⟩, by omega⟩
        rw [eA v (by simpa using hv.2), ite_eq_left hlt]
      · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨⟨v, hv, rfl⟩, hlt⟩ := mem_seen.1 hi'
        rw [List.mem_filter] at hv
        exact mem_seen.2 ⟨⟨v, hv.1, eB v (by simpa using hv.2)⟩, by omega⟩
    have hdis : Disjoint (seen a j (p.filter (· ∈ A)))
        ((seen b (k - j) (p.filter (· ∈ B))).image (j + ·)) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hi'
      have := (mem_seen.1 hi).2
      omega
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (add_right_injective j)] at h3
    have := hterm p hp
    omega

/-! ### Bidirected joins -/

/-- The `A`-runs of the long paths together with the short paths form an optimal partition of
`A` at a parameter `d` for which `t + |B|` is an optimal budget and the short paths are short. -/
lemma BiJoin.runs_isOpt {P Q : List (List V)} (hL : IsFull G (A ∪ B) (P ++ Q))
    (hB : ∀ b ∈ B, b ∈ P.flatten) (hP : IsMaxPack G A t (allRuns B P)) (hAB : Disjoint A B)
    {d : ℕ}
    (hQ : ∀ p ∈ Q, p.length ≤ d) (hd : IsBudget G A d t) :
    IsOpt G A d (allRuns B P ++ Q) := by
  have hn := hL.nodup
  rw [List.flatten_append, List.nodup_append] at hn
  have hPQ : ∀ v ∈ P.flatten, v ∉ Q.flatten := fun v h1 h2 => hn.2.2 v h1 v h2 rfl
  have hQp : IsPack G A Q := by
    have h := hL.toIsPack.sublist (List.sublist_append_right P Q)
    refine ⟨h.nodup, fun v hv => ?_, h.chain⟩
    exact (Finset.mem_union.1 (h.sub v hv)).resolve_right fun hv' => hPQ v (hB v hv') hv
  have hf : IsFull G A (allRuns B P ++ Q) := by
    refine ⟨hP.toIsPack.append hQp fun v hv => ?_, fun v hv => ?_⟩
    · rw [flatten_allRuns, List.mem_filter] at hv
      exact hPQ v hv.1
    · have h1 := hL.cover v (Finset.mem_union_left _ hv)
      rw [List.flatten_append, List.mem_append] at h1 ⊢
      refine h1.imp_left fun h1 => ?_
      rw [flatten_allRuns, List.mem_filter]
      exact ⟨h1, by simpa using Finset.disjoint_left.1 hAB hv⟩
  refine ⟨hf, fun M hM => ?_⟩
  have h1 := hd.le_cost hM
  have h2 := hf.card_eq
  have h3 := cost_le_mul (k := d) (L := allRuns B P)
  have h4 := Nat.mul_le_mul_left d hP.length_le
  rw [List.flatten_append, List.length_append, hP.eq_lam] at h2
  rw [cost_append, cost_eq_cov hQ]
  omega

/-- Section 3: a bidirected join inherits the strong statement from its larger side. -/
lemma BiJoin.strong (hJ : BiJoin G A B) (hb : B.card ≤ A.card + 1) (cA : Concave (lam G A))
    (hloop : ∀ v ∈ A ∪ B, ¬ G.Adj v v) (hA : Strong G A) : Strong G (A ∪ B) := by
  intro k L hL
  obtain ⟨hmax, hbud⟩ := hL.long
  have hfull : IsFull G (A ∪ B) (long k L ++ short k L) := hL.1.perm long_short_perm.symm
  have hmem : ∀ p ∈ L, p ∈ long k L ∨ p ∈ short k L := fun p hp => by
    rwa [← List.mem_append, long_short_perm.mem_iff]
  have hlong : ∀ p ∈ long k L, k < p.length := fun p hp => (mem_long.1 hp).2
  have hshort : ∀ p ∈ short k L, p.length ≤ k := fun p hp => (mem_short.1 hp).2
  have hn := hfull.nodup
  rw [List.flatten_append, List.nodup_append] at hn
  generalize ht : (long k L).length = t at hmax hbud
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · -- no long path
    have hnil := List.length_eq_zero_iff.1 ht
    exact exists_col_of_short hloop hL fun p hp => (hmem p hp).elim
      (fun h => by simp [hnil] at h) (hshort p)
  obtain ⟨hBl, hR⟩ := hJ.maxPack_runs hb ht0 hmax
  have hsA : ∀ p ∈ short k L, ∀ v ∈ p, v ∈ A ∧ v ∉ (long k L).flatten := by
    intro p hp v hv
    have h1 : v ∈ (short k L).flatten := List.mem_flatten.2 ⟨p, hp, hv⟩
    have h2 : v ∉ (long k L).flatten := fun h => hn.2.2 v h v h1 rfl
    have h3 := hfull.sub v (by rw [List.flatten_append]; exact List.mem_append_right _ h1)
    exact ⟨(Finset.mem_union.1 h3).resolve_right fun h => h2 (hBl v h), h2⟩
  have hup : lam G A (t + B.card + 1) ≤ lam G A (t + B.card) + k := by
    have := hbud (t + 1)
    rw [hJ.lam_eq hb ht0, hJ.lam_eq hb (by omega), Nat.mul_succ,
      show t + 1 + B.card = t + B.card + 1 by omega] at this
    omega
  have hruns : ∀ p ∈ long k L, ∃ r ∈ allRuns B (long k L), ∀ v ∈ r, v ∈ p ∧ v ∈ A := by
    intro p hp
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos
      (show 0 < (runs B p).length by rw [length_runs]; omega)
    have hr' : r ∈ allRuns B (long k L) := List.mem_flatMap.2 ⟨p, hp, hr⟩
    refine ⟨r, hr', fun v hv => ⟨?_, hR.sub v (List.mem_flatten.2 ⟨r, hr', hv⟩)⟩⟩
    have : v ∈ (runs B p).flatten := List.mem_flatten.2 ⟨r, hr, hv⟩
    rw [flatten_runs] at this
    exact (List.mem_filter.1 this).1
  obtain ⟨m, hm⟩ : ∃ m, t + B.card = m + 1 := ⟨t + B.card - 1, by omega⟩
  rcases Nat.lt_or_ge 1 t with ht2 | ht1
  · -- at least two long paths: every run has at least `k` vertices
    have hdown : lam G A m + k ≤ lam G A (m + 1) := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have := hbud s
      rw [hJ.lam_eq hb ht0, hJ.lam_eq hb (by omega), Nat.mul_succ, hm,
        show s + B.card = m by omega] at this
      omega
    rw [hm] at hR hup
    have hopt := BiJoin.runs_isOpt hfull hBl hR hJ.disj hshort
      (cA.budget hup fun s hs => by obtain rfl : s = m := by omega
                                    exact hdown)
    obtain ⟨a, ha, ha'⟩ := hA k _ hopt
    have eA : ∀ v ∈ A, (if v ∈ A then a v else k) = a v := fun v hv => by simp [hv]
    refine ⟨fun v => if v ∈ A then a v else k, ?_, ?_⟩
    · intro u _ v _ huv hk
      by_cases h1 : u ∈ A
      · by_cases h2 : v ∈ A
        · simp only [h1, h2, ite_true] at huv hk
          exact ha u h1 v h2 huv hk
        · simp only [h1, h2, ite_true, ite_false] at huv hk
          omega
      · simp [h1] at hk
    · intro p hp
      rcases hmem p hp with hp | hp
      · obtain ⟨r, hr, hrp⟩ := hruns p hp
        have h1 := ha' r (List.mem_append_left _ hr)
        have h2 := hR.gain_le hr
        rw [← seen_congr fun v hv => eA v (hrp v hv).2] at h1
        have h3 := Finset.card_le_card
          (seen_mono (c := fun v => if v ∈ A then a v else k) (k := k) fun v hv => (hrp v hv).1)
        omega
      · rw [seen_congr fun v hv => eA v (hsA p hp v hv).1]
        exact ha' p (List.mem_append_right _ hp)
  · -- one long path: use the last packing gain `d` as the parameter on `A`
    obtain rfl : t = 1 := by omega
    obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 ht
    have hmono := lam_mono (G := G) (S := A) (Nat.le_add_right (m + 1) 1)
    have hconc : lam G A m + lam G A (m + 1 + 1) ≤ lam G A (m + 1) + lam G A (m + 1) := cA m
    rw [hm] at hR hup
    obtain ⟨d, hd⟩ : ∃ d, lam G A (m + 1 + 1) = lam G A (m + 1) + d :=
      ⟨_, (Nat.add_sub_cancel' hmono).symm⟩
    have hsd : ∀ p ∈ short k L, p.length ≤ d := by
      intro p hp
      have hpk : IsPack G A ([p] ++ allRuns B (long k L)) := by
        refine IsPack.append ⟨?_, ?_, ?_⟩ hR.toIsPack ?_
        · rw [List.flatten_singleton]
          exact (List.nodup_flatten.1 hn.2.1).1 p hp
        · rw [List.flatten_singleton]
          exact fun v hv => (hsA p hp v hv).1
        · intro r hr
          rw [List.mem_singleton.1 hr]
          exact hL.1.chain p (mem_short.1 hp).1
        · intro v hv hv'
          rw [List.flatten_singleton] at hv
          rw [flatten_allRuns] at hv'
          exact (hsA p hp v hv).2 (List.mem_filter.1 hv').1
      have h1 := hpk.le_lam (t := m + 1 + 1) (by
        have := hR.length_le
        rw [List.length_append, List.length_singleton]
        omega)
      rw [List.flatten_append, List.length_append, hR.eq_lam, List.flatten_singleton] at h1
      omega
    have hopt := BiJoin.runs_isOpt hfull hBl hR hJ.disj hsd
      (cA.budget hd.le fun s hs => by obtain rfl : s = m := by omega
                                      omega)
    obtain ⟨a, ha, ha'⟩ := hA d _ hopt
    have hqm : q ∈ long k L := by simp [hq]
    obtain ⟨r, hr, hrp⟩ := hruns q hqm
    have h1 := ha' r (List.mem_append_left _ hr)
    have h2 := hR.gain_le hr
    have hqf : (long k L).flatten = q := by simp [hq]
    obtain ⟨c, hc, hcq, hcs⟩ := exists_fresh (S := A ∪ B) (q := q) (r := r) ha hloop
      (by rw [← hqf]; exact hn.1) (show d ≤ k by omega) (hlong q hqm).le hrp (by omega)
    refine ⟨c, hc, fun p hp => ?_⟩
    rcases hmem p hp with hp | hp
    · rw [hq, List.mem_singleton] at hp
      exact (min_le_left _ _).trans (hp ▸ hcq)
    · have h3 := ha' p (List.mem_append_right _ hp)
      have h4 := Finset.card_le_card (hcs p (by rw [← hqf]; exact hsA p hp))
      have := hsd p hp
      omega

/-! ### All directed cographs -/

lemma strong_single {v : V} (hv : ¬ G.Adj v v) : Strong G {v} := by
  intro k L hL
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ => 0, fun _ _ _ _ _ h => absurd h (by omega), fun p _ => by simp⟩
  · refine exists_col_of_short (by simpa using hv) hL fun p hp => ?_
    have h1 : p.length ≤ L.flatten.length := (List.infix_of_mem_flatten hp).length_le
    have h2 := hL.1.toIsPack.le_card
    rw [Finset.card_singleton] at h2
    omega

/-- Every directed cograph satisfies the strong statement at every parameter. -/
theorem CographOn.strong (h : CographOn G S) : Strong G S :=
  (h.inductionLarger (P := fun S => CographOn G S ∧ Strong G S)
    (fun v hv => ⟨.single v hv, strong_single hv⟩)
    (fun _ _ hA hB hU => ⟨.disjUnion hA.1 hB.1 hU, hU.strong hA.2 hB.2⟩)
    (fun _ _ hA hB hJ => ⟨.ordJoin hA.1 hB.1 hJ,
      hJ.strong hA.1.concave hB.1.concave hA.2 hB.2⟩)
    (fun _ _ hA hB hJ hb => ⟨.biJoin hA.1 hB.1 hJ,
      hJ.strong hb hA.1.concave (CographOn.biJoin hA.1 hB.1 hJ).loopless hA.2⟩)).2

end BergeStrongDirectedCographs
