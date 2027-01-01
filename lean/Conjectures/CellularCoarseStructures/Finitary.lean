import Conjectures.CellularCoarseStructures.Step
import Mathlib.Data.Finset.Order
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List

/-!
# An inseparated cellular finitary coarse structure

Sections 5.4 and 5.5 of the written proof: Theorem 1(1), which answers Problem 2.7.
-/

namespace CellularCoarseStructures

open Set Cardinal

variable {O : HIdx → Set (Set ℕ)}

/-! ### The levels -/

/-- There are levels at all `α < 𝔥` satisfying the conditions. -/
theorem exists_levels (hO : ∀ a, DenseOpen (O a)) :
    ∃ lv : HIdx → Level, ∀ α, LevelOK O α (fun β => lv β.1) (lv α) := by
  have : Nonempty Level := ⟨⟨∅, ∅⟩⟩
  let lv : HIdx → Level := wellFounded_lt.fix fun α prev =>
    Classical.epsilon (LevelOK O α fun β => prev β.1 β.2)
  have heq : ∀ α, lv α = Classical.epsilon (LevelOK O α fun β => lv β.1) := fun α =>
    wellFounded_lt.fix_eq _ α
  refine ⟨lv, fun α => ?_⟩
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hg : Good O (α := α) fun β => lv β.1 := fun β => ih β.1 β.2
    have h := Classical.epsilon_spec (exists_level (fun β : Iio α => lv β.1) hO hg)
    rwa [← heq α] at h

section

variable {lv : HIdx → Level} (hlv : ∀ α, LevelOK O α (fun β => lv β.1) (lv α))

/-- The levels below `α`. -/
abbrev below (lv : HIdx → Level) (α : HIdx) : Hist α := fun β => lv β.1

include hlv

theorem good_below (α : HIdx) : Good O (below lv α) := fun β => hlv β.1

/-! ### Lemma 5.3: all pairs of infinite sets are treated -/

/-- The family at level `α` has two members meeting `Z` in infinite sets. -/
def Splits (lv : HIdx → Level) (α : HIdx) (Z : Set ℕ) : Prop :=
  ∃ M ∈ (lv α).T, ∃ N ∈ (lv α).T, M ≠ N ∧ (Z ∩ M).Infinite ∧ (Z ∩ N).Infinite

theorem exists_splits (hO : ∀ a, DenseOpen (O a)) (hbad : ∀ B : Set ℕ, B.Infinite → ∃ a, B ∉ O a)
    (Z : Set ℕ) (hZ : Z.Infinite) : ∃ α, Splits lv α Z := by
  by_contra! hc
  obtain ⟨α, hα⟩ := hbad Z hZ
  obtain ⟨N, hN, hinf⟩ := (hlv α).max Z hZ
  have hsub : AlmostSub Z N := by
    by_contra h
    obtain ⟨M, hM, hinfM⟩ := (hlv α).max (Z \ N) h
    refine hc α ⟨M, hM, N, hN, ?_, hinfM.mono (inter_subset_inter_left _ sdiff_subset), hinf⟩
    rintro rfl
    obtain ⟨x, hx⟩ := hinfM.nonempty
    exact hx.1.2 hx.2
  -- so `Z` belongs to the dense open family
  exact hα ((hO α).mono N ((hlv α).dense hN) Z hZ hsub)

/-- Splitting persists to higher levels. -/
theorem Splits.of_lt {α β : HIdx} (hαβ : α < β) {Z : Set ℕ} (h : Splits lv α Z) :
    Splits lv β Z := by
  obtain ⟨M, hM, N, hN, hne, hZM, hZN⟩ := h
  have key : ∀ M ∈ (lv α).T, (Z ∩ M).Infinite →
      ∃ M' ∈ (lv β).T, (Z ∩ M').Infinite ∧ AlmostSub M' M := by
    intro M hM hZM
    obtain ⟨M', hM', hinf⟩ := (hlv β).max _ hZM
    obtain ⟨M'', hM'', hsub⟩ := (hlv β).refine_below M' hM' ⟨α, hαβ⟩
    have h1 : AlmostSub (Z ∩ M ∩ M') M := .of_subset fun x hx => hx.1.2
    have h2 : AlmostSub (Z ∩ M ∩ M') M'' :=
      (AlmostSub.of_subset inter_subset_right).trans hsub
    obtain rfl : M'' = M := (hlv α).ad _ hM'' _ hM (AlmostSub.infinite_inter hinf h2 h1)
    exact ⟨M', hM', hinf.mono fun x hx => ⟨hx.1.1, hx.2⟩, hsub⟩
  obtain ⟨M', hM', hZM', hsubM⟩ := key M hM hZM
  obtain ⟨N', hN', hZN', hsubN⟩ := key N hN hZN
  refine ⟨M', hM', N', hN', ?_, hZM', hZN'⟩
  rintro rfl
  have hinf : M'.Infinite := (hlv β).inf _ hM'
  exact hne ((hlv α).ad _ hM _ hN (AlmostSub.infinite_inter hinf hsubM hsubN))

/-- Above some level there are `𝔠` branches which meet `X`. -/
theorem exists_many_branches (hO : ∀ a, DenseOpen (O a))
    (hbad : ∀ B : Set ℕ, B.Infinite → ∃ a, B ∉ O a) (X : Set ℕ) (hX : X.Infinite) :
    ∃ α₀ : HIdx, ∀ α, α₀ ≤ α → 𝔠 ≤ #{b : Br (below lv α) | Meets (below lv α) X b} := by
  classical
  -- a level which splits finitely many sets
  have hsplit : ∀ (n : ℕ) (s : Finset (Set ℕ)), ∃ α : HIdx,
      ∀ Z ∈ s, Z.Infinite → Splits lv α Z := by
    intro _ s
    induction s using Finset.induction with
    | empty => exact ⟨Classical.arbitrary _, by simp⟩
    | insert Z s _ ih =>
      obtain ⟨α, hα⟩ := ih
      by_cases hZ : Z.Infinite
      · obtain ⟨β, hβ⟩ := exists_splits hlv hO hbad Z hZ
        obtain ⟨γ, hγ⟩ := exists_gt (max α β)
        refine ⟨γ, fun W hW hWinf => ?_⟩
        rcases Finset.mem_insert.1 hW with rfl | hW
        · exact hβ.of_lt hlv ((le_max_right _ _).trans_lt hγ)
        · exact (hα W hW hWinf).of_lt hlv ((le_max_left _ _).trans_lt hγ)
      · refine ⟨α, fun W hW hWinf => ?_⟩
        rcases Finset.mem_insert.1 hW with rfl | hW
        exacts [absurd hWinf hZ, hα W hW hWinf]
  -- two disjoint pieces of each split set
  have hpieces : ∀ (α : HIdx) (Z : Set ℕ), ∃ p : Set ℕ × Set ℕ, Splits lv α Z →
      p.1 ∈ (lv α).T ∧ p.2 ∈ (lv α).T ∧ p.1 ≠ p.2 ∧ (Z ∩ p.1).Infinite ∧
        (Z ∩ p.2).Infinite := by
    intro α Z
    by_cases h : Splits lv α Z
    · obtain ⟨M, hM, N, hN, hne, h1, h2⟩ := h
      exact ⟨(M, N), fun _ => ⟨hM, hN, hne, h1, h2⟩⟩
    · exact ⟨(∅, ∅), fun h' => absurd h' h⟩
  choose piece hpiece using hpieces
  let child : HIdx → Set ℕ → Bool → Set ℕ := fun α Z i =>
    Z ∩ bif i then (piece α Z).2 else (piece α Z).1
  -- the tree of sets, level by level
  let pick : ℕ → Finset (Set ℕ) → HIdx := fun n s => (hsplit n s).choose
  have hpick : ∀ n s, ∀ Z ∈ s, Z.Infinite → Splits lv (pick n s) Z := fun n s =>
    (hsplit n s).choose_spec
  let level : ℕ → Finset (Set ℕ) := fun n =>
    Nat.rec {X} (fun k s => s.image (fun Z => child (pick k s) Z false) ∪
      s.image (fun Z => child (pick k s) Z true)) n
  let a : ℕ → HIdx := fun n => pick n (level n)
  have hlevel : ∀ n, level (n + 1) = (level n).image (fun Z => child (a n) Z false) ∪
      (level n).image (fun Z => child (a n) Z true) := fun _ => rfl
  have hinf : ∀ n, ∀ Z ∈ level n, Z.Infinite := by
    intro n
    induction n with
    | zero =>
      intro Z hZ
      rw [show level 0 = {X} from rfl, Finset.mem_singleton] at hZ
      rwa [hZ]
    | succ n ih =>
      intro W hW
      rw [hlevel, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hW
      rcases hW with ⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩
      · exact (hpiece _ _ (hpick n _ Z hZ (ih Z hZ))).2.2.2.1
      · exact (hpiece _ _ (hpick n _ Z hZ (ih Z hZ))).2.2.2.2
  obtain ⟨α₀, hα₀⟩ := exists_upperBound a
  refine ⟨α₀, fun α hα => ?_⟩
  -- a branch for each path of the tree
  let Z : (ℕ → Bool) → ℕ → Set ℕ := fun x n =>
    Nat.rec X (fun k Z => child (a k) Z (x k)) n
  have hZsucc : ∀ x n, Z x (n + 1) = child (a n) (Z x n) (x n) := fun _ _ => rfl
  have hZmem : ∀ x n, Z x n ∈ level n := by
    intro x n
    induction n with
    | zero => exact Finset.mem_singleton_self X
    | succ n ih =>
      rw [hlevel, Finset.mem_union, hZsucc]
      cases x n
      exacts [Or.inl (Finset.mem_image_of_mem _ ih), Or.inr (Finset.mem_image_of_mem _ ih)]
  have hbranch : ∀ x : ℕ → Bool, ∃ b : Br (below lv α), ∃ A ⊆ X, Lies A b.1 ∧
      ∀ n, AlmostSub A (Z x (n + 1)) := by
    intro x
    obtain ⟨B, hBX, hB, hBZ⟩ := exists_pseudoInter (Z x) (fun n => hinf n _ (hZmem x n))
      (fun n => by rw [hZsucc]; exact inter_subset_left)
    obtain ⟨A, hAB, hA, b, hb, hlies⟩ :=
      exists_lies_subset (below lv α) (good_below hlv α) B hB
    exact ⟨⟨b, hb⟩, A, hAB.trans hBX, hlies, fun n =>
      (AlmostSub.of_subset hAB).trans (hBZ (n + 1))⟩
  choose br A hAX hlies hAZ using hbranch
  have hinj : Function.Injective br := by
    intro x y hxy
    by_contra hne
    -- the first place where the two paths differ
    have hex : ∃ n, x n ≠ y n := Function.ne_iff.1 hne
    set n := Nat.find hex with hn
    have hZeq : Z x n = Z y n := by
      have : ∀ m ≤ n, Z x m = Z y m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have : x m = y m := not_not.1 (Nat.find_min hex (by omega : m < n))
          rw [hZsucc, hZsucc, ih (by omega), this]
      exact this n le_rfl
    have hsp := hpiece _ _ (hpick n _ _ (hZmem x n) (hinf n _ (hZmem x n)))
    have han : a n < α := (hα₀ n).trans_le hα
    have hmem : ∀ z : ℕ → Bool, Z z n = Z x n →
        (bif z n then (piece (a n) (Z x n)).2 else (piece (a n) (Z x n)).1) ∈ (lv (a n)).T ∧
          (br z).1 ⟨a n, han⟩ =
            (bif z n then (piece (a n) (Z x n)).2 else (piece (a n) (Z x n)).1) := by
      intro z hz
      have hM : (bif z n then (piece (a n) (Z x n)).2 else (piece (a n) (Z x n)).1) ∈
          (lv (a n)).T := by
        cases z n
        exacts [hsp.1, hsp.2.1]
      refine ⟨hM, (hlv (a n)).ad _ ((br z).2.1 ⟨a n, han⟩) _ hM ?_⟩
      refine AlmostSub.infinite_inter (hlies z).1 ((hlies z).2 _) ?_
      refine (hAZ z n).trans (.of_subset ?_)
      rw [hZsucc, hz]
      exact inter_subset_right
    have h1 := hmem x rfl
    have h2 := hmem y hZeq.symm
    rw [← hxy] at h2
    have heq := h1.2.symm.trans h2.2
    have hxyn : x n ≠ y n := Nat.find_spec hex
    have key : ∀ i j : Bool, i ≠ j →
        (bif i then (piece (a n) (Z x n)).2 else (piece (a n) (Z x n)).1) ≠
          (bif j then (piece (a n) (Z x n)).2 else (piece (a n) (Z x n)).1) := by
      have hne12 : (piece (a n) (Z x n)).1 ≠ (piece (a n) (Z x n)).2 := hsp.2.2.1
      intro i j
      cases i <;> cases j <;> simp [hne12, hne12.symm]
    exact key _ _ hxyn heq
  have hmeets : ∀ x, br x ∈ {b : Br (below lv α) | Meets (below lv α) X b} := fun x =>
    ⟨A x, hAX x, hlies x⟩
  have := mk_le_of_injective (f := fun x => (⟨br x, hmeets x⟩ :
    {b : Br (below lv α) | Meets (below lv α) X b}))
    (fun x y h => hinj (congrArg Subtype.val h))
  rwa [show #(ℕ → Bool) = 𝔠 by simp] at this

end

/-! ### Lemma 5.4: finitely many links -/

section

variable {O : HIdx → Set (Set ℕ)} {α : HIdx} {h : Hist α} (hg : Good O h)

/-- The branches reached from `b` by walks with links in `Φ`. -/
def orbit (h : Hist α) (Φ : Finset Label) (b : Iio α → Set ℕ) : Set (Iio α → Set ℕ) :=
  {c | ∃ w, Walk h b w c ∧ ∀ x ∈ w, x ∈ Φ}

include hg

/-- Two branches reached from `c` by links of levels below `β`, on both of which a link of
level `β` acts, are equal, and the two links are equal. -/
theorem acting_unique {β : Iio α} {Φ : Finset Label} (hΦ : ∀ y ∈ Φ, y.1 < β.1)
    {c d e : Iio α → Set ℕ} (hd : d ∈ orbit h Φ c) (he : e ∈ orbit h Φ c) {x y : Label}
    (hx : Acts h x d) (hy : Acts h y e) (hxβ : x.1 = β.1) (hyβ : y.1 = β.1) :
    d = e ∧ x = y := by
  obtain ⟨u, hu, huΦ⟩ := hd
  obtain ⟨v, hv, hvΦ⟩ := he
  obtain ⟨w, hw, hred, -, hsub⟩ := ((hu.reverse hg).append hv).reduce hg
  have hwlt : ∀ z ∈ w, z.1 < β.1 := by
    intro z hz
    rcases List.mem_append.1 (hsub hz) with hz | hz
    exacts [hΦ z (huΦ z (List.mem_reverse.1 hz)), hΦ z (hvΦ z hz)]
  have hres := hw.restr hg β hwlt
  have hdb := hw.isBranch_left
  have heb := hw.isBranch_right
  have hxk : x.2 ∈ (h β).L ∧ x.2.IsEnd (d β) := by
    obtain ⟨_, hk, hend⟩ := hx
    have hxx : (⟨x.1, ‹_›⟩ : Iio α) = β := Subtype.ext hxβ
    rw [hxx] at hk hend
    exact ⟨hk, hend⟩
  have hyk : y.2 ∈ (h β).L ∧ y.2.IsEnd (e β) := by
    obtain ⟨_, hk, hend⟩ := hy
    have hyy : (⟨y.1, ‹_›⟩ : Iio α) = β := Subtype.ext hyβ
    rw [hyy] at hk hend
    exact ⟨hk, hend⟩
  have hEE : d β = e β := (hg β).separated _ hxk.1 _ hyk.1 _ _ hxk.2 hyk.2 _ _ _
    (hdb.lies_apply hg β) (heb.lies_apply hg β) hres
  have hxy : x = y := Prod.ext (hxβ.trans hyβ.symm)
    ((hg β).uniq _ hxk.1 _ hyk.1 _ hxk.2 (hEE ▸ hyk.2))
  have hr : initPart d β = initPart e β :=
    lies_unique (hg.restr β) (hdb.restrict β) (heb.restrict β) (hdb.lies_apply hg β)
      (hEE ▸ heb.lies_apply hg β)
  rw [← hr] at hres
  have hw0 := eq_nil_of_walk_self β.1 _ (hg.restr β) _ w hres hred
  subst hw0
  cases hw
  exact ⟨rfl, hxy⟩

/-- Every orbit has at most `2 ^ m` elements, where `m` is the number of levels. -/
theorem orbit_card (S : Finset HIdx) : ∀ (Φ : Finset Label), (∀ x ∈ Φ, x.1 ∈ S) →
    ∀ b, IsBranch h b → ∃ t : Finset (Iio α → Set ℕ), t.card ≤ 2 ^ S.card ∧
      orbit h Φ b ⊆ t := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro Φ hΦ b _
    refine ⟨{b}, by simp, fun c hc => ?_⟩
    obtain ⟨w, hw, hwΦ⟩ := hc
    cases w with
    | nil => cases hw; simp
    | cons x w => exact absurd (hΦ x (hwΦ x (List.mem_cons_self ..))) (by simp)
  | insert β S hβ ih =>
    intro Φ hΦ b hb
    set Φ' := Φ.filter fun x => x.1 ≠ β with hΦ'
    have hΦ'S : ∀ x ∈ Φ', x.1 ∈ S := by
      intro x hx
      rw [hΦ', Finset.mem_filter] at hx
      exact (Finset.mem_insert.1 (hΦ x hx.1)).resolve_left hx.2
    have hβS : β ∉ S := fun h => lt_irrefl _ (hβ _ h)
    rw [Finset.card_insert_of_notMem hβS, pow_succ, mul_two]
    -- a set which is closed under all links of `Φ` contains the orbit
    have hclosed : ∀ U : Set (Iio α → Set ℕ), b ∈ U →
        (∀ e ∈ U, ∀ y ∈ Φ, IsBranch h e → Acts h y e → act h y e ∈ U) → orbit h Φ b ⊆ U := by
      rintro U hbU hU c ⟨w, hw, hwΦ⟩
      induction hw with
      | nil => exact hbU
      | cons he hy _ ihw =>
        exact ihw (act_spec hg he hy).1
          (hU _ hbU _ (hwΦ _ (List.mem_cons_self ..)) he hy)
          fun z hz => hwΦ z (List.mem_cons_of_mem _ hz)
    have hself : ∀ c, IsBranch h c → c ∈ orbit h Φ' c := fun c hc =>
      ⟨[], .nil c hc, by simp⟩
    have hstep : ∀ c, ∀ e ∈ orbit h Φ' c, ∀ y ∈ Φ, y.1 ≠ β → Acts h y e →
        act h y e ∈ orbit h Φ' c := by
      rintro c e ⟨w, hw, hwΦ⟩ y hy hyβ hact
      have he := hw.isBranch_right
      refine ⟨w ++ [y], hw.append (.cons he hact (.nil _ (act_spec hg he hact).1)), ?_⟩
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hwΦ z hz
      · rw [List.mem_singleton.1 hz, hΦ', Finset.mem_filter]
        exact ⟨hy, hyβ⟩
    by_cases hex : ∃ d ∈ orbit h Φ' b, ∃ x ∈ Φ, x.1 = β ∧ Acts h x d
    · obtain ⟨d, hd, x, hx, hxβ, hact⟩ := hex
      have hxα : β < α := by
        obtain ⟨hx', -⟩ := hact
        exact hxβ ▸ hx'
      have hdb : IsBranch h d := by
        obtain ⟨w, hw, -⟩ := hd
        exact hw.isBranch_right
      have hdb' := (act_spec hg hdb hact).1
      have hlt : ∀ y ∈ Φ', y.1 < β := fun y hy => hβ _ (hΦ'S y hy)
      obtain ⟨t₁, ht₁, hsub₁⟩ := ih Φ' hΦ'S b hb
      obtain ⟨t₂, ht₂, hsub₂⟩ := ih Φ' hΦ'S _ hdb'
      refine ⟨t₁ ∪ t₂, (Finset.card_union_le _ _).trans (Nat.add_le_add ht₁ ht₂), ?_⟩
      have key : orbit h Φ b ⊆ orbit h Φ' b ∪ orbit h Φ' (act h x d) := by
        refine hclosed _ (Or.inl (hself b hb)) fun e he y hy heb hye => ?_
        by_cases hyβ : y.1 = β
        · rcases he with he | he
          · obtain ⟨rfl, rfl⟩ := acting_unique hg (β := ⟨β, hxα⟩) hlt he hd hye hact hyβ hxβ
            exact Or.inr (hself _ hdb')
          · obtain ⟨rfl, rfl⟩ := acting_unique hg (β := ⟨β, hxα⟩) hlt he (hself _ hdb') hye
              (acts_act hg hdb hact) hyβ hxβ
            rw [act_act hg hdb hact]
            exact Or.inl hd
        · rcases he with he | he
          exacts [Or.inl (hstep _ e he y hy hyβ hye), Or.inr (hstep _ e he y hy hyβ hye)]
      intro c hc
      rw [Finset.coe_union]
      exact (key hc).imp (fun h => hsub₁ h) fun h => hsub₂ h
    · obtain ⟨t, ht, hsub⟩ := ih Φ' hΦ'S b hb
      refine ⟨t, ht.trans (Nat.le_add_right _ _), (hclosed _ (hself b hb) ?_).trans hsub⟩
      intro e he y hy _ hye
      by_cases hyβ : y.1 = β
      · exact absurd ⟨e, he, y, hy, hyβ, hye⟩ hex
      · exact hstep _ e he y hy hyβ hye

end

/-! ### The classes of the relation generated by finitely many links -/

/-- The smallest equivalence relation containing the graphs of the links in `Φ`. -/
def linkSetoid (Φ : Finset Label) : Setoid ℕ where
  r p q := ∃ w : List Label, (∀ x ∈ w, x ∈ Φ) ∧ wmap w p = q
  iseqv := by
    refine ⟨fun p => ⟨[], by simp, rfl⟩, ?_, ?_⟩
    · rintro p q ⟨w, hw, rfl⟩
      exact ⟨w.reverse, fun x hx => hw x (List.mem_reverse.1 hx), by
        rw [wmap_reverse, Equiv.symm_apply_apply]⟩
    · rintro p q r ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u ++ v, fun x hx => (List.mem_append.1 hx).elim (hu x) (hv x), by
        rw [wmap_append, Equiv.trans_apply]⟩

theorem linkSetoid_mono {Φ Ψ : Finset Label} (h : Φ ⊆ Ψ) : linkSetoid Φ ≤ linkSetoid Ψ :=
  fun _ _ ⟨w, hw, e⟩ => ⟨w, fun x hx => h (hw x hx), e⟩

/-- Every letter of the word moves the point to which it is applied. -/
def Moves : ℕ → List Label → Prop
  | _, [] => True
  | p, x :: w => x.2.σ p ≠ p ∧ Moves (x.2.σ p) w

theorem exists_moves (w : List Label) : ∀ p, ∃ w' : List Label, Moves p w' ∧
    wmap w' p = wmap w p ∧ w'.length ≤ w.length ∧ ∀ x ∈ w', x ∈ w := by
  induction w with
  | nil => exact fun p => ⟨[], trivial, rfl, le_rfl, by simp⟩
  | cons x w ih =>
    intro p
    obtain ⟨w', h1, h2, h3, h4⟩ := ih (x.2.σ p)
    by_cases hx : x.2.σ p = p
    · rw [hx] at h1 h2
      refine ⟨w', h1, ?_, h3.trans (Nat.le_succ _), fun y hy => List.mem_cons_of_mem _ (h4 y hy)⟩
      simp [wmap, hx, h2]
    · refine ⟨x :: w', ⟨hx, h1⟩, ?_, Nat.succ_le_succ h3, fun y hy => ?_⟩
      · simpa [wmap] using h2
      · rcases List.mem_cons.1 hy with rfl | hy
        exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (h4 y hy)]

/-- If the class of `p` has more than `M` elements, then there are more than `M` points in
it which are reached by words of length at most `M`. -/
theorem exists_short_words (Φ : Finset Label) (p M : ℕ)
    (hbig : (M : ℕ∞) < {q | (linkSetoid Φ).r p q}.encard) :
    ∃ t : Finset ℕ, t.card = M + 1 ∧ ∀ q ∈ t, ∃ w : List Label, w.length ≤ M ∧
      (∀ x ∈ w, x ∈ Φ) ∧ wmap w p = q := by
  classical
  let R : ℕ → Finset ℕ := fun n => Nat.rec {p}
    (fun _ s => s ∪ Φ.biUnion fun x => s.image x.2.σ) n
  have hR : ∀ n, R (n + 1) = R n ∪ Φ.biUnion fun x => (R n).image x.2.σ := fun _ => rfl
  have hwords : ∀ n, ∀ q ∈ R n, ∃ w : List Label, w.length ≤ n ∧ (∀ x ∈ w, x ∈ Φ) ∧
      wmap w p = q := by
    intro n
    induction n with
    | zero =>
      intro q hq
      rw [show R 0 = {p} from rfl, Finset.mem_singleton] at hq
      exact ⟨[], le_rfl, by simp, by simp [wmap, hq]⟩
    | succ n ih =>
      intro q hq
      rw [hR, Finset.mem_union, Finset.mem_biUnion] at hq
      rcases hq with hq | ⟨x, hx, hq⟩
      · obtain ⟨w, hw, hwΦ, e⟩ := ih q hq
        exact ⟨w, hw.trans (Nat.le_succ _), hwΦ, e⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨w, hw, hwΦ, e⟩ := ih r hr
        refine ⟨w ++ [x], by simpa using hw, fun y hy => ?_, by
          rw [wmap_append, Equiv.trans_apply, e]; rfl⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact hwΦ y hy
        · rwa [List.mem_singleton.1 hy]
  have hgrow : M < (R M).card := by
    by_contra! hle
    -- otherwise the sets stop growing before `M`, and contain the whole class
    have hstab : ∃ n, R (n + 1) = R n ∧ (R n).card ≤ M := by
      by_contra! hc
      have : ∀ n ≤ M, n < (R n).card := by
        intro n
        induction n with
        | zero => intro _; exact Finset.card_pos.2 ⟨p, Finset.mem_singleton_self p⟩
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 : R n ⊂ R (n + 1) := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨hR n ▸ Finset.subset_union_left, fun e => ?_⟩
            have hmono : Monotone R := monotone_nat_of_le_succ fun k =>
              hR k ▸ Finset.subset_union_left
            exact absurd (hc n e.symm) (not_lt.2 ((Finset.card_le_card
              (hmono (by omega : n ≤ M))).trans hle))
          have := Finset.card_lt_card h2
          omega
      exact absurd (this M le_rfl) (not_lt.2 hle)
    obtain ⟨n, hn, hcard⟩ := hstab
    have hclosed : ∀ (w : List Label), (∀ x ∈ w, x ∈ Φ) → ∀ q ∈ R n, wmap w q ∈ R n := by
      intro w
      induction w with
      | nil => exact fun _ q hq => hq
      | cons x w ih =>
        intro hw q hq
        refine ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) _ ?_
        rw [← hn, hR, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨x, hw x (List.mem_cons_self ..), Finset.mem_image_of_mem _ hq⟩
    have hpn : p ∈ R n := by
      have hmono : Monotone R := monotone_nat_of_le_succ fun k =>
        hR k ▸ Finset.subset_union_left
      exact hmono (Nat.zero_le n) (Finset.mem_singleton_self p)
    have hsub : ∀ q, (linkSetoid Φ).r p q → q ∈ R n := by
      rintro q ⟨w, hw, rfl⟩
      exact hclosed w hw p hpn
    have h1 : {q | (linkSetoid Φ).r p q}.encard ≤ (R n).card := by
      rw [← encard_coe_eq_coe_finsetCard]
      exact encard_le_encard fun q hq => Finset.mem_coe.2 (hsub q hq)
    exact hbig.not_ge (h1.trans (by exact_mod_cast hcard))
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgrow)
  exact ⟨t, htc, fun q hq => hwords M q (ht hq)⟩

section

variable {O : HIdx → Set (Set ℕ)} {α : HIdx} {h : Hist α} (hg : Good O h)

include hg

/-- A word which moves every point of a set on `b` is the list of links of a walk from `b`. -/
theorem exists_walk_of_moves (w : List Label) (hw : ∀ x ∈ w, ∃ hx : x.1 < α,
    x.2 ∈ (h ⟨x.1, hx⟩).L) : ∀ b, IsBranch h b → ∀ A, Lies A b → (∀ p ∈ A, Moves p w) →
      ∃ c, Walk h b w c := by
  induction w with
  | nil => exact fun b hb _ _ _ => ⟨b, .nil b hb⟩
  | cons x w ih =>
    intro b hb A hA hmv
    obtain ⟨hxα, hk⟩ := hw x (List.mem_cons_self ..)
    set β : Iio α := ⟨x.1, hxα⟩ with hβ
    have hsub : A ⊆ A ∩ x.2.P ∪ A ∩ x.2.Q := by
      intro p hp
      rcases x.2.mem_end_of_ne (hmv p hp).1 with h | h
      exacts [Or.inl ⟨hp, h⟩, Or.inr ⟨hp, h⟩]
    obtain ⟨E, hE, hinf⟩ : ∃ E, x.2.IsEnd E ∧ (A ∩ E).Infinite := by
      rcases Set.infinite_union.1 (hA.1.mono hsub) with h | h
      exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
    have hET : E ∈ (h β).T := by
      have := (hg β).ends _ hk
      rcases hE with rfl | rfl
      exacts [this.1, this.2]
    have hEb : E = b β := (hg β).ad _ hET _ (hb.1 β) <| AlmostSub.infinite_inter hinf
      (.of_subset inter_subset_right) ((AlmostSub.of_subset inter_subset_left).trans (hA.2 β))
    have hact : Acts h x b := ⟨hxα, hk, hEb ▸ hE⟩
    have h1 := act_spec hg hb hact
    obtain ⟨c, hc⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) _ h1.1 _ (h1.2 A hA)
      (by
        rintro _ ⟨p, hp, rfl⟩
        exact (hmv p hp).2)
    exact ⟨c, .cons hb hact hc⟩

/-- **Lemma 5.4**: all but finitely many classes of the relation generated by `Φ` have at
most `2 ^ m` elements. -/
theorem finite_big_classes (Φ : Finset Label)
    (hΦ : ∀ x ∈ Φ, ∃ hx : x.1 < α, x.2 ∈ (h ⟨x.1, hx⟩).L) :
    {p | ((2 ^ (Φ.image Prod.fst).card : ℕ) : ℕ∞) <
      {q | (linkSetoid Φ).r p q}.encard}.Finite := by
  classical
  set M := 2 ^ (Φ.image Prod.fst).card with hM
  by_contra hinf
  set S := {p | (M : ℕ∞) < {q | (linkSetoid Φ).r p q}.encard} with hS
  -- choose `M + 1` moving words for each point of `S`
  let Ws : Set (Fin (M + 1) → List Φ) := {W | ∀ i, (W i).length ≤ M}
  have hWs : Ws.Finite := by
    have := Set.Finite.pi' (t := fun _ : Fin (M + 1) => {l : List Φ | l.length ≤ M})
      fun _ => List.finite_length_le Φ M
    exact this
  have hex : ∀ p ∈ S, ∃ W ∈ Ws, (∀ i, Moves p ((W i).map Subtype.val)) ∧
      Function.Injective fun i => wmap ((W i).map Subtype.val) p := by
    intro p hp
    obtain ⟨t, htc, ht⟩ := exists_short_words Φ p M hp
    have key : ∀ i : Fin (M + 1), ∃ w : List Φ, w.length ≤ M ∧ Moves p (w.map Subtype.val) ∧
        wmap (w.map Subtype.val) p = t.equivFin.symm (i.cast htc.symm) := by
      intro i
      obtain ⟨w, hwl, hwΦ, hw⟩ := ht _ (t.equivFin.symm (i.cast htc.symm)).2
      obtain ⟨w', h1, h2, h3, h4⟩ := exists_moves w p
      let w'' : List Φ := w'.attach.map fun x => ⟨x.1, hwΦ _ (h4 _ x.2)⟩
      have hval : w''.map Subtype.val = w' := by
        simp [w'', List.map_map, Function.comp_def, List.attach_map_subtype_val]
      refine ⟨w'', ?_, hval.symm ▸ h1, by rw [hval, h2, hw]⟩
      simp only [w'', List.length_map, List.length_attach]
      omega
    choose W hW1 hW2 hW3 using key
    refine ⟨W, hW1, hW2, fun i j hij => ?_⟩
    simp only [hW3] at hij
    have := t.equivFin.symm.injective (Subtype.ext hij)
    exact Fin.cast_injective _ this
  choose W hW hmv hinj using hex
  -- infinitely many points use the same words
  have hfib : ∃ V ∈ Ws, {p | ∃ hp : p ∈ S, W p hp = V}.Infinite := by
    by_contra! hc
    refine hinf ((hWs.biUnion fun V hV => hc V hV).subset fun p hp => ?_)
    exact mem_biUnion (hW p hp) ⟨hp, rfl⟩
  obtain ⟨V, -, hZ⟩ := hfib
  obtain ⟨A, hAZ, hA, b, hb, hlies⟩ := exists_lies_subset h hg _ hZ
  have hwalk : ∀ i, ∃ c, Walk h b ((V i).map Subtype.val) c := by
    intro i
    refine exists_walk_of_moves hg _ (fun x hx => ?_) b hb A hlies fun p hp => ?_
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact hΦ _ y.2
    · obtain ⟨hpS, hWp⟩ := hAZ hp
      exact hWp ▸ hmv p hpS i
  choose c hc using hwalk
  obtain ⟨t, ht, hsub⟩ := orbit_card hg (Φ.image Prod.fst) Φ
    (fun x hx => Finset.mem_image_of_mem _ hx) b hb
  have hct : ∀ i, c i ∈ t := by
    intro i
    refine hsub ⟨_, hc i, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.2
  have : ¬Function.Injective fun i => (⟨c i, hct i⟩ : t) := by
    intro hi
    have := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin, Fintype.card_coe] at this
    omega
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 this
  have hcij : c i = c j := congrArg Subtype.val hij
  have hmap := wmap_eq hg (hc i) (hcij ▸ hc j)
  obtain ⟨p, hp⟩ := hA.nonempty
  obtain ⟨hpS, hWp⟩ := hAZ hp
  refine hne (hinj p hpS ?_)
  simp only [hWp, hmap]

/-- The classes of the relation generated by `Φ` have bounded size. -/
theorem bounded_classes (Φ : Finset Label)
    (hΦ : ∀ x ∈ Φ, ∃ hx : x.1 < α, x.2 ∈ (h ⟨x.1, hx⟩).L) :
    ∃ N : ℕ, ∀ p, {q | (linkSetoid Φ).r p q}.encard ≤ N := by
  set M := 2 ^ (Φ.image Prod.fst).card with hM
  have hbig := finite_big_classes hg Φ hΦ
  rw [← hM] at hbig
  have hfin : ∀ p, {q | (linkSetoid Φ).r p q}.Finite := by
    intro p
    by_contra hinf
    refine hinf (hbig.subset fun q (hq : (linkSetoid Φ).r p q) => ?_)
    have : {r | (linkSetoid Φ).r q r} = {r | (linkSetoid Φ).r p r} := by
      ext r
      exact ⟨fun h => (linkSetoid Φ).trans' hq h,
        fun h => (linkSetoid Φ).trans' ((linkSetoid Φ).symm' hq) h⟩
    show (M : ℕ∞) < _
    rw [this, Set.Infinite.encard_eq hinf]
    exact ENat.natCast_lt_top M
  refine ⟨max M (hbig.toFinset.sup fun p => {q | (linkSetoid Φ).r p q}.ncard), fun p => ?_⟩
  rw [← (hfin p).cast_ncard_eq]
  norm_cast
  by_cases hp : (M : ℕ∞) < {q | (linkSetoid Φ).r p q}.encard
  · exact le_max_of_le_right (Finset.le_sup (f := fun p => {q | (linkSetoid Φ).r p q}.ncard)
      (hbig.mem_toFinset.2 hp))
  · rw [not_lt, ← (hfin p).cast_ncard_eq] at hp
    exact le_max_of_le_left (by exact_mod_cast hp)

end

/-! ### The structure -/

/-- `linkSetoid Φ` with all the classes meeting `[0, n)` united. -/
def baseSetoid (Φ : Finset Label) (n : ℕ) : Setoid ℕ where
  r p q := (linkSetoid Φ).r p q ∨
    (∃ i < n, (linkSetoid Φ).r i p) ∧ ∃ j < n, (linkSetoid Φ).r j q
  iseqv := by
    have s := (linkSetoid Φ).iseqv
    refine ⟨fun p => Or.inl (s.refl p), ?_, ?_⟩
    · rintro p q (h | ⟨h1, h2⟩)
      exacts [Or.inl (s.symm h), Or.inr ⟨h2, h1⟩]
    · rintro p q r (h | ⟨h1, h2⟩) (h' | ⟨h3, h4⟩)
      · exact Or.inl (s.trans h h')
      · obtain ⟨i, hi, hiq⟩ := h3
        exact Or.inr ⟨⟨i, hi, s.trans hiq (s.symm h)⟩, h4⟩
      · obtain ⟨j, hj, hjq⟩ := h2
        exact Or.inr ⟨h1, j, hj, s.trans hjq h'⟩
      · exact Or.inr ⟨h1, h4⟩

theorem baseSetoid_mono {Φ Ψ : Finset Label} {n m : ℕ} (hΦ : Φ ⊆ Ψ) (hn : n ≤ m) :
    baseSetoid Φ n ≤ baseSetoid Ψ m := by
  rintro p q (h | ⟨⟨i, hi, h1⟩, j, hj, h2⟩)
  · exact Or.inl (linkSetoid_mono hΦ h)
  · exact Or.inr ⟨⟨i, hi.trans_le hn, linkSetoid_mono hΦ h1⟩, j, hj.trans_le hn,
      linkSetoid_mono hΦ h2⟩

theorem bounded_baseSetoid (Φ : Finset Label) (n N : ℕ)
    (hN : ∀ p, {q | (linkSetoid Φ).r p q}.encard ≤ N) (p : ℕ) :
    {q | (baseSetoid Φ n).r p q}.encard ≤ (N + n * N : ℕ) := by
  have hsub : {q | (baseSetoid Φ n).r p q} ⊆
      {q | (linkSetoid Φ).r p q} ∪ ⋃ i ∈ Finset.range n, {q | (linkSetoid Φ).r i q} := by
    rintro q (h | ⟨-, j, hj, h⟩)
    exacts [Or.inl h, Or.inr (mem_biUnion (Finset.mem_range.2 hj) h)]
  refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
  rw [Nat.cast_add, Nat.cast_mul]
  refine add_le_add (hN p) ((Finset.set_encard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (N : ℕ∞) fun i _ => hN i).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]

/-- **Theorem 1(1)** (Problem 2.7 of Banakh and Protasov). There is an inseparated cellular
finitary coarse structure on `ℕ`. This is a theorem of ZFC. -/
theorem exists_inseparated_cellular_finitary :
    ∃ 𝓔 : CoarseStructure, Cellular 𝓔 ∧ Finitary 𝓔 ∧ LocallyFinite 𝓔 ∧ Inseparated 𝓔 ∧
      Indiscrete 𝓔 := by
  classical
  obtain ⟨O, hO, hbad⟩ := exists_hh_sequence
  obtain ⟨lv, hlv⟩ := exists_levels hO
  -- the links with their levels
  let I := {x : Label // x.2 ∈ (lv x.1).L}
  let Φ : Finset I → Finset Label := fun s => s.image Subtype.val
  let B : Finset I × ℕ → Setoid ℕ := fun p => baseSetoid (Φ p.1) p.2
  have hd : ∀ p q, ∃ r, B p ≤ B r ∧ B q ≤ B r := fun p q =>
    ⟨(p.1 ∪ q.1, max p.2 q.2),
      baseSetoid_mono (Finset.image_subset_image Finset.subset_union_left) (le_max_left _ _),
      baseSetoid_mono (Finset.image_subset_image Finset.subset_union_right) (le_max_right _ _)⟩
  have hcov : ∀ x y, ∃ p, (B p).r x y := fun x y =>
    ⟨(∅, max x y + 1), Or.inr ⟨⟨x, by omega, (linkSetoid _).refl' x⟩,
      y, by omega, (linkSetoid _).refl' y⟩⟩
  have hbdd : ∀ p, ∃ N : ℕ, ∀ x, {y | (B p).r x y}.encard ≤ N := by
    rintro ⟨s, n⟩
    obtain ⟨α, hα⟩ : ∃ α : HIdx, ∀ x ∈ Φ s, x.1 < α := by
      obtain ⟨m, hm⟩ := ((Φ s).image Prod.fst).exists_le
      obtain ⟨α, hα⟩ := exists_gt m
      exact ⟨α, fun x hx => (hm _ (Finset.mem_image_of_mem _ hx)).trans_lt hα⟩
    have hΦ : ∀ x ∈ Φ s, ∃ hx : x.1 < α, x.2 ∈ (below lv α ⟨x.1, hx⟩).L := by
      intro x hx
      refine ⟨hα x hx, ?_⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact y.2
    obtain ⟨N, hN⟩ := bounded_classes (good_below hlv α) (Φ s) hΦ
    exact ⟨N + n * N, bounded_baseSetoid (Φ s) n N hN⟩
  have hfin : ∀ p x, {y | (B p).r x y}.Finite := by
    intro p x
    obtain ⟨N, hN⟩ := hbdd p
    exact finite_of_encard_le_coe (hN x)
  have hins : Inseparated (ofBase B hd hcov) := by
    intro X Y hX hY
    obtain ⟨a, ha⟩ := exists_many_branches hlv hO hbad X hX
    obtain ⟨b, hb⟩ := exists_many_branches hlv hO hbad Y hY
    obtain ⟨k, hk, hkP, hkQ⟩ := (hlv (max a b)).treats X Y hX hY
      (ha _ (le_max_left _ _)) (hb _ (le_max_right _ _))
    let x : I := ⟨(max a b, k), hk⟩
    refine ⟨_, graph_mem_ofBase B hd hcov ({x}, 0), k.P_inf.mono fun p hp => ?_⟩
    have hq : k.σ p ∈ k.Q := k.image ▸ mem_image_of_mem _ hp
    have hrel : (B ({x}, 0)).r (k.σ p) p := by
      refine Or.inl ⟨[x.1], fun y hy => ?_, k.invol p⟩
      rw [List.mem_singleton.1 hy]
      exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self x)
    exact ⟨⟨p, hkP hp, (B ({x}, 0)).refl' p⟩, ⟨k.σ p, hkQ hq, hrel⟩⟩
  have hc := cellular_ofBase B hd hcov
  have hl := locallyFinite_ofBase B hd hcov hfin
  exact ⟨_, hc, finitary_ofBase B hd hcov hbdd, hl, hins, hins.indiscrete hc hl⟩

end CellularCoarseStructures
