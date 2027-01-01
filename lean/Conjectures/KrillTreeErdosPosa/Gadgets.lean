import Conjectures.KrillTreeErdosPosa.RTree
import Conjectures.KrillTreeErdosPosa.Shift
import Conjectures.KrillTreeErdosPosa.Partition
import Mathlib.Logic.Equiv.Finset

/-!
# Incomparable rooted trees

Small trees that serve as tags (`RT.pair`, `RT.fork`), and the rooted version of Theorem 3.1 of the
written proof: if the partition relation fails for a well-ordered set, there are rayless rooted
trees, one for each element, such that none has a rooted embedding into another
(`exists_rooted_antichain`).
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal

namespace RT

/-- The tree with one vertex. -/
def leaf : RT.{u} := mk PEmpty PEmpty.elim

/-- The tree whose root has one child, with `X` above it. -/
def up (X : RT.{u}) : RT.{u} := mk PUnit fun _ => X

/-- The tree whose root has two children, with `X` and `Y` above them. -/
def two (X Y : RT.{u}) : RT.{u} := mk (ULift Bool) fun b => if b.down then X else Y

theorem le_of_le_leaf {X : RT.{u}} (h : le X leaf) (Y : RT.{u}) : le X Y := by
  cases X
  cases Y
  obtain ⟨σ, -⟩ := h
  exact ⟨⟨fun i => (σ i).elim, fun i => (σ i).elim⟩, fun i => (σ i).elim⟩

theorem not_le_leaf {ι : Type u} [h : Nonempty ι] {f : ι → RT.{u}} : ¬ le (mk ι f) leaf :=
  fun ⟨σ, _⟩ => (σ h.some).elim

theorem le_up {X Y : RT.{u}} (h : le (up X) (up Y)) : le X Y := h.choose_spec ⟨⟩

theorem not_two_le_up {X Y Z : RT.{u}} : ¬ le (two X Y) (up Z) := fun ⟨σ, _⟩ => by
  have := σ.injective (a₁ := ⟨true⟩) (a₂ := ⟨false⟩) rfl
  cases this

theorem two_cases {A B C D : RT.{u}} (h : le (two A B) (two C D)) :
    (le A C ∧ le B D) ∨ (le A D ∧ le B C) := by
  obtain ⟨σ, hσ⟩ := h
  have h1 := hσ ⟨true⟩
  have h2 := hσ ⟨false⟩
  have h3 : σ ⟨true⟩ ≠ σ ⟨false⟩ := fun h => by cases σ.injective h
  rcases h4 : σ ⟨true⟩ with ⟨_ | _⟩ <;> rcases h5 : σ ⟨false⟩ with ⟨_ | _⟩
  · exact absurd (h4.trans h5.symm) h3
  · rw [h4] at h1; rw [h5] at h2
    exact Or.inr ⟨by simpa using h1, by simpa using h2⟩
  · rw [h4] at h1; rw [h5] at h2
    exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
  · exact absurd (h4.trans h5.symm) h3

/-- The tree `X^(1)` of the written proof. -/
def tag₁ (X : RT.{u}) : RT.{u} := two (up X) (up leaf)

/-- The tree `X^(2)` of the written proof. -/
def tag₂ (X : RT.{u}) : RT.{u} := up (two X leaf)

/-- A tree that codes two trees. -/
def pair (X Y : RT.{u}) : RT.{u} := two (tag₁ X) (tag₂ Y)

theorem le_tag₁ {X Y : RT.{u}} (h : le (tag₁ X) (tag₁ Y)) : le X Y := by
  rcases two_cases h with h | h
  · exact le_up h.1
  · exact le_of_le_leaf (le_up h.1) Y

theorem le_tag₂ {X Y : RT.{u}} (h : le (tag₂ X) (tag₂ Y)) : le X Y := by
  rcases two_cases (le_up h) with h | h
  · exact h.1
  · exact le_of_le_leaf h.1 Y

theorem le_pair {A B C D : RT.{u}} (h : le (pair A B) (pair C D)) : le A C ∧ le B D := by
  rcases two_cases h with h | h
  · exact ⟨le_tag₁ h.1, le_tag₂ h.2⟩
  · exact absurd h.1 not_two_le_up

/-- A path of length `n` from the root whose last vertex has two further children. -/
def fork : ℕ → RT.{u}
  | 0 => two leaf leaf
  | n + 1 => up (fork n)

theorem fork_le : ∀ {m n : ℕ}, le (fork.{u} m) (fork n) → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h not_two_le_up
  | m + 1, 0, h => by
      exfalso
      obtain ⟨σ, hσ⟩ := h
      have h1 := hσ ⟨⟩
      have h2 : le (fork.{u} m) leaf := by
        generalize σ PUnit.unit = b at h1
        rcases b with ⟨_ | _⟩ <;> simpa using h1
      cases m
      · exact not_le_leaf (ι := ULift Bool) h2
      · exact not_le_leaf (ι := PUnit) h2
  | m + 1, n + 1, h => by rw [fork_le (le_up h)]

/-! ### Sizes -/

theorem card_mk_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {ι : Type u} {f : ι → RT.{u}} (hι : #ι ≤ κ)
    (hf : ∀ i, #(V (f i)) ≤ κ) : #(V (mk ι f)) ≤ κ := by
  change #(Option (Σ i, V (f i))) ≤ κ
  rw [mk_option, mk_sigma]
  refine add_le_of_le hκ ((sum_le_mk_mul_iSup _).trans ?_) (one_lt_aleph0.le.trans hκ)
  exact mul_le_of_le hκ hι (ciSup_le' hf)

theorem card_mk_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) {ι : Type u} {f : ι → RT.{u}}
    (hι : #ι < κ) (hf : ∀ i, #(V (f i)) < κ) : #(V (mk ι f)) < κ := by
  change #(Option (Σ i, V (f i))) < κ
  rw [mk_option, mk_sigma]
  exact add_lt_of_lt hκ.aleph0_le (sum_lt_of_isRegular hκ hι hf) (one_lt_aleph0.trans_le hκ.aleph0_le)

theorem card_le_mk {ι : Type u} {f : ι → RT.{u}} (i : ι) : #(V (f i)) ≤ #(V (mk ι f)) :=
  mk_le_of_injective (f := fun x => (some ⟨i, x⟩ : Option (Σ i, V (f i)))) fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

theorem index_le_mk {ι : Type u} {f : ι → RT.{u}} : #ι ≤ #(V (mk ι f)) :=
  mk_le_of_injective (f := fun i => (some ⟨i, root (f i)⟩ : Option (Σ i, V (f i)))) fun _ _ h =>
    (Sigma.mk.inj (Option.some.inj h)).1

theorem card_leaf_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : #(V leaf.{u}) ≤ κ :=
  card_mk_le hκ (by simp) fun i => i.elim

theorem card_up_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {X : RT.{u}} (hX : #(V X) ≤ κ) :
    #(V (up X)) ≤ κ :=
  card_mk_le hκ (by simpa using one_lt_aleph0.le.trans hκ) fun _ => hX

theorem card_two_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {X Y : RT.{u}} (hX : #(V X) ≤ κ)
    (hY : #(V Y) ≤ κ) : #(V (two X Y)) ≤ κ :=
  card_mk_le hκ ((lt_aleph0_of_finite _).le.trans hκ) fun b => by
    rcases b with ⟨_ | _⟩
    · simpa using hY
    · simpa using hX

theorem card_pair_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {X Y : RT.{u}} (hX : #(V X) ≤ κ)
    (hY : #(V Y) ≤ κ) : #(V (pair X Y)) ≤ κ :=
  card_two_le hκ (card_two_le hκ (card_up_le hκ hX) (card_up_le hκ (card_leaf_le hκ)))
    (card_up_le hκ (card_two_le hκ hY (card_leaf_le hκ)))

theorem card_pair_lt {κ : Cardinal.{u}} {X Y : RT.{u}} (hX : #(V X) < κ)
    (hY : #(V Y) < κ) (hκ' : ℵ₀ < κ) : #(V (pair X Y)) < κ := by
  refine (card_pair_le (κ := max ℵ₀ (max #(V X) #(V Y))) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt ?_
  exact max_lt hκ' (max_lt hX hY)

theorem card_fork_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : ∀ n, #(V (fork.{u} n)) ≤ κ
  | 0 => card_two_le hκ (card_leaf_le hκ) (card_leaf_le hκ)
  | n + 1 => card_up_le hκ (card_fork_le hκ n)

end RT

open RT

/-! ### Trees of sequences -/

section Sequences

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- The tree of decreasing sequences below `a`. -/
noncomputable def below : α → RT.{u} :=
  (wellFounded_lt (α := α)).fix fun a ih => RT.mk (Iio a) fun b => ih b.1 b.2

theorem below_eq (a : α) : below a = RT.mk (Iio a) fun b => below b.1 :=
  WellFounded.fix_eq _ _ _

theorem le_of_below_le : ∀ {a b : α}, RT.le (below a) (below b) → a ≤ b := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    intro b h
    by_contra hba
    rw [not_le] at hba
    rw [below_eq a, below_eq b] at h
    obtain ⟨σ, hσ⟩ := h
    exact ((ih b hba (hσ ⟨b, hba⟩)).trans_lt (σ ⟨b, hba⟩).2).false

theorem card_below_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hα : #α ≤ κ) (a : α) :
    #(V (below a)) ≤ κ := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rw [below_eq]
    exact card_mk_le hκ ((mk_set_le _).trans hα) fun b => ih b.1 b.2

/-- The admissible sequences: increasing, with the labels of the initial segments invariant under
the shift. This is the set `W` of the written proof. -/
def Adm (lab : List α → ℕ) (s : List α) : Prop :=
  s.Pairwise (· < ·) ∧ ∀ n, 1 ≤ n → n < s.length → lab (s.take n) = lab (s.tail.take n)

/-- If the partition relation fails, there is a labelling of finite sequences such that there are
no infinite sequences of admissible extensions. -/
theorem exists_label (hα : ¬ ErdosProp α) : ∃ lab : List α → ℕ,
    WellFounded fun t s : List α => Adm lab t ∧ ∃ x, t = s ++ [x] := by
  classical
  rcases isEmpty_or_nonempty α with he | ⟨⟨a₀⟩⟩
  · refine ⟨fun _ => 0, ?_⟩
    rw [wellFounded_iff_isEmpty_descending_chain]
    exact ⟨fun f => he.false (f.2 0).2.choose⟩
  obtain ⟨Q, hQ, hQ'⟩ := exists_homogeneous_family hα
  choose N hN using hQ
  let str : List α → ℕ → α := fun s k => s.getD k a₀
  let lab : List α → ℕ := fun s =>
    Encodable.encode ((Finset.range s.length).filter fun q => N q ≤ s.length ∧ Q q (str s))
  refine ⟨lab, ?_⟩
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hlen : ∀ n, (f n).length = (f 0).length + n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨-, x, hx⟩ := hf n
      rw [hx, List.length_append, ih, List.length_singleton]; omega
  have hpre : ∀ m n, m ≤ n → f m <+: f n := fun m n h => by
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih =>
      obtain ⟨-, x, hx⟩ := hf n
      exact ih.trans (hx ▸ List.prefix_append _ _)
  let x : ℕ → α := fun k => (f (k + 1)).getD k a₀
  have hx : ∀ n k, k < (f n).length → (f n)[k]? = some (x k) := by
    intro n k hk
    have h1 : k < (f (k + 1)).length := by rw [hlen]; omega
    have h2 : (f (k + 1))[k]? = some (x k) := by simp [x, List.getD, h1]
    rw [← h2]
    rcases le_total n (k + 1) with h | h
    · obtain ⟨t, ht⟩ := hpre _ _ h
      rw [← ht, List.getElem?_append_left hk]
    · obtain ⟨t, ht⟩ := hpre _ _ h
      rw [← ht, List.getElem?_append_left h1]
  have hfx : ∀ n, f n = (List.range (f n).length).map x := by
    intro n
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < (f n).length
    · rw [hx n k hk]; simp [hk]
    · rw [List.getElem?_eq_none (not_lt.1 hk), List.getElem?_eq_none (by simpa using hk)]
  have hmono : StrictMono x := strictMono_nat_of_lt_succ fun k => by
    have h1 := (hf (k + 1)).1.1
    rw [hfx, List.pairwise_map] at h1
    have h2 := List.pairwise_iff_getElem.1 h1 k (k + 1)
      (by rw [List.length_range, hlen]; omega) (by rw [List.length_range, hlen]; omega) (by omega)
    simpa using h2
  obtain ⟨q, hq⟩ := hQ' x hmono
  let n := max q (N q) + 1
  have h1 := (hf n).1.2 n (by omega) (by rw [hlen]; omega)
  have h2 : ∀ y : ℕ → α, ∀ l : List α, l = (List.range n).map y →
      (q ∈ (Finset.range l.length).filter (fun q => N q ≤ l.length ∧ Q q (str l)) ↔ Q q y) := by
    rintro y _ rfl
    have h3 : Q q (str ((List.range n).map y)) = Q q y := hN q _ _ fun i hi => by
      have : i < n := by omega
      simp [str, List.getD, this]
    simp only [Finset.mem_filter, Finset.mem_range, List.length_map, List.length_range, h3]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  have hn : n < (f (n + 1)).length := by rw [hlen]; omega
  have h3 : (f (n + 1)).take n = (List.range n).map x := by
    rw [hfx, ← List.map_take, List.take_range, min_eq_left hn.le]
  have h4 : (f (n + 1)).tail.take n = (List.range n).map (sh x 1) := by
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < n
    · rw [List.getElem?_take_of_lt hk, List.getElem?_tail, hx _ _ (by omega)]
      simp [hk, Nat.add_comm]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simpa using hk)]
  have h5 := Encodable.encode_injective h1
  have h6 := h2 x _ h3
  have h7 := h2 (sh x 1) _ h4
  rw [h5] at h6
  exact hq (h7.symm.trans h6)

/-- The rooted version of Theorem 3.1. -/
theorem exists_rooted_antichain (hα : ¬ ErdosProp α) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hακ : #α ≤ κ) : ∃ T : α → RT.{u}, (∀ a, #(V (T a)) ≤ κ) ∧
      (∀ a, ∃ X Y, T a = RT.two X Y) ∧ ∀ a b, a ≠ b → ¬ RT.le (T a) (T b) := by
  obtain ⟨lab, hwf⟩ := exists_label hα
  let enc : List α → RT.{u} := hwf.fix fun s ih => RT.pair (RT.fork (lab s))
    (RT.mk {x // Adm lab (s ++ [x])} fun x => ih (s ++ [x.1]) ⟨x.2, x.1, rfl⟩)
  have henc : ∀ s, enc s = RT.pair (RT.fork (lab s))
      (RT.mk {x // Adm lab (s ++ [x])} fun x => enc (s ++ [x.1])) := fun s => WellFounded.fix_eq _ _ _
  have hcard : ∀ s, #(V (enc s)) ≤ κ := by
    intro s
    induction s using hwf.induction with
    | _ s ih =>
      rw [henc]
      exact card_pair_le hκ (card_fork_le hκ _)
        (card_mk_le hκ ((mk_subtype_le _).trans hακ) fun x => ih _ ⟨x.2, x.1, rfl⟩)
  -- the recursion of Claim 2
  have hno : ∀ s : List α, Adm lab s → 2 ≤ s.length → ¬ RT.le (enc s.dropLast) (enc s.tail) := by
    intro s
    induction s using hwf.induction with
    | _ s ih =>
      intro hs hlen hle
      rw [henc s.dropLast, henc s.tail] at hle
      obtain ⟨σ, hσ⟩ := (le_pair hle).2
      have hne : s ≠ [] := by rintro rfl; simp at hlen
      have hlast : s.dropLast ++ [s.getLast hne] = s := List.dropLast_append_getLast hne
      have h1 := hσ ⟨s.getLast hne, by rw [hlast]; exact hs⟩
      generalize σ _ = x at h1
      obtain ⟨x, hx⟩ := x
      dsimp only at h1
      rw [hlast] at h1
      have htail : (s ++ [x]).tail = s.tail ++ [x] := by
        cases s with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      have hadm : Adm lab (s ++ [x]) := by
        refine ⟨?_, fun n hn hn' => ?_⟩
        · obtain ⟨a, b, t, rfl⟩ : ∃ a b t, s = a :: b :: t := by
            match s, hlen with
            | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
          have h2 := hx.1
          have h3 := hs.1
          simp only [List.tail_cons] at h2
          rw [List.cons_append, List.pairwise_cons]
          refine ⟨fun c hc => ?_, h2⟩
          have hab : a < b := (List.pairwise_cons.1 h3).1 b (by simp)
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hab
          · exact hab.trans ((List.pairwise_cons.1 h2).1 c hc)
        · rw [htail]
          rcases Nat.lt_or_ge n s.length with h | h
          · rw [List.take_append_of_le_length h.le,
              List.take_append_of_le_length (by rw [List.length_tail]; omega)]
            exact hs.2 n hn h
          · obtain rfl : n = s.length := by
              rw [List.length_append, List.length_singleton] at hn'; omega
            rw [List.take_append_of_le_length le_rfl, List.take_length,
              List.take_of_length_le (by
                rw [List.length_append, List.length_tail, List.length_singleton]; omega)]
            rw [henc s, henc (s.tail ++ [x])] at h1
            exact fork_le (le_pair h1).1
      refine ih (s ++ [x]) ⟨hadm, x, rfl⟩ hadm (by rw [List.length_append]; omega) ?_
      rw [List.dropLast_concat, htail]
      exact h1
  refine ⟨fun a => RT.pair (enc [a]) (below a), fun a => card_pair_le hκ (hcard _)
    (card_below_le hκ hακ a), fun a => ⟨_, _, rfl⟩, fun a b hab hle => ?_⟩
  obtain ⟨h1, h2⟩ := le_pair hle
  have hlt : a < b := lt_of_le_of_ne (le_of_below_le h2) hab
  refine hno [a, b] ⟨by simpa using hlt, fun n hn hn' => ?_⟩ le_rfl (by simpa using h1)
  obtain rfl : n = 1 := by simp at hn'; omega
  have h3 := h1
  rw [henc [a], henc [b]] at h3
  simpa using fork_le (le_pair h3).1

end Sequences

end KrillTreeErdosPosa
