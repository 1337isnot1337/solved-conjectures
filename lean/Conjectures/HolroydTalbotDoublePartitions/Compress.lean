import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Double partitions and compression toward the first parts

The vertices are divided into parts, the parts into blocks. A set is admissible if it uses at most
one part in each block. A compression replaces the portion of a set in a nonfirst part by its image
under a fixed injection into the first part of the same block.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

/-- A double partition with a chosen largest part in every block and at least two nonempty parts
in every block. -/
structure DP (V ι κ : Type*) [Fintype V] [DecidableEq κ] where
  /-- the part containing a vertex -/
  c : V → κ
  /-- the block containing a part -/
  blk : κ → ι
  /-- a largest part of each block -/
  top : ι → κ
  blk_top : ∀ i, blk (top i) = i
  sz_le : ∀ j, (univ.filter fun v => c v = j).card ≤ (univ.filter fun v => c v = top (blk j)).card
  part_ne : ∀ j, ∃ v, c v = j
  two : ∀ i, ∃ j, blk j = i ∧ j ≠ top i

namespace DP

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (D : DP V ι κ)

/-- The vertices of a part. -/
def part (j : κ) : Finset V := univ.filter fun v => D.c v = j

theorem mem_part {j : κ} {v : V} : v ∈ D.part j ↔ D.c v = j := by simp [part]

/-- Admissible sets use at most one part in each block. -/
def Adm (A : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ A, D.blk (D.c u) = D.blk (D.c v) → D.c u = D.c v

theorem Adm.mono {D : DP V ι κ} {A B : Finset V} (hB : D.Adm B) (h : A ⊆ B) : D.Adm A :=
  fun u hu v hv => hB u (h hu) v (h hv)

/-- The union of the first parts. -/
def O : Finset V := univ.filter fun v => D.c v = D.top (D.blk (D.c v))

theorem mem_O {v : V} : v ∈ D.O ↔ D.c v = D.top (D.blk (D.c v)) := by simp [O]

theorem adm_O : D.Adm D.O := fun u hu v hv h => by
  rw [D.mem_O.1 hu, D.mem_O.1 hv, h]

/-- Injections of the parts into the first parts of their blocks. -/
theorem exists_phi : ∃ φ : V → V, (∀ v, D.c (φ v) = D.top (D.blk (D.c v))) ∧
    ∀ u v, D.c u = D.c v → φ u = φ v → u = v := by
  have h : ∀ j, ∃ f : V → V, (∀ v ∈ D.part j, f v ∈ D.part (D.top (D.blk j))) ∧
      Set.InjOn f (D.part j) := by
    intro j
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (D.sz_le j)
    let e : {x // x ∈ D.part j} ≃ {x // x ∈ T} := Finset.equivOfCardEq hc.symm
    refine ⟨fun v => if h : v ∈ D.part j then e ⟨v, h⟩ else v, fun v hv => ?_, ?_⟩
    · simp only [hv, dite_true]
      exact hT (e ⟨v, hv⟩).2
    · intro u hu v hv h
      rw [mem_coe] at hu hv
      simp only [hu, hv, dite_true] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
  choose f h1 h2 using h
  refine ⟨fun v => f (D.c v) v, fun v => ?_, fun u v huv h => ?_⟩
  · exact D.mem_part.1 (h1 (D.c v) v (D.mem_part.2 rfl))
  · refine h2 (D.c u) (D.mem_part.2 rfl) (D.mem_part.2 huv.symm) ?_
    dsimp only at h
    rw [h, huv]

/-- A chosen compatible family of injections. -/
noncomputable def φ : V → V := D.exists_phi.choose

theorem c_φ (v : V) : D.c (D.φ v) = D.top (D.blk (D.c v)) := D.exists_phi.choose_spec.1 v

theorem φ_inj {u v : V} (h : D.c u = D.c v) (h' : D.φ u = D.φ v) : u = v :=
  D.exists_phi.choose_spec.2 u v h h'

theorem blk_φ (v : V) : D.blk (D.c (D.φ v)) = D.blk (D.c v) := by rw [c_φ, blk_top]

/-- Move one vertex. -/
noncomputable def mv (j : κ) (v : V) : V := if D.c v = j then D.φ v else v

/-- Move the portion in part `j`. -/
noncomputable def push (j : κ) (A : Finset V) : Finset V := A.image (D.mv j)

theorem blk_mv (j : κ) (v : V) : D.blk (D.c (D.mv j v)) = D.blk (D.c v) := by
  unfold mv; split_ifs
  · exact D.blk_φ v
  · rfl

variable {D}
variable {j : κ} (hj : j ≠ D.top (D.blk j))

theorem mv_injOn {A : Finset V} (hA : D.Adm A) : Set.InjOn (D.mv j) (A : Set V) := by
  intro u hu v hv h
  have h1 : D.c u = D.c v := hA u hu v hv (by rw [← D.blk_mv j u, h, D.blk_mv])
  unfold mv at h
  rw [h1] at h
  split_ifs at h
  · exact D.φ_inj h1 h
  · exact h

theorem card_push {A : Finset V} (hA : D.Adm A) : (D.push j A).card = A.card :=
  card_image_of_injOn (mv_injOn hA)

theorem adm_push {A : Finset V} (hA : D.Adm A) : D.Adm (D.push j A) := by
  intro x hx y hy h
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
  rw [D.blk_mv, D.blk_mv] at h
  have h1 := hA u hu v hv h
  unfold mv
  rw [h1]
  split_ifs
  · rw [c_φ, c_φ, h1]
  · exact h1

theorem push_of_not_user {A : Finset V} (h : ∀ v ∈ A, D.c v ≠ j) : D.push j A = A := by
  unfold push
  conv_rhs => rw [← image_id (s := A)]
  exact image_congr fun v hv => by simp [mv, h v hv]

theorem mem_push_of {A : Finset V} {v : V} (hv : v ∈ A) (h : D.c v ≠ j) : v ∈ D.push j A :=
  mem_image.2 ⟨v, hv, by simp [mv, h]⟩

theorem φ_mem_push {A : Finset V} {v : V} (hv : v ∈ A) (h : D.c v = j) : D.φ v ∈ D.push j A :=
  mem_image.2 ⟨v, hv, by simp [mv, h]⟩

/-- Outside the block of `j` nothing changes. -/
theorem mem_push_outside {A : Finset V} {v : V} (h : D.blk (D.c v) ≠ D.blk j) :
    v ∈ D.push j A ↔ v ∈ A := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    rw [D.blk_mv] at h
    have : D.c u ≠ j := fun h' => h (by rw [h'])
    simpa [mv, this] using hu
  · intro hv
    exact mem_push_of hv fun h' => h (by rw [h'])

/-- Inside the block, a set using part `j` is moved into the first part. -/
theorem user_blk {A : Finset V} (hA : D.Adm A) {u : V} (hu : u ∈ A) (huj : D.c u = j)
    {v : V} (hv : v ∈ A) (h : D.blk (D.c v) = D.blk j) : D.c v = j := by
  rw [← huj]; exact hA v hv u hu (by rw [h, huj])

theorem mem_push_inside {A : Finset V} (hA : D.Adm A) {u : V} (hu : u ∈ A) (huj : D.c u = j)
    {v : V} (hv : v ∈ D.push j A) (h : D.blk (D.c v) = D.blk j) :
    ∃ w ∈ A, D.c w = j ∧ D.φ w = v := by
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
  rw [D.blk_mv] at h
  have hwj := user_blk hA hu huj hw h
  exact ⟨w, hw, hwj, by simp [mv, hwj]⟩

theorem push_inj {A B : Finset V} (hA : D.Adm A) (hB : D.Adm B) {u v : V} (hu : u ∈ A)
    (huj : D.c u = j) (hv : v ∈ B) (hvj : D.c v = j) (h : D.push j A = D.push j B) : A = B := by
  have key : ∀ A B : Finset V, D.Adm A → D.Adm B → ∀ u ∈ A, D.c u = j → ∀ v ∈ B, D.c v = j →
      D.push j A = D.push j B → A ⊆ B := by
    intro A B hA hB u hu huj v hv hvj h x hx
    by_cases hb : D.blk (D.c x) = D.blk j
    · have hxj := user_blk hA hu huj hx hb
      have h1 : D.φ x ∈ D.push j B := h ▸ φ_mem_push hx hxj
      obtain ⟨w, hw, hwj, hwx⟩ := mem_push_inside hB hv hvj h1 (by rw [D.blk_φ, hb])
      rwa [← D.φ_inj (hwj.trans hxj.symm) hwx]
    · exact (mem_push_outside hb).1 (h ▸ (mem_push_outside hb).2 hx)
  exact Subset.antisymm (key A B hA hB u hu huj v hv hvj h) (key B A hB hA v hv hvj u hu huj h.symm)

/-- The compression of one member. -/
noncomputable def psi (D : DP V ι κ) (j : κ) (F : Finset (Finset V)) (A : Finset V) : Finset V :=
  if D.push j A ∈ F then A else D.push j A

/-- The compressed family. -/
noncomputable def compr (D : DP V ι κ) (j : κ) (F : Finset (Finset V)) : Finset (Finset V) :=
  F.image (D.psi j F)

variable {F : Finset (Finset V)} (hF : ∀ A ∈ F, D.Adm A)

theorem user_of_ne {A : Finset V} (h : D.push j A ≠ A) : ∃ v ∈ A, D.c v = j := by
  by_contra hcon
  push Not at hcon
  exact h (push_of_not_user hcon)

include hF in
theorem psi_injOn : Set.InjOn (D.psi j F) (F : Set (Finset V)) := by
  intro A hA B hB h
  rw [mem_coe] at hA hB
  unfold psi at h
  split_ifs at h with h1 h2 h2
  · exact h
  · exact absurd (h ▸ hA) h2
  · exact absurd (h.symm ▸ hB) h1
  · obtain ⟨u, hu, huj⟩ := user_of_ne (D := D) (j := j) (A := A) fun h' => h1 (h'.symm ▸ hA)
    obtain ⟨v, hv, hvj⟩ := user_of_ne (D := D) (j := j) (A := B) fun h' => h2 (h'.symm ▸ hB)
    exact push_inj (hF A hA) (hF B hB) hu huj hv hvj h

theorem mem_compr {K : Finset V} : K ∈ D.compr j F ↔
    (K ∈ F ∧ D.push j K ∈ F) ∨ (K ∉ F ∧ ∃ A ∈ F, D.push j A = K) := by
  unfold compr psi
  rw [mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    split_ifs with h
    · exact Or.inl ⟨hA, h⟩
    · exact Or.inr ⟨h, A, hA, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, A, hA, rfl⟩)
    · exact ⟨K, h1, by simp [h2]⟩
    · exact ⟨A, hA, by simp [h1]⟩

include hF in
theorem adm_compr : ∀ A ∈ D.compr j F, D.Adm A := by
  intro K hK
  rcases mem_compr.1 hK with ⟨h, -⟩ | ⟨-, A, hA, rfl⟩
  · exact hF K h
  · exact adm_push (hF A hA)

include hF in
theorem sum_compr (g : ℕ → ℝ) : ∑ A ∈ D.compr j F, g A.card = ∑ A ∈ F, g A.card := by
  unfold compr
  rw [sum_image (psi_injOn hF)]
  refine sum_congr rfl fun A hA => ?_
  unfold psi
  split_ifs
  · rfl
  · rw [card_push (hF A hA)]

include hF in
theorem card_mem_compr {J : Finset ℕ} (h : ∀ A ∈ F, A.card ∈ J) :
    ∀ A ∈ D.compr j F, A.card ∈ J := by
  intro K hK
  rcases mem_compr.1 hK with ⟨h', -⟩ | ⟨-, A, hA, rfl⟩
  · exact h K h'
  · rw [card_push (hF A hA)]; exact h A hA

/-- Every two members meet outside the parts in `X`. -/
def Good (D : DP V ι κ) (F : Finset (Finset V)) (X : Finset κ) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∃ y ∈ A, y ∈ B ∧ D.c y ∉ X

include hF hj in
/-- Borg–Holroyd compression: after compressing part `j`, members also meet outside `j`. -/
theorem good_compr {X : Finset κ} (hX : ∀ k ∈ X, k ≠ D.top (D.blk k)) (h : Good D F X) :
    Good D (D.compr j F) (insert j X) := by
  have hph : ∀ v, D.c (D.φ v) ∉ insert j X := by
    intro v hv
    have h1 : D.c (D.φ v) = D.top (D.blk (D.c (D.φ v))) := by rw [D.blk_φ, c_φ]
    rcases mem_insert.1 hv with h2 | h2
    · rw [h2] at h1; exact hj h1
    · exact hX _ h2 h1
  -- a stable member meets a moved one
  have mixed : ∀ A ∈ F, D.push j A ∈ F → ∀ B ∈ F, D.push j B ∉ F →
      ∃ y ∈ A, y ∈ D.push j B ∧ D.c y ∉ insert j X := by
    intro A hA hA' B hB hB'
    obtain ⟨v, hv, hvj⟩ := user_of_ne (D := D) (j := j) (A := B) fun h' => hB' (h'.symm ▸ hB)
    by_cases hu : ∃ u ∈ A, D.c u = j
    · obtain ⟨u, hu, huj⟩ := hu
      obtain ⟨y, hy1, hy2, hy3⟩ := h _ hA' _ hB
      have hby : D.blk (D.c y) ≠ D.blk j := by
        intro hb
        obtain ⟨w, -, -, hw⟩ := mem_push_inside (hF A hA) hu huj hy1 hb
        have h1 := user_blk (hF B hB) hv hvj hy2 hb
        have h2 : D.c y = D.top (D.blk j) := by rw [← hw, c_φ, ← hb, ← hw, D.blk_φ]
        exact hj (h1.symm.trans h2)
      refine ⟨y, (mem_push_outside hby).1 hy1, (mem_push_outside hby).2 hy2, ?_⟩
      rw [mem_insert, not_or]
      exact ⟨fun h' => hby (by rw [h']), hy3⟩
    · push Not at hu
      obtain ⟨y, hy1, hy2, hy3⟩ := h _ hA _ hB
      refine ⟨y, hy1, mem_push_of hy2 (hu y hy1), ?_⟩
      rw [mem_insert, not_or]
      exact ⟨hu y hy1, hy3⟩
  intro K hK L hL
  rcases mem_compr.1 hK with ⟨h1, h2⟩ | ⟨h1, A, hA, rfl⟩ <;>
    rcases mem_compr.1 hL with ⟨h3, h4⟩ | ⟨h3, B, hB, rfl⟩
  · by_cases hu : (∃ u ∈ K, D.c u = j) ∧ ∃ v ∈ L, D.c v = j
    · obtain ⟨⟨u, hu, huj⟩, v, hv, hvj⟩ := hu
      obtain ⟨y, hy1, hy2, hy3⟩ := h _ h2 _ h3
      have hby : D.blk (D.c y) ≠ D.blk j := by
        intro hb
        obtain ⟨w, -, -, hw⟩ := mem_push_inside (hF K h1) hu huj hy1 hb
        have h1 := user_blk (hF L h3) hv hvj hy2 hb
        have h2 : D.c y = D.top (D.blk j) := by rw [← hw, c_φ, ← hb, ← hw, D.blk_φ]
        exact hj (h1.symm.trans h2)
      refine ⟨y, (mem_push_outside hby).1 hy1, hy2, ?_⟩
      rw [mem_insert, not_or]
      exact ⟨fun h' => hby (by rw [h']), hy3⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := h _ h1 _ h3
      refine ⟨y, hy1, hy2, ?_⟩
      rw [mem_insert, not_or]
      exact ⟨fun h' => hu ⟨⟨y, hy1, h'⟩, y, hy2, h'⟩, hy3⟩
  · exact mixed K h1 h2 B hB h3
  · obtain ⟨y, a, b, c⟩ := mixed L h3 h4 A hA h1
    exact ⟨y, b, a, c⟩
  · obtain ⟨y, hy1, hy2, hy3⟩ := h _ hA _ hB
    by_cases hyj : D.c y = j
    · exact ⟨D.φ y, φ_mem_push hy1 hyj, φ_mem_push hy2 hyj, hph y⟩
    · refine ⟨y, mem_push_of hy1 hyj, mem_push_of hy2 hyj, ?_⟩
      rw [mem_insert, not_or]
      exact ⟨hyj, hy3⟩

/-- The members of size `r` form the full star at `x`. -/
def SliceStar (D : DP V ι κ) (F : Finset (Finset V)) (r : ℕ) (x : V) : Prop :=
  ∀ K : Finset V, K.card = r → (K ∈ F ↔ D.Adm K ∧ x ∈ K)

/-- Subsets of equal size of a set are connected by exchanges. -/
theorem exchange_connected {M : Finset V} {e : ℕ} (P : Finset V → Prop)
    (hstep : ∀ S ⊆ M, ∀ a ∈ S, ∀ b ∈ M, b ∉ S → S.card = e → P S → P (insert b (S.erase a))) :
    ∀ n, ∀ S ⊆ M, ∀ T ⊆ M, S.card = e → T.card = e → (T \ S).card = n → P S → P T := by
  intro n
  induction n with
  | zero =>
    intro S _ T _ hS hT hn hP
    have : T ⊆ S := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)
    rwa [eq_of_subset_of_card_le this (by omega)]
  | succ n ih =>
    intro S hSM T hTM hS hT hn hP
    obtain ⟨b, hb⟩ := card_pos.1 (hn ▸ Nat.succ_pos n : 0 < (T \ S).card)
    obtain ⟨hbT, hbS⟩ := mem_sdiff.1 hb
    obtain ⟨a, ha⟩ : (S \ T).Nonempty := by
      rw [← card_pos]
      have := card_sdiff_add_card_inter T S
      have h' := card_sdiff_add_card_inter S T
      rw [inter_comm] at h'
      omega
    obtain ⟨haS, haT⟩ := mem_sdiff.1 ha
    have hbe : b ∉ S.erase a := fun h => hbS (mem_of_mem_erase h)
    refine ih (insert b (S.erase a)) ?_ T hTM ?_ hT ?_
      (hstep S hSM a haS b (hTM hbT) hbS hS hP)
    · exact insert_subset (hTM hbT) ((erase_subset _ _).trans hSM)
    · have := card_pos.2 ⟨a, haS⟩
      rw [card_insert_of_notMem hbe, card_erase_of_mem haS]; omega
    · have : T \ insert b (S.erase a) = (T \ S).erase b := by
        ext y
        simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨h, h', h''⟩
          exact ⟨h', h, fun hy => h'' (fun hya => haT (hya ▸ h)) hy⟩
        · rintro ⟨h, h', h''⟩
          exact ⟨h', h, fun _ hy => h'' hy⟩
      rw [this, card_erase_of_mem hb, hn]; rfl

/-- Colourings of a star which agree on members with disjoint outer portions are constant. -/
theorem star_connected {r : ℕ} (hα : 2 * r ≤ D.O.card) {x : V} (hx : D.c x = D.top (D.blk (D.c x)))
    (hr : 0 < r) (P : Finset V → Prop)
    (hP : ∀ K L : Finset V, D.Adm K → D.Adm L → K.card = r → L.card = r → x ∈ K → x ∈ L →
      (∀ y ∈ K, y ∈ L → D.blk (D.c y) = D.blk (D.c x)) → P K → P L)
    {K L : Finset V} (hK : D.Adm K) (hL : D.Adm L) (hKr : K.card = r) (hLr : L.card = r)
    (hxK : x ∈ K) (hxL : x ∈ L) (h : P K) : P L := by
  set B := D.part (D.c x) with hB
  have hxB : x ∈ B := D.mem_part.2 rfl
  rcases le_or_gt r B.card with hbig | hsmall
  · obtain ⟨C, hC1, hC2, hC3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hxB)
      (by rw [card_singleton]; omega) hbig
    have hCa : D.Adm C := fun u hu v hv _ => by
      rw [D.mem_part.1 (hC2 hu), D.mem_part.1 (hC2 hv)]
    have hxC : x ∈ C := hC1 (mem_singleton_self x)
    have h1 := hP K C hK hCa hKr hC3 hxK hxC
      (fun y _ hy => by rw [D.mem_part.1 (hC2 hy)]) h
    exact hP C L hCa hL hC3 hLr hxC hxL (fun y hy _ => by rw [D.mem_part.1 (hC2 hy)]) h1
  · set M := D.O \ B with hM
    have hBO : B ⊆ D.O := fun v hv => by
      rw [D.mem_O, D.mem_part.1 hv]; exact hx
    have hMc : 2 * r - B.card ≤ M.card := by
      rw [hM, card_sdiff_of_subset hBO]; omega
    have hB0 : 0 < B.card := card_pos.2 ⟨x, hxB⟩
    set e := r - B.card with he
    have hMb : ∀ y ∈ M, D.blk (D.c y) ≠ D.blk (D.c x) := by
      intro y hy hyx
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      apply h2
      rw [D.mem_part, D.mem_O.1 h1, hyx, ← hx]
    have hKD : ∀ S ⊆ M, S.card = e → D.Adm (B ∪ S) ∧ (B ∪ S).card = r ∧ x ∈ B ∪ S := by
      intro S hS hSe
      refine ⟨D.adm_O.mono (union_subset hBO (hS.trans sdiff_subset)), ?_, mem_union_left _ hxB⟩
      rw [card_union_of_disjoint, hSe]
      · omega
      · exact disjoint_of_subset_right hS disjoint_sdiff
    -- every member reaches a standard one
    have reach : ∀ K : Finset V, D.Adm K → K.card = r → x ∈ K →
        ∃ S ⊆ M, S.card = e ∧ (P K → P (B ∪ S)) ∧ (P (B ∪ S) → P K) := by
      intro K hK hKr hxK
      have h1 : e ≤ (M \ K).card := by
        have h2 : (M ∩ K).card ≤ r - 1 := by
          rw [← hKr, ← card_erase_of_mem hxK]
          refine card_le_card fun y hy => ?_
          obtain ⟨h3, h4⟩ := mem_inter.1 hy
          exact mem_erase.2 ⟨fun h' => hMb y h3 (by rw [h']), h4⟩
        have := card_sdiff_add_card_inter M K
        omega
      obtain ⟨S, hS1, hS2⟩ := exists_subset_card_eq h1
      have hSM : S ⊆ M := hS1.trans sdiff_subset
      obtain ⟨a, b, c⟩ := hKD S hSM hS2
      have hd : ∀ y ∈ B ∪ S, y ∈ K → D.blk (D.c y) = D.blk (D.c x) := by
        intro y hy hyK
        rcases mem_union.1 hy with h | h
        · rw [D.mem_part.1 h]
        · exact absurd hyK (mem_sdiff.1 (hS1 h)).2
      exact ⟨S, hSM, hS2, hP _ _ hK a hKr b hxK c fun y h1 h2 => hd y h2 h1,
        hP _ _ a hK b hKr c hxK hd⟩
    obtain ⟨S, hS1, hS2, hS3, -⟩ := reach K hK hKr hxK
    obtain ⟨T, hT1, hT2, -, hT3⟩ := reach L hL hLr hxL
    apply hT3
    refine exchange_connected (M := M) (e := e) (fun S => P (B ∪ S)) ?_ _ S hS1 T hT1 hS2 hT2 rfl
      (hS3 h)
    intro S hS a haS b hbM hbS hSe hPS
    obtain ⟨a1, b1, c1⟩ := hKD S hS hSe
    have hbe : b ∉ S.erase a := fun h => hbS (mem_of_mem_erase h)
    have hS' : insert b (S.erase a) ⊆ M := insert_subset hbM ((erase_subset _ _).trans hS)
    have hS'e : (insert b (S.erase a)).card = e := by
      have := card_pos.2 ⟨a, haS⟩
      rw [card_insert_of_notMem hbe, card_erase_of_mem haS]; omega
    obtain ⟨a2, b2, c2⟩ := hKD _ hS' hS'e
    have h1 : e ≤ (M \ insert b S).card := by
      rw [card_sdiff_of_subset (insert_subset hbM hS), card_insert_of_notMem hbS, hSe]; omega
    obtain ⟨U, hU1, hU2⟩ := exists_subset_card_eq h1
    have hUM : U ⊆ M := hU1.trans sdiff_subset
    obtain ⟨a3, b3, c3⟩ := hKD U hUM hU2
    have h2 : P (B ∪ U) := hP _ _ a1 a3 b1 b3 c1 c3 (fun y hy hyU => by
      rcases mem_union.1 hyU with h | h
      · rw [D.mem_part.1 h]
      · rcases mem_union.1 hy with h' | h'
        · rw [D.mem_part.1 h']
        · exact absurd (mem_insert_of_mem h') (mem_sdiff.1 (hU1 h)).2) hPS
    refine hP _ _ a3 a2 b3 b2 c3 c2 (fun y hyU hy => ?_) h2
    rcases mem_union.1 hyU with h | h
    · rw [D.mem_part.1 h]
    · rcases mem_union.1 hy with h' | h'
      · rw [D.mem_part.1 h']
      · refine absurd ?_ (mem_sdiff.1 (hU1 h)).2
        rcases mem_insert.1 h' with h3 | h3
        · rw [h3]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_of_mem_erase h3)

include hF hj in
/-- Undoing a compression: if the compressed slice is a full star, so was the original one. -/
theorem slice_of_compr {r : ℕ} (hr : 0 < r) (hα : 2 * r ≤ D.O.card)
    (hint : ∀ A ∈ F, ∀ B ∈ F, ∃ y ∈ A, y ∈ B) {x : V}
    (hx : SliceStar D (D.compr j F) r x) : ∃ y, SliceStar D F r y := by
  by_cases hall : ∀ K ∈ F, K.card = r → x ∈ K
  · refine ⟨x, fun K hKr => ⟨fun h => ⟨hF K h, hall K h hKr⟩, fun h => ?_⟩⟩
    rcases mem_compr.1 ((hx K hKr).2 h) with ⟨h1, -⟩ | ⟨h1, A, hA, rfl⟩
    · exact h1
    · exfalso
      have hAr : A.card = r := by rw [← card_push (hF A hA), hKr]
      rcases mem_compr.1 ((hx A hAr).2 ⟨hF A hA, hall A hA hAr⟩) with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h1 h2
      · exact h2 hA
  · push Not at hall
    obtain ⟨A₀, hA₀, hA₀r, hxA₀⟩ := hall
    have m0 : D.push j A₀ ∉ F := fun h => hxA₀
      ((hx A₀ hA₀r).1 (mem_compr.2 (Or.inl ⟨hA₀, h⟩))).2
    have p0 : (D.push j A₀).card = r := by rw [card_push (hF _ hA₀), hA₀r]
    have x0 := (hx _ p0).1 (mem_compr.2 (Or.inr ⟨m0, A₀, hA₀, rfl⟩))
    obtain ⟨y, hy, hyx⟩ := mem_image.1 x0.2
    have hyj : D.c y = j := by
      by_contra h
      apply hxA₀
      rw [← hyx]; simpa [mv, h] using hy
    have hyx : D.φ y = x := by rw [← hyx]; simp [mv, hyj]
    have hcx : D.c x = D.top (D.blk j) := by rw [← hyx, c_φ, hyj]
    have hbx : D.blk (D.c x) = D.blk j := by rw [hcx, D.blk_top]
    have hxtop : D.c x = D.top (D.blk (D.c x)) := by rw [hbx, hcx]
    -- moved members come from sets through `y`
    have moved : ∀ A ∈ F, x ∉ A → x ∈ D.push j A → y ∈ A := by
      intro A _ hxA hxp
      obtain ⟨w, hw, hwx⟩ := mem_image.1 hxp
      have hwj : D.c w = j := by
        by_contra h
        apply hxA
        rw [← hwx]; simpa [mv, h] using hw
      have : D.φ w = D.φ y := by rw [hyx, ← hwx]; simp [mv, hwj]
      rwa [← D.φ_inj (hwj.trans hyj.symm) this]
    have hcol : ∀ L, D.Adm L → L.card = r → x ∈ L → L ∉ F := by
      intro L hL hLr hxL
      refine star_connected hα hxtop hr (· ∉ F) ?_ x0.1 hL p0 hLr x0.2 hxL m0
      intro K L hK hL hKr hLr hxK hxL hd hKF hLF
      rcases mem_compr.1 ((hx K hKr).2 ⟨hK, hxK⟩) with ⟨h1, -⟩ | ⟨-, A, hA, rfl⟩
      · exact hKF h1
      · obtain ⟨u, hu, huj⟩ := user_of_ne (D := D) (j := j) (A := A) fun h' => hKF (h'.symm ▸ hA)
        obtain ⟨z, hz1, hz2⟩ := hint A hA L hLF
        by_cases hb : D.blk (D.c z) = D.blk j
        · have h1 := user_blk (hF A hA) hu huj hz1 hb
          have h2 := hL z hz2 x hxL (by rw [hb, hbx])
          exact hj (by rw [← h1, h2, hcx, D.blk_top])
        · exact hb ((hd z ((mem_push_outside hb).2 hz1) hz2).trans hbx)
    refine ⟨y, fun K hKr => ⟨fun h => ⟨hF K h, ?_⟩, fun h => ?_⟩⟩
    · have hxK : x ∉ K := fun h' => hcol K (hF K h) hKr h' h
      have h1 : D.push j K ∉ F := fun h' => hxK
        ((hx K hKr).1 (mem_compr.2 (Or.inl ⟨h, h'⟩))).2
      have h2 : (D.push j K).card = r := by rw [card_push (hF _ h), hKr]
      exact moved K h hxK ((hx _ h2).1 (mem_compr.2 (Or.inr ⟨h1, K, h, rfl⟩))).2
    · have h2 : (D.push j K).card = r := by rw [card_push h.1, hKr]
      have h3 : x ∈ D.push j K := hyx ▸ φ_mem_push h.2 hyj
      have h4 := hcol _ (adm_push h.1) h2 h3
      rcases mem_compr.1 ((hx _ h2).2 ⟨adm_push h.1, h3⟩) with ⟨h5, -⟩ | ⟨-, A, hA, hAK⟩
      · exact absurd h5 h4
      · obtain ⟨u, hu, huj⟩ := user_of_ne (D := D) (j := j) (A := A)
          fun h' => h4 (hAK ▸ h'.symm ▸ hA)
        rwa [← push_inj (hF A hA) h.1 hu huj h.2 hyj hAK]

end DP

end HolroydTalbotDoublePartitions
