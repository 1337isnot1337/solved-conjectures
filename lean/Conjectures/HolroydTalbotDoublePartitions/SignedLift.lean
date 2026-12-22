import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Equality cases in uniform clique lifts

Let `B` be an `r`-uniform set system in which some star is a largest intersecting subfamily. The
`k`-label lift replaces each member by all its labelings with labels in `Fin k`. For `k ≥ 3` the
largest intersecting subfamilies of the lift are all full stars. For `k = 2` they are given by
antipodal selectors on the core of a largest star of `B`.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section Words

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} [NeZero k]

/-- A family of words, every two of which agree somewhere. -/
def Agree (P : Finset (I → Fin k)) : Prop := ∀ f ∈ P, ∀ g ∈ P, ∃ i, f i = g i

/-- Coordinatewise shifts conjugated by fixed permutations. -/
def sh (e : I → Equiv.Perm (Fin k)) (c : Fin k) : (I → Fin k) ≃ (I → Fin k) :=
  Equiv.piCongrRight fun i => (e i).symm.trans ((Equiv.addRight c).trans (e i))

theorem sh_apply (e : I → Equiv.Perm (Fin k)) (c : Fin k) (f : I → Fin k) (i : I) :
    sh e c f i = e i ((e i).symm (f i) + c) := rfl

theorem sum_orbit (P : Finset (I → Fin k)) (e : I → Equiv.Perm (Fin k)) :
    ∑ f : I → Fin k, (univ.filter fun c => sh e c f ∈ P).card = k * P.card := by
  simp only [card_filter]
  rw [sum_comm]
  have : ∀ c : Fin k, ∑ f : I → Fin k, (if sh e c f ∈ P then 1 else 0) = P.card := by
    intro c
    rw [Equiv.sum_comp (sh e c) (fun f => if f ∈ P then 1 else 0)]
    simp
  rw [sum_congr rfl fun c _ => this c]
  simp

theorem orbit_le {P : Finset (I → Fin k)} (hP : Agree P) (e : I → Equiv.Perm (Fin k))
    (f : I → Fin k) : (univ.filter fun c => sh e c f ∈ P).card ≤ 1 := by
  rw [card_le_one]
  intro c hc d hd
  obtain ⟨i, hi⟩ := hP _ (mem_filter.1 hc).2 _ (mem_filter.1 hd).2
  rw [sh_apply, sh_apply] at hi
  exact add_left_cancel ((e i).injective hi)

theorem agree_card_le {P : Finset (I → Fin k)} (hP : Agree P) :
    k * P.card ≤ k ^ Fintype.card I := by
  rw [← sum_orbit P fun _ => Equiv.refl _]
  refine (sum_le_sum fun f _ => orbit_le hP _ f).trans ?_
  simp

/-- A family of maximum size contains a member of every system of `k` disjoint words. -/
theorem agree_hits {P : Finset (I → Fin k)} (hP : Agree P)
    (hc : k * P.card = k ^ Fintype.card I) (e : I → Equiv.Perm (Fin k)) :
    ∃ c, (fun i => e i c) ∈ P := by
  have h1 : ∑ f : I → Fin k, (univ.filter fun c => sh e c f ∈ P).card =
      ∑ _f : I → Fin k, 1 := by rw [sum_orbit, hc]; simp
  have h2 := (sum_eq_sum_iff_of_le fun f _ => orbit_le hP e f).1 h1 (fun i => e i 0) (mem_univ _)
  obtain ⟨c, hc⟩ := card_pos.1 (by rw [h2]; norm_num :
    0 < (univ.filter fun c => sh e c (fun i => e i 0) ∈ P).card)
  refine ⟨c, ?_⟩
  have h3 := (mem_filter.1 hc).2
  have h4 : sh e c (fun i => e i 0) = fun i => e i c := by
    funext i; rw [sh_apply, Equiv.symm_apply_apply, zero_add]
  rwa [h4] at h3

theorem exists_perm {a b x y : Fin k} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin k), σ a = x ∧ σ b = y := by
  let σ := Equiv.swap a x
  have h1 : σ a = x := Equiv.swap_apply_left a x
  have h2 : x ≠ σ b := fun h => hab (σ.injective (h1.trans h))
  refine ⟨σ.trans (Equiv.swap (σ b) y), ?_, ?_⟩
  · rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2 hxy]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- The word equal to `x` on `A` and to `y` elsewhere. -/
def mix (A : Finset I) (x y : I → Fin k) : I → Fin k := fun i => if i ∈ A then x i else y i

theorem avoid_two (hk : 3 ≤ k) (a b : Fin k) : ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra h
  push Not at h
  have h1 : (univ : Finset (Fin k)) ⊆ {a, b} := fun c _ => by
    rw [mem_insert, mem_singleton]
    by_cases hc : c = a
    · exact Or.inl hc
    · exact Or.inr (h c hc)
  have h2 := card_le_card h1
  have h3 := card_le_two (a := a) (b := b)
  rw [card_univ, Fintype.card_fin] at h2
  omega

section Dictator

variable (hk : 3 ≤ k) {P : Finset (I → Fin k)} (hP : Agree P)
  (hc : k * P.card = k ^ Fintype.card I)

include hk hP hc in
theorem mix_or {x y : I → Fin k} (hx : x ∈ P) (hxy : ∀ i, y i ≠ x i) (A : Finset I) :
    mix A x y ∈ P ∨ mix A y x ∈ P := by
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  set o : Fin k := ⟨0, by omega⟩
  set u : Fin k := ⟨1, by omega⟩
  choose e he1 he2 using fun i => exists_perm h01 (hxy i).symm
  obtain ⟨c, hcP⟩ := agree_hits hP hc
    fun i => if i ∈ A then e i else (Equiv.swap o u).trans (e i)
  by_cases h0 : c = o
  · left
    convert hcP using 1
    funext i
    unfold mix
    split_ifs
    · rw [h0, he1]
    · rw [h0, Equiv.trans_apply, Equiv.swap_apply_left, he2]
  · by_cases h1 : c = u
    · right
      convert hcP using 1
      funext i
      unfold mix
      split_ifs
      · rw [h1, he2]
      · rw [h1, Equiv.trans_apply, Equiv.swap_apply_right, he1]
    · exfalso
      obtain ⟨i, hi⟩ := hP _ hcP _ hx
      split_ifs at hi
      · rw [← he1 i] at hi; exact h0 ((e i).injective hi)
      · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, ← he1 i] at hi
        exact h0 ((e i).injective hi)

/-- `A` controls membership at `x`. -/
def Ctl (P : Finset (I → Fin k)) (x : I → Fin k) (A : Finset I) : Prop :=
  ∀ y : I → Fin k, (∀ i, y i ≠ x i) → mix A x y ∈ P

include hk hP hc in
theorem ctl_of {x y : I → Fin k} (hx : x ∈ P) (hxy : ∀ i, y i ≠ x i) {A : Finset I}
    (h : mix A x y ∈ P) : Ctl P x A := by
  intro z hz
  refine (mix_or hk hP hc hx hz A).resolve_right fun h' => ?_
  obtain ⟨i, hi⟩ := hP _ h _ h'
  unfold mix at hi
  split_ifs at hi
  · exact hz i hi.symm
  · exact hxy i hi

include hk hP hc in
theorem ctl_inter {x : I → Fin k} (hx : x ∈ P) {A B : Finset I} (hA : Ctl P x A)
    (hB : Ctl P x B) : Ctl P x (A ∩ B) := by
  choose y hy _ using fun i => avoid_two hk (x i) (x i)
  choose w hw1 hw2 using fun i => avoid_two hk (x i) (y i)
  set x' := mix A x y with hx'
  have hx'P : x' ∈ P := hA y hy
  have hwx' : ∀ i, w i ≠ x' i := by
    intro i; rw [hx']; unfold mix; split_ifs
    · exact hw1 i
    · exact hw2 i
  -- `mix B x w` agrees with `x'` exactly on `A ∩ B`
  let z : I → Fin k := fun i => if i ∈ B then (if i ∈ A then w i else x i) else w i
  have hz : ∀ i, z i ≠ x' i := by
    intro i
    simp only [z, hx', mix]
    split_ifs
    · exact hw1 i
    · exact (hy i).symm
    · exact hw1 i
    · exact hw2 i
  have h1 : mix (A ∩ B) x' z = mix B x w := by
    funext i
    simp only [mix, z, hx', mem_inter]
    by_cases h : i ∈ A <;> by_cases h' : i ∈ B <;> simp [h, h']
  have h2 : Ctl P x' (A ∩ B) := ctl_of hk hP hc hx'P hz (by rw [h1]; exact hB w hw1)
  have h3 := h2 w hwx'
  have h4 : mix (A ∩ B) x' w = mix (A ∩ B) x w := by
    funext i
    simp only [mix, hx', mem_inter]
    by_cases h : i ∈ A <;> simp [h]
  rw [h4] at h3
  exact ctl_of hk hP hc hx hw1 h3

include hk hP hc in
/-- For at least three labels, a largest pairwise agreeing family of words fixes one letter. -/
theorem dictator : ∃ i a, P = univ.filter fun f : I → Fin k => f i = a := by
  have hP0 : 0 < P.card := by
    rcases Nat.eq_zero_or_pos P.card with h | h
    · rw [h, mul_zero] at hc
      exact absurd hc.symm (pow_ne_zero _ (NeZero.ne k))
    · exact h
  obtain ⟨x, hx⟩ := card_pos.1 hP0
  choose y hy _ using fun i => avoid_two hk (x i) (x i)
  have h1 : ∃ i, Ctl P x {i} := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ i, Ctl P x {i}ᶜ := by
      intro i
      refine ctl_of hk hP hc hx hy (((mix_or hk hP hc hx hy {i}).resolve_left fun h =>
        hcon i (ctl_of hk hP hc hx hy h)) |> fun h => ?_)
      convert h using 1
      funext j
      simp only [mix, mem_compl]
      by_cases hj : j ∈ ({i} : Finset I) <;> simp [hj]
    have h3 : ∀ s : Finset I, Ctl P x sᶜ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro z _
        have : mix (∅ : Finset I)ᶜ x z = x := by funext i; simp [mix]
        rw [this]; exact hx
      | insert a s _ ih =>
        rw [insert_eq, compl_union]
        exact ctl_inter hk hP hc hx (h2 a) ih
    have h4 := h3 univ y hy
    have h5 : mix (univ : Finset I)ᶜ x y = y := by funext i; simp [mix]
    rw [h5] at h4
    obtain ⟨i, hi⟩ := hP _ h4 _ hx
    exact hy i hi
  obtain ⟨i, hi⟩ := h1
  refine ⟨i, x i, eq_of_subset_of_card_le (fun t ht => ?_) ?_⟩
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra hne
    choose w hw1 hw2 using fun i => avoid_two hk (x i) (t i)
    obtain ⟨j, hj⟩ := hP _ (hi w hw1) _ ht
    unfold mix at hj
    split_ifs at hj with h
    · rw [mem_singleton.1 h] at hj; exact hne hj.symm
    · exact hw2 j hj
  · have h2 : Agree (univ.filter fun f : I → Fin k => f i = x i) := fun f hf g hg =>
      ⟨i, by rw [(mem_filter.1 hf).2, (mem_filter.1 hg).2]⟩
    have h3 := agree_card_le h2
    rw [← hc] at h3
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

end Dictator

end Words

section Lift

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every two members meet, a member paired with itself included. -/
def Meets {W : Type*} [DecidableEq W] (F : Finset (Finset W)) : Prop :=
  ∀ A ∈ F, ∀ A' ∈ F, (A ∩ A').Nonempty

/-- The members of a set system containing `v`. -/
def through {W : Type*} [DecidableEq W] (B : Finset (Finset W)) (v : W) : Finset (Finset W) :=
  B.filter (v ∈ ·)

open Classical in
/-- The uniform `k`-label lift: sets of labelled points with distinct first coordinates whose
projection belongs to `B`. -/
noncomputable def signedLift (B : Finset (Finset V)) (k : ℕ) : Finset (Finset (V × Fin k)) :=
  univ.filter fun A => A.image Prod.fst ∈ B ∧ Set.InjOn Prod.fst (A : Set (V × Fin k))

/-- The labelled set over `S` with labels given by `f`. -/
def lab {k : ℕ} (S : Finset V) (f : V → Fin k) : Finset (V × Fin k) := S.image fun v => (v, f v)

variable {k : ℕ}

theorem mem_lab {S : Finset V} {f : V → Fin k} {q : V × Fin k} :
    q ∈ lab S f ↔ q.1 ∈ S ∧ f q.1 = q.2 := by
  obtain ⟨v, a⟩ := q
  simp only [lab, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨w, h1, rfl, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨v, h1, rfl, h2⟩

theorem image_lab (S : Finset V) (f : V → Fin k) : (lab S f).image Prod.fst = S := by
  unfold lab; rw [image_image]; exact image_id

theorem lab_eq_iff {S : Finset V} {f g : V → Fin k} :
    lab S f = lab S g ↔ ∀ v ∈ S, f v = g v := by
  constructor
  · intro h v hv
    have : (v, f v) ∈ lab S g := h ▸ mem_lab.2 ⟨hv, rfl⟩
    exact (mem_lab.1 this).2.symm
  · intro h
    ext q
    rw [mem_lab, mem_lab]
    exact ⟨fun h' => ⟨h'.1, (h _ h'.1) ▸ h'.2⟩, fun h' => ⟨h'.1, (h _ h'.1).trans h'.2⟩⟩

variable {B : Finset (Finset V)}

theorem mem_signedLift [NeZero k] {A : Finset (V × Fin k)} :
    A ∈ signedLift B k ↔ ∃ S ∈ B, ∃ f : V → Fin k, A = lab S f := by
  classical
  unfold signedLift
  rw [mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    have h3 : ∀ v, ∃ a, v ∈ A.image Prod.fst → (v, a) ∈ A := by
      intro v
      by_cases h : v ∈ A.image Prod.fst
      · obtain ⟨⟨w, a⟩, hq, rfl⟩ := mem_image.1 h
        exact ⟨a, fun _ => hq⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using h3
    refine ⟨_, h1, f, ?_⟩
    ext q
    rw [mem_lab]
    constructor
    · intro hq
      have h4 := mem_image_of_mem Prod.fst hq
      refine ⟨h4, ?_⟩
      exact congrArg Prod.snd (h2 (mem_coe.2 (hf _ h4)) (mem_coe.2 hq) rfl)
    · rintro ⟨h4, h5⟩
      have := hf _ h4
      rwa [h5] at this
  · rintro ⟨S, hS, f, rfl⟩
    refine ⟨mem_univ _, by rwa [image_lab], fun q hq q' hq' h => ?_⟩
    have h1 := (mem_lab.1 (mem_coe.1 hq)).2
    have h2 := (mem_lab.1 (mem_coe.1 hq')).2
    exact Prod.ext h (by rw [← h1, ← h2, h])

/-- All total labelings whose restriction to `S` is selected. -/
def fib (F : Finset (Finset (V × Fin k))) (S : Finset V) : Finset (V → Fin k) :=
  univ.filter fun f => lab S f ∈ F

theorem mem_fib {F : Finset (Finset (V × Fin k))} {S : Finset V} {f : V → Fin k} :
    f ∈ fib F S ↔ lab S f ∈ F := by simp [fib]

theorem card_agree_on (S : Finset V) (f : V → Fin k) :
    (univ.filter fun g : V → Fin k => ∀ v ∈ S, g v = f v).card =
      k ^ (Fintype.card V - S.card) := by
  have : (univ.filter fun g : V → Fin k => ∀ v ∈ S, g v = f v) =
      Fintype.piFinset fun v => if v ∈ S then {f v} else univ := by
    ext g
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, h⟩ v
      split_ifs with hv
      · exact mem_singleton.2 (h v hv)
      · exact mem_univ _
    · intro h
      refine ⟨mem_univ _, fun v hv => ?_⟩
      have := h v
      rwa [ite_eq_left hv, mem_singleton] at this
  rw [this, Fintype.card_piFinset]
  have h2 : ∀ v, ((if v ∈ S then {f v} else univ : Finset (Fin k))).card =
      if v ∈ Sᶜ then k else 1 := by
    intro v
    by_cases hv : v ∈ S <;> simp [hv]
  rw [prod_congr rfl fun v _ => h2 v, prod_ite_mem, univ_inter, prod_const, card_compl]

variable [NeZero k] {r : ℕ} (hr : ∀ S ∈ B, S.card = r) {F : Finset (Finset (V × Fin k))}
  (hF : F ⊆ signedLift B k) (hint : Meets F)

include hr hF in
theorem sum_fib : ∑ S ∈ B, (fib F S).card = k ^ (Fintype.card V - r) * F.card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := F) (f := fun A => A.image Prod.fst) (t := B), mul_sum]
  · refine sum_congr rfl fun S hS => ?_
    rw [card_eq_sum_card_fiberwise (f := fun f => lab S f)
      (t := F.filter fun A => A.image Prod.fst = S), mul_comm]
    · refine sum_const_nat fun A hA => ?_
      obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
      obtain ⟨T, -, f, rfl⟩ := mem_signedLift.1 (hF hA1)
      rw [image_lab] at hA2
      subst hA2
      rw [← hr T hS, ← card_agree_on T f]
      congr 1
      ext g
      rw [mem_filter, mem_filter, mem_fib]
      constructor
      · rintro ⟨-, h⟩; exact ⟨mem_univ _, lab_eq_iff.1 h⟩
      · rintro ⟨-, h⟩
        have := lab_eq_iff.2 h
        exact ⟨this ▸ hA1, this⟩
    · intro f hf
      exact mem_coe.2 (mem_filter.2 ⟨mem_fib.1 (mem_coe.1 hf), image_lab S f⟩)
  · intro A hA
    obtain ⟨S, hS, f, rfl⟩ := mem_signedLift.1 (hF (mem_coe.1 hA))
    dsimp only
    rw [image_lab]; exact mem_coe.2 hS

theorem lab_inter {S T : Finset V} {f g : V → Fin k} (h : (lab S f ∩ lab T g).Nonempty) :
    ∃ v, v ∈ S ∧ v ∈ T ∧ f v = g v := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨h1, h2⟩ := mem_inter.1 hq
  exact ⟨q.1, (mem_lab.1 h1).1, (mem_lab.1 h2).1, (mem_lab.1 h1).2.trans (mem_lab.1 h2).2.symm⟩

include hint in
theorem fib_agree (S T : Finset V) : ∀ f ∈ fib F S, ∀ g ∈ fib F T, ∃ v, v ∈ S ∧ v ∈ T ∧
    f v = g v := fun _ hf _ hg => lab_inter (hint _ (mem_fib.1 hf) _ (mem_fib.1 hg))

/-- The occupied supports. -/
def occ (B : Finset (Finset V)) (F : Finset (Finset (V × Fin k))) : Finset (Finset V) :=
  B.filter fun S => (fib F S).Nonempty

variable {M : ℕ} (hEKR : ∀ B' ⊆ B, Meets B' → B'.card ≤ M)

include hint hEKR in
theorem card_occ_le : (occ B F).card ≤ M := by
  refine hEKR _ (filter_subset _ _) fun S hS T hT => ?_
  obtain ⟨f, hf⟩ := (mem_filter.1 hS).2
  obtain ⟨g, hg⟩ := (mem_filter.1 hT).2
  obtain ⟨v, h1, h2, -⟩ := fib_agree hint S T f hf g hg
  exact ⟨v, mem_inter.2 ⟨h1, h2⟩⟩

include hint in
theorem fib_card_le (S : Finset V) : k * (fib F S).card ≤ k ^ Fintype.card V :=
  agree_card_le fun f hf g hg => by
    obtain ⟨v, -, -, h⟩ := fib_agree hint S S f hf g hg
    exact ⟨v, h⟩

theorem sum_occ : ∑ S ∈ B, k * (fib F S).card = ∑ S ∈ occ B F, k * (fib F S).card := by
  symm
  refine sum_subset (filter_subset _ _) fun S hS hS' => ?_
  have : fib F S = ∅ := by
    by_contra h
    exact hS' (mem_filter.2 ⟨hS, nonempty_iff_ne_empty.2 h⟩)
  rw [this]; simp

variable (hr1 : 1 ≤ r)

include hr hF hint hEKR hr1 in
/-- The lift inequality of Holroyd and Talbot. -/
theorem signedLift_bound (hB : B.Nonempty) : F.card ≤ M * k ^ (r - 1) := by
  obtain ⟨S₀, hS₀⟩ := hB
  have hn : r ≤ Fintype.card V := hr S₀ hS₀ ▸ card_le_univ S₀
  have h1 : k ^ (Fintype.card V - r + 1) * F.card ≤ M * k ^ Fintype.card V := by
    calc k ^ (Fintype.card V - r + 1) * F.card = k * ∑ S ∈ B, (fib F S).card := by
          rw [sum_fib hr hF]; ring
      _ = ∑ S ∈ occ B F, k * (fib F S).card := by rw [mul_sum, sum_occ]
      _ ≤ (occ B F).card * k ^ Fintype.card V := by
          rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun S _ => fib_card_le hint S
      _ ≤ _ := Nat.mul_le_mul_right _ (card_occ_le hint hEKR)
  have h2 : k ^ Fintype.card V = k ^ (Fintype.card V - r + 1) * k ^ (r - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h2] at h1
  have h3 : k ^ (Fintype.card V - r + 1) * F.card ≤
      k ^ (Fintype.card V - r + 1) * (M * k ^ (r - 1)) := h1.trans (le_of_eq (by ring))
  exact Nat.le_of_mul_le_mul_left h3 (pow_pos (NeZero.pos k) (Fintype.card V - r + 1))

include hr hF hint hEKR hr1 in
theorem signedLift_equality (hB : B.Nonempty) (hc : F.card = M * k ^ (r - 1)) :
    (occ B F).card = M ∧ ∀ S ∈ occ B F, k * (fib F S).card = k ^ Fintype.card V := by
  obtain ⟨S₀, hS₀⟩ := hB
  have hn : r ≤ Fintype.card V := hr S₀ hS₀ ▸ card_le_univ S₀
  have h2 : k ^ Fintype.card V = k ^ (Fintype.card V - r + 1) * k ^ (r - 1) := by
    rw [← pow_add]; congr 1; omega
  have h1 : ∑ S ∈ occ B F, k * (fib F S).card = M * k ^ Fintype.card V := by
    calc _ = k * ∑ S ∈ B, (fib F S).card := by rw [mul_sum]; exact sum_occ.symm
      _ = k ^ (Fintype.card V - r + 1) * F.card := by rw [sum_fib hr hF]; ring
      _ = _ := by rw [hc, h2]; ring
  have h3 : ∑ S ∈ occ B F, k * (fib F S).card ≤ (occ B F).card * k ^ Fintype.card V := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun S _ => fib_card_le hint S
  have hpos : 0 < k ^ Fintype.card V := pow_pos (NeZero.pos k) _
  have h4 : (occ B F).card = M := by
    refine (card_occ_le hint hEKR).antisymm ?_
    rw [h1] at h3
    exact Nat.le_of_mul_le_mul_right h3 hpos
  refine ⟨h4, (sum_eq_sum_iff_of_le fun S _ => fib_card_le hint S).1 ?_⟩
  rw [h1, sum_const, h4, smul_eq_mul]

theorem meets_through {W : Type*} [DecidableEq W] (B : Finset (Finset W)) (v : W) :
    Meets (through B v) := fun _ hA _ hA' =>
  ⟨v, mem_inter.2 ⟨(mem_filter.1 hA).2, (mem_filter.1 hA').2⟩⟩

end Lift

section Theorems

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)} {r M : ℕ}

/-- **Rigidity of clique lifts with at least three labels.** Let `B` be a nonempty `r`-uniform
set system, `r ≥ 1`, whose intersecting subfamilies have at most `M` members, where `M` is the
size of some star. For `k ≥ 3`, every intersecting subfamily of the `k`-label lift with at least as
many members as every intersecting subfamily is a full star of the lift. -/
theorem signedLift_star {k : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hB : B.Nonempty)
    (hr : ∀ S ∈ B, S.card = r) (hEKR : ∀ B' ⊆ B, Meets B' → B'.card ≤ M)
    (hM : ∃ v, (through B v).card = M) {F : Finset (Finset (V × Fin k))}
    (hF : F ⊆ signedLift B k) (hint : Meets F)
    (hmax : ∀ F' ⊆ signedLift B k, Meets F' → F'.card ≤ F.card) :
    ∃ q, F = through (signedLift B k) q := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hM0 : 0 < M := by
    obtain ⟨S, hS⟩ := hB
    refine (hEKR {S} (singleton_subset_iff.2 hS) fun A hA A' hA' => ?_).trans_lt' (by simp)
    rw [mem_singleton.1 hA, mem_singleton.1 hA', inter_self, ← card_pos, hr S hS]
    omega
  -- the full star over a largest base star has the maximum size
  have hc : F.card = M * k ^ (r - 1) := by
    refine (signedLift_bound hr hF hint hEKR hr1 hB).antisymm ?_
    obtain ⟨v, hv⟩ := hM
    refine le_trans ?_ (hmax (through (signedLift B k) (v, 0)) (filter_subset _ _)
      (meets_through _ _))
    have hsub : through (signedLift B k) (v, 0) ⊆ signedLift B k := filter_subset _ _
    have h1 := sum_fib hr hsub
    have h2 : ∀ S ∈ through B v, k * (fib (through (signedLift B k) (v, 0)) S).card =
        k ^ Fintype.card V := by
      intro S hS
      obtain ⟨h3, h4⟩ := mem_filter.1 hS
      have h5 : fib (through (signedLift B k) (v, 0)) S =
          univ.filter fun f : V → Fin k => ∀ w ∈ ({v} : Finset V), f w = (fun _ => 0) w := by
        ext f
        rw [mem_fib, through, mem_filter, mem_filter, mem_lab]
        constructor
        · rintro ⟨-, -, h⟩
          exact ⟨mem_univ _, fun w hw => by rw [mem_singleton.1 hw]; exact h⟩
        · rintro ⟨-, h⟩
          exact ⟨mem_signedLift.2 ⟨S, h3, f, rfl⟩, h4, h v (mem_singleton_self v)⟩
      rw [h5, card_agree_on, card_singleton, ← pow_succ']
      congr 1
      have := Fintype.card_pos_iff.2 ⟨v⟩
      omega
    obtain ⟨S₀, hS₀⟩ := hB
    have hn : r ≤ Fintype.card V := hr S₀ hS₀ ▸ card_le_univ S₀
    have h3 : M * k ^ Fintype.card V ≤ k ^ (Fintype.card V - r + 1) *
        (through (signedLift B k) (v, 0)).card := by
      calc M * k ^ Fintype.card V =
            ∑ S ∈ through B v, k * (fib (through (signedLift B k) (v, 0)) S).card := by
            rw [sum_congr rfl h2, sum_const, hv, smul_eq_mul]
        _ ≤ ∑ S ∈ B, k * (fib (through (signedLift B k) (v, 0)) S).card :=
            sum_le_sum_of_subset (filter_subset _ _)
        _ = _ := by rw [← mul_sum, h1]; ring
    have h4 : k ^ Fintype.card V = k ^ (Fintype.card V - r + 1) * k ^ (r - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h4] at h3
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (NeZero.pos k) (Fintype.card V - r + 1))
    calc _ = _ := by ring
      _ ≤ _ := h3
  obtain ⟨h1, h2⟩ := signedLift_equality hr hF hint hEKR hr1 hB hc
  have hd : ∀ S ∈ occ B F, ∃ i a, fib F S = univ.filter fun f : V → Fin k => f i = a :=
    fun S hS => dictator hk (fun f hf g hg => by
      obtain ⟨v, -, -, h⟩ := fib_agree hint S S f hf g hg
      exact ⟨v, h⟩) (h2 S hS)
  obtain ⟨S₀, hS₀⟩ := card_pos.1 (h1 ▸ hM0 : 0 < (occ B F).card)
  obtain ⟨i, a, hia⟩ := hd S₀ hS₀
  refine ⟨(i, a), eq_of_subset_of_card_le (fun A hA => ?_)
    (hmax _ (filter_subset _ _) (meets_through _ _))⟩
  refine mem_filter.2 ⟨hF hA, ?_⟩
  obtain ⟨T, hT, g, rfl⟩ := mem_signedLift.1 (hF hA)
  have hg : g ∈ fib F T := mem_fib.2 hA
  choose w hw _ using fun v => avoid_two hk (g v) (g v)
  -- a word with value `a` at `i` disagreeing with `g` elsewhere
  have hf : (fun v => if v = i then a else w v) ∈ fib F S₀ := by rw [hia]; simp
  obtain ⟨v, -, hvT, hv⟩ := fib_agree hint S₀ T _ hf g hg
  split_ifs at hv with hvi
  · subst hvi
    exact mem_lab.2 ⟨hvT, hv.symm⟩
  · exact absurd hv (hw v)

/-- The other binary labeling. -/
def opp (f : V → Fin 2) : V → Fin 2 := fun v => f v + 1

theorem opp_ne (f : V → Fin 2) (v : V) : opp f v ≠ f v := by
  unfold opp; generalize f v = a; revert a; decide

theorem eq_opp_of_ne {a b : Fin 2} (h : a ≠ b) : a = b + 1 := by revert a b; decide

/-- An antipodal selector on a set `C` of coordinates: membership depends only on the labels on
`C`, and exactly one of two opposite labelings is selected. -/
def IsSelector (C : Finset V) (Φ : Finset (V → Fin 2)) : Prop :=
  (∀ f g : V → Fin 2, (∀ v ∈ C, f v = g v) → (f ∈ Φ ↔ g ∈ Φ)) ∧ ∀ f, f ∈ Φ ↔ opp f ∉ Φ

/-- The points common to all members of a family. -/
def core (P : Finset (Finset V)) : Finset V := univ.filter fun v => ∀ S ∈ P, v ∈ S

/-- All labelings of members of `P` by words in `Φ`. -/
def labelings (P : Finset (Finset V)) (Φ : Finset (V → Fin 2)) : Finset (Finset (V × Fin 2)) :=
  (P ×ˢ Φ).image fun q => lab q.1 q.2

theorem mem_labelings {P : Finset (Finset V)} {Φ : Finset (V → Fin 2)}
    {A : Finset (V × Fin 2)} : A ∈ labelings P Φ ↔ ∃ S ∈ P, ∃ f ∈ Φ, A = lab S f := by
  unfold labelings
  rw [mem_image]
  constructor
  · rintro ⟨⟨S, f⟩, h, rfl⟩
    exact ⟨S, (mem_product.1 h).1, f, (mem_product.1 h).2, rfl⟩
  · rintro ⟨S, hS, f, hf, rfl⟩
    exact ⟨(S, f), mem_product.2 ⟨hS, hf⟩, rfl⟩

theorem selector_agree {C : Finset V} {Φ : Finset (V → Fin 2)} (h : IsSelector C Φ)
    {f g : V → Fin 2} (hf : f ∈ Φ) (hg : g ∈ Φ) : ∃ v ∈ C, f v = g v := by
  by_contra hcon
  push Not at hcon
  have h1 : opp g ∈ Φ := (h.1 f (opp g) fun v hv => eq_opp_of_ne (hcon v hv)).1 hf
  exact (h.2 g).1 hg h1

theorem selector_card {C : Finset V} {Φ : Finset (V → Fin 2)} (h : IsSelector C Φ) :
    2 * Φ.card = 2 ^ Fintype.card V := by
  have h1 : (univ.filter fun f => f ∉ Φ).card = Φ.card := by
    symm
    refine card_bij (fun f _ => opp f) (fun f hf => mem_filter.2 ⟨mem_univ _, (h.2 f).1 hf⟩)
      (fun f _ g _ hfg => ?_) (fun f hf => ?_)
    · funext v
      exact add_right_cancel (congrFun hfg v)
    · have hoo : opp (opp f) = f := by
        funext v; unfold opp; generalize f v = a; revert a; decide
      refine ⟨opp f, ?_, hoo⟩
      rw [h.2, hoo]; exact (mem_filter.1 hf).2
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (V → Fin 2))) (fun f => f ∈ Φ)
  rw [h1, card_univ, Fintype.card_fun, Fintype.card_fin] at h2
  have h3 : (univ.filter fun f => f ∈ Φ) = Φ := by ext f; simp
  rw [h3] at h2
  omega

variable (hr1 : 1 ≤ r) (hB : B.Nonempty) (hr : ∀ S ∈ B, S.card = r)
  (hEKR : ∀ B' ⊆ B, Meets B' → B'.card ≤ M)

theorem mem_core {P : Finset (Finset V)} {v : V} : v ∈ core P ↔ ∀ S ∈ P, v ∈ S := by simp [core]

include hr1 hB hr in
/-- Every selector over a largest base star gives an intersecting family of size `M * 2^(r-1)`. -/
theorem labelings_spec {v : V} (hv : (through B v).card = M) {Φ : Finset (V → Fin 2)}
    (hΦ : IsSelector (core (through B v)) Φ) :
    labelings (through B v) Φ ⊆ signedLift B 2 ∧ Meets (labelings (through B v) Φ) ∧
      (labelings (through B v) Φ).card = M * 2 ^ (r - 1) := by
  have hsub : labelings (through B v) Φ ⊆ signedLift B 2 := by
    intro A hA
    obtain ⟨S, hS, f, -, rfl⟩ := mem_labelings.1 hA
    exact mem_signedLift.2 ⟨S, (mem_filter.1 hS).1, f, rfl⟩
  refine ⟨hsub, fun A hA A' hA' => ?_, ?_⟩
  · obtain ⟨S, hS, f, hf, rfl⟩ := mem_labelings.1 hA
    obtain ⟨T, hT, g, hg, rfl⟩ := mem_labelings.1 hA'
    obtain ⟨w, hw, hfg⟩ := selector_agree hΦ hf hg
    have := mem_core.1 hw
    exact ⟨(w, f w), mem_inter.2 ⟨mem_lab.2 ⟨this S hS, rfl⟩, mem_lab.2 ⟨this T hT, hfg.symm⟩⟩⟩
  · have h1 := sum_fib hr hsub
    have h2 : ∀ S ∈ B, (fib (labelings (through B v) Φ) S).card =
        if S ∈ through B v then Φ.card else 0 := by
      intro S _
      split_ifs with h
      · congr 1
        ext f
        rw [mem_fib, mem_labelings]
        constructor
        · rintro ⟨T, hT, g, hg, h'⟩
          have hST : S = T := by rw [← image_lab S f, h', image_lab]
          subst hST
          exact (hΦ.1 f g fun w hw => lab_eq_iff.1 h' w (mem_core.1 hw S h)).2 hg
        · intro hf; exact ⟨S, h, f, hf, rfl⟩
      · rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro f hf
        obtain ⟨T, hT, g, -, h'⟩ := mem_labelings.1 (mem_fib.1 hf)
        apply h
        rwa [← image_lab S f, h', image_lab]
    rw [sum_congr rfl h2, ← sum_filter, filter_mem_eq_inter,
      (inter_eq_right.2 (filter_subset _ _) : B ∩ through B v = through B v), sum_const, hv, smul_eq_mul] at h1
    obtain ⟨S₀, hS₀⟩ := hB
    have hn : r ≤ Fintype.card V := hr S₀ hS₀ ▸ card_le_univ S₀
    have h4 : 2 ^ Fintype.card V = 2 * 2 ^ (Fintype.card V - r) * 2 ^ (r - 1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have h3 := selector_card hΦ
    rw [h4] at h3
    have h5 : 0 < 2 ^ (Fintype.card V - r) := by positivity
    refine Nat.eq_of_mul_eq_mul_left h5 ?_
    rw [← h1]
    have h6 : Φ.card = 2 ^ (Fintype.card V - r) * 2 ^ (r - 1) := by
      refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
      rw [h3]; ring
    rw [h6]; ring

include hr1 hB hr hEKR in
/-- **Classification of the largest families in the binary lift.** With `B`, `r`, `M` as in
`signedLift_star`, an intersecting subfamily of the binary lift has maximum size exactly when it
consists of the labelings, by an antipodal selector on the core, of the members of a star of `B`
with `M` members. The core contains the centre of the star. -/
theorem signedLift_two_iff (hM : ∃ v, (through B v).card = M)
    (F : Finset (Finset (V × Fin 2))) :
    (F ⊆ signedLift B 2 ∧ Meets F ∧ ∀ F' ⊆ signedLift B 2, Meets F' → F'.card ≤ F.card) ↔
      ∃ v, (through B v).card = M ∧
        ∃ Φ, IsSelector (core (through B v)) Φ ∧ F = labelings (through B v) Φ := by
  classical
  constructor
  · rintro ⟨hF, hint, hmax⟩
    have hM0 : 0 < M := by
      obtain ⟨S, hS⟩ := hB
      refine (hEKR {S} (singleton_subset_iff.2 hS) fun A hA A' hA' => ?_).trans_lt' (by simp)
      rw [mem_singleton.1 hA, mem_singleton.1 hA', inter_self, ← card_pos, hr S hS]
      omega
    have hc : F.card = M * 2 ^ (r - 1) := by
      refine (signedLift_bound hr hF hint hEKR hr1 hB).antisymm ?_
      obtain ⟨v, hv⟩ := hM
      have hvc : v ∈ core (through B v) := mem_core.2 fun S hS => (mem_filter.1 hS).2
      have hs : IsSelector (core (through B v)) (univ.filter fun f : V → Fin 2 => f v = 0) := by
        refine ⟨fun f g h => by simp [h v hvc], fun f => ?_⟩
        simp only [mem_filter, mem_univ, true_and, opp]
        generalize f v = a; revert a; decide
      obtain ⟨h1, h2, h3⟩ := labelings_spec hr1 hB hr hv hs
      exact h3 ▸ hmax _ h1 h2
    obtain ⟨h1, h2⟩ := signedLift_equality hr hF hint hEKR hr1 hB hc
    -- exactly one of two opposite words lies in each occupied fibre
    have hor : ∀ S ∈ occ B F, ∀ f, f ∈ fib F S ∨ opp f ∈ fib F S := by
      intro S hS f
      choose e he1 he2 using fun v => exists_perm (by decide : (0 : Fin 2) ≠ 1)
        (opp_ne f v).symm
      obtain ⟨c, hcP⟩ := agree_hits (fun f hf g hg => by
        obtain ⟨v, -, -, h⟩ := fib_agree hint S S f hf g hg
        exact ⟨v, h⟩) (h2 S hS) e
      have hc2 : c = 0 ∨ c = 1 := by clear hcP; revert c; decide
      rcases hc2 with rfl | rfl
      · left; convert hcP using 1; funext v; rw [he1]
      · right; convert hcP using 1; funext v; rw [he2]
    have hle : ∀ S ∈ occ B F, ∀ T ∈ occ B F, ∀ f ∈ fib F S, f ∈ fib F T := by
      intro S _ T hT f hf
      refine (hor T hT f).resolve_right fun h => ?_
      obtain ⟨v, -, -, h'⟩ := fib_agree hint S T f hf _ h
      exact opp_ne f v h'.symm
    obtain ⟨S₀, hS₀⟩ := card_pos.1 (h1 ▸ hM0 : 0 < (occ B F).card)
    set Φ := fib F S₀ with hΦ
    have hfib : ∀ S ∈ occ B F, fib F S = Φ := fun S hS =>
      Subset.antisymm (hle S hS S₀ hS₀) (hle S₀ hS₀ S hS)
    -- the fibre depends only on the labels on the core
    have hdep : ∀ f g : V → Fin 2, (∀ v ∈ core (occ B F), f v = g v) → f ∈ Φ → g ∈ Φ := by
      intro f g hfg hf
      have key : ∀ s : Finset V, (∀ v ∈ s, v ∉ core (occ B F)) →
          (fun v => if v ∈ s then g v else f v) ∈ Φ := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using hf
        | insert a s ha ih =>
          intro hs
          have h3 := ih fun v hv => hs v (mem_insert_of_mem hv)
          have h4 := hs a (mem_insert_self _ _)
          rw [mem_core] at h4
          push Not at h4
          obtain ⟨S, hS, haS⟩ := h4
          rw [← hfib S hS, mem_fib] at h3 ⊢
          convert h3 using 1
          refine lab_eq_iff.2 fun v hv => ?_
          have hva : v ≠ a := fun h => haS (h ▸ hv)
          simp [mem_insert, hva]
      have h3 := key (core (occ B F))ᶜ fun v hv => mem_compl.1 hv
      convert h3 using 1
      funext v
      by_cases h : v ∈ core (occ B F)
      · simp [h, hfg v h]
      · simp [h]
    have hself : ∀ f, f ∈ Φ ↔ opp f ∉ Φ := by
      intro f
      constructor
      · intro hf hf'
        obtain ⟨v, -, -, h'⟩ := fib_agree hint S₀ S₀ f hf _ hf'
        exact opp_ne f v h'.symm
      · intro h; exact (hor S₀ hS₀ f).resolve_right h
    obtain ⟨v, hv⟩ : (core (occ B F)).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨f, hf⟩ := (mem_filter.1 hS₀).2
      exact (hself f).1 hf (hdep f (opp f) (by rw [h]; simp) hf)
    have hocc : occ B F = through B v := by
      refine eq_of_subset_of_card_le (fun S hS => mem_filter.2
        ⟨(mem_filter.1 hS).1, mem_core.1 hv S hS⟩) ?_
      rw [h1]; exact hEKR _ (filter_subset _ _) (meets_through _ _)
    rw [hocc] at h1 hdep hfib
    refine ⟨v, h1, Φ, ⟨fun f g h => ⟨hdep f g h, hdep g f fun w hw => (h w hw).symm⟩, hself⟩, ?_⟩
    ext A
    rw [mem_labelings]
    constructor
    · intro hA
      obtain ⟨S, hS, f, rfl⟩ := mem_signedLift.1 (hF hA)
      have h3 : f ∈ fib F S := mem_fib.2 hA
      have h4 : S ∈ through B v := hocc ▸ mem_filter.2 ⟨hS, f, h3⟩
      exact ⟨S, h4, f, hfib S h4 ▸ h3, rfl⟩
    · rintro ⟨S, hS, f, hf, rfl⟩
      rw [← hfib S hS] at hf
      exact mem_fib.1 hf
  · rintro ⟨v, hv, Φ, hΦ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := labelings_spec hr1 hB hr hv hΦ
    exact ⟨h1, h2, fun F' hF' hint' => h3 ▸ signedLift_bound hr hF' hint' hEKR hr1 hB⟩

/-- A selector on at most two coordinates fixes one label. -/
theorem selector_small {C : Finset V} (hC : C.card ≤ 2) {Φ : Finset (V → Fin 2)}
    (hΦ : IsSelector C Φ) : ∃ v ∈ C, ∃ a, ∀ f, f ∈ Φ ↔ f v = a := by
  classical
  have hdec : ∀ T : Fin 2 → Fin 2 → Bool, (∀ x y, T x y = !T (x + 1) (y + 1)) →
      (∃ a, ∀ x y, T x y = true ↔ x = a) ∨ (∃ a, ∀ x y, T x y = true ↔ y = a) := by decide
  have two : ∀ u w, (∀ x ∈ C, x = u ∨ x = w) → u ∈ C → w ∈ C →
      ∃ v ∈ C, ∃ a, ∀ f, f ∈ Φ ↔ f v = a := by
    intro u w hcov hu hw
    by_cases huw : u = w
    · subst huw
      have hone : ∀ f : V → Fin 2, f ∈ Φ ↔ (fun _ => f u) ∈ Φ := fun f =>
        hΦ.1 _ _ fun x hx => by rcases hcov x hx with rfl | rfl <;> rfl
      have h0 := hΦ.2 (fun _ => 0)
      by_cases h : (fun _ : V => (0 : Fin 2)) ∈ Φ
      · refine ⟨u, hu, 0, fun f => ?_⟩
        rw [hone]
        have h1 : (fun _ : V => (1 : Fin 2)) ∉ Φ := h0.1 h
        have : f u = 0 ∨ f u = 1 := by generalize f u = a; revert a; decide
        rcases this with h2 | h2 <;> simp [h2, h, h1]
      · refine ⟨u, hu, 1, fun f => ?_⟩
        rw [hone]
        have h1 : (fun _ : V => (1 : Fin 2)) ∈ Φ := by
          by_contra h'; exact h (h0.2 h')
        have : f u = 0 ∨ f u = 1 := by generalize f u = a; revert a; decide
        rcases this with h2 | h2 <;> simp [h2, h, h1]
    · let T : Fin 2 → Fin 2 → Bool := fun x y => decide ((fun v => if v = u then x else y) ∈ Φ)
      have hT : ∀ f, f ∈ Φ ↔ T (f u) (f w) = true := by
        intro f
        simp only [T, decide_eq_true_eq]
        refine hΦ.1 _ _ fun x hx => ?_
        rcases hcov x hx with rfl | rfl
        · simp
        · simp [Ne.symm huw]
      have hanti : ∀ x y, T x y = !T (x + 1) (y + 1) := by
        intro x y
        have h1 := hΦ.2 (fun v => if v = u then x else y)
        have h2 : opp (fun v => if v = u then x else y) =
            fun v => if v = u then x + 1 else y + 1 := by
          funext v; unfold opp; dsimp only; split_ifs <;> rfl
        rw [h2] at h1
        simp only [T, h1, decide_not]
      rcases hdec T hanti with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨u, hu, a, fun f => (hT f).trans (ha _ _)⟩
      · exact ⟨w, hw, a, fun f => (hT f).trans (ha _ _)⟩
  rcases Nat.lt_or_ge C.card 2 with h | h
  · rcases Nat.lt_or_ge C.card 1 with h0 | h1
    · exfalso
      have h2 : C = ∅ := card_eq_zero.1 (by omega)
      have h3 := hΦ.2 fun _ => 0
      have h4 := hΦ.1 (fun _ => 0) (opp fun _ => 0) (by rw [h2]; simp)
      tauto
    · obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : C.card = 1)
      exact two u u (fun x hx => by rw [hu] at hx; exact Or.inl (mem_singleton.1 hx))
        (by simp [hu]) (by simp [hu])
  · obtain ⟨u, w, -, hu⟩ := card_eq_two.1 (by omega : C.card = 2)
    exact two u w (fun x hx => by rw [hu] at hx; simpa using hx) (by simp [hu]) (by simp [hu])

include hr1 hB hr hEKR in
/-- **When the binary lift is not strict.** The binary lift has a largest intersecting family
which is not a full star exactly when some star of `B` with `M` members has a core with at least
three points. -/
theorem signedLift_two_nonstar_iff (hM : ∃ v, (through B v).card = M) :
    (∃ F : Finset (Finset (V × Fin 2)), F ⊆ signedLift B 2 ∧ Meets F ∧
      (∀ F' ⊆ signedLift B 2, Meets F' → F'.card ≤ F.card) ∧
        ∀ q, F ≠ through (signedLift B 2) q) ↔
      ∃ v, (through B v).card = M ∧ 3 ≤ (core (through B v)).card := by
  classical
  constructor
  · rintro ⟨F, h1, h2, h3, h4⟩
    obtain ⟨v, hv, Φ, hΦ, rfl⟩ := (signedLift_two_iff hr1 hB hr hEKR hM F).1 ⟨h1, h2, h3⟩
    refine ⟨v, hv, ?_⟩
    by_contra hcon
    obtain ⟨w, hw, a, ha⟩ := selector_small (by omega) hΦ
    refine h4 (w, a) (eq_of_subset_of_card_le (fun A hA => mem_filter.2 ⟨h1 hA, ?_⟩)
      (h3 _ (filter_subset _ _) (meets_through _ _)))
    obtain ⟨S, hS, f, hf, rfl⟩ := mem_labelings.1 hA
    exact mem_lab.2 ⟨mem_core.1 hw S hS, (ha f).1 hf⟩
  · rintro ⟨v, hv, hcard⟩
    obtain ⟨D, hD, hD3⟩ := exists_subset_card_eq hcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hD3
    have hx := hD (show x ∈ ({x, y, z} : Finset V) by simp)
    have hy := hD (show y ∈ ({x, y, z} : Finset V) by simp)
    have hz := hD (show z ∈ ({x, y, z} : Finset V) by simp)
    let maj : Fin 2 → Fin 2 → Fin 2 → Prop := fun a b c =>
      (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1)
    let Φ : Finset (V → Fin 2) := univ.filter fun f => maj (f x) (f y) (f z)
    have hmem : ∀ f, f ∈ Φ ↔ maj (f x) (f y) (f z) := fun f => by simp [Φ]
    have hΦ : IsSelector (core (through B v)) Φ := by
      refine ⟨fun f g h => by rw [hmem, hmem, h x hx, h y hy, h z hz], fun f => ?_⟩
      rw [hmem, hmem]
      simp only [opp, maj]
      generalize f x = a
      generalize f y = b
      generalize f z = c
      revert a b c; decide
    obtain ⟨h1, h2, h3⟩ := (signedLift_two_iff hr1 hB hr hEKR hM _).2 ⟨v, hv, Φ, hΦ, rfl⟩
    refine ⟨_, h1, h2, h3, fun q hq => ?_⟩
    obtain ⟨S, hS⟩ : (through B v).Nonempty := by
      rw [← card_pos, hv]
      obtain ⟨S, hS⟩ := hB
      refine (hEKR {S} (singleton_subset_iff.2 hS) fun A hA A' hA' => ?_).trans_lt' (by simp)
      rw [mem_singleton.1 hA, mem_singleton.1 hA', inter_self, ← card_pos, hr S hS]
      omega
    -- every selected word has the label `q.2` at `q.1`
    have hfix : ∀ f ∈ Φ, f q.1 = q.2 := by
      intro f hf
      have h4 : lab S f ∈ labelings (through B v) Φ := mem_labelings.2 ⟨S, hS, f, hf, rfl⟩
      rw [hq] at h4
      exact (mem_lab.1 (mem_filter.1 h4).2).2
    have e1 : ∀ f ∈ Φ, q.2 = 1 := by
      intro _ _
      have h4 : (fun _ : V => (1 : Fin 2)) ∈ Φ := by rw [hmem]; exact Or.inl ⟨rfl, rfl⟩
      exact (hfix _ h4).symm
    have e2 : ∀ u ∈ ({x, y, z} : Finset V), (fun w => if w = u then (0 : Fin 2) else 1) ∈ Φ := by
      intro u hu
      rw [hmem]
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨by simp [hxy.symm], by simp [hxz.symm]⟩)
      · exact Or.inr (Or.inl ⟨by simp [hxy], by simp [hyz.symm]⟩)
      · exact Or.inl ⟨by simp [hxz], by simp [hyz]⟩
    have h5 := e1 _ (e2 x (by simp))
    by_cases hqD : q.1 ∈ ({x, y, z} : Finset V)
    · have h6 := hfix _ (e2 q.1 hqD)
      rw [h5] at h6
      simp at h6
    · have h7 : (fun w => if w = q.1 then (0 : Fin 2) else 1) ∈ Φ := by
        rw [hmem]
        simp only [mem_insert, mem_singleton, not_or] at hqD
        exact Or.inl ⟨by simp [Ne.symm hqD.1], by simp [Ne.symm hqD.2.1]⟩
      have h6 := hfix _ h7
      rw [h5] at h6
      simp at h6

end Theorems

end HolroydTalbotDoublePartitions
