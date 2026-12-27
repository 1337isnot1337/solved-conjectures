import WildTenDefs
import WildNineOneSeven

/-!
# The two-exception test at weight seven

A six-set with one exceptional vertex and weight two has no excess
in its extension sum. Every exceptional extension has weight seven.
The exceptional extension of smallest remaining weight
then gives one of three cases.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {O X : Finset V}

/-- The two ordinary extensions have lower bound eight and the other
eight have lower bound seven. The remaining budget comes from the
six-set extension identity. -/
private theorem ten_mixed_credit (nv : Fintype.card V = 16) (base : F.TenBounds O)
    {T : Finset V} (size : T.card = 6) (exc : (T \ O).card = 1) :
    (∀ x ∈ Tᶜ, (if x ∈ O then 8 else 7) ≤ (F.collisions (insert x T)).card) ∧
    (∑ x ∈ Tᶜ, ((F.collisions (insert x T)).card - if x ∈ O then 8 else 7)) =
      6 * ((F.collisions T).card - 2) := by
  let f (x : V) := if x ∈ O then 8 else 7
  have lb : ∀ x ∈ Tᶜ, f x ≤ (F.collisions (insert x T)).card := by
    intro x hx
    have sz : (insert x T).card = 7 := by rw [card_insert_of_notMem (mem_compl.mp hx), size]
    by_cases h : x ∈ O
    · rw [show f x = 8 by simp [f, h]]
      exact base.one _ sz (by rw [insert_sdiff_of_mem _ h, exc])
    rw [show f x = 7 by simp [f, h]]
    apply base.two _ sz
    rw [insert_sdiff_of_notMem _ h]
    have := card_insert_le x (T \ O)
    omega
  have count : (Tᶜ.filter fun x => x ∈ O).card = 2 := by
    have eq : (Tᶜ.filter fun x => x ∈ O) = O \ T := by ext; simp [and_comm]
    have h := card_sdiff_add_card_inter T O
    have g := card_sdiff_add_card_inter O T
    rw [inter_comm] at h
    rw [eq]
    have := base.size
    omega
  refine ⟨lb, ?_⟩
  have sum : ∑ x ∈ Tᶜ, f x = 72 := by
    have eq (x : V) : f x = 7 + (if x ∈ O then 1 else 0) := by unfold f; split <;> decide
    simp_rw [eq]
    rw [sum_add_distrib, sum_const, sum_boole, count, card_compl, nv, size]
    decide
  rw [sum_tsub_distrib _ lb, F.extension_six_sum nv size, sum]
  omega

/-- With one exceptional vertex and just two collisions, all ten
extensions attain their respective lower bounds. -/
theorem ten_mixed_tight (nv : Fintype.card V = 16) (base : F.TenBounds O)
    {T : Finset V} (size : T.card = 6) (exc : (T \ O).card = 1)
    (low : (F.collisions T).card = 2) {y : V} (hy : y ∉ T) :
    (F.collisions (insert y T)).card = if y ∈ O then 8 else 7 := by
  obtain ⟨lb, sum⟩ := F.ten_mixed_credit nv base size exc
  rw [low] at sum
  have eq := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp sum y (mem_compl.mpr hy)
  exact le_antisymm (Nat.sub_eq_zero_iff_le.mp eq) (lb y (mem_compl.mpr hy))

theorem ten_five_sum (nv : Fintype.card V = 16) (sz : X.card = 5) :
    ∑ x ∈ Xᶜ, (F.collisions (insert x X)).card = 30 + 7 * (F.collisions X).card := by
  have sum := F.extension_sum (T := X) (by omega)
  rw [card_compl, nv, sz] at sum
  omega

/-- The unique ordinary extension contributes the weight of O. Each
of the other nine extensions contributes at least eight. -/
theorem ten_pure_six (nv : Fintype.card V = 16) (base : F.TenBounds O)
    {T : Finset V} (sub : T ⊆ O) (sz : T.card = 6) :
    (F.collisions O).card + 12 ≤ 6 * (F.collisions T).card ∧ 4 ≤ (F.collisions T).card := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (O \ T).card = 1 by
    rw [card_sdiff_of_subset sub, base.size, sz])
  obtain ⟨ao, at'⟩ := mem_sdiff.mp (show a ∈ O \ T by simp [ha])
  have eq : insert a T = O :=
    eq_of_subset_of_card_le (insert_subset ao sub)
      (by rw [card_insert_of_notMem at', base.size, sz])
  have ac := mem_compl.mpr at'
  have lb : ∀ x ∈ Tᶜ.erase a, 8 ≤ (F.collisions (insert x T)).card := by
    intro x hx
    have xt := mem_compl.mp (mem_erase.mp hx).2
    apply base.one _ (by rw [card_insert_of_notMem xt, sz])
    by_cases xo : x ∈ O
    · simp [insert_sdiff_of_mem _ xo, sdiff_eq_empty_iff_subset.mpr sub]
    simp [insert_sdiff_of_notMem _ xo, sdiff_eq_empty_iff_subset.mpr sub]
  have he := sum_le_sum lb
  rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem ac, card_compl, nv, sz] at he
  have sum := sum_erase_add Tᶜ (fun x => (F.collisions (insert x T)).card) ac
  rw [F.extension_six_sum nv sz, eq] at sum
  have d := base.one O base.size (by simp)
  omega

/-- A rainbow six-set contains four winning vertices. Thus a six-set
with at most three exceptional vertices must contain a collision. -/
private theorem three_exception_six (nc : Fintype.card C = 15)
    (rainbow : F.RainbowFour F.Winning) (base : F.TenBounds O)
    (S : Finset V) (sz : S.card = 6) (few : (S \ O).card ≤ 3) :
    1 ≤ (F.collisions S).card := by
  by_contra none
  have bound (c : C) (_ : c ∈ univ) :
      (F.ends S c).card + (if (F.ends S c).card = 0 then 1 else 0) ≤
        2 + (F.ends S c).card * ((F.ends S c).card - 2) := by
    by_cases big : 2 < (F.ends S c).card
    · have := Nat.le_mul_of_pos_right (F.ends S c).card
        (show 0 < (F.ends S c).card - 2 by omega)
      split <;> omega
    split <;> omega
  have sum := sum_le_sum bound
  rw [sum_add_distrib, sum_add_distrib, F.mass, sz, ← card_filter, sum_const,
    Nat.nsmul_eq_mul, card_univ, nc, ← F.collision_mass] at sum
  obtain ⟨D, sub, four, win⟩ := rainbow S sz (by unfold missing; omega)
  have ext : D ⊆ S \ O := fun y hy =>
    mem_sdiff.mpr ⟨sub hy, fun yo => base.losing y yo (win y hy)⟩
  have := card_le_card ext
  omega

omit [Fintype V] in
private theorem ten_erase_bound {S : Finset V} {a b : ℕ}
    (min : ∀ x ∈ S, (if x ∈ O then a else b) ≤ (F.collisions (S.erase x)).card) :
    (S.card - (S \ O).card) * a + (S \ O).card * b ≤ (S.card - 4) * (F.collisions S).card := by
  have h := sum_le_sum min
  have eq : S.card - (S \ O).card = (S ∩ O).card := by
    have := card_sdiff_add_card_inter S O
    omega
  rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, F.erase_weight_sum] at h
  rwa [eq]

/-- Minimum seven-, eight- and nine-set weights by exceptional count.
The eight- and nine-set rows are obtained by summing the previous row
over the deletions, then rounding upwards. -/
def tenFloor (n e : ℕ) : ℕ :=
  if n = 7 then (if e ≤ 1 then 8 else if e = 2 then 7 else 6)
  else if n = 8 then (if e ≤ 1 then 16 else if e = 2 then 15 else if e = 3 then 13 else 12)
  else (if e ≤ 1 then 29 else if e = 2 then 28 else if e = 3 then 25 else if e = 4 then 23 else 22)

omit [Fintype V] in
private theorem ten_next_floor {n : ℕ} (step : n = 7 ∨ n = 8)
    (row : ∀ S : Finset V, S.card = n → tenFloor n (S \ O).card ≤ (F.collisions S).card)
    (S : Finset V) (sz : S.card = n + 1) :
    tenFloor (n + 1) (S \ O).card ≤ (F.collisions S).card := by
  have h := F.ten_erase_bound (O := O) (S := S)
    (a := tenFloor n (S \ O).card) (b := tenFloor n ((S \ O).card - 1)) (by
      intro x hx
      have b := row (S.erase x) (by rw [card_erase_of_mem hx, sz]; omega)
      rw [erase_sdiff_comm] at b
      split
      · next xo =>
        rwa [erase_eq_of_notMem (show x ∉ S \ O by simp [xo])] at b
      · next xo =>
        rwa [card_erase_of_mem (mem_sdiff.mpr ⟨hx, xo⟩)] at b)
  rw [sz] at h
  have rounded : ∀ e : Fin 10,
      (n + 1 - 4) * (tenFloor (n + 1) e.val - 1) <
        (n + 1 - e.val) * tenFloor n e.val + e.val * tenFloor n (e.val - 1) := by
    rcases step with rfl | rfl <;> decide
  have small : (S \ O).card < 10 := by
    have := card_le_card (sdiff_subset (s := S) (t := O))
    omega
  have h' : (n + 1 - 4) * (tenFloor (n + 1) (S \ O).card - 1) <
      (n + 1 - 4) * (F.collisions S).card := lt_of_lt_of_le (rounded ⟨_, small⟩) h
  rcases step with rfl | rfl <;> omega

private theorem ten_floors (nc : Fintype.card C = 15) (base : F.TenBounds O)
    (S : Finset V) (lo : 7 ≤ S.card) (hi : S.card ≤ 9) :
    tenFloor S.card (S \ O).card ≤ (F.collisions S).card := by
  have seven : ∀ T : Finset V, T.card = 7 → tenFloor 7 (T \ O).card ≤ (F.collisions T).card := by
    intro T sz
    simp only [tenFloor, ↓reduceIte]
    split_ifs
    · exact base.one _ sz (by omega)
    · exact base.two _ sz (by omega)
    exact F.seven_minimum nc sz
  have eight := F.ten_next_floor (.inl rfl) seven
  rcases show S.card = 7 ∨ S.card = 8 ∨ S.card = 9 by omega with h | h | h
  · rw [h]; exact seven S h
  · rw [h]; exact eight S h
  rw [h]
  exact F.ten_next_floor (.inr rfl) eight S h

/-- The seven single deletions have weight at least four each. -/
theorem ten_start (nv : Fintype.card V = 16) (base : F.TenBounds O) :
    10 ≤ (F.collisions O).card := by
  have lb (x : V) (hx : x ∈ O) :=
    (F.ten_pure_six nv base (erase_subset x O) (by rw [card_erase_of_mem hx, base.size])).2
  have h := sum_le_sum lb
  rw [sum_const, Nat.nsmul_eq_mul, F.erase_weight_sum, base.size] at h
  omega

/-- The base has two ordinary and seven exceptional exterior vertices.
If the five-set has weight zero, both chosen six-sets have weight two. -/
private theorem ten_roles (nv : Fintype.card V = 16) (base : F.TenBounds O)
    (sub : X ⊆ O) (sz : X.card = 5) {u v : V} (hu : u ∉ O) (hv : v ∉ O) (ne : u ≠ v)
    (least : ∀ g ∉ O, g ≠ u →
      (F.collisions (insert v X)).card ≤ (F.collisions (insert g X)).card) :
    let B := insert u (insert v X)
    B.card = 7 ∧ (Bᶜ ∩ O).card = 2 ∧ (Bᶜ \ O).card = 7 ∧
      8 * (F.collisions (insert v X)).card ≤ 22 + 7 * (F.collisions X).card := by
  let B := insert u (insert v X)
  have ux : u ∉ X := fun h => hu (sub h)
  have vx : v ∉ X := fun h => hv (sub h)
  have size : B.card = 7 := by
    unfold B
    rw [card_insert_of_notMem (by simp [ne, ux]), card_insert_of_notMem vx, sz]
  have eq : B ∩ O = X := by
    ext y
    simp only [B, mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | rfl | h, yo⟩
      · exact (hu yo).elim
      · exact (hv yo).elim
      exact h
    exact fun h => ⟨.inr (.inr h), sub h⟩
  obtain ⟨ao, ae⟩ := one_seven_roles nv base.size 5 (S := B) (by rw [eq, sz])
  rw [size] at ae
  refine ⟨size, ao, ae, ?_⟩
  let d (x : V) := (F.collisions (insert x X)).card
  have lb (g : V) (hg : g ∈ Bᶜ) : (if g ∈ O then 4 else d v) ≤ d g := by
    have out := mem_compl.mp hg
    simp only [B, mem_insert, not_or] at out
    split
    · next go =>
      exact (F.ten_pure_six nv base (insert_subset go sub)
        (by rw [card_insert_of_notMem out.2.2, sz])).2
    · next go => exact least g go out.1
  have h := sum_le_sum lb
  rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, ao, ae] at h
  have total : ∑ x ∈ Xᶜ, d x = 30 + 7 * (F.collisions X).card := F.ten_five_sum nv sz
  have comp : Xᶜ = insert u (insert v Bᶜ) := by
    ext x
    simp only [B, mem_compl, mem_insert, not_or]
    by_cases h : x = u
    · subst x; simp [ux]
    by_cases k : x = v
    · subst x; simp [vx]
    simp [h, k]
  rw [comp, sum_insert (by simp [ne, B]), sum_insert (by simp [B])] at total
  change 8 * d v ≤ 22 + 7 * (F.collisions X).card
  omega

/-- The three stages, indexed by the common five-set weight
and the two six-set weights in increasing order. -/
def TenTwoSevenStage (a b c : ℕ) : Prop :=
  (a = 0 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ 2 ≤ c ∧ c ≤ 3)

/-- Numerical constraints shared by all two-exception tests. -/
structure TenTwoSevenBounds (O X : Finset V) : Prop extends F.TenBounds O where
  three : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 3 → 1 ≤ (F.collisions S).card
  floors : ∀ S : Finset V, 7 ≤ S.card → S.card ≤ 9 →
    tenFloor S.card (S \ O).card ≤ (F.collisions S).card
  pure : ∀ T ⊆ O, T.card = 6 →
    4 ≤ (F.collisions T).card ∧
    (F.collisions O).card + 12 ≤ 6 * (F.collisions T).card
  total : 10 ≤ (F.collisions O).card
  five : ∑ x ∈ Xᶜ, (F.collisions (insert x X)).card = 30 + 7 * (F.collisions X).card
  credit : ∀ T : Finset V, T.card = 6 → (T \ O).card = 1 →
    (∑ x ∈ Tᶜ, ((F.collisions (insert x T)).card - if x ∈ O then 8 else 7)) =
      6 * ((F.collisions T).card - 2)

variable [DecidableEq C]

/-- External finite exclusion. The two chosen exceptional vertices
produce the two smallest six-set weights for X, the first being two. -/
def TenTwoSevenTest : Prop :=
  Fintype.card V = 16 → Fintype.card C = 15 →
  ∀ O : Finset V, ∀ X ⊆ O, X.card = 5 → F.TenTwoSevenBounds O X →
    ∀ e ∉ O, ∀ f ∉ O, e ≠ f →
    TenTwoSevenStage (F.collisions X).card (F.collisions (insert e X)).card
      (F.collisions (insert f X)).card →
    (∀ g ∉ O, g ≠ e → (F.collisions (insert f X)).card ≤ (F.collisions (insert g X)).card) →
    let B := insert e (insert f X)
    B.card = 7 → (F.collisions B).card = 7 → (Bᶜ ∩ O).card = 2 → (Bᶜ \ O).card = 7 →
    F.OneSevenCover B → F.NineCapacity B → False

private theorem low_extensions (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rainbow : F.RainbowFour F.Winning) (test : F.TenTwoSevenTest)
    (base : F.TenBounds O) (X : Finset V) (sub : X ⊆ O) (sz : X.card = 5)
    (small : (F.collisions X).card ≤ 1)
    (e : V) (he : e ∉ O) : 3 ≤ (F.collisions (insert e X)).card := by
  let q (x : V) := (F.collisions (insert x X)).card
  have out (x : V) (hx : x ∉ O) : x ∉ X := fun h => hx (sub h)
  have six (x : V) (hx : x ∉ O) : (insert x X).card = 6 := by
    rw [card_insert_of_notMem (out x hx), sz]
  have exc (x : V) (hx : x ∉ O) : (insert x X \ O).card = 1 := by
    simp [insert_sdiff_of_notMem _ hx, sdiff_eq_empty_iff_subset.mpr sub]
  have lb (x : V) (hx : x ∉ O) : 2 ≤ q x :=
    (base.six _ (six x hx) (by rw [exc x hx]; decide)).2
  by_contra poor
  have qe : q e = 2 := le_antisymm (Nat.le_of_lt_succ (not_le.mp poor)) (lb e he)
  have live : 0 < (Oᶜ.erase e).card := by
    rw [card_erase_of_mem (mem_compl.mpr he), card_compl, nv, base.size]
    decide
  obtain ⟨f, hf, best⟩ := exists_min_image (Oᶜ.erase e) q (card_pos.mp live)
  obtain ⟨ne, ho⟩ := mem_erase.mp hf
  have away := mem_compl.mp ho
  have least (g : V) (hg : g ∉ O) (gn : g ≠ e) : q f ≤ q g :=
    best _ (mem_erase.mpr ⟨gn, mem_compl.mpr hg⟩)
  obtain ⟨size, ao, ae, cap⟩ := F.ten_roles nv base sub sz he away ne.symm least
  have wt := F.ten_mixed_tight nv base (six e he) (exc e he) qe
    (show f ∉ insert e X by simp [ne, out f away])
  rw [ite_eq_right away, insert_comm] at wt
  have bounds : F.TenTwoSevenBounds O X :=
    ⟨base, F.three_exception_six nc rainbow base, F.ten_floors nc base,
      fun _ h k => (F.ten_pure_six nv base h k).symm, F.ten_start nv base,
      F.ten_five_sum nv sz, fun _ h k => (F.ten_mixed_credit nv base h k).2⟩
  refine test nv nc O X sub sz bounds e he f away ne.symm ?_ least size wt ao ae
    (F.one_seven_cover nv size wt) (F.nine_capacity nv size)
  change TenTwoSevenStage (F.collisions X).card (q e) (q f)
  change 8 * q f ≤ 22 + 7 * (F.collisions X).card at cap
  have := lb f away
  unfold TenTwoSevenStage
  omega

/-- Mixed six-sets extending a weight-one five-set have weight at least
three, and there is no ordinary five-set of weight zero. -/
theorem ten_average (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rainbow : F.RainbowFour F.Winning) (test : F.TenTwoSevenTest)
    (base : F.TenBounds O) : F.TenStrong O := by
  have low := F.low_extensions nv nc rainbow test base
  refine ⟨base, ?_, fun X sub sz one => low X sub sz one.le⟩
  intro X sub sz
  by_contra! small
  have lb (x : V) (hx : x ∈ Xᶜ) : 3 ≤ (F.collisions (insert x X)).card := by
    by_cases h : x ∈ O
    · have := F.ten_pure_six nv base (insert_subset h sub)
        (by rw [card_insert_of_notMem (mem_compl.mp hx), sz])
      omega
    exact low X sub sz (by omega) x h
  have h := sum_le_sum lb
  rw [sum_const, Nat.nsmul_eq_mul, card_compl, nv, sz, F.ten_five_sum nv sz] at h
  omega

end WildFour.Factorization
