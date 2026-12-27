import WildSevenAverage

/-!
# Collision lower bounds on eight ordinary vertices

Use the extension sums of WildSevenAverage and the four-vertex
incidence count of WildFiveAverage. A lower bound of ten for ordinary
seven-sets first gives bounds on their eight-vertex extensions. Summing
those bounds raises ten to eleven and forces the five-set estimate.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {O S : Finset V}

/-- Split the exterior vertices by ordinary and exceptional status.
The set S itself may contain exceptions. -/
private theorem exterior_lower (nv : Fintype.card V = 16) (size : O.card = 8)
    {d q : ℕ} (sz : S.card = d) (exc : (S \ O).card = q) (a b : ℕ)
    (ord : ∀ x ∉ S, x ∈ O → a ≤ (F.collisions (insert x S)).card)
    (other : ∀ x ∉ S, x ∉ O → b ≤ (F.collisions (insert x S)).card) :
    (8 - (d - q)) * a + (8 - q) * b ≤ ∑ x ∈ Sᶜ, (F.collisions (insert x S)).card := by
  have ordinary : (Sᶜ.filter (· ∈ O)).card = 8 - (d - q) := by
    have count := card_sdiff_add_card_inter S O
    rw [show Sᶜ.filter (· ∈ O) = O \ S by ext x; simp [and_comm], card_sdiff, size]
    omega
  have exceptional : (Sᶜ.filter (· ∉ O)).card = 8 - q := by
    have count := card_filter_add_card_filter_not (s := Sᶜ) (· ∈ O)
    have inside := card_sdiff_add_card_inter S O
    have le := card_le_card (show S ∩ O ⊆ O from inter_subset_right)
    rw [ordinary, card_compl, nv] at count
    omega
  have low (x : V) (hx : x ∈ Sᶜ) :
      (if x ∈ O then a else b) ≤ (F.collisions (insert x S)).card := by
    split
    · exact ord x (mem_compl.mp hx) (by assumption)
    · exact other x (mem_compl.mp hx) (by assumption)
  have h := sum_le_sum low
  rwa [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ordinary, exceptional] at h

omit [Fintype V] in
private theorem inside_lower {k a : ℕ} (hk : 4 ≤ k)
    (low : ∀ X ⊆ S, X.card = k → a ≤ (F.collisions X).card) :
    S.card.choose k * a ≤ (S.card - 4).choose (k - 4) * (F.collisions S).card := by
  have count := sum_le_sum (s := powersetCard k S) fun X hx =>
    low X (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hx).2
  rwa [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ hk] at count

omit [Fintype V] in
private theorem mixed_eight
    (one : ∀ B : Finset V, B.card = 7 → (B \ O).card ≤ 1 → 8 ≤ (F.collisions B).card)
    (sub : S ⊆ O) (sz : S.card = 7) (wt : 10 ≤ (F.collisions S).card)
    {e : V} (he : e ∉ O) : 17 ≤ (F.collisions (insert e S)).card := by
  have out : e ∉ S := fun h => he (sub h)
  have card : (insert e S).card = 8 := by rw [card_insert_of_notMem out, sz]
  have low (B : Finset V) (hb : B ∈ powersetCard 7 (insert e S)) :
      8 ≤ (F.collisions B).card := by
    obtain ⟨inside, size⟩ := mem_powersetCard.mp hb
    apply one B size
    refine (card_le_card (sdiff_subset_sdiff_left O inside)).trans ?_
    rw [insert_sdiff_of_notMem _ he, sdiff_eq_empty_iff_subset.mpr sub]
    simp
  have strict := sum_lt_sum low
    ⟨S, mem_powersetCard.mpr ⟨subset_insert _ _, sz⟩, by omega⟩
  rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ (by decide), card] at strict
  change 8 * 8 < 4 * _ at strict
  omega

private theorem ordinary_six_count (nv : Fintype.card V = 16) (size : O.card = 8)
    (one : ∀ B : Finset V, B.card = 7 → (B \ O).card ≤ 1 → 8 ≤ (F.collisions B).card)
    (sub : S ⊆ O) (sz : S.card = 6) (a : ℕ)
    (ordinary : ∀ B ⊆ O, B.card = 7 → a ≤ (F.collisions B).card) :
    2*a + 8*8 ≤ 60 + 6*(F.collisions S).card := by
  rw [← F.extension_six_sum nv sz]
  have empty := sdiff_eq_empty_iff_subset.mpr sub
  apply F.exterior_lower nv size sz (show (S \ O).card = 0 by rw [empty]; rfl) a 8
  · intro x out inside
    exact ordinary _ (insert_subset inside sub) (by rw [card_insert_of_notMem out, sz])
  intro x out away
  apply one _ (by rw [card_insert_of_notMem out, sz])
  rw [insert_sdiff_of_notMem _ away, empty]
  simp

/-- The six-set extension sums first force four collisions. This gives
ten per ordinary seven-set and twenty on O. Each ordinary seven-set
therefore has one extension of weight at least twenty and eight of
weight at least seventeen, forcing eleven and then five respectively. -/
private theorem five_on_six (nv : Fintype.card V = 16) (size : O.card = 8)
    (one : ∀ B : Finset V, B.card = 7 → (B \ O).card ≤ 1 → 8 ≤ (F.collisions B).card) :
    ∀ S ⊆ O, S.card = 6 → 5 ≤ (F.collisions S).card := by
  have four (S : Finset V) (sub : S ⊆ O) (sz : S.card = 6) : 4 ≤ (F.collisions S).card := by
    have lower := F.ordinary_six_count nv size one sub sz 8 (fun B bo bs =>
      one B bs (by rw [sdiff_eq_empty_iff_subset.mpr bo]; simp))
    omega
  have ten (B : Finset V) (sub : B ⊆ O) (sz : B.card = 7) : 10 ≤ (F.collisions B).card := by
    have count := F.inside_lower (S := B) (k := 6) (by decide)
      (fun X hx => four X (hx.trans sub))
    rw [sz] at count
    change 7 * 4 ≤ 3 * _ at count
    omega
  have twenty : 20 ≤ (F.collisions O).card := by
    have count := F.inside_lower (by decide) ten
    rw [size] at count
    change 8 * 10 ≤ 4 * _ at count
    omega
  have eleven (B : Finset V) (sub : B ⊆ O) (sz : B.card = 7) :
      11 ≤ (F.collisions B).card := by
    have nothing : (B \ O).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr sub]; rfl
    have ord (x : V) (out : x ∉ B) (inside : x ∈ O) :
        20 ≤ (F.collisions (insert x B)).card := by
      rwa [eq_of_subset_of_card_le (insert_subset inside sub)
        (by rw [card_insert_of_notMem out, sz, size])]
    have count := F.exterior_lower nv size sz nothing 20 17 ord
      (fun _ _ he => F.mixed_eight one sub sz (ten B sub sz) he)
    rw [F.extension_seven_sum nv sz] at count
    omega
  intro S sub sz
  have bound := F.ordinary_six_count nv size one sub sz 11 eleven
  omega

/-- Under the two seven-set bounds, every ordinary five-set has weight
at least two and every extension by an exception has weight at least
three. Counting the five-sets then gives weight at least 28 on O. -/
theorem nine_average (nv : Fintype.card V = 16) (size : O.card = 8)
    (one : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 1 → 8 ≤ (F.collisions S).card)
    (two : ∀ S : Finset V, S.card = 7 → (S \ O).card = 2 → 7 ≤ (F.collisions S).card) :
    (∀ S ⊆ O, S.card = 5 → 2 ≤ (F.collisions S).card) ∧
    (∀ S ⊆ O, S.card = 5 → ∀ e ∉ O, 3 ≤ (F.collisions (insert e S)).card) ∧
    28 ≤ (F.collisions O).card := by
  have mixed (S : Finset V) (sub : S ⊆ O) (sz : S.card = 5) (e : V) (he : e ∉ O) :
      3 ≤ (F.collisions (insert e S)).card := by
    have out : e ∉ S := fun h => he (sub h)
    have card : (insert e S).card = 6 := by rw [card_insert_of_notMem out, sz]
    have exc : insert e S \ O = {e} := by
      rw [insert_sdiff_of_notMem _ he, sdiff_eq_empty_iff_subset.mpr sub]; rfl
    have neq : (insert e S \ O).card = 1 := by rw [exc, card_singleton]
    have ord (x : V) (hx : x ∉ insert e S) (ho : x ∈ O) :
        8 ≤ (F.collisions (insert x (insert e S))).card := by
      apply one _ (by rw [card_insert_of_notMem hx, card])
      rw [insert_sdiff_of_mem _ ho, neq]
    have ext (x : V) (hx : x ∉ insert e S) (ho : x ∉ O) :
        7 ≤ (F.collisions (insert x (insert e S))).card := by
      apply two _ (by rw [card_insert_of_notMem hx, card])
      have avoid : x ∉ insert e S \ O := fun h => hx (mem_sdiff.mp h).1
      rw [insert_sdiff_of_notMem _ ho, card_insert_of_notMem avoid, neq]
    have count := F.exterior_lower nv size card neq 8 7 ord ext
    rw [F.extension_six_sum nv card] at count
    omega
  have five (S : Finset V) (sub : S ⊆ O) (sz : S.card = 5) :
      2 ≤ (F.collisions S).card := by
    have exc : (S \ O).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr sub]; rfl
    have ord (x : V) (hx : x ∉ S) (ho : x ∈ O) :
        5 ≤ (F.collisions (insert x S)).card :=
      F.five_on_six nv size one _ (insert_subset ho sub) (by rw [card_insert_of_notMem hx, sz])
    have count := F.exterior_lower nv size sz exc 5 3 ord (fun e _ => mixed S sub sz e)
    have total := F.extension_sum (T := S) (by omega)
    rw [card_compl, nv, sz] at total
    omega
  refine ⟨five, mixed, ?_⟩
  have count := F.inside_lower (by decide) five
  rw [size] at count
  change 56 * 2 ≤ 4 * _ at count
  omega

end WildFour.Factorization
