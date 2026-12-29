import WildThreeDefs

/-!
# Closed sides and the residual matching

Each retained pair, or singleton paired to the root, is one member of
the residual matching. Taking unions bijects its powerset with the
closed sets that use only the available points.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

def threeAtom (z : V) (c : C) (x : V) : Finset V := {x, F.oddMate z c x}

def residual (z : V) (c : C) (U : Finset V) : Finset (Finset V) :=
  (U.filter (fun x => F.oddMate z c x ∈ U)).image (F.threeAtom z c)

noncomputable def threeSides (z : V) (c : C) (U : Finset V) : Finset (Finset V) := by
  classical
  exact U.powerset.filter (F.ThreeClosed z c)

variable {z : V} {c : C} {U S : Finset V} {x : V} {K : Finset (Finset V)}

@[simp] theorem mem_threeSides : S ∈ F.threeSides z c U ↔ S ⊆ U ∧ F.ThreeClosed z c S := by
  classical
  simp [threeSides]

theorem threeAtom_self (z : V) (c : C) (x : V) : x ∈ F.threeAtom z c x :=
  mem_insert_self _ _

theorem residual_of_mem (hx : x ∈ U) (hy : F.oddMate z c x ∈ U) :
    F.threeAtom z c x ∈ F.residual z c U :=
  mem_image_of_mem _ (mem_filter.mpr ⟨hx, hy⟩)

theorem residual_subset (hS : S ∈ F.residual z c U) : S ⊆ U := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact insert_subset a (singleton_subset_iff.mpr b)

theorem residual_eq_atom (hz : z ∉ U) (hS : S ∈ F.residual z c U) (hx : x ∈ S) :
    F.threeAtom z c x = S := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hS
  have ne : y ≠ z := fun h => hz (h ▸ (mem_filter.mp hy).1)
  rcases mem_insert.mp hx with h | h
  · rw [h]
  rw [mem_singleton.mp h]
  have inv : F.oddMate z c (F.oddMate z c y) = y := by
    by_cases he : F.mate c y = z
    · simp [oddMate, he]
    simp [oddMate, he, F.invol, ne]
  unfold threeAtom
  rw [inv, pair_comm]

theorem residual_disjoint (hz : z ∉ U) (sub : K ⊆ F.residual z c U) :
    (K : Set (Finset V)).PairwiseDisjoint id := by
  intro P hP Q hQ neq
  exact disjoint_left.mpr fun _ p q => neq
    ((F.residual_eq_atom hz (sub hP) p).symm.trans (F.residual_eq_atom hz (sub hQ) q))

theorem threeSides_image (hz : z ∉ U) (c : C) :
    F.threeSides z c U = (F.residual z c U).powerset.image (fun K => K.biUnion id) := by
  ext S
  rw [mem_threeSides, mem_image]
  constructor
  · rintro ⟨sub,cl⟩
    refine ⟨S.image (F.threeAtom z c), mem_powerset.mpr ?_, ?_⟩
    · intro P hP
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
      exact F.residual_of_mem (sub hx) (sub (cl _ hx))
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨P,hP,mem⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hP
      rcases mem_insert.mp mem with h | h
      · exact h.symm ▸ hy
      exact (mem_singleton.mp h).symm ▸ cl _ hy
    intro hx
    exact ⟨_, mem_image_of_mem _ hx, F.threeAtom_self z c x⟩
  rintro ⟨K,hK,rfl⟩
  have sub := mem_powerset.mp hK
  refine ⟨biUnion_subset_iff_forall_subset.mpr (fun _ h => F.residual_subset (sub h)), ?_⟩
  intro x hx
  obtain ⟨P,hP,mem⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨P,hP,?_⟩
  change F.oddMate z c x ∈ P
  rw [← F.residual_eq_atom hz (sub hP) mem]
  exact mem_insert_of_mem (mem_singleton_self _)

/-- The union determines which pairs or singletons were taken. -/
theorem residual_union_inj (hz : z ∉ U) (c : C) :
    Set.InjOn (fun K : Finset (Finset V) => K.biUnion id)
      ↑(F.residual z c U).powerset := by
  have recover (T : Finset (Finset V)) (hT : T ∈ (F.residual z c U).powerset) :
      (T.biUnion id).image (F.threeAtom z c) = T := by
    have sub := mem_powerset.mp hT
    ext P
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨Q,hQ,hx⟩ := mem_biUnion.mp hx
      rwa [F.residual_eq_atom hz (sub hQ) hx]
    intro hP
    obtain ⟨x,_,eq⟩ := mem_image.mp (sub hP)
    exact ⟨x,mem_biUnion.mpr ⟨P,hP,eq ▸ F.threeAtom_self z c x⟩,eq⟩
  intro T hT W hW eq
  exact (recover T hT).symm.trans
    ((congrArg (Finset.image (F.threeAtom z c)) eq).trans (recover W hW))

def threeSizes (A B D S : Finset V) : ℕ × ℕ × ℕ :=
  ((S ∩ A).card, (S ∩ B).card, (S ∩ D).card)

theorem threeSizes_sum (A B D : Finset V) (h : (K : Set (Finset V)).PairwiseDisjoint id) :
    threeSizes A B D (K.biUnion id) = ∑ P ∈ K, threeSizes A B D P := by
  have count (T : Finset V) : (K.biUnion id ∩ T).card = ∑ P ∈ K, (P ∩ T).card := by
    rw [biUnion_inter, card_biUnion]
    · rfl
    intro P hP Q hQ neq
    exact (h hP hQ neq).mono inter_subset_left inter_subset_left
  unfold threeSizes
  rw [count A, count B, count D]
  clear h count
  induction K using Finset.induction_on with
  | empty => rfl
  | @insert P K hp ih =>
    simp only [sum_insert hp, ← ih]
    rfl

end WildFour.Factorization

/-!
## Recovering the multiset of team counts from endpoint counts

Assign any weight to each triple of team counts. A pair gives its
weight to each endpoint. A singleton gives twice its weight to its
only endpoint, so the total is twice the sum over the residual atoms.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

private def endpoint (z : V) (c : C) (A B D : Finset V) (g : ℕ × ℕ × ℕ → ℕ) (x : V) : ℕ :=
  (if F.mate c x = z then 2 else 1) * g (threeSizes A B D (F.threeAtom z c x))

variable {z : V} {A B D U : Finset V} {c : C}

private theorem endpoint_total (hz : z ∉ U) (c : C) (A B D : Finset V)
    (g : ℕ × ℕ × ℕ → ℕ) :
    (∑ x ∈ U, if F.oddMate z c x ∈ U then F.endpoint z c A B D g x else 0) =
    2 * ∑ P ∈ F.residual z c U, g (threeSizes A B D P) := by
  have sets : U.filter (fun x => F.oddMate z c x ∈ U) = (F.residual z c U).biUnion id := by
    ext x
    rw [mem_filter, mem_biUnion]
    constructor
    · exact fun h => ⟨_,F.residual_of_mem h.1 h.2,F.threeAtom_self z c x⟩
    rintro ⟨P,hP,hx⟩
    refine ⟨F.residual_subset hP hx,F.residual_subset hP ?_⟩
    rw [← F.residual_eq_atom hz hP hx]
    exact mem_insert_of_mem (mem_singleton_self _)
  have disj := F.residual_disjoint (c := c) hz (Subset.refl _)
  rw [← sum_filter, sets, sum_biUnion disj, mul_sum]
  apply sum_congr rfl
  intro P hP
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
  have xz : x ≠ z := fun e => hz (e ▸ (mem_filter.mp hx).1)
  by_cases mx : F.mate c x = z
  · simp [endpoint, threeAtom, oddMate, mx]
  have pair : F.threeAtom z c x = {x, F.mate c x} := by simp [threeAtom, oddMate, mx]
  have rev : F.threeAtom z c (F.mate c x) = {x, F.mate c x} := by
    simp only [threeAtom, oddMate, F.invol, ite_eq_right xz, pair_comm]
  rw [id, pair, sum_pair (F.ne c x).symm]
  simp only [endpoint, pair, rev, ite_eq_right mx, F.invol, ite_eq_right xz, one_mul, two_mul]

private def pointCounts (A B D : Finset V) (x : V) : ℕ × ℕ × ℕ :=
  (if x ∈ A then 1 else 0, if x ∈ B then 1 else 0, if x ∈ D then 1 else 0)

private theorem sizes_one (A B D : Finset V) (x : V) :
    threeSizes A B D {x} = pointCounts A B D x := by
  have count (T : Finset V) : (({x} : Finset V) ∩ T).card = if x ∈ T then 1 else 0 := by
    rw [← filter_mem_eq_inter,card_filter,sum_singleton]
  exact Prod.ext (count A) (Prod.ext (count B) (count D))

private theorem sizes_two (A B D : Finset V) {x y : V} (ne : x ≠ y) :
    threeSizes A B D {x,y} = pointCounts A B D x + pointCounts A B D y := by
  have count (T : Finset V) : (({x,y} : Finset V) ∩ T).card =
      (if x ∈ T then 1 else 0) + (if y ∈ T then 1 else 0) := by
    rw [← filter_mem_eq_inter,card_filter,sum_pair ne]
  exact Prod.ext (count A) (Prod.ext (count B) (count D))

/-- Sum the contributions of one of the three residual teams. -/
private theorem endpoint_team (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (c : C) (g : ℕ × ℕ × ℕ → ℕ) {X : Finset V}
    (sub : X ⊆ A ∪ B ∪ D) (u : ℕ × ℕ × ℕ)
    (known : ∀ x ∈ X, pointCounts A B D x = u) :
    (∑ x ∈ X, if F.oddMate z c x ∈ A ∪ B ∪ D then F.endpoint z c A B D g x else 0) =
      (F.between X A c).card * g (u + (1,0,0)) +
      (F.between X B c).card * g (u + (0,1,0)) +
      (F.between X D c).card * g (u + (0,0,1)) +
      (if F.mate c z ∈ X then 1 else 0) * (2 * g u) := by
  have cross (Y : Finset V) (k : ℕ) : (F.between X Y c).card * k =
      ∑ x ∈ X, if F.mate c x ∈ Y then k else 0 := by
    rw [← sum_filter]
    exact (sum_const_nat (fun _ _ => rfl)).symm
  have root : (if F.mate c z ∈ X then 1 else 0) * (2 * g u) =
      ∑ x ∈ X, if F.mate c z = x then 2 * g u else 0 := by
    rw [sum_ite_eq]
    split <;> simp
  rw [cross, cross, cross, root, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have mx : F.mate c z = x ↔ F.mate c x = z := by
    constructor <;> intro eq <;> rw [← eq, F.invol]
  by_cases e : F.mate c x = z
  · simp only [mem_union, not_or] at hz
    rw [ite_eq_left (mx.mpr e)]
    have hit := sub hx
    simp only [oddMate, e, ite_true, ite_eq_left hit, endpoint, threeAtom,
      pair_eq_singleton, sizes_one, known x hx, ite_eq_right hz.1.1,
      ite_eq_right hz.1.2, ite_eq_right hz.2, zero_add]
  rw [ite_eq_right (mt mx.mp e)]
  simp only [oddMate, endpoint, threeAtom, ite_eq_right e, one_mul,
    sizes_two _ _ _ (F.ne c x).symm, known x hx, mem_union, add_zero]
  by_cases ma : F.mate c x ∈ A
  · simp [pointCounts, ma, disjoint_left.mp ab ma, disjoint_left.mp ad ma]
  by_cases mb : F.mate c x ∈ B
  · simp [pointCounts, ma, mb, disjoint_left.mp bd mb]
  by_cases md : F.mate c x ∈ D <;> simp [pointCounts, ma, mb, md]

private theorem between_rev_card (X Y : Finset V) (c : C) :
    (F.between X Y c).card = (F.between Y X c).card := by
  have step (P Q : Finset V) (x : V) (h : x ∈ F.between P Q c) :
      F.mate c x ∈ F.between Q P c := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨b, by rwa [F.invol]⟩
  exact card_bij' (fun x _ => F.mate c x) (fun x _ => F.mate c x)
    (step X Y) (step Y X) (fun _ _ => F.invol c _) (fun _ _ => F.invol c _)

theorem residual_weight {L : ThreeProfile} (ab : Disjoint A B) (ad : Disjoint A D)
    (bd : Disjoint B D) (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L)
    (g : ℕ × ℕ × ℕ → ℕ) :
    (∑ P ∈ F.residual z c (A ∪ B ∪ D), g (threeSizes A B D P)) =
      L.aa * g (2,0,0) + L.bb * g (0,2,0) + L.dd * g (0,0,2) +
      L.ab * g (1,1,0) + L.ad * g (1,0,1) + L.bd * g (0,1,1) +
      L.a * g (1,0,0) + L.b * g (0,1,0) + L.d * g (0,0,1) := by
  have a : ∀ x ∈ A, pointCounts A B D x = (1,0,0) := by
    intro x hx
    simp [pointCounts, hx, disjoint_left.mp ab hx, disjoint_left.mp ad hx]
  have b : ∀ x ∈ B, pointCounts A B D x = (0,1,0) := by
    intro x hx
    simp [pointCounts, hx, disjoint_left.mp ab.symm hx, disjoint_left.mp bd hx]
  have d : ∀ x ∈ D, pointCounts A B D x = (0,0,1) := by
    intro x hx
    simp [pointCounts, hx, disjoint_left.mp ad.symm hx, disjoint_left.mp bd.symm hx]
  have aa : (F.between A A c).card = 2 * L.aa := h.aa
  have bb : (F.between B B c).card = 2 * L.bb := h.bb
  have dd : (F.between D D c).card = 2 * L.dd := h.dd
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← F.endpoint_total hz, sum_union (disjoint_union_left.mpr ⟨ad,bd⟩), sum_union ab]
  rw [F.endpoint_team ab ad bd hz c g (subset_union_left.trans subset_union_left) _ a,
    F.endpoint_team ab ad bd hz c g (subset_union_right.trans subset_union_left) _ b,
    F.endpoint_team ab ad bd hz c g subset_union_right _ d]
  rw [F.between_rev_card B A, F.between_rev_card D A, F.between_rev_card D B,
    aa, bb, dd, h.ab, h.ad, h.bd, h.a, h.b, h.d]
  ring!

end WildFour.Factorization

/-! ## The coefficient of a list of team counts

Multisets keep equal vectors from different pairs distinct. Their powerset
therefore counts choices with the multiplicity required by the product
of one binomial factor for each pair or singleton.
-/

namespace WildFour.Factorization
open Finset

namespace ThreeProfile

private theorem powerset_map {X Y : Type*} (f : X → Y) (s : Multiset X) :
    (s.map f).powerset = s.powerset.map (Multiset.map f) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.powerset_cons, Multiset.map_add, ih, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro t _
    exact (Multiset.map_cons f x t).symm

private theorem powerset_val {X : Type*} (s : Finset X) :
    s.powerset.val.map Finset.val = s.val.powerset := by
  unfold Finset.powerset
  dsimp only
  rw [Multiset.map_pmap]
  exact (Multiset.pmap_eq_map _ id _ _).trans (Multiset.map_id _)

theorem powerset_sums {X : Type*} (s : Finset X) (f : X → ℕ × ℕ × ℕ) :
    s.powerset.val.map (fun K => ∑ x ∈ K, f x) =
      (s.val.map f).powerset.map Multiset.sum := by
  rw [powerset_map, ← powerset_val, Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  exact fun _ _ => rfl

private theorem count_shift (t a : ℕ × ℕ × ℕ) (M : Multiset (ℕ × ℕ × ℕ)) :
    (M.map (a + ·)).count t = if a ≤ t then M.count (t-a) else 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have eq : t = a + b ↔ a ≤ t ∧ t-a = b := by
      rcases t with ⟨p,q,r⟩
      rcases a with ⟨i,j,k⟩
      rcases b with ⟨x,y,z⟩
      change (p,q,r) = (i+x,j+y,k+z) ↔ (i ≤ p ∧ j ≤ q ∧ k ≤ r) ∧ (p-i,q-j,r-k) = (x,y,z)
      simp only [Prod.mk.injEq]
      omega
    simp only [Multiset.map_cons, Multiset.count_cons, ih, eq]
    split_ifs <;> simp_all

theorem countWeights_eq (L : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) :
    countWeights L t =
      ((L : Multiset (ℕ × ℕ × ℕ)).powerset.map Multiset.sum).count t := by
  induction L generalizing t with
  | nil => simp [countWeights, Multiset.count_singleton]
  | cons a L ih =>
    simp only [countWeights, ih, ← Multiset.cons_coe, Multiset.powerset_cons,
      Multiset.map_add, Multiset.count_add]
    congr 1
    rw [← count_shift, Multiset.map_map, Multiset.map_map]
    apply congrArg (Multiset.count t)
    apply Multiset.map_congr rfl
    intro s _
    exact (Multiset.sum_cons a s).symm

end ThreeProfile

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

/-- The team counts of the retained atoms determine all closed side counts. -/
theorem threeSides_coeff {z : V} {c : C} {A B D U : Finset V} {L : ThreeProfile}
    (hz : z ∉ U)
    (profile : (F.residual z c U).val.map (threeSizes A B D) = L.words)
    (p q r : ℕ) :
    ((F.threeSides z c U).filter (fun S => threeSizes A B D S = (p,q,r))).card =
      L.coeff p q r := by
  have counts : (F.threeSides z c U).val.map (threeSizes A B D) =
      (L.words : Multiset (ℕ × ℕ × ℕ)).powerset.map Multiset.sum := by
    rw [← profile, ← ThreeProfile.powerset_sums, F.threeSides_image hz,
      image_val_of_injOn (F.residual_union_inj hz c), Multiset.map_map]
    apply Multiset.map_congr rfl
    intro K hK
    exact threeSizes_sum A B D (F.residual_disjoint hz (mem_powerset.mp hK))
  rw [ThreeProfile.coeff, ThreeProfile.countWeights_eq, ← counts, Multiset.count_map]
  unfold Finset.card
  rw [filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))

end WildFour.Factorization

/-! ## Counting closed sides of a given size in each team -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)
    {z : V} {A B D : Finset V} {c : C} {L : ThreeProfile}

/-- The profile gives the multiset of team counts of the surviving
pairs and singletons, including repetitions. -/
theorem residual_words (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L) :
    (F.residual z c (A ∪ B ∪ D)).val.map (threeSizes A B D) = L.words := by
  apply Multiset.ext.mpr
  intro t
  rw [Multiset.count_map, ← filter_val, ← Finset.card_def, card_filter]
  rw [F.residual_weight ab ad bd hz h (fun u => if t = u then 1 else 0)]
  simp only [ThreeProfile.words, ← Multiset.coe_add, Multiset.count_add,
    Multiset.coe_replicate, Multiset.count_replicate, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

/-- For the residual teams, the coefficient counts precisely the closed
sides of the specified team sizes. -/
theorem threeSides_card (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L) (p q r : ℕ) :
    ((F.threeSides z c (A ∪ B ∪ D)).filter
      (fun S => threeSizes A B D S = (p,q,r))).card = L.coeff p q r :=
  F.threeSides_coeff hz (F.residual_words ab ad bd hz h) p q r

end WildFour.Factorization
