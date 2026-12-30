import Conjectures.OrderedStarCliques.Basic

/-!
# The deficit bound

The greedy removal of flexible sets bounds the number of missing incidences from below. For a
palette function with empty diagonal, `dsum C U` counts missing incidences over ordered pairs of
`U`, including the diagonal.
-/

namespace OrderedStarCliques

open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] [Fintype ι] {C : V → V → Finset ι}

/-- Missing incidences over ordered pairs, diagonal included. -/
def dsum (C : V → V → Finset ι) (U : Finset V) : ℕ := ∑ x ∈ U, ∑ y ∈ U, dfc C x y

/-- The rounding term. -/
def phi (q n : ℕ) : ℕ := (n % q) * (q - n % q)

theorem phi_add {q n h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ q) :
    phi q (n + h) ≤ phi q n + h * (q - h) ∧
      (phi q (n + h) = phi q n + h * (q - h) → h = q ∨ n % q = 0) := by
  unfold phi
  have hq : 0 < q := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = n % q := ⟨_, rfl⟩
  have hrq : r < q := hr ▸ Nat.mod_lt _ hq
  have key : (n + h) % q = (r + h) % q := by rw [hr, Nat.mod_add_mod]
  rw [key, ← hr]
  clear key hr
  obtain ⟨a, rfl⟩ : ∃ a, q = h + a := ⟨q - h, by omega⟩
  by_cases hc : r + h < h + a
  · rw [Nat.mod_eq_of_lt hc]
    obtain ⟨b, rfl⟩ : ∃ b, a = r + b := ⟨a - r, by omega⟩
    rw [show h + (r + b) - (r + h) = b by omega, show h + (r + b) - r = h + b by omega,
      show h + (r + b) - h = r + b by omega]
    constructor
    · nlinarith [Nat.zero_le (h * r)]
    · intro he
      have : h * r = 0 := by nlinarith
      rcases Nat.mul_eq_zero.1 this with h0 | h0 <;> omega
  · obtain ⟨b, hb⟩ : ∃ b, r = a + b := ⟨r - a, by omega⟩
    have hbh : b < h := by omega
    obtain ⟨e, rfl⟩ : ∃ e, h = b + e := ⟨h - b, by omega⟩
    rw [hb, show a + b + (b + e) = b + (b + e + a) by ring, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), show b + e + a - b = e + a by omega,
      show b + e + a - (a + b) = e by omega, show b + e + a - (b + e) = a by omega]
    constructor
    · nlinarith [Nat.zero_le (a * e)]
    · intro he
      have : a * e = 0 := by nlinarith
      rcases Nat.mul_eq_zero.1 this with h0 | h0 <;> omega

omit [DecidableEq V] in
theorem dfc_comm (hs : ∀ x y, C x y = C y x) (x y : V) : dfc C x y = dfc C y x := by
  unfold dfc; rw [hs]

theorem dsum_split (hs : ∀ x y, C x y = C y x) {U S : Finset V} (hS : S ⊆ U) :
    dsum C U = dsum C (U \ S) + 2 * (∑ x ∈ U \ S, ∑ v ∈ S, dfc C x v) + dsum C S := by
  unfold dsum
  have h1 : ∀ f : V → ℕ, ∑ x ∈ U, f x = ∑ x ∈ U \ S, f x + ∑ x ∈ S, f x :=
    fun f => (sum_sdiff hS).symm
  rw [h1]
  simp_rw [h1, sum_add_distrib]
  have h2 : ∑ x ∈ S, ∑ y ∈ U \ S, dfc C x y = ∑ x ∈ U \ S, ∑ v ∈ S, dfc C x v := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => dfc_comm hs _ _
  rw [h2]; ring

theorem dsum_ge (hd : ∀ x, C x x = ∅) (S : Finset V) :
    Fintype.card ι * S.card ≤ dsum C S ∧ (dsum C S = Fintype.card ι * S.card →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = univ) := by
  have h1 : dsum C S = Fintype.card ι * S.card + ∑ x ∈ S, ∑ y ∈ S.erase x, dfc C x y := by
    unfold dsum
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← add_sum_erase _ _ hx]; simp [dfc, hd]
  refine ⟨by omega, fun h x hx y hy hxy => ?_⟩
  have h2 : ∑ x ∈ S, ∑ y ∈ S.erase x, dfc C x y = 0 := by omega
  have h3 := (sum_eq_zero_iff.1 ((sum_eq_zero_iff.1 h2) x hx)) y (mem_erase.2 ⟨hxy.symm, hy⟩)
  simpa [dfc, card_eq_zero, compl_eq_empty_iff] using h3

theorem dsum_bound {q : ℕ} (hq : 1 ≤ q) (hqs : q ≤ Fintype.card ι) (hfree : PatFree q C)
    (hs : ∀ x y, C x y = C y x) (hd : ∀ x, C x x = ∅) :
    ∀ (n : ℕ) (U : Finset V), U.card = n →
      Fintype.card ι * (n ^ 2 + phi q n) ≤ q * dsum C U ∧
      (Fintype.card ι * (n ^ 2 + phi q n) = q * dsum C U → q ≤ n →
        ∃ Q ⊆ U, Q.card = q ∧ ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → C x y = univ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by simp [phi], fun _ h => by omega⟩
  obtain ⟨S, hSU, hSne, hSq, hS⟩ := exists_max_flex hq hqs hfree (card_pos.1 (hU ▸ hn))
  have hh : 1 ≤ S.card := card_pos.2 hSne
  have hc : (U \ S).card = n - S.card := by rw [card_sdiff_of_subset hSU, hU]
  have hSn : S.card ≤ n := hU ▸ card_le_card hSU
  obtain ⟨m, hm⟩ : ∃ m, n = m + S.card := ⟨n - S.card, by omega⟩
  rw [show n - S.card = m by omega] at hc
  obtain ⟨i1, i2⟩ := ih m (by omega) _ hc
  have h1 : m * (Fintype.card ι - q + S.card) ≤ ∑ x ∈ U \ S, ∑ v ∈ S, dfc C x v := by
    rw [← hc, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => hS x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  obtain ⟨h2, h2'⟩ := dsum_ge hd S
  obtain ⟨h3, h3'⟩ := phi_add (n := m) hh hSq
  have hsp := dsum_split hs hSU
  set s := Fintype.card ι
  set h := S.card
  set X := ∑ x ∈ U \ S, ∑ v ∈ S, dfc C x v
  obtain ⟨a, ha⟩ : ∃ a, s = q + a := ⟨s - q, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q = h + b := ⟨q - h, by omega⟩
  rw [show s - q + h = a + h by omega] at h1
  rw [show q - h = b by omega] at h3 h3'
  have h4 : m * (s * h) ≤ q * (m * (a + h)) := by
    have : s * h + a * b = q * (a + h) := by rw [ha, hb]; ring
    calc m * (s * h) ≤ m * (s * h + a * b) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [this]; ring
  have h5 : q * (m * (a + h)) ≤ q * X := Nat.mul_le_mul_left _ h1
  have h6 : q * (s * h) ≤ q * dsum C S := Nat.mul_le_mul_left _ h2
  have h7 : s * phi q (m + h) ≤ s * (phi q m + h * b) := Nat.mul_le_mul_left _ h3
  have h8 : s * (n ^ 2 + phi q n) = s * m ^ 2 + 2 * (m * (s * h)) + s * h ^ 2 + s * phi q (m + h) := by
    rw [hm]; ring
  have h9 : q * (s * h) = s * h ^ 2 + s * (h * b) := by
    rw [show q * (s * h) = (h + b) * (s * h) by rw [← hb]]; ring
  have h10 : q * dsum C U = q * dsum C (U \ S) + 2 * (q * X) + q * dsum C S := by rw [hsp]; ring
  have h11 : s * (m ^ 2 + phi q m) = s * m ^ 2 + s * phi q m := by ring
  have h12 : s * (phi q m + h * b) = s * phi q m + s * (h * b) := by ring
  refine ⟨by omega, fun he hqn => ?_⟩
  have e1 : s * (m ^ 2 + phi q m) = q * dsum C (U \ S) := by omega
  have e2 : q * (s * h) = q * dsum C S := by omega
  have e3 : s * phi q (m + h) = s * (phi q m + h * b) := by omega
  have hs0 : 0 < s := by omega
  rcases h3' (Nat.eq_of_mul_eq_mul_left hs0 e3) with hh' | hh'
  · exact ⟨S, hSU, hh', h2' (Nat.eq_of_mul_eq_mul_left (by omega) e2).symm⟩
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hh'
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨S, hSU, by simp at hk; omega, h2' (Nat.eq_of_mul_eq_mul_left (by omega) e2).symm⟩
    · obtain ⟨Q, hQ, hQ'⟩ := i2 e1 (by rw [hk]; exact Nat.le_mul_of_pos_right _ hk0)
      exact ⟨Q, hQ.trans sdiff_subset, hQ'⟩

/-! ### Palettes from a full clique -/

omit [DecidableEq V] in
theorem hall_deficit {Q : Finset V} {A : V → Finset ι} (hQs : Q.card ≤ Fintype.card ι)
    (hQ : Q.Nonempty) (hno : ¬ ∃ f : V → ι, Set.InjOn f Q ∧ ∀ u ∈ Q, f u ∈ A u) :
    Fintype.card ι ≤ ∑ u ∈ Q, (A u)ᶜ.card ∧ (∑ u ∈ Q, (A u)ᶜ.card = Fintype.card ι →
      (∃ u ∈ Q, A u = ∅ ∧ ∀ v ∈ Q, v ≠ u → A v = univ) ∨
      (Q.card = Fintype.card ι ∧ ∃ P : Finset ι, P.card + 1 = Q.card ∧ ∀ u ∈ Q, A u = P)) := by
  classical
  obtain ⟨T, hTQ, hT⟩ : ∃ T ⊆ Q, (T.biUnion A).card < T.card := by
    by_contra! hall
    refine hno ?_
    obtain ⟨f, hf, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun u : {u // u ∈ Q} => A u)).1 (fun T => by
        have := hall (T.map (Function.Embedding.subtype _)) (by
          intro u hu; obtain ⟨v, _, rfl⟩ := mem_map.1 hu; exact v.2)
        rw [card_map] at this
        convert this using 2
        ext c; simp)
    obtain ⟨u₀, hu₀⟩ := hQ
    refine ⟨fun u => if h : u ∈ Q then f ⟨u, h⟩ else f ⟨u₀, hu₀⟩, ?_, ?_⟩
    · intro a ha b hb hab
      have ha' : a ∈ Q := ha
      have hb' : b ∈ Q := hb
      simp only [ha', hb', dite_eq_left] at hab
      exact congrArg Subtype.val (hf hab)
    · intro u hu
      simp only [hu, dite_eq_left]
      exact hf' ⟨u, hu⟩
  set P := T.biUnion A with hP
  have hsub : ∀ u ∈ T, A u ⊆ P := fun u hu => subset_biUnion_of_mem A hu
  have hc : ∀ u ∈ T, Fintype.card ι - P.card ≤ (A u)ᶜ.card := fun u hu => by
    rw [← card_compl]; exact card_le_card (compl_subset_compl.2 (hsub u hu))
  have hT1 : T.card ≤ Q.card := card_le_card hTQ
  have hsum1 : T.card * (Fintype.card ι - P.card) ≤ ∑ u ∈ T, (A u)ᶜ.card := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hc
  have hsum2 := sum_sdiff (f := fun u => (A u)ᶜ.card) hTQ
  obtain ⟨j, hj⟩ : ∃ j, T.card = j + 1 := ⟨T.card - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card ι = j + 1 + a := ⟨Fintype.card ι - (j + 1), by omega⟩
  have hge : (j + 1) * (a + 1) ≤ T.card * (Fintype.card ι - P.card) := by
    rw [hj]; exact Nat.mul_le_mul_left _ (by omega)
  have hexp : (j + 1) * (a + 1) = Fintype.card ι + j * a := by rw [ha]; ring
  refine ⟨by omega, fun he => ?_⟩
  have h0 : j * a = 0 := by omega
  rcases Nat.mul_eq_zero.1 h0 with rfl | rfl
  · left
    obtain ⟨u, rfl⟩ := card_eq_one.1 (by simpa using hj)
    have hPe : P = ∅ := card_eq_zero.1 (by omega)
    have hA : A u = ∅ := subset_empty.1 (hPe ▸ hsub u (by simp))
    refine ⟨u, hTQ (by simp), hA, fun v hv hvu => ?_⟩
    rw [sum_singleton, hA, compl_empty, card_univ, he] at hsum2
    have h1 : ∑ x ∈ Q \ {u}, (A x)ᶜ.card = 0 := by omega
    have := sum_eq_zero_iff.1 h1 v (by simp [hv, hvu])
    simpa [card_eq_zero, compl_eq_empty_iff] using this
  · right
    have hTQ' : T = Q := eq_of_subset_of_card_le hTQ (by omega)
    subst hTQ'
    have hPj : P.card = j := by
      by_contra hne
      have : (j + 1) * 2 ≤ T.card * (Fintype.card ι - P.card) := by
        rw [hj]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨by omega, P, by omega, fun u hu => ?_⟩
    refine eq_of_subset_of_card_le (hsub u hu) ?_
    by_contra! hlt
    have h1 : ∑ _u ∈ T, 1 < ∑ u ∈ T, (A u)ᶜ.card := by
      refine sum_lt_sum (fun v hv => by have := hc v hv; omega) ⟨u, hu, ?_⟩
      rw [card_compl]; omega
    rw [sum_const, smul_eq_mul, mul_one] at h1
    omega

/-- The palettes from a full clique of size `q` to another vertex. -/
theorem full_clique_deficit {q : ℕ} (hq : 1 ≤ q) (hqs : q ≤ Fintype.card ι) (hfree : PatFree q C)
    (hs : ∀ x y, C x y = C y x) {Q : Finset V} (hQ : Q.card = q)
    (hfull : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → C x y = univ) {x : V} (hx : x ∉ Q) :
    Fintype.card ι ≤ ∑ u ∈ Q, dfc C x u ∧ (∑ u ∈ Q, dfc C x u = Fintype.card ι →
      ∃ u ∈ Q, C x u = ∅ ∧ ∀ v ∈ Q, v ≠ u → C x v = univ) := by
  have hno : ¬ ∃ f : V → ι, Set.InjOn f Q ∧ ∀ u ∈ Q, f u ∈ C x u := by
    rintro ⟨f, hf, hf'⟩
    refine hfree _ _ ((Realize.single x).union Q f hf (by simpa using hx) (by simp) ?_) ?_
    · intro r hr v hv hvr
      rcases mem_union.1 hv with h | h
      · rw [hfull r hr v h hvr.symm]; exact mem_univ _
      · rw [mem_singleton.1 h, hs]; exact hf' r hr
    · rw [card_union_of_disjoint (by simpa using hx), hQ]; simp
  obtain ⟨h1, h2⟩ := hall_deficit (A := C x) (hQ ▸ hqs) (card_pos.1 (by omega)) hno
  refine ⟨h1, fun he => ?_⟩
  rcases h2 he with h | ⟨hc, P, hP, hA⟩
  · exact h
  rcases P.eq_empty_or_nonempty with rfl | ⟨c, hcP⟩
  · obtain ⟨u, rfl⟩ := card_eq_one.1 (by simpa using hP.symm)
    exact ⟨u, by simp, hA u (by simp), fun v hv hvu => absurd (mem_singleton.1 hv) hvu⟩
  · exfalso
    refine hfree _ _ (Realize.cons (c := c) hx (Γ := univ.erase c) (by simp) (fun v hv => ?_)
      (realize_full hfull ?_)) ?_
    · rw [hA v hv]; exact hcP
    · rw [card_erase_of_mem (mem_univ _), card_univ]; omega
    · rw [card_insert_of_notMem hx, hQ]

end OrderedStarCliques
