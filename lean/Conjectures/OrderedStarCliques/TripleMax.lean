import Conjectures.OrderedStarCliques.Constant
import Conjectures.OrderedStarCliques.Equal
import Conjectures.OrderedStarCliques.Fewer

/-!
# Theorem 3: the maximum number of triples and all extremizers
-/

namespace OrderedStarCliques

open Finset FullStarMatching

/-- The asserted maximum: `u_s(n)` if `s < q`, `u_{q-1}(n)` if `s = q`, and
`s t(n - s, q) + c(s, q)` if `s > q`, where `u_a(n)` counts the triples meeting `a` vertices. -/
noncomputable def tripleMax (s q n : ℕ) : ℕ :=
  if s < q then n.choose 3 - (n - s).choose 3
  else if s = q then n.choose 3 - (n - (q - 1)).choose 3
  else s * SimpleGraph.turanNumber (n - s) q + cMax s q

/-- The asserted extremal systems: all triples meeting a set `A` of `s` vertices if `s < q`, or of
`q - 1` vertices if `s = q`. If `s > q`, a largest `F_{P,q}`-free system on a set `A` of `s` vertices
together with all triples having one vertex in `A` and the others in different parts of a balanced
partition of the complement into `q` parts. -/
def IsExtremal {V : Type*} [DecidableEq V] [Fintype V] (s q : ℕ) (H : Finset (Finset V)) : Prop :=
  (s < q ∧ ∃ A : Finset V, A.card = s ∧ H = coverSys A) ∨
  (s = q ∧ ∃ A : Finset V, A.card = q - 1 ∧ H = coverSys A) ∨
  (q < s ∧ ∃ (A : Finset V) (p : V → Fin q) (H₀ : Finset (Finset V)), A.card = s ∧
    Balanced (fun x : (Aᶜ : Finset V) => p x) ∧ IsTripleSystem H₀ ∧ (∀ e ∈ H₀, e ⊆ A) ∧
    ¬ ContainsFP q H₀ ∧ H₀.card = cMax s q ∧ H = bigSys A p H₀)

section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The number of triples of `bigSys`. -/
theorem card_bigSys {s q : ℕ} (hq : 1 ≤ q) {A : Finset V} {p : V → Fin q} {H₀ : Finset (Finset V)}
    (hA : A.card = s) (hp : Balanced (fun x : (Aᶜ : Finset V) => p x)) (h0 : IsTripleSystem H₀)
    (hs : ∀ e ∈ H₀, e ⊆ A) : (bigSys A p H₀).card =
      s * SimpleGraph.turanNumber (Fintype.card V - s) q + H₀.card := by
  have h1 : totalEdges (lk (bigSys A p H₀) A Aᶜ) =
      s * SimpleGraph.turanNumber (Fintype.card V - s) q := by
    rw [totalEdges, sum_congr rfl fun c _ => ncard_of_balanced hq hp (lk_bigSys_adj hs c), sum_const,
      smul_eq_mul, card_univ, Fintype.card_coe, Fintype.card_coe, card_compl, hA]
  have hT := bigSys_triple (A := A) (p := p) h0
  have h2 := card_le_split hT A
  have h3 : (bigSys A p H₀).filter (fun e => Disjoint e A) = ∅ :=
    filter_eq_empty_iff.2 fun e he => bigSys_cover hs h0 e he
  have h4 : two (bigSys A p H₀) A Aᶜ = 0 := by
    refine sum_eq_zero fun Q hQ => card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx he => ?_)
    obtain ⟨hQA, hQc⟩ := mem_powersetCard.1 hQ
    have hxA := mem_compl.1 hx
    rcases mem_bigSys.1 he with h | ⟨-, h, -⟩
    · exact hxA (hs _ h (mem_insert_self _ _))
    · rw [insert_inter_of_notMem hxA, inter_eq_left.2 hQA] at h; omega
  have h5 : ins (bigSys A p H₀) A ⊆ H₀ := by
    intro e he
    obtain ⟨he, heA⟩ := mem_filter.1 he
    rcases mem_bigSys.1 he with h | ⟨h, h', -⟩
    · exact h
    · rw [inter_eq_left.2 heA] at h'; omega
  have h6 := card_le_card h5
  have h7 := le_card_bigSys (p := p) hs h0
  rw [h3, h4, h1, card_empty] at h2
  rw [h1] at h7
  omega

theorem IsExtremal.spec {s q : ℕ} (hq : 2 ≤ q) {H : Finset (Finset V)} (h : IsExtremal s q H) :
    PAdmissible s q H ∧ H.card = tripleMax s q (Fintype.card V) := by
  rcases h with ⟨h1, A, hA, rfl⟩ | ⟨h1, A, hA, rfl⟩ | ⟨h1, A, p, H₀, hA, hp, h0, hs, hF, hc, rfl⟩
  · exact ⟨coverSys_admissible (by omega) hA.le, by rw [card_coverSys, hA, tripleMax, ite_eq_left h1]⟩
  · refine ⟨coverSys_admissible (by omega) (by omega), ?_⟩
    rw [card_coverSys, hA, tripleMax, ite_eq_right (by omega), ite_eq_left h1]
  · refine ⟨bigSys_admissible hq hA.le h0 hs hF, ?_⟩
    rw [card_bigSys (by omega) hA hp h0 hs, tripleMax, ite_eq_right (by omega),
      ite_eq_right (by omega), hc]

omit [Fintype V] in
/-- Balanced partitions exist. -/
theorem exists_balanced_map {q : ℕ} (hq : 1 ≤ q) (B : Finset V) :
    ∃ p : V → Fin q, Balanced (fun x : B => p x) := by
  obtain ⟨p, hp, -⟩ := exists_balanced hq (fun _ : B => (⟨0, hq⟩ : Fin q))
  refine ⟨fun v => if hv : v ∈ B then p ⟨v, hv⟩ else ⟨0, hq⟩, ?_⟩
  have : (fun x : B => if hv : x.1 ∈ B then p ⟨x.1, hv⟩ else (⟨0, hq⟩ : Fin q)) = p := by
    funext x; simp
  rw [this]; exact hp

theorem exists_isExtremal {s q : ℕ} (hq : 2 ≤ q) (hV : s ≤ Fintype.card V) :
    ∃ H : Finset (Finset V), IsExtremal s q H := by
  have hu : ∀ a ≤ Fintype.card V, ∃ A : Finset V, A.card = a := fun a ha => by
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset V)) (ha.trans_eq card_univ.symm)
    exact ⟨A, hA⟩
  rcases lt_trichotomy s q with h | h | h
  · obtain ⟨A, hA⟩ := hu s hV
    exact ⟨_, Or.inl ⟨h, A, hA, rfl⟩⟩
  · obtain ⟨A, hA⟩ := hu (q - 1) (by omega)
    exact ⟨_, Or.inr (Or.inl ⟨h, A, hA, rfl⟩)⟩
  · obtain ⟨A, hA⟩ := hu s hV
    obtain ⟨p, hp⟩ := exists_balanced_map (show 1 ≤ q by omega) (Aᶜ : Finset V)
    obtain ⟨H₀, h1, h2, h3, h4⟩ := exists_extremal_on hq hA
    exact ⟨_, Or.inr (Or.inr ⟨h, A, p, H₀, hA, hp, h1, h2, h3, h4, rfl⟩)⟩

end

/-! ### Numerical bounds -/

theorem choose_add_three (m q : ℕ) : (m + q).choose 3 =
    m.choose 3 + q * m.choose 2 + q.choose 2 * m + q.choose 3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h2 : (m + q).choose 2 = m.choose 2 + q * m + q.choose 2 := by
      clear ih
      induction q with
      | zero => simp
      | succ q ih =>
        rw [← add_assoc, Nat.choose_succ_succ' (m + q) 1, ih, Nat.choose_succ_succ' q 1,
          Nat.choose_one_right, Nat.choose_one_right]; ring
    rw [← add_assoc, Nat.choose_succ_succ' (m + q) 2, ih, h2, Nat.choose_succ_succ' q 1,
      Nat.choose_succ_succ' q 2, Nat.choose_one_right]
    ring

/-- The number of triples meeting `a` vertices, as a polynomial in the number `m` of the others. -/
theorem cover_count (m a : ℕ) : (m + a).choose 3 - (m + a - a).choose 3 =
    a * m.choose 2 + a.choose 2 * m + a.choose 3 := by
  rw [Nat.add_sub_cancel, choose_add_three]; omega

theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]; nlinarith

/-- `U_a(n)` in the form used for comparing leading terms. -/
theorem cover_big (m a q : ℕ) :
    a * q * (m + a) ^ 2 ≤ 2 * q * ((m + a).choose 3 - (m + a - a).choose 3) +
      (a * q * (2 * a + 1)) * (m + a) := by
  rw [cover_count]
  have h1 := two_mul_choose_two m
  have h2 : 2 * q * (a * m.choose 2) + a * q * m = a * q * m ^ 2 := by rw [← h1]; ring
  have h3 : a * q * (m + a) ^ 2 = a * q * m ^ 2 + 2 * (a * q * a * m) + a * q * a * a := by ring
  have h4 : 2 * q * (a * m.choose 2 + a.choose 2 * m + a.choose 3) = 2 * q * (a * m.choose 2) +
    2 * q * (a.choose 2 * m + a.choose 3) := by ring
  have h5 : a * q * (2 * a + 1) * (m + a) = 2 * (a * q * a * m) + 2 * (a * q * a * a) + a * q * m +
    a * q * a := by ring
  omega

theorem turan_big {q : ℕ} (hq : 1 ≤ q) (m s : ℕ) :
    s * (q - 1) * (m + s) ^ 2 ≤ 2 * q * (s * SimpleGraph.turanNumber m q) +
      (3 * s ^ 2 * q + s * q ^ 2) * (m + s) := by
  have h1 := two_mul_turan hq m
  have h2 := phi_le q m
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h3 : r * m ^ 2 ≤ 2 * (r + 1) * SimpleGraph.turanNumber m (r + 1) + (r + 1) ^ 2 := by nlinarith
  have h4 := Nat.mul_le_mul_left s h3
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have h5 : s * r * (m + s) ^ 2 = s * (r * m ^ 2) + 2 * (s ^ 2 * r * m) + s ^ 2 * r * s := by ring
  have h6 : (3 * s ^ 2 * (r + 1) + s * (r + 1) ^ 2) * (m + s) = 3 * (s ^ 2 * r * m) +
    3 * (s ^ 2 * r * s) + 3 * s ^ 2 * (m + s) + s * (r + 1) ^ 2 * (m + s) := by ring
  have h7 : s * (r + 1) ^ 2 ≤ s * (r + 1) ^ 2 * (m + s) := Nat.le_mul_of_pos_right _ (by omega)
  have h8 : s * (2 * (r + 1) * SimpleGraph.turanNumber m (r + 1) + (r + 1) ^ 2) =
    2 * (r + 1) * (s * SimpleGraph.turanNumber m (r + 1)) + s * (r + 1) ^ 2 := by ring
  omega

/-! ### Large systems are extremal -/

section upper

/-- The hypothesis of the pruning step. -/
theorem links_large {V : Type*} [DecidableEq V] [Fintype V] {s q : ℕ} {H : Finset (Finset V)}
    {A : Finset V} (hH : IsTripleSystem H) (hA : A.card = s) (hall : ∀ e ∈ H, ¬ Disjoint e A)
    (hbig : s * SimpleGraph.turanNumber (Aᶜ).card q ≤ H.card) :
    H.card ≤ totalEdges (lk H A Aᶜ) + two H A Aᶜ + (ins H A).card ∧
    s * SimpleGraph.turanNumber (Aᶜ).card q ≤
      totalEdges (lk H A Aᶜ) + s ^ 2 * (Aᶜ).card + s ^ 3 := by
  have h1 := card_le_split hH A
  rw [filter_eq_empty_iff.2 fun e he => hall e he, card_empty] at h1
  have h2 := (two_le H A Aᶜ).trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow A.card 2))
  have h3 := (ins_le hH A).trans (Nat.choose_le_pow A.card 3)
  rw [hA] at h2 h3
  omega

theorem upper_more {s q : ℕ} (hq : 2 ≤ q) (hqs : q < s) :
    ∃ n₀ : ℕ, ∀ (V : Type*) [DecidableEq V] [Fintype V] (H : Finset (Finset V)) (A : Finset V),
      IsTripleSystem H → ¬ ContainsFP (q + 1) H → A.card = s → (∀ e ∈ H, ¬ Disjoint e A) →
      n₀ ≤ (Aᶜ).card → tripleMax s q (Fintype.card V) ≤ H.card → IsExtremal s q H := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set η : ℝ := ((2 * q + 1) * (16 * q * (s + 1)))⁻¹ with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η * ((2 * q + 1) * (16 * q * (s + 1))) ≤ 1 := by
    rw [hη, inv_mul_cancel₀ (by positivity)]
  obtain ⟨n₀, hst⟩ := exists_struct hq hqs.le (32 * q * (s + 1) + s.choose 2 + 1) hη0
  refine ⟨n₀, fun V _ _ H A hH hF hA hall hn hbig => ?_⟩
  have hm : Fintype.card V - s = (Aᶜ).card := by rw [card_compl, hA]
  rw [tripleMax, ite_eq_right (by omega), ite_eq_right (by omega), hm] at hbig
  obtain ⟨hsplit, hlarge⟩ := links_large (q := q) hH hA hall (by omega)
  obtain ⟨X, Ty, I, h, p, hS⟩ := hst V H A hH hF hA hn hlarge
  obtain ⟨-, rfl, rfl⟩ : q < s ∧ h = q ∧ I = A := by
    rcases hS.colors with h1 | h1
    · omega
    · exact h1
  have hK : 32 * h * (s + 1) ≤ 32 * h * (s + 1) + s.choose 2 + 1 := by omega
  have htwo := two_eq_zero hH hF hq hqs.le hA hS hη0 hη1 hK
  have hinsF := ins_free hF hq hqs.le hS hη0 hη1 hK
  have hinsT : IsTripleSystem (ins H I) := fun e he => hH e (mem_filter.1 he).1
  have hinsA : ∀ e ∈ ins H I, e ⊆ I := fun e he => (mem_filter.1 he).2
  have hins := card_le_cMax_of_subset hA hinsT hinsA hinsF
  have hLX := LL_le (by omega) hqs.le hF hA (disjoint_of_subset_right hS.sub disjoint_compl_right)
  have hpr := hS.prune
  have h2 := two_split H I hS.sub
  rw [htwo, zero_add, hA, card_sdiff_of_subset hS.sub] at h2
  have hle := card_le_card hS.sub
  obtain ⟨d, hd⟩ : ∃ d, (Iᶜ).card = X.card + d := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  have hd0 : d = 0 := by
    by_contra hne
    have e1 : (Iᶜ).card - X.card = d := by omega
    have e2 : ((Iᶜ).card : ℤ) - X.card = d := by omega
    rw [e1] at h2
    rw [e2] at hpr
    have e3 : (s.choose 2 + 1) * d ≤ (32 * h * (s + 1) + s.choose 2 + 1) * d :=
      Nat.mul_le_mul_right _ (by omega)
    have e4 : (s.choose 2 + 1) * d = s.choose 2 * d + d := by ring
    zify at *
    omega
  have hXB : X = Iᶜ := eq_of_subset_of_card_le hS.sub (by omega)
  subst hXB
  have hLL : totalEdges (lk H I Iᶜ) = s * SimpleGraph.turanNumber (Iᶜ).card h := by omega
  have hinsc : (ins H I).card = cMax s h := by omega
  obtain ⟨G, ⟨e⟩, hG⟩ := ((ordered_star_bound (show 1 ≤ h by omega) (by simpa [hA] using hqs.le)
    (lk_free hF (disjoint_compl_right (a := I)))).2).1 (by
      simp only [Fintype.card_coe, hA]; exact hLL)
  obtain ⟨p', hp', hGp⟩ := exists_balanced_of_iso (show 1 ≤ h by omega) e
  let r : V → Fin h := fun v => if hv : v ∈ Iᶜ then p' ⟨v, hv⟩ else ⟨0, by omega⟩
  have hr : ∀ x : (Iᶜ : Finset V), r x.1 = p' x := fun x => by simp only [r, x.2, dite_true]
  have hrb : Balanced (fun x : (Iᶜ : Finset V) => r x) := by simp only [hr]; exact hp'
  have hsub : H ⊆ bigSys I r (ins H I) := by
    intro e he
    rw [mem_bigSys]
    have hc0 : (e ∩ I).card ≠ 0 := fun h =>
      hall e he (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h))
    have hc3 : (e ∩ I).card ≤ 3 := hH e he ▸ card_le_card inter_subset_left
    have hc2 : (e ∩ I).card ≠ 2 := by
      intro h
      have h3 := (card_two_le hH I).trans_eq htwo
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at h3
      exact h3 he h
    by_cases hc : (e ∩ I).card = 1
    · refine Or.inr ⟨hH e he, hc, fun x hx y hy hxy => ?_⟩
      obtain ⟨c, hc⟩ := card_eq_one.1 hc
      have hce : c ∈ e ∩ I := by rw [hc]; simp
      obtain ⟨hce, hcI⟩ := mem_inter.1 hce
      obtain ⟨hxe, hxI⟩ := mem_sdiff.1 hx
      obtain ⟨hye, hyI⟩ := mem_sdiff.1 hy
      have hexy : ({c, x, y} : Finset V) = e := by
        refine eq_of_subset_of_card_le (by simp [insert_subset_iff, hce, hxe, hye]) ?_
        rw [hH e he, card_eq_three.2 ⟨c, x, y, fun h => hxI (h ▸ hcI), fun h => hyI (h ▸ hcI), hxy, rfl⟩]
      have hadj : (lk H I Iᶜ ⟨c, hcI⟩).Adj ⟨x, mem_compl.2 hxI⟩ ⟨y, mem_compl.2 hyI⟩ :=
        ⟨fun h => hxy (congrArg Subtype.val h), by simp only [hexy]; exact he⟩
      rw [hG, hGp] at hadj
      rwa [← hr, ← hr] at hadj
    · refine Or.inl (mem_filter.2 ⟨he, ?_⟩)
      exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by rw [hH e he]; omega))
  refine Or.inr (Or.inr ⟨hqs, I, r, ins H I, hA, hrb, hinsT, hinsA, hinsF, hinsc, ?_⟩)
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_bigSys (by omega) hA hrb hinsT hinsA, hm, hinsc]; exact hbig

/-- The count when `s = q`. -/
theorem equal_count {q h k m LLB LLX tB tX i K tk tm N : ℝ} {η : ℝ}
    (h1 : LLB + q * tk + K * (m - k) ≤ LLX + q * tm)
    (h2 : 2 * LLX ≤ (q - 1) * k ^ 2 - (q - h) * k)
    (h3 : 2 * tB ≤ 2 * tX + q * (q - 1) * (m - k))
    (h4 : 2 * tX ≤ (q * (q - 1) - h * (h - 1)) * k + h * (h - 1) * (η * k))
    (h6 : 2 * q * tm ≤ (q - 1) * m ^ 2) (h7 : (q - 1) * k ^ 2 - q ^ 2 ≤ 2 * q * tk)
    (h8 : (q - 1) * (m ^ 2 - m) + q * (q - 1) * m + 2 * i ≤ 2 * N) (h9 : N ≤ LLB + tB + i) :
    (h * (h - 1) * (1 - η) - (h - 1)) * k + (2 * K - (q - 1)) * (m - k) ≤ q ^ 2 := by
  nlinarith

/-- If the layer of `c` is empty, the other high-degree vertices meet every triple. -/
theorem subset_coverSys {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)}
    {A : Finset V} (hH : IsTripleSystem H) (hall : ∀ e ∈ H, ¬ Disjoint e A) {c : V}
    (hfree : ¬ HasOrderedPattern 1 (lk H {c} Aᶜ)) : H ⊆ coverSys (A.erase c) := by
  intro e he
  refine mem_coverSys.2 ⟨hH e he, fun hd => ?_⟩
  obtain ⟨a, hae, haA⟩ := not_disjoint_iff.1 (hall e he)
  have hac : a = c := by
    by_contra hne; exact disjoint_left.1 hd hae (mem_erase.2 ⟨hne, haA⟩)
  subst hac
  obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.1 (show (e.erase a).card = 2 by
    rw [card_erase_of_mem hae, hH e he])
  have hout : ∀ z ∈ e.erase a, z ∈ Aᶜ := fun z hz => mem_compl.2 fun hzA =>
    disjoint_left.1 hd (mem_of_mem_erase hz) (mem_erase.2 ⟨ne_of_mem_erase hz, hzA⟩)
  have hx := hout x (by rw [hexy]; simp)
  have hy := hout y (by rw [hexy]; simp)
  have hee : e = {a, x, y} := by rw [← hexy, insert_erase hae]
  refine hfree ⟨![⟨x, hx⟩, ⟨y, hy⟩], fun _ => ⟨a, mem_singleton_self a⟩, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j _; exact Subsingleton.elim i j
  · intro i j hij
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hj : j = 1 := by
      have : (0 : ℕ) < j.val := hij
      exact Fin.ext (by have := j.2; simp; omega)
    subst hj
    exact ⟨fun h => hxy (congrArg Subtype.val h), hee ▸ he⟩

theorem equal_num₁ {q h k m K η : ℝ} (h2 : 2 ≤ h) (hη : η ≤ 1 / 4)
    (hc : (h * (h - 1) * (1 - η) - (h - 1)) * k + (2 * K - (q - 1)) * (m - k) ≤ q ^ 2)
    (hm : 0 ≤ m - k) (hK : (q + 1) ^ 2 ≤ 2 * K - (q - 1)) (hk : 16 * (q + 1) ^ 2 ≤ k)
    (hq0 : 0 ≤ q) : False := by
  have hq : 0 ≤ (q + 1) ^ 2 := sq_nonneg _
  have h5 : 1 / 2 ≤ h * (h - 1) * (1 - η) - (h - 1) := by
    have e1 : 3 / 2 ≤ h * (1 - η) := by nlinarith
    have e2 : h * (h - 1) * (1 - η) - (h - 1) = (h - 1) * (h * (1 - η) - 1) := by ring
    rw [e2]; nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ k by linarith)
  have h7 := mul_nonneg (hq.trans hK) hm
  nlinarith

theorem equal_num₂ {q k m K : ℝ} (hc : (2 * K - (q - 1)) * (m - k) ≤ q ^ 2) (hm : 1 ≤ m - k)
    (hK : (q + 1) ^ 2 ≤ 2 * K - (q - 1)) (hq : 0 ≤ q) : False := by
  have h1 : (q + 1) ^ 2 * 1 ≤ (2 * K - (q - 1)) * (m - k) :=
    mul_le_mul hK hm zero_le_one ((sq_nonneg _).trans hK)
  nlinarith

theorem upper_equal {q : ℕ} (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, ∀ (V : Type*) [DecidableEq V] [Fintype V] (H : Finset (Finset V)) (A : Finset V),
      IsTripleSystem H → ¬ ContainsFP (q + 1) H → A.card = q → (∀ e ∈ H, ¬ Disjoint e A) →
      n₀ ≤ (Aᶜ).card → tripleMax q q (Fintype.card V) ≤ H.card → IsExtremal q q H := by
  classical
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set η : ℝ := (8 * ((q : ℝ) + 1) ^ 3)⁻¹ with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η * (8 * ((q : ℝ) + 1) ^ 3) ≤ 1 := by
    rw [hη, inv_mul_cancel₀ (by positivity)]
  have hη4 : η ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ 8 * ((q : ℝ) + 1) ^ 3 := by
      have : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    rw [hη, one_div]
    exact inv_anti₀ (by norm_num) h1
  obtain ⟨n₀, hst⟩ := exists_struct hq le_rfl (16 * (q + 1) ^ 2) hη0
  refine ⟨n₀, fun V _ _ H A hH hF hA hall hn hbig => ?_⟩
  set m := (Aᶜ).card with hmdef
  have hV : Fintype.card V = m + 1 + (q - 1) := by
    have := card_compl A; have := card_le_univ A; omega
  have hmax : tripleMax q q (Fintype.card V) = (q - 1) * m.choose 2 + q.choose 2 * m + q.choose 3 := by
    rw [tripleMax, ite_eq_right (lt_irrefl _), ite_eq_left rfl, hV, cover_count]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ' m 1, Nat.choose_succ_succ' r 1, Nat.choose_succ_succ' r 2,
      Nat.choose_one_right, Nat.choose_one_right]
    ring
  have hN : ((q : ℝ) - 1) * ((m : ℝ) ^ 2 - m) + q * (q - 1) * m + 2 * q.choose 3 ≤ 2 * H.card := by
    have h1 : (((q - 1) * m.choose 2 + q.choose 2 * m + q.choose 3 : ℕ) : ℝ) ≤ H.card := by
      rw [← hmax]; exact_mod_cast hbig
    push_cast [show 1 ≤ q by omega] at h1
    rw [Nat.cast_choose_two, Nat.cast_choose_two] at h1
    linarith
  have htm := (two_mul_turan_real (show 1 ≤ q by omega) m).1
  have hbig' : q * SimpleGraph.turanNumber m q ≤ H.card := by
    have h1 : (q : ℝ) * SimpleGraph.turanNumber m q ≤ H.card := by
      have h2 : (0 : ℝ) ≤ q.choose 3 := Nat.cast_nonneg _
      have h3 : ((q : ℝ) - 1) * m ≤ q * (q - 1) * m := by
        have : 0 ≤ ((q : ℝ) - 1) * ((q - 1) * m) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
        linarith
      linarith
    exact_mod_cast h1
  obtain ⟨hsplit, hlarge⟩ := links_large (q := q) hH hA hall hbig'
  obtain ⟨X, Ty, I, h, p, hS⟩ := hst V H A hH hF hA hn hlarge
  have hIc : I.card = h := by
    rcases hS.colors with h1 | h1
    · exact h1.2
    · omega
  have hLX := links_equal hH hF hA hIc hS hη0 hη1 le_rfl
  have htk := (two_mul_turan_real (show 1 ≤ q by omega) X.card).2
  have hle : X.card ≤ m := card_le_card hS.sub
  have hpr : (totalEdges (lk H A Aᶜ) : ℝ) + q * SimpleGraph.turanNumber X.card q +
      ((16 * (q + 1) ^ 2 : ℕ) : ℝ) * ((m : ℝ) - X.card) ≤
      totalEdges (lk H A X) + q * SimpleGraph.turanNumber m q := by exact_mod_cast hS.prune
  have h3 : 2 * (two H A Aᶜ : ℝ) ≤ 2 * two H A X + q * (q - 1) * ((m : ℝ) - X.card) := by
    have h1 := two_split H A hS.sub
    rw [hA, card_sdiff_of_subset hS.sub] at h1
    have h2 : (two H A Aᶜ : ℝ) ≤ two H A X + (q.choose 2 : ℝ) * ((m : ℝ) - X.card) := by
      rw [← Nat.cast_sub hle]; exact_mod_cast h1
    rw [Nat.cast_choose_two] at h2
    linarith
  have h4 : 2 * (two H A X : ℝ) ≤ ((q : ℝ) * (q - 1) - h * (h - 1)) * X.card +
      h * (h - 1) * (η * X.card) := by
    rcases (show h = 1 ∨ 2 ≤ h by have := hS.one_le; omega) with h1 | h1
    · have h2 := two_le H A X
      rw [hA] at h2
      have h5 : (two H A X : ℝ) ≤ (q.choose 2 : ℝ) * X.card := by exact_mod_cast h2
      rw [Nat.cast_choose_two] at h5
      rw [h1]; push_cast; linarith
    · have h2 := two_equal hH hF hA hIc h1 hS hη0 hη1 le_rfl
      rw [Nat.cast_choose_two, Nat.cast_choose_two] at h2
      linarith
  have h9 : (H.card : ℝ) ≤ totalEdges (lk H A Aᶜ) + two H A Aᶜ + q.choose 3 := by
    have h1 := ins_le hH A
    rw [hA] at h1
    exact_mod_cast hsplit.trans (Nat.add_le_add_left h1 _)
  have hcount := equal_count hpr hLX h3 h4 htm htk hN h9
  have hkm : (0 : ℝ) ≤ (m : ℝ) - X.card := by
    have : (X.card : ℝ) ≤ m := by exact_mod_cast hle
    linarith
  have hKbig : ((q : ℝ) + 1) ^ 2 ≤ 2 * ((16 * (q + 1) ^ 2 : ℕ) : ℝ) - (q - 1) := by
    push_cast; nlinarith
  have hkbig : 16 * ((q : ℝ) + 1) ^ 2 ≤ X.card := by exact_mod_cast hS.big
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hS.one_le
  have hk0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  -- only one partite layer
  have hh : h = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by have := hS.one_le; omega)
    exact equal_num₁ h2 hη4 hcount hkm hKbig hkbig (by linarith)
  subst hh
  have hXB : X = Aᶜ := by
    refine eq_of_subset_of_card_le hS.sub ?_
    by_contra! hlt
    have h5 : (1 : ℝ) ≤ (m : ℝ) - X.card := by
      have : ((X.card + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hlt
      push_cast at this; linarith
    exact equal_num₂ (by push_cast at hcount ⊢; linarith) h5 hKbig (by linarith)
  subst hXB
  have hfree := partite_free hH hF hA hIc hS hη0 hη1 le_rfl
  obtain ⟨c, rfl⟩ := card_eq_one.1 hIc
  have hcA : c ∈ A := hS.I_sub (mem_singleton_self c)
  have hsub := subset_coverSys hH hall hfree
  have hAe : (A.erase c).card = q - 1 := by rw [card_erase_of_mem hcA, hA]
  refine Or.inr (Or.inl ⟨rfl, A.erase c, hAe, eq_of_subset_of_card_le hsub ?_⟩)
  rw [card_coverSys, hAe]
  rwa [tripleMax, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hbig

end upper

end OrderedStarCliques
