import Conjectures.OrderedStarCliques.HighDegree
import Conjectures.OrderedStarCliques.Construct

/-!
# The case `s = q` with only `q - 1` vertices of high degree
-/

namespace OrderedStarCliques

open Finset FullStarMatching

variable {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {q : ℕ} {A : Finset V}

/-- The pair `x y` is full. -/
def Full (H : Finset (Finset V)) (A : Finset V) (x y : V) : Prop := x ≠ y ∧ A ⊆ tl H x y

theorem Full.symm {x y : V} (h : Full H A x y) : Full H A y x :=
  ⟨h.1.symm, by rw [tl_comm]; exact h.2⟩

/-- Missing triples at `x`. -/
def misAt (H : Finset (Finset V)) (A : Finset V) (x : V) : ℕ :=
  ((coverSys A \ H).filter (x ∈ ·)).card

open scoped Classical in
theorem nonfull_le {x : V} (hx : x ∉ A) :
    {y ∈ ((Aᶜ : Finset V) : Set V) | ¬ Full H A x y}.ncard ≤ misAt H A x + 1 := by
  have h1 : {y ∈ ((Aᶜ : Finset V) : Set V) | ¬ Full H A x y} ⊆
      ((insert x (((Aᶜ).erase x).filter fun y => ¬ Full H A x y) : Finset V) : Set V) := by
    rintro y ⟨hy, hf⟩
    by_cases h : y = x
    · simp [h]
    · exact mem_coe.2 (mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨h, hy⟩, hf⟩))
  refine (Set.ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  have h2 : ∀ y ∈ ((Aᶜ).erase x).filter fun y => ¬ Full H A x y,
      ∃ c ∈ A, ({c, x, y} : Finset V) ∉ H := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    by_contra! hall
    exact hy2 ⟨(ne_of_mem_erase hy1).symm, fun c hc => mem_tl.2 (hall c hc)⟩
  have : Nonempty V := ⟨x⟩
  choose! c hc hcH using h2
  refine card_le_card_of_injOn (fun y => {c y, x, y}) ?_ ?_
  · intro y hy
    have hy1 := mem_erase.1 (mem_filter.1 hy).1
    have hyA := mem_compl.1 hy1.2
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_coverSys.2 ⟨card_eq_three.2 ⟨c y, x, y, ?_, ?_, hy1.1.symm, rfl⟩,
      not_disjoint_iff.2 ⟨c y, by simp, hc y hy⟩⟩, hcH y hy⟩, by simp⟩
    · intro h; exact hx (h ▸ hc y hy)
    · intro h; exact hyA (h ▸ hc y hy)
  · intro y hy z hz hyz
    have hy1 := mem_erase.1 (mem_filter.1 hy).1
    have hyA := mem_compl.1 hy1.2
    have h3 : y ∈ ({c z, x, z} : Finset V) := by
      have hyz' : ({c y, x, y} : Finset V) = {c z, x, z} := hyz
      rw [← hyz']; simp
    simp only [mem_insert, mem_singleton] at h3
    rcases h3 with h3 | h3 | h3
    · exact absurd (h3 ▸ hc z hz) hyA
    · exact absurd h3 hy1.1
    · exact h3

theorem bad_card {θ b l : ℕ} (hθ : 0 < θ) (hl : (coverSys A \ H).card ≤ l) (h : 3 * l ≤ b * θ) :
    (Aᶜ.filter fun x => θ ≤ misAt H A x).card ≤ b := by
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ h) hθ
  calc (Aᶜ.filter fun x => θ ≤ misAt H A x).card * θ
      ≤ ∑ x ∈ Aᶜ.filter fun x => θ ≤ misAt H A x, misAt H A x := by
        rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.1 hx).2
    _ ≤ ∑ x, misAt H A x := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ e ∈ coverSys A \ H, e.card := by
        simp only [misAt, card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun e _ => by simp
    _ = 3 * (coverSys A \ H).card := by
        rw [sum_congr rfl (g := fun _ => 3) fun e he => (mem_coverSys.1 (mem_sdiff.1 he).1).1,
          sum_const, smul_eq_mul, mul_comm]
    _ ≤ 3 * l := Nat.mul_le_mul_left _ hl

/-- A clique of full pairs in a set with many good vertices. -/
theorem exists_full_clique {θ r : ℕ} {T : Finset V} (hT : T ⊆ Aᶜ)
    (hg : ∀ v ∈ T, misAt H A v < θ) (hc : r * θ < T.card) :
    ∃ Q ⊆ T, Q.card = r ∧ ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Full H A x y := by
  obtain ⟨v₀, -⟩ : T.Nonempty := card_pos.1 (by omega)
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨v, hv, hR⟩ := exists_pick (R := Full H A) (fun _ _ => Full.symm) (X := Aᶜ) (e := θ) (r := r)
    (fun _ : Fin r => T) univ (by simp) (fun _ _ => hT)
    (fun _ _ v hv => (nonfull_le (mem_compl.1 (hT hv))).trans (hg v hv)) (fun _ _ => hc)
  have hinj : Function.Injective v := by
    intro i j hij; by_contra hne
    exact (hR i (mem_univ _) j (mem_univ _) hne).1 hij
  refine ⟨univ.image v, ?_, by rw [card_image_of_injective _ hinj]; simp, ?_⟩
  · intro x hx; obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact hv i (mem_univ _)
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    exact hR i (mem_univ _) j (mem_univ _) fun h => hxy (h ▸ rfl)

open scoped Classical in
/-- A triple outside `A` with two good vertices completes a copy. -/
theorem two_good {θ b : ℕ} (hF : ¬ ContainsFP (q + 1) H) (hA : A.card + 1 = q)
    (hb : (Aᶜ.filter fun x => θ ≤ misAt H A x).card ≤ b)
    (hm : b + (q + 2) * θ + 1 < (Aᶜ).card) {x y z : V} (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : ({z, x, y} : Finset V) ∈ H)
    (hxg : misAt H A x < θ) (hyg : misAt H A y < θ) : False := by
  let T := Aᶜ.filter fun v => misAt H A v < θ ∧ Full H A x v ∧ Full H A y v ∧ v ≠ z
  have hTc : A.card * θ < T.card := by
    have h1 : Aᶜ ⊆ T ∪ (Aᶜ.filter fun x => θ ≤ misAt H A x) ∪ (Aᶜ.filter fun v => ¬ Full H A x v) ∪
        (Aᶜ.filter fun v => ¬ Full H A y v) ∪ {z} := by
      intro v hv
      simp only [T, mem_union, mem_filter, hv, true_and, mem_singleton]
      by_cases h1 : misAt H A v < θ
      · by_cases h2 : Full H A x v <;> by_cases h3 : Full H A y v <;> by_cases h4 : v = z <;>
          simp [h1, h2, h3, h4]
      · simp [not_lt.1 h1]
    have h2 : ∀ u, u ∉ A → misAt H A u < θ → (Aᶜ.filter fun v => ¬ Full H A u v).card ≤ θ := by
      intro u hu hug
      have h3 := nonfull_le (H := H) hu
      have h4 : {y ∈ ((Aᶜ : Finset V) : Set V) | ¬ Full H A u y} =
        ((Aᶜ.filter fun v => ¬ Full H A u v : Finset V) : Set V) := by ext; simp
      rw [h4, Set.ncard_coe_finset] at h3
      omega
    have h3 := card_le_card h1
    have c1 := card_union_le (T ∪ (Aᶜ.filter fun x => θ ≤ misAt H A x) ∪ (Aᶜ.filter fun v => ¬ Full H A x v) ∪
        (Aᶜ.filter fun v => ¬ Full H A y v)) {z}
    have c2 := card_union_le (T ∪ (Aᶜ.filter fun x => θ ≤ misAt H A x) ∪ (Aᶜ.filter fun v => ¬ Full H A x v))
        (Aᶜ.filter fun v => ¬ Full H A y v)
    have c3 := card_union_le (T ∪ (Aᶜ.filter fun x => θ ≤ misAt H A x)) (Aᶜ.filter fun v => ¬ Full H A x v)
    have c4 := card_union_le T (Aᶜ.filter fun x => θ ≤ misAt H A x)
    have c5 := h2 x hx hxg
    have c6 := h2 y hy hyg
    rw [card_singleton] at c1
    have c7 : (q + 2) * θ = A.card * θ + θ + θ + θ := by rw [← hA]; ring
    omega
  obtain ⟨Q, hQT, hQc, hQ⟩ := exists_full_clique (H := H) (A := A) (filter_subset _ _)
    (fun v hv => (mem_filter.1 hv).2.1) hTc
  have hQm : ∀ v ∈ Q, v ∉ A ∧ Full H A x v ∧ Full H A y v ∧ v ≠ z := fun v hv => by
    have := mem_filter.1 (hQT hv)
    exact ⟨mem_compl.1 this.1, this.2.2⟩
  have hbase : Realize (tl H) (insert x {y}) (insert z ∅) :=
    .cons (by simpa using hxy) (by simp)
      (fun v hv => by rw [mem_singleton.1 hv]; exact mem_tl.2 h) (.single y)
  have : Nonempty V := ⟨x⟩
  obtain ⟨g, hg, hgA⟩ := exists_injOn Q A hQc.le
  have hdis : Disjoint Q (insert x {y}) := by
    rw [disjoint_left]; intro v hv hv'
    obtain ⟨-, h1, h2, -⟩ := hQm v hv
    simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · exact h1.1 rfl
    · exact h2.1 rfl
  have hR := hbase.union Q g hg hdis (fun r hr h1 => by
      simp only [insert_empty_eq, mem_singleton] at h1
      exact hz (h1 ▸ hgA r hr)) (fun r hr v hv hvr => by
      rcases mem_union.1 hv with hv | hv
      · exact (hQ r hr v hv hvr.symm).2 (hgA r hr)
      · simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (hQm r hr).2.1.symm.2 (hgA r hr)
        · exact (hQm r hr).2.2.1.symm.2 (hgA r hr))
  refine hF (containsFP_of_realize hR ?_ ?_)
  · rw [disjoint_left]
    intro v hv hv'
    have hvA : v ∉ A := by
      rcases mem_union.1 hv with hv | hv
      · exact (hQm v hv).1
      · simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
    rcases mem_union.1 hv' with h1 | h1
    · exact hvA (image_subset_iff.2 hgA h1)
    · simp only [insert_empty_eq, mem_singleton] at h1
      subst h1
      rcases mem_union.1 hv with hv | hv
      · exact (hQm v hv).2.2.2 rfl
      · simp only [mem_insert, mem_singleton] at hv
        rcases hv with h | h
        · exact hxz h.symm
        · exact hyz h.symm
  · rw [card_union_of_disjoint hdis, hQc, card_pair hxy]; omega

/-- No pair outside `A` is in many triples outside `A`. -/
theorem codeg_le {θ b : ℕ} (hF : ¬ ContainsFP (q + 1) H) (hA : A.card + 1 = q)
    (hb : (Aᶜ.filter fun x => θ ≤ misAt H A x).card ≤ b) {x y : V} (hx : x ∉ A) (hy : y ∉ A)
    (hxy : x ≠ y) (hH : IsTripleSystem H) :
    (Aᶜ.filter fun z => ({y, x, z} : Finset V) ∈ H).card ≤ b + q * θ := by
  by_contra! hlt
  let T := Aᶜ.filter fun z => misAt H A z < θ ∧ ({y, x, z} : Finset V) ∈ H
  have hTc : q * θ < T.card := by
    have h1 : (Aᶜ.filter fun z => ({y, x, z} : Finset V) ∈ H) ⊆
        T ∪ (Aᶜ.filter fun x => θ ≤ misAt H A x) := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      simp only [T, mem_union, mem_filter, h1, h2, true_and, and_true]
      exact Nat.lt_or_ge _ _
    have := (card_le_card h1).trans (card_union_le _ _)
    omega
  obtain ⟨Q, hQT, hQc, hQ⟩ := exists_full_clique (H := H) (A := A) (filter_subset _ _)
    (fun v hv => (mem_filter.1 hv).2.1) hTc
  have hQm : ∀ v ∈ Q, v ∉ A ∧ ({y, x, v} : Finset V) ∈ H := fun v hv => by
    have := mem_filter.1 (hQT hv)
    exact ⟨mem_compl.1 this.1, this.2.2⟩
  have hne : ∀ v ∈ Q, v ≠ x ∧ v ≠ y := by
    intro v hv
    have h1 := hH _ (hQm v hv).2
    constructor <;> rintro rfl
    · rw [pair_eq_singleton] at h1
      exact absurd h1 (by have := card_le_two (a := y) (b := v); omega)
    · rw [insert_eq_of_mem (by simp)] at h1
      exact absurd h1 (by have := card_le_two (a := x) (b := v); omega)
  have hbase : Realize (tl H) Q A :=
    realize_sub (fun u hu v hv huv => (hQ u hu v hv huv).2) (by omega)
  have hR := Realize.cons (x := x) (c := y) (fun h => (hne x h).1 rfl) hy
    (fun v hv => mem_tl.2 (hQm v hv).2) hbase
  refine hF (containsFP_of_realize hR ?_ ?_)
  · rw [disjoint_left]
    intro v hv hv'
    rcases mem_insert.1 hv with rfl | hv <;> rcases mem_insert.1 hv' with h | hv'
    · exact hxy h
    · exact hx hv'
    · exact (hne v hv).2 h
    · exact (hQm v hv).1 hv'
  · rw [card_insert_of_notMem (fun h => (hne x h).1 rfl), hQc]

omit [Fintype V] in
theorem rot₁ (x y z : V) : ({z, x, y} : Finset V) = {x, y, z} := by ext v; simp; tauto

omit [Fintype V] in
theorem rot₂ (x y z : V) : ({y, x, z} : Finset V) = {x, y, z} := by ext v; simp; tauto

omit [Fintype V] in
theorem rot₃ (x y z : V) : ({x, y, z} : Finset V) = {z, y, x} := by ext v; simp; tauto

/-- Triples outside `A` have two bad vertices. -/
theorem two_bad {θ b : ℕ} (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H) (hA : A.card + 1 = q)
    (hb : (Aᶜ.filter fun x => θ ≤ misAt H A x).card ≤ b)
    (hm : b + (q + 2) * θ + 1 < (Aᶜ).card) {e : Finset V} (he : e ∈ H) (hd : Disjoint e A) :
    ∃ x ∈ Aᶜ.filter fun x => θ ≤ misAt H A x, ∃ y ∈ Aᶜ.filter fun x => θ ≤ misAt H A x,
      ∃ z ∈ Aᶜ, x ≠ y ∧ e = {y, x, z} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (hH e he)
  have hx : x ∉ A := disjoint_left.1 hd (by simp)
  have hy : y ∉ A := disjoint_left.1 hd (by simp)
  have hz : z ∉ A := disjoint_left.1 hd (by simp)
  have mB : ∀ {u}, u ∉ A → ¬ misAt H A u < θ → u ∈ Aᶜ.filter fun x => θ ≤ misAt H A x :=
    fun h h' => mem_filter.2 ⟨mem_compl.2 h, not_lt.1 h'⟩
  by_cases gx : misAt H A x < θ <;> by_cases gy : misAt H A y < θ
  · exact (two_good hF hA hb hm hx hy hz hxy hxz hyz (by rw [rot₁]; exact he) gx gy).elim
  · by_cases gz : misAt H A z < θ
    · exact (two_good hF hA hb hm hx hz hy hxz hxy hyz.symm (by rw [rot₂]; exact he) gx gz).elim
    · exact ⟨y, mB hy gy, z, mB hz gz, x, mem_compl.2 hx, hyz, rot₃ x y z⟩
  · by_cases gz : misAt H A z < θ
    · exact (two_good hF hA hb hm hy hz hx hyz hxy.symm hxz.symm he gy gz).elim
    · exact ⟨x, mB hx gx, z, mB hz gz, y, mem_compl.2 hy, hxz, (rot₁ x y z).symm⟩
  · exact ⟨x, mB hx gx, y, mB hy gy, z, mem_compl.2 hz, hxy, (rot₂ x y z).symm⟩

theorem fewer_core {θ θ₂ b b₂ l : ℕ} (hH : IsTripleSystem H) (hF : ¬ ContainsFP (q + 1) H)
    (hA : A.card + 1 = q) (hl : (H.filter fun e => Disjoint e A).card ≤ l)
    (hbig : (coverSys A).card ≤ H.card) (hθ : 0 < θ) (hθ₂ : 0 < θ₂) (h1 : 3 * l ≤ b * θ)
    (h2 : 3 * l ≤ b₂ * θ₂) (hm : b + (q + 2) * θ + 1 < (Aᶜ).card)
    (h3 : b ^ 2 * (b₂ + q * θ₂) < θ) : H ⊆ coverSys A := by
  have hlow : (H.filter fun e => Disjoint e A) = H \ coverSys A := by
    ext e
    simp only [mem_filter, mem_sdiff, mem_coverSys]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h''.2 h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by by_contra h''; exact h' ⟨hH e h, h''⟩⟩
  have hmis : (coverSys A \ H).card ≤ (H \ coverSys A).card := by
    have a1 := card_sdiff_add_card_inter (coverSys A) H
    have a2 := card_sdiff_add_card_inter H (coverSys A)
    rw [inter_comm] at a2; omega
  have hmis' : (coverSys A \ H).card ≤ l := hmis.trans (hlow ▸ hl)
  have hb := bad_card hθ hmis' h1
  have hb₂ := bad_card hθ₂ hmis' h2
  set Bd := Aᶜ.filter fun x => θ ≤ misAt H A x with hBd
  -- triples outside `A` have two bad vertices
  have key : ∀ e ∈ H \ coverSys A, ∃ x ∈ Bd, ∃ y ∈ Bd, ∃ z ∈ Aᶜ, x ≠ y ∧ e = {y, x, z} := by
    intro e he
    rw [← hlow] at he
    obtain ⟨he, hd⟩ := mem_filter.1 he
    exact two_bad hH hF hA hb hm he hd
  have hsmall : (H \ coverSys A).card ≤ b ^ 2 * (b₂ + q * θ₂) := by
    have h4 : H \ coverSys A ⊆ ((Bd ×ˢ Bd).filter fun u => u.1 ≠ u.2).biUnion fun u =>
        (Aᶜ.filter fun z => ({u.2, u.1, z} : Finset V) ∈ H).image fun z => {u.2, u.1, z} := by
      intro e he
      obtain ⟨x, hx, y, hy, z, hz, hxy, rfl⟩ := key e he
      refine mem_biUnion.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩, mem_image.2 ⟨z, ?_, rfl⟩⟩
      exact mem_filter.2 ⟨hz, (mem_sdiff.1 he).1⟩
    refine (card_le_card h4).trans ((card_biUnion_le_card_mul _ _ (b₂ + q * θ₂) fun u hu => ?_).trans ?_)
    · obtain ⟨hu, hne⟩ := mem_filter.1 hu
      obtain ⟨hu1, hu2⟩ := mem_product.1 hu
      exact card_image_le.trans (codeg_le hF hA hb₂ (mem_compl.1 (mem_filter.1 hu1).1)
        (mem_compl.1 (mem_filter.1 hu2).1) hne hH)
    · refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
      rw [card_product, sq]; exact Nat.mul_le_mul hb hb
  have hBd0 : Bd = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have h4 := (mem_filter.1 hx).2
    have h5 : misAt H A x ≤ (coverSys A \ H).card := card_filter_le _ _
    omega
  intro e he
  by_contra hno
  obtain ⟨x, hx, -⟩ := key e (mem_sdiff.2 ⟨he, hno⟩)
  rw [hBd0] at hx; simp at hx

/-- For `s = q` and large `n`, a system at least as large as `U_{q-1}(n)`, all but `K n` of whose
triples meet `q - 1` given vertices, is contained in `U_{q-1}(n)`. -/
theorem exists_fewer (q K : ℕ) (hq : 2 ≤ q) : ∃ n₀ : ℕ, ∀ (V : Type*) [DecidableEq V] [Fintype V],
    n₀ ≤ Fintype.card V → ∀ (H : Finset (Finset V)) (A : Finset V), IsTripleSystem H →
      ¬ ContainsFP (q + 1) H → A.card + 1 = q →
      (H.filter fun e => Disjoint e A).card ≤ K * Fintype.card V → (coverSys A).card ≤ H.card →
      H ⊆ coverSys A := by
  set b := 48 * K * q + 1 with hb
  set M := 64 * q ^ 2 * b ^ 2 with hM
  set b₂ := 6 * K * M with hb₂
  have hbpos : 0 < b := by omega
  have hMpos : 0 < M := by positivity
  refine ⟨M + 64 * q * (b ^ 2 * b₂ + 1) + 8 * (b + q + 1), fun V _ _ hV H A hH hF hA hl hbig => ?_⟩
  set n := Fintype.card V
  have hAc : (Aᶜ).card + q = n + 1 := by
    rw [card_compl]; have := card_le_univ A; omega
  have n1 : 64 * q * (b ^ 2 * b₂ + 1) ≤ n := by omega
  have n2 : M ≤ n := by omega
  have hq8 : 0 < 8 * q := by omega
  have t1 := Nat.div_add_mod n (8 * q)
  have t2 := Nat.mod_lt n hq8
  have t3 := Nat.div_add_mod n M
  have t4 := Nat.mod_lt n hMpos
  set θ := n / (8 * q)
  set θ₂ := n / M
  have n3 : 8 * q ≤ n := by nlinarith [Nat.zero_le (b ^ 2 * b₂)]
  have hθ : 0 < θ := Nat.div_pos n3 hq8
  have hθ₂ : 0 < θ₂ := Nat.div_pos n2 hMpos
  have n4 : n ≤ 16 * q * θ := by nlinarith
  have n5 : n ≤ 2 * M * θ₂ := by nlinarith
  refine fewer_core hH hF hA hl hbig hθ hθ₂ (b := b) (b₂ := b₂) ?_ ?_ ?_ ?_
  · calc 3 * (K * n) ≤ 3 * (K * (16 * q * θ)) := by gcongr
      _ = 48 * K * q * θ := by ring
      _ ≤ b * θ := Nat.mul_le_mul_right _ (by omega)
  · calc 3 * (K * n) ≤ 3 * (K * (2 * M * θ₂)) := by gcongr
      _ = b₂ * θ₂ := by rw [hb₂]; ring
  · have h1 : (q + 2) * θ ≤ 2 * q * θ := Nat.mul_le_mul_right _ (by omega)
    have h2 : 4 * (2 * q * θ) = 8 * q * θ := by ring
    omega
  · -- `b² b₂ ≤ n / (64 q)` and `b² q θ₂ ≤ n / (64 q)`
    have h1 : 64 * q * (b ^ 2 * (q * θ₂)) ≤ n := by
      calc 64 * q * (b ^ 2 * (q * θ₂)) = M * θ₂ := by rw [hM]; ring
        _ ≤ n := by omega
    have h2 : 64 * q * (b ^ 2 * (b₂ + q * θ₂)) + 64 * q ≤ 2 * n := by
      have : 64 * q * (b ^ 2 * (b₂ + q * θ₂)) + 64 * q =
        64 * q * (b ^ 2 * b₂ + 1) + 64 * q * (b ^ 2 * (q * θ₂)) := by ring
      omega
    have h3 : 64 * q * (b ^ 2 * (b₂ + q * θ₂)) + 64 * q ≤ 64 * q * θ := by
      have : 64 * q * θ = 4 * (16 * q * θ) := by ring
      omega
    have h4 : 64 * q * (b ^ 2 * (b₂ + q * θ₂) + 1) ≤ 64 * q * θ := by linarith
    exact Nat.le_of_mul_le_mul_left h4 (by omega)

end OrderedStarCliques
