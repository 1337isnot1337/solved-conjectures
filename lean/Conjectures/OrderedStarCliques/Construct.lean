import Conjectures.OrderedStarCliques.Triples
import Conjectures.OrderedStarCliques.Model
import Mathlib.Data.Int.CardIntervalMod

/-!
# The extremal triple systems
-/

namespace OrderedStarCliques

open Finset FullStarMatching

variable {V : Type*} [DecidableEq V]

theorem matchingLE_of_cover {s : ℕ} {H : Finset (Finset V)} {A : Finset V} (hA : A.card ≤ s)
    (h : ∀ e ∈ H, ¬ Disjoint e A) : MatchingLE s H := by
  intro M hM hd
  have h1 : ∀ e ∈ M, ∃ a ∈ A, a ∈ e := fun e he => by
    obtain ⟨a, h1, h2⟩ := not_disjoint_iff.1 (h e (mem_powerset.1 hM he)); exact ⟨a, h2, h1⟩
  refine le_trans ?_ hA
  rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  have : Nonempty V := ⟨(h1 e₀ he₀).choose⟩
  choose! f hf using h1
  refine card_le_card_of_injOn f (fun e he => (hf e he).1) fun e he e' he' hee => ?_
  by_contra hne
  exact disjoint_left.1 (hd e he e' he' hne) (hf e he).2 (hee ▸ (hf e' he').2)

section
variable [Fintype V]

/-- `U_a(n)`: all triples meeting `A`. -/
def coverSys (A : Finset V) : Finset (Finset V) :=
  (univ.powersetCard 3).filter fun e => ¬ Disjoint e A

theorem mem_coverSys {A e : Finset V} : e ∈ coverSys A ↔ e.card = 3 ∧ ¬ Disjoint e A := by
  simp [coverSys]

theorem card_coverSys (A : Finset V) : (coverSys A).card =
    (Fintype.card V).choose 3 - (Fintype.card V - A.card).choose 3 := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V).powersetCard 3)
    (fun e => Disjoint e A)
  have h2 : ((univ : Finset V).powersetCard 3).filter (fun e => Disjoint e A) = Aᶜ.powersetCard 3 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [subset_compl_iff_disjoint_right, and_comm]
  rw [h2, card_powersetCard, card_powersetCard, card_univ, card_compl] at h1
  change (filter (fun e => ¬ Disjoint e A) _).card = _
  omega

/-- A copy of `F_{P,q+1}` cannot be covered by fewer than `q` vertices. -/
theorem coverSys_free {q : ℕ} {A : Finset V} (hA : A.card < q) :
    ¬ ContainsFP (q + 1) (coverSys A) := by
  rintro ⟨w, b, hw, hb, hd, h⟩
  let U : Finset (Fin (q + 1)) := univ.filter fun j => w j ∉ A
  by_cases hU : U.Nonempty
  · let m := U.max' hU
    have hm : w m ∉ A := (mem_filter.1 (U.max'_mem hU)).2
    let b' : Fin (q + 1) → V := fun i => if hi : i.val < q then b ⟨i.val, hi⟩ else w i
    have key : ∀ i ∈ univ.erase m, (if w i ∈ A then w i else b' i) ∈ A := by
      intro i hi
      split_ifs with h1
      · exact h1
      · have h2 : i < m := lt_of_le_of_ne (U.le_max' i (mem_filter.2 ⟨mem_univ _, h1⟩))
          (ne_of_mem_erase hi)
        have h3 : i.val < q := by have := m.2; have : i.val < m.val := h2; omega
        obtain ⟨-, h4⟩ := mem_coverSys.1 (h ⟨i.val, h3⟩ m h2)
        obtain ⟨z, hz, hzA⟩ := not_disjoint_iff.1 h4
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · simp only [b', h3, dite_true]; exact hzA
        · exact absurd hzA h1
        · exact absurd hzA hm
    have hinj : Set.InjOn (fun i => if w i ∈ A then w i else b' i) (univ.erase m : Finset _) := by
      have hlt : ∀ i ∈ univ.erase m, w i ∉ A → i.val < q := by
        intro i hi h1
        have h2 : i < m := lt_of_le_of_ne (U.le_max' i (mem_filter.2 ⟨mem_univ _, h1⟩))
          (ne_of_mem_erase hi)
        have := m.2; have : i.val < m.val := h2; omega
      intro i hi j hj hij
      simp only at hij
      split_ifs at hij with h1 h2 h2
      · exact hw hij
      · simp only [b', hlt j hj h2, dite_true] at hij; exact absurd hij.symm (hd _ _)
      · simp only [b', hlt i hi h1, dite_true] at hij; exact absurd hij (hd _ _)
      · simp only [b', hlt i hi h1, hlt j hj h2, dite_true] at hij
        have := congrArg Fin.val (hb hij)
        exact Fin.ext this
    have := card_le_card_of_injOn _ key hinj
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  · have h1 : ∀ j, w j ∈ A := by
      intro j; by_contra h; exact hU ⟨j, mem_filter.2 ⟨mem_univ _, h⟩⟩
    have := card_le_card_of_injOn (s := univ) w (fun j _ => h1 j) hw.injOn
    rw [card_univ, Fintype.card_fin] at this; omega

theorem coverSys_admissible {s q : ℕ} {A : Finset V} (hA : A.card < q) (hAs : A.card ≤ s) :
    PAdmissible s q (coverSys A) :=
  ⟨fun _ he => (mem_coverSys.1 he).1, coverSys_free hA,
    matchingLE_of_cover hAs fun _ he => (mem_coverSys.1 he).2⟩

/-- The system `H₀` on `A` together with all triples having one vertex in `A` and two vertices
in different parts outside `A`. -/
def bigSys {q : ℕ} (A : Finset V) (p : V → Fin q) (H₀ : Finset (Finset V)) : Finset (Finset V) :=
  H₀ ∪ (univ.powersetCard 3).filter fun e => (e ∩ A).card = 1 ∧
    ∀ x ∈ e \ A, ∀ y ∈ e \ A, x ≠ y → p x ≠ p y

variable {q : ℕ} {A : Finset V} {p : V → Fin q} {H₀ : Finset (Finset V)}

theorem mem_bigSys {e : Finset V} : e ∈ bigSys A p H₀ ↔ e ∈ H₀ ∨ (e.card = 3 ∧ (e ∩ A).card = 1 ∧
    ∀ x ∈ e \ A, ∀ y ∈ e \ A, x ≠ y → p x ≠ p y) := by
  simp [bigSys]

theorem bigSys_triple (h0 : IsTripleSystem H₀) : IsTripleSystem (bigSys A p H₀) := by
  intro e he
  rcases mem_bigSys.1 he with h | h
  · exact h0 e h
  · exact h.1

/-- The three possible positions of a triple of `bigSys`. -/
theorem bigSys_cases (hA : ∀ e ∈ H₀, e ⊆ A) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ({x, y, z} : Finset V) ∈ bigSys A p H₀) :
    (x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ ({x, y, z} : Finset V) ∈ H₀) ∨
    (x ∈ A ∧ y ∉ A ∧ z ∉ A ∧ p y ≠ p z) ∨ (x ∉ A ∧ y ∈ A ∧ z ∉ A ∧ p x ≠ p z) ∨
    (x ∉ A ∧ y ∉ A ∧ z ∈ A ∧ p x ≠ p y) := by
  rcases mem_bigSys.1 h with h | ⟨-, h1, h2⟩
  · have := hA _ h
    exact Or.inl ⟨this (by simp), this (by simp), this (by simp), h⟩
  · have hc : (({x, y, z} : Finset V) ∩ A).card = (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) +
        (if z ∈ A then 1 else 0) := by
      rw [← filter_mem_eq_inter, card_filter, sum_insert (by simp [hxy, hxz]), sum_pair hyz]
      ring
    rw [hc] at h1
    by_cases a1 : x ∈ A <;> by_cases a2 : y ∈ A <;> by_cases a3 : z ∈ A <;>
      simp only [a1, a2, a3, ite_true, ite_false] at h1 <;> try omega
    · exact Or.inr (Or.inl ⟨a1, a2, a3, h2 y (by simp [a2]) z (by simp [a3]) hyz⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, h2 x (by simp [a1]) z (by simp [a3]) hxz⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a1, a2, a3, h2 x (by simp [a1]) y (by simp [a2]) hxy⟩))

theorem bigSys_free (hq : 2 ≤ q) (hA : ∀ e ∈ H₀, e ⊆ A) (hF : ¬ ContainsFP q H₀) :
    ¬ ContainsFP (q + 1) (bigSys A p H₀) := by
  rintro ⟨w, b, hw, hb, hd, h⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  let b' : Fin (r + 1) → V := b
  have h' : ∀ (i : Fin (r + 1)) (j : Fin (r + 2)), i.castSucc < j →
      ({b' i, w i.castSucc, w j} : Finset V) ∈ bigSys A p H₀ := fun i j hij => h i j hij
  have cs := fun (i : Fin (r + 1)) (j : Fin (r + 2)) (hij : i.castSucc < j) =>
    bigSys_cases hA (hd i i.castSucc) (hd i j) (fun e => hij.ne (hw e)) (h' i j hij)
  have h0 := fun j : Fin (r + 1) => cs 0 j.succ (Fin.succ_pos j)
  simp only [Fin.castSucc_zero] at h0
  by_cases hs : w 1 ∈ A
  · -- the last vertices form a smaller copy inside `A`
    have hall : ∀ j : Fin (r + 1), w j.succ ∈ A := by
      intro j
      have h1 := h0 0
      have h2 := h0 j
      rw [show (0 : Fin (r + 1)).succ = 1 from rfl] at h1
      tauto
    refine hF ⟨fun j => w j.succ, fun i => b' ⟨i.val + 1, by omega⟩, fun i j hij => ?_,
      fun i j hij => ?_, fun i j => hd _ _, fun i j hij => ?_⟩
    · exact Fin.succ_injective _ (hw hij)
    · have := congrArg Fin.val (hb hij); simp only at this; exact Fin.ext (by omega)
    · have hlt : (⟨i.val + 1, by omega⟩ : Fin (r + 1)).castSucc < j.succ :=
        Nat.succ_lt_succ hij
      have h1 := cs ⟨i.val + 1, by omega⟩ j.succ hlt
      have h2 : w (⟨i.val + 1, by omega⟩ : Fin (r + 1)).castSucc ∈ A := hall ⟨i.val, by omega⟩
      have h3 := hall j
      rcases h1 with h1 | h1 | h1 | h1
      · exact h1.2.2.2
      · exact absurd h2 h1.2.1
      · exact absurd h3 h1.2.2.1
      · exact absurd h2 h1.2.1
  · -- too many different parts
    have hall : ∀ j : Fin (r + 1), w j.succ ∉ A := by
      intro j
      have h1 := h0 0
      have h2 := h0 j
      rw [show (0 : Fin (r + 1)).succ = 1 from rfl] at h1
      tauto
    obtain ⟨z, hz⟩ : ∃ z, ∀ j : Fin (r + 1), p z ≠ p (w j.succ) := by
      by_cases h1 : b' 0 ∈ A
      · refine ⟨w 0, fun j => ?_⟩
        have h2 := h0 j; have h3 := hall j; tauto
      · refine ⟨b' 0, fun j => ?_⟩
        have h2 := h0 j; have h3 := hall j; tauto
    have hinj : Function.Injective fun j : Fin (r + 1) => p (w j.succ) := by
      have hlt : ∀ i j : Fin (r + 1), i < j → p (w i.succ) ≠ p (w j.succ) := by
        intro i j hij
        have hi : i.val + 1 < r + 1 := by have := j.2; have : i.val < j.val := hij; omega
        have h1 := cs ⟨i.val + 1, hi⟩ j.succ (Nat.succ_lt_succ hij)
        have h2 : w (⟨i.val + 1, hi⟩ : Fin (r + 1)).castSucc ∉ A := hall i
        have h3 := hall j
        have h4 : (⟨i.val + 1, hi⟩ : Fin (r + 1)).castSucc = i.succ := rfl
        rw [h4] at h1 h2
        tauto
      intro i j hij
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd hij (hlt i j h1)
      · exact h1
      · exact absurd hij.symm (hlt j i h1)
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hinj) (p z)
    exact hz j hj.symm

theorem bigSys_cover (hA : ∀ e ∈ H₀, e ⊆ A) (h0 : IsTripleSystem H₀) :
    ∀ e ∈ bigSys A p H₀, ¬ Disjoint e A := by
  intro e he hd
  rcases mem_bigSys.1 he with h | h
  · have h1 := h0 e h
    rw [disjoint_iff_inter_eq_empty, inter_eq_left.2 (hA e h)] at hd
    rw [hd] at h1; simp at h1
  · rw [disjoint_iff_inter_eq_empty] at hd
    rw [hd] at h; simp at h

theorem bigSys_admissible {s : ℕ} (hq : 2 ≤ q) (hAs : A.card ≤ s) (h0 : IsTripleSystem H₀)
    (hA : ∀ e ∈ H₀, e ⊆ A) (hF : ¬ ContainsFP q H₀) : PAdmissible s q (bigSys A p H₀) :=
  ⟨bigSys_triple h0, bigSys_free hq hA hF, matchingLE_of_cover hAs (bigSys_cover hA h0)⟩

theorem one_le_card (H : Finset (Finset V)) (A : Finset V) :
    totalEdges (lk H A Aᶜ) ≤ (H.filter fun e => (e ∩ A).card = 1).card := by
  classical
  let F : Finset (Σ _ : A, Sym2 (Aᶜ : Finset V)) := univ.sigma fun c => (lk H A Aᶜ c).edgeFinset
  have hF : F.card = totalEdges (lk H A Aᶜ) := by
    rw [card_sigma, totalEdges]; exact sum_congr rfl fun c _ => (ncard_edgeSet _).symm
  rw [← hF]
  let g : (Σ _ : A, Sym2 (Aᶜ : Finset V)) → Finset V := fun z =>
    insert z.1.1 (univ.filter fun x : V => ∃ y ∈ z.2, y.1 = x)
  have hin : ∀ z, g z ∩ A = {z.1.1} := by
    intro z; ext v
    simp only [g, mem_inter, mem_insert, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h | ⟨y, -, rfl⟩, h2⟩
      · exact h
      · exact absurd h2 (mem_compl.1 y.2)
    · rintro rfl; exact ⟨Or.inl rfl, z.1.2⟩
  have hout : ∀ z, g z \ A = univ.filter fun x : V => ∃ y ∈ z.2, y.1 = x := by
    intro z; ext v
    simp only [g, mem_sdiff, mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact absurd (h ▸ z.1.2) h2
      · exact h
    · rintro ⟨y, hy, rfl⟩; exact ⟨Or.inr ⟨y, hy, rfl⟩, mem_compl.1 y.2⟩
  refine card_le_card_of_injOn g ?_ ?_
  · rintro ⟨c, z⟩ hz
    have hz' : z ∈ (lk H A Aᶜ c).edgeFinset := (mem_sigma.1 hz).2
    refine mem_filter.2 ⟨?_, by rw [hin]; simp⟩
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz'
      have : g ⟨c, s(x, y)⟩ = {c.1, x.1, y.1} := by
        simp only [g]; congr 1; ext v; simp [eq_comm]
      rw [this]; exact hz'.2
  · rintro ⟨c, z⟩ - ⟨c', z'⟩ - h
    have h1 := hin ⟨c, z⟩
    rw [h, hin] at h1
    have hc : c' = c := Subtype.ext (singleton_injective h1)
    subst hc
    have h2 := hout ⟨c', z⟩
    rw [h, hout] at h2
    congr 1
    ext y
    have h3 := congrArg (y.1 ∈ ·) h2
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff, Subtype.coe_inj, exists_eq_right] at h3
    exact h3.symm

theorem le_card_bigSys (hA : ∀ e ∈ H₀, e ⊆ A) (h0 : IsTripleSystem H₀) :
    H₀.card + totalEdges (lk (bigSys A p H₀) A Aᶜ) ≤ (bigSys A p H₀).card := by
  refine (Nat.add_le_add_left (one_le_card _ _) _).trans ?_
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset subset_union_left (filter_subset _ _))
  · rw [disjoint_left]
    intro e he he'
    have h1 := (mem_filter.1 he').2
    rw [inter_eq_left.2 (hA e he), h0 e he] at h1
    omega

theorem lk_bigSys_adj (hA : ∀ e ∈ H₀, e ⊆ A) (c : A) (x y : (Aᶜ : Finset V)) :
    (lk (bigSys A p H₀) A Aᶜ c).Adj x y ↔ p x ≠ p y := by
  have hx := mem_compl.1 x.2
  have hy := mem_compl.1 y.2
  have hcx : c.1 ≠ x.1 := fun h => hx (h ▸ c.2)
  have hcy : c.1 ≠ y.1 := fun h => hy (h ▸ c.2)
  change x ≠ y ∧ _ ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := bigSys_cases hA hcx hcy (fun h => h1 (Subtype.ext h)) h2
    have := c.2
    tauto
  · intro h
    have hxy : x.1 ≠ y.1 := fun h' => h (by rw [h'])
    refine ⟨fun h' => h (by rw [h']), mem_bigSys.2 (Or.inr ⟨card_eq_three.2 ⟨_, _, _, hcx, hcy, hxy, rfl⟩,
      ?_, ?_⟩)⟩
    · rw [insert_inter_of_mem c.2, insert_inter_of_notMem hx, singleton_inter_of_notMem hy]; simp
    · intro u hu v hv huv
      simp only [mem_sdiff, mem_insert, mem_singleton] at hu hv
      obtain ⟨rfl | rfl | rfl, hu⟩ := hu
      · exact absurd c.2 hu
      · obtain ⟨rfl | rfl | rfl, hv⟩ := hv
        · exact absurd c.2 hv
        · exact absurd rfl huv
        · exact h
      · obtain ⟨rfl | rfl | rfl, hv⟩ := hv
        · exact absurd c.2 hv
        · exact h.symm
        · exact absurd rfl huv

end

/-! ### Balanced complete multipartite graphs -/

section balanced
variable {W : Type*} [Fintype W]

/-- A balanced complete `q`-partite graph has `t(n, q)` edges. -/
theorem ncard_of_balanced {q : ℕ} (hq : 1 ≤ q) {p : W → Fin q} (hp : Balanced p)
    {G : SimpleGraph W} (hG : ∀ x y, G.Adj x y ↔ p x ≠ p y) :
    G.edgeSet.ncard = SimpleGraph.turanNumber (Fintype.card W) q := by
  classical
  set n := Fintype.card W
  let a : Fin q → ℕ := fun j => (univ.filter fun x => p x = j).card
  have hsum : ∑ j, a j = n := by
    rw [← card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    exact card_univ
  have h1 : 2 * G.edgeSet.ncard + ∑ j, a j ^ 2 = n ^ 2 := by
    have e1 : ∑ j, a j ^ 2 = ∑ x, a (p x) := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := p) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl (g := fun _ => a j) fun x hx => by rw [(mem_filter.1 hx).2], sum_const,
        smul_eq_mul, sq]
    rw [two_mul_edges, e1, ← sum_add_distrib]
    have : ∀ x ∈ (univ : Finset W), (∑ y, if G.Adj x y then 1 else 0) + a (p x) = n := by
      intro x _
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun y => p y = p x)
      rw [card_univ] at h2
      have h3 : (univ.filter fun y => G.Adj x y) = univ.filter fun y => ¬ p y = p x :=
        filter_congr fun y _ => (hG x y).trans ne_comm
      rw [← card_filter, h3]
      change _ + (univ.filter fun y => p y = p x).card = n
      omega
    rw [sum_congr rfl this]; simp [n, sq]
  have h2 := two_mul_turan hq n
  -- the sizes are `m` and `m + 1`
  obtain ⟨j₀, -, hmin⟩ := (univ : Finset (Fin q)).exists_min_image a ⟨⟨0, hq⟩, mem_univ _⟩
  set m := a j₀
  let S := univ.filter fun j => a j ≠ m
  have ha : ∀ j, a j = m + if a j ≠ m then 1 else 0 := by
    intro j
    have h3 : m ≤ a j := hmin j (mem_univ _)
    have h4 : a j ≤ m + 1 := hp j j₀
    split_ifs <;> omega
  have hS : S.card < q := by
    have : S ⊆ univ.erase j₀ := fun j hj => mem_erase.2 ⟨by
      rintro rfl; exact (mem_filter.1 hj).2 rfl, mem_univ _⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this; omega
  have hn : n = q * m + S.card := by
    rw [← hsum, sum_congr rfl fun j _ => ha j, sum_add_distrib, ← card_filter]; simp [S]
  have hsq : ∑ j, a j ^ 2 = q * m ^ 2 + (2 * m + 1) * S.card := by
    have : ∀ j, a j ^ 2 = m ^ 2 + (2 * m + 1) * if a j ≠ m then 1 else 0 := by
      intro j
      conv_lhs => rw [ha j]
      split_ifs <;> ring
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, ← card_filter]; simp [S]
  have hmod : n % q = S.card := by rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hS]
  rw [phi, hmod] at h2
  obtain ⟨u, hu⟩ : ∃ u, q = S.card + u := ⟨q - S.card, by omega⟩
  have hu' : q - S.card = u := by omega
  rw [hu'] at h2
  rw [hsq] at h1
  have h3 : 2 * q * G.edgeSet.ncard = 2 * q * SimpleGraph.turanNumber n q := by
    have e1 : 2 * q * G.edgeSet.ncard + q * (q * m ^ 2 + (2 * m + 1) * S.card) = q * n ^ 2 := by
      rw [← h1]; ring
    have e2 : q * (q * m ^ 2 + (2 * m + 1) * S.card) = n ^ 2 + S.card * u := by
      rw [hn]
      generalize S.card = c at hu ⊢
      subst hu; ring
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h3

/-- A Turán graph comes from a balanced partition. -/
theorem exists_balanced_of_iso {q : ℕ} (hq : 1 ≤ q) {G : SimpleGraph W}
    (e : G ≃g SimpleGraph.turanGraph (Fintype.card W) q) :
    ∃ p : W → Fin q, Balanced p ∧ ∀ x y, G.Adj x y ↔ p x ≠ p y := by
  classical
  refine ⟨fun x => ⟨(e x).val % q, Nat.mod_lt _ hq⟩, ?_, fun x y => ?_⟩
  · have key : ∀ a : Fin q, (univ.filter fun x => (⟨(e x).val % q, Nat.mod_lt _ hq⟩ : Fin q) = a).card =
        Fintype.card W / q + if a.val < Fintype.card W % q then 1 else 0 := by
      intro a
      have h1 := Nat.count_modEq_card (Fintype.card W) hq a.val
      rw [Nat.mod_eq_of_lt a.2] at h1
      rw [← h1, Nat.count_eq_card_filter_range]
      refine card_bij (fun x _ => (e x).val) ?_ ?_ ?_
      · intro x hx
        have := congrArg Fin.val (mem_filter.1 hx).2
        simp only at this
        refine mem_filter.2 ⟨mem_range.2 (e x).2, ?_⟩
        rw [Nat.ModEq, this, Nat.mod_eq_of_lt a.2]
      · intro x _ y _ h; exact e.injective (Fin.ext h)
      · intro i hi
        obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
        refine ⟨e.symm ⟨i, mem_range.1 hi1⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt a.2] at hi2
        exact Fin.ext (by simpa using hi2)
    intro a b
    rw [key, key]; split_ifs <;> omega
  · rw [← e.map_adj_iff, SimpleGraph.turanGraph_adj]
    exact not_congr (Fin.mk.injEq ..).to_iff.symm

end balanced

end OrderedStarCliques
