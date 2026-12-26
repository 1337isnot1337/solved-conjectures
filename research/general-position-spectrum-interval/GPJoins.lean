import GPClones

/-! # Orientation spectra of joins and complete multipartite graphs

Theorems join_interval and large_join_interval give interpolation for
joins with an independent set. Theorem traceable_spectrum identifies the
exact range in the spanning-path case. Theorem multipartite_interval
applies to any finite complete multipartite graph presented by its partition map. -/

/-! A greedy Hamilton order for a balanced complete multipartite graph. -/
namespace GPInterval
open Finset

variable {V ι : Type*} [DecidableEq ι]

/-- A strict majority must go first. Without one, any allowed first vertex works. -/
private theorem choose_first (p : V → ι) (s : Finset V) (prev : Option ι)
    (hs : s.Nonempty)
    (avoid : ∀ i, prev = some i → 2 * (s.filter (fun v => p v = i)).card ≤ s.card) :
    ∃ x ∈ s, prev ≠ some (p x) ∧
      ∀ i, p x ≠ i → 2 * (s.filter (fun v => p v = i)).card ≤ s.card := by
  by_cases major : ∃ i, s.card < 2 * (s.filter (fun v => p v = i)).card
  · obtain ⟨i, hi⟩ := major
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (s.filter (fun v => p v = i)).card by omega)
    obtain ⟨hxs, rfl⟩ := mem_filter.mp hx
    refine ⟨x, hxs, fun h => hi.not_ge (avoid _ h), ?_⟩
    intro j hj
    have hsub : s.filter (fun v => p v = j) ⊆ s.filter (fun v => ¬ p v = p x) := by
      intro v hv
      obtain ⟨h, e⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨h, fun e' => hj (e'.symm.trans e)⟩
    have := card_le_card hsub
    have := card_filter_add_card_filter_not (s := s) (fun v => p v = p x)
    omega
  · push Not at major
    have allowed : ∃ x ∈ s, prev ≠ some (p x) := by
      by_contra! all
      obtain ⟨x, hx⟩ := hs
      have h := avoid _ (all x hx)
      rw [filter_true_of_mem (fun v hv => Option.some.inj ((all v hv).symm.trans (all x hx)))] at h
      have := card_pos.mpr (show s.Nonempty from ⟨x, hx⟩)
      omega
    obtain ⟨x, hx, hx'⟩ := allowed
    exact ⟨x, hx, hx', fun i _ => major i⟩

/-- The optional previous colour has the stronger bound needed to avoid it at the start. -/
private theorem order_avoiding (p : V → ι) (s : Finset V) (prev : Option ι)
    (bal : ∀ i, 2 * (s.filter (fun v => p v = i)).card ≤ s.card + 1)
    (avoid : ∀ i, prev = some i → 2 * (s.filter (fun v => p v = i)).card ≤ s.card) :
    ∃ r, PathOrder (fun u v => p u ≠ p v) s r ∧
      ∀ v ∈ s, r v = 0 → prev ≠ some (p v) := by
  classical
  induction s using Finset.strongInductionOn generalizing prev with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by constructor <;> simp, by simp⟩
    obtain ⟨x, hx, ha, ho⟩ := choose_first p s prev hs avoid
    have size := card_erase_add_one hx
    have small : 2 * ((s.erase x).filter (fun v => p v = p x)).card ≤ (s.erase x).card := by
      rw [filter_erase]
      have := card_erase_add_one (mem_filter.mpr ⟨hx, rfl⟩ :
        x ∈ s.filter (fun v => p v = p x))
      have := bal (p x)
      omega
    have rem (i : ι) : 2 * ((s.erase x).filter (fun v => p v = i)).card ≤
        (s.erase x).card + 1 := by
      by_cases h : p x = i
      · subst i
        omega
      rw [filter_erase, erase_eq_of_notMem (by simp [h]), size]
      exact ho i h
    obtain ⟨r, path, first⟩ := ih (s.erase x) (erase_ssubset hx) (some (p x)) rem
      (fun i h => by rw [← Option.some.inj h]; exact small)
    refine ⟨fun v => if v = x then 0 else r v + 1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v hv
      by_cases h : v = x
      · rw [ite_eq_left h]
        exact card_pos.mpr hs
      rw [ite_eq_right h]
      have := path.lt v (mem_erase_of_ne_of_mem h hv)
      omega
    · intro j hj
      cases j with
      | zero => exact ⟨x, hx, ite_eq_left rfl⟩
      | succ k =>
        obtain ⟨v, hv, e⟩ := path.onto k (by omega)
        obtain ⟨h, h'⟩ := mem_erase.mp hv
        exact ⟨v, h', by rw [ite_eq_right h, e]⟩
    · intro u hu v hv e
      by_cases h : u = x <;> by_cases k : v = x <;> simp [h, k] at e ⊢
      exact path.inj _ (mem_erase_of_ne_of_mem h hu) _ (mem_erase_of_ne_of_mem k hv) e
    · intro u hu v hv e
      by_cases k : v = x
      · simp [k] at e
      have hv' := mem_erase_of_ne_of_mem k hv
      rw [ite_eq_right k, Nat.add_right_cancel_iff] at e
      by_cases h : u = x
      · subst u
        rw [ite_eq_left rfl] at e
        simpa only [ne_eq, Option.some.injEq] using first v hv' e.symm
      rw [ite_eq_right h] at e
      exact path.next _ (mem_erase_of_ne_of_mem h hu) _ hv' e
    · intro v _ e
      by_cases h : v = x
      · rwa [h]
      simp [h] at e

/-- A complete multipartite graph has a Hamilton path if no part is larger than
the rest of the graph plus one. -/
theorem multipartite_path {ι : Type*} [Fintype V] [DecidableEq ι] (p : V → ι)
    (balanced : ∀ i, 2 * (univ.filter (fun v => p v = i)).card ≤ Fintype.card V + 1) :
    HasPath (fun u v => p u ≠ p v) (univ : Finset V) := by
  obtain ⟨r, h, _⟩ := order_avoiding p univ none (by simpa using balanced) (by simp)
  exact ⟨r, h⟩

end GPInterval

/-! Every score from two through the order of a complete graph is attained. -/

namespace GPInterval
open Finset

variable {V : Type*}

/-- Inside the first m ranks only consecutive arcs point forward.
All arcs meeting a later vertex point forward. -/
private def coreTournament (r : V → ℕ) (m : ℕ) : Arcs V := fun x y =>
  (r x < m ∧ r y < m ∧ (r x + 1 = r y ∨ r y + 1 < r x)) ∨
    (m ≤ r y ∧ r x < r y)

/-- A walk starting after the core can only advance in the order. -/
private theorem after_core (r : V → ℕ) (m : ℕ) {x y : V} {k : ℕ}
    (w : Walk (coreTournament r m) k x y) : r x < m ∨ r x ≤ r y := by
  induction k generalizing x with
  | zero =>
    change x = y at w
    exact Or.inr (congrArg r w).le
  | succ k ih =>
    obtain ⟨z, hxz, tail⟩ := w
    have := ih tail
    unfold coreTournament at hxz
    omega

/-- Every shortest walk containing three distinct vertices has those
vertices in the core. A later destination would admit a direct arc. -/
private theorem core_general (r : V → ℕ) (inj : Function.Injective r)
    (m : ℕ) (S L : Finset V) (small : L.card ≤ 2)
    (sub : ∀ x ∈ S, r x < m → x ∈ L) : General (coreTournament r m) S := by
  rintro a ha b hb c hc hab hbc hac ⟨i, j, left, right, shortest⟩
  have ab := after_core r m left
  have bc := after_core r m right
  have last : r c < m := by
    by_contra late
    have hi : 0 < i := by
      cases i with
      | zero => exact (hab left).elim
      | succ _ => exact Nat.succ_pos _
    have hj : 0 < j := by
      cases j with
      | zero => exact (hbc right).elim
      | succ _ => exact Nat.succ_pos _
    have ne := inj.ne hac
    have arc : coreTournament r m a c := Or.inr ⟨by omega, by omega⟩
    exact shortest 1 (by omega) ⟨c, arc, rfl⟩
  exact (Nat.not_lt_of_ge small) (two_lt_card_iff.mpr
    ⟨a, b, c, sub a ha (by omega), sub b hb (by omega), sub c hc last, hab, hac, hbc⟩)

/-- Use a geodesic of length n+1-k and append a transitive tournament.
Exactly two core vertices and all later vertices can be selected. -/
theorem complete_score [Fintype V] (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ Fintype.card V) :
    ∃ D : Arcs V, Orients (fun u v => u ≠ v) D ∧ score D = k := by
  classical
  let m := Fintype.card V + 2 - k
  let e := Fintype.equivFin V
  let r : V → ℕ := fun v => (e v).val
  have inj : Function.Injective r := Fin.val_injective.comp e.injective
  let C := univ.filter (fun v => r v < m)
  have mem (x : V) : x ∈ C ↔ r x < m := by simp [C]
  have order : Ranked (coreTournament r m) C r m := by
    refine ⟨fun x hx => (mem x).mp hx, ?_, ?_, ?_⟩
    · intro j hj
      have bound : j < Fintype.card V := by omega
      obtain ⟨v, hv⟩ := e.surjective ⟨j, bound⟩
      have eq : r v = j := congrArg Fin.val hv
      exact ⟨v, (mem v).mpr (eq.symm ▸ hj), eq⟩
    · exact fun x hx y hy step => Or.inl ⟨(mem x).mp hx, (mem y).mp hy, Or.inl step⟩
    · intro x y hy arc
      rw [mem] at hy ⊢
      unfold coreTournament at arc
      omega
  have size : C.card = m := by
    have image : C.image r = range m := by
      ext j
      rw [mem_image, mem_range]
      exact ⟨fun ⟨x, hx, he⟩ => he ▸ order.lt x hx, order.onto j⟩
    rw [← card_image_of_injective C inj, image, card_range]
  have rest : (univ \ C).card = Fintype.card V - m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size]
  refine ⟨coreTournament r m, ?_, le_antisymm ?_ ?_⟩
  · intro x y
    refine ⟨?_, ?_, ?_⟩
    · intro arc he
      subst y
      unfold coreTournament at arc
      omega
    · unfold coreTournament
      omega
    · intro h
      have := inj.ne h
      unfold coreTournament
      omega
  · obtain ⟨S, gen, hs⟩ := score_max (coreTournament r m)
    have bound : (S ∩ C).card ≤ 2 * 1 := by
      apply rank_count (coreTournament r m) _ r
      · exact fun a ha b hb c hc => gen a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
          c (mem_inter.mp hc).1
      · exact fun a ha b hb c hc => ranked_between _ _ _ _ order
          (mem_inter.mp ha).2 (mem_inter.mp hb).2 (mem_inter.mp hc).2
      · intro j
        exact card_le_one.mpr fun _ hx _ hy =>
          inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have small := card_le_card (sdiff_subset_sdiff_left C (subset_univ S))
    have whole := card_inter_add_card_sdiff S C
    omega
  · obtain ⟨L, sub, two⟩ := exists_subset_card_eq (s := C) (n := 2) (by omega)
    have disj : Disjoint L (univ \ C) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (sub hx)
    have gen : General (coreTournament r m) (L ∪ (univ \ C)) := by
      apply core_general r inj m _ L two.le
      exact fun x hx lt => (mem_union.mp hx).resolve_right fun out =>
        (mem_sdiff.mp out).2 ((mem x).mpr lt)
    have h := score_bound _ _ gen
    rw [card_union_of_disjoint disj, two, rest] at h
    omega

/-- The complete graph has interval spectrum, also on zero or one vertices. -/
theorem complete_interval [Fintype V] : Interval (fun u v : V => u ≠ v) := by
  intro D E o _ k lo hi
  obtain ⟨S, _, hs⟩ := score_max E
  have high : k ≤ S.card := hi.trans hs.ge
  by_cases h : 2 ≤ k
  · exact complete_score k h (high.trans (card_le_univ S))
  obtain ⟨T, _, he⟩ := exists_subset_card_eq high
  have gen : General D T := by
    intro a ha b hb c hc ab bc ac
    have := two_lt_card_iff.mpr ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩
    omega
  exact ⟨D, o, le_antisymm lo (he ▸ score_bound D T gen)⟩

end GPInterval

/-! Reduce a complete multipartite graph to the complete or join case.
An oversized colour class supplies its own witness, so the set of colours
can be infinite and need not consist of colours actually used. -/

namespace GPInterval
open Finset

variable {V : Type*}

theorem reduce_partition {ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] (p : V → ι)
    (comp : Interval (fun u v : V => u ≠ v))
    (ham : (∀ i, 2 * (univ.filter (fun v => p v = i)).card ≤ Fintype.card V + 1) →
      HasPath (fun u v => p u ≠ p v) (univ : Finset V))
    (joins : ∀ (U : Arcs V) (X : Finset V), Join U X → 2 ≤ X.card →
      (HasPath U univ ∨ (univ \ X).card + 1 < X.card) → Interval U) :
    Interval (fun u v => p u ≠ p v) := by
  have part (i : ι) : Join (fun u v => p u ≠ p v) (univ.filter (fun v => p v = i)) := by
    refine ⟨fun _ _ => ne_comm, ?_⟩
    intro v hv w
    simp only [(mem_filter.mp hv).2, mem_filter, mem_univ, true_and]
    exact ne_comm
  by_cases balanced : ∀ i, 2 * (univ.filter (fun v => p v = i)).card ≤ Fintype.card V + 1
  · by_cases inj : Function.Injective p
    · have eq : (fun u v => p u ≠ p v) = (fun u v : V => u ≠ v) := by
        funext u v
        exact propext (not_congr inj.eq_iff)
      rw [eq]
      exact comp
    · unfold Function.Injective at inj
      push Not at inj
      obtain ⟨u,v,hp,hne⟩ := inj
      refine joins _ _ (part (p v)) ?_ (Or.inl (ham balanced))
      exact one_lt_card.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hp⟩,
        v, mem_filter.mpr ⟨mem_univ _, rfl⟩, hne⟩
  · push Not at balanced
    obtain ⟨i,hbig⟩ := balanced
    have total := card_sdiff_add_card_eq_card
      (subset_univ (univ.filter (fun v => p v = i)))
    rw [card_univ] at total
    exact joins _ _ (part i) (by omega) (Or.inr (by omega))

end GPInterval

/-! ## Orientation spectra of joins and complete multipartite graphs

For an independent part X joined to the remaining graph we interpolate
from below by shrinking profiles, through the middle by moving copies,
and from above by trimming a path. A graph admitting a spanning path
needs only the last construction. -/

namespace GPInterval
open Finset

variable {V : Type*}

private theorem last_arc {D : Arcs V} {n : ℕ} {u v : V}
    (ne : u ≠ v) (walk : Walk D n u v) : ∃ w, D w v := by
  induction n generalizing u with
  | zero => exact (ne walk).elim
  | succ n ih =>
    obtain ⟨w, arc, rest⟩ := walk
    by_cases eq : w = v
    · exact ⟨u, eq ▸ arc⟩
    · exact ih eq rest

private theorem two_le_score [Fintype V] (D : Arcs V) (h : 2 ≤ Fintype.card V) :
    2 ≤ score D := by
  classical
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 2) (by simpa)
  have g : General D S := by
    intro a ha b hb c hc ab bc ac
    have := two_lt_card_iff.mpr ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩
    omega
  exact hs ▸ score_bound D S g

variable [Fintype V]

/-- A vertex enumeration orients any finite simple graph. -/
theorem simple_orientation (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) : ∃ D, Orients U D := by
  let f := Fintype.equivFin V
  refine ⟨fun u v => U u v ∧ f u < f v, ?_⟩
  intro u v
  refine ⟨And.left, fun h h' => lt_asymm h.2 h'.2, ?_⟩
  intro h
  rcases lt_trichotomy (f u) (f v) with lt | eq | gt
  · exact .inl ⟨h, lt⟩
  · exact (loopless v (f.injective eq ▸ h)).elim
  · exact .inr ⟨(sym u v).mp h, gt⟩

/-- The interpolation property gives a nonempty integer interval with attained endpoints. -/
theorem interval_exact (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (hi : Interval U) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b := by
  classical
  let spec := (range (Fintype.card V + 1)).filter fun k => ∃ D, Orients U D ∧ score D = k
  have mem (k) : k ∈ spec ↔ ∃ D, Orients U D ∧ score D = k := by
    refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
    rintro ⟨D, od, rfl⟩
    obtain ⟨S, _, he⟩ := score_max D
    exact mem_filter.mpr ⟨mem_range.mpr ((he ▸ card_le_univ S : score D ≤ _).trans_lt
      (Nat.lt_succ_self _)), D, od, rfl⟩
  obtain ⟨D, od⟩ := simple_orientation U sym loopless
  have ne : spec.Nonempty := ⟨score D, (mem _).mpr ⟨D, od, rfl⟩⟩
  obtain ⟨L, ol, les⟩ := (mem _).mp (min'_mem spec ne)
  obtain ⟨H, oh, hes⟩ := (mem _).mp (max'_mem spec ne)
  refine ⟨spec.min' ne, spec.max' ne, min'_le _ _ (max'_mem spec ne), ?_⟩
  intro k
  exact ⟨fun h => ⟨min'_le _ _ ((mem _).mpr h), le_max' _ _ ((mem _).mpr h)⟩,
    fun h => hi L H ol oh k (les.trans_le h.1) (h.2.trans_eq hes.symm)⟩

section
variable [DecidableEq V]

/-- With at most one vertex outside X, no vertex in X can be internal
on a directed path. -/
private theorem star_lower (U D : Arcs V) (o : Orients U D) (X : Finset V)
    (join : Join U X) (small : (univ \ X).card ≤ 1) : X.card ≤ score D := by
  apply score_bound
  intro a _ b hb c _ ab bc _
  rintro ⟨m, n, left, right, _⟩
  obtain ⟨u, hu⟩ := last_arc ab left
  cases n with
  | zero => exact bc right
  | succ n =>
    obtain ⟨v, hv, _⟩ := right
    have uout : u ∈ univ \ X :=
      mem_sdiff.mpr ⟨mem_univ _, (join.adj b hb u).mp ((join.sym u b).mp ((o u b).1 hu))⟩
    have vout : v ∈ univ \ X :=
      mem_sdiff.mpr ⟨mem_univ _, (join.adj b hb v).mp ((o b v).1 hv)⟩
    have eq := card_le_one_iff.mp small uout vout
    exact (o u b).2.1 hu (eq.symm ▸ hv)

/-- Below the alternating path bound, profile compression and the balanced
clone construction meet or abut. -/
private theorem middle (U D : Arcs V) (o : Orients U D) (X : Finset V)
    (join : Join U X) (hy : 2 ≤ (univ \ X).card) (big : (univ \ X).card + 1 < X.card)
    {k : ℕ} (lo : score D ≤ k) (hi : k ≤ X.card - (univ \ X).card) :
    ∃ E, Orients U E ∧ score E = k := by
  let Y := univ \ X
  let x : X ↪ V := Function.Embedding.subtype (· ∈ X)
  let y : Y ↪ V := Function.Embedding.subtype (· ∈ Y)
  have disj : ∀ i b, x i ≠ y b := by
    intro i b he
    have hx : x i ∈ X := i.property
    rw [he] at hx
    exact (mem_sdiff.mp b.property).2 hx
  have neigh : ∀ i v, U (x i) v ↔ ∃ b, v = y b := by
    intro i v
    rw [join.adj (x i) i.property]
    exact ⟨fun hv => ⟨⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩, rfl⟩,
      by rintro ⟨b, rfl⟩; exact (mem_sdiff.mp b.property).2⟩
  have cover : ∀ v, (∃ i, v = x i) ∨ (∃ b, v = y b) := by
    intro v
    by_cases hv : v ∈ X
    · exact .inl ⟨⟨v, hv⟩, rfl⟩
    · exact .inr ⟨⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩, rfl⟩
  obtain ⟨E, _, _, high, band⟩ :=
    twin_band U D join.sym o x y disj neigh (by rwa [Fintype.card_coe])
  by_cases below : k ≤ score E
  · exact band k lo below
  rw [Fintype.card_coe, Fintype.card_coe] at high
  let q := X.card / (Y.card + 1) + 1
  have bridge : 2*q ≤ k := by
    have ds := Nat.div_mul_le_self X.card (Y.card + 1)
    have ht : 2 * (X.card / (Y.card + 1)) < score E := by
      have hs : 0 < Y.card := lt_of_lt_of_le (by decide : 0 < 2) hy
      have hr : 0 < X.card := by omega
      by_contra! contra
      have h' := high.trans (Nat.mul_le_mul_left Y.card contra)
      nlinarith
    unfold q
    omega
  exact clone_band U D join.sym o x y disj neigh cover (Fintype.card_coe Y)
    (Nat.succ_pos _) (by rw [Fintype.card_coe]; exact big.le)
    (by rw [Fintype.card_coe]; exact (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le)
    bridge (by rw [Fintype.card_coe]; exact hi)

/-- A join of an independent X of size at least two with an arbitrary
graph has interval spectrum when traceable or when X is too large for a
spanning path. -/
theorem join_interval (U : Arcs V) (X : Finset V) (join : Join U X) (hx : 2 ≤ X.card)
    (cases : HasPath U univ ∨ (univ \ X).card + 1 < X.card) : Interval U := by
  intro D E od oe k lo hi
  have capHi := hi.trans (score_upper U E oe X)
  rcases cases with path | big
  · exact spanning_band U D od X join hx path
      ((two_le_score D (hx.trans (card_le_univ X))).trans lo) capHi
  by_cases hy : 2 ≤ (univ \ X).card
  · rcases le_or_gt k (X.card - (univ \ X).card) with low | high
    · exact middle U D od X join hy big lo low
    · exact alternating_band U D od X join (by omega) big high capHi
  have left := star_lower U D od X join (by omega)
  obtain ⟨S, _, top⟩ := score_max E
  have right := card_le_univ S
  have total := card_sdiff_add_card_inter (univ : Finset V) X
  rw [univ_inter, card_univ] at total
  rcases lo.eq_or_lt with eq | lt
  · exact ⟨D, od, eq⟩
  · exact ⟨E, oe, by omega⟩

/-- In particular, all joins with at most one more vertex outside X
than inside X have interval spectrum. -/
theorem large_join_interval (U : Arcs V) (X : Finset V) (join : Join U X)
    (large : (univ \ X).card ≤ X.card + 1) : Interval U := by
  by_cases hx : 2 ≤ X.card
  · apply join_interval U X join hx
    rcases lt_or_ge ((univ \ X).card + 1) X.card with big | balanced
    · exact .inr big
    obtain ⟨C, path, sub, count⟩ := alternating_path U X join large
    rw [min_eq_left balanced] at count
    have allX : X ∩ C = X := eq_of_subset_of_card_le inter_subset_left count.ge
    have eq : C = univ := by
      apply eq_univ_of_forall
      intro v
      by_cases hv : v ∈ X
      · exact (mem_inter.mp (allX.symm ▸ hv : v ∈ X ∩ C)).2
      · exact sub (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
    exact .inl (eq ▸ path)
  intro D E od oe k lo hi
  obtain ⟨S, _, he⟩ := score_max E
  have total := card_sdiff_add_card_inter (univ : Finset V) X
  rw [univ_inter, card_univ] at total
  have hs := card_le_univ S
  rcases lo.eq_or_lt with eq | lt
  · exact ⟨D, od, eq⟩
  rcases hi.eq_or_lt with eq | lt'
  · exact ⟨E, oe, eq.symm⟩
  have := two_le_score D (by omega)
  omega

/-- Exact spectrum for a traceable join with at least two vertices in X. -/
theorem traceable_spectrum (U : Arcs V) (X : Finset V) (join : Join U X)
    (simple : ∀ v, ¬ U v v) (hx : 2 ≤ X.card) (path : HasPath U univ) (k : ℕ) :
    (∃ D, Orients U D ∧ score D = k) ↔ 2 ≤ k ∧ k ≤ joinMax U X := by
  constructor
  · rintro ⟨D, od, rfl⟩
    exact ⟨two_le_score D (hx.trans (card_le_univ X)), score_upper U D od X⟩
  rintro ⟨lo, hi⟩
  obtain ⟨D, od⟩ := simple_orientation U join.sym simple
  exact spanning_band U D od X join hx path lo hi

end

/-- Every complete multipartite graph, encoded by the part of each
vertex, has interval spectrum. The indexing type need not be finite. -/
theorem multipartite_interval {ι : Type*} (p : V → ι) : Interval (fun u v => p u ≠ p v) := by
  classical
  exact reduce_partition p complete_interval (multipartite_path p) join_interval

/-- The spectrum of every finite complete multipartite graph is a nonempty integer interval. -/
theorem multipartite_spectrum {ι : Type*} (p : V → ι) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients (fun u v => p u ≠ p v) D ∧ score D = k) ↔
      a ≤ k ∧ k ≤ b :=
  interval_exact _ (fun _ _ => ne_comm) (fun _ h => h rfl) (multipartite_interval p)

/-- Exact interval property for traceable joins and joins with a dominant independent side. -/
theorem join_spectrum [DecidableEq V] (U : Arcs V) (X : Finset V)
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (join : ∀ u ∈ X, ∀ v, U u v ↔ v ∉ X)
    (size : 2 ≤ X.card)
    (cases : HasPath U univ ∨ (univ \ X).card + 1 < X.card) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  interval_exact U sym loopless (join_interval U X ⟨sym,join⟩ size cases)

/-- The interval in the case where the other side has at most one extra vertex. -/
theorem large_join_spectrum [DecidableEq V] (U : Arcs V) (X : Finset V)
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (join : ∀ u ∈ X, ∀ v, U u v ↔ v ∉ X)
    (size : (univ \ X).card ≤ X.card + 1) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  interval_exact U sym loopless (large_join_interval U X ⟨sym,join⟩ size)

end GPInterval
