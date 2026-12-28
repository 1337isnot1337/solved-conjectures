import Conjectures.FullStarMatching.Pull
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The cover lemma

An extremal system on `m + s` points with `m ≥ 100 s ^ 2` is covered by `s` points, so it comes
from a covered system.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- Edges across the classes of a map into `Fin q`. -/
theorem ofLabel_cliqueFree {V : Type*} {q : ℕ} (G : SimpleGraph V) (c : V → Fin q)
    (h : ∀ x y, G.Adj x y → c x ≠ c y) : G.CliqueFree (q + 1) := by
  intro K hK
  obtain ⟨x, hx, y, hy, hxy, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := K) (t := (univ : Finset (Fin q))) (by rw [hK.card_eq]; simp) (f := c)
    (fun _ _ => mem_univ _)
  exact h x y (hK.isClique hx hy hxy) he

/-- The same Turán graph at every center. -/
def turanSys (s q m : ℕ) : Sys (Fin s) (Fin m) where
  G _ := SimpleGraph.turanGraph m q
  D _ := ⊥
  C := ∅
  hC := by intro e he; simp at he

theorem turanSys_free (s m : ℕ) {q : ℕ} (hq : 2 ≤ q) : (turanSys s q m).Free q := by
  constructor
  · intro a
    refine ofLabel_cliqueFree _ (Sum.elim (fun _ => ⟨0, by omega⟩)
      (fun x => ⟨x % q, Nat.mod_lt _ (by omega)⟩)) ?_
    rintro (c | x) (d | y) h
    · simp [Sys.linkA, Sys.relA, turanSys] at h
    · exact h.elim
    · exact h.elim
    · intro h'
      exact h (by simpa using h')
  · intro x
    refine ofLabel_cliqueFree _ (Sum.elim (fun _ => ⟨0, by omega⟩) (fun _ => ⟨1, by omega⟩)) ?_
    rintro (c | x) (d | y) h
    · exact h.elim
    · simp
    · simp
    · exact h.elim

theorem turanSys_val (s q m : ℕ) : (turanSys s q m).val = s * SimpleGraph.turanNumber m q := by
  have : ne (⊥ : SimpleGraph (Fin s)) = 0 := by simp [ne]
  simp [Sys.val, turanSys, this, ne_turanGraph]

theorem turan_le_E (s m : ℕ) {q : ℕ} (hq : 2 ≤ q) : s * SimpleGraph.turanNumber m q ≤ E s q m := by
  rw [← turanSys_val]
  exact (turanSys s q m).val_le_E' (by omega) (turanSys_free s m hq) (by simp) (by simp)

section cover
variable {V : Type*} [Fintype V] {H : Finset (Finset V)}

/-- Triples through a point. -/
noncomputable def star (H : Finset (Finset V)) (v : V) : Finset (Finset V) := H.filter (v ∈ ·)

theorem card_codeg_le (hH : IsTripleSystem H) {u v : V} (h : u ≠ v) :
    ((star H v).filter (u ∈ ·)).card ≤ Fintype.card V := by
  calc ((star H v).filter (u ∈ ·)).card
      ≤ (univ.image fun w : V => ({v, u, w} : Finset V)).card := by
        refine card_le_card fun e he => ?_
        simp only [star, mem_filter] at he
        have h2 : (({v, u} : Finset V)) ⊆ e := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exacts [he.1.2, he.2]
        have h3 : (e \ {v, u}).card = 1 := by
          rw [card_sdiff_of_subset h2, hH e he.1.1, card_pair h.symm]
        obtain ⟨w, hw⟩ := card_eq_one.1 h3
        refine mem_image.2 ⟨w, mem_univ _, ?_⟩
        rw [← sdiff_union_of_subset h2, hw]
        ext x; simp only [mem_insert, mem_singleton, mem_union]; tauto
    _ ≤ (univ : Finset V).card := card_image_le
    _ = _ := card_univ

theorem exists_avoiding (hH : IsTripleSystem H) {v : V} {Z : Finset V} (hv : v ∉ Z)
    (hd : Z.card * Fintype.card V < (star H v).card) : ∃ e ∈ H, v ∈ e ∧ Disjoint e Z := by
  by_contra! hno
  refine absurd hd (not_lt.2 ?_)
  calc (star H v).card ≤ (Z.biUnion fun u => (star H v).filter (u ∈ ·)).card := by
        refine card_le_card fun e he => ?_
        have he' := mem_filter.1 he
        obtain ⟨u, hu, huZ⟩ := not_disjoint_iff.1 (hno e he'.1 he'.2)
        exact mem_biUnion.2 ⟨u, huZ, mem_filter.2 ⟨he, hu⟩⟩
    _ ≤ ∑ u ∈ Z, ((star H v).filter (u ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _u ∈ Z, Fintype.card V :=
        sum_le_sum fun u hu => card_codeg_le hH (fun h => hv (h ▸ hu))
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem card_biUnion_triples (hH : IsTripleSystem H) {M : Finset (Finset V)} (hM : M ⊆ H) :
    (M.biUnion id).card ≤ 3 * M.card := by
  refine card_biUnion_le.trans ?_
  calc ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 3 := sum_congr rfl (fun e he => hH e (hM he))
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := le_rfl

theorem extend_matching (hH : IsTripleSystem H) {s : ℕ} (T : Finset V) :
    ∀ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → (∀ e ∈ M, Disjoint e T) →
      (∀ v ∈ T, 3 * s * Fintype.card V < (star H v).card) → M.card + T.card ≤ s + 1 →
      ∃ M' ⊆ H, (∀ e ∈ M', ∀ f ∈ M', e ≠ f → Disjoint e f) ∧ M'.card = M.card + T.card := by
  induction T using Finset.induction_on with
  | empty => intro M hM hd _ _ _; exact ⟨M, hM, hd, by simp⟩
  | insert v T hv ih =>
    intro M hM hd hdT hdeg hc
    rw [card_insert_of_notMem hv] at hc
    have hvM : v ∉ M.biUnion id := by
      intro h
      obtain ⟨e, he, hve⟩ := mem_biUnion.1 h
      exact disjoint_left.1 (hdT e he) hve (mem_insert_self _ _)
    have hcard : (M.biUnion id ∪ T).card ≤ 3 * s := by
      have := card_union_le (M.biUnion id) T
      have := card_biUnion_triples hH hM
      omega
    obtain ⟨e, he, hve, hdis⟩ := exists_avoiding hH (v := v) (Z := M.biUnion id ∪ T)
      (by simp only [mem_union, not_or]; exact ⟨hvM, hv⟩)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard) (hdeg v (mem_insert_self _ _)))
    rw [disjoint_union_right] at hdis
    have heM : e ∉ M := fun h => hvM (mem_biUnion.2 ⟨e, h, hve⟩)
    have hef : ∀ f ∈ M, Disjoint e f := fun f hf =>
      hdis.1.mono_right (subset_biUnion_of_mem id hf)
    obtain ⟨M', h1, h2, h3⟩ := ih (insert e M) (insert_subset he hM) (by
      intro f hf g hg hfg
      rcases mem_insert.1 hf with rfl | hf' <;> rcases mem_insert.1 hg with rfl | hg'
      · exact absurd rfl hfg
      · exact hef g hg'
      · exact (hef f hf').symm
      · exact hd f hf' g hg' hfg) (by
      intro f hf
      rcases mem_insert.1 hf with rfl | hf
      · exact hdis.2
      · exact (hdT f hf).mono_right (subset_insert _ _))
      (fun u hu => hdeg u (mem_insert_of_mem hu)) (by rw [card_insert_of_notMem heM]; omega)
    exact ⟨M', h1, h2, by rw [h3, card_insert_of_notMem heM, card_insert_of_notMem hv]; ring⟩

/-- Triples meeting `T` only in `v` are edges of a clique-free graph off `T`. -/
theorem card_single_le (hH : IsTripleSystem H) {q : ℕ} (hav : AvoidsFullStar (q + 1) H)
    (T : Finset V) {v : V} (hv : v ∈ T) :
    ((star H v).filter fun e => e ∩ T = {v}).card ≤
      SimpleGraph.turanNumber (Fintype.card V - T.card) q := by
  let G : SimpleGraph {x // x ∉ T} :=
    { Adj := fun x y => x ≠ y ∧ ({v, x.1, y.1} : Finset V) ∈ H
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hG : G.CliqueFree (q + 1) := by
    intro K hK
    refine hav v (K.map (Function.Embedding.subtype _)) ?_ (by rw [card_map, hK.card_eq]) ?_
    · intro h
      obtain ⟨x, _, hx⟩ := mem_map.1 h
      exact x.2 (by rw [show x.1 = v from hx]; exact hv)
    · refine fullStar_subset_iff.2 ?_
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
      exact (hK.isClique hx' hy' (fun h => hxy (by rw [h]))).2
  have hcard : Fintype.card {x // x ∉ T} = Fintype.card V - T.card := by
    rw [Fintype.card_subtype_compl]; simp
  rw [← hcard]
  refine le_trans ?_ (ne_le_turan hG)
  refine card_le_card_of_surjOn
    (fun z : Sym2 {x // x ∉ T} => insert v (z.toFinset.map (Function.Embedding.subtype _))) ?_
  intro e he
  simp only [star, coe_filter, mem_filter, Set.mem_ofPred_eq] at he
  obtain ⟨⟨heH, hve⟩, hT⟩ := he
  have h2 : (e.erase v).card = 2 := by rw [card_erase_of_mem hve, hH e heH]
  obtain ⟨x, y, hxy, hxye⟩ := card_eq_two.1 h2
  have hnot : ∀ z ∈ e.erase v, z ∉ T := by
    intro z hz hzT
    have : z ∈ e ∩ T := mem_inter.2 ⟨mem_of_mem_erase hz, hzT⟩
    rw [hT, mem_singleton] at this
    exact ne_of_mem_erase hz this
  have hx := hnot x (by rw [hxye]; simp)
  have hy := hnot y (by rw [hxye]; simp)
  have hee : e = {v, x, y} := by rw [← insert_erase hve, hxye]
  refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, ?_⟩
  · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => hxy (by simpa using h), by rw [← hee]; exact heH⟩
  · rw [hee]
    ext z
    simp only [mem_insert, mem_map, Sym2.mem_toFinset, Sym2.mem_iff, mem_singleton]
    constructor
    · rintro (h | ⟨w, rfl | rfl, rfl⟩) <;> simp_all
    · rintro (h | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨⟨z, hx⟩, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨⟨z, hy⟩, Or.inr rfl, rfl⟩

/-- Triples missing the high-degree points. -/
theorem card_low_le (hH : IsTripleSystem H) {s : ℕ} (T : Finset V)
    (hT : ∀ v ∉ T, (star H v).card ≤ 3 * s * Fintype.card V)
    (hN : ∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) → (∀ e ∈ N, Disjoint e T) →
      N.card ≤ s) :
    (H.filter fun e => Disjoint e T).card ≤ 9 * s ^ 2 * Fintype.card V := by
  let P := (H.filter fun e => Disjoint e T).powerset.filter
    fun N => ∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f
  obtain ⟨N, hNP, hmax⟩ := P.exists_max_image card ⟨∅, by simp [P]⟩
  simp only [P, mem_filter, mem_powerset] at hNP hmax
  have hNs := hN N (hNP.1.trans (filter_subset _ _)) hNP.2
    fun e he => (mem_filter.1 (hNP.1 he)).2
  have hsub : (H.filter fun e => Disjoint e T) ⊆ (N.biUnion id).biUnion (star H) := by
    intro e he
    by_contra hno
    have hdis : ∀ f ∈ N, Disjoint e f := by
      intro f hf
      rw [disjoint_left]
      intro x hx hxf
      exact hno (mem_biUnion.2 ⟨x, mem_biUnion.2 ⟨f, hf, hxf⟩,
        mem_filter.2 ⟨(mem_filter.1 he).1, hx⟩⟩)
    have heN : e ∉ N := by
      intro h
      have h1 := hdis e h
      rw [disjoint_self] at h1
      have := hH e (mem_filter.1 he).1
      rw [show e = ∅ from h1] at this
      simp at this
    have := hmax (insert e N) ⟨insert_subset he hNP.1, by
      intro f hf g hg hfg
      rcases mem_insert.1 hf with rfl | hf' <;> rcases mem_insert.1 hg with rfl | hg'
      · exact absurd rfl hfg
      · exact hdis g hg'
      · exact (hdis f hf').symm
      · exact hNP.2 f hf' g hg' hfg⟩
    rw [card_insert_of_notMem heN] at this
    omega
  calc _ ≤ ((N.biUnion id).biUnion (star H)).card := card_le_card hsub
    _ ≤ ∑ v ∈ N.biUnion id, (star H v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ N.biUnion id, 3 * s * Fintype.card V := by
        refine sum_le_sum fun v hv => hT v ?_
        obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
        exact disjoint_left.1 (mem_filter.1 (hNP.1 he)).2 hve
    _ = (N.biUnion id).card * (3 * s * Fintype.card V) := by rw [sum_const, smul_eq_mul]
    _ ≤ (3 * s) * (3 * s * Fintype.card V) := by
        refine Nat.mul_le_mul_right _ ((card_biUnion_triples hH (hNP.1.trans
          (filter_subset _ _))).trans (by omega))
    _ = _ := by ring

theorem cover_arith {s m n a t t1 : ℕ} (hs : 1 ≤ s) (hm : 100 * s ^ 2 ≤ m) (hn : n = m + s)
    (hlt : a < s) (ht1 : t1 ≤ t + s * n) (ht2 : m ^ 2 / 4 ≤ t)
    (h : s * t ≤ 9 * s ^ 2 * n + a * t1 + a * (a * n)) : False := by
  have ht3 : m ^ 2 ≤ 4 * t + 3 := by omega
  have h5 : a * t1 ≤ a * t + s * (s * n) :=
    (Nat.mul_le_mul_left a ht1).trans (by
      rw [mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt.le) _)
  have h6 : a * (a * n) ≤ s * (s * n) :=
    Nat.mul_le_mul hlt.le (Nat.mul_le_mul_right _ hlt.le)
  have h7 : s * t ≤ a * t + 11 * (s * (s * n)) := by
    have : 9 * s ^ 2 * n = 9 * (s * (s * n)) := by ring
    omega
  have h8 : (a + 1) * t ≤ s * t := Nat.mul_le_mul_right _ hlt
  have h9 : t ≤ 11 * (s * (s * n)) := by rw [add_mul, one_mul] at h8; omega
  have h10 : s * s * 100 ≤ m := by rw [← pow_two]; omega
  have h11 : s ≤ m := by nlinarith
  have h12 : 100 * (s * (s * n)) ≤ m * n := by
    have := Nat.mul_le_mul_right n h10
    calc _ = s * s * 100 * n := by ring
      _ ≤ _ := this
  have h13 : 100 * s ≤ m := by nlinarith
  have h14 : 100 * n ≤ 101 * m := by omega
  have h15 : 100 * (m * n) ≤ 101 * m ^ 2 := by nlinarith
  have h16 : 100 ≤ m := by nlinarith
  nlinarith

theorem exists_cover {s q m : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 100 * s ^ 2 ≤ m)
    (hV : Fintype.card V = m + s) (hH : Admissible s q H)
    (hbig : s * SimpleGraph.turanNumber m q ≤ H.card) :
    ∃ T : Finset V, T.card = s ∧ ∀ e ∈ H, ∃ a ∈ T, a ∈ e := by
  obtain ⟨h3, hav, hmat⟩ := hH
  let T : Finset V := univ.filter fun v => 3 * s * Fintype.card V < (star H v).card
  have hTdeg : ∀ v ∈ T, 3 * s * Fintype.card V < (star H v).card := fun v hv => (mem_filter.1 hv).2
  have hTlow : ∀ v ∉ T, (star H v).card ≤ 3 * s * Fintype.card V := by
    intro v hv
    by_contra h
    exact hv (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
  have hTs : T.card ≤ s := by
    by_contra h
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (show s + 1 ≤ T.card by omega)
    obtain ⟨M, hM, hd, hMc⟩ := extend_matching h3 (s := s) T' ∅ (by simp) (by simp) (by simp)
      (fun v hv => hTdeg v (hT' hv)) (by simp [hc])
    have := hmat M (mem_powerset.2 hM) hd
    simp [hc] at hMc; omega
  have hN : ∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) → (∀ e ∈ N, Disjoint e T) →
      N.card + T.card ≤ s := by
    intro N hN hd hdT
    by_contra h
    obtain ⟨N', hN', hc⟩ := exists_subset_card_eq (show s + 1 - T.card ≤ N.card by omega)
    obtain ⟨M, hM, hd', hMc⟩ := extend_matching h3 (s := s) T N' (hN'.trans hN)
      (fun e he f hf => hd e (hN' he) f (hN' hf)) (fun e he => hdT e (hN' he)) hTdeg (by omega)
    have := hmat M (mem_powerset.2 hM) hd'
    omega
  have hTeq : T.card = s := by
    by_contra hne
    have hlt : T.card < s := by omega
    have hlow := card_low_le h3 T hTlow fun N h1 h2 h3 => by have := hN N h1 h2 h3; omega
    have hsplit : H ⊆ (H.filter fun e => Disjoint e T) ∪
        (T.biUnion fun v => (star H v).filter fun e => e ∩ T = {v}) ∪
        (T.biUnion fun v => (T.erase v).biUnion fun u => (star H v).filter (u ∈ ·)) := by
      intro e he
      by_cases h0 : Disjoint e T
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, h0⟩))
      obtain ⟨v, hve, hvT⟩ := not_disjoint_iff.1 h0
      by_cases h1 : e ∩ T = {v}
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨v, hvT,
          mem_filter.2 ⟨mem_filter.2 ⟨he, hve⟩, h1⟩⟩))
      · have : ∃ u ∈ e ∩ T, u ≠ v := by
          by_contra! hall
          exact h1 (Finset.eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨hve, hvT⟩, hall⟩)
        obtain ⟨u, hu, huv⟩ := this
        rw [mem_inter] at hu
        exact mem_union_right _ (mem_biUnion.2 ⟨v, hvT, mem_biUnion.2 ⟨u,
          mem_erase.2 ⟨huv, hu.2⟩, mem_filter.2 ⟨mem_filter.2 ⟨he, hve⟩, hu.1⟩⟩⟩)
    set n := Fintype.card V with hn
    have hb1 : (T.biUnion fun v => (star H v).filter fun e => e ∩ T = {v}).card ≤
        T.card * SimpleGraph.turanNumber (n - T.card) q := by
      refine card_biUnion_le.trans ((sum_le_sum fun v hv => card_single_le h3 hav T hv).trans ?_)
      rw [sum_const, smul_eq_mul]
    have hb2 : (T.biUnion fun v => (T.erase v).biUnion fun u => (star H v).filter (u ∈ ·)).card ≤
        T.card * (T.card * n) := by
      refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => T.card * n) fun v hv => ?_).trans ?_)
      · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => n) fun u hu =>
          card_codeg_le h3 (ne_of_mem_erase hu)).trans ?_)
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
      · rw [sum_const, smul_eq_mul]
    have hH1 := (card_le_card hsplit).trans (card_union_le _ _)
    have hH2 := card_union_le (H.filter fun e => Disjoint e T)
      (T.biUnion fun v => (star H v).filter fun e => e ∩ T = {v})
    set a := T.card with ha
    set t := SimpleGraph.turanNumber m q with ht
    have ht1 : SimpleGraph.turanNumber (n - a) q ≤ t + s * n := by
      have h1 : n - a = m + (s - a) := by omega
      rw [h1]
      refine (turanNumber_add_le m q (s - a)).trans ?_
      have : (s - a) * (m + (s - a)) ≤ s * n := Nat.mul_le_mul (by omega) (by omega)
      omega
    have ht2 := sq_div_four_le_turanNumber m hq
    exact cover_arith hs hm hV hlt ht1 ht2 (by omega)
  refine ⟨T, hTeq, fun e he => ?_⟩
  by_contra! hno
  have hdis : Disjoint e T := disjoint_left.2 fun x hx hxT => hno x hxT hx
  have := hN {e} (by simpa using he) (by simp_all) (by simpa using hdis)
  simp at this; omega

/-- A system covered by `s` points is a covered system after relabelling. -/
theorem exists_sys_of_cover {s q m : ℕ} (hq : 1 ≤ q) (hV : Fintype.card V = m + s)
    (h3 : IsTripleSystem H) (hav : AvoidsFullStar (q + 1) H) (T : Finset V) (hT : T.card = s)
    (hc : ∀ e ∈ H, ∃ a ∈ T, a ∈ e) :
    ∃ (φ : Fin s ⊕ Fin m ≃ V) (S : Sys (Fin s) (Fin m)), (∀ a, φ (.inl a) ∈ T) ∧ S.Free q ∧
      S.val = H.card ∧ ∀ u v w, ({φ u, φ v, φ w} : Finset V) ∈ H ↔ (S.link u).Adj v w := by
  have e1 : Fin s ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  have e2 : Fin m ≃ {x // x ∉ T} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl]; simp; omega)).symm
  let φ : Fin s ⊕ Fin m ≃ V := (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T))
  have hφT : ∀ a, φ (.inl a) ∈ T := fun a => by simp [φ]
  have hφT' : ∀ x, φ (.inr x) ∉ T := fun x => by simp only [φ]; exact (e2 x).2
  let H' : Finset (Finset (Fin s ⊕ Fin m)) := univ.filter fun e => e.map φ.toEmbedding ∈ H
  have hmem : ∀ u v w, ({u, v, w} : Finset _) ∈ H' ↔ ({φ u, φ v, φ w} : Finset V) ∈ H := by
    intro u v w; simp [H', map_insert]
  have h3' : IsTripleSystem H' := by
    intro e he
    have := h3 _ (mem_filter.1 he).2
    rwa [card_map] at this
  have hc' : ∀ e ∈ H', ∃ a : Fin s, Sum.inl a ∈ e := by
    intro e he
    obtain ⟨v, hv, hve⟩ := hc _ (mem_filter.1 he).2
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hve
    rcases u with a | x
    · exact ⟨a, hu⟩
    · exact absurd hv (hφT' x)
  have hav' : AvoidsFullStar (q + 1) H' := by
    intro v L hv hL hsub
    refine hav (φ v) (L.map φ.toEmbedding) (by simpa using hv) (by simpa using hL) ?_
    refine fullStar_subset_iff.2 ?_
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact (hmem _ _ _).1 (fullStar_subset_iff.1 hsub x' hx' y' hy' fun h => hxy (by rw [h]))
  have hcard : H'.card = H.card := by
    rw [← card_map (Finset.mapEmbedding φ.toEmbedding).toEmbedding]
    congr 1
    ext e
    simp only [mem_map, H', mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro he
      have : (e.map φ.symm.toEmbedding).map φ.toEmbedding = e := by
        rw [map_map]; ext z; simp
      exact ⟨e.map φ.symm.toEmbedding, by rw [this]; exact he, this⟩
  refine ⟨φ, Sys.ofH H', hφT, ?_, ?_, ?_⟩
  · refine (Sys.free_ofH ?_ ?_ hq).2 ?_
    · convert h3'
    · convert hc'
    · convert hav'
  · rw [← hcard, ← Sys.val_ofH (H := H')]
    · convert h3'
    · convert hc'
  · intro u v w
    rw [← hmem, ← Sys.mem_ofH (H := H')]
    · convert Iff.rfl
    · convert h3'
    · convert hc'

end cover

theorem exists_sys {s q m : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 100 * s ^ 2 ≤ m) :
    ∃ S : Sys (Fin s) (Fin m), S.Free q ∧ S.val = E s q m := by
  obtain ⟨H, hH, hE⟩ := exists_card_eq_E s q m (by omega)
  have hH' : @Admissible _ (fun a b => Classical.propDecidable _) s q H := by convert hH
  obtain ⟨T, hT, hc⟩ := exists_cover hs hq hm (by simp) hH' (by rw [hE]; exact turan_le_E s m hq)
  obtain ⟨-, S, -, h1, h2, -⟩ := exists_sys_of_cover (m := m) (by omega) (by simp) hH'.1 hH'.2.1 T hT hc
  exact ⟨S, h1, h2.trans hE⟩

theorem coveredMax_spec {s q u : ℕ} (hq2 : 2 ≤ q) :
    (∀ S : Sys (Fin s) (Fin u), S.Free q → S.val ≤ coveredMax s q u) ∧
      ∃ S : Sys (Fin s) (Fin u), S.Free q ∧ S.val = coveredMax s q u := by
  have hq : 1 ≤ q := by omega
  have hmem : ∀ S : Sys (Fin s) (Fin u), S.Free q → S.toH ∈
      ((univ : Finset (Finset (Finset (Fin s ⊕ Fin u)))).filter (Covered s q u)) := by
    intro S hS
    refine mem_filter.2 ⟨mem_univ _, S.toH_triple, ?_, S.toH_covered⟩
    convert (S.toH_avoids hq).2 hS
  constructor
  · intro S hS
    rw [← S.card_toH]
    exact le_sup (f := card) (hmem S hS)
  · have hb := turanSys_free s u hq2
    obtain ⟨H, hH, h⟩ := exists_mem_eq_sup _ ⟨_, hmem _ hb⟩ card
    obtain ⟨h3, hav, hc⟩ := (mem_filter.1 hH).2
    refine ⟨Sys.ofH H, (Sys.free_ofH h3 hc hq).2 ?_, (Sys.val_ofH h3 hc).trans h.symm⟩
    convert hav

end FullStarMatching
