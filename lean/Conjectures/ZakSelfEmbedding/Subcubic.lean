import Conjectures.ZakSelfEmbedding.CliqueUnion
import Conjectures.ZakSelfEmbedding.Certs

/-!
# Graphs of maximum degree at most three

`subcubic_main`: a graph of maximum degree at most three with `e(F) + Δ(F) ≤ 2n - 7` embeds in its
complement or is one of the two exceptions.
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-! ## Tools -/

/-- `e(F) ≤ t`, and `e(F) + d ≤ s` for every degree `d` above `c`. -/
def Capped (F : SimpleGraph V) (c t s : ℕ) : Prop :=
  esz F ≤ t ∧ ∀ x, c < F.degree x → esz F + F.degree x ≤ s

lemma Capped.fits {F : SimpleGraph V} {n c t s exc : ℕ} {iso : Bool} {prs : List ℕ}
    (h : Capped F c t s) (h0 : 0 < n) (hn : n ≤ 15) (hV : Fintype.card V = n)
    (hprs : prs = pairs n) (hs : s ≤ t + (c + 1)) : Fits F n ⟨c, t, s, iso, exc, prs⟩ := by
  refine ⟨h0, hn, hV, hprs, hs, fun d _ ⟨x, hx⟩ => ?_⟩
  change esz F ≤ ifb (Nat.ble d c) t (s - d)
  rw [ifb_eq]
  split_ifs with hd
  · exact h.1
  · rw [Nat.ble_eq] at hd
    have := h.2 x (by omega)
    omega

lemma Accepted.elim {F : SimpleGraph V} {n c t s : ℕ} {iso : Bool} {prs L : List ℕ}
    (h : Accepted F n L ⟨c, t, s, iso, 0, prs⟩) (hF : ¬ SelfPacks F)
    (hiso : iso = true → ∀ x, F.degree x ≠ 0) : ∃ M ∈ L, InCode F n M := by
  rcases h with ⟨h1, z, hz⟩ | h | ⟨φ, h1, h2, h3⟩
  · refine absurd ?_ (hiso h1 z)
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun y hy => hz y (by simpa using hy)
  · exact h
  · refine absurd (selfPacks_of_no_edges fun x y hxy => ?_) hF
    have key : ∀ x y, φ x < φ y → ¬ F.Adj x y := fun x y hlt hxy => by
      have := (h3 x y hlt).mp hxy
      rw [adj'_iff] at this
      simp at this
    rcases lt_trichotomy (φ x) (φ y) with h | h | h
    · exact key x y h hxy
    · exact hxy.ne (h1 h)
    · exact key y x h hxy.symm

lemma mem_subs {i d : ℕ} {S : Finset ℕ} (hS : S ∈ (range i).powersetCard d) :
    ∑ a ∈ S, 2 ^ a ∈ subs i d := by
  induction i generalizing d S with
  | zero =>
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hS
    obtain rfl : S = ∅ := by simpa using h1
    rw [card_empty] at h2
    subst h2
    simp [subs]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hS
    cases d with
    | zero => rw [card_eq_zero.mp h2]; simp [subs]
    | succ d =>
      rw [subs, List.mem_append]
      by_cases hi : i ∈ S
      · right
        rw [List.mem_map]
        refine ⟨_, ih (S := S.erase i) (d := d) ?_, add_sum_erase S (fun a => 2 ^ a) hi⟩
        rw [mem_powersetCard, card_erase_of_mem hi, h2]
        refine ⟨fun a ha => ?_, rfl⟩
        have := mem_range.mp (h1 (mem_of_mem_erase ha))
        have := ne_of_mem_erase ha
        exact mem_range.mpr (by omega)
      · left
        refine ih (mem_powersetCard.mpr ⟨fun a ha => ?_, h2⟩)
        have := mem_range.mp (h1 ha)
        have : a ≠ i := fun e => hi (e ▸ ha)
        exact mem_range.mpr (by omega)

/-- A code for `F` from a code for `F` without the vertex `u`. -/
lemma exists_ext {F : SimpleGraph V} {u : V} {i M : ℕ} (hi : i < 15)
    (h : InCode (del F {u}) i M) : ∃ w ∈ subs i (F.degree u), InCode F (i + 1) (ins i w M) := by
  obtain ⟨φ, hφ⟩ := exists_lab_of_del h
  have := Lab.add (s := ∅) hi (notMem_empty u) (by simpa using hφ) (sdiff_empty) rfl
  exact ⟨_, mem_subs this.1, this.2.inCode⟩

/-- An isolated vertex and a further vertex are deleted together. -/
lemma not_packs_del_isolated {F : SimpleGraph V} (hF : ¬ SelfPacks F) (v : V) {z : V}
    (hz : F.degree z = 0) : ¬ SelfPacks (del F {v, z}) := fun h =>
  hF (selfPacks_of_isolated (no_adj_of_degree_eq_zero hz) (packOff_of_del h))

lemma two_mul_esz_le {F : SimpleGraph V} {D : ℕ} (hD : ∀ x, F.degree x ≤ D) :
    2 * esz F ≤ Fintype.card V * D := by
  rw [esz_eq, ← F.sum_degrees_eq_twice_card_edges]
  simpa using sum_le_card_nsmul univ (fun x => F.degree x) D fun x _ => hD x

/-- Deleting a neighbour lowers the degree. -/
lemma degree_del_lt {F : SimpleGraph V} {s : Finset V} {u : V} (hu : u ∈ s) (x : {x // x ∉ s})
    (h : F.Adj u x) : (del F s).degree x + 1 ≤ F.degree x.1 := by
  have h1 : (del F s).degree x ≤ ((F.neighborFinset x.1).erase u).card := by
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
    rw [mem_coe, mem_neighborFinset] at hy
    rw [mem_coe, mem_erase, mem_neighborFinset]
    exact ⟨fun e => y.2 (e ▸ hu), hy⟩
  rw [card_erase_of_mem (by simpa using h.symm), card_neighborFinset_eq_degree] at h1
  have : 0 < F.degree x.1 := (F.degree_pos_iff_exists_adj _).mpr ⟨u, h.symm⟩
  omega

lemma del_degree_le {F : SimpleGraph V} {D : ℕ} (hD : ∀ x, F.degree x ≤ D) (s : Finset V)
    (x : {x // x ∉ s}) : (del F s).degree x ≤ D := (degree_del_le F s x).trans (hD _)

lemma card_del_one (u : V) : Fintype.card {x // x ∉ ({u} : Finset V)} = Fintype.card V - 1 := by
  rw [card_del, card_singleton]

lemma card_del_two {u v : V} (h : u ≠ v) :
    Fintype.card {x // x ∉ ({u, v} : Finset V)} = Fintype.card V - 2 := by
  rw [card_del, card_pair h]

/-- Reinsertion of a vertex of degree at most two into a subcubic graph. -/
lemma not_packs_del_low {F : SimpleGraph V} (hF : ¬ SelfPacks F) (hD : ∀ x, F.degree x ≤ 3)
    (hn : 13 ≤ Fintype.card V) {u : V} (hu : F.degree u ≤ 2) : ¬ SelfPacks (del F {u}) := fun h =>
  hF (selfPacks_of_insert hD (fun x _ => hD x) le_rfl (by omega) (packOff_of_del h))

/-! ## Orders eight to twelve -/

lemma mem_lowVecs {n a b c d s : ℕ} (h : b + c + a + d = n) (h' : b + 2 * c + 3 * d = 2 * s)
    (h0 : 0 < a → n ≤ d + 1) (h1 : 0 < b → n ≤ d + 2) (h2 : 0 < c → n ≤ d + 3) :
    [(1, b), (2, c), (0, a), (3, d)] ∈ lowVecs n := by
  rw [lowVecs, List.mem_map]
  refine ⟨(a, b, c), List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · have ha : a ≤ 1 := by omega
    have hb : b ≤ 2 := by omega
    have hc : c ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide
  · simp only [decide_eq_true_eq]
    omega
  · have : n - (a + b + c) = d := by omega
    simp only [this]

lemma level_subcubic {F : SimpleGraph V} {n : ℕ} {L : List ℕ} (h0 : 0 < n) (hn : n ≤ 15)
    (hV : Fintype.card V = n) (hD : ∀ x, F.degree x ≤ 3) (hF : ¬ SelfPacks F)
    (h : ∀ v ∈ lowVecs n, Cert n L lowClique false v) : ∃ M ∈ L, InCode F n M := by
  obtain ⟨F', g1, g2, g3, g4⟩ := exists_maximal F (t := 3 * n) hD (by
    have := two_mul_esz_le hD; rw [hV] at this; omega)
  have hcl := g4.resolve_left fun e => by
    have := two_mul_esz_le g2; rw [hV] at this; omega
  have hO : Obeys F' lowClique false := by
    refine ⟨fun x y hxy => ?_, by simp⟩
    have e : lowClique (F'.degree x) (F'.degree y) =
        if Nat.ble (F'.degree x) 2 = true then if Nat.ble (F'.degree y) 2 = true then 2 else 0
        else 0 := by rw [lowClique, ifb_eq, ifb_eq]
    rw [e]
    simp only [Nat.ble_eq]
    split_ifs with h1 h2
    · exact ⟨by norm_num, fun _ => hcl x y hxy.symm (by omega) (by omega)⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
  obtain ⟨h2, h3, h4⟩ := counts_cnt F' (ds := [1, 2, 0, 3]) (by decide) (U := univ)
    fun x _ => by have := g2 x; simp only [List.mem_cons, List.not_mem_nil]; omega
  set c := cnt F' univ
  rw [card_univ, hV] at h3
  rw [F'.sum_degrees_eq_twice_card_edges, ← esz_eq] at h4
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at h2 h3 h4
  -- the vertices of degree less than three form a clique
  have hlow : ∀ x, F'.degree x < 3 → n ≤ c 3 + F'.degree x + 1 := by
    intro x hx
    have h5 : (univ.filter (fun y => ¬ F'.degree y = 3)).erase x ⊆ F'.neighborFinset x := by
      intro y hy
      rw [mem_erase, mem_filter] at hy
      rw [mem_neighborFinset]
      exact hcl x y hy.1.symm hx (lt_of_le_of_ne (g2 y) hy.2.2)
    have h6 := card_le_card h5
    rw [card_erase_of_mem (by simp; omega), card_neighborFinset_eq_degree] at h6
    have h7 := card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun y => F'.degree y = 3)
    rw [card_univ, hV] at h7
    change c 3 + _ = n at h7
    omega
  have hlow' : ∀ d < 3, 0 < c d → n ≤ c 3 + d + 1 := fun d hd hcd => by
    obtain ⟨x, hx⟩ := card_pos.mp hcd
    have := (mem_filter.mp hx).2
    have := hlow x (by omega)
    omega
  have l0 := hlow' 0 (by norm_num)
  have l1 := hlow' 1 (by norm_num)
  have l2 := hlow' 2 (by norm_num)
  obtain ⟨M, hM, φ, a1, a2, a3⟩ := cert_sound h0 hn hV hO h2
    (h _ (mem_lowVecs (s := esz F') (by omega) (by omega) (by omega) (by omega) (by omega)))
    (fun hp => hF (hp.mono g1))
  exact ⟨M, hM, φ, a1, a2, fun x y hxy => a3 x y (g1 hxy)⟩

lemma t8 {F : SimpleGraph V} (hV : Fintype.card V = 8) (hD : ∀ x, F.degree x ≤ 3)
    (hF : ¬ SelfPacks F) : ∃ M ∈ listT8, InCode F 8 M :=
  level_subcubic (by norm_num) (by norm_num) hV hD hF cT8

lemma t9 {F : SimpleGraph V} (hV : Fintype.card V = 9) (hD : ∀ x, F.degree x ≤ 3)
    (hF : ¬ SelfPacks F) : ∃ M ∈ listT9, InCode F 9 M :=
  level_subcubic (by norm_num) (by norm_num) hV hD hF cT9

lemma t10 {F : SimpleGraph V} (hV : Fintype.card V = 10) (hD : ∀ x, F.degree x ≤ 3)
    (hF : ¬ SelfPacks F) : ∃ M ∈ listT10, InCode F 10 M :=
  level_subcubic (by norm_num) (by norm_num) hV hD hF cT10

lemma t11 {F : SimpleGraph V} (hV : Fintype.card V = 11) (hD : ∀ x, F.degree x ≤ 3)
    (hF : ¬ SelfPacks F) : ∃ M ∈ listT11, InCode F 11 M :=
  level_subcubic (by norm_num) (by norm_num) hV hD hF cT11

lemma t12 {F : SimpleGraph V} (hV : Fintype.card V = 12) (hD : ∀ x, F.degree x ≤ 3)
    (hF : ¬ SelfPacks F) : ∃ M ∈ listT12, InCode F 12 M :=
  level_subcubic (by norm_num) (by norm_num) hV hD hF cT12

lemma capped_three {F : SimpleGraph V} {t : ℕ} (hD : ∀ x, F.degree x ≤ 3) (h : esz F ≤ t) :
    Capped F 3 t 0 := ⟨h, fun x hx => absurd (hD x) (by omega)⟩

/-! ## Orders thirteen to eighteen -/

/-- A subcubic graph with `2 e(F) ≠ 3 n`, for example one of odd order, has a vertex of degree at
most two. -/
lemma exists_low {F : SimpleGraph V} (hD : ∀ x, F.degree x ≤ 3)
    (h : 2 * esz F ≠ 3 * Fintype.card V) : ∃ u, F.degree u ≤ 2 := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [esz_eq, ← F.sum_degrees_eq_twice_card_edges,
    sum_congr rfl fun x _ => le_antisymm (hD x) (hc x)]
  simp [mul_comm]

lemma t13 {F : SimpleGraph V} (hV : Fintype.card V = 13) (hD : ∀ x, F.degree x ≤ 3)
    (hF : ¬ SelfPacks F) : ∃ M ∈ listE13, InCode F 13 M := by
  obtain ⟨u, hu⟩ := exists_low hD (by omega)
  obtain ⟨M, hM, hin⟩ := t12 (by rw [card_del_one, hV]) (del_degree_le hD _)
    (not_packs_del_low hF hD (by omega) hu)
  obtain ⟨w, hw, hin'⟩ := exists_ext (by norm_num) hin
  have he := two_mul_esz_le hD
  refine (cX13s.sound ((capped_three hD (by omega)).fits (by norm_num) (by norm_num) hV
    (by decide) (by norm_num)) hF ⟨M, hM, w, ?_, hin'⟩).elim hF (by simp)
  rw [List.mem_append, List.mem_append]
  interval_cases F.degree u <;> simp [hw]

lemma t14 {F : SimpleGraph V} (hV : Fintype.card V = 14) (hD : ∀ x, F.degree x ≤ 3)
    (hF : ¬ SelfPacks F) (hlow : ∃ u, F.degree u ≤ 2) : ∃ M ∈ listE14, InCode F 14 M := by
  obtain ⟨u, hu⟩ := hlow
  obtain ⟨M, hM, hin⟩ := t13 (by rw [card_del_one, hV]) (del_degree_le hD _)
    (not_packs_del_low hF hD (by omega) hu)
  obtain ⟨w, hw, hin'⟩ := exists_ext (by norm_num) hin
  have he := two_mul_esz_le hD
  refine (cX14s.sound ((capped_three hD (by omega)).fits (by norm_num) (by norm_num) hV
    (by decide) (by norm_num)) hF ⟨M, hM, w, ?_, hin'⟩).elim hF (by simp)
  rw [List.mem_append, List.mem_append]
  interval_cases F.degree u <;> simp [hw]

/-- If deleting `u` leaves a cubic graph, then `u` is isolated and all others have degree 3. -/
lemma isolated_of_cubic {F : SimpleGraph V} (hD : ∀ x, F.degree x ≤ 3) {u : V}
    (h : ¬ ∃ x, (del F {u}).degree x ≤ 2) :
    F.degree u = 0 ∧ ∀ x, x ≠ u → F.degree x = 3 := by
  push Not at h
  constructor
  · by_contra h0
    obtain ⟨x, hx⟩ := (F.degree_pos_iff_exists_adj u).mp (Nat.pos_of_ne_zero h0)
    have h1 := degree_del_lt (mem_singleton_self u) ⟨x, by simpa using hx.ne.symm⟩ hx
    have h2 := h ⟨x, by simpa using hx.ne.symm⟩
    have := hD x
    dsimp only at h1
    omega
  · intro x hx
    have h1 := degree_del_le F {u} ⟨x, by simpa using hx⟩
    have h2 := h ⟨x, by simpa using hx⟩
    have := hD x
    dsimp only at h1
    omega

lemma t15 {F : SimpleGraph V} (hV : Fintype.card V = 15) (hD : ∀ x, F.degree x ≤ 3) :
    SelfPacks F := by
  by_contra hF
  obtain ⟨u, hu⟩ := exists_low hD (by omega)
  by_cases hlow : ∃ x, (del F {u}).degree x ≤ 2
  · obtain ⟨M, hM, hin⟩ := t14 (by rw [card_del_one, hV]) (del_degree_le hD _)
      (not_packs_del_low hF hD (by omega) hu) hlow
    obtain ⟨w, hw, hin'⟩ := exists_ext (by norm_num) hin
    have he := two_mul_esz_le hD
    obtain ⟨M', hM', _⟩ := (cX15s.sound ((capped_three hD (by omega)).fits (by norm_num)
      (by norm_num) hV (by decide) (by norm_num)) hF ⟨M, hM, w, by
        rw [List.mem_append, List.mem_append]
        interval_cases F.degree u <;> simp [hw], hin'⟩).elim hF (by simp)
    exact absurd hM' (by simp)
  · obtain ⟨h0, h3⟩ := isolated_of_cubic hD hlow
    obtain ⟨v, hv⟩ : ∃ v, v ≠ u := Fintype.exists_ne_of_one_lt_card (by omega) u
    have hcard : Fintype.card {x // x ∉ ({v, u} : Finset V)} = 13 := by rw [card_del_two hv, hV]
    obtain ⟨M, hM, φ, a1, a2, a3⟩ := t13 hcard (del_degree_le hD _) (not_packs_del_isolated hF v h0)
    obtain rfl : M = _ := List.mem_singleton.mp hM
    obtain ⟨e, he⟩ := exists_labelling hcard a1 a2
    set x := e.symm 12 with hx
    have hx2 := x.2
    rw [mem_insert, mem_singleton, not_or] at hx2
    have hex : ∃ y ∈ F.neighborFinset x.1, y ≠ v := by
      by_contra hc
      push Not at hc
      have h4 : F.neighborFinset x.1 ⊆ {v} := fun y hy => mem_singleton.mpr (hc y hy)
      have := card_le_card h4
      rw [card_neighborFinset_eq_degree, h3 _ hx2.2, card_singleton] at this
      omega
    obtain ⟨y, hy, hyv⟩ := hex
    rw [mem_neighborFinset] at hy
    have hyu : y ≠ u := fun e => no_adj_of_degree_eq_zero h0 x.1 (e ▸ hy.symm)
    have := a3 x ⟨y, by simp [hyv, hyu]⟩ hy
    rw [← he, hx, Equiv.apply_symm_apply] at this
    have h6 : ∀ T ∈ listE13, rowOf T 12 = 0 := by decide +kernel
    rw [Adj', show ((12 : Fin 13) : ℕ) = 12 by rfl, h6 _ hM] at this
    simp at this

lemma t16 {F : SimpleGraph V} (hV : Fintype.card V = 16) (hD : ∀ x, F.degree x ≤ 3)
    (hlow : ∃ u, F.degree u ≤ 2) : SelfPacks F := by
  by_contra hF
  obtain ⟨u, hu⟩ := hlow
  exact not_packs_del_low hF hD (by omega) hu
    (t15 (by rw [card_del_one, hV]) (del_degree_le hD _))

lemma t17 {F : SimpleGraph V} (hV : Fintype.card V = 17) (hD : ∀ x, F.degree x ≤ 3) :
    SelfPacks F := by
  by_contra hF
  obtain ⟨u, hu⟩ := exists_low hD (by omega)
  by_cases hlow : ∃ x, (del F {u}).degree x ≤ 2
  · exact not_packs_del_low hF hD (by omega) hu
      (t16 (by rw [card_del_one, hV]) (del_degree_le hD _) hlow)
  · obtain ⟨h0, -⟩ := isolated_of_cubic hD hlow
    obtain ⟨v, hv⟩ : ∃ v, v ≠ u := Fintype.exists_ne_of_one_lt_card (by omega) u
    exact not_packs_del_isolated hF v h0 (t15 (by rw [card_del_two hv, hV]) (del_degree_le hD _))

lemma t18 {F : SimpleGraph V} (hV : Fintype.card V = 18) (hD : ∀ x, F.degree x ≤ 3)
    (hlow : ∃ u, F.degree u ≤ 2) : SelfPacks F := by
  by_contra hF
  obtain ⟨u, hu⟩ := hlow
  exact not_packs_del_low hF hD (by omega) hu
    (t17 (by rw [card_del_one, hV]) (del_degree_le hD _))

/-! ## The subcubic theorem -/

noncomputable instance (T a b : ℕ) : Decidable (Adj' T a b) :=
  inferInstanceAs (Decidable (_ = true))

/-- A graph which agrees with a code is isomorphic to the coded graph. -/
lemma nonempty_iso_of_code {F : SimpleGraph V} {n T : ℕ} (hV : Fintype.card V = n)
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (h : ∀ a b : Fin n, a < b → (Adj' T a b ↔ G.Adj (π a) (π b)))
    (hF : ∃ φ : V → ℕ, Function.Injective φ ∧ (∀ x, φ x < n) ∧
      ∀ x y, φ x < φ y → (F.Adj x y ↔ Adj' T (φ x) (φ y))) : Nonempty (F ≃g G) := by
  obtain ⟨φ, h1, h2, h3⟩ := hF
  obtain ⟨e, he⟩ := exists_labelling hV h1 h2
  have key : ∀ x y, φ x < φ y → (G.Adj (π (e x)) (π (e y)) ↔ F.Adj x y) := fun x y hlt => by
    rw [h3 x y hlt, ← h _ _ (by rw [Fin.lt_def, he, he]; exact hlt), he, he]
  refine ⟨⟨e.trans π, fun {x y} => ?_⟩⟩
  change G.Adj (π (e x)) (π (e y)) ↔ _
  rcases lt_trichotomy (φ x) (φ y) with h | h | h
  · exact key x y h
  · rw [h1 h]; simp
  · rw [G.adj_comm, F.adj_comm]; exact key y x h

lemma s11 {F : SimpleGraph V} (hV : Fintype.card V = 11) (hD : ∀ x, F.degree x ≤ 3)
    (h : esz F ≤ 12) (hF : ¬ SelfPacks F) : IsException F := by
  rcases cDT11.sound ((capped_three hD h).fits (by norm_num) (by norm_num) hV (by decide)
    (by norm_num)) hF (t11 hV hD hF) with ⟨h, _⟩ | ⟨M, hM, _⟩ | h
  · exact absurd h (by simp)
  · exact absurd hM (by simp)
  · exact Or.inl (nonempty_iso_of_code hV _ (Equiv.addRight 8) (by decide +kernel) h)

lemma s14 {F : SimpleGraph V} (hV : Fintype.card V = 14) (hD : ∀ x, F.degree x ≤ 3)
    (h : esz F ≤ 18) (hF : ¬ SelfPacks F) : IsException F := by
  rcases cDT14.sound ((capped_three hD h).fits (by norm_num) (by norm_num) hV (by decide)
    (by norm_num)) hF (t14 hV hD hF (exists_low hD (by omega))) with ⟨h, _⟩ | ⟨M, hM, _⟩ | h
  · exact absurd h (by simp)
  · exact absurd hM (by simp)
  · exact Or.inr (nonempty_iso_of_code hV _ (Equiv.refl _) (by decide +kernel) h)

lemma packs_of_descent {F : SimpleGraph V} {n t : ℕ} {prs Ms : List ℕ}
    (hc : DescCert n [] ⟨3, t, 0, false, 0, prs⟩ Ms) (h0 : 0 < n) (hn : n ≤ 15)
    (hV : Fintype.card V = n) (hprs : prs = pairs n) (hD : ∀ x, F.degree x ≤ 3) (h : esz F ≤ t)
    (hM : ¬ SelfPacks F → ∃ M ∈ Ms, InCode F n M) : SelfPacks F := by
  by_contra hF
  obtain ⟨M, hM, _⟩ := (hc.sound ((capped_three hD h).fits h0 hn hV hprs (by omega)) hF
    (hM hF)).elim hF (by simp)
  exact absurd hM (by simp)

lemma s9 {F : SimpleGraph V} (hV : Fintype.card V = 9) (hD : ∀ x, F.degree x ≤ 3)
    (h : esz F ≤ 8) : SelfPacks F :=
  packs_of_descent cDT9 (by norm_num) (by norm_num) hV (by decide) hD h (t9 hV hD)

lemma s10 {F : SimpleGraph V} (hV : Fintype.card V = 10) (hD : ∀ x, F.degree x ≤ 3)
    (h : esz F ≤ 11) : SelfPacks F :=
  packs_of_descent cDT10 (by norm_num) (by norm_num) hV (by decide) hD h (t10 hV hD)

lemma packs_of_esz {F : SimpleGraph V} (h : esz F + 2 ≤ Fintype.card V) : SelfPacks F :=
  selfPacks_of_size F h

/-- The classification for maximum degree at most three. -/
theorem subcubic_main {F : SimpleGraph V} (hD : ∀ x, F.degree x ≤ 3) (h4 : 7 ≤ 2 * Fintype.card V)
    (h : ∀ x, esz F + F.degree x + 7 ≤ 2 * Fintype.card V) (hF : ¬ SelfPacks F) :
    IsException F := by
  by_cases h3 : ∃ x, F.degree x = 3
  · obtain ⟨x, hx⟩ := h3
    have hx := hx ▸ h x
    rcases Nat.lt_or_ge (Fintype.card V) 9 with hn | hn
    · exact absurd (packs_of_esz (by omega)) hF
    rcases Nat.lt_or_ge 18 (Fintype.card V) with hn' | hn'
    · exact absurd (selfPacks_of_degree hD (by omega)) hF
    interval_cases hV : Fintype.card V
    · exact absurd (s9 hV hD (by omega)) hF
    · exact absurd (s10 hV hD (by omega)) hF
    · exact s11 hV hD (by omega) hF
    · exact absurd (packs_of_descent cDT12 (by norm_num) (by norm_num) hV (by decide) hD
        (by omega) (t12 hV hD)) hF
    · exact absurd (packs_of_descent cDT13 (by norm_num) (by norm_num) hV (by decide) hD
        (by omega) (t13 hV hD)) hF
    · exact s14 hV hD (by omega) hF
    · exact absurd (t15 hV hD) hF
    · exact absurd (t16 hV hD (exists_low hD (by omega))) hF
    · exact absurd (t17 hV hD) hF
    · exact absurd (t18 hV hD (exists_low hD (by omega))) hF
  push Not at h3
  have hD2 : ∀ x, F.degree x ≤ 2 := fun x => by have := hD x; have := h3 x; omega
  refine absurd ?_ hF
  rcases Nat.lt_or_ge 8 (Fintype.card V) with hn | hn
  · exact selfPacks_of_degree hD2 (by omega)
  by_cases h2 : ∃ x, F.degree x = 2
  · obtain ⟨x, hx⟩ := h2
    have hx := hx ▸ h x
    rcases hn.lt_or_eq with hn | hV
    · exact packs_of_esz (by omega)
    · exact packs_of_descent cDT8 (by norm_num) (by norm_num) hV (by decide) hD (by omega)
        (t8 hV hD)
  push Not at h2
  exact selfPacks_of_degree (D := 1) (fun x => by have := hD2 x; have := h2 x; omega) (by omega)

end ZakSelfEmbedding
