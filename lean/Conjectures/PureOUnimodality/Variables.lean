import Conjectures.PureOUnimodality.Links

/-!
# Positive link values: the contribution of one variable

Sections 7.1 to 7.3 of the written proof. The number `q2 S x` is twice the number `q(x)` of the text.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {S : Finset (Multiset V)}

/-- `2 q(x)`, in terms of the link of `x`. -/
def q2 (S : Finset (Multiset V)) (x : V) : ℤ :=
  2 * (sh (lk S x)).card - 2 * (vs (sh (lk S x))).card - loops (sh (lk S x)) +
    3 * dg (sh (lk S x)) x + 2 * (if {x, x} ∈ sh (lk S x) then 1 else 0) - 2

/-- `D` consists of four variables, and some members of `S` have exactly the twenty cubics on `D` as
their divisors of degree three. -/
def FullQ (S : Finset (Multiset V)) (D : Finset V) : Prop :=
  D.card = 4 ∧ ∃ T ⊆ S, sh T = mon D 3

/-- Hypothesis (H1): no five variables have thirty of their cubics in `C(S)`. -/
def HOne (S : Finset (Multiset V)) : Prop := ∀ K : Finset V, K.card = 5 → (sh S ∩ mon K 3).card ≤ 29

theorem mem_vs_self {x : V} : x ∈ vs S ↔ (lk S x).Nonempty := by
  rw [mem_vs]
  constructor
  · rintro ⟨w, hw, hx⟩
    exact ⟨w.erase x, mem_lk.2 (by rwa [Multiset.cons_erase hx])⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, mem_lk.1 hu, Multiset.mem_cons_self _ _⟩

theorem sh_mulv (G : Finset (Multiset V)) (x : V) :
    sh (G.map (mulv x)) = (sh G).map (mulv x) ∪ G := by
  ext u
  simp only [mem_sh, mem_union, Finset.mem_map, mulv_apply]
  constructor
  · rintro ⟨v, γ, hγ, h⟩
    rcases Multiset.cons_eq_cons.1 h with ⟨-, rfl⟩ | ⟨-, t, rfl, rfl⟩
    · exact Or.inr hγ
    · exact Or.inl ⟨t, ⟨v, hγ⟩, rfl⟩
  · rintro (⟨t, ⟨v, hv⟩, rfl⟩ | h)
    · exact ⟨v, _, hv, Multiset.cons_swap _ _ _⟩
    · exact ⟨x, u, h, rfl⟩

theorem loops_le {B : Finset (Multiset V)} (hB : Quads B) : loops B ≤ (vs B).card := by
  refine (card_le_card fun u hu => ?_).trans (card_image_le (s := vs B) (f := fun y => {y, y}))
  obtain ⟨h1, h2⟩ := mem_filter.1 hu
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hB u h1]; omega : 0 < u.card)
  obtain ⟨z, rfl⟩ := eq_pair (hB u h1) hy
  obtain ⟨a, ha⟩ := card_eq_one.1 h2
  have hya : y ∈ ({y, z} : Multiset V).toFinset := by simp
  have hza : z ∈ ({y, z} : Multiset V).toFinset := by simp
  rw [ha, mem_singleton] at hya hza
  rw [hya, hza]
  exact mem_image_of_mem _ (mem_vs.2 ⟨_, h1, by simp [hya]⟩)

/-- Comparison of a link with a core, inequality (8). -/
theorem compare {B B' : Finset (Multiset V)} (hB : Quads B) (hs : B' ⊆ B)
    (h2 : ∀ y ∈ vs B, 2 ≤ dg B y) :
    2 * (B'.card : ℤ) - 2 * (vs B').card - loops B' ≤ 2 * B.card - 2 * (vs B).card - loops B ∧
      3 * (B'.card : ℤ) - 2 * (vs B').card ≤ 3 * B.card - 2 * (vs B).card ∧
      loops B' ≤ loops B := by
  have h3 := sum_dg hB
  have h4 := sum_dg fun u hu => hB u (hs hu)
  have h5 : ∑ y ∈ vs B', ((dg B' y : ℤ) - 2) ≤ ∑ y ∈ vs B, ((dg B y : ℤ) - 2) := by
    refine (sum_le_sum fun y _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (vs_mono hs) fun y hy _ => ?_)
    · have := dg_mono hs y
      omega
    · have := h2 y hy
      omega
  have h6 : loops B' ≤ loops B := card_le_card (filter_subset_filter _ hs)
  have h7 := card_le_card hs
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at h5
  exact ⟨by linarith, by omega, h6⟩

variable [Fintype V]

section
variable (hV : Fintype.card V = 12) (hS : Quartics S) (h1 : HOne S) (h2 : lam S ≤ 75)
include hV hS h1 h2

/-- Section 7.1. -/
theorem self_mem_core {x : V} {Γ : Finset (Multiset V)} (hsub : Γ ⊆ lk S x) (hne : Γ.Nonempty)
    (hg : Good Γ) (hc : 1 ≤ chi Γ) : x ∈ vs (sh Γ) := by
  by_contra hx
  have hxΓ : ∀ γ ∈ Γ, x ∉ γ := fun γ hγ hxγ =>
    hx ((mem_mon.1 (triangles_subset hg.cubics hγ)).2 x hxγ)
  have hsub' : Γ.map (mulv x) ⊆ S := fun w hw => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hw
    exact mem_lk.1 (hsub hγ)
  have e1 : (sh (Γ.map (mulv x))).card = (sh Γ).card + Γ.card := by
    rw [sh_mulv, card_union_of_disjoint, card_map]
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hu
    exact hxΓ _ hu' (Multiset.mem_cons_self _ _)
  have e2 : (sh (sh (Γ.map (mulv x)))).card = (vs (sh Γ)).card + (sh Γ).card := by
    rw [sh_mulv, sh_union, sh_mulv, union_assoc, union_self, card_union_of_disjoint, card_map,
      sh_quads hg.cubics.sh, card_map]
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hu
    exact hx (mem_vs.2 ⟨_, hu', Multiset.mem_cons_self _ _⟩)
  have e3 := lam_mono (by omega) hS hsub'
  unfold lam at e3 h2
  have e4 := hg.card_ge hne
  have e5 := hg.two_mul
  have hc' := hc
  unfold chi at hc'
  rcases (by omega : (vs (sh Γ)).card = 4 ∨ (vs (sh Γ)).card = 5 ∨ (vs (sh Γ)).card = 6 ∨
    (vs (sh Γ)).card = 7 ∨ 8 ≤ (vs (sh Γ)).card) with ha | ha | ha | ha | ha
  · obtain ⟨e6, e7⟩ := hg.of_four hc ha
    have e8 : (sh Γ).card = 10 := by rw [e6, card_mon, ha]; simp [Nat.multichoose]
    have e9 : Γ.card = 20 := by rw [e7, card_mon, ha]; simp [Nat.multichoose]
    have e10 := h1 (insert x (vs (sh Γ))) (by rw [card_insert_of_notMem hx, ha])
    have e11 : sh (Γ.map (mulv x)) ⊆ sh S ∩ mon (insert x (vs (sh Γ))) 3 := by
      refine subset_inter (sh_mono hsub') ?_
      rw [sh_mulv]
      refine union_subset (fun u hu => ?_)
        ((triangles_subset hg.cubics).trans (mon_mono (subset_insert _ _) _))
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hu
      exact cons_mem_mon.2 ⟨mem_insert_self _ _,
        mon_mono (subset_insert _ _) _ (edges_subset hg.cubics ht)⟩
    have := card_le_card e11
    omega
  · have := hg.of_five hc ha
    omega
  · have := hg.of_six hc ha
    omega
  · have := hg.of_seven hc ha
    omega
  · omega

/-- Section 7.3, together with 7.1. -/
theorem var_bounds (hR : Robust S) {x : V} (hx : x ∈ vs S) (hchi : 1 ≤ chi (lk S x)) :
    x ∈ vs (sh (lk S x)) ∧
    ((∃ D, FullQ S D ∧ x ∈ D ∧ 20 ≤ q2 S x ∧
      22 ≤ 3 * ((sh (lk S x)).card : ℤ) - 2 * (vs (sh (lk S x))).card) ∨
    (∃ A : Finset V, A ⊆ vs S ∧ x ∈ A ∧ A.card = 5 ∧
      14 ≤ ((sh S ∩ mon A 3).filter (x ∈ ·)).card ∧ 28 ≤ q2 S x ∧ 14 ≤ (sh (lk S x)).card ∧
      32 ≤ 3 * ((sh (lk S x)).card : ℤ) - 2 * (vs (sh (lk S x))).card) ∨
    (∃ A : Finset V, A ⊆ vs S ∧ x ∈ A ∧ A.card = 6 ∧ 26 ≤ q2 S x ∧ 17 ≤ (sh (lk S x)).card ∧
      39 ≤ 3 * ((sh (lk S x)).card : ℤ) - 2 * (vs (sh (lk S x))).card) ∨
    ∃ A : Finset V, A ⊆ vs S ∧ x ∈ A ∧ 7 ≤ A.card ∧ 24 ≤ q2 S x) := by
  have hne := mem_vs_self.1 hx
  obtain ⟨Γ, hc⟩ := exists_core (hS.lk x) hne (fun y hy => two_le_dg hS hR hy) (by omega)
  have hg := hc.good (hS.lk x)
  have hc1 := hchi.trans hc.le
  have hxA := self_mem_core hV hS h1 h2 hc.sub hc.ne hg hc1
  have hsB := sh_mono hc.sub
  refine ⟨vs_mono hsB hxA, ?_⟩
  obtain ⟨c1, c2, -⟩ := compare (hS.lk x).sh hsB fun y hy => two_le_dg hS hR hy
  have c3 := dg_mono hsB x
  have c4 := hg.four x hxA
  have c5 := loops_le hg.cubics.sh
  have c6 := hg.two_mul
  have c7 := hg.card_ge hc.ne
  have hAS : vs (sh Γ) ⊆ vs S := fun y hy => by
    obtain ⟨u, hu, hyu⟩ := mem_vs.1 hy
    obtain ⟨v, hv⟩ := mem_sh.1 hu
    exact mem_vs.2 ⟨_, mem_lk.1 (hc.sub hv),
      Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hyu)⟩
  have hloop : dg (sh Γ) x = (vs (sh Γ)).card →
      (if ({x, x} : Multiset V) ∈ sh (lk S x) then (1 : ℤ) else 0) = 1 := fun h => by
    rw [dg_eq hg.cubics.sh] at h
    have h' : nb (sh Γ) x = vs (sh Γ) := eq_of_subset_of_card_le (filter_subset _ _) h.ge
    have h'' : x ∈ nb (sh Γ) x := by rw [h']; exact hxA
    rw [ite_eq_left (hsB (mem_nb.1 h''))]
  have hif : (0 : ℤ) ≤ if ({x, x} : Multiset V) ∈ sh (lk S x) then 1 else 0 := by
    split_ifs <;> norm_num
  have hdle : dg (sh Γ) x ≤ (vs (sh Γ)).card := by
    rw [dg_eq hg.cubics.sh]; exact card_le_card (filter_subset _ _)
  have hB1 := card_le_card hsB
  unfold q2
  rcases (by omega : (vs (sh Γ)).card = 4 ∨ (vs (sh Γ)).card = 5 ∨ (vs (sh Γ)).card = 6 ∨
    7 ≤ (vs (sh Γ)).card) with ha | ha | ha | ha
  · left
    obtain ⟨e6, e7⟩ := hg.of_four hc1 ha
    have e8 : (sh Γ).card = 10 := by rw [e6, card_mon, ha]; simp [Nat.multichoose]
    have hl := hloop (by omega)
    refine ⟨vs (sh Γ), ⟨ha, Γ.map (mulv x), fun w hw => ?_, ?_⟩, hxA, ?_, ?_⟩
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hw
      exact mem_lk.1 (hc.sub hγ)
    · rw [sh_mulv, ← e7, union_eq_right]
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hu
      rw [e7]
      rw [e6] at ht
      exact cons_mem_mon.2 ⟨hxA, ht⟩
    · rw [hl]; omega
    · omega
  · right; left
    -- the cubics of `C` on the five vertices
    have e1 : (sh Γ).map (mulv x) ⊆ (sh S ∩ mon (vs (sh Γ)) 3).filter (x ∈ ·) := fun u hu => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hu
      refine mem_filter.2 ⟨mem_inter.2 ⟨?_, cons_mem_mon.2 ⟨hxA, edges_subset hg.cubics ht⟩⟩,
        Multiset.mem_cons_self _ _⟩
      have := hsB ht
      rwa [sh_lk, mem_lk] at this
    have e2 : Γ.filter (x ∉ ·) ⊆ (sh S ∩ mon (vs (sh Γ)) 3).filter (x ∉ ·) := fun γ hγ => by
      rw [mem_filter] at hγ ⊢
      exact ⟨mem_inter.2 ⟨mem_sh.2 ⟨x, mem_lk.1 (hc.sub hγ.1)⟩,
        triangles_subset hg.cubics hγ.1⟩, hγ.2⟩
    have e3 := card_le_card e1
    have e4 := card_le_card e2
    rw [card_map] at e3
    have e5 := card_filter_add_card_filter_not (s := sh S ∩ mon (vs (sh Γ)) 3) (x ∈ ·)
    have e6 := card_filter_add_card_filter_not (s := Γ) (x ∈ ·)
    have e7 := h1 _ ha
    have e8 := card_at_le hg.cubics x
    have e9 := hg.of_five hc1 ha
    have hd : dg (sh Γ) x = 5 := by
      by_contra hd
      have hd : dg (sh Γ) x = 4 := by omega
      rw [hd] at e8
      simp only [Nat.multichoose] at e8
      omega
    have h14 : (sh Γ).card = 14 := by
      rw [hd] at e8
      simp only [Nat.multichoose] at e8
      omega
    have hl := hloop (by omega)
    exact ⟨vs (sh Γ), hAS, hxA, ha, by omega, by rw [hl]; omega, by omega, by omega⟩
  · right; right; left
    have := hg.of_six hc1 ha
    exact ⟨vs (sh Γ), hAS, hxA, ha, by omega, by omega, by omega⟩
  · right; right; right
    exact ⟨vs (sh Γ), hAS, hxA, ha, by omega⟩

end

section formula

omit [Fintype V]

theorem sum_count {G : Finset (Multiset V)} {k : ℕ} (hG : ∀ m ∈ G, m.card = k) {X : Finset V}
    (hX : ∀ m ∈ G, ∀ a ∈ m, a ∈ X) :
    ∑ x ∈ X, ∑ j ∈ range k, (G.filter fun m => j < m.count x).card = k * G.card := by
  have h1 : ∀ m ∈ G, ∑ x ∈ X, ∑ j ∈ range k, (if j < m.count x then 1 else 0) = k := fun m hm => by
    rw [← hG m hm, ← Multiset.sum_count_eq_card (hX m hm), sum_congr rfl]
    intro x _
    rw [Multiset.sum_count_eq_card (hX m hm), ← sum_filter, sum_const, smul_eq_mul, mul_one]
    have : (range m.card).filter (· < m.count x) = range (m.count x) := by
      ext j
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun h => h.trans_le (Multiset.count_le_card _ _)
    rw [this, card_range]
  calc _ = ∑ x ∈ X, ∑ j ∈ range k, ∑ m ∈ G, (if j < m.count x then 1 else 0) := by
        simp only [card_filter]
    _ = ∑ m ∈ G, ∑ x ∈ X, ∑ j ∈ range k, (if j < m.count x then 1 else 0) := by
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    _ = k * G.card := by rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]

theorem vs_of_mem_sh {G : Finset (Multiset V)} : ∀ m ∈ sh G, ∀ a ∈ m, a ∈ vs G := fun m hm a ha => by
  obtain ⟨v, hv⟩ := mem_sh.1 hm
  exact mem_vs.2 ⟨_, hv, Multiset.mem_cons_of_mem ha⟩

theorem filter_count_zero (G : Finset (Multiset V)) (x : V) :
    (G.filter fun m => 0 < m.count x).card = (lk G x).card := by
  simp only [Multiset.count_pos]
  rw [filter_mem_eq, card_map]

/-- Section 7.2. -/
theorem sum_q2 (hS : Quartics S) (hsq : ∀ x ∈ vs S, x ∈ vs (sh (lk S x))) :
    ∑ x ∈ vs S, q2 S x = 2 * lam S := by
  have hP : ∀ m ∈ sh (sh S), ∀ a ∈ m, a ∈ vs S := fun m hm a ha => by
    obtain ⟨v, hv⟩ := mem_sh.1 hm
    exact vs_of_mem_sh _ hv a (Multiset.mem_cons_of_mem ha)
  have e1 := sum_count (k := 3) hS.sh (vs_of_mem_sh (G := S))
  have e2 := sum_count (k := 2) hS.sh_sh hP
  have hmem : ∀ x y : V, y ∈ nb (sh (lk S x)) x ↔ x ::ₘ {x, y} ∈ sh S := fun x y => by
    rw [mem_nb, sh_lk, mem_lk]
  have f1 : ∀ x, ((sh S).filter fun m => 1 < m.count x).card = dg (sh (lk S x)) x := fun x => by
    rw [dg_eq (hS.lk x).sh, ← card_image_of_injective (nb (sh (lk S x)) x)
      (f := fun y => x ::ₘ {x, y}) (fun a b h => by simpa [Multiset.insert_eq_cons] using h)]
    congr 1
    ext m
    simp only [mem_filter, mem_image, hmem]
    constructor
    · rintro ⟨hm, hc⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.1 (by omega : 0 < m.count x))
      rw [Multiset.count_cons_self] at hc
      obtain ⟨z, rfl⟩ := eq_pair (by simpa using hS.sh _ hm) (Multiset.count_pos.1 (by omega : 0 < t.count x))
      exact ⟨z, hm, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, by simp [Multiset.insert_eq_cons]⟩
  have f2 : ∀ x, ((sh S).filter fun m => 2 < m.count x).card =
      if {x, x} ∈ sh (lk S x) then 1 else 0 := fun x => by
    have key : ∀ m ∈ (sh S).filter (fun m => 2 < m.count x), m = {x, x, x} := fun m hm => by
      rw [mem_filter] at hm
      have h1 := hS.sh _ hm.1
      have h2 := Multiset.count_le_card x m
      have h3 : m = Multiset.replicate m.card x :=
        Multiset.eq_replicate_card.2 fun b hb => (Multiset.count_eq_card.1 (by omega) b hb).symm
      rw [h3, h1]; rfl
    have hiff : {x, x} ∈ sh (lk S x) ↔ {x, x, x} ∈ sh S := by rw [sh_lk, mem_lk]; rfl
    by_cases h : ({x, x, x} : Multiset V) ∈ sh S
    · rw [ite_eq_left (hiff.2 h)]
      have : (sh S).filter (fun m => 2 < m.count x) = {{x, x, x}} := by
        refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨h, by simp [Multiset.insert_eq_cons]⟩, key⟩
      rw [this]; rfl
    · rw [ite_eq_right fun h' => h (hiff.1 h'), filter_eq_empty_iff.2]
      · rfl
      · intro m hm hc
        exact h (by rw [key m (mem_filter.2 ⟨hm, hc⟩)] at hm; exact hm)
  have f3 : ∀ x ∈ vs S, ((sh (sh S)).filter fun m => 1 < m.count x).card = 1 := fun x hx => by
    refine card_eq_one.2 ⟨{x, x}, eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨(mem_vs_lk hS).1 (hsq x hx), by simp [Multiset.insert_eq_cons]⟩, fun m hm => ?_⟩⟩
    rw [mem_filter] at hm
    have h1 := hS.sh_sh _ hm.1
    have h2 := Multiset.count_le_card x m
    have h3 : m = Multiset.replicate m.card x :=
      Multiset.eq_replicate_card.2 fun b hb => (Multiset.count_eq_card.1 (by omega) b hb).symm
    rw [h3, h1]; rfl
  have f4 : ∑ x ∈ vs S, loops (sh (lk S x)) = ∑ x ∈ vs S, dg (sh (lk S x)) x := by
    have g1 : ∀ x ∈ vs S, loops (sh (lk S x)) =
        ((vs S).filter fun y => y ::ₘ {y, x} ∈ sh S).card := fun x _ => by
      rw [loops, ← card_image_of_injective _ (f := fun y : V => ({y, y} : Multiset V))
        (fun a b h => by
          have h : ({a, a} : Multiset V) = {b, b} := h
          have : a ∈ ({b, b} : Multiset V) := h ▸ (by simp)
          simpa using this)]
      congr 1
      ext u
      simp only [mem_filter, mem_image]
      have hs : ∀ y : V, x ::ₘ ({y, y} : Multiset V) = y ::ₘ {y, x} := fun y => by
        rw [Multiset.insert_eq_cons, Multiset.cons_swap, ← Multiset.insert_eq_cons x,
          Multiset.pair_comm]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1
          (by rw [(hS.lk x).sh u h1]; omega : 0 < u.card)
        obtain ⟨z, rfl⟩ := eq_pair ((hS.lk x).sh u h1) hy
        obtain ⟨a, ha⟩ := card_eq_one.1 h2
        have hya : y ∈ ({y, z} : Multiset V).toFinset := by simp
        have hza : z ∈ ({y, z} : Multiset V).toFinset := by simp
        rw [ha, mem_singleton] at hya hza
        have hzy : z = y := hza.trans hya.symm
        subst hzy
        rw [sh_lk, mem_lk, hs] at h1
        exact ⟨_, ⟨vs_of_mem_sh _ h1 _ (Multiset.mem_cons_self _ _), h1⟩, rfl⟩
      · rintro ⟨y, ⟨-, h⟩, rfl⟩
        rw [sh_lk, mem_lk, hs]
        exact ⟨h, by simp⟩
    have g2 : ∀ x ∈ vs S, dg (sh (lk S x)) x =
        ((vs S).filter fun y => x ::ₘ {x, y} ∈ sh S).card := fun x _ => by
      rw [dg_eq (hS.lk x).sh]
      congr 1
      ext y
      rw [hmem, mem_filter]
      exact ⟨fun h => ⟨vs_of_mem_sh _ h y (by simp), h⟩, fun h => h.2⟩
    rw [sum_congr rfl g1, sum_congr rfl g2]
    simp only [card_filter]
    exact sum_comm
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, sum_add_distrib, filter_count_zero,
    f1] at e1 e2
  rw [sum_congr rfl f3] at e2
  rw [sum_congr rfl fun x _ => f2 x] at e1
  zify at e1 e2 f4
  simp only [q2, sum_sub_distrib, sum_add_distrib, ← mul_sum, card_vs_lk hS]
  simp only [← sh_lk S] at e1
  unfold lam
  simp only [sum_const, nsmul_eq_mul] at e2 ⊢
  linarith

end formula

end PureOUnimodality
