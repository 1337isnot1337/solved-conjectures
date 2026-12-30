import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Monomials as multisets, and their divisors

A monomial in variables from `V` is a multiset over `V`; its degree is the cardinality. For a finite
set `G` of monomials of one degree, `sh G` is the set of divisors with degree one less.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The monomials dividing a member of `G` with degree one less. -/
def sh (G : Finset (Multiset V)) : Finset (Multiset V) :=
  G.biUnion fun w => w.toFinset.image fun v => w.erase v

theorem mem_sh {G : Finset (Multiset V)} {u : Multiset V} : u ∈ sh G ↔ ∃ v, v ::ₘ u ∈ G := by
  simp only [sh, mem_biUnion, mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨w, hw, v, hv, rfl⟩
    exact ⟨v, by rwa [Multiset.cons_erase hv]⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, hv, v, Multiset.mem_cons_self _ _, Multiset.erase_cons_head _ _⟩

theorem sh_mono {G H : Finset (Multiset V)} (h : G ⊆ H) : sh G ⊆ sh H := fun u hu => by
  rw [mem_sh] at hu ⊢
  exact hu.imp fun v hv => h hv

theorem sh_union (G H : Finset (Multiset V)) : sh (G ∪ H) = sh G ∪ sh H := by
  ext u
  simp only [mem_sh, mem_union, exists_or]

@[simp] theorem sh_empty : sh (∅ : Finset (Multiset V)) = ∅ := rfl

theorem sh_nonempty {G : Finset (Multiset V)} {k : ℕ} (hG : ∀ w ∈ G, w.card = k + 1)
    (h : G.Nonempty) : (sh G).Nonempty := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hG w hw]; omega : 0 < w.card)
  exact ⟨w.erase v, mem_sh.2 ⟨v, by rwa [Multiset.cons_erase hv]⟩⟩

theorem card_of_mem_sh {G : Finset (Multiset V)} {k : ℕ} (hG : ∀ w ∈ G, w.card = k + 1) :
    ∀ u ∈ sh G, u.card = k := fun u hu => by
  obtain ⟨v, hv⟩ := mem_sh.1 hu
  simpa using hG _ hv

theorem subset_map_ex {α β : Type*} [DecidableEq β] {f : α ↪ β} {s : Finset α} {t : Finset β}
    (h : t ⊆ s.map f) : ∃ u ⊆ s, t = u.map f := by
  classical
  refine ⟨s.filter fun a => f a ∈ t, filter_subset _ _, ?_⟩
  ext b
  simp only [Finset.mem_map, mem_filter]
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (h hb)
    exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha.2

/-- Renaming variables. -/
def ren (f : V ↪ W) : Multiset V ↪ Multiset W := ⟨Multiset.map f, Multiset.map_injective f.injective⟩

@[simp] theorem ren_apply (f : V ↪ W) (u : Multiset V) : ren f u = u.map f := rfl

theorem sh_map (f : V ↪ W) (G : Finset (Multiset V)) : sh (G.map (ren f)) = (sh G).map (ren f) := by
  ext u
  simp only [mem_sh, Finset.mem_map, ren_apply]
  constructor
  · rintro ⟨v, w, hw, h⟩
    have hv : v ∈ w.map f := by rw [h]; exact Multiset.mem_cons_self _ _
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hv
    refine ⟨w.erase x, ⟨x, by rwa [Multiset.cons_erase hx]⟩, ?_⟩
    rw [Multiset.map_erase _ f.injective, h, Multiset.erase_cons_head]
  · rintro ⟨w, ⟨x, hx⟩, rfl⟩
    exact ⟨f x, _, hx, by simp⟩

/-- The divisors `u` of degree two of `w` such that every cubic between `u` and `w` is in `J`. -/
def lost (w : Multiset V) (J : Finset (Multiset V)) : Finset (Multiset V) :=
  (sh (sh {w})).filter fun u => ∀ m ∈ sh {w}, u ∈ sh {m} → m ∈ J

theorem lost_map (f : V ↪ W) (w : Multiset V) (J : Finset (Multiset V)) :
    lost (ren f w) (J.map (ren f)) = (lost w J).map (ren f) := by
  ext u
  have h1 : sh {ren f w} = (sh {w}).map (ren f) := by rw [← sh_map, Finset.map_singleton]
  simp only [lost, mem_filter, h1, sh_map, Finset.mem_map]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    refine ⟨u, ⟨hu, fun m hm hum => ?_⟩, rfl⟩
    obtain ⟨m', hm', he⟩ := h (ren f m) ⟨m, hm, rfl⟩ (by
      rw [← Finset.map_singleton, sh_map]; exact Finset.mem_map_of_mem _ hum)
    rwa [← (ren f).injective he]
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨m, hm, rfl⟩ hum
    rw [← Finset.map_singleton, sh_map] at hum
    obtain ⟨u', hu', he⟩ := Finset.mem_map.1 hum
    rw [(ren f).injective he] at hu'
    exact ⟨m, h m hm hu', rfl⟩

/-- Twice the weight of a quadric in `ω`: five for squares, six for other quadrics. -/
def wt (u : Multiset V) : ℤ := if u.toFinset.card = 1 then 5 else 6

theorem wt_map (f : V ↪ W) (u : Multiset V) : wt (ren f u) = wt u := by
  simp only [wt, ren_apply, Multiset.toFinset_map, Finset.card_image_of_injective _ f.injective]

theorem exists_ren [Fintype V] {k : ℕ} (hV : k ≤ Fintype.card V) (w : Multiset V)
    (hw : w.card ≤ k) : ∃ (f : Fin k ↪ V) (w0 : Multiset (Fin k)), ren f w0 = w := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_superset_card_eq
    ((Multiset.toFinset_card_le w).trans hw) (by simpa using hV)
  let e : T ≃ Fin k := T.equivFinOfCardEq hc
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _),
    w.attach.map fun x => e ⟨x.1, hT (Multiset.mem_toFinset.2 x.2)⟩, ?_⟩
  simp

theorem exists_sorted (w : Multiset (Fin 4)) (hw : w.card = 4) :
    ∃ a b c d : Fin 4, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ w = {a, b, c, d} := by
  have h1 := Multiset.sort_eq w (· ≤ ·)
  have h2 := Multiset.pairwise_sort w (· ≤ ·)
  have h3 : (w.sort (· ≤ ·)).length = 4 := by rw [Multiset.length_sort, hw]
  match hl : w.sort (· ≤ ·), h3 with
  | [a, b, c, d], _ =>
    rw [hl] at h1 h2
    simp only [List.pairwise_cons, List.mem_cons] at h2
    exact ⟨a, b, c, d, h2.1 b (by simp), h2.2.1 c (by simp), h2.2.2.1 d (by simp), h1.symm⟩

/-- The monomials of degree `k` in the variables `D`. -/
def mon (D : Finset V) (k : ℕ) : Finset (Multiset V) :=
  (univ : Finset (Sym D k)).image fun s => s.1.map Subtype.val

theorem mem_mon {D : Finset V} {k : ℕ} {m : Multiset V} :
    m ∈ mon D k ↔ m.card = k ∧ ∀ a ∈ m, a ∈ D := by
  simp only [mon, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨by simp, fun a ha => ?_⟩
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
    exact x.2
  · rintro ⟨h1, h2⟩
    exact ⟨⟨m.attach.map fun x => ⟨x.1, h2 x.1 x.2⟩, by simpa using h1⟩, by simp⟩

theorem card_mon (D : Finset V) (k : ℕ) : (mon D k).card = D.card.multichoose k := by
  rw [mon, Finset.card_image_of_injective, Finset.card_univ, Sym.card_sym_eq_multichoose,
    Fintype.card_coe]
  intro s t h
  exact Subtype.ext (Multiset.map_injective Subtype.val_injective h)

theorem mon_inter (D E : Finset V) (k : ℕ) : mon D k ∩ mon E k = mon (D ∩ E) k := by
  ext m
  simp only [mem_inter, mem_mon]
  exact ⟨fun h => ⟨h.1.1, fun a ha => ⟨h.1.2 a ha, h.2.2 a ha⟩⟩,
    fun h => ⟨⟨h.1, fun a ha => (h.2 a ha).1⟩, h.1, fun a ha => (h.2 a ha).2⟩⟩

theorem mon_mono {D E : Finset V} (h : D ⊆ E) (k : ℕ) : mon D k ⊆ mon E k := fun m hm => by
  rw [mem_mon] at hm ⊢
  exact ⟨hm.1, fun a ha => h (hm.2 a ha)⟩

theorem cons_mem_mon {D : Finset V} {k : ℕ} {x : V} {m : Multiset V} :
    x ::ₘ m ∈ mon D (k + 1) ↔ x ∈ D ∧ m ∈ mon D k := by
  simp only [mem_mon, Multiset.card_cons, Multiset.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h3⟩

theorem sh_mon {D : Finset V} (hD : D.Nonempty) (k : ℕ) : sh (mon D (k + 1)) = mon D k := by
  ext m
  simp only [mem_sh, cons_mem_mon]
  exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨_, hD.choose_spec, h⟩⟩

/-- Multiplying by a variable. -/
def mulv (x : V) : Multiset V ↪ Multiset V := ⟨fun u => x ::ₘ u, fun _ _ h => by simpa using h⟩

@[simp] theorem mulv_apply (x : V) (u : Multiset V) : mulv x u = x ::ₘ u := rfl

end PureOUnimodality
