import Conjectures.EvenPathPackings.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Ramsey numbers of degenerate graphs: definitions and elementary facts

`ramsey H` is the least `N` such that every graph on `N` vertices or its complement contains a
copy of `H`; this is the diagonal two-colour Ramsey number `r(H,H)`. Degeneracy is
`EvenPathPackings.DegenerateLE`: every nonempty subgraph has a vertex of degree at most `d`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*}

/-- The Ramsey number `r(H,H)`: the least `N` such that every two-colouring of the edges of the
complete graph on `N` vertices, given by a graph `G` and its complement, has a monochromatic copy
of `H`. -/
def ramsey (H : SimpleGraph W) : ℕ :=
  sInf {N | ∀ G : SimpleGraph (Fin N), H ⊑ G ∨ H ⊑ Gᶜ}

/-- The two colour classes of the two-colouring given by `G`. -/
def hue (G : SimpleGraph V) : Bool → SimpleGraph V
  | true => G
  | false => Gᶜ

lemma hue_cover (G : SimpleGraph V) (c : Bool) {x y : V} (h : x ≠ y) (hn : ¬ (hue G c).Adj x y) :
    (hue G (!c)).Adj x y := by
  cases c <;> simp_all [hue, compl_adj]

/-- The neighbours of `x` in `B`. -/
def nb (G : SimpleGraph V) (x : V) (B : Finset V) : Finset V := {b ∈ B | G.Adj x b}

/-- The common neighbours in `B` of all members of `T`. -/
def com (G : SimpleGraph V) (T B : Finset V) : Finset V := {b ∈ B | ∀ t ∈ T, G.Adj t b}

@[simp] lemma mem_nb {G : SimpleGraph V} {x y : V} {B : Finset V} :
    y ∈ nb G x B ↔ y ∈ B ∧ G.Adj x y := by simp [nb]

@[simp] lemma mem_com {G : SimpleGraph V} {y : V} {T B : Finset V} :
    y ∈ com G T B ↔ y ∈ B ∧ ∀ t ∈ T, G.Adj t y := by simp [com]

lemma nb_subset (G : SimpleGraph V) (x : V) (B : Finset V) : nb G x B ⊆ B := filter_subset _ _
lemma com_subset (G : SimpleGraph V) (T B : Finset V) : com G T B ⊆ B := filter_subset _ _

@[simp] lemma com_empty (G : SimpleGraph V) (B : Finset V) : com G ∅ B = B := by ext; simp

lemma com_insert (G : SimpleGraph V) (x : V) (T B : Finset V) :
    com G (insert x T) B = nb G x (com G T B) := by
  ext y; simp; tauto

lemma nb_mono (G : SimpleGraph V) (x : V) {A B : Finset V} (h : A ⊆ B) :
    nb G x A ⊆ nb G x B := fun y hy => by
  rw [mem_nb] at hy ⊢; exact ⟨h hy.1, hy.2⟩

lemma sum_nb_comm (G : SimpleGraph V) (X Y : Finset V) :
    ∑ x ∈ X, #(nb G x Y) = ∑ y ∈ Y, #(nb G y X) := by
  simp only [nb, card_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

/-- Monochromatic embeddings bound the Ramsey number. -/
lemma ramsey_le {H : SimpleGraph W} {N : ℕ}
    (h : ∀ G : SimpleGraph (Fin N), ∃ c : Bool, ∃ φ : W → Fin N, Function.Injective φ ∧
      ∀ x y, H.Adj x y → (hue G c).Adj (φ x) (φ y)) : ramsey H ≤ N := by
  refine Nat.sInf_le fun G => ?_
  obtain ⟨c, φ, hφ, ha⟩ := h G
  have : H ⊑ hue G c := ⟨⟨⟨φ, fun {a b} => ha a b⟩, hφ⟩⟩
  cases c
  · exact .inr this
  · exact .inl this

section Degenerate

variable [Fintype W] {H : SimpleGraph W} {d : ℕ}

lemma exists_low (hH : DegenerateLE H d) {s : Finset W} (hs : s.Nonempty) :
    ∃ x ∈ s, #(nb H x s) ≤ d := by
  obtain ⟨x, hx, h⟩ := hH ((⊤ : H.Subgraph).induce (s : Set W)) (by simpa using hs)
  refine ⟨x, by simpa using hx, le_trans (le_of_eq ?_) h⟩
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [coe_filter, nb, Set.mem_ofPred_eq, Subgraph.mem_neighborSet, Subgraph.induce_adj,
    Subgraph.top_adj, mem_coe]
  have : x ∈ s := by simpa using hx
  tauto

/-- The sum of the degrees in the subgraph induced by `s`. -/
def degsum (H : SimpleGraph W) (s : Finset W) : ℕ := ∑ x ∈ s, #(nb H x s)

lemma nb_insert_self (H : SimpleGraph W) (x : W) (s : Finset W) :
    nb H x (insert x s) = nb H x s := by
  ext y; simp only [mem_nb, mem_insert]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd h' (H.irrefl)
    · exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨.inr h, h'⟩

lemma degsum_insert (H : SimpleGraph W) {x : W} {s : Finset W} (hx : x ∉ s) :
    degsum H (insert x s) = degsum H s + 2 * #(nb H x s) := by
  unfold degsum
  rw [sum_insert hx, nb_insert_self]
  have : ∑ y ∈ s, #(nb H y (insert x s)) = ∑ y ∈ s, (#(nb H y s) + if H.Adj x y then 1 else 0) := by
    refine sum_congr rfl fun y _ => ?_
    unfold nb
    rw [filter_insert]
    by_cases h : H.Adj x y
    · rw [ite_eq_left h.symm, ite_eq_left h, card_insert_of_notMem (by simp [hx])]
    · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h, add_zero]
  rw [this, sum_add_distrib, ← card_filter]
  change _ + (_ + #(nb H x s)) = _
  ring

lemma degsum_le (hH : DegenerateLE H d) (s : Finset W) : degsum H s ≤ 2 * d * #s := by
  induction hn : #s generalizing s with
  | zero => rw [card_eq_zero] at hn; simp [hn, degsum]
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := exists_low hH (card_pos.mp (by omega : 0 < #s))
    have h1 := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
    have h2 := degsum_insert H (notMem_erase x s)
    rw [insert_erase hx] at h2
    have h3 : #(nb H x (s.erase x)) ≤ d := (card_le_card (nb_mono H x (erase_subset x s))).trans h
    rw [h2]; nlinarith

/-- A degeneracy order, given by an injective rank. -/
lemma exists_rank (hH : DegenerateLE H d) :
    ∃ ρ : W → ℕ, Function.Injective ρ ∧ (∀ v, ρ v < Fintype.card W) ∧
      ∀ v, #{w | H.Adj v w ∧ ρ w < ρ v} ≤ d := by
  have key : ∀ n, ∀ s : Finset W, #s = n → ∃ ρ : W → ℕ, Set.InjOn ρ s ∧ (∀ v ∈ s, ρ v < n) ∧
      ∀ v ∈ s, #{w ∈ s | H.Adj v w ∧ ρ w < ρ v} ≤ d := by
    intro n
    induction n with
    | zero => intro s hs; rw [card_eq_zero] at hs; exact ⟨fun _ => 0, by simp [hs]⟩
    | succ n ih =>
      intro s hs
      obtain ⟨x, hx, h⟩ := exists_low hH (card_pos.mp (by omega : 0 < #s))
      obtain ⟨ρ, h1, h2, h3⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
      refine ⟨Function.update ρ x n, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases hax : a = x <;> by_cases hbx : b = x
        · rw [hax, hbx]
        · subst hax; rw [Function.update_self, Function.update_of_ne hbx] at hab
          have := h2 b (mem_erase.mpr ⟨hbx, hb⟩); omega
        · subst hbx; rw [Function.update_self, Function.update_of_ne hax] at hab
          have := h2 a (mem_erase.mpr ⟨hax, ha⟩); omega
        · rw [Function.update_of_ne hax, Function.update_of_ne hbx] at hab
          exact h1 (mem_coe.mpr (mem_erase.mpr ⟨hax, ha⟩)) (mem_coe.mpr (mem_erase.mpr ⟨hbx, hb⟩)) hab
      · intro v hv
        by_cases hvx : v = x
        · subst hvx; simp
        · rw [Function.update_of_ne hvx]; have := h2 v (mem_erase.mpr ⟨hvx, hv⟩); omega
      · intro v hv
        by_cases hvx : v = x
        · subst hvx
          refine le_trans (card_le_card fun w hw => ?_) h
          rw [mem_filter] at hw; rw [mem_nb]; exact ⟨hw.1, hw.2.1⟩
        · refine le_trans (card_le_card fun w hw => ?_) (h3 v (mem_erase.mpr ⟨hvx, hv⟩))
          rw [mem_filter] at hw ⊢
          obtain ⟨hws, hvw, hlt⟩ := hw
          have hwx : w ≠ x := by
            rintro rfl
            rw [Function.update_self, Function.update_of_ne hvx] at hlt
            have := h2 v (mem_erase.mpr ⟨hvx, hv⟩); omega
          rw [Function.update_of_ne hvx, Function.update_of_ne hwx] at hlt
          exact ⟨mem_erase.mpr ⟨hwx, hws⟩, hvw, hlt⟩
  obtain ⟨ρ, h1, h2, h3⟩ := key _ univ rfl
  exact ⟨ρ, fun a b h => h1 (by simp) (by simp) h, fun v => h2 v (mem_univ v),
    fun v => h3 v (mem_univ v)⟩

/-- A `d`-degenerate graph has a proper colouring with `d + 1` colours. -/
lemma exists_proper (hH : DegenerateLE H d) :
    ∃ c : W → Fin (d + 1), ∀ v w, H.Adj v w → c v ≠ c w := by
  have key : ∀ n, ∀ s : Finset W, #s = n → ∃ c : W → Fin (d + 1),
      ∀ v ∈ s, ∀ w ∈ s, H.Adj v w → c v ≠ c w := by
    intro n
    induction n with
    | zero => intro s hs; rw [card_eq_zero] at hs; exact ⟨fun _ => 0, by simp [hs]⟩
    | succ n ih =>
      intro s hs
      obtain ⟨x, hx, h⟩ := exists_low hH (card_pos.mp (by omega : 0 < #s))
      obtain ⟨c, hc⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
      obtain ⟨a, ha⟩ : ∃ a, a ∉ (nb H x s).image c := by
        by_contra hcon
        push Not at hcon
        have h1 : (univ : Finset (Fin (d + 1))) ⊆ (nb H x s).image c := fun a _ => hcon a
        have h2 := (card_le_card h1).trans card_image_le
        rw [card_univ, Fintype.card_fin] at h2; omega
      have ha' : ∀ w ∈ s, H.Adj x w → c w ≠ a := fun w hw hxw e =>
        ha (mem_image.mpr ⟨w, mem_nb.mpr ⟨hw, hxw⟩, e⟩)
      refine ⟨Function.update c x a, fun v hv w hw hvw => ?_⟩
      by_cases hvx : v = x
      · subst hvx
        rw [Function.update_self, Function.update_of_ne hvw.ne']
        exact (ha' w hw hvw).symm
      · by_cases hwx : w = x
        · subst hwx
          rw [Function.update_self, Function.update_of_ne hvx]
          exact ha' v hv hvw.symm
        · rw [Function.update_of_ne hvx, Function.update_of_ne hwx]
          exact hc v (mem_erase.mpr ⟨hvx, hv⟩) w (mem_erase.mpr ⟨hwx, hw⟩) hvw
  obtain ⟨c, hc⟩ := key _ univ rfl
  exact ⟨c, fun v w => hc v (mem_univ v) w (mem_univ w)⟩

/-- Closing a set `S` inside `R`: vertices with at least `4d` neighbours in the set are adjoined
until there are none left. The integer `k` bounds the number of vertices that had to be paid for. -/
lemma exists_closure (H : SimpleGraph W) (d : ℕ) {R S : Finset W} {k : ℕ} (hSR : S ⊆ R)
    (hk : 8 * d * #S ≤ degsum H S + 8 * d * k) :
    ∃ S', S ⊆ S' ∧ S' ⊆ R ∧ 8 * d * #S' ≤ degsum H S' + 8 * d * k ∧
      ∀ v ∈ R, v ∉ S' → #(nb H v S') < 4 * d := by
  induction hn : #(R \ S) using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h : ∀ v ∈ R, v ∉ S → #(nb H v S) < 4 * d
    · exact ⟨S, Subset.rfl, hSR, hk, h⟩
    · push Not at h
      obtain ⟨v, hvR, hvS, hv⟩ := h
      have hlt : #(R \ insert v S) < n := by
        rw [← hn]
        refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl (subset_insert v S), fun hc => ?_⟩
        have := hc (mem_sdiff.mpr ⟨hvR, hvS⟩)
        simp at this
      obtain ⟨S', h1, h2, h3, h4⟩ := ih _ hlt (S := insert v S)
        (insert_subset hvR hSR) (by
          rw [card_insert_of_notMem hvS, degsum_insert H hvS]; nlinarith) rfl
      exact ⟨S', (subset_insert v S).trans h1, h2, h3, h4⟩

lemma card_closure_le (hH : DegenerateLE H d) (hd : 1 ≤ d) {S : Finset W} {k : ℕ}
    (hk : 8 * d * #S ≤ degsum H S + 8 * d * k) : #S ≤ 2 * k := by
  have h := degsum_le hH S
  have : d * (6 * #S) ≤ d * (8 * k) := by nlinarith
  have := Nat.le_of_mul_le_mul_left this hd
  omega

end Degenerate

end

end SudakovDegenerateRamsey
