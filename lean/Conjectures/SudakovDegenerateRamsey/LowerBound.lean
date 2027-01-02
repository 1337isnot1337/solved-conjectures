import Conjectures.SudakovDegenerateRamsey.TwoBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators

/-!
# The random lower bound

The Ramsey number is attained, it is at least the number of vertices, and it is more than
`2^(δ/2 - 1)` for a graph of positive degeneracy `δ`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE degeneracy)

open scoped Classical

noncomputable section

variable {W : Type*} [Fintype W]

/-- The Ramsey number is attained. -/
theorem ramsey_spec (H : SimpleGraph W) (G : SimpleGraph (Fin (ramsey H))) : H ⊑ G ∨ H ⊑ Gᶜ := by
  refine Nat.sInf_mem (s := {N | ∀ G : SimpleGraph (Fin N), H ⊑ G ∨ H ⊑ Gᶜ}) ?_ G
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨0, fun G => .inl ⟨⟨⟨fun w => hW.elim w, fun {a} => hW.elim a⟩, fun a => hW.elim a⟩⟩⟩
  set n := Fintype.card W
  have hn : 1 ≤ n := Fintype.card_pos
  have hH : DegenerateLE H n := fun S ⟨v, hv⟩ => ⟨v, hv, by
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]⟩
  set h := Nat.clog 2 (n + 1)
  have hh : 1 ≤ h := clog_pos_of_pos hn
  have hℓ : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    have h3 := clog_le_logb hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast] at h3
    exact_mod_cast h3
  set a := 10 ^ 6 * (n * h ^ 3) + 10 ^ 12 * (h ^ 2 * (n * h))
  obtain ⟨g, b, G₀, Y, K, k, hp⟩ := exists_paramsB (X := h) (t := a) hn hh
    (Nat.le_pow_clog (by norm_num) _) hn (Nat.le_pow_clog (by norm_num) _) hℓ
    (Nat.le_add_right _ _) ((Nat.le_add_left _ _).trans (Nat.le_self_pow (by norm_num) _))
  refine ⟨n * 2 ^ (200 * a * h), fun G => ?_⟩
  obtain ⟨c, φ, h1, h2⟩ := embeds_manyGroups hH (fun v => (card_le_univ _).trans
    ((Nat.le_succ n).trans (Nat.le_pow_clog (by norm_num) _))) hp G univ (by simp [n])
  have h3 : H ⊑ hue G c := ⟨⟨⟨φ, fun {a b} => h2 a b⟩, h1⟩⟩
  cases c
  · exact .inr h3
  · exact .inl h3

theorem card_le_ramsey (H : SimpleGraph W) : Fintype.card W ≤ ramsey H := by
  have h : ∃ f : W → Fin (ramsey H), Function.Injective f := by
    rcases ramsey_spec H ⊥ with ⟨⟨f, hf⟩⟩ | ⟨⟨f, hf⟩⟩ <;> exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := h
  simpa using Fintype.card_le_of_injective f hf

/-- The number of colourings that are constant on a given set of pairs. -/
lemma card_const_on {E : Type*} [Fintype E] (S : Finset E) (b : Bool) :
    #({c | ∀ e ∈ S, c e = b} : Finset (E → Bool)) * 2 ^ #S = 2 ^ Fintype.card E := by
  have h : ({c | ∀ e ∈ S, c e = b} : Finset (E → Bool)) =
      Fintype.piFinset fun e => if e ∈ S then {b} else univ := by
    ext c; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun e => ?_
    by_cases he : e ∈ S <;> simp [he]
  rw [h, Fintype.card_piFinset]
  have h1 : ∀ e, #(if e ∈ S then {b} else univ : Finset Bool) = if e ∈ S then 1 else 2 := by
    intro e; split_ifs <;> simp
  simp only [h1]
  rw [← card_univ, ← prod_const, ← prod_const, ← prod_filter_mul_prod_filter_not univ (· ∈ S)]
  have h2 : (univ.filter (· ∈ S) : Finset E) = S := by ext; simp
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ S) (fun _ => 2), h2]
  rw [prod_congr rfl (g := fun _ => 1) (fun e he => by simp [he]), prod_const_one, one_mul,
    mul_comm]
  congr 1
  exact prod_congr rfl fun e he => by simp [(mem_filter.mp he).2]

/-- The first moment bound: a graph with `e` edges on `a` vertices that occurs in every colouring
on `N` vertices has `2^e ≤ 2 N^a`. -/
lemma two_pow_card_edges_le {A : Type*} [Fintype A] (K : SimpleGraph A) {N : ℕ}
    (h : ∀ G : SimpleGraph (Fin N), K ⊑ G ∨ K ⊑ Gᶜ) :
    2 ^ #K.edgeFinset ≤ 2 * N ^ Fintype.card A := by
  let Z : Bool → (A → Fin N) → Finset (Sym2 (Fin N) → Bool) := fun b f =>
    {c | ∀ e ∈ K.edgeFinset.image (Sym2.map f), c e = b}
  have hcov : (univ : Finset (Sym2 (Fin N) → Bool)) ⊆
      univ.biUnion fun b => ({f | Function.Injective f} : Finset (A → Fin N)).biUnion (Z b) := by
    intro c _
    have key : ∃ b, ∃ f : A → Fin N, Function.Injective f ∧ ∀ x y, K.Adj x y → c s(f x, f y) = b := by
      rcases h (fromEdgeSet {e | c e = true}) with ⟨⟨f, hf⟩⟩ | ⟨⟨f, hf⟩⟩
      · refine ⟨true, f, hf, fun x y hxy => ?_⟩
        exact ((fromEdgeSet_adj _).mp (f.map_rel hxy)).1
      · refine ⟨false, f, hf, fun x y hxy => ?_⟩
        have h1 := f.map_rel hxy
        rw [compl_adj, fromEdgeSet_adj] at h1
        by_contra h2
        exact h1.2 ⟨by simpa using h2, h1.1⟩
    obtain ⟨b, f, hf, h1⟩ := key
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    refine ⟨b, f, hf, ?_⟩
    simp only [Z, mem_filter, mem_univ, true_and, mem_image, forall_exists_index, and_imp]
    rintro _ e he rfl
    induction e with
    | h x y => exact h1 x y (by simpa using he)
  have h1 := card_le_card hcov
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h1
  have h2 : ∀ b, ∀ f ∈ ({f | Function.Injective f} : Finset (A → Fin N)),
      #(Z b f) * 2 ^ #K.edgeFinset = 2 ^ Fintype.card (Sym2 (Fin N)) := by
    intro b f hf
    have h3 := card_const_on (K.edgeFinset.image (Sym2.map f)) b
    rw [card_image_of_injective _ (Sym2.map.injective (mem_filter.mp hf).2)] at h3
    convert h3
  have h3 : 2 ^ Fintype.card (Sym2 (Fin N)) * 2 ^ #K.edgeFinset ≤
      2 * N ^ Fintype.card A * 2 ^ Fintype.card (Sym2 (Fin N)) := by
    calc _ ≤ (∑ b : Bool, ∑ f ∈ ({f | Function.Injective f} : Finset (A → Fin N)), #(Z b f)) *
          2 ^ #K.edgeFinset := Nat.mul_le_mul_right _ (h1.trans (card_biUnion_le.trans
            (sum_le_sum fun b _ => card_biUnion_le)))
      _ = ∑ b : Bool, ∑ f ∈ ({f | Function.Injective f} : Finset (A → Fin N)),
          2 ^ Fintype.card (Sym2 (Fin N)) := by
        rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]; exact sum_congr rfl (h2 b)
      _ = 2 * (#({f | Function.Injective f} : Finset (A → Fin N)) *
          2 ^ Fintype.card (Sym2 (Fin N))) := by simp
      _ ≤ 2 * (N ^ Fintype.card A * 2 ^ Fintype.card (Sym2 (Fin N))) := by
        gcongr; exact (card_le_univ _).trans (by simp)
      _ = _ := by ring
  rw [mul_comm] at h3
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- The lower bound by a random colouring, in integer form. -/
theorem two_pow_degeneracy_lt (H : SimpleGraph W) (hd : 1 ≤ degeneracy H) :
    2 ^ degeneracy H < 4 * ramsey H ^ 2 := by
  set δ := degeneracy H
  have h1 : ¬ DegenerateLE H (δ - 1) := fun h => by
    have := EvenPathPackings.degeneracy_le h; omega
  unfold DegenerateLE at h1
  push Not at h1
  obtain ⟨S, ⟨w, hw⟩, hS⟩ := h1
  have hdeg : ∀ v (_ : Fintype (S.coe.neighborSet v)), δ ≤ S.coe.degree v := by
    intro v _
    have h2 := hS v v.2
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  set a := Fintype.card S.verts
  have ha : 2 ≤ a := by
    have h3 := lt_of_le_of_lt (hd.trans (hdeg ⟨w, hw⟩ _)) (S.coe.degree_lt_card_verts ⟨w, hw⟩)
    exact h3.trans_eq (Fintype.card_congr (Equiv.refl _))
  have he : a * δ ≤ 2 * #S.coe.edgeFinset := by
    rw [← sum_degrees_eq_twice_card_edges]
    rw [← smul_eq_mul, show a = #(univ : Finset S.verts) from rfl, ← sum_const]
    exact sum_le_sum fun v _ => hdeg v _
  have hcopy : S.coe ⊑ H := ⟨⟨S.hom, S.hom_injective⟩⟩
  have hfm := two_pow_card_edges_le S.coe fun G => (ramsey_spec H G).imp hcopy.trans hcopy.trans
  by_contra hcon
  push Not at hcon
  set N := ramsey H
  have hN : 0 < N := (Fintype.card_pos_iff.mpr ⟨w⟩).trans_le (card_le_ramsey H)
  have h4 : 4 ^ a * (N ^ 2) ^ a ≤ 4 * (N ^ 2) ^ a := by
    calc 4 ^ a * (N ^ 2) ^ a = (4 * N ^ 2) ^ a := by rw [mul_pow]
      _ ≤ (2 ^ δ) ^ a := Nat.pow_le_pow_left hcon _
      _ = 2 ^ (a * δ) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 * #S.coe.edgeFinset) := Nat.pow_le_pow_right (by norm_num) he
      _ = (2 ^ #S.coe.edgeFinset) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * N ^ a) ^ 2 := Nat.pow_le_pow_left hfm _
      _ = _ := by ring
  have h5 := Nat.le_of_mul_le_mul_right h4 (by positivity)
  have h6 : 4 ^ 2 ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  omega

/-- Complete graphs show that an exponent linear in the degeneracy is needed. -/
theorem two_pow_lt_ramsey_complete {d : ℕ} (hd : 1 ≤ d) :
    2 ^ d < 4 * ramsey (⊤ : SimpleGraph (Fin (d + 1))) ^ 2 := by
  have h1 : d ≤ degeneracy (⊤ : SimpleGraph (Fin (d + 1))) := by
    obtain ⟨v, -, hv⟩ := EvenPathPackings.degeneracy_spec (⊤ : SimpleGraph (Fin (d + 1))) ⊤
      ⟨0, Set.mem_univ _⟩
    have h2 : (⊤ : (⊤ : SimpleGraph (Fin (d + 1))).Subgraph).neighborSet v = {v}ᶜ := by
      ext w; simp [eq_comm]
    rw [h2, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hv
    omega
  exact (Nat.pow_le_pow_right (by norm_num) h1).trans_lt
    (two_pow_degeneracy_lt _ (hd.trans h1))

end

end SudakovDegenerateRamsey
