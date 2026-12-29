import Conjectures.PolynomialRemovalThresholdsDense.Density
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting blow-ups and homomorphisms

If a set of `w`-tuples has density `β`, then the `w × C`-arrays all of whose transversals lie in
the set have density at least `β ^ (|C| ^ w)`. So if a proportion `β` of the tuples `s` of vertices of
`G` give homomorphisms `s ∘ f : H → G` for one fixed map `f`, then the number of homomorphisms
`H → G` is at least a power of `β` times `n^h`. All but at most `h² n^(h-1)` homomorphisms are
injective.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

/-- Counting tuples by one coordinate. -/
theorem card_filter_insertNth {V : Type*} [Fintype V] {m : ℕ} (i : Fin (m + 1))
    (P : (Fin (m + 1) → V) → Prop) [DecidablePred P]
    [∀ v, DecidablePred fun s : Fin m → V => P (i.insertNth v s)] :
    (univ.filter P).card =
      ∑ v : V, (univ.filter fun s : Fin m → V => P (i.insertNth v s)).card := by
  simp_rw [card_filter]
  refine Eq.trans ?_ (Fintype.sum_prod_type fun x : V × (Fin m → V) =>
    if P (i.insertNth x.1 x.2) then 1 else 0)
  symm
  refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => V) i) _ _ fun x => ?_
  have h : Fin.insertNthEquiv (fun _ => V) i x = i.insertNth x.1 x.2 := rfl
  simp only [h]

/-- Power mean inequality in the form that is used below. -/
theorem card_mul_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {a : ℝ}
    (ha : 0 ≤ a) (h : s.card * a ≤ ∑ i ∈ s, f i) (k : ℕ) :
    s.card * a ^ k ≤ ∑ i ∈ s, f i ^ k := by
  rcases k with - | k
  · simp
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 hs
  refine le_trans ?_ (pow_sum_div_card_le_sum_pow hf k)
  rw [le_div_iff₀ (by positivity)]
  calc s.card * a ^ (k + 1) * s.card ^ k = (s.card * a) ^ (k + 1) := by ring
    _ ≤ _ := by gcongr

open Classical in
/-- Arrays all of whose transversals lie in a dense set of tuples. -/
theorem box_count {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] (w : ℕ) :
    ∀ (B : (Fin w → V) → Prop) (β : ℝ), 0 ≤ β →
      β * (Fintype.card V : ℝ) ^ w ≤ (univ.filter B).card →
      β ^ (Fintype.card C ^ w) * ((Fintype.card V : ℝ) ^ Fintype.card C) ^ w ≤
        (univ.filter fun y : Fin w → C → V => ∀ σ : Fin w → C, B fun i => y i (σ i)).card := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set r := Fintype.card C with hr
  induction w with
  | zero =>
    intro B β hβ h
    simp only [pow_zero, pow_one, mul_one] at h ⊢
    refine h.trans (le_of_eq ?_)
    congr 1
    refine card_equiv (Equiv.ofUnique _ _) fun x => ?_
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hx σ
      convert hx
    · intro hx
      convert hx fun i => i.elim0
  | succ w ih =>
    intro B β hβ h
    let D : (C → V) → (Fin w → V) → Prop := fun x z => ∀ c, B ((0 : Fin (w + 1)).insertNth (x c) z)
    let d : (C → V) → ℝ := fun x => (univ.filter (D x)).card / n ^ w
    have hd : ∀ x, 0 ≤ d x := fun x => by positivity
    have h1 : ∀ x, d x ^ (r ^ w) * (n ^ r) ^ w ≤
        (univ.filter fun y : Fin w → C → V => ∀ σ : Fin w → C, D x fun i => y i (σ i)).card :=
      fun x => by
        convert ih (D x) (d x) (hd x) ?_
        refine le_of_eq ((div_mul_cancel₀ _ (pow_pos hn w).ne').trans ?_)
        congr!
    have h2 : (univ.filter fun y : Fin (w + 1) → C → V =>
        ∀ σ : Fin (w + 1) → C, B fun i => y i (σ i)).card =
        ∑ x : C → V, (univ.filter fun y : Fin w → C → V =>
          ∀ σ : Fin w → C, D x fun i => y i (σ i)).card := by
      rw [card_filter_insertNth 0]
      refine sum_congr rfl fun x _ => ?_
      congr 1
      refine filter_congr fun y _ => ?_
      constructor
      · intro hy σ c
        have := hy ((0 : Fin (w + 1)).insertNth c σ)
        convert this using 1
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      · intro hy σ
        have := hy (fun i => σ i.succ) (σ 0)
        convert this using 1
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
    -- the average of `d`
    have h3 : ∑ x : C → V, ((univ.filter (D x)).card : ℝ) =
        ∑ z : Fin w → V, ((univ.filter fun v : V =>
          B ((0 : Fin (w + 1)).insertNth v z)).card : ℝ) ^ r := by
      have e : ∑ x : C → V, (univ.filter (D x)).card =
          ∑ z : Fin w → V, (univ.filter fun v : V =>
            B ((0 : Fin (w + 1)).insertNth v z)).card ^ r := by
        simp_rw [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← card_filter, ← card_filter]
        have : (univ.filter fun x : C → V => D x z) =
            Fintype.piFinset fun _ : C => univ.filter fun v : V =>
              B ((0 : Fin (w + 1)).insertNth v z) := by
          ext x
          simp [D]
        rw [this, Fintype.card_piFinset, prod_const, card_univ]
      exact_mod_cast e
    have h4 : n ^ w * (β * n) ^ r ≤ ∑ x : C → V, ((univ.filter (D x)).card : ℝ) := by
      rw [h3]
      have := card_mul_pow_le (univ : Finset (Fin w → V)) (fun z =>
        ((univ.filter fun v : V => B ((0 : Fin (w + 1)).insertNth v z)).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (a := β * n) (by positivity) (by
          rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
          have e : (univ.filter B).card = ∑ z : Fin w → V,
              (univ.filter fun v : V => B ((0 : Fin (w + 1)).insertNth v z)).card := by
            rw [card_filter_insertNth 0]
            simp_rw [card_filter]
            exact sum_comm
          have e' : ((univ.filter B).card : ℝ) = ∑ z : Fin w → V,
              ((univ.filter fun v : V => B ((0 : Fin (w + 1)).insertNth v z)).card : ℝ) := by
            exact_mod_cast e
          rw [← e']
          refine le_trans (le_of_eq ?_) h
          ring) r
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
      exact this
    have h5 := card_mul_pow_le (univ : Finset (C → V)) d (fun x _ => hd x) (a := β ^ r)
      (by positivity) (by
        rw [card_univ, Fintype.card_fun, Nat.cast_pow, ← Finset.sum_div, le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) h4
        ring) (r ^ w)
    rw [card_univ, Fintype.card_fun, Nat.cast_pow] at h5
    rw [h2]
    push_cast
    calc β ^ r ^ (w + 1) * (n ^ r) ^ (w + 1)
        = n ^ r * (β ^ r) ^ r ^ w * (n ^ r) ^ w := by rw [← pow_mul β, ← pow_succ']; ring
      _ ≤ (∑ x, d x ^ (r ^ w)) * (n ^ r) ^ w := by gcongr
      _ = ∑ x, d x ^ (r ^ w) * (n ^ r) ^ w := sum_mul _ _ _
      _ ≤ _ := sum_le_sum fun x _ => h1 x

/-- `ψ` is a homomorphism `H → G`. -/
def IsHom {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (ψ : W → V) : Prop :=
  ∀ u v, H.Adj u v → G.Adj (ψ u) (ψ v)

open Classical in
/-- If a proportion `β` of the tuples `s : Fin S → V` give homomorphisms `s ∘ f`, then there are
at least `β^(h^h) n^h` homomorphisms. -/
theorem homCount_ge {W V : Type*} [Fintype W] [Nonempty W] [Fintype V] [Nonempty V]
    {H : SimpleGraph W} {G : SimpleGraph V} {S : ℕ} (f : W → Fin S) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1)
    (h : β * (Fintype.card V : ℝ) ^ S ≤ (univ.filter fun s : Fin S → V => IsHom H G (s ∘ f)).card) :
    β ^ (Fintype.card W ^ Fintype.card W) * (Fintype.card V : ℝ) ^ Fintype.card W ≤
      (univ.filter (IsHom H G)).card := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hf : ∀ u v, H.Adj u v → f u ≠ f v := by
    intro u v huv he
    have h0 : (0 : ℝ) < (univ.filter fun s : Fin S → V => IsHom H G (s ∘ f)).card :=
      lt_of_lt_of_le (by positivity) h
    obtain ⟨s, hs⟩ := card_pos.1 (Nat.cast_pos.1 h0)
    have := (mem_filter.1 hs).2 u v huv
    simp only [Function.comp_apply, he] at this
    exact this.ne rfl
  obtain ⟨w, ⟨e⟩⟩ : ∃ w, Nonempty (Fin w ≃ Set.range f) :=
    ⟨Fintype.card (Set.range f), ⟨(Fintype.equivFin _).symm⟩⟩
  let i : Fin w → Fin S := fun x => e x
  have hi : Function.Injective i := fun x y h => e.injective (Subtype.ext h)
  let g : W → Fin w := fun u => e.symm ⟨f u, u, rfl⟩
  have hig : ∀ u, i (g u) = f u := fun u => by simp [i, g]
  have hgf : ∀ u v, H.Adj u v → g u ≠ g v := fun u v huv he =>
    hf u v huv (by rw [← hig, ← hig, he])
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨u, hu⟩ := (e x).2
    exact ⟨u, hi (by rw [hig, hu])⟩
  have hwW : w ≤ Fintype.card W := by
    simpa using Fintype.card_le_of_surjective g hg
  have hwS : w ≤ S := by simpa using Fintype.card_le_of_injective i hi
  -- density of the tuples indexed by the image of `f`
  have h1 : β * n ^ w ≤ (univ.filter fun t : Fin w → V => IsHom H G (t ∘ g)).card := by
    have e1 := card_filter_comp (V := V) i hi fun t => IsHom H G (t ∘ g)
    have e2 : (univ.filter fun s : Fin S → V => IsHom H G (s ∘ f)) =
        univ.filter fun s : Fin S → V => IsHom H G ((s ∘ i) ∘ g) := by
      refine filter_congr fun s _ => ?_
      have : (s ∘ i) ∘ g = s ∘ f := funext fun u => congrArg s (hig u)
      rw [this]
    rw [e2, e1, Fintype.card_fin, Fintype.card_fin] at h
    push_cast at h
    rw [← hndef] at h
    refine le_of_mul_le_mul_right ?_ (pow_pos hn (S - w))
    calc β * n ^ w * n ^ (S - w) = β * n ^ S := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hwS]
      _ ≤ _ := h
  have h2 := box_count (C := W) w (fun t => IsHom H G (t ∘ g)) β hβ.le h1
  let j : W → Fin w × W := fun u => (g u, u)
  have hj : Function.Injective j := fun u v h => congrArg Prod.snd h
  have h3 : (univ.filter fun y : Fin w → W → V =>
      ∀ σ : Fin w → W, IsHom H G ((fun i => y i (σ i)) ∘ g)).card ≤
      (univ.filter fun y : Fin w × W → V => IsHom H G (y ∘ j)).card := by
    refine card_le_card_of_injOn (fun y x => y x.1 x.2) (fun y hy => ?_) (fun y _ y' _ he => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      intro u v huv
      have := hy (fun x => if x = g u then u else v) u v huv
      simpa [j, (hgf u v huv).symm] using this
    · funext a b
      exact congrFun he (a, b)
  replace h3 := h3.trans_eq (card_filter_comp (V := V) j hj (IsHom H G))
  rw [Fintype.card_prod, Fintype.card_fin] at h3
  have hle : Fintype.card W ≤ w * Fintype.card W := by
    simpa using Fintype.card_le_of_injective j hj
  have h4 : β ^ (Fintype.card W ^ w) * n ^ Fintype.card W * n ^ (w * Fintype.card W - Fintype.card W)
      ≤ (univ.filter (IsHom H G)).card * n ^ (w * Fintype.card W - Fintype.card W) := by
    calc _ = β ^ (Fintype.card W ^ w) * (n ^ Fintype.card W) ^ w := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, ← pow_mul, mul_comm w]
      _ ≤ _ := h2
      _ ≤ _ := by rw [hndef]; exact_mod_cast h3
  refine le_trans ?_ (le_of_mul_le_mul_right h4 (pow_pos hn _))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hβ.le hβ1 (Nat.pow_le_pow_right Fintype.card_pos hwW)) (by positivity)

open Classical in
/-- Most homomorphisms are injective if `n` is large. -/
theorem homCount_le {W V : Type*} [Fintype W] [Fintype V] (H : SimpleGraph W) (G : SimpleGraph V) :
    (univ.filter (IsHom H G)).card * Fintype.card V ≤
      G.labelledCopyCount H * Fintype.card V + Fintype.card W ^ 2 * Fintype.card V ^ Fintype.card W := by
  have h1 : (univ.filter fun ψ : W → V => IsHom H G ψ ∧ Function.Injective ψ).card ≤
      G.labelledCopyCount H := by
    rw [labelledCopyCount_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun ψ => Hom.toCopy
      ⟨ψ.1, fun {u v} h => (mem_filter.1 ψ.2).2.1 u v h⟩ (mem_filter.1 ψ.2).2.2) fun ψ ψ' h => ?_
    exact Subtype.ext (congrArg (fun c : Copy H G => (c : W → V)) h)
  let T : W × W → Finset (W → V) := fun p =>
    if p.1 = p.2 then ∅ else univ.filter fun ψ => ψ p.1 = ψ p.2
  have h2 : ∀ p, (T p).card * Fintype.card V ≤ Fintype.card V ^ Fintype.card W := by
    rintro ⟨u, v⟩
    by_cases huv : u = v
    · simp [T, huv]
    simp only [T, huv, ite_false]
    rw [← card_univ (α := V), ← card_product, card_univ, ← Fintype.card_fun, ← card_univ]
    refine card_le_card_of_injOn (fun x => Function.update x.1 v x.2) (fun _ _ => by simp) ?_
    rintro ⟨ψ, x⟩ h ⟨ψ', x'⟩ h' he
    simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, coe_univ, Set.mem_univ,
      and_true, Set.mem_ofPred_eq] at h h' he
    have e1 : ∀ w, w ≠ v → ψ w = ψ' w := fun w hw => by
      have := congrFun he w
      simpa [Function.update_of_ne hw] using this
    have e2 : x = x' := by simpa using congrFun he v
    refine Prod.ext (funext fun w => ?_) e2
    by_cases hw : w = v
    · change ψ w = ψ' w
      rw [hw, ← h, ← h', e1 u huv]
    · exact e1 w hw
  have h3 : univ.filter (IsHom H G) ⊆
      (univ.filter fun ψ : W → V => IsHom H G ψ ∧ Function.Injective ψ) ∪ univ.biUnion T := by
    intro ψ hψ
    by_cases hi : Function.Injective ψ
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hψ).2, hi⟩)
    · unfold Function.Injective at hi
      push Not at hi
      obtain ⟨u, v, h, huv⟩ := hi
      exact mem_union_right _ (mem_biUnion.2 ⟨(u, v), mem_univ _, by simp [T, huv, h]⟩)
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 : (univ.biUnion T).card * Fintype.card V ≤
      Fintype.card W ^ 2 * Fintype.card V ^ Fintype.card W := by
    calc _ ≤ (∑ p, (T p).card) * Fintype.card V := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p, (T p).card * Fintype.card V := sum_mul _ _ _
      _ ≤ ∑ _p : W × W, Fintype.card V ^ Fintype.card W := sum_le_sum fun p _ => h2 p
      _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul, sq]
  calc _ ≤ (G.labelledCopyCount H + (univ.biUnion T).card) * Fintype.card V :=
        Nat.mul_le_mul_right _ (h4.trans (Nat.add_le_add_right h1 _))
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left h5 _

end PolynomialRemovalThresholdsDense
