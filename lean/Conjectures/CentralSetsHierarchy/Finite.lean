import Conjectures.CentralSetsHierarchy.Tree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

/-!
# The two examples for finite lists

`outputs (sys₁ e) L` satisfies condition 1 but not condition 2, and `outputs (sys₂ e) L` satisfies
condition 2 but not condition 3. Both limit the lengths of arithmetic progressions among the
outputs for a fixed label at a node, and the Hales-Jewett theorem produces such a progression from
the next condition.
-/

open Polynomial Finset

namespace CentralSetsHierarchy

/-- The set `X` contains no nonconstant arithmetic progression of length `ℓ`. -/
def NoAP (X : Set ℤ) (ℓ : ℕ) : Prop := ∀ a d : ℤ, (∀ i < ℓ, a + (i : ℤ) * d ∈ X) → d = 0

theorem NoAP.mono {X Y : Set ℤ} {ℓ ℓ' : ℕ} (h : NoAP X ℓ) (hY : Y ⊆ X) (hℓ : ℓ ≤ ℓ') :
    NoAP Y ℓ' := fun a d H => h a d fun i hi => hY (H i (hi.trans_le hℓ))

theorem noAP_of_subsingleton {X : Set ℤ} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (h : ∀ x ∈ X, ∀ y ∈ X, x = y) :
    NoAP X ℓ := by
  intro a d H
  have := h _ (H 0 (by omega)) _ (H 1 (by omega))
  push_cast at this
  linarith

/-- A function that is constant on all triples of consecutive numbers is constant. -/
theorem const_of_triples {α : Type*} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (c : ℕ → α)
    (H : ∀ i, i + 2 < ℓ → c i = c (i + 1) ∧ c (i + 2) = c (i + 1)) : ∀ i < ℓ, c i = c 0 := by
  have h1 : ∀ i, i + 1 < ℓ → c (i + 1) = c i := by
    rintro (_ | i) hi
    · exact (H 0 (by omega)).1.symm
    · exact (H i hi).2
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => rw [h1 i hi, ih (by omega)]

variable {M : Sys} {D L : ℕ → ℕ}

/-- If above any fixed old output there is no progression of new outputs of length `ℓ`, then a
label has no progression of this length among its outputs at a node. -/
theorem noAP_vals (h : Scale M D L) {r : ℕ} {l : Label} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (fib : ∀ y v, Adm L r (y :: v) → ∀ c, NoAP {x | ∃ p ∈ E M L r l v, val l p = c ∧
      ∃ j ∈ M.col l.2 v.length, x = val l (p.1, p.2 + y j)} ℓ) (v : List Row) (hv : Adm L r v) :
    NoAP {x | ∃ p ∈ E M L r l v, val l p = x} ℓ := by
  induction v with
  | nil =>
    refine noAP_of_subsingleton hℓ ?_
    rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
    rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hq]
  | cons y v ih =>
    intro a d H
    have cases : ∀ i < ℓ, New M L r l (y :: v) (a + i * d) ∨
        ∃ p ∈ E M L r l v, val l p = a + i * d := by
      intro i hi
      obtain ⟨p, hp, hpx⟩ := H i hi
      rcases mem_E_cons.1 hp with hp | ⟨hl, q, hq, j, hj, rfl⟩
      · exact Or.inr ⟨p, hp, hpx⟩
      · exact Or.inl (hpx ▸ Scale.val_new hl hq hj)
    have hlt := h.lt _ _ (code_lt r y v)
    have type : ∀ i < ℓ, New M L r l (y :: v) (a + i * d) = New M L r l (y :: v) (a + (0 : ℕ) * d) :=
      const_of_triples hℓ (fun i => New M L r l (y :: v) (a + i * d)) fun i hi => by
        have nb : ∀ k < ℓ, (New M L r l (y :: v) (a + k * d) ∧
            19 * (L (code r (y :: v)) : ℤ) ≤ 10 * (a + k * d) ∧
              10 * (a + k * d) ≤ 21 * (L (code r (y :: v)) : ℤ)) ∨
            (¬ New M L r l (y :: v) (a + k * d) ∧ 0 ≤ a + k * d ∧
              10 * (a + k * d) ≤ 21 * (L (code r v) : ℤ)) := by
          intro k hk
          by_cases hn : New M L r l (y :: v) (a + k * d)
          · exact Or.inl ⟨hn, h.new_bounds hn⟩
          · obtain ⟨p, hp, hpx⟩ := (cases k hk).resolve_left hn
            exact Or.inr ⟨hn, hpx ▸ h.val_bounds hp⟩
        have n0 := nb i (by omega)
        have n1 := nb (i + 1) (by omega)
        have n2 := nb (i + 2) hi
        have e1 : a + ((i + 1 : ℕ) : ℤ) * d = (a + i * d) + d := by push_cast; ring
        have e2 : a + ((i + 2 : ℕ) : ℤ) * d = (a + i * d) + 2 * d := by push_cast; ring
        simp only [e1, e2] at n1 n2 ⊢
        generalize a + (i : ℤ) * d = x at *
        rcases n0 with ⟨t0, n0, n0'⟩ | ⟨t0, n0, n0'⟩ <;>
        rcases n1 with ⟨t1, n1, n1'⟩ | ⟨t1, n1, n1'⟩ <;>
        rcases n2 with ⟨t2, n2, n2'⟩ | ⟨t2, n2, n2'⟩ <;>
        first
        | (exfalso; omega)
        | simp only [t0, t1, t2, and_self]
    by_cases h0 : New M L r l (y :: v) (a + (0 : ℕ) * d)
    · have hnew : ∀ i, ∃ q : (ℤ × ℤ) × ℕ, i < ℓ → q.1 ∈ E M L r l v ∧
          q.2 ∈ M.col l.2 v.length ∧
          a + i * d = 2 * (L (code r (y :: v)) : ℤ) + val l (q.1.1, q.1.2 + y q.2) := by
        intro i
        by_cases hi : i < ℓ
        · have := type i hi
          obtain ⟨-, p, hp, j, hj, he⟩ := this.symm ▸ h0
          exact ⟨(p, j), fun _ => ⟨hp, hj, he⟩⟩
        · exact ⟨((0, 0), 0), fun h => absurd h hi⟩
      choose q hq using hnew
      have h2 : ∀ i, i + 2 < ℓ → val l (q i).1 + val l (q (i + 2)).1 = 2 * val l (q (i + 1)).1 := by
        intro i hi
        obtain ⟨a1, -, a3⟩ := hq i (by omega)
        obtain ⟨b1, -, b3⟩ := hq (i + 1) (by omega)
        obtain ⟨c1, -, c3⟩ := hq (i + 2) hi
        refine h.old_ap hv a1 b1 c1 (i := (q i).2) (j := (q (i + 1)).2) (k := (q (i + 2)).2) ?_
        push_cast at b3 c3
        linarith
      have h3 : ∀ i, i + 1 < ℓ → val l (q i).1 = val l (q 0).1 + i * (val l (q 1).1 - val l (q 0).1)
          ∧ val l (q (i + 1)).1 =
            val l (q 0).1 + (i + 1) * (val l (q 1).1 - val l (q 0).1) := by
        intro i hi
        induction i with
        | zero => constructor <;> push_cast <;> ring
        | succ i ihi =>
          obtain ⟨i1, i2⟩ := ihi (by omega)
          have := h2 i hi
          constructor <;> push_cast <;> linarith
      have h4 : ∀ i < ℓ, val l (q i).1 = val l (q 0).1 + i * (val l (q 1).1 - val l (q 0).1) := by
        rintro (_ | i) hi
        · push_cast; ring
        · rw [(h3 i hi).2]; push_cast; ring
      have h5 := ih hv.1 _ _ fun i hi => ⟨_, (hq i hi).1, h4 i hi⟩
      refine fib y v hv (val l (q 0).1) (a - 2 * (L (code r (y :: v)) : ℤ)) d fun i hi => ?_
      obtain ⟨a1, a2, a3⟩ := hq i hi
      exact ⟨_, a1, by rw [h4 i hi, h5]; ring, _, a2, by linarith⟩
    · refine ih hv.1 a d fun i hi => (cases i hi).resolve_left ?_
      rw [type i hi]; exact h0

theorem New.exists_val {r : ℕ} {l : Label} {v : List Row} {x : ℤ} (hx : New M L r l v x) :
    ∃ p ∈ E M L r l v, val l p = x := by
  cases v with
  | nil => exact hx.elim
  | cons y v =>
    obtain ⟨hl, p, hp, j, hj, rfl⟩ := hx
    exact ⟨_, mem_E_cons.2 (Or.inr ⟨hl, p, hp, j, hj, rfl⟩), by simp only [val]; ring⟩

/-- If finitely many labels have no progressions of length `ℓ` in a node, their outputs do not
contain a cube of high dimension with side `ℓ`. -/
theorem no_cube (h : Scale M D L) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (K : Finset (ℕ × Label))
    (hK : ∀ q ∈ K, ∀ v, Adm L q.1 v → NoAP {x | New M L q.1 q.2 v x} ℓ) :
    ∃ (ι : Type) (_ : Fintype ι), ∀ (c : ℤ) (s : ι → ℤ), (∀ i, 0 < s i) →
      ¬ ∀ w : ι → Fin ℓ, ∃ q ∈ K, ∃ v, Adm L q.1 v ∧
        New M L q.1 q.2 v (c + ∑ i, ((w i : ℕ) : ℤ) * s i) := by
  classical
  obtain ⟨ι, hι, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin ℓ) K
  refine ⟨ι, hι, fun c s hs hw => ?_⟩
  choose q hq v hv hx using hw
  obtain ⟨ln, ⟨q₀, hq₀⟩, hln⟩ := H fun w => ⟨q w, hq w⟩
  have hln' : ∀ x, q (ln x) = q₀ := fun x => congrArg Subtype.val (hln x)
  let x0 : Fin ℓ := ⟨0, by omega⟩
  let a : ℤ := c + ∑ i, if ln.idxFun i = none then 0 else ((ln x0 i : ℕ) : ℤ) * s i
  let d : ℤ := ∑ i, if ln.idxFun i = none then s i else 0
  have hval : ∀ x : Fin ℓ, c + ∑ i, ((ln x i : ℕ) : ℤ) * s i = a + ((x : ℕ) : ℤ) * d := by
    intro x
    simp only [a, d, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [ln.apply_none x i hi]; ring
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hi
      have : ∀ x, ln x i = z := fun x => by
        change (ln.idxFun i).getD x = z
        rw [hz]; rfl
      rw [this, this]; ring
  let u : ℕ → List Row := fun i => if hi : i < ℓ then v (ln ⟨i, hi⟩) else []
  have hu : ∀ i < ℓ, Adm L q₀.1 (u i) ∧ New M L q₀.1 q₀.2 (u i) (a + (i : ℤ) * d) := by
    intro i hi
    have h1 := hv (ln ⟨i, hi⟩)
    have h2 := hx (ln ⟨i, hi⟩)
    rw [hval, hln'] at h2
    rw [hln'] at h1
    simp only [u, hi, dite_true]
    exact ⟨h1, h2⟩
  have hc := const_of_triples hℓ (fun i => code q₀.1 (u i)) fun i hi =>
    h.same_node (hu i (by omega)).2 (hu (i + 1) (by omega)).2 (hu (i + 2) hi).2
      (by push_cast; ring)
  have hd : d = 0 := hK q₀ hq₀ (u 0) (hu 0 (by omega)).1 a d fun i hi => by
    rw [← (code_inj (hc i hi)).2]; exact (hu i hi).2
  obtain ⟨i, hi⟩ := ln.proper
  have : 0 < d := Finset.sum_pos' (fun i _ => by split_ifs; exacts [(hs i).le, le_rfl])
    ⟨i, Finset.mem_univ i, by rw [ite_eq_left hi]; exact hs i⟩
  omega

/-! ### The first example -/

/-- One tree for each pair of a number `k` of columns and a finite set of polynomials. A label
consists of a polynomial and one constant column. -/
def sys₁ (e : ℕ → ℕ × Finset Pol0) : Sys where
  lab r _ := (e r).2 ×ˢ range (e r).1
  col j _ := {j}

theorem val_inj₁ {e : ℕ → ℕ × Finset Pol0} (h : Scale (sys₁ e) D L) {r : ℕ} {l : Label}
    {v : List Row} (hv : Adm L r v) {p q : ℤ × ℤ} (hp : p ∈ E (sys₁ e) L r l v)
    (hq : q ∈ E (sys₁ e) L r l v) (he : val l p = val l q) : p = q := by
  induction v generalizing p q with
  | nil => rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hq]
  | cons y v ih =>
    rcases h.eq_cases hv hp hq he with ⟨hp, hq⟩ | ⟨p', hp', q', hq', he', i, hi, j, hj, rfl, rfl⟩
    · exact ih hv.1 hp hq he
    · rw [ih hv.1 hp' hq' he', Finset.mem_singleton.1 hi, Finset.mem_singleton.1 hj]

theorem noAP₁ {e : ℕ → ℕ × Finset Pol0} (h : Scale (sys₁ e) D L) {r : ℕ} {l : Label}
    {v : List Row} (hv : Adm L r v) : NoAP {x | New (sys₁ e) L r l v x} 3 := by
  refine (noAP_vals h le_rfl (fun y v hv c => noAP_of_subsingleton le_rfl ?_) v hv).mono
    (fun x hx => New.exists_val hx) le_rfl
  rintro _ ⟨p, hp, hpc, i, hi, rfl⟩ _ ⟨q, hq, hqc, j, hj, rfl⟩
  rw [val_inj₁ h hv.1 hp hq (hpc.trans hqc.symm), Finset.mem_singleton.1 hi,
    Finset.mem_singleton.1 hj]

theorem cond1_sys₁ {e : ℕ → ℕ × Finset Pol0} (he : Function.Surjective e)
    (h : Scale (sys₁ e) D L) :
    Cond1 Set.univ (Set.Ici 2) {P | P.eval 0 = 0} (outputs (sys₁ e) L) := by
  classical
  intro k f _ T hT
  obtain ⟨r, hr⟩ := he (k, T.subtype fun P => P.eval 0 = 0)
  obtain ⟨H, y, v, hH, h0, hv, hA, hy⟩ := exists_path h r (fun _ => k)
    fun j t => if hj : j < k then f ⟨j, hj⟩ t else 0
  refine ⟨fun n => 2 * L (code r (v (n + 1))), H, fun n => ?_, hH, fun I hI j P hP => ?_⟩
  · have := h.pos r (v (n + 1)); simp only [Set.mem_Ici]; omega
  · have := path_mem (M := sys₁ e) h0 hv hA (⟨P, hT hP⟩, (j : ℕ)) (fun _ => j) I hI fun n _ => by
      simp [sys₁, hr, hP]
    simpa [val, hy, j.2] using this

theorem not_cond2_sys₁ {e : ℕ → ℕ × Finset Pol0} (h : Scale (sys₁ e) D L) :
    ¬ Cond2 (Set.Ici 1) Set.univ {X} (outputs (sys₁ e) L) := by
  classical
  intro hc
  obtain ⟨b, H, -, hH, hA⟩ := hc 3 (fun j _ => (j : ℕ) + 1) (fun j t => by simp) {X} (by simp)
  simp only [Finset.mem_singleton, forall_eq, eval_X, Finset.sum_const, nsmul_eq_mul] at hA
  have hpos : ∀ n, 0 < (((H n).card : ℕ) : ℤ) := fun n => by exact_mod_cast (hH.1 n).card_pos
  let K : Finset (ℕ × Label) := (range (H 0).card).biUnion fun r =>
    ((sys₁ e).lab r 0).image fun l => (r, l)
  obtain ⟨ι, _, hι⟩ := no_cube h le_rfl K fun q _ v hv => noAP₁ h hv
  let m := Fintype.card ι
  let σ : ι ≃ Fin m := Fintype.equivFin ι
  let c : ℤ := (b 0 + (H 0).card) + ∑ i, (b (σ i + 1) + (H (σ i + 1)).card)
  have hval : ∀ (z : Fin 3) (w : ι → Fin 3),
      c + ∑ i, ((w i : ℕ) : ℤ) * ((H (σ i + 1)).card : ℤ) + ((z : ℕ) : ℤ) * ((H 0).card : ℤ)
        ∈ outputs (sys₁ e) L := by
    intro z w
    have := hA (range (m + 1)) ⟨0, by simp⟩
      fun n => if n = 0 then z else if hn : n - 1 < m then w (σ.symm ⟨n - 1, hn⟩) else 0
    rw [← Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range, ← σ.sum_comp] at this
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply, ite_true] at this
    convert this using 1
    simp only [c, add_mul, Finset.sum_add_distrib, mul_comm, one_mul]
    ring
  refine hι c (fun i => ((H (σ i + 1)).card : ℤ)) (fun i => hpos _) fun w => ?_
  obtain ⟨r₀, l₀, v₀, a₀, n₀⟩ := hval 0 w
  obtain ⟨r₁, l₁, v₁, a₁, n₁⟩ := hval 1 w
  obtain ⟨r₂, l₂, v₂, a₂, n₂⟩ := hval 2 w
  obtain ⟨c1, -⟩ := h.same_node n₀ n₁ n₂ (by simp; ring)
  obtain ⟨rfl, rfl⟩ := code_inj c1
  have hdvd := dvd_sub (h.dvd_new a₁ n₁) (h.dvd_new a₀ n₀)
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
    add_sub_cancel_left] at hdvd n₀
  have hr := Nat.le_of_dvd (hH.1 0).card_pos (Int.natCast_dvd_natCast.1 hdvd)
  obtain ⟨n, hn⟩ := n₀.lab
  exact ⟨(r₀, l₀), Finset.mem_biUnion.2 ⟨r₀, Finset.mem_range.2 hr,
    Finset.mem_image_of_mem _ hn⟩, v₀, a₀, n₀⟩

/-! ### The second example -/

/-- One tree for each pair of a number `k` of columns and a finite set of polynomials. A label
is a polynomial, together with `k`. -/
def sys₂ (e : ℕ → ℕ × Finset Pol0) : Sys where
  lab r _ := (e r).2 ×ˢ {(e r).1}
  col k _ := range k

/-- Equal outputs of a label use the same sum of shifts. -/
theorem val_inj₂ {e : ℕ → ℕ × Finset Pol0} (h : Scale (sys₂ e) D L) {r : ℕ} {l : Label}
    {v : List Row} (hv : Adm L r v) {p q : ℤ × ℤ} (hp : p ∈ E (sys₂ e) L r l v)
    (hq : q ∈ E (sys₂ e) L r l v) (he : val l p = val l q) : p.1 = q.1 := by
  induction v generalizing p q with
  | nil => rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hq]
  | cons y v ih =>
    rcases h.eq_cases hv hp hq he with ⟨hp, hq⟩ | ⟨p', hp', q', hq', he', i, hi, j, hj, rfl, rfl⟩
    · exact ih hv.1 hp hq he
    · simp only [ih hv.1 hp' hq' he']

theorem noAP₂ {e : ℕ → ℕ × Finset Pol0} (h : Scale (sys₂ e) D L) {r : ℕ} {l : Label}
    {v : List Row} (hv : Adm L r v) :
    NoAP {x | New (sys₂ e) L r l v x} (l.1.1.natDegree * l.2 + 3) := by
  classical
  refine (noAP_vals h (Nat.le_add_left _ _) (fun y v hv c => ?_) v hv).mono
    (fun x hx => New.exists_val hx) le_rfl
  intro a d H
  have : ∀ i, ∃ q : (ℤ × ℤ) × ℕ, i < l.1.1.natDegree * l.2 + 3 → q.1 ∈ E (sys₂ e) L r l v ∧
      val l q.1 = c ∧ q.2 ∈ range l.2 ∧ a + (i : ℤ) * d = val l (q.1.1, q.1.2 + y q.2) := by
    intro i
    by_cases hi : i < l.1.1.natDegree * l.2 + 3
    · obtain ⟨p, hp, hpc, j, hj, he⟩ := H i hi
      exact ⟨(p, j), fun _ => ⟨hp, hpc, hj, he⟩⟩
    · exact ⟨((0, 0), 0), fun h => absurd h hi⟩
  choose q hq using this
  have hB : ∀ i < l.1.1.natDegree * l.2 + 3, (q i).1.1 = (q 0).1.1 := fun i hi =>
    val_inj₂ h hv.1 (hq i hi).1 (hq 0 (by omega)).1
      ((hq i hi).2.1.trans (hq 0 (by omega)).2.1.symm)
  by_cases hP : l.1.1 = 0
  · have h0 := (hq 0 (by omega)).2.2.2
    have h1 := (hq 1 (by omega)).2.2.2
    simp only [val, hP, eval_zero, hB 1 (by omega)] at h0 h1
    push_cast at h0 h1
    linarith
  · let R : ℤ[X] := l.1.1 - C (c - (q 0).1.1)
    have hR : R ≠ 0 := fun hR => by
      have h1 : l.1.1 = C (c - (q 0).1.1) := sub_eq_zero.1 hR
      have h2 := l.1.2
      rw [h1, eval_C] at h2
      exact hP (by rw [h1, h2, C_0])
    have hcard : (R.roots.toFinset ×ˢ range l.2).card < (range (l.1.1.natDegree * l.2 + 3)).card := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
      have : R.roots.toFinset.card ≤ l.1.1.natDegree :=
        (Multiset.toFinset_card_le _).trans ((card_roots' R).trans natDegree_sub_C.le)
      have := Nat.mul_le_mul_right l.2 this
      omega
    obtain ⟨i, hi, i', hi', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun i => ((q i).1.2, (q i).2)) (fun i hi => by
        have hi := Finset.mem_range.1 hi
        have h1 := (hq i hi).2.1
        rw [val, hB i hi] at h1
        refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, (hq i hi).2.2.1⟩)
        rw [Multiset.mem_toFinset, mem_roots hR, IsRoot, eval_sub, eval_C]
        linarith)
    rw [Finset.mem_range] at hi hi'
    have h1 := (hq i hi).2.2.2
    have h2 := (hq i' hi').2.2.2
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq
    rw [hB i hi, e1, e2, ← hB i' hi', ← h2] at h1
    have h3 : ((i : ℤ) - i') * d = 0 := by linarith
    refine (mul_eq_zero.1 h3).resolve_left ?_
    rw [sub_eq_zero]
    exact_mod_cast hne

theorem cond2_sys₂ {e : ℕ → ℕ × Finset Pol0} (he : Function.Surjective e)
    (h : Scale (sys₂ e) D L) :
    Cond2 Set.univ (Set.Ici 2) {P | P.eval 0 = 0} (outputs (sys₂ e) L) := by
  classical
  intro k f _ T hT
  obtain ⟨r, hr⟩ := he (k, T.subtype fun P => P.eval 0 = 0)
  obtain ⟨H, y, v, hH, h0, hv, hA, hy⟩ := exists_path h r (fun _ => k)
    fun j t => if hj : j < k then f ⟨j, hj⟩ t else 0
  refine ⟨fun n => 2 * L (code r (v (n + 1))), H, fun n => ?_, hH, fun I hI j P hP => ?_⟩
  · have := h.pos r (v (n + 1)); simp only [Set.mem_Ici]; omega
  · have := path_mem (M := sys₂ e) h0 hv hA (⟨P, hT hP⟩, k) (fun n => j n) I hI fun n _ => by
      simp [sys₂, hr, hP]
    simpa [val, hy] using this

theorem not_cond3_sys₂ {e : ℕ → ℕ × Finset Pol0} (h : Scale (sys₂ e) D L) :
    ¬ Cond3 (Set.Ici 1) Set.univ {X} (outputs (sys₂ e) L) := by
  classical
  intro hc
  obtain ⟨b, H, -, hH, hA⟩ := hc (fun j _ => (j : ℤ) + 1) (fun j t => by simp) {X} (by simp)
  simp only [Finset.mem_singleton, forall_eq, eval_X, Finset.sum_const, nsmul_eq_mul] at hA
  have hpos : ∀ n, 0 < (((H n).card : ℕ) : ℤ) := fun n => by exact_mod_cast (hH.1 n).card_pos
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = b 0 + (H 0).card := by
    have h1 := h.outputs_pos (hA {0} (by simp) (fun _ => 0) (fun n => Nat.zero_le _))
    simp only [Finset.sum_singleton, Nat.cast_zero, zero_add, mul_one, Set.mem_Ici] at h1
    exact ⟨(b 0 + (H 0).card).toNat, by omega⟩
  have hx0 : 0 < x := by
    have h1 := h.outputs_pos (hA {0} (by simp) (fun _ => 0) (fun n => Nat.zero_le _))
    simp only [Finset.sum_singleton, Nat.cast_zero, zero_add, mul_one, Set.mem_Ici] at h1
    omega
  let K : Finset (ℕ × Label) := (range x).biUnion fun r =>
    ((sys₂ e).lab r 0).image fun l => (r, l)
  let ℓ : ℕ := K.sup (fun q => q.2.1.1.natDegree * q.2.2) + 3
  obtain ⟨ι, _, hι⟩ := no_cube h (Nat.le_add_left 3 _ : 3 ≤ ℓ) K fun q hq v hv =>
    (noAP₂ h hv).mono subset_rfl (Nat.add_le_add_right
      (Finset.le_sup (f := fun q : ℕ × Label => q.2.1.1.natDegree * q.2.2) hq) 3)
  let n : ℕ := 2 * x + Fintype.card ι * ℓ + 1
  have h1 : ∀ j ≤ n, b n + ((j : ℤ) + 1) * (H n).card ∈ outputs (sys₂ e) L := by
    intro j hj
    have := hA {n} (by simp) (fun i => if i = n then j else 0)
      (fun i => by split_ifs <;> omega)
    simpa [mul_comm] using this
  have h2 : ∀ j ≤ n, b n + ((j : ℤ) + 1) * (H n).card + x ∈ outputs (sys₂ e) L := by
    intro j hj
    have := hA {0, n} (by simp) (fun i => if i = n then j else 0)
      (fun i => by split_ifs <;> omega)
    have h0n : (0 : ℕ) ≠ n := by omega
    rw [Finset.sum_pair h0n, Finset.sum_pair h0n] at this
    simp only [h0n, ite_false, ite_true, Nat.cast_zero, zero_add, mul_one] at this
    convert this using 1
    rw [hx]; ring
  refine hι (b n + (2 * x + 1) * (H n).card) (fun _ => ((H n).card : ℤ)) (fun _ => hpos n)
    fun w => ?_
  let j : ℕ := 2 * x + ∑ i, (w i : ℕ)
  have hj : j ≤ n := by
    have : ∑ i, (w i : ℕ) ≤ Fintype.card ι * ℓ := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (w i : ℕ)) ℓ
        fun i _ => (w i).2.le
    omega
  have hz : b n + (2 * x + 1) * (H n).card + ∑ i, ((w i : ℕ) : ℤ) * (H n).card =
      b n + ((j : ℤ) + 1) * (H n).card := by
    simp only [j, ← Finset.sum_mul]; push_cast; ring
  rw [hz]
  obtain ⟨r, l, v, a, hn⟩ := h1 j hj
  obtain ⟨r', l', v', a', hn'⟩ := h2 j hj
  have hbig : 2 * (x : ℤ) < b n + ((j : ℤ) + 1) * (H n).card := by
    have h3 := h.outputs_pos (h1 0 (Nat.zero_le _))
    simp only [Set.mem_Ici, Nat.cast_zero, zero_add, one_mul] at h3
    have h4 : (j : ℤ) * 1 ≤ j * (H n).card :=
      mul_le_mul_of_nonneg_left (by have := hpos n; omega) (Int.natCast_nonneg _)
    have h5 : 2 * (x : ℤ) ≤ j := by exact_mod_cast Nat.le_add_right (2 * x) _
    linarith
  have hsame : code r v = code r' v' := by
    by_contra hne
    have := (h.far hn hn' hne).2
    rw [sub_add_cancel_left, abs_neg, Nat.abs_cast] at this
    linarith
  obtain ⟨rfl, rfl⟩ := code_inj hsame
  have hdvd := dvd_sub (h.dvd_new a' hn') (h.dvd_new a hn)
  rw [add_sub_cancel_left] at hdvd
  have hr := Nat.le_of_dvd hx0 (Int.natCast_dvd_natCast.1 hdvd)
  obtain ⟨m, hm⟩ := hn.lab
  exact ⟨(r, l), Finset.mem_biUnion.2 ⟨r, Finset.mem_range.2 hr,
    Finset.mem_image_of_mem _ hm⟩, v, a, hn⟩

end CentralSetsHierarchy
