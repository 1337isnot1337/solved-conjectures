import Conjectures.CentralSetsHierarchy.Tree
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The example for a countable list

`outputs (sys₃ e) L` satisfies condition 3 but not condition 4. Along each infinite path the
positive differences of the outputs avoid all nonempty finite sums of `4 ^ code₂ ω t` for some
binary sequence `ω`. A simultaneous choice would put a set whose differences meet every such set
of finite sums on one path.

In contrast to Section 3 of `BRANCHES.md`, the binary sequence is chosen after the path. This is
possible since the scales only need lower bounds that depend on the depth.
-/

open Polynomial Finset

namespace CentralSetsHierarchy

/-! ### Sets of finite sums given by binary sequences -/

/-- The prefix of length `j` of a binary sequence, last term first. -/
def str (ω : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | j + 1 => ω j :: str ω j

/-- The number of the prefix of length `j`. -/
def code₂ (ω : ℕ → Bool) (j : ℕ) : ℕ := Encodable.encode (str ω j)

/-- `d` is a nonempty finite sum of distinct terms of the sequence `4 ^ code₂ ω j`. -/
def IsSum (ω : ℕ → Bool) (d : ℕ) : Prop :=
  ∃ F : Finset ℕ, F.Nonempty ∧ d = ∑ j ∈ F, 4 ^ code₂ ω j

theorem code₂_strictMono (ω : ℕ → Bool) : StrictMono (code₂ ω) :=
  strictMono_nat_of_lt_succ fun j => by
    rw [code₂, code₂, str, Encodable.encode_list_cons]
    exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)

theorem str_length (ω : ℕ → Bool) (j : ℕ) : (str ω j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [str, List.length_cons, ih]

theorem str_inj {ω ω' : ℕ → Bool} {j : ℕ} (h : str ω j = str ω' j) : ∀ i < j, ω i = ω' i := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    obtain ⟨h1, h2⟩ := List.cons.inj h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [ih h2 i hi, h1]

/-- The largest term of a sum determines its size. -/
theorem IsSum.top {ω : ℕ → Bool} {d : ℕ} (h : IsSum ω d) :
    ∃ j, 4 ^ code₂ ω j ≤ d ∧ 3 * d < 4 ^ (code₂ ω j + 1) := by
  classical
  obtain ⟨F, hF, rfl⟩ := h
  refine ⟨F.max' hF, Finset.single_le_sum (f := fun j => 4 ^ code₂ ω j)
    (fun _ _ => Nat.zero_le _) (F.max'_mem hF), ?_⟩
  have h1 : ∑ j ∈ F, 4 ^ code₂ ω j ≤ ∑ i ∈ range (code₂ ω (F.max' hF) + 1), 4 ^ i := by
    rw [← Finset.sum_image (f := fun i => 4 ^ i) (g := code₂ ω)
      (code₂_strictMono ω).injective.injOn]
    refine Finset.sum_le_sum_of_subset fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((code₂_strictMono ω).monotone (F.le_max' j hj)))
  have h2 : ∀ n, 3 * ∑ i ∈ range n, 4 ^ i + 1 = 4 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := h2 (code₂ ω (F.max' hF) + 1)
  omega

/-- No sum lies between `1.8 L` and `2.1 L` for a power `L` of four. -/
theorem not_isSum_of_gap {ω : ℕ → Bool} {d e : ℕ} (h1 : 18 * 4 ^ e ≤ 10 * d)
    (h2 : 10 * d ≤ 21 * 4 ^ e) : ¬ IsSum ω d := by
  intro h
  obtain ⟨j, h3, h4⟩ := h.top
  rcases Nat.lt_or_ge e (code₂ ω j) with hj | hj
  · have h5 : 4 ^ (e + 1) ≤ 4 ^ code₂ ω j := Nat.pow_le_pow_right (by norm_num) hj
    have : 0 < 4 ^ e := by positivity
    rw [pow_succ] at h5
    omega
  · have h5 : 4 ^ (code₂ ω j + 1) ≤ 4 ^ (e + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ 4 e] at h5
    omega

theorem exists_code_bound (m : ℕ) : ∃ B, ∀ ω, code₂ ω m ≤ B := by
  induction m with
  | zero => exact ⟨_, fun ω => le_rfl⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨(B + 1 + 1) ^ 2, fun ω => ?_⟩
    rw [code₂, str, Encodable.encode_list_cons]
    refine Nat.succ_le_of_lt ((Nat.pair_lt_max_add_one_sq _ _).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le ?_ ((hB ω).trans (Nat.le_succ B)))) 2))
    cases ω m <;> simp

/-- A large number determines the first `m` terms of all binary sequences for which it is a sum. -/
theorem exists_threshold (m : ℕ) : ∃ B, ∀ d, B ≤ d → ∀ ω ω', IsSum ω d → IsSum ω' d →
    ∀ i < m, ω i = ω' i := by
  obtain ⟨B, hB⟩ := exists_code_bound m
  refine ⟨4 ^ (B + 1), fun d hd ω ω' h h' => ?_⟩
  obtain ⟨j, h1, h2⟩ := h.top
  obtain ⟨j', h1', h2'⟩ := h'.top
  have e1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).1
    (show 4 ^ code₂ ω j < 4 ^ (code₂ ω' j' + 1) by omega)
  have e2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).1
    (show 4 ^ code₂ ω' j' < 4 ^ (code₂ ω j + 1) by omega)
  have hs : str ω j = str ω' j' := Encodable.encode_injective (show code₂ ω j = code₂ ω' j' by omega)
  obtain rfl : j = j' := by rw [← str_length ω j, hs, str_length]
  have hj : m ≤ j := by
    by_contra hj
    have h3 := ((code₂_strictMono ω).monotone (not_le.1 hj).le).trans (hB ω)
    have := Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.succ_le_succ h3)
    omega
  exact fun i hi => str_inj hs i (hi.trans_le hj)

/-- If finite sets of at most `K n` large numbers are given for all `n`, then some binary sequence
has none of these numbers as a sum. The lower bound `D n` needed for the numbers in the `n`th set
depends only on `n` and the function `K`. -/
theorem exists_avoid (K : ℕ → ℕ) : ∃ D : ℕ → ℕ, ∀ Δ : ℕ → Finset ℕ, (∀ n, (Δ n).card ≤ K n) →
    (∀ n, ∀ d ∈ Δ n, D n ≤ d) → ∃ ω, ∀ n, ∀ d ∈ Δ n, ¬ IsSum ω d := by
  classical
  choose D hD using fun n => exists_threshold (Nat.pair n (K n))
  refine ⟨D, fun Δ hΔ hΔD => ?_⟩
  let t : ℕ → ℕ → ℕ := fun n i => (Δ n).toList.getD i 0
  let σ : ℕ → ℕ → Bool := fun d => if h : ∃ ω, IsSum ω d then h.choose else fun _ => false
  refine ⟨fun β => !σ (t (Nat.unpair β).1 (Nat.unpair β).2) β, fun n d hd hs => ?_⟩
  obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hd)
  have hiK : i < K n := by
    rw [Finset.length_toList] at hi
    exact hi.trans_le (hΔ n)
  have ht : t n i = d := by simp only [t]; rw [List.getD_eq_getElem _ _ hi, hid]
  have hσ : IsSum (σ d) d := by
    have hex : ∃ ω, IsSum ω d := ⟨_, hs⟩
    simp only [σ, hex, dite_true]
    exact hex.choose_spec
  have := hD n d (hΔD n d hd) _ _ hs hσ (Nat.pair n i) (Nat.pair_lt_pair_right n hiK)
  simp [ht] at this

/-! ### All outputs up to a node -/

/-- Zero and all outputs along the path to a node. -/
noncomputable def outs (M : Sys) (g : ℕ → ℕ) (r : ℕ) : List Row → Finset ℤ
  | [] => {0}
  | y :: v => outs M g r v ∪ (M.lab r v.length).biUnion fun l =>
      (E M g r l v ×ˢ M.col l.2 v.length).image
        fun q => 2 * (g (code r (y :: v)) : ℤ) + val l (q.1.1, q.1.2 + y q.2)

variable {M : Sys} {D L : ℕ → ℕ}

theorem mem_outs_cons {g : ℕ → ℕ} {r : ℕ} {y : Row} {v : List Row} {x : ℤ} :
    x ∈ outs M g r (y :: v) ↔ x ∈ outs M g r v ∨ ∃ l, New M g r l (y :: v) x := by
  rw [outs, Finset.mem_union]
  refine or_congr_right ?_
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Prod.exists, New]
  constructor
  · rintro ⟨P, a, hl, b, c, j, ⟨h1, h2⟩, rfl⟩
    exact ⟨P, a, hl, b, c, h1, j, h2, rfl⟩
  · rintro ⟨P, a, hl, b, c, h1, j, h2, rfl⟩
    exact ⟨P, a, hl, b, c, j, ⟨h1, h2⟩, rfl⟩

theorem New.mem_outs {r : ℕ} {l : Label} {v : List Row} {x : ℤ} (hx : New M L r l v x) :
    x ∈ outs M L r v := by
  cases v with
  | nil => exact hx.elim
  | cons y v => exact mem_outs_cons.2 (Or.inr ⟨l, hx⟩)

theorem val_mem_outs {r : ℕ} {l : Label} {v : List Row} {p : ℤ × ℤ} (hp : p ∈ E M L r l v) :
    val l p ∈ outs M L r v := by
  induction v generalizing p with
  | nil =>
    obtain rfl := Finset.mem_singleton.1 hp
    simp [val, l.1.2, outs]
  | cons y v ih =>
    rcases mem_E_cons.1 hp with hp | ⟨hl, q, hq, j, hj, rfl⟩
    · exact mem_outs_cons.2 (Or.inl (ih hp))
    · exact mem_outs_cons.2 (Or.inr ⟨l, Scale.val_new hl hq hj⟩)

namespace Scale

variable (h : Scale M D L)
include h

theorem outs_bounds {r : ℕ} {v : List Row} {x : ℤ} (hx : x ∈ outs M L r v) :
    0 ≤ x ∧ 10 * x ≤ 21 * (L (code r v) : ℤ) := by
  induction v with
  | nil => obtain rfl := Finset.mem_singleton.1 hx; simp
  | cons y v ih =>
    rcases mem_outs_cons.1 hx with hx | ⟨l, hx⟩
    · have := h.lt _ _ (code_lt r y v)
      have := ih hx
      omega
    · have := h.new_bounds hx
      omega

omit h in
/-- A new output is congruent to an earlier one modulo sixteen times the scale of the parent. -/
theorem trunc_new {r : ℕ} {l : Label} {y : Row} {v : List Row} (h : Scale M D L)
    (hy : Adm L r (y :: v)) {x : ℤ} (hx : New M L r l (y :: v) x) :
    ∃ t ∈ outs M L r v, (16 * (L (code r v) : ℤ)) ∣ x - t := by
  obtain ⟨-, p, hp, j, -, rfl⟩ := hx
  refine ⟨_, val_mem_outs hp, ?_⟩
  have h1 := val_congr (l := l) (a := p.1) (u := p.2) (hy.2 j)
  have h2 : (16 * (L (code r v) : ℤ)) ∣ L (code r (y :: v)) := by
    exact_mod_cast h.dvd_of_lt (code_lt r y v)
  have := dvd_add (dvd_mul_of_dvd_right h2 2) h1
  convert this using 1
  simp only [Prod.mk.eta]
  ring

omit h in
theorem _root_.CentralSetsHierarchy.code_le_of_suffix {r : ℕ} {u w : List Row} (huw : u <:+ w) :
    code r u ≤ code r w := by
  induction w with
  | nil => rw [List.suffix_nil.1 huw]
  | cons y w ih =>
    rcases List.suffix_cons_iff.1 huw with rfl | huw
    · exact le_rfl
    · exact (ih huw).trans (code_lt r y w).le

omit h in
theorem _root_.CentralSetsHierarchy.Adm.suffix {r : ℕ} {u w : List Row} (hw : Adm L r w)
    (huw : u <:+ w) : Adm L r u := by
  induction w with
  | nil => rw [List.suffix_nil.1 huw]; trivial
  | cons y w ih =>
    rcases List.suffix_cons_iff.1 huw with rfl | huw
    · exact hw
    · exact ih hw.1 huw

/-- An output at a node is congruent to one at any ancestor `u`, modulo sixteen times the scale
of `u`. -/
theorem trunc {r : ℕ} {u w : List Row} (huw : u <:+ w) (hw : Adm L r w) {x : ℤ}
    (hx : x ∈ outs M L r w) : ∃ t ∈ outs M L r u, (16 * (L (code r u) : ℤ)) ∣ x - t := by
  induction w generalizing x with
  | nil => rw [List.suffix_nil.1 huw]; exact ⟨x, hx, by simp⟩
  | cons y w ih =>
    rcases List.suffix_cons_iff.1 huw with rfl | huw
    · exact ⟨x, hx, by simp⟩
    · rcases mem_outs_cons.1 hx with hx | ⟨l, hx⟩
      · exact ih huw hw.1 hx
      · obtain ⟨s, hs, hd⟩ := trunc_new h hw hx
        obtain ⟨t, ht, hd'⟩ := ih huw hw.1 hs
        refine ⟨t, ht, ?_⟩
        have hle : (16 * (L (code r u) : ℤ)) ∣ 16 * (L (code r w) : ℤ) := by
          rcases (code_le_of_suffix (r := r) huw).eq_or_lt with he | hlt
          · rw [he]
          · exact dvd_mul_of_dvd_right (by exact_mod_cast h.dvd_of_lt hlt) _
        have := dvd_add (hle.trans hd) hd'
        rwa [sub_add_sub_cancel] at this

end Scale

/-! ### The third example -/

/-- A single tree. At row `n` the first `n + 1` polynomials and the first `n + 1` columns are
allowed. The second component of the labels is not used. -/
def sys₃ (e : ℕ → Pol0) : Sys where
  lab r n := if r = 0 then (range (n + 1)).map ⟨fun a => ((e a, a) : Label), fun _ _ h =>
    (Prod.mk.inj h).2⟩ else ∅
  col _ n := range (n + 1)

/-- The number of outputs at a node is bounded in terms of its depth. -/
theorem exists_card_bound (e : ℕ → Pol0) : ∃ C : ℕ → ℕ, Monotone C ∧
    ∀ g r v, (outs (sys₃ e) g r v).card ≤ C v.length := by
  classical
  let c : ℕ → ℕ := fun n => Nat.rec 1 (fun n c => c + c * (n + 1)) n
  have hc : ∀ n, c (n + 1) = c n + c n * (n + 1) := fun n => rfl
  have hE : ∀ g r l v, (E (sys₃ e) g r l v).card ≤ c v.length := by
    intro g r l v
    induction v with
    | nil => exact le_rfl
    | cons y v ih =>
      rw [E, List.length_cons, hc]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ih ?_)
      split_ifs
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_product]
        exact Nat.mul_le_mul ih (by simp [sys₃])
      · simp
  let C : ℕ → ℕ := fun n => Nat.rec 1 (fun n C => C + (n + 1) * (c n * (n + 1))) n
  have hC : ∀ n, C (n + 1) = C n + (n + 1) * (c n * (n + 1)) := fun n => rfl
  refine ⟨C, monotone_nat_of_le_succ fun n => by rw [hC]; exact Nat.le_add_right _ _,
    fun g r v => ?_⟩
  induction v with
  | nil => exact le_rfl
  | cons y v ih =>
    rw [outs, List.length_cons, hC]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ih ?_)
    refine (Finset.card_biUnion_le_card_mul _ _ (c v.length * (v.length + 1)) fun l _ => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hE _ _ _ _) (by simp [sys₃])
    · simp only [sys₃]
      split_ifs <;> simp

theorem cond3_sys₃ {e : ℕ → Pol0} (he : Function.Surjective e) (h : Scale (sys₃ e) D L) :
    Cond3 Set.univ (Set.Ici 2) {P | P.eval 0 = 0} (outputs (sys₃ e) L) := by
  classical
  intro f _ T hT
  obtain ⟨H, y, v, hH, h0, hv, hA, hy⟩ := exists_path h 0 (fun n => n + 1) f
  choose a ha using he
  let N : ℕ := (T.subtype fun P => P.eval 0 = 0).sup a
  refine ⟨fun n => 2 * L (code 0 (v (n + N + 1))), fun n => H (n + N), fun n => ?_,
    ⟨fun n => hH.1 _, fun m n hmn => hH.2 _ _ (by omega)⟩, fun I hI j hj P hP => ?_⟩
  · have := h.pos 0 (v (n + N + 1)); simp only [Set.mem_Ici]; omega
  · have haN : a ⟨P, hT hP⟩ ≤ N := Finset.le_sup (f := a) (by simpa using hP)
    have := path_mem (M := sys₃ e) h0 hv hA (⟨P, hT hP⟩, a ⟨P, hT hP⟩) (fun n => j (n - N))
      (I.map (addRightEmbedding N)) (by simpa using hI) fun n hn => by
        obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hn
        have := hj m
        simp only [sys₃, addRightEmbedding_apply, ite_true, Finset.mem_map, Finset.mem_range, Nat.add_sub_cancel]
        exact ⟨⟨a ⟨P, hT hP⟩, by omega, Prod.ext (ha _) rfl⟩, by omega⟩
    have hy' : ∀ n, y (n + N) (j n) = ∑ t ∈ H (n + N), f (j n) t := fun n =>
      hy _ _ (by have := hj n; omega)
    simpa [val, hy'] using this

/-- Along every infinite path, the positive differences of outputs avoid the sums given by some
binary sequence. -/
theorem exists_avoiding_path (e : ℕ → Pol0) : ∃ D : ℕ → ℕ, ∀ L, Scale (sys₃ e) D L →
    ∀ (y : ℕ → Row) (v : ℕ → List Row), v 0 = [] → (∀ n, v (n + 1) = y n :: v n) →
      (∀ n, Adm L 0 (v n)) → ∃ ω, ∀ n, ∀ x ∈ outs (sys₃ e) L 0 (v n),
        ∀ x' ∈ outs (sys₃ e) L 0 (v n), x < x' → ¬ IsSum ω (x' - x).toNat := by
  classical
  obtain ⟨C, -, hC⟩ := exists_card_bound e
  obtain ⟨D, hD⟩ := exists_avoid fun n => C (n + 1) * C (n + 1)
  refine ⟨D, fun L h y v h0 hv hA => ?_⟩
  have hlen : ∀ n, (v n).length = n := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih => rw [hv, List.length_cons, ih]
  let O : ℕ → Finset ℤ := fun n => outs (sys₃ e) L 0 (v n)
  obtain ⟨ω, hω⟩ := hD (fun n => ((O (n + 1) ×ˢ O (n + 1)).image
    fun p => (p.2 - p.1).toNat).filter fun d => D n ≤ d) (fun n => by
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_product]
      have : (O (n + 1)).card ≤ C (n + 1) := by
        have := hC L 0 (v (n + 1)); rwa [hlen] at this
      exact Nat.mul_le_mul this this) (fun n d hd => (Finset.mem_filter.1 hd).2)
  refine ⟨ω, fun n => ?_⟩
  induction n with
  | zero =>
    intro x hx x' hx' hlt
    rw [h0] at hx hx'
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hx'] at hlt
    omega
  | succ n ih =>
    intro x hx x' hx' hlt
    have hAn := hA (n + 1)
    have hcode := h.lt _ _ (code_lt 0 (y n) (v n))
    have hpos := h.pos 0 (v n)
    have hmem : D n ≤ (x' - x).toNat → ¬ IsSum ω (x' - x).toNat := fun hd =>
      hω n _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
        ⟨(x, x'), Finset.mem_product.2 ⟨hx, hx'⟩, rfl⟩, hd⟩)
    rw [hv] at hx hx' hAn
    rcases mem_outs_cons.1 hx with ho | ⟨l, hn⟩ <;>
      rcases mem_outs_cons.1 hx' with ho' | ⟨l', hn'⟩
    · exact ih x ho x' ho' hlt
    · have b1 := h.outs_bounds ho
      have b2 := h.new_bounds hn'
      obtain ⟨k, hk⟩ := h.pow 0 (y n :: v n)
      rw [zero_add, one_mul] at hk
      exact not_isSum_of_gap (e := k) (by rw [← hk]; omega) (by rw [← hk]; omega)
    · have b1 := h.outs_bounds ho'
      have b2 := h.new_bounds hn
      omega
    · obtain ⟨t, ht, m, hm⟩ := Scale.trunc_new h hAn hn
      obtain ⟨t', ht', m', hm'⟩ := Scale.trunc_new h hAn hn'
      have b1 := h.outs_bounds ht
      have b2 := h.outs_bounds ht'
      have hd : x' - x = t' - t + 16 * (L (code 0 (v n)) : ℤ) * (m' - m) := by linarith
      rcases lt_trichotomy (m' - m) 0 with hneg | hz | hp
      · have : 16 * (L (code 0 (v n)) : ℤ) * (m' - m) ≤ 16 * (L (code 0 (v n)) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
      · rw [hz, mul_zero, add_zero] at hd
        rw [hd]
        exact ih t ht t' ht' (by omega)
      · refine hmem ?_
        have : 16 * (L (code 0 (v n)) : ℤ) * 1 ≤ 16 * (L (code 0 (v n)) : ℤ) * (m' - m) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        have := h.dep 0 (v n)
        rw [hlen] at this
        omega

/-! ### Consequences of a simultaneous choice -/

section Simultaneous

variable {A : Set ℤ} {b : Finset (ℕ → ℤ) → ℤ} {H : Finset (ℕ → ℤ) → Finset ℕ}

/-- The single values of a simultaneous choice. -/
def singles (b : Finset (ℕ → ℤ) → ℤ) (H : Finset (ℕ → ℤ) → Finset ℕ) : Set ℤ :=
  {x | ∃ G, Fam (Set.Ici 1) G ∧ ∃ f ∈ G, x = b G + ∑ t ∈ H G, f t}

variable (h1 : ∀ G, Fam (Set.Ici 1) G → (H G).Nonempty)

include h1 in
/-- For every sequence of positive integers two single values differ by a nonempty finite sum. -/
theorem exists_singles_sub (d : ℕ → ℤ) (hd : ∀ t, 1 ≤ d t) : ∃ x ∈ singles b H,
    ∃ x' ∈ singles b H, ∃ F : Finset ℕ, F.Nonempty ∧ x' - x = ∑ t ∈ F, d t := by
  classical
  have hG : Fam (Set.Ici 1) {fun _ => 1, fun t => 1 + d t} := by
    refine ⟨by simp, fun f hf t => ?_⟩
    rcases Finset.mem_insert.1 hf with rfl | hf
    · simp
    · rw [Finset.mem_singleton.1 hf]
      have := hd t
      simp only [Set.mem_Ici]; omega
  refine ⟨_, ⟨_, hG, _, Finset.mem_insert_self _ _, rfl⟩, _,
    ⟨_, hG, _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩, _, h1 _ hG, ?_⟩
  rw [Finset.sum_add_distrib]
  ring

variable (h3 : ∀ {G : ℕ → Finset (ℕ → ℤ)}, StrictMono G → (∀ n, Fam (Set.Ici 1) (G n)) →
  ∀ {g : ℕ → ℕ → ℤ}, (∀ n, g n ∈ G n) → ∀ {I : Finset ℕ}, I.Nonempty →
    ∑ n ∈ I, b (G n) + ∑ n ∈ I, ∑ t ∈ H (G n), g n t ∈ A)

include h1 h3 in
/-- The set contains arbitrarily large multiples `z` of `q` together with `z + F`, for every
finite set `F` of single values. -/
theorem exists_translate (hA : A ⊆ Set.Ici 1) (F : Finset ℤ) (hF : ∀ x ∈ F, x ∈ singles b H)
    (q : ℕ) (hq : 0 < q) (N : ℕ) :
    ∃ z : ℤ, (N : ℤ) < z ∧ (q : ℤ) ∣ z ∧ z ∈ A ∧ ∀ x ∈ F, z + x ∈ A := by
  classical
  choose! Gx hGx fx hfx hx using hF
  let big : ℕ → ℤ := fun _ => N + 1
  -- all sequences used so far and two constant ones
  let G₀ : Finset (ℕ → ℤ) := insert (fun _ => 1) (insert big (F.biUnion Gx))
  have hG₀ : ∀ f ∈ G₀, ∀ t, f t ∈ Set.Ici (1 : ℤ) := by
    intro f hf t
    rcases Finset.mem_insert.1 hf with rfl | hf
    · simp
    rcases Finset.mem_insert.1 hf with rfl | hf
    · simp [big]
    · obtain ⟨x, hx, hf⟩ := Finset.mem_biUnion.1 hf
      exact (hGx x hx).2 f hf t
  have hnt : (Set.Ici (1 : ℤ)).Nontrivial := ⟨1, by simp, 2, by simp, by norm_num⟩
  obtain ⟨G, hG, hGF, hGf⟩ := exists_chain hnt (fun j => G₀.toList.getD j fun _ => 1)
    (fun j t => by
      by_cases hj : j < G₀.toList.length
      · rw [List.getD_eq_getElem _ _ hj]
        exact hG₀ _ (Finset.mem_toList.1 (List.getElem_mem hj)) t
      · rw [List.getD_eq_default _ _ (by omega)]; simp)
  have hsub : ∀ n, G₀.card ≤ n → G₀ ⊆ G n := by
    intro n hn f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hf)
    have := hGf n j (by rw [Finset.length_toList] at hj; omega)
    rwa [List.getD_eq_getElem _ _ hj] at this
  let c := G₀.card
  let G' : ℕ → Finset (ℕ → ℤ) := fun n => G (c + 1 + n)
  have hG' : StrictMono G' := fun m n hmn => hG (by omega)
  have hbig : ∀ n, big ∈ G' n := fun n => hsub _ (by omega)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hone : ∀ n, (fun _ => 1) ∈ G' n := fun n => hsub _ (by omega) (Finset.mem_insert_self _ _)
  let s : ℕ → ℤ := fun n => b (G' n) + ∑ t ∈ H (G' n), big t
  have hs : ∀ n, (N : ℤ) < s n := by
    intro n
    have h4 := hA (h3 hG' (fun n => hGF _) hone (I := {n}) (by simp))
    have h5 : (1 : ℤ) ≤ (H (G' n)).card := by exact_mod_cast (h1 _ (hGF _)).card_pos
    simp only [Finset.sum_singleton, Finset.sum_const, nsmul_eq_mul, mul_one, Set.mem_Ici] at h4
    simp only [s, big, Finset.sum_const, nsmul_eq_mul]
    have h6 : (N : ℤ) * 1 ≤ N * (H (G' n)).card :=
      mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg _)
    linarith
  obtain ⟨I, hI, -, hdvd⟩ := exists_block q hq 1 0 fun _ => s
  have hsum : ∑ n ∈ I, s n = ∑ n ∈ I, b (G' n) + ∑ n ∈ I, ∑ t ∈ H (G' n), big t := by
    simp only [s, Finset.sum_add_distrib]
  refine ⟨∑ n ∈ I, s n, ?_, hdvd 0 (by norm_num), ?_, fun x hxF => ?_⟩
  · obtain ⟨n, hn⟩ := hI
    exact (hs n).trans_le (Finset.single_le_sum
      (fun i _ => (Int.natCast_nonneg N).trans (hs i).le) hn)
  · rw [hsum]
    exact h3 hG' (fun n => hGF _) hbig hI
  · let Γ : ℕ → Finset (ℕ → ℤ) := fun n => Nat.casesOn n (Gx x) G'
    have hΓ : StrictMono Γ := strictMono_nat_of_lt_succ fun n => by
      cases n with
      | zero =>
        have h4 : Gx x ⊆ G₀ := fun f hf => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.2 ⟨x, hxF, hf⟩))
        exact lt_of_le_of_lt (h4.trans (hsub c le_rfl)) (hG (by omega : c < c + 1 + 0))
      | succ n => exact hG' (Nat.lt_succ_self n)
    have h5 := h3 hΓ (fun n => by cases n; exacts [hGx x hxF, hGF _])
      (g := fun n => Nat.casesOn n (fx x) fun _ => big)
      (fun n => by cases n; exacts [hfx x hxF, hbig _])
      (I := insert 0 (I.map (addRightEmbedding 1))) (by simp)
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_map,
      Finset.sum_map] at h5
    have h6 : b (Gx x) + ∑ n ∈ I, b (G' n) +
        (∑ t ∈ H (Gx x), fx x t + ∑ n ∈ I, ∑ t ∈ H (G' n), big t) ∈ A := h5
    rw [add_add_add_comm, ← hx x hxF, ← hsum, add_comm] at h6
    exact h6

include h1 in
theorem singles_infinite (hA : singles b H ⊆ Set.Ici 1) : (singles b H).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨x, hx, x', hx', F, ⟨t, ht⟩, he⟩ := exists_singles_sub (b := b) h1 (fun _ => |B| + 1)
    fun _ => by have := abs_nonneg B; omega
  have h4 : |B| + 1 ≤ ∑ t ∈ F, (|B| + 1) :=
    Finset.single_le_sum (f := fun _ => |B| + 1) (fun _ _ => by positivity) ht
  have h5 := hB hx'
  have h6 : (1 : ℤ) ≤ x := hA hx
  have := le_abs_self B
  linarith

end Simultaneous

theorem exists_cons_suffix {α : Type*} {u w : List α} (h : u <:+ w) (hne : u ≠ w) :
    ∃ y, y :: u <:+ w := by
  induction w with
  | nil => exact absurd (List.suffix_nil.1 h) hne
  | cons z w ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact absurd rfl hne
    · by_cases he : u = w
      · exact ⟨z, he ▸ List.suffix_rfl⟩
      · obtain ⟨y, hy⟩ := ih h he
        exact ⟨y, hy.trans (List.suffix_cons z w)⟩

/-- The bounds on the scales can be chosen so that condition 4 fails. -/
theorem not_cond4_sys₃ (e : ℕ → Pol0) : ∃ D : ℕ → ℕ, ∀ L, Scale (sys₃ e) D L →
    ¬ Cond4 (Set.Ici 1) Set.univ {X} (outputs (sys₃ e) L) := by
  classical
  obtain ⟨D, hD⟩ := exists_avoiding_path e
  obtain ⟨C, hCm, hC⟩ := exists_card_bound e
  refine ⟨D, fun L h hc => ?_⟩
  obtain ⟨b, H, hbH, -, h3⟩ := hc {X} (by simp)
  have h1 : ∀ G, Fam (Set.Ici 1) G → (H G).Nonempty := fun G hG => (hbH G hG).2
  have h3' : ∀ {G : ℕ → Finset (ℕ → ℤ)}, StrictMono G → (∀ n, Fam (Set.Ici 1) (G n)) →
      ∀ {g : ℕ → ℕ → ℤ}, (∀ n, g n ∈ G n) → ∀ {I : Finset ℕ}, I.Nonempty →
      ∑ n ∈ I, b (G n) + ∑ n ∈ I, ∑ t ∈ H (G n), g n t ∈ outputs (sys₃ e) L :=
    fun hG hGF g hg I hI => by
      simpa only [eval_X] using chain_mem h3 hG hGF hg hI (Finset.mem_singleton_self X)
  have hAll : singles b H ⊆ outputs (sys₃ e) L := by
    rintro x ⟨G, hG, f, hf, rfl⟩
    simpa using h3 1 (fun _ => G) (fun _ => f) one_pos (Subsingleton.strictMono _)
      (fun _ => hG) (fun _ => hf) X (by simp)
  have hpos := hAll.trans h.outputs_pos
  -- the nodes that contain large translates of finite parts of the set of single values
  have hw : ∀ l : ℕ, ∃ (z : ℤ) (w : List Row), Adm L 0 w ∧ (l.factorial : ℤ) ∣ z ∧
      ∀ x ∈ singles b H, x ≤ l → z + x ∈ outs (sys₃ e) L 0 w := by
    intro l
    obtain ⟨z, hz, hdvd, hzA, hzF⟩ := exists_translate h1 h3' h.outputs_pos
      ((Icc 1 (l : ℤ)).filter fun x => x ∈ singles b H) (fun x hx => (Finset.mem_filter.1 hx).2)
      l.factorial l.factorial_pos (2 * l)
    obtain ⟨r, lb, w, hw, hn⟩ := hzA
    obtain rfl : r = 0 := by
      obtain ⟨n, hn⟩ := hn.lab
      by_contra hr
      simp [sys₃, hr] at hn
    refine ⟨z, w, hw, hdvd, fun x hx hxl => ?_⟩
    have hx1 : 1 ≤ x := hpos hx
    obtain ⟨r', lb', w', hw', hn'⟩ := hzF x
      (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hx1, hxl⟩, hx⟩)
    have hsame : code r' w' = code 0 w := by
      by_contra hne
      have := (h.far hn hn' (Ne.symm hne)).2
      rw [sub_add_cancel_left, abs_neg, abs_of_pos (by omega)] at this
      push_cast at hz
      omega
    obtain ⟨rfl, rfl⟩ := code_inj hsame
    exact hn'.mem_outs
  choose z w hwA hzd hzw using hw
  -- nodes above infinitely many of these
  let Good : List Row → Prop := fun u => ∀ N, ∃ l ≥ N, u <:+ w l
  have step : ∀ u, Good u → ∃ y, Good (y :: u) := by
    intro u hu
    by_contra hcon
    simp only [Good, not_exists, not_forall, not_and] at hcon
    choose N hN using hcon
    obtain ⟨F, hFs, hFc⟩ := (singles_infinite h1 hpos).exists_subset_card_eq (C (u.length + 1) + 1)
    obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ x ∈ F, x ≤ B := ⟨F.sup Int.toNat, fun x hx => by
      have := Finset.le_sup (f := Int.toNat) hx
      omega⟩
    have hfin : {y : Row | code 0 (y :: u) ≤ B}.Finite :=
      (Set.finite_Iic B).preimage fun y _ y' _ he => (List.cons.inj (code_inj he).2).1
    obtain ⟨l, hl, hul⟩ := hu (max B (hfin.toFinset.sup N))
    have hmem : ∀ x ∈ F, z l + x ∈ outs (sys₃ e) L 0 (w l) := fun x hx =>
      hzw l x (hFs hx) ((hB x hx).trans (by exact_mod_cast (le_max_left _ _).trans hl))
    by_cases he : u = w l
    · have h4 : F.card ≤ (outs (sys₃ e) L 0 (w l)).card :=
        Finset.card_le_card_of_injOn (fun x => z l + x) (fun x hx => hmem x hx)
          fun x _ y _ hxy => add_left_cancel hxy
      have h5 := hC L 0 (w l)
      rw [← he] at h5 h4
      have := hCm (Nat.le_succ u.length)
      rw [Nat.succ_eq_add_one] at this
      omega
    · obtain ⟨y, hy⟩ := exists_cons_suffix hul he
      have hcode : B < code 0 (y :: u) := by
        by_contra hle
        have h4 : N y ≤ hfin.toFinset.sup N :=
          Finset.le_sup (hfin.mem_toFinset.2 (not_lt.1 hle))
        exact hN y l (h4.trans ((le_max_right _ _).trans hl)) hy
      have hBL := hcode.trans_le (h.le_self _)
      choose! t ht htd using fun x (hx : x ∈ F) => h.trunc hy (hwA l) (hmem x hx)
      have h4 : F.card ≤ (outs (sys₃ e) L 0 (y :: u)).card := by
        refine Finset.card_le_card_of_injOn t (fun x hx => ht x hx) fun x hx x' hx' hxx => ?_
        have h5 := dvd_sub (htd x hx) (htd x' hx')
        rw [hxx, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] at h5
        have a1 : 1 ≤ x := hpos (hFs hx)
        have a2 : 1 ≤ x' := hpos (hFs hx')
        have a3 := hB x hx
        have a4 := hB x' hx'
        have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
        omega
      have h5 := hC L 0 (y :: u)
      rw [List.length_cons] at h5
      omega
  choose! y hy using step
  let v : ℕ → List Row := fun n => Nat.rec [] (fun _ v => y v :: v) n
  have hv : ∀ n, v (n + 1) = y (v n) :: v n := fun n => rfl
  have hgood : ∀ n, Good (v n) := by
    intro n
    induction n with
    | zero => exact fun N => ⟨N, le_rfl, List.nil_suffix⟩
    | succ n ih => exact hy _ ih
  have hAv : ∀ n, Adm L 0 (v n) := fun n => by
    obtain ⟨l, -, hl⟩ := hgood n 0
    exact (hwA l).suffix hl
  obtain ⟨ω, hω⟩ := hD L h (fun n => y (v n)) v rfl hv hAv
  -- every single value is an output on the path
  have hon : ∀ x ∈ singles b H, ∃ n, x ∈ outs (sys₃ e) L 0 (v n) := by
    intro x hx
    have hx1 : 1 ≤ x := hpos hx
    have hcode : StrictMono fun n => code 0 (v n) :=
      strictMono_nat_of_lt_succ fun n => code_lt 0 _ _
    have hL := (hcode.le_apply (x := x.toNat)).trans (h.le_self _)
    refine ⟨x.toNat, ?_⟩
    obtain ⟨l, hl, hs⟩ := hgood x.toNat (max x.toNat (16 * L (code 0 (v x.toNat))))
    obtain ⟨t, ht, htd⟩ := h.trunc hs (hwA l) (hzw l x hx (by
      have := (le_max_left _ _).trans hl; omega))
    have h4 : (16 * (L (code 0 (v x.toNat)) : ℤ)) ∣ z l := by
      refine dvd_trans ?_ (hzd l)
      exact_mod_cast Nat.dvd_factorial (Nat.mul_pos (by norm_num) (h.pos 0 _))
        ((le_max_right _ _).trans hl)
    have h5 := dvd_sub htd h4
    have b1 := h.outs_bounds ht
    have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
    obtain rfl : x = t := by omega
    exact ht
  have hmono : Monotone fun n => outs (sys₃ e) L 0 (v n) := monotone_nat_of_le_succ fun n x hx =>
    mem_outs_cons.2 (Or.inl hx)
  obtain ⟨x, hx, x', hx', F, hF, hd⟩ := exists_singles_sub (b := b) h1
    (fun t => ((4 ^ code₂ ω t : ℕ) : ℤ)) fun t => by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨n, hn⟩ := hon x hx
  obtain ⟨n', hn'⟩ := hon x' hx'
  rw [← Nat.cast_sum] at hd
  have hdpos : 0 < ∑ t ∈ F, 4 ^ code₂ ω t := Finset.sum_pos (fun t _ => by positivity) hF
  exact hω (max n n') x (hmono (le_max_left _ _) hn) x' (hmono (le_max_right _ _) hn') (by omega)
    ⟨F, hF, by omega⟩

end CentralSetsHierarchy
