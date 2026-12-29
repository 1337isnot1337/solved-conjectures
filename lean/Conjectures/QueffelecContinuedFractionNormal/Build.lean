import Conjectures.QueffelecContinuedFractionNormal.Chain
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Prime.Pow

/-!
# Continuum many chains and the main theorem

Every stage offers two values of the parameter `v` with the same `d`, `r`, `s`. A sequence of
choices gives a chain, and different sequences give different numbers.
-/

namespace QueffelecContinuedFractionNormal

open Finset Cardinal

/-- The pairs `r, s` of display (11). -/
theorem exists_odd_pair {θ : ℝ} (h1 : 2 ≤ θ) (h2 : θ ≤ 5 / 2) (j : ℕ) :
    ∃ r s : ℕ, Odd r ∧ Odd s ∧ Nat.Coprime r s ∧ r < s ∧
      |2 + ((s : ℝ) - r) / (2 * s - r) - θ| < 1 / (j + 1) := by
  set t := θ - 2 with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 / 2 := by linarith
  set k := 10 * (j + 1)
  set Q := 3 ^ k with hQ
  have hQk : 10 * (j + 1) < Q := Nat.lt_pow_self (by norm_num)
  have hQ' : (10 * (j + 1) : ℝ) < Q := by exact_mod_cast hQk
  have hQ0 : (0 : ℝ) < Q := by positivity
  set u := ⌊t * Q / 6⌋₊ with hu
  have hu1 : (u : ℝ) ≤ t * Q / 6 := Nat.floor_le (by positivity)
  have hu2 : t * Q / 6 < u + 1 := Nat.lt_floor_add_one _
  obtain ⟨P, hP2, hP3, hPlo, hPhi, hPQ⟩ : ∃ P : ℕ, P % 2 = 0 ∧ P % 3 ≠ 0 ∧ t * Q - 8 ≤ P ∧
      (P : ℝ) ≤ t * Q + 2 ∧ 2 * P < Q := by
    rcases Nat.eq_zero_or_pos u with h | h
    · refine ⟨2, rfl, by norm_num, ?_, ?_, by omega⟩
      · rw [h] at hu2; push_cast at hu2 ⊢; linarith
      · push_cast; have : 0 ≤ t * Q := by positivity
        linarith
    · have e : ((6 * u - 2 : ℕ) : ℝ) = 6 * u - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h3 : (6 * u - 2 : ℕ) < (Q : ℝ) / 2 := by
        rw [e]
        have : t * Q ≤ 1 / 2 * Q := by gcongr
        linarith
      refine ⟨6 * u - 2, by omega, by omega, by rw [e]; linarith, by rw [e]; linarith, ?_⟩
      have h4 : (2 * (6 * u - 2 : ℕ) : ℝ) < Q := by linarith
      exact_mod_cast h4
  have hP0 : 0 < P := by omega
  have hQodd : Odd Q := Odd.pow (by decide)
  have hQ2 := Nat.odd_iff.1 hQodd
  have hco : Nat.Coprime P Q := by
    refine Nat.Coprime.symm (Nat.Coprime.pow_left _ ?_)
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h => hP3 (Nat.mod_eq_zero_of_dvd h)
  refine ⟨Q - 2 * P, Q - P, Nat.odd_iff.2 (by omega), Nat.odd_iff.2 (by omega), ?_, by omega, ?_⟩
  · have e1 : Q - P = (Q - 2 * P) + P := by omega
    rw [e1, Nat.coprime_self_add_right]
    have e2 : Q = P + P + (Q - 2 * P) := by omega
    refine Nat.Coprime.symm ?_
    rw [e2] at hco
    rwa [add_assoc, Nat.coprime_self_add_right, Nat.coprime_self_add_right] at hco
  · have e1 : ((Q - 2 * P : ℕ) : ℝ) = Q - 2 * P := by
      rw [Nat.cast_sub hPQ.le]; push_cast; ring
    have e2 : ((Q - P : ℕ) : ℝ) = Q - P := Nat.cast_sub (by omega)
    rw [e1, e2]
    have e3 : 2 + ((Q : ℝ) - P - (Q - 2 * P)) / (2 * (Q - P) - (Q - 2 * P)) - θ =
        (P - t * Q) / Q := by
      have : 2 * ((Q : ℝ) - P) - (Q - 2 * P) = Q := by ring
      rw [this, ht]; field_simp; ring
    rw [e3, abs_div, abs_of_pos hQ0, div_lt_div_iff₀ hQ0 (by positivity)]
    have h3 : |(P : ℝ) - t * Q| ≤ 8 := abs_le.2 ⟨by linarith, by linarith⟩
    have : |(P : ℝ) - t * Q| * (j + 1) ≤ 8 * (j + 1) := by gcongr
    linarith

/-- The possible stages: an even positive word whose denominator is a power of `b`. -/
def St (b : ℕ) : Type :=
  {p : List ℕ × ℕ // Pos p.1 ∧ p.1.length % 2 = 0 ∧ den p.1 = b ^ p.2 ∧ 0 < p.2}

/-- One step of a chain. -/
structure StepOk (b : ℕ) (K I : ℕ → ℕ) (θ : ℝ) (j : ℕ) (p p' : St b) (d r s v : ℕ) : Prop where
  hr : Odd r
  hs : Odd s
  hrs : r < s
  ratio : |2 + ((s : ℝ) - r) / (2 * s - r) - θ| < 1 / (j + 1)
  hd : need K I j p.1.1 p.1.2 ≤ d
  hv : need K I j p.1.1 p.1.2 ≤ v
  next : p'.1.2 = 2 * p.1.2 + 2 * (r * s) * d * v
  hnum : num p'.1.1 = num p.1.1 * b ^ (p.1.2 + 2 * (r * s) * d * v) +
    (b ^ (d * r) + 1) * (b ^ (d * s) + 1)
  word : ∃ B, p'.1.1 = p.1.1 ++ B ∧ Ctl (tests j) (1 / (j + 1)) (K j) B ∧
    need K I j p.1.1 p.1.2 ≤ B.length

theorem exists_K : ∃ K : ℕ → ℕ, ∀ (b : ℕ), 2 ≤ b → ∀ (I : ℕ → ℕ) (θ : ℝ), 2 ≤ θ → θ ≤ 5 / 2 →
    ∀ (j : ℕ) (p : St b), ∃ (d r s : ℕ) (v : Bool → ℕ) (p' : Bool → St b),
      v true ≠ v false ∧ ∀ c, StepOk b K I θ j p (p' c) d r s (v c) := by
  choose K hK using fun j : ℕ =>
    exists_step (tests j) (tests_ok j) (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
  refine ⟨K, fun b hb I θ h1 h2 j p => ?_⟩
  obtain ⟨⟨U, m⟩, hU, hU2, hUd, hm⟩ := p
  obtain ⟨r, s, hr, hs, hrs, hlt, hθ⟩ := exists_odd_pair h1 h2 j
  obtain ⟨d, v1, v2, hd, hne, H⟩ :=
    hK j b U m r s (need K I j U m) hb hU hU2 hUd hm hr hs hrs hlt
  have H' : ∀ c : Bool, _ := fun c =>
    H (if c then v1 else v2) (by cases c <;> simp)
  choose hv B hBl hBp hB2 hBc hBd hBn using H'
  refine ⟨d, r, s, fun c => if c then v1 else v2,
    fun c => ⟨(U ++ B c, 2 * m + 2 * (r * s) * d * (if c then v1 else v2)), hU.append (hBp c), ?_,
      hBd c, by replace hm : 0 < m := hm
                show 0 < 2 * m + _
                omega⟩, by simpa using hne, fun c => ?_⟩
  · have := hB2 c
    replace hU2 : U.length % 2 = 0 := hU2
    show (U ++ B c).length % 2 = 0
    rw [List.length_append]; omega
  · exact ⟨hr, hs, hlt, hθ, hd, hv c, rfl, hBn c, B c, rfl, hBc c, hBl c⟩

/-- The numbers with all properties of the theorem. -/
def Solutions (b : ℕ) (A : ℕ → ℕ) (θ : ℝ) : Set ℝ :=
  {x | 0 < x ∧ x < 1 ∧ Liouville x ∧ NormalCF x ∧ (∀ i, digit b x i ≤ 1) ∧
    (∀ L, ∃ N, ∀ i j, N ≤ i → i < j → digit b x i = 1 → digit b x j = 1 → L ≤ j - i) ∧
    (∃ N, ∀ m, N ≤ m → ((range m).filter fun i => digit b x i = 1).card ≤ A m) ∧
    ∀ y : ℝ, (∃ s : ℕ → ℕ, StrictMono s ∧
      Filter.Tendsto (fun i => (complexity b x (s i) : ℝ) / s i) Filter.atTop (nhds y)) ↔
        1 ≤ y ∧ y ≤ θ}

theorem Chain.mem_solutions {b : ℕ} {K I A : ℕ → ℕ} {θ : ℝ} {W : ℕ → List ℕ} {m d r s v : ℕ → ℕ}
    (C : Chain b K I θ W m d r s v) (hA : Monotone A) (hI : ∀ j, 4 * j + 5 ≤ A (I j)) :
    xval C.hb m d r s ∈ Solutions b A θ := by
  have hx := (C.mem_cyl 0).1
  have e : digit b (xval C.hb m d r s) = dig m d r s := funext C.digit_eq
  refine ⟨hx.1, hx.2.1, C.liouville, C.normal, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact dig_le m d r s
  · intro L
    refine ⟨m L, fun i j h1 h2 h3 h4 => ?_⟩
    rw [e] at h3 h4
    have := C.gap h1 h2 h3 h4
    have := C.facts L
    omega
  · refine ⟨fpos m d r s 0, fun n hn => ?_⟩
    rw [e]
    obtain ⟨j, -, h2, h3⟩ := exists_stage (L := fpos m d r s) (fun n => ⟨n, le_rfl, by
      have := C.facts n; omega⟩) hn
    have h4 : I j ≤ n := by have := C.facts j; omega
    refine le_trans ?_ ((C.card_ones j).trans ((hI j).trans (hA h4)))
    exact card_le_card (filter_subset_filter _ (range_subset_range.2 h3.le))
  · have := C.stages.limits
    simp only [complexity_eq, e]
    exact this

/-- Two chains with a common stage and different values of `v` give different numbers. -/
theorem Chain.xval_ne {b : ℕ} {K I : ℕ → ℕ} {θ : ℝ} {W W' : ℕ → List ℕ}
    {m d r s v m' d' r' s' v' : ℕ → ℕ}
    (C : Chain b K I θ W m d r s v) (C' : Chain b K I θ W' m' d' r' s' v') {j : ℕ}
    (hm : m j = m' j) (hd : d j = d' j) (hr : r j = r' j) (hs : s j = s' j) (hv : v j ≠ v' j) :
    xval C.hb m d r s ≠ xval C'.hb m' d' r' s' := by
  intro h
  have hdig : dig m d r s = dig m' d' r' s' := by
    funext i; rw [← C.digit_eq, ← C'.digit_eq, h]
  have F := C.facts j
  have F' := C'.facts j
  have hne : m (j + 1) ≠ m' (j + 1) := by
    rw [C.next, C'.next, hm, hd, hr, hs]
    intro h1
    have h2 := Nat.add_left_cancel h1
    have h3 := (C'.hr j).pos
    have h4 := (C'.hs j).pos
    refine hv (Nat.eq_of_mul_eq_mul_left ?_ h2)
    have : 0 < d' j := by omega
    positivity
  have hf : fpos m d r s j ≠ fpos m' d' r' s' j := by
    rw [hd, hr, hs] at F; omega
  rcases lt_or_gt_of_ne hf with h1 | h1
  · have h2 := Chain.dig_f m d r s j
    have h3 := C'.facts (j + 1)
    rw [hdig, C'.ones (j := j) (by omega) (by omega), grp] at h2
    omega
  · have h2 := Chain.dig_f m' d' r' s' j
    have h3 := C.facts (j + 1)
    rw [← hdig, C.ones (j := j) (by omega) (by omega), grp] at h2
    omega

/-- Continuum many different numbers come from chains. -/
theorem exists_chains {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (h1 : 2 ≤ θ) (h2 : θ ≤ 5 / 2) (I : ℕ → ℕ) :
    ∃ (K : ℕ → ℕ) (F : (ℕ → Bool) → ℝ), Function.Injective F ∧ ∀ c, ∃ W m d r s v,
      ∃ C : Chain b K I θ W m d r s v, F c = xval C.hb m d r s := by
  classical
  obtain ⟨K, hK⟩ := exists_K
  choose d r s v next hne hok using hK b hb I θ h1 h2
  let p0 : St b := ⟨([b - 1, 1], 1), by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega, by simp, by simp; omega, one_pos⟩
  let st : (ℕ → Bool) → ℕ → St b := fun c n =>
    Nat.rec p0 (fun j p => next j p (c j)) n
  have hst : ∀ c j, st c (j + 1) = next j (st c j) (c j) := fun _ _ => rfl
  have hC : ∀ c, Chain b K I θ (fun j => (st c j).1.1) (fun j => (st c j).1.2)
      (fun j => d j (st c j)) (fun j => r j (st c j)) (fun j => s j (st c j))
      (fun j => v j (st c j) (c j)) := by
    intro c
    have h := fun j => hok j (st c j) (c j)
    refine ⟨hb, rfl, (by simp : num [b - 1, 1] = 1), fun j => (st c j).2.1, fun j => (st c j).2.2.1,
      fun j => (st c j).2.2.2.1, fun j => (h j).hr, fun j => (h j).hs, fun j => (h j).hrs,
      fun j => (h j).ratio, fun j => (h j).hd, fun j => (h j).hv, fun j => (h j).next,
      fun j => (h j).hnum, fun j => (h j).word⟩
  refine ⟨K, fun c => xval (hC c).hb _ _ _ _, ?_, fun c => ⟨_, _, _, _, _, _, hC c, rfl⟩⟩
  intro c c' h
  by_contra hcc
  have hex : ∃ j, c j ≠ c' j := by
    by_contra h3; push Not at h3; exact hcc (funext h3)
  have hj := Nat.find_spec hex
  set j := Nat.find hex with hjd
  have hs : ∀ i ≤ j, st c i = st c' i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h4 : c i = c' i := by
        by_contra h5; exact Nat.find_min hex (by omega : i < _) h5
      rw [hst, hst, ih (by omega), h4]
  have hsj := hs j le_rfl
  refine (hC c).xval_ne (hC c') (j := j) ?_ ?_ ?_ ?_ ?_ h
  · show (st c j).1.2 = _; rw [hsj]
  · show d j (st c j) = _; rw [hsj]
  · show r j (st c j) = _; rw [hsj]
  · show s j (st c j) = _; rw [hsj]
  · show v j (st c j) (c j) ≠ v j (st c' j) (c' j)
    rw [hsj]
    have := hne j (st c' j)
    cases hc : c j <;> cases hc' : c' j <;> simp_all [Ne.symm]

theorem mk_eq_of_injective {S : Set ℝ} {F : (ℕ → Bool) → ℝ} (hF : Function.Injective F)
    (h : ∀ c, F c ∈ S) : #S = 𝔠 := by
  refine le_antisymm ((mk_set_le _).trans Cardinal.mk_real.le) ?_
  calc 𝔠 = #(ℕ → Bool) := by simp
    _ ≤ _ := mk_le_of_injective (f := fun c => (⟨F c, h c⟩ : S)) fun _ _ h => hF
      (congrArg Subtype.val h)

/-- Queffélec's question. For every base, every `θ` in `[2, 5/2]` and every monotone unbounded `A`
there are continuum many Liouville numbers in `(0, 1)` with normal continued fraction, digits `0`
and `1` in base `b`, gaps between the ones tending to infinity, eventually at most `A M` ones before
position `M`, and `[1, θ]` as the set of subsequential limits of `p(n) / n`. -/
theorem mk_solutions {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (h1 : 2 ≤ θ) (h2 : θ ≤ 5 / 2) {A : ℕ → ℕ}
    (hA : Monotone A) (hA' : ∀ K, ∃ i, K ≤ A i) : #(Solutions b A θ) = 𝔠 := by
  choose I hI using fun j : ℕ => hA' (4 * j + 5)
  obtain ⟨K, F, hF, hC⟩ := exists_chains hb h1 h2 I
  refine mk_eq_of_injective hF fun c => ?_
  obtain ⟨W, m, d, r, s, v, C, hc⟩ := hC c
  rw [hc]
  exact C.mem_solutions hA hI

end QueffelecContinuedFractionNormal
