import Conjectures.EGHShelahGraphAvoidance
import Mathlib.Data.Set.Countable

/-!
# Coherent finite-to-one functions on `ω₁`

`ω₁` is modelled by the well-order `Omega1`. The file proves the set-theoretic ingredients:

* `exists_coherent`: finite-to-one functions `e α : α → ω`, `α < ω₁`, any two of which differ at
  only finitely many places below both indices;
* `exists_closure_point`: limit points of `ω₁` closed under a given function;
* `not_agree_unbounded`: such functions cannot extend each other along an unbounded set.
-/

open Set EGHShelahGraphAvoidance

namespace OmegaBoundedSuitableSets

/-- A sequence of functions `e α`, `α < ω₁`, is coherent and finite-to-one if every `e α` takes
every value only finitely many times below `α`, and `e α` and `e β` differ only at finitely many
places below `α` whenever `α < β`. Only the values `e α ξ` with `ξ < α` matter. -/
structure IsCoherent (e : Omega1 → Omega1 → ℕ) : Prop where
  finite_fiber : ∀ α n, {ξ | ξ < α ∧ e α ξ = n}.Finite
  finite_ne : ∀ α β, α < β → {ξ | ξ < α ∧ e α ξ ≠ e β ξ}.Finite

/-- There is a coherent sequence of finite-to-one functions `e α : α → ω`, `α < ω₁`. -/
theorem exists_coherent : ∃ e : Omega1 → Omega1 → ℕ, IsCoherent e := by
  classical
  -- `c α` enumerates the ordinals below `α`, and `c α (k α ξ)` is the first one that is `≥ ξ`.
  have hc (α : Omega1) : ∃ c : ℕ → Omega1, (Iio α).Nonempty → Iio α = range c := by
    by_cases h : (Iio α).Nonempty
    · obtain ⟨c, hc⟩ := (countable_Iio α).exists_eq_range h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => α, fun h' => absurd h' h⟩
  choose c hc using hc
  have hcα {α ξ : Omega1} (h : ξ < α) (i : ℕ) : c α i < α := by
    have : c α i ∈ Iio α := by
      rw [hc α ⟨ξ, h⟩]
      exact mem_range_self i
    exact this
  let k : Omega1 → Omega1 → ℕ := fun α ξ => sInf {n | ξ ≤ c α n}
  have hk {α ξ : Omega1} (h : ξ < α) : ξ ≤ c α (k α ξ) := by
    refine Nat.sInf_mem (s := {n | ξ ≤ c α n}) ?_
    have hm : ξ ∈ Iio α := h
    rw [hc α ⟨ξ, h⟩] at hm
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, hn.ge⟩
  let R (α : Omega1) (r : ∀ β, β < α → Omega1 → ℕ) (ξ : Omega1) : ℕ :=
    if h : ξ < α then max (k α ξ) (r (c α (k α ξ)) (hcα h _) ξ) else 0
  let e : Omega1 → Omega1 → ℕ := (wellFounded_lt (α := Omega1)).fix R
  have he α : e α = R α fun β _ => e β := WellFounded.fix_eq _ _ _
  have he1 {α ξ : Omega1} (h : ξ < α) : e α ξ = max (k α ξ) (e (c α (k α ξ)) ξ) := by
    rw [he]
    exact dite_eq_left h
  have hfin α : ∀ n, {ξ | ξ < α ∧ e α ξ ≤ n}.Finite := by
    induction α using (wellFounded_lt (α := Omega1)).induction with
    | _ α ih =>
      intro n
      by_cases hα : ∃ ξ, ξ < α
      · obtain ⟨ξ₀, hξ₀⟩ := hα
        refine ((finite_Iic n).biUnion fun i _ =>
          (ih (c α i) (hcα hξ₀ i) n).insert (c α i)).subset ?_
        rintro ξ ⟨hξ, hn⟩
        rw [he1 hξ] at hn
        refine mem_biUnion (show k α ξ ∈ Iic n from (le_max_left _ _).trans hn) ?_
        rcases (hk hξ).eq_or_lt with h | h
        · exact .inl h
        · exact .inr ⟨h, (le_max_right _ _).trans hn⟩
      · exact finite_empty.subset fun ξ hξ => hα ⟨ξ, hξ.1⟩
  refine ⟨e, fun α n => (hfin α n).subset fun ξ hξ => ⟨hξ.1, hξ.2.le⟩, fun β α => ?_⟩
  induction α using (wellFounded_lt (α := Omega1)).induction generalizing β with
  | _ α ih =>
    intro hβ
    have ih' (γ : Omega1) (hγ : γ < α) : {ξ | ξ < β ∧ ξ < γ ∧ e γ ξ ≠ e β ξ}.Finite := by
      rcases lt_trichotomy β γ with h | h | h
      · exact (ih γ hγ β h).subset fun ξ hξ => ⟨hξ.1, hξ.2.2.symm⟩
      · exact finite_empty.subset fun ξ hξ => hξ.2.2 (h ▸ rfl)
      · exact (ih β hβ γ h).subset fun ξ hξ => ⟨hξ.2.1, hξ.2.2⟩
    refine ((finite_Iic (k α β)).biUnion fun i _ => ((ih' (c α i) (hcα hβ i)).union
      (hfin (c α i) (k α β))).insert (c α i)).subset ?_
    rintro ξ ⟨hξ, hne⟩
    have hle : k α ξ ≤ k α β := Nat.sInf_le (hξ.le.trans (hk hβ))
    refine mem_biUnion (show k α ξ ∈ Iic (k α β) from hle) ?_
    rcases (hk (hξ.trans hβ)).eq_or_lt with h | h
    · exact .inl h
    · refine .inr ?_
      by_cases hs : e (c α (k α ξ)) ξ ≤ k α β
      · exact .inr ⟨h, hs⟩
      · refine .inl ⟨hξ, h, ?_⟩
        rw [he1 (hξ.trans hβ), max_eq_right (by omega)] at hne
        exact hne.symm

/-- The nonzero limit ordinals below `ω₁`. -/
def Limits : Set Omega1 := {α | Order.IsSuccLimit α}

theorem exists_lt_of_mem_limits {α : Omega1} (h : α ∈ Limits) : ∃ β, β < α := by
  obtain ⟨β, -, h⟩ := by simpa [IsMin] using h.1
  exact ⟨β, h⟩

theorem exists_between_of_mem_limits {α β : Omega1} (h : α ∈ Limits) (hβ : β < α) :
    ∃ γ, β < γ ∧ γ < α := by
  by_contra! hc
  exact h.2 β ⟨hβ, fun γ h1 h2 => (hc γ h1).not_gt h2⟩

instance : NoMaxOrder Omega1 :=
  ⟨fun a => by
    obtain ⟨b, hb⟩ := exists_upper {a} (countable_singleton a)
    exact ⟨b, hb a rfl⟩⟩

instance : Uncountable Omega1 := by
  rw [← Cardinal.aleph0_lt_mk_iff, mk_omega1]
  exact Cardinal.aleph0_lt_aleph_one

/-- Above every `x` there is a limit point that is closed under the function `h`. -/
theorem exists_closure_point (h : Omega1 → Omega1) (x : Omega1) :
    ∃ α ∈ Limits, x < α ∧ ∀ β < α, h β < α := by
  have hstep (y : Omega1) : ∃ z, y < z ∧ ∀ β ≤ y, h β < z := by
    obtain ⟨z, hz⟩ := exists_upper (insert y (h '' Iic y))
      (((countable_Iic y).image h).insert y)
    exact ⟨z, hz y (mem_insert _ _), fun β hβ => hz _ (mem_insert_of_mem _ ⟨β, hβ, rfl⟩)⟩
  choose H hH hH' using hstep
  let s : ℕ → Omega1 := fun n => H^[n] x
  have hs n : s (n + 1) = H (s n) := Function.iterate_succ_apply' H n x
  have hne : {b | ∀ n, s n < b}.Nonempty := by
    obtain ⟨b, hb⟩ := exists_upper (range s) (countable_range s)
    exact ⟨b, fun n => hb _ ⟨n, rfl⟩⟩
  obtain ⟨α, hα, hmin⟩ := (wellFounded_lt (α := Omega1)).has_min _ hne
  have hex {β : Omega1} (hβ : β < α) : ∃ n, β ≤ s n := by
    by_contra! hc
    exact hmin β hc hβ
  refine ⟨α, ⟨fun hm => (hα 0).not_ge (hm (hα 0).le), fun β hβ => ?_⟩, hα 0, fun β hβ => ?_⟩
  · obtain ⟨n, hn⟩ := hex hβ.1
    exact hβ.2 (hn.trans_lt ((hH _).trans_eq (hs n).symm)) (hα (n + 1))
  · obtain ⟨n, hn⟩ := hex hβ
    exact (hH' _ β hn).trans ((hs n).symm.trans_lt (hα (n + 1)))

theorem exists_limit_gt (x : Omega1) : ∃ α ∈ Limits, x < α := by
  obtain ⟨α, h1, h2, -⟩ := exists_closure_point id x
  exact ⟨α, h1, h2⟩

/-- Finite-to-one functions `e α` cannot extend each other for all `α` in an unbounded set. -/
theorem not_agree_unbounded {e : Omega1 → Omega1 → ℕ} (he : IsCoherent e) {E : Set Omega1}
    (hE : ∀ x, ∃ α ∈ E, x < α) (h : ∀ α ∈ E, ∀ β ∈ E, α < β → ∀ ξ < α, e β ξ = e α ξ) :
    False := by
  choose a haE ha using hE
  have hag {α ξ : Omega1} (hα : α ∈ E) (hξ : ξ < α) : e (a ξ) ξ = e α ξ := by
    rcases lt_trichotomy (a ξ) α with h1 | h1 | h1
    · exact (h _ (haE ξ) _ hα h1 ξ (ha ξ)).symm
    · rw [h1]
    · exact h _ hα _ (haE ξ) h1 ξ hξ
  obtain ⟨n, hn⟩ : ∃ n, ¬ {ξ | e (a ξ) ξ = n}.Countable := by
    by_contra! hc
    refine not_countable_univ (α := Omega1) ((countable_iUnion hc).mono fun ξ _ => ?_)
    exact mem_iUnion.2 ⟨_, rfl⟩
  have hinf : {ξ | e (a ξ) ξ = n}.Infinite := fun hf => hn hf.countable
  obtain ⟨t, ht, htc, hti⟩ := hinf.exists_subset_countable_infinite
  obtain ⟨b, hb⟩ := exists_upper t htc
  refine hti ((he.finite_fiber (a b) n).subset fun ξ hξ => ?_)
  have h1 := (hb ξ hξ).trans (ha b)
  exact ⟨h1, (hag (haE b) h1).symm.trans (ht hξ)⟩

end OmegaBoundedSuitableSets
