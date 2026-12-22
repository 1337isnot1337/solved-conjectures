import Conjectures.CliqueFreePackingFlagLocality
import Conjectures.CliqueFreePackingJointTests

/-!
# Simultaneous tests from bounded adjustment radius

A proposal and an individual drop flag are located on their own
board. Each shared adjustment flag has a center. Reading only flags
within R+2 steps gives dependence degree at most Δ^(2*(R+2)), where
Δ bounds the sizes of the closed board neighborhoods.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {B : Type} [DecidableEq B] {C : B → Finset B} {i j t : B} {m n Δ : ℕ}

def reach (C : B → Finset B) : ℕ → B → Finset B
  | 0, t => {t}
  | n+1, t => (C t).biUnion (reach C n)

theorem reach_next : i ∈ reach C (n+1) t ↔ ∃ j ∈ C t, i ∈ reach C n j := by
  rw [reach,mem_biUnion]

theorem reach_self (self : ∀ t, t ∈ C t) (n : ℕ) (t : B) : t ∈ reach C n t := by
  induction n with
  | zero => exact mem_singleton_self t
  | succ n ih => exact reach_next.mpr ⟨t,self t,ih⟩

theorem reach_join (h : i ∈ reach C m t) (h' : j ∈ reach C n i) : j ∈ reach C (m+n) t := by
  induction m generalizing t with
  | zero =>
    simp only [reach,mem_singleton] at h
    rw [zero_add,← h]
    exact h'
  | succ m ih =>
    obtain ⟨s,hs,e⟩ := reach_next.mp h
    rw [Nat.succ_add]
    exact reach_next.mpr ⟨s,hs,ih e⟩

theorem reach_reverse (sym : ∀ t i, i ∈ C t → t ∈ C i)
    (h : i ∈ reach C n t) : t ∈ reach C n i := by
  induction n generalizing t with
  | zero =>
    simp only [reach,mem_singleton] at h ⊢
    exact h.symm
  | succ n ih =>
    obtain ⟨s,hs,e⟩ := reach_next.mp h
    have h₁ : t ∈ reach C 1 s := reach_next.mpr ⟨t,sym _ _ hs,mem_singleton_self t⟩
    exact reach_join (ih e) h₁

theorem reach_card (cap : ∀ t, (C t).card ≤ Δ) (n : ℕ) (t : B) :
    (reach C n t).card ≤ Δ^n := by
  induction n generalizing t with
  | zero => simp only [reach,card_singleton,pow_zero,le_refl]
  | succ n ih =>
    rw [reach]
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => ih i).trans ?_)
    rw [sum_const,smul_eq_mul,pow_succ']
    exact Nat.mul_le_mul_right _ (cap _)

variable {A V : Type} [Fintype B] [Fintype A] [Fintype V] {k : ℕ}
    [DecidableEq A] [DecidableEq V] {G : SimpleGraph V} {D : B → Board k V}
    {x q b : Cell B k V → ℝ} {J : Cell B k V → Finset A}
    {d : Adjustment (Cell B k V) A} {center : A → B} {R : ℕ}
    {θ τ p Λ μ U L P H F K r u α E a e β : ℝ}

def location (center : A → B) : (A ⊕ Cell B k V) ⊕ Cell B k V → B
  | .inl (.inl a) => center a
  | .inl (.inr i) => i.1
  | .inr i => i.1

def nearbyFlags (G : SimpleGraph V) (D : B → Board k V) (center : A → B) (R : ℕ) (t : B) :
    Finset ((A ⊕ Cell B k V) ⊕ Cell B k V) :=
  univ.filter fun a => location center a ∈ reach (closed G D) (R+2) t

omit [DecidableEq A] [DecidableEq V] in
theorem flags_disjoint {s : B}
    (far : s ∉ reach (closed G D) (R+2+(R+2)) t) :
    Disjoint (nearbyFlags G D center R t) (nearbyFlags G D center R s) := by
  refine disjoint_left.mpr fun _ ht hs => far ?_
  exact reach_join (mem_filter.mp ht).2
    (reach_reverse (fun _ _ => closed_sym) (mem_filter.mp hs).2)

def Located (G : SimpleGraph V) (D : B → Board k V) (center : A → B) (R : ℕ)
    (J : Cell B k V → Finset A) :=
  ∀ i ∈ support D i.1, ∀ a ∈ J i, center a ∈ reach (closed G D) R i.1

theorem Located.reads (loc : Located G D center R J)
    {σ σ' : FlagSample A B k V} (agree : ∀ a ∈ nearbyFlags G D center R t, σ a = σ' a)
    (ok : boardGood G D t x q d J b K θ τ p Λ r u E σ) :
    boardGood G D t x q d J b K θ τ p Λ r u E σ' := by
  apply ok.locality
  · intro s hs i hi
    refine agree _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    exact reach_next.mpr ⟨s,hs,reach_next.mpr ⟨i.1,hi,reach_self (closed_self G D) R _⟩⟩
  intro i hi hn
  apply Adjustment.realized_local
  intro v hv
  refine agree _ (mem_filter.mpr ⟨mem_univ _,reach_next.mpr ⟨i.1,hn,?_⟩⟩)
  cases v with
  | inl a =>
    exact reach_next.mpr ⟨i.1,closed_self _ _ _,loc i hi a (inl_mem_disjSum.mp hv)⟩
  | inr j =>
    have he := mem_singleton.mp (inr_mem_disjSum.mp hv)
    subst j
    exact reach_self (closed_self G D) (R+1) _

theorem localized_tests (h : ∀ t, BoardBounds G D t x q d J b θ τ p Λ μ U L P F)
    (row_mass : ∀ t, ∀ i ∈ (D t).rows, ∑ j ∈ resource (support D t) row i, q j = θ)
    (s : ∀ t, TestBounds (D t).rows.card k K θ τ p Λ μ U L P H r u α E a e β)
    (loc : Located G D center R J) (cap : ∀ t, (closed G D t).card ≤ Δ)
    (rare : ∀ t, 4*(((Δ^(R+2+(R+2)) : ℕ):ℝ)+1)*
      boardError (D t).rows.card θ τ p Λ μ U L P H r u α E a e β ≤ 1) :
    ∃ σ, ∀ t, boardGood G D t x q d J b K θ τ p Λ r u E σ :=
  simultaneous_tests h row_mass s (nearbyFlags G D center R)
    (reach (closed G D) (R+2+(R+2))) _ (reach_card cap _)
    (fun _ _ far => flags_disjoint far) (fun _ _ _ => loc.reads) rare

end
end CliqueFreePacking.Drift
