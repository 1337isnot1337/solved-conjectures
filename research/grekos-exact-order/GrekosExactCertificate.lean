import GrekosExactTailIff
import Conjectures.GrekosGrowthBlock

/-!
# A finite certificate equivalent to one gap extension

A witness stage already has a periodic tail. Move its cutoff far enough
into that tail. Representatives in a single period give all modular sums.
To cover a short interval above the new cutoff using only terms below it,
distribute the required multiple of the period between two slots.
-/

open scoped Pointwise
open Finset GrekosOrderGrowth GrekosOrderGrowth.Block

namespace GrekosExact

variable {h q R T Z L n b : ℕ} {s : Stage h} {P : Set ℕ} {F : Finset ℕ}

/-- A certificate using the necessary and sufficient protection test. -/
structure ExactCertificate {h : ℕ} (s : Stage h) (b : ℕ) extends TailData s b where
  test : ∀ c ∈ s.C, TailTest h q T c F Q

private theorem one_period (op : Ordinary P (h+1) q) (R n : ℕ) :
    ∃ m ∈ h • {x | R < x ∧ x ≤ R+q ∧ x ∈ P}, m ≤ h*(R+q) ∧ m ≡ n [MOD q] := by
  obtain ⟨x, hx, sum⟩ := op.full n
  choose y above bound same using high_rep op.pos R
  let v (i : Fin h) := y (x i)
  refine ⟨∑ i, v i, rep_iff_mem.mp ⟨v, ?_, rfl⟩, ?_, ?_⟩
  · intro i
    exact ⟨above _, bound _, (op.periodic _ _ (same _)).mpr (hx i)⟩
  · simpa using sum_le_sum (s := univ) (fun i => fun _ => bound (x i))
  · exact (sum_congruent (fun i => same (x i))).trans sum

/-- Lift two slots so that every summand stays below T. -/
theorem cover_strip {S : Set ℕ} (hh : 2 ≤ h)
    (small : ∃ m ∈ h • S, m ≤ Z ∧ m ≡ n [MOD q])
    (sub : S ⊆ F) (lift : ∀ x ∈ S, ∀ k : ℕ, q ∣ k → x+k < T → x+k ∈ F)
    (multiple : q ∣ L) (wide : Z ≤ L) (fit : Z+L < T) (lo : T ≤ n) (hi : n < T+Z) :
    n ∈ h • F := by
  obtain ⟨m, mem, le, eq⟩ := small
  have cut : m+L ≤ n := by omega
  have rest : q ∣ n-(m+L) := by
    apply (Nat.modEq_iff_dvd' cut).mp
    simpa using eq.add (Nat.modEq_zero_iff_dvd.mpr multiple)
  rw [← Nat.sub_add_cancel hh, succ_nsmul, succ_nsmul, Set.mem_add] at mem
  obtain ⟨s, hs, b, hb, rfl⟩ := mem
  obtain ⟨u, hu, a, ha, rfl⟩ := Set.mem_add.mp hs
  rw [Tail.sum_mem, ← Nat.sub_add_cancel hh, succ_nsmul, succ_nsmul]
  have first : a+L < T := by omega
  have second : b + (n-(u+a+b+L)) < T := by omega
  exact Set.mem_add.mpr ⟨u+(a+L),
    Set.add_mem_add (Set.nsmul_subset_nsmul_left sub hu) (lift _ ha _ multiple first),
    _, lift _ hb _ rest second, by omega⟩

/-- Extract the finite data from a witness stage, with the certificate
threshold strictly beyond the original omission. -/
theorem exact_certificate_of_stage (hh : 3 ≤ h) {t : Stage h}
    (same : s.Agrees t) (marks : t.C = s.C) (fresh : s.R < n) (early : n ≤ t.R)
    (gap : n ∉ (2*h-2) • (t.A \ {b})) : Nonempty (ExactCertificate s b) := by
  classical
  obtain ⟨q, P, op, tail⟩ := t.tail
  let S := {x | t.R < x ∧ x ≤ t.R+q ∧ x ∈ P}
  let Z := h*(t.R+q)
  let L := Z*q
  let T := t.R+q+Z+L+1
  let F := (range T).filter (· ∈ t.A)
  let Q := (range q).filter (· ∈ P)
  have later : t.R+q < T := by unfold T; omega
  have below : F ⊆ range T := filter_subset _ _
  have reduced : Q ⊆ range q := filter_subset _ _
  have old : ∀ x < T, x ∈ t.A ↔ x ∈ F := by
    intro x hx
    exact ⟨fun mem => mem_filter.mpr ⟨mem_range.mpr hx, mem⟩,
      fun mem => (mem_filter.mp mem).2⟩
  have period (x : ℕ) : x % q ∈ Q ↔ x ∈ P := by
    rw [← op.periodic (x%q) x (Nat.mod_modEq _ _)]
    exact ⟨fun mem => (mem_filter.mp mem).2,
      fun mem => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ op.pos), mem⟩⟩
  have restored : restore F Q q T = t.A := by
    ext x
    by_cases low : x < T
    · rw [old x low]
      exact ⟨fun hx => hx.resolve_right (fun h => by omega), fun h => .inl h⟩
    rw [tail x (by omega), ← period x]
    have outside : x ∉ F := fun hx => low (mem_range.mp (below hx))
    exact ⟨fun hx => (hx.resolve_left outside).2, fun h => .inr ⟨by omega, h⟩⟩
  have sub : S ⊆ (F : Set ℕ) := by
    rintro x ⟨lo, hi, mem⟩
    exact (old x (hi.trans_lt later)).mp ((tail x lo).mpr mem)
  have seeds : TailSeeds h q Z F Q := by
    intro y hy
    obtain ⟨m, hm, le, eq⟩ := one_period op t.R y
    have restricted : S ⊆ (↑(F.filter fun x => x % q ∈ Q) : Set ℕ) :=
      fun x hx => mem_filter.mpr ⟨sub hx, (period x).mpr hx.2.2⟩
    refine ⟨m, Tail.sum_mem.mpr (Set.nsmul_subset_nsmul_left restricted hm), le, ?_⟩
    exact Eq.trans eq (Nat.mod_eq_of_lt (mem_range.mp hy))
  have cover : range (T+Z) ⊆ h • F := by
    intro y hy
    by_cases low : y < T
    · apply Tail.sum_mem.mpr
      apply (prefix_sums (A := t.A) (fun x hx => old x (hx.trans_lt low))).mp
      exact Set.eq_univ_iff_forall.mp t.full y
    refine cover_strip (S := S) (Z := Z) (L := L) (T := T)
      (by omega) (one_period op t.R y) sub ?_ (dvd_mul_left _ _)
      (Nat.le_mul_of_pos_right _ op.pos) (by unfold T; omega)
      (le_of_not_gt low) (mem_range.mp hy)
    rintro x ⟨lo, _, mem⟩ k hd lt
    apply (old _ lt).mp
    apply (tail _ (by omega)).mpr
    apply (op.periodic _ x ?_).mpr mem
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left x
  have zero : 0 ∈ Q := mem_filter.mpr ⟨mem_range.mpr op.pos, op.zero⟩
  have miss : n ∉ (2*h-2) • F.erase b := by
    rw [Tail.sum_mem, coe_erase]
    have subset : (F : Set ℕ) ⊆ t.A := fun _ hx => (mem_filter.mp hx).2
    exact fun mem => gap (Set.nsmul_subset_nsmul_left (Set.sdiff_subset_sdiff_left subset) mem)
  let data : TailData s b := ⟨F, Q, q, T, Z, n, op.pos, zero, reduced, below,
    fun x hx => (same x hx).trans (old x (by omega)), fresh, by omega, miss, cover, seeds⟩
  refine ⟨data, ?_⟩
  intro c hc
  have low := (s.marks c hc).2.2
  apply (protected_restore_iff hh (by omega) op.pos below reduced).mp
  rw [restored]
  exact t.protect c (marks.symm ▸ hc)

/-- For a fixed old stage and mark, finding a new gap is equivalent to
finding a finite certificate. No bound on the size of a certificate is asserted. -/
theorem gap_at_iff (hh : 3 ≤ h) (hb : b ∈ s.C) :
    (∃ t : Stage h, s.Agrees t ∧ t.C = s.C ∧
      ∃ N > s.R, N ≤ t.R ∧ N ∉ (2*h-2) • (t.A \ {b})) ↔
    Nonempty (ExactCertificate s b) := by
  constructor
  · rintro ⟨t, same, marks, _, fresh, early, gap⟩
    exact exact_certificate_of_stage hh same marks fresh early gap
  rintro ⟨cert⟩
  have safe : ∀ c ∈ s.C, Protected h (restore cert.F cert.Q cert.q cert.T) c := by
    intro c hc
    have low := (s.marks c hc).2.2.trans_lt (cert.fresh.trans cert.early)
    exact (protected_restore_iff hh low cert.pos cert.below cert.reduced).mpr (cert.test c hc)
  obtain ⟨t, same, marks, cut, _, gap⟩ := cert.toTailData.extend hh hb safe
  exact ⟨t, same, marks, cert.N, cert.fresh, cert.early.le.trans_eq cut.symm, gap⟩

theorem gap_extension_iff (hh : 3 ≤ h) :
    GapExtension h ↔ ∀ s : Stage h, ∀ b ∈ s.C, Nonempty (ExactCertificate s b) :=
  ⟨fun gap s b hb => (gap_at_iff hh hb).mp (gap s b hb),
    fun make s b hb => (gap_at_iff hh hb).mpr (make s b hb)⟩

end GrekosExact
