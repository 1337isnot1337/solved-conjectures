import GrekosExactLimit
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Restoring a periodic tail after a finite gap construction

The finite sets F and Q give the terms below a threshold T and the
allowed tail residues modulo q. A bounded collection of h-term sums
starts the periodic cover. A separate residue test handles collisions
at marks, leaving only sums small enough to test directly in F.
-/

open scoped Pointwise
open Finset GrekosOrderGrowth

namespace GrekosExact

variable {h q T Z M c n k : ℕ} {F Q : Finset ℕ}

def residues (q : ℕ) (F : Finset ℕ) : Finset ℕ := F.image (· % q)

/-- The tail starts at T, including T itself if its residue is allowed. -/
def restore (F Q : Finset ℕ) (q T : ℕ) : Set ℕ :=
  {x | x ∈ F ∨ T ≤ x ∧ x % q ∈ Q}

/-- Use only finite terms in allowed residue classes. The sum, including
multiplicities, must be at most Z. -/
def TailSeeds (h q Z : ℕ) (F Q : Finset ℕ) : Prop :=
  ∀ y ∈ range q, ∃ n ∈ h • (F.filter fun x => x % q ∈ Q), n ≤ Z ∧ n % q = y

/-- A collision modulo q cannot have an avoiding term from the tail
or above M. Reduce both sumsets modulo q *after* forming the sums. -/
def TailGuard (h q M c : ℕ) (F Q : Finset ℕ) : Prop :=
  let U := residues q F ∪ Q
  let V := residues q (F.erase c) ∪ Q
  let large := residues q ((F.erase c).filter (M < ·)) ∪ Q
  Disjoint (residues q ({c % q} + (h-2) • U)) (residues q (large + (h-2) • V))

/-- The tests only inspect finite sets, including the given prefix through
the old cutoff. Membership of finite sums allows repeated summands. -/
structure TailData {h : ℕ} (s : Stage h) (b : ℕ) where
  F : Finset ℕ
  Q : Finset ℕ
  q : ℕ
  T : ℕ
  Z : ℕ
  N : ℕ
  pos : 0 < q
  zero : 0 ∈ Q
  reduced : Q ⊆ range q
  below : F ⊆ range T
  keep : ∀ x ≤ s.R, x ∈ s.A ↔ x ∈ F
  fresh : s.R < N
  early : N < T
  gap : N ∉ (2*h-2) • (F.erase b)
  cover : range (T+Z) ⊆ h • F
  seeds : TailSeeds h q Z F Q

/-- A sufficient shortcut for protection when large outputs are
excluded on the avoiding side of every projected collision. -/
structure TailCertificate {h : ℕ} (s : Stage h) (b : ℕ) extends TailData s b where
  M : ℕ
  finite : ∀ c ∈ s.C, Disjoint ({c} + (h-2) • F) ((h-1) • F.erase c)
  small : (h-1)*M < T
  guard : ∀ c ∈ s.C, TailGuard h q M c F Q

theorem Tail.sum_mem : n ∈ k • F ↔ n ∈ k • (F : Set ℕ) := by
  rw [← coe_nsmul, mem_coe]

theorem Tail.erased (hc : c < T) :
    restore F Q q T \ {c} = restore (F.erase c) Q q T := by
  ext x
  simp only [restore, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_erase]
  constructor
  · rintro ⟨hx | tail, ne⟩
    · exact .inl ⟨ne, hx⟩
    · exact .inr tail
  rintro (⟨ne, hx⟩ | ⟨ge, good⟩)
  · exact ⟨.inl hx, ne⟩
  · exact ⟨.inr ⟨ge, good⟩, by omega⟩

/-- Project a sum of restored terms by reducing every summand. -/
theorem Tail.project (mem : n ∈ k • restore F Q q T) :
    ∃ y ∈ k • (residues q F ∪ Q), y ≡ n [MOD q] := by
  induction k generalizing n with
  | zero =>
    rw [zero_nsmul, Set.mem_zero] at mem
    exact ⟨0, by simp, by rw [mem]⟩
  | succ k ih =>
    rw [succ_nsmul, Set.mem_add] at mem
    obtain ⟨y, hy, x, hx, rfl⟩ := mem
    obtain ⟨z, hz, eq⟩ := ih hy
    have hx' : x % q ∈ residues q F ∪ Q := by
      rcases hx with h | h
      · exact mem_union_left _ (mem_image_of_mem _ h)
      · exact mem_union_right _ h.2
    exact ⟨_, by rw [succ_nsmul]; exact add_mem_add hz hx', eq.add (Nat.mod_modEq x q)⟩

/-- Single out one summand above the proposed bound. -/
theorem Tail.large_term {A : Set ℕ} (mem : n ∈ (k+1) • A) (big : (k+1)*M < n) :
    ∃ x ∈ A, M < x ∧ ∃ y ∈ k • A, x+y = n := by
  induction k generalizing n with
  | zero =>
    rw [one_nsmul] at mem
    simp only [Nat.zero_add, one_mul] at big
    exact ⟨n, mem, big, 0, by simp, by simp⟩
  | succ k ih =>
    rw [succ_nsmul, Set.mem_add] at mem
    obtain ⟨s, hs, a, ha, rfl⟩ := mem
    by_cases hi : M < a
    · exact ⟨a, ha, hi, s, hs, Nat.add_comm ..⟩
    rw [Nat.succ_mul] at big
    obtain ⟨x, hx, high, y, hy, eq⟩ := ih hs (by omega)
    exact ⟨x, hx, high, y+a, by rw [succ_nsmul]; exact Set.add_mem_add hy ha, by omega⟩

theorem Tail.before (low : n < T) : n ∈ k • restore F Q q T ↔ n ∈ k • F := by
  rw [Tail.sum_mem]
  apply prefix_sums
  intro x hx
  exact ⟨fun m => m.resolve_right (fun h => by omega), fun h => .inl h⟩

/-- The residue test bounds any proposed avoiding sum. -/
theorem TailGuard.bound (guard : TailGuard h q M c F Q) (hh : 3 ≤ h) (hc : c < T)
    (left : n ∈ (h-2) • restore F Q q T)
    (right : c+n ∈ (h-1) • (restore F Q q T \ {c})) :
    c+n ≤ (h-1)*M := by
  by_contra! big
  rw [Tail.erased hc, show h-1 = h-2+1 by omega] at right
  rw [show h-1 = h-2+1 by omega] at big
  obtain ⟨x, hx, high, y, hy, eq⟩ := Tail.large_term right big
  obtain ⟨u, hu, eu⟩ := Tail.project left
  obtain ⟨v, hv, ev⟩ := Tail.project hy
  have large : x % q ∈ residues q ((F.erase c).filter (M < ·)) ∪ Q := by
    rcases hx with old | tail
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨old, high⟩))
    · exact mem_union_right _ tail.2
  refine (disjoint_left.mp guard) (a := (c+n) % q) ?_ ?_
  · exact mem_image.mpr ⟨_, add_mem_add (mem_singleton_self _) hu, (Nat.mod_modEq c q).add eu⟩
  · rw [← eq]
    exact mem_image.mpr ⟨_, add_mem_add large hv, (Nat.mod_modEq x q).add ev⟩

/-- Below T the two representations already belong to the finite check. -/
theorem TailGuard.protect (guard : TailGuard h q M c F Q) (hh : 3 ≤ h) (hc : c < T)
    (small : (h-1)*M < T)
    (finite : Disjoint ({c} + (h-2) • F) ((h-1) • F.erase c)) :
    Protected h (restore F Q q T) c := by
  intro n left right
  have low := (guard.bound hh hc left right).trans_lt small
  rw [Tail.erased hc] at right
  exact disjoint_left.mp finite (add_mem_add (mem_singleton_self _) ((Tail.before
    (show n < T by omega)).mp left)) ((Tail.before low).mp right)

/-- The small representatives already witness full h-fold sums of the
periodic set modulo q. -/
theorem TailSeeds.ordinary (seeds : TailSeeds h q Z F Q) (pos : 0 < q)
    (zero : 0 ∈ Q) : Ordinary {x | x % q ∈ Q} (h+1) q := by
  refine ⟨pos, by simpa using zero, ?_, ?_⟩
  · intro x y eq
    change x % q = y % q at eq
    change x % q ∈ Q ↔ y % q ∈ Q
    rw [eq]
  intro y
  obtain ⟨n, mem, _, eq⟩ := seeds (y % q) (mem_range.mpr (Nat.mod_lt _ pos))
  obtain ⟨v, hv, rfl⟩ := rep_iff_mem.mpr (Tail.sum_mem.mp mem)
  rw [Nat.add_sub_cancel]
  exact ⟨v, fun i => (mem_filter.mp (hv i)).2, eq⟩

theorem TailSeeds.periodic (seeds : TailSeeds h q Z F Q) (pos : 0 < q)
    (zero : 0 ∈ Q) (below : F ⊆ range T) : OrdinaryTail h (restore F Q q T) T := by
  refine ⟨q, _, seeds.ordinary pos zero, ?_⟩
  intro x hx
  have no : x ∉ F := fun mem => hx.le.not_gt (mem_range.mp (below mem))
  exact ⟨fun h => (h.resolve_left no).2, fun h => .inr ⟨hx.le, h⟩⟩

/-- Above T + Z, raise one representative by a multiple of q large
enough to reach the new tail. -/
theorem TailSeeds.full (seeds : TailSeeds h q Z F Q) (pos : 0 < q) (hh : 1 ≤ h)
    (cover : range (T+Z) ⊆ h • F) : h • restore F Q q T = Set.univ := by
  have sub : (F : Set ℕ) ⊆ restore F Q q T := fun _ hx => .inl hx
  apply Set.eq_univ_iff_forall.mpr
  intro y
  by_cases early : y < T+Z
  · exact Set.nsmul_subset_nsmul_left sub (Tail.sum_mem.mp (cover (mem_range.mpr early)))
  obtain ⟨n, mem, small, eq⟩ := seeds (y % q) (mem_range.mpr (Nat.mod_lt _ pos))
  have lift : y-n ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.modEq_iff_dvd' (show n ≤ y by omega)).mp eq)
  rw [← Nat.sub_add_cancel hh, succ_nsmul, mem_add] at mem
  obtain ⟨m, hm, a, ha, sum⟩ := mem
  have sub' : (↑(F.filter fun x => x % q ∈ Q) : Set ℕ) ⊆ restore F Q q T :=
    fun _ hx => sub (mem_filter.mp hx).1
  rw [← Nat.sub_add_cancel hh, succ_nsmul, Set.mem_add]
  refine ⟨m, Set.nsmul_subset_nsmul_left sub' (Tail.sum_mem.mp hm), a+(y-n),
    .inr ⟨by omega, ?_⟩, by omega⟩
  have same : (a+(y-n)) % q = (a+0) % q := lift.add_left a
  rw [same, add_zero]
  exact (mem_filter.mp ha).2

/-- The extended stage has exactly the given finite part, threshold and
omission. The previous cutoff protects all earlier decisions. -/
theorem TailData.extend {s : Stage h} {b : ℕ} (cert : TailData s b)
    (hh : 3 ≤ h) (hb : b ∈ s.C)
    (protect : ∀ c ∈ s.C, Protected h (restore cert.F cert.Q cert.q cert.T) c) :
    ∃ t : Stage h, s.Agrees t ∧ t.C = s.C ∧ t.R = cert.T ∧
      t.A = restore cert.F cert.Q cert.q cert.T ∧
      cert.N ∉ (2*h-2) • (t.A \ {b}) := by
  let A := restore cert.F cert.Q cert.q cert.T
  have past : s.R < cert.T := cert.fresh.trans cert.early
  have same : ∀ x ≤ s.R, x ∈ s.A ↔ x ∈ A := by
    intro x hx
    rw [cert.keep x hx]
    exact ⟨fun h => .inl h, fun h => h.resolve_right (fun m => by omega)⟩
  have marks : ∀ c ∈ s.C, c ∈ A ∧ 1 < c ∧ c ≤ cert.T := by
    intro c hc
    obtain ⟨mem, big, le⟩ := s.marks c hc
    exact ⟨(same c le).mp mem, big, le.trans past.le⟩
  let t : Stage h := ⟨A, cert.T, s.C, s.low.trans past.le, (same 0 (Nat.zero_le _)).mp s.zero,
    (same 1 s.low).mp s.one, marks, protect,
    cert.seeds.full cert.pos (by omega) cert.cover,
    cert.seeds.periodic cert.pos cert.zero cert.below⟩
  refine ⟨t, same, rfl, rfl, rfl, ?_⟩
  change cert.N ∉ (2*h-2) • (restore cert.F cert.Q cert.q cert.T \ {b})
  rw [Tail.erased ((s.marks b hb).2.2.trans_lt past), Tail.before cert.early]
  exact cert.gap

/-- Build the restored stage using the short-output bound. -/
theorem TailCertificate.extend {s : Stage h} {b : ℕ} (cert : TailCertificate s b)
    (hh : 3 ≤ h) (hb : b ∈ s.C) :
    ∃ t : Stage h, s.Agrees t ∧ t.C = s.C ∧ t.R = cert.T ∧
      t.A = restore cert.F cert.Q cert.q cert.T ∧
      cert.N ∉ (2*h-2) • (t.A \ {b}) := by
  refine cert.toTailData.extend hh hb ?_
  intro c hc
  exact (cert.guard c hc).protect hh
    ((s.marks c hc).2.2.trans_lt (cert.fresh.trans cert.early)) cert.small (cert.finite c hc)

/-- It suffices at each stage and mark to produce finite certificate data. -/
theorem gap_of_tail_certificates (hh : 3 ≤ h)
    (make : ∀ s : Stage h, ∀ b ∈ s.C, Nonempty (TailCertificate s b)) :
    GapExtension h := by
  intro s b hb
  obtain ⟨cert⟩ := make s b hb
  obtain ⟨t, same, marks, cut, _, gap⟩ := cert.extend hh hb
  exact ⟨t, same, marks, cert.N, cert.fresh, cert.early.le.trans_eq cut.symm, gap⟩

end GrekosExact
