import Conjectures.HHPGapWords

/-! # The four finite covering tables

A code stores one of 119 four-type patterns, the extra types in base ten
and the omitted marker indices in base 24. Each table gives one witness
per residue. Only the verified properties of these witnesses are used.
-/

namespace HHPGap

def unpack (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, w => w % b :: unpack b n (w/b)

theorem unpack_length (b n w : ℕ) : (unpack b n w).length = n := by
  induction n generalizing w <;> simp [unpack, *]

theorem unpack_bound {b : ℕ} (hb : 0 < b) (n w : ℕ) :
    ∀ i ∈ unpack b n w, i < b := by
  induction n generalizing w with
  | zero => simp [unpack]
  | succ n ih =>
    simp only [unpack, List.mem_cons]
    rintro i (rfl|hi)
    · exact Nat.mod_lt _ hb
    · exact ih _ _ hi

def patList : List ℕ := [
  3210,4210,5210,6210,7210,8210,9210,6310,7310,
  8310,9310,6510,7510,8510,9510,8610,9610,8710,
  9710,9810,4320,5320,6320,7320,8320,9320,5420,
  8420,9420,6520,7520,8520,9520,8620,9620,8720,
  9720,6430,7430,8430,9430,6530,7530,8530,9530,
  7630,8630,9630,8730,9730,8540,9540,8650,9650,
  8750,9750,9850,5321,5421,6521,7521,8521,9521,
  7621,8621,9621,8721,9721,6531,7531,8531,9531,
  7651,8651,9651,8751,9751,9851,5432,6532,7532,
  8532,9532,7632,8632,9632,8732,9732,6542,7542,
  8542,9542,7652,8652,9652,8752,9752,9852,6543,
  7543,8543,9543,7653,8653,9653,8753,9753,9853,
  8763,9763,8654,9654,8754,9754,9854,8765,9765,
  9865,9875]

def pat (k : ℕ) : List ℕ := unpack 10 4 (patList[k]?.getD 0)

def complete : List ℕ → Bool
  | [a,b,c,d] => Covers a b c d
  | _ => false

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pat_cert : (List.range 119).all fun i =>
    decide (pat i).Nodup && complete (pat i) := by
  decide +kernel

def Free (p : List ℕ) : Prop :=
  p.length = 4 ∧ p.Nodup ∧ (∀ i ∈ p, i < 10) ∧ complete p

theorem free_pat {i : ℕ} (hi : i < 119) : Free (pat i) := by
  have h := List.all_eq_true.mp pat_cert i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨unpack_length _ _ _,h.1,unpack_bound (by decide : 0 < 10) _ _,h.2⟩

def labels (l : List ℕ) := (l.map tag).sum
def markers (l : List ℕ) := (l.map val).sum

def Seed (t j b r : ℕ) : Prop :=
  ∃ p e w : List ℕ, Free p ∧ (t ≠ 0 → 0 ∉ p) ∧
    e.length = t ∧ (∀ i ∈ e, i < 10 ∧ i ∉ p) ∧
    w.length = j ∧ w.Nodup ∧ (∀ i ∈ w, i < b) ∧
    labels (p++e) % 900 = (markers w+r) % 900

def test (t j b r n : ℕ) : Bool :=
  let p := pat (n%128)
  let e := unpack 10 t (n/128)
  let w := unpack 24 j (n/128/10^t)
  decide (n%128 < 119) &&
    ((t == 0) || decide (0 ∉ p)) &&
    (e.all fun i => decide (i ∉ p)) &&
    decide w.Nodup && (w.all fun i => decide (i < b)) &&
    (labels (p++e) % 900 == (markers w + r) % 900)

theorem test_sound {t j b r n : ℕ} (h : test t j b r n) : Seed t j b r := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    beq_iff_eq,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hi,h0⟩,he⟩,hw⟩,hb⟩,hr⟩
  refine ⟨_,_,_,free_pat hi,fun ht => h0.resolve_left ht,unpack_length 10 t (n/128),
    fun i he' => ⟨unpack_bound (by decide : 0 < 10) _ _ i he', he i he'⟩,
    unpack_length 24 j (n/128/10^t),hw,hb,hr⟩

def checkRun (f : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | r, n::l => f r n && checkRun f (r+1) l

theorem run_sound {t j b : ℕ} (l : List ℕ) {a : ℕ}
    (h : checkRun (test t j b) a l) (r : ℕ) (ha : a ≤ r) (hr : r < a+l.length) :
    Seed t j b r := by
  induction l generalizing a with
  | nil => simp at hr; omega
  | cons n l ih =>
    simp only [checkRun, Bool.and_eq_true] at h
    simp only [List.length_cons] at hr
    by_cases he : a = r
    · subst r
      exact test_sound h.1
    · exact ih h.2 (by omega) (by omega)

def FullTable (t j b : ℕ) := ∀ r < 900, Seed t j b r

theorem full_table {t j b : ℕ} (l : List ℕ)
    (h : decide (l.length = 900) && checkRun (test t j b) 0 l) :
    FullTable t j b := by
  have ⟨hlen,hc⟩ := (Bool.and_eq_true _ _).mp h
  have hlen' := of_decide_eq_true hlen
  intro r hr
  exact run_sound l hc r (Nat.zero_le r) (by omega)

end HHPGap
