import Conjectures.CompoundTraceBinaryBisection

/-! Construct the entries of an open chain from a binary matrix.
Count constructor tests and comparisons of input indices as table
operations. The cost of following a nested sum is linear in its depth. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

variable {I : Type} [Fintype I] [DecidableEq I] (R : I → I → ℚ)
  {w b c : ℕ}

def same : (m : ℕ) → (chain R m).V → (chain R m).V → Test
  | 0 => fun i j => ⟨decide ((i : I) = j),1⟩
  | m+1 => fun i j =>
    match (i : (chain R m).V ⊕ I), (j : (chain R m).V ⊕ I) with
    | .inl a, .inl d =>
      let z := same m a d
      ⟨z.yes,z.work+2⟩
    | .inr a, .inr d => ⟨decide (a = d),3⟩
    | _, _ => ⟨false,2⟩

theorem same_spec (m : ℕ) (i j : (chain R m).V) :
    ((same R m i j).yes = true ↔ i = j) ∧ (same R m i j).work ≤ 2*m+1 := by
  induction m with
  | zero => simp [same]
  | succ m ih =>
    change (chain R m).V ⊕ I at i j
    rcases i with i|i <;> rcases j with j|j
    · obtain ⟨ha,hb⟩ := ih i j
      simp only [same,ha]
      exact ⟨⟨fun h => by rw [h],fun h => Sum.inl.inj h⟩,by omega⟩
    · simp [same]
      omega
    · simp [same]
      omega
    simp only [same,decide_eq_true_eq]
    exact ⟨⟨fun h => by rw [h],fun h => Sum.inr.inj h⟩,by omega⟩

def flagWord (w : ℕ) (x : Bool) := words w (digit x) 1

theorem flag_spec (hb : 1 ≤ b) (hw : b ≤ w) (x : Bool) :
    Rep w b (flagWord w x) (if x then 1 else 0) := by
  refine ⟨hw,digit x,1,by decide,?_,(show (1:ℕ).size ≤ 1 by decide).trans hb,?_,rfl⟩
  · apply le_trans _ hb
    cases x <;> decide
  cases x <;> norm_num [digit]

def openEntry (w : ℕ) (v : I → I → Calc) :
    (m : ℕ) → (chain R m).V → (chain R m).V → Calc
  | 0 => fun i j => v i j
  | m+1 => fun i j =>
    match (i : (chain R m).V ⊕ I), (j : (chain R m).V ⊕ I) with
    | .inl x, .inl y =>
      let z := openEntry w v m x y
      ⟨z.out,z.work+2⟩
    | .inl _, .inr _ => ⟨flagWord w false,2*(w+1)+2⟩
    | .inr x, .inl y =>
      let a := same R m y ((chain R m).last x)
      ⟨flagWord w a.yes,2*(w+1)+2+(m+1)+a.work⟩
    | .inr x, .inr y =>
      let z := v x y
      ⟨z.out,z.work+2⟩

theorem open_spec {v : I → I → Calc} (hb : 1 ≤ b) (hw : b ≤ w)
    (hv : ∀ x y, Rep w b (v x y).out (R x y) ∧ (v x y).work ≤ c)
    (m : ℕ) (i j : (chain R m).V) :
    Rep w b (openEntry R w v m i j).out ((chain R m).entry i j) ∧
    (openEntry R w v m i j).work ≤ c+2*(w+1)+4*m := by
  induction m with
  | zero =>
    obtain ⟨hr,hc⟩ := hv i j
    exact ⟨hr,hc.trans (by omega)⟩
  | succ m ih =>
    change (chain R m).V ⊕ I at i j
    rcases i with i|i <;> rcases j with j|j
    · obtain ⟨hr,hc⟩ := ih i j
      exact ⟨hr,by simp only [openEntry]; omega⟩
    · exact ⟨flag_spec hb hw false,by simp only [openEntry]; omega⟩
    · obtain ⟨ha,hc⟩ := same_spec R m j ((chain R m).last i)
      have hr := flag_spec hb hw (same R m j ((chain R m).last i)).yes
      simp only [ha] at hr
      exact ⟨hr,by simp only [openEntry]; omega⟩
    obtain ⟨hr,hc⟩ := hv i j
    exact ⟨hr,by simp only [openEntry]; omega⟩

/-- Test the closing wire by checking the first and last endpoints with
the same input index. -/
def closing (m : ℕ) (i j : (chain R m).V) : List I → Test
  | [] => ⟨false,1⟩
  | a::xs =>
    let p := same R m i ((chain R m).first a)
    let q := same R m j ((chain R m).last a)
    let z := closing m i j xs
    ⟨(p.yes && q.yes) || z.yes,p.work+q.work+2*(m+1)+3+z.work⟩

theorem closing_spec (m : ℕ) (i j : (chain R m).V) (xs : List I) :
    ((closing R m i j xs).yes = true ↔
      ∃ a ∈ xs, (i,j) = ((chain R m).first a,(chain R m).last a)) ∧
    (closing R m i j xs).work ≤ 1+xs.length*(6*m+7) := by
  induction xs with
  | nil => simp [closing]
  | cons a xs ih =>
    obtain ⟨hp,hc⟩ := same_spec R m i ((chain R m).first a)
    obtain ⟨hq,hd⟩ := same_spec R m j ((chain R m).last a)
    obtain ⟨ht,he⟩ := ih
    constructor
    · simp only [closing,Bool.or_eq_true,Bool.and_eq_true,hp,hq,ht,List.mem_cons]
      simp [or_and_right,exists_or]
    simp only [closing,List.length_cons,Nat.succ_mul xs.length]
    omega

end CompoundTrace.RandomTape.Binary
