import Conjectures.Asides.Xkcd2529Levels

/-! # Building a walk from its chronological position function -/

namespace MarbleWalk.Bridges

def trace (n : ℕ) (f : ℕ → Point) := List.ofFn (fun i : Fin (n+1) => f (n-i.val))

variable {n i j : ℕ} {w : Path} {f : ℕ → Point}

@[simp] theorem trace_length (n : ℕ) (f : ℕ → Point) : (trace n f).length = n+1 := by
  simp [trace]

@[simp] theorem len_trace (n : ℕ) (f : ℕ → Point) : len (trace n f) = n := by
  simp [len]

theorem pos_trace (f : ℕ → Point) (hi : i ≤ n) : pos (trace n f) i = f i := by
  rw [pos,len_trace,site_eq (by rw [trace_length]; omega : n-i < (trace n f).length)]
  simp only [trace,List.getElem_ofFn,Nat.sub_sub_self hi]

theorem trace_eq (hw : Valid w) : trace (len w) (pos w) = w := by
  apply List.ext_getElem (by rw [trace_length,hw.walk.1])
  intro i hi hi'
  have h : i ≤ len w := by have := hw.walk.1; omega
  simp only [trace,List.getElem_ofFn,pos,Nat.sub_sub_self h,site_eq hi']

theorem trace_valid (h₀ : f 0 = origin) (h₁ : ∀ i < n, Adj (f i) (f (i+1)))
    (h₂ : ∀ i j, i < j → j ≤ n → f i ≠ f j) : Valid (trace n f) := by
  rw [Valid,len_trace,saw_iff]
  refine ⟨trace_length _ _,List.isChain_iff_getElem.mpr ?_,?_,?_⟩
  · intro i hi
    have h : i+1 < n+1 := by simpa using hi
    have e : n-i = n-(i+1)+1 := by omega
    simp only [trace,List.getElem_ofFn,e]
    exact (h₁ _ (by omega)).symm
  · rw [List.getLast?_eq_getElem?,trace_length,Nat.add_sub_cancel,List.getElem?_eq_some_iff]
    exact ⟨by simp,by simp only [trace,List.getElem_ofFn,Nat.sub_self,h₀]⟩
  · rw [List.nodup_iff_injective_get]
    intro i j he
    have h : f (n-i.val) = f (n-j.val) := by
      change (trace n f)[i.val] = (trace n f)[j.val] at he
      simpa only [trace,List.getElem_ofFn] using he
    have hi : i.val < n+1 := by simpa using i.isLt
    have hj : j.val < n+1 := by simpa using j.isLt
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with e|e|e
    · exact (h₂ (n-j.val) (n-i.val) (by omega) (by omega) h.symm).elim
    · exact e
    · exact (h₂ (n-i.val) (n-j.val) (by omega) (by omega) h).elim

theorem Valid.adj (hw : Valid w) (hi : i < len w) :
    Adj (pos w i) (pos w (i+1)) := by
  let j := len w - (i+1)
  have he : j+1 = len w-i := by unfold j; omega
  have hj : j+1 < w.length := by rw [he]; exact hw.index _
  have e := (hw.walk.chain.getElem j hj).symm
  rw [pos,pos,site_eq (hw.index i),site_eq (hw.index (i+1))]
  simpa only [he] using e

end MarbleWalk.Bridges
