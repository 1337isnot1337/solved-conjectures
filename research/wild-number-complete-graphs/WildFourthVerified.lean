import WildFourthCheck0
import WildFourthCheck1
import WildFourthCheck2
import WildFourthCheck3
import WildFourthCheck4
import WildFourthCheck5
import WildFourthCheck6
import WildFourthCheck7

/-! # The memoized value equals the component recurrence at every key -/

namespace WildExchange.Teams.Fourth

theorem allCosts (i : Fin 2048) : correct i = true := by
  have run : ∀ q : Fin 8, ∀ r c : Fin 16, correct (256*q.val + 16*r.val + c.val) = true := by
    intro q
    fin_cases q
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
  specialize run ⟨i.val/256,by omega⟩ ⟨i.val/16%16,by omega⟩ ⟨i.val%16,by omega⟩
  have e : 256*(i.val/256)+16*(i.val/16%16)+i.val%16 = i.val := by omega
  change correct (256*(i.val/256)+16*(i.val/16%16)+i.val%16) = true at run
  rwa [e] at run

theorem fast_eq (k : ℕ) : fast k = evaluate k := by
  have h := allCosts (index k)
  simp only [correct, Bool.or_eq_true, beq_iff_eq] at h
  unfold fast
  dsimp only
  split
  · rfl
  · rename_i hn
    have a : raw (index k) ≠ 0 := fun b => hn (Or.inl b)
    have b : raw (index k) / 2^20 = k := by by_contra q; exact hn (Or.inr q)
    rw [h.resolve_left a, b]

end WildExchange.Teams.Fourth
