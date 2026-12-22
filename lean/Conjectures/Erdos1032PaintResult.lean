import Conjectures.Erdos1032PaintWitness
import Conjectures.Erdos1032PaintPosts
import Conjectures.Erdos1032PaintMove

namespace Erdos1032
open Table

theorem circuit {k H R m : ℕ} (a : Address k H R m) (w : Width H m)
    (t : Table.Slots (Digit k) H) (E : Seats k H R m) :
    ∃ F, Circuit a w t E F := by
  refine ⟨Paint.color a w t E, Paint.witness a w t E, Paint.post_active a w t E,
    Paint.post_idle a w t E, Paint.post_prev a w t E, ?_, ?_, ?_⟩
  · exact fun s _ _ _ => Paint.to_idle a w t E s
  · exact fun s _ _ _ => Paint.to_prev a w t E s
  exact fun s _ _ _ => Paint.to_active a w t E s

end Erdos1032
