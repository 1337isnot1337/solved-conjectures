import Conjectures.RigidFunctions.Examples

/-!
# Continuous rigid functions of several variables

The classification of the continuous functions `f : ℝⁿ → ℝ` whose graph stays isometric to itself
under stretching, for every `n` (questions of Balka and Elekes).

* `VerticallyRigidFor C f` says that the graph of `c f` is isometric to the graph of `f` for all
  `c ∈ C`, and `HorizontallyRigidFor C f` says the same for `x ↦ f (c x)`. Graphs are subsets of the
  Euclidean space `ℝⁿ × ℝ` with the restricted metric.
* `vertically_rigid_iff` (Theorem A): for uncountable `C ⊆ (0, ∞)`, a continuous `f` is vertically
  rigid for `C` if and only if it has form 1, has form 2 or is affine.
* `listed_vertically_rigid`: every function in this list is vertically rigid for `(0, ∞)`.
* `horizontally_rigid_iff` (Theorem B): for uncountable `C ⊆ (0, ∞)`, a continuous `f` is
  horizontally rigid for `C` if and only if it is affine.
* `vertically_rigid_iff_of_le_two`, `vertically_rigid_three_iff`: the lists for `n ≤ 2` and `n = 3`.
* `screw_vertically_rigid`, `screw_not_flat`: the rotation in the list is needed.
* `waveOne_rigid_not_listed`: uncountability of `C` cannot be dropped.
* `graphIsometric_iff_ambient`, `vertically_rigid_ne_zero_iff`: the definitions agree with those of
  the source papers.

## Structure of the proof

* `Basic`: graphs and rigidity.
* `Graph`: isometries between graphs extend to the whole space and respect recession cones.
* `Cone`: a closed convex cone in the upper half-space with interior points that stays congruent
  under vertical stretching for uncountably many factors contains the vertical direction and its own
  projection to the horizontal space. The proof uses the Gaussian volume.
* `Direction`: applied to the dual cone, this shows that the recession cone is a product, and then the
  vertical direction has finitely many positions.
* `Split`, `Reduction`: the lines in the recession cone are split off, and uncountably many of the
  isometries preserve the vertical direction.
* `OneParameter`, `Flow`, `Vertical`: a one-parameter group of isometries and the normal form.
* `Horizontal`: necessity in Theorem B.
* `Sufficiency`, `Coordinates`, `Classification`: the listed functions are rigid, the normal form in
  coordinates, and the two theorems.
* `Examples`: small dimensions and the two examples.
-/
