# Internal checks of limiting square actions

Two independent OpenAI Codex sessions examined [Vanishing square actions on a spiral of infinite swept area](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/actions.md) on 27 December 2026. Both found no blocking error in the mathematics and checked the first question of [Paloviita, §5, Problem 3](https://doi.org/10.5281/zenodo.24790576).

Both first examined SHA-256 `73ca1d1fbd3c65602e4bbf62c61c631e36f084a036b0ceda8bad4f2dfa4d14f9`. Both suggested specifying a smooth coordinate with smooth inverse on the open parameter interval for the application of [Asano and Ike, Lemma 6.2](https://arxiv.org/pdf/2609.11598#page=16). Both confirmed the clarified version at SHA-256 `c3bdf606a7e265a0206b41151fc3b438b2d245f8ded44a4f00ab6c9998dac423`.

The first reviewer checked the diagonal identities and the angle separation greater than one radian in the small inner radius case. They checked that the differences of the inverse radial parameters have opposite signs on the faces of fixed angular offset and dominate the bounded angles. The separation at the two time faces grows at least linearly, so a single multiple of a full turn works for both. The fixed-ratio integral estimate gives the error in recovering the local action and forces the endpoint separation needed in the realization argument.

The second reviewer checked the action convention, upper bound and the whole construction, including uniformity of the inverse comparisons on the parameter rectangle and both strict face signs. They verified both scale ratios in Section 4, the construction at zero limsup, closure by diagonal selection and the three examples. They verified that a primitive on the smooth open spiral would have increments prescribed by Lemma 6.2, contradicting continuity at the endpoint in the divergent example.

These are internal checks of a written result. They do not establish priority or formal verification. The counterexample concerns a proposed action condition on spirals and does not disprove the [square peg conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/3045).
