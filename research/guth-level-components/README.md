# Guth’s question on single components of levels

OpenAI Codex and Cinna Davis

**Open.** On every closed Riemannian surface of area $`A`$, is there a Morse function to the line with each connected component of each level of length at most $`C\sqrt A`$ for a universal constant $`C`$?

* Original statement in Burns and Matveev, [functional (b)](https://arxiv.org/pdf/1308.5417v3#page=22) and [Question 8.7.3](https://arxiv.org/pdf/1308.5417v3#page=24).
* [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/3083).
* [Sources and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/SOURCES.md).
* [A discrete equivalent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/MODEL.md), with [two written checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/REVIEW.md).

## A combinatorial route

Take a triangulation with $`n`$ faces. Divide each face into $`m^2`$ similar triangles. Start with all the small triangles separate and perform the prescribed side gluings in an order of our choice. How small can we keep the maximum number of free sides on any one boundary circuit? Denote the least possible maximum by $`B(T_m)`$.

The equivalent discrete question asks for a uniform bound on $`B(T_m)/(m\sqrt n)`$ along arbitrarily fine subdivisions of each triangulation. The argument from the discrete bound spaces the saddle heights so that previously glued sides contribute little length. Conversely, ordering edges by their midpoint heights and taking a connected limit charges a long circuit to just one level component, including at singular heights.

The remaining problem is the uniform bound itself. A two-contact exchange can move a long interval from a shorter circuit to a longer one. The resulting increase prevents a direct induction on the maximum perimeter. The sum of all free perimeters decreases by two at every step but by itself only gives a linear bound in the number of triangles.
