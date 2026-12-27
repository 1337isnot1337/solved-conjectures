# Nine points decide central symmetry (Swanepoel's question)

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3607

A planar set is in *centrally symmetric convex position* if it lies on the boundary of a centrally symmetric convex body. In 2010 Konrad Swanepoel asked whether there is a number $`k`$ such that a planar set has this property as soon as any $`k`$ of its points do. Garber and Roldán-Pensado (2018) proved $`k\ge9`$ and wrote that they suspect such a number exists.

**Answer: yes, and the least number is $`k=9`$.** This holds for all bounded sets, finite or infinite. For unbounded sets no number works, as points on a parabola show.

- [PROOF.md](PROOF.md) is the full proof. It uses Brouwer's fixed point theorem in the plane and no computation.
- [SOURCES.md](SOURCES.md) gives the exact target and the search for earlier work.
- [check.py](check.py) checks the nine-point example in exact integer arithmetic and tests the theorem on random ten-point sets. The proof does not depend on it.

Idea: if a set $`X`$ has no centre, then every possible centre $`p/2`$ is excluded by some point $`x`$ of $`X`$. The centres excluded by $`x`$ form a convex open set. When these sets cover the plane, one point lies in three of them in such a way that it excludes all other centres as well. Each of the three points needs only two more points of $`X`$ to do its part, which gives nine.

Status: written proof, independent reading requested. No Lean proof.
