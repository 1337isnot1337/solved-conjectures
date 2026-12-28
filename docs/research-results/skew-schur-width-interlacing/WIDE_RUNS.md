# An exact skew Schur width-interlacing counterexample

## Consecutive widths can fail to interlace

Over nine letters, the two-run family $`(w+1,w+1,w)/(w,0,0)`$ has constant dimension $`22`$ and codegree $`8`$ for every $`w\ge1`$. Let $`F`$ and $`G`$ be the degree-$`15`$ Ehrhart numerators at $`w=1`$ and $`w=2`$. They both have 15 real roots, counted by Sturm. Their Wronskian has opposite signs at two real inputs.

```math
(FG'-F'G)(-30)=-49242156603338183244949651810866623991062458834815612,
\qquad (FG'-F'G)(0)=14868.
```

Two degree-matched real-rooted polynomials whose zeros alternate must have a Wronskian of constant weak sign on the real line. For simple alternating zeros this follows by differentiating the partial fractions of $`G/F`$, whose residues have the same sign. A limit of strict alternations gives the same condition in the weak case. The opposite signs therefore disprove consecutive-width interlacing even when the numerator degree is stable. Both individual numerators satisfy the original real-rootedness conjecture. The [integer replay](verify_width_interlacing_obstruction.py) obtains the same numerators from the column transfer and Jacobi–Trudi determinant.

A second check isolates the roots directly. The [root-order verifier](verify_width_interlacing_roots.py) reconstructs the same numerators by column transfer and Jacobi–Trudi, then bisects with an exact rational Sturm chain until all 30 isolating intervals are pairwise separated. In increasing powers of the variable the coefficients are

```
F = [1, 1147, 176491, 7880510, 141128504, 1199766260, 5331800496, 13099529091,
     18322851261, 14718357731, 6717860171, 1686156086, 218430352, 13012168, 284284, 1287]
G = [1, 16015, 9187354, 1001615978, 36121871852, 558134715710, 4255955858748,
     17399221114836, 40026527258619, 53110026588377, 40869749196980, 17998482654668,
     4375413191656, 547344546034, 30750696262, 561196350]
```

Write $`f_1<\cdots<f_{15}`$ and $`g_1<\cdots<g_{15}`$ for the roots in ascending order. The merged order is `FFGFGGFGFGFGFGFGFGFGFGFGFGFGFG`. In particular $`f_1<f_2<g_1`$ and $`f_3<g_2<g_3<f_4`$, so the orientation $`f_i<g_i<f_{i+1}`$ fails exactly at $`i=1`$ and $`i=2`$, while it holds for $`3\le i\le14`$ and $`f_{15}<g_{15}`$ also holds. The same-label adjacencies $`F_1F_2`$ and $`G_2G_3`$ in the merged order rule out strict alternation in either orientation, independently of the Wronskian signs above. All 30 isolating intervals are recorded in [width_interlacing_roots.json](width_interlacing_roots.json); the intervals at the first failure are $`f_2\in(-121/4,-30)`$, $`g_1\in(-119/4,-59/2)`$, and at the second $`f_3\in(-183/16,-91/8)`$, $`g_2\in(-181/16,-45/4)`$, $`g_3\in(-723/128,-361/64)`$, $`f_4\in(-721/128,-45/8)`$.
