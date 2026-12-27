Use n points in the Euclidean plane with no three collinear. Count each vertex and unordered pair of other points once. For each angle α in (0,π) radians take separate minima of the counts strictly greater than α and strictly less than α, then divide each by 3 times the binomial coefficient (n choose 3).

For every n ≥ 3 the two minima are attained. For each fixed α the fractions converge as n increases, with limits F(α) for the greater angles and G(α) for the smaller ones. There are common positive constants c,C such that, for 0 < ε < π/3, F(π−ε) lies between c·4^(−π/ε) and C·4^(−π/ε), and G(ε) lies between cε and Cε.

The two rates answer §9(iii). The proof adapts the doubling construction of Erdős and Füredi and explains the conflict with Theorem 6 as printed in radians.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

J. H. Conway, H. T. Croft, P. Erdős and M. J. T. Guy, On the distribution of values of angles determined by coplanar points, §9(iii), <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=7>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-croft-erdos-guy-angle-distribution/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/f6d18a80a816bab4cbe2b99b38c432ffdf0fdf90/research/conway-croft-erdos-guy-angle-distribution/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/f6d18a80a816bab4cbe2b99b38c432ffdf0fdf90/research/conway-croft-erdos-guy-angle-distribution/REVIEW.md>
