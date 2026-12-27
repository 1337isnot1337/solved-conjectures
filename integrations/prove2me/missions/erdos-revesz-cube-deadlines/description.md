Let g be the expected total number of visits to zero, including time zero. Set A(s) equal to 2g times the infimum of the integral of |∇f|²/(2d)+sf² over compactly supported continuously differentiable f equal to one on the closed unit cube of radius one. Put a₀=2g·2^d and b(n)=((d−2) log n/(A(0) log log n))^(1/(d−2)).

For every integer d ≥ 3 the logarithmic cost at speed r^(d−2) log r of covering the radius r cube within time asymptotic to α r^d log r is sup over s ≥ 0 of A(s)−sα. It is infinite for 0 < α ≤ a₀. Above a₀ the continuous rate decreases strictly to A(0), attaining that value at finite α exactly in d ≥ 5 at and beyond the supremum of (A(s)−A(0))/s over s > 0. The upper probability estimate is uniform in the start and the lower estimate holds at the origin. An unrestricted or asymptotically longer deadline has rate A(0). Almost surely for all windows of duration asymptotic to β b(n)^d log b(n), β > 0, the largest covered radius divided by b(n) tends to the unique u > 0 with a₀u^d < β and u^(d−2) I(β/u^d) = A(0), where I is the finite rate. The ratio tends to one for asymptotically longer windows. Every tied centre has escape exponent 1/2 in both regimes.

The proof treats individual cubes and intervals with both endpoints among times 1 through n. The duration counts steps. It includes the monotonicity and saturation of the window curve.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Problems and Results on Random Walks (1987), Question 17(b), pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/b2825c1d7363270a2db38f96f2d39856debea0dd/research/erdos-revesz-covered-cube-centres/DEADLINE.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/b2825c1d7363270a2db38f96f2d39856debea0dd/research/erdos-revesz-covered-cube-centres/REVIEW.md>
