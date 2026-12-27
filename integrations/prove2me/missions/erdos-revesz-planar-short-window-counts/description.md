For simple symmetric planar walk from zero let F count distinct new sites at times n < j ≤ n+m, excluding sites visited through n, and let R be the number of distinct sites at times n through n+m. Set H = log n, L = log m, A = L²/H, U = F/R, V = π times the number of visits to the endpoint through time n including time zero, E = V/H and D = log(R/max(F,1)).

For every pair of deterministic integer sequences n,m tending to infinity with L/H tending to zero, E tends in law to an exponential X of mean one, and log(1+F)/L differs from the positive part of 1−E/A by a quantity tending to zero in probability. For m = floor(exp(u√H)), the difference between log(1+F)/√H and the positive part of u−E/u tends to zero in probability uniformly on compact subintervals of u > 0. The limiting distribution function of log(1+F)/L at x > 0 is exp(−u² max(1−x,0)). Uniformly for t bounded away from zero, P(U ≥ exp(−t)) is asymptotic to 1−exp(−min(t,L)L/H). The probability F > 0 is asymptotic to 1−exp(−A). For p > 0, the moments of U and F are asymptotic to L/(pH) and (πm/L)^p L/(pH), respectively. As A tends to zero, log F/L given F > 0 tends to the uniform law on [0,1]. If A tends to a positive finite a, the events F = 0 and E > a agree with probability tending to one. As A tends to infinity, LD/H−E tends to zero in probability and (E,√(L/H)(D−V/L)) tends in law to (X,√(2X) Z) with Z an independent standard normal.

This treats the count in Question 19(i), taking the stated duration to be the window length. The parenthetical endpoint in the original paper conflicts with that reading. The other questions about the path remain separate.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Problems and Results on Random Walks (1987), Question 19, first part, p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/9b43102248c15110742b9040e33439765bf3d091/research/erdos-revesz-planar-short-windows/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/9b43102248c15110742b9040e33439765bf3d091/research/erdos-revesz-planar-short-windows/REVIEW.md>
