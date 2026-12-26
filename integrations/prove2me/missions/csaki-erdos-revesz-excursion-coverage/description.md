For the fair simple random walk from zero, let C(n) be the length covered by the f(n) longest excursions through time n, including the unfinished final piece. Ties count with multiplicity. For k≥1, the occupied cells are the distinct pairs (k,⌊k log n⌋) with n≥1 and f(n)=k. Put mⱼ=min{f(n) : n≥1, ⌊log n⌋=j}. Define L(t)=∫₀¹exp(−t/u²) du, U(s)=∫₁^∞(exp(s/v²)−1) dv and ρ(x)=inf L(sx/(1−x))/(1−U(s)) over s>0 with U(s)<1.

For each deterministic f from natural numbers to natural numbers and each x>0, almost surely C(n)≥(1−x)n eventually if and only if either x≥1 or both f is eventually positive and the sum of ρ(x)^k/√k over occupied cells converges. On the same probability-one event, C(n)/n tends to one exactly when ∑ⱼ exp(−c mⱼ) converges for every c>0.

Question 1 includes the exact eventual inequality even at the critical rate. The second test answers Question 2 and also follows from earlier results of Hu and Shi and of Csáki and Hu. The probability-one event is for each fixed schedule and tolerance.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

E. Csáki, P. Erdős and P. Révész, Questions 1 and 2, p. 367, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/995f8276178759c99f69f8b4159e2d9f748a5aab/research/csaki-erdos-revesz-excursion-coverage/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/995f8276178759c99f69f8b4159e2d9f748a5aab/research/csaki-erdos-revesz-excursion-coverage/REVIEW.md>
