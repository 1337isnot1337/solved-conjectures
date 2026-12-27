At site i ≥ 0 start white independently with probability uᵢ. In a simultaneous update each site independently copies the old colour to its right with probability q, takes white if either old colour is white with probability p − q, and retains its colour with probability 1 − p, where 0 < q < p ≤ 1. Count changes at site zero through t updates. Set ρ = (p − q)/(p(1 − q)). In an independent sample mark site i with probability ρuᵢ. For successive marked sites i < j weight the pair by the chance that the (i + 1)st q-success strictly precedes the jth p-success in two independent sequences. W(t) is the expected sum of these weights for 1 ≤ i ≤ t.

For each profile, almost surely the number of changes diverges exactly when W(t) diverges, in which case it is asymptotic to 2W(t). Otherwise the eventual colour is white exactly when ∑uᵢ diverges. Put A = 1/(ρ log(p/q)). If i uᵢ = a log log i + c log log log i + O(1) with a > 0, divergence holds exactly when a < A or a = A and c ≤ 2A.

The criterion covers arbitrary deterministic colourings by taking probabilities zero or one. It addresses the one-sided question and distinguishes strict arrival times from ties.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Ney, Some Problems on Random Intervals and Annihilating Particles (1974), Question 2′, pp. 829–830, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=2>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-ney-random-intervals/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/d67fdbea548d6ab237da549b0e90841d5b187412/research/erdos-ney-random-intervals/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/d67fdbea548d6ab237da549b0e90841d5b187412/research/erdos-ney-random-intervals/REVIEW.md>
