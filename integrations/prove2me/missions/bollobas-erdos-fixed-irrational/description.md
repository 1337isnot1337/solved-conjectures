On vertices 1 through p join distinct i,j if the fractional part of α(i−j)² is below d. The simultaneous count includes all t passing both tests with i and j. The common-neighbor count drops i and j. The count of paths of length one or two adds the edge indicator to the common-neighbor count. Divide each count by p. Set r=min(d,1−d) and B=r²/2 for r≤1/4, otherwise B=r/2−1/16−r²/2.

For every irrational α, 0<d<1, c>1 and η>0, B is positive and there are arbitrarily large k with p=⌊ck⌋>k and a pair for which all three rates are less than d²−2B/5+η. There are also arbitrarily large k and a pair for which all exceed d²+2B/5−η. For 1<c<(3+√5)/2 there is ε₀>0 with 1/√c+ε₀<1 such that for every irrational α there are arbitrarily large k and a pair at p=⌊ck⌋>k with fewer than k short paths simultaneously for every d≤1/√c+ε₀.

This refutes the proposed fixed-parameter construction and the later uniform estimates printed by Bollobás and Thomason. The deficits disprove the path guarantee. The excesses contradict the upper estimate. Varying α with the order remains possible.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

B. Bollobás and P. Erdős, Remark 2, p. 283, <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=3>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/261ed102a14a9923f6e1e691bb04ddd1ed2f34f4/research/bollobas-erdos-fixed-irrational/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/261ed102a14a9923f6e1e691bb04ddd1ed2f34f4/research/bollobas-erdos-fixed-irrational/REVIEW.md>
