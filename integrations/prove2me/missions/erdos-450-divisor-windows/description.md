A positive integer is marked if it has an integer divisor strictly between n and 2n. Count marked integers strictly between x and x+y and divide by y. Let Dₙ(y) be the supremum over all nonnegative integer starts x, and Y(n,ε) the least positive integral length from which Dₙ(y) stays at most ε at every integer length. Put H=min(n,y/n), δ=1−(1+log log 2)/log 2, F(H)=(log H)^(−δ)(log log H)^(−3/2) and U(ε)=ε^(−1/δ)(log(1/ε))^(−3/(2δ)).

For positive integers n,y and all sufficiently large H, the open density at zero is at least cF(H) and Dₙ(y) is at most CF(H). The same upper bound holds in (x,x+y] for every nonnegative real x. There are absolute positive a,b such that for every sufficiently small ε>0 and all sufficiently large n depending on ε, the threshold Y(n,ε) exists and aU(ε) ≤ log(Y(n,ε)/n) ≤ bU(ε).

The threshold refers to all later integer lengths with unrestricted nonnegative integer start. The proof for the upper estimate also permits nonnegative real starts and a closed right endpoint. These quantitative bounds leave the exact threshold and the leading constant undetermined.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

Erdős and Graham, Old and New Problems and Results in Combinatorial Number Theory, p. 89, Erdős 450, <https://www.erdosproblems.com/450>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-450-divisor-windows/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/945de8abb26e69a569b2fad8361c7657ef2333f2/research/erdos-450/UNIFORM-WINDOW-ORDER.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/945de8abb26e69a569b2fad8361c7657ef2333f2/research/erdos-450/REVIEW.md>
