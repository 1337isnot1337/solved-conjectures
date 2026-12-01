# Two fixed dilation tests suffice for coalescence

Write $n\sim m$ when the forward orbits of $n$ and $m$ under $h(x)=x+\tau(x)$ intersect. The full Erdős–Graham conjecture is equivalent to the conjunction
```math
 n\sim 2n\quad\hbox{and}\quad n\sim3n\qquad(n\ge1).
```
In the second test it suffices to use odd $n$. The substantive implication is an unconditional statement about a larger graph: adding the doubling and tripling edges to the undirected graph of $h$ makes it connected. The proof gives a descent using at most one divisor step per stage. It does not establish either dilation test for arbitrary starts. [Original problem](https://www.erdosproblems.com/414) · [Orbit intersection and graph connectivity, Li, Lemma 2.1](https://arxiv.org/abs/2606.17926)

## The arithmetic descent

In the larger graph take $n>1$. If $2\mid n$ or $3\mid n$, divide by either available prime and descend. Otherwise write $t=\tau(n)$ and $f=v_2(t)$. Seek a scale $s$ composed only of 2 and 3 and a prime $`p\in\{2,3\}`$ such that $h(sn)=spm$ for some $m<n$. The allowed edges give the path from $n$ to $sn$, then to $h(sn)$, then to $m$ by successive divisions. Since $(s,n)=1$, the normalized step is $d=\tau(s)t/s$.

- If $f$ is even, use $s=2^f$. Then $d=(f+1)t/2^f$ is an odd integer. Hence $n+d$ is even and $p=2$ works.
- If $f$ is odd and $`3\mid t`$, use $s=3\cdot2^{f+1}$. Now $d=(f+2)t/(3\cdot2^f)$ is an odd integer. Again take $p=2$.
- If $f$ is odd and $3\nmid t$, use $s=1$ or $s=8$. These give $d=t$ or $d=t/2$. The two increments are opposite nonzero residues modulo 3. As $3\nmid n$, one choice makes $3\mid n+d$. Take $p=3$.

In each case $0<d\le t<n$, using $\tau(s)\le s$ and $n\ge5$. Thus $m=(n+d)/p<n$. Induction joins every vertex to 1. If every dilation edge joins two intersecting orbits, transitivity transfers this conclusion to the original graph. Conversely, connectedness of the original graph gives both tests. When all doubling tests hold, writing $n=2^a u$ with $u$ odd gives $n\sim u$ and $3n\sim3u$, proving the statement about odd inputs for tripling.

## Location and size of the descent

Each stage beginning at $n$ ends at height at most $(n+\tau(n))/2$, including when the stage is a single division. Since $\tau(n)\le 2\sqrt n$, reaching 1 takes $O(\log(2n))$ stages. All intermediate vertices of any one stage are at most $6\tau(n)(n+\tau(n))$ because each listed $s\le6t$ and the largest vertex in the lifted step is $s(n+d)$. In particular if $D(X)=\max_{m\le X}\tau(m)$, tests with both endpoints at most $6D(X)(X+D(X))$ suffice to certify $[1,X]$ once each such test has an actual orbit-intersection witness.

If $n$ is the least start outside the component of 1, this stage produces a failed doubling or tripling test with both endpoints between $n/3$ and $6\tau(n)(n+\tau(n))$. Indeed the descent ends below $n$ and an $h$-edge always joins equal components. Some dilation edge of the stage must change component. The conclusion applies to the actual infinite orbit equivalence, regardless of how long a merger would take.

As a check, trial factorization of each lifted input $sn$ independently verified that $h(sn)/(sp)$ was integral and strictly below $n$ for all 33,332 inputs $`1<n\le100000`$ coprime to 6. There were 16,239 cases with even $f$, 1,526 cases with odd $f$ with $`3\mid t`$, and 7,795 direct and 7,772 lifted choices in the final case. Inputs sharing a factor with 6 use direct division.

For odd $u$, the doubling test has a further exact interpretation. Up to and including the first odd square on the orbit of $u$, its double follows the orbit of $2u$, by $h(2v)=2h(v)$ for odd $v$. If the odd square $a$ is reached, $u\sim2u$ holds exactly when $a\sim2a$. If no such square is reached, the two paths stay in opposite parity classes forever. An argument for universal doubling must therefore resolve odd-square escape as well as the remaining merger at the gate. [First-square basins](odd-first-square-basins.md)
