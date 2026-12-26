## Baek lacing definitions

`Coloring N` assigns a Boolean to every ordered triple of elements of $`\{0,\ldots,N-1\}`$. No symmetry or geometric realizability is required. Only strictly increasing triples are inspected by the subsequent definitions.

`Chain C b m p q` means there exist $`m+1`$ strictly increasing vertices
```math
  p=x_0\lt x_1<\cdots\lt x_m=q
```
such that $`C(x_i,x_{i+1},x_{i+2})=b`$ for every $`0\le i\le m-2`$. Only consecutive triples in the selected sequence are constrained. The selected vertices need not be consecutive in the ambient order.

`Laced C n p q` requires a true chain of $`n-2`$ steps from $`p`$ to $`q`$, together with a true chain of $`a`$ steps from some $`s`$ to $`p`$ and a true chain of $`b`$ steps from $`q`$ to some $`t`$, where
```math
  (a+1)+(b+1)=n-1.
```
For $`n\ge3`$, the middle chain has $`n-1`$ vertices, and the two outer chains together have $`n-1`$ vertices counting their respective endpoints $`p,q`$. Equivalently, $`a+b=n-3`$.

**Endpoints and vacuities.** A zero-step chain is a singleton and forces equal endpoints. A one-step chain requires strictly ordered endpoints. Both cases impose no color conditions. Either outer chain may be a singleton. No color condition connects triples crossing the joins between the three chains. Natural-number subtraction truncates at zero. For $`n<3`$, the outer-chain size equation is impossible. For $`n=3`$, lacing reduces to $`p<q`$.

**Proof status.** Definitions only. No theorem or proof is present.
