# A parity test using signed powers of two

Use $`q=2^m`$, $`n=q+1`$, $`t=2^j\ge4`$ and $`r,e,U`$ as in the [projective reduction](README.md). All of $`r,r\pm1`$ are units modulo $`n`$.

**Necessary condition.** For every $`m`$-bit mask $`k`$, the number of solutions, **modulo global sign reversal**, of
```math
 r\sum_{i\in k}\epsilon_i 2^i+\sum_{i\notin k}\epsilon_i 2^i
 \equiv0\pmod n,\qquad \epsilon_i\in\{1,-1\}
```
is even. Here $`i\in k`$ means that the bit in position $`i`$ is set.

**Proof.** On unordered inverse pairs $`\{u,u^{-1}\}`$ with $`u\in U\setminus\{1\}`$, consider
```math
 D_r(u)=\frac{u^r+u^{-r}}{u+u^{-1}}\in\mathbb F_q^\times.
```
A fibre of size $`b`$ gives a plane meeting the graph in $`1+2b`$ points, including $`u=1`$. Thus $`b`$ is zero or $`t/2`$, both even. Every power sum of $`D_r`$ on these pairs vanishes in characteristic two. Write its $`k`$-th power as
```math
 (u^r+u^{-r})^k(u+u^{-1})^{q-1-k}.
```
Expanding by binary digits gives one term per sign choice. Opposite signs yield $`u^a+u^{-a}`$, whose sum over pairs equals $`\sum_{u\in U\setminus\{1\}}u^a`$. This is zero if $`n\mid a`$ and one otherwise. The total number $`2^{m-1}`$ of opposite pairs is even, proving the assertion.

Equivalently, the histogram of
```math
 A\ \mathbin{\mathrm{xor}}\ \big((e(A+1)\bmod n)-1\big),
 \qquad 0\le A\lt q/2
```
has only even entries. In fact put $`A=\sum_{\epsilon_i=-1}2^i`$ and $`B=A\mathbin{\mathrm{xor}}k`$. Multiplying the congruence by $`1-e`$ and using $`r(1-e)=-(1+e)`$ gives
```math
 (q-1-2B)-e(q-1-2A)\equiv0\pmod n,
```
or $`B+1\equiv e(A+1)\pmod n`$. Restricting $`A`$ to the lower half selects one global sign. No such mask is empty or full since $`e\pm1`$ are units.

## Reproducible exclusion for small degrees

Compile and run [parity.cpp](parity.cpp) in this directory.

```sh
g++ -O3 -std=c++17 -Wall -Wextra parity.cpp -o /tmp/niho-parity
/tmp/niho-parity
```

One representative $`r`$ per sign is enough, since changing sign conjugates the second graph coordinate. We choose the even one. The code visits all such representatives for even $`4\le m\le24`$ with the three unit conditions. The case $`j=1`$ is already classified by prior work. No nontrivial case with odd $`m`$ or $`m\lt4`$ remains here.

For a nonempty proper mask, write $`M=q-1-k`$. Fix the sign of the least selected bit to be positive. For each possible mask $`a`$ of selected negative bits, the mask $`b`$ of unselected negative bits must satisfy
```math
 2b\equiv M+r(k-2a)\pmod n.
```
There is just one residue to test for containment in $`M`$. The routine `odd` toggles parity for each such hit. Swapping $`k`$ with $`M`$ and $`r`$ with its inverse gives the same test, so the final loop can use the lighter mask.

First the program rejects candidates witnessed by a short list of masks with at most three bits. It counts survivors whose $`e`$ is a signed power of two as already classified, and separates those remaining with $`r`$ a power of two by the [product argument](PRODUCT.md). For the others, it takes possible witnesses from the histogram, visiting $`A`$ by multiplication modulo $`q/2`$ by a fixed odd constant. This only changes their order. A rejection requires an explicitly computed odd count. All products fit signed 64-bit arithmetic, since $`q\le2^{24}`$ and the largest auxiliary multiplier is below $`2^{32}`$.

The homelab run returned the following counts. `power_r` excludes rows already counted in `known_e`. Both counts refer only to those surviving the sparse tests. The program returns failure on any unresolved case.

```text
m candidates sparse_survivors known_e power_r exceptional
4 7 1 1 0 0
6 10 2 1 1 0
8 127 9 3 4 0
10 190 10 1 2 0
12 1666 36 5 7 0
14 2860 34 1 4 0
16 32767 203 7 12 0
18 36040 95 3 7 0
20 431746 724 7 12 0
22 831340 733 1 8 0
24 7998460 3708 13 19 0
```

This test uses a necessary condition. It neither classifies the parity condition alone in all degrees nor proves the general conjecture.
