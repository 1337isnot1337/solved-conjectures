# Two limitations of low digit methods

[Constructions](README.md) · [Finite checks](check.py)

These observations apply to the method of controlling a sum by first reducing modulo a shared integer. They give necessary conditions on possible constructions for [issue 1353](https://github.com/1337isnot1337/solved-conjectures/issues/1353). They do not exclude the desired sets.

## A common small projection leaves the same problem upstairs

Let $`q\ge1`$ be an integer and let $`N_i\ge1`$. Suppose $`P_i\subset[1,qN_i]`$ with $`\#P_i\ge\delta\sqrt{qN_i}`$ and with all ordered self and mixed counts at most $G$. Suppose that for every $i$, at least a fraction $`\eta\gt0`$ of $`P_i`$ lies on at most $`D\sqrt q`$ residue classes modulo $q$.

Then there exist $`B_i\subset[1,\lceil N_i\rceil]`$ of size at least $`(\eta\delta/D)\sqrt{N_i}`$ with the same upper bound $G$ on all self and mixed counts. Indeed choose for each $i$ just one of those classes with at least the average number of points. Write them as $`v_i+q(b-1)`$ with $`1\le v_i\le q`$. The resulting values $b$ give $`B_i`$. Every fixed sum between two such sets forces a fixed sum between the original sets.

Thus in Tao's question, concentrating this way modulo an integer comparable to the common base $M$ would already require sets of square-root size and bounded self and mixed counts on the shorter scales comparable to $`R^i`$. A terminal-interval requirement at the bottom does not follow, but each $`B_i+B_i`$ occupies at least $`(\eta\delta/D)^2 N_i/G`$ integers up to $`2\lceil N_i\rceil`$ by counting pairs.

## Many different small projections force large self-counts

Let $`P\subset[1,N]`$ have $`m\ge \delta\sqrt N`$ elements, $`\delta\gt0`$, and put $`G=\max r_P`$. Given integers $`1\le q_1\lt\cdots\lt q_k`$ with $`q_{i+1}\ge\lambda q_i`$ for $`\lambda\gt1`$, write

```math
p_i=\frac{\#\{(x,y)\in P^2:x\ne y,\ q_i\mid x-y\}}{m^2}.
```

Then

```math
\sum_{i=1}^k q_i p_i^2\le
\frac{2G}{\delta^2}\left(1+\frac{2}{\sqrt\lambda-1}\right).
```

In particular suppose a fraction $`\eta_i`$ of the set lies on at most $`D_i\sqrt{q_i}`$ residues modulo $`q_i`$. One has

```math
\sum_i
\left(\frac{\eta_i^2}{D_i}-\frac{\sqrt{q_i}}m\right)_+^2
\le\frac{2G}{\delta^2}\left(1+\frac{2}{\sqrt\lambda-1}\right),
```

where the positive part is $`z_+=\max(z,0)`$. Indeed the collision count including the diagonal is at least $`\eta_i^2m^2/(D_i\sqrt{q_i})`$ by Cauchy–Schwarz. Remove the diagonal before summing.

**Proof.** On the nonzero integers $`|t|\lt N`$ put $`f(t)=\#\{(x,y)\in P^2:x-y=t\}`$ and $`v_i(t)=\sqrt{q_i/(2N)}\,1_{q_i\mid t}`$. By rewriting a difference equality as a sum equality,

```math
\|f\|_2^2 \le \sum_n r_P(n)^2\le Gm^2.
```

Omitting zero is important in the next estimate. Counting common multiples gives

```math
\langle v_i,v_j\rangle\le
\frac{\sqrt{q_iq_j}}{\mathop{\mathrm{lcm}}(q_i,q_j)}
\le\lambda^{-|i-j|/2}.
```

The row sums are at most $`B=1+2/(\sqrt\lambda-1)`$. Hence for any real coefficients $`c_i`$ one has $`\|\sum c_i v_i\|_2^2\le B\sum c_i^2`$ by $`2c_ic_j\le c_i^2+c_j^2`$. Taking $`c_i=\langle f,v_i\rangle=m^2 p_i\sqrt{q_i/(2N)}`$ and applying Cauchy–Schwarz yields $`\sum c_i^2\le B\|f\|_2^2`$. This gives the result since $`N/m^2\le1/\delta^2`$.

### Consequence for close scales

Suppose $`P_i\subset[1,M_i]`$ have size at least $`\delta\sqrt{M_i}`$ for $`M_i=M R^i`$, $`1\le i\le K`$. A uniform cap cannot be proved by a construction that requires the following property of the last set for every earlier scale. For some $`q_i\in[cM_i,CM_i]`$, a fraction $`\eta`$ of $`P_K`$ lies on at most $`D\sqrt{q_i}`$ classes modulo $`q_i`$. Here $`c,C,\delta,\eta,D`$ are fixed positive constants. For all sufficiently large $R$ the moduli grow by at least four and $`\sqrt{q_i}/\#P_K\le\sqrt{C/R}/\delta\le\eta^2/(2D)`$. The second inequality then gives

```math
\max r_{P_K}\ge\frac{\delta^2\eta^4}{24D^2}(K-1).
```

The same estimate applies to any subset of the earlier indices, replacing $`K-1`$ by its size. Different moduli need not divide one another. A different exceptional part of the set may be ignored at each modulus. The hypothesis concerns the distribution of a single set, and does not follow from an upper bound on mixed counts.
