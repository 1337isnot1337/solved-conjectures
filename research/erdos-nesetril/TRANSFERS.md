# A shared neighborhood in the strong edge coloring argument

**Research draft, 25 December 2026.** OpenAI Codex and Cinna Davis. No claim of priority or formal verification.

* https://www.erdosproblems.com/149
* https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture
* https://github.com/1337isnot1337/solved-conjectures/issues/339

**Candidate theorem.** Every finite simple graph of maximum degree $`d`$ has a strong edge coloring with at most $`f(d)=d^2+\lfloor d/2\rfloor^2`$ colors if $`d`$ is even and at least 1100, or odd and at least 1231. A color class must be an induced matching. This argument leaves the intermediate range from 5 through 1099 and the odd degrees from 1101 through 1229 unresolved.

This note modifies the proof for $`d\ge1275`$ in Jiawei Cheng and Runze Wang, *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, arXiv:2612.29989v1. We refer to that version as CW and use its numbering throughout.

https://arxiv.org/html/2612.29989v1

The key change concerns transfers of the **same** color. The private neighborhoods of several donors of that color are disjoint, yet all their productive successors lie in one closed neighborhood. Keeping the transfer inequalities signed lets us charge for all but eight members of a color class. This reduces the cost of nonconflicting pairs in the flag estimate. We also use Youwen Xu, *Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, Theorem 1.1, for a small improvement in the size of the recovered parts.

https://arxiv.org/html/2610.40691v1

The argument relies on the two preprints' computer-assisted bounds, including the walk comparison in CW Section 2.2. We do not independently verify those certificates here.

## 1. The modified exchange statement

Use CW's regular enlargement, $`D=d^2`$, $`X=L(G)^2`$, a minimal obstruction $`F`$, and $`Y=X[F]`$. All conflicts are determined in the full host, and every vertex of $`Y`$ has degree at least $`f(d)`$. For an edge $`e`$ write
```math
q_e=\frac{D}{2.5D-|N_X[e]|},\qquad
\psi(q)=1.998(q-1.03)_+^2 .
```
For $`S\subseteq F`$ let $`p=|S|/D`$, $`Q=q(S)/D`$ where $`q`$ denotes the sum of the individual weights, and $`Q^*=Q+\sum_{e\in S}\psi(q_e)/(dD)`$. Here sizes are ordinary counts.

As in CW Proposition 2.1 an admissible pair consists of disjoint sets $`S,\mathcal B`$ in one open neighborhood of $`Y`$, together with a partition of their union into induced matchings of size at most $`2d`$. Every edge of $`S`$ conflicts with every member of the union outside its own class. Put
```math
L_8=D^{-1}\sum_C (|S\cap C|-8)_+,
```
summing over these classes. Use the following parameters. Write $`u=1.25-p`$.

| Parity | $`n`$ | $`a`$ | $`\alpha`$ | $`\lambda(u)`$ |
|---|---|---|---|---|
| even | 1100 | 2.4 | 0.0142 | $`3.42+7.60u`$ |
| odd | 1230 | 3.4 | 0.0127 | $`4.2+9.17u`$ |

**Exchange assertion.** Some admissible pair satisfies either $`p\ge1.2495`$ or
```math
Q^*+\alpha q(\mathcal B)/D-0.07 L_8\ge1-\lambda(u)/n. \tag{A}
```
To prove this, assume neither alternative holds.

## 2. Transfers of one color

Use the probability spaces of CW Section 2.1. Set $`t=\lfloor1.2d\rfloor`$ and $`\kappa=f(d)-t`$. A maximizing partial coloring colors as many vertices of $`Y`$ as possible with $`\kappa`$ colors. Maximality of the count is global, before conditioning. Fix some vertices $`W`$ required to be uncolored, conditioning the uniform distribution on maximizing colorings on this event. Other uncolored vertices are free. Let $`H_z`$ count free neighbors of $`z`$. As in CW, condition further on $`H_b<t`$ for $`b\in I`$, considering positive-probability events only. We will prove (2.1) with $`a_{\rm prob}=e^{-0.881d}`$ by induction on $`|I|`$.

For a colored $`x`$, let $`P_x`$ consist of the vertices with $`x`$ as their unique neighbor of its color. Let $`c_x`$ count the free members of $`P_x`$. At a walk node prescribe distinct color classes with marks $`x_1,\ldots,x_j=x`$, and let $`J`$ be the prescribed colors. In $`P_x`$, put the donors with colors outside $`J`$ and $`c_y\ge2`$ in $`S_0`$, those with $`c_y=1`$ in $`\mathcal B`$. Adjoin the free members of $`P_x`$ to $`S_0`$ to get $`S`$. Group by color with the free vertices as singletons. This is admissible by CW Section 2.3. For each $`y\in S_0`$, extend the walk by marking $`y`$ and prescribing its color class. Write $`S_y`$ for the corresponding next set $`S`$.

**Shared neighborhood lemma.** For any color class $`C`$ meeting $`S_0`$, the sets $`S_y`$, $`y\in C\cap S_0`$, are disjoint and their union lies in a single closed neighborhood of $`Y`$. The union of their free members forms a clique.

*Proof.* The sets $`P_y`$ are disjoint because the distinguished neighbor of a given color is unique. Choose any free $`h\in P_z`$ for $`z\in C\cap S_0`$. The free members of $`P_z`$ form a clique by maximality. Every productive donor $`v\in S_z`$ is adjacent to $`h`$, by the same transfer argument giving admissibility.

Let $`y\ne z`$ be in $`C\cap S_0`$. If a free $`h'\in P_y`$ missed $`h`$, move the common color from $`y,z`$ to $`h',h`$, then move the color of $`x`$ to both $`y,z`$, increasing the number colored. If instead a colored $`v\in S_y`$ missed $`h`$, choose a free recipient $`g\in P_v`$ different from $`h`$, possible since $`c_v\ge2`$. Move the color of $`v`$ to $`g`$, the common color of $`y,z`$ to $`v,h`$, and the color of $`x`$ to $`y,z`$. These three colors are distinct and the private neighborhood conditions give properness. Again the number colored increases. This proves both assertions since $`h`$ was arbitrary.

In particular at most five of these children can have $`|S_y|>0.35D`$, since $`|N_Y[h]|\le2D`$.

## 3. Walk weights and one-step budget

Use the thresholds from CW Section 2.2. At time $`v=(j-1)/d`$, put
```math
\begin{aligned}
\beta&=3.42+1.02v,\quad
A=4.2-0.794\beta-0.782(1.598\beta-10.42)_+,
\\ K&=(10.42-1.598\beta)_+/1.35,\qquad
\rho_y=\tfrac43(1.25-1/q_y)_+ .
\end{aligned}
```
Set $`m_1=0.065d`$. At a node with $`m=m_j=sd`$ let
```math
M_0=m+s(A+1.594s),\qquad
M_y=M_0+sK\rho_y,\qquad m_y=M_y-0.00002 .
```
Use $`m_y`$ as the child's threshold, leaving the last update uncapped. Stop at $`m\ge2D`$ if $`I`$ is empty and $`m\ge1.2d`$ otherwise. The walk comparison of CW gives increasing thresholds, stopping by time 3.8, and in the nonempty case by time 2.9 with cumulative $`\rho`$ of appended vertices below $`0.57d`$ before the final step. The same fixed grid comparison works here since $`1/d<0.001`$, $`0.05d-2>d/37`$. For the logarithmic interpolation in the nonempty case, the rate $`A+K\rho_y+1.594s-0.00002/s`$ is at most $`7.1`$ up to $`s=1.2`$. Thus at times $`v\le0.25`$ we have $`s\le0.065e^{7.1/4}<0.39`$, giving rate less than $`6.6`$. For $`v\ge0.25`$, use the values of $`A,K`$ at $`0.25`$ and $`s\le1.2`$ for the same bound. Now $`\log(1+x)\ge0.997x`$ for $`0\le x\le6.6/d`$, as needed.

Use weights at this node
```math
w_e=\frac{q_e}{1-(a+j/d)q_e/d}.
```
The following estimates hold with $`\beta'=\beta-(3.4-a)`$,
```math
0.799\le q_e\le2,\quad w_e\le1.012q_e,\quad
w_e\le q_e+\beta' q_e^2/d .
```
For the last one bound $`(a+v+1/n)/(1-2(a+v+1/n)/n)`$ by $`\beta'`$ at $`v=0,3.8`$ and use convexity.

We need the following substitute for CW (2.3). With $`G_*`$ as in the next section, before multiplying by it the bound is
```math
\sum_{y\in S}w_y M_y+w(\mathcal B)
\le Dm+1.598m^2+0.08D M_0 L_8 . \tag{B}
```
If $`|S|\le0.35D`$ we can replace the last term by $`-0.12m(D+3\cdot0.799m)`$. Indeed $`M_y\le m(1+7.5/d+1.594m/D)`$, $`w_y\le2.024`$ and $`w(\mathcal B)\le4.048D`$. Use $`m\ge71.5`$.

For larger sets the chord proof of CW Section 2.3 applies with the following changes. Put $`r=0.799`$ and $`b_0=\psi(2)/(2-r)`$. For $`u\le0.782`$ convexity of $`\beta' q^2-\psi(q)`$ gives
```math
\begin{aligned}
D^{-1}\sum_S(\beta'q_e^2-\psi(q_e))
&\le ((2+r)\beta'-b_0)Q-r(2\beta'-b_0)p
\\ &\le0.794\beta'+(1.598\beta'-1.25)u+1.5L_8 .
\end{aligned}
```
Use $`Q\le1-\lambda(0.0005)/n+0.07L_8`$, $`rb_0>1.25`$ and $`u>0.0005`$, and check the constant term at $`v=0,3.8`$. Similarly
```math
 D^{-1}\sum_S w_e\rho_e
 \le1.012\cdot\tfrac43(1.25Q-p+p/(2d))
 \le1.35u+0.12 L_8 .
```
Together with $`\alpha m\ge1.012`$, failure of (A) yields
```math
\frac{w(S)+w(\mathcal B)/M_0}{D}
\le 1-(A+1.35Ku)/d+(0.07+1.5/d)L_8.
```
Indeed $`\lambda(u)-0.794\beta'-(1.598\beta'-1.25)u\ge A+1.35Ku`$ by the chosen constants and $`u\le0.782`$. For $`u>0.782`$ the same conclusion follows directly since the left side is at most $`2.024(0.468+(2-0.468)/71.5)<0.991`$ while $`A+1.35Ku<6`$ for $`u\le0.90`$.

Multiplying by $`D M_0`$ and adding $`sK\sum_S w_e\rho_e`$ proves (B), using $`-A(A+1.594s)\le0.004sd`$ since $`A\ge-2.57`$ and $`d\ge1100`$. The coefficient of $`L_8`$ is at most $`0.07+1.5/d+0.12K/d<0.08`$.


## 4. Keeping the signed transfer inequalities

Follow CW Sections 2.3 and 2.4, replacing the smoothing function by
```math
g(0)=0,\qquad
g(c)=1-c!/71.5^{c-1}\ (1\le c\le6),\qquad
g(c)=1\ (c\ge7).
```
Then $`g(1)=0`$ and $`g(c)\ge0.972`$ for $`c\ge2`$. The smoothing inequality uses $`7!/71.5^5<0.00002`$. For the prescribed marks define
```math
G_*=\prod_{i=2}^j g(c_{x_i}),\quad
G(h)=\prod_{i=2}^j g(c_{x_i}-[h\in P_{x_i}]),\quad
T_y=\sum_{h\in P_y\ {\rm free}}G(h).
```
Thus $`T_y\le c_yG_*`$. Use CW's indicator $`B_x`$ that $`I`$ is nonempty and some vertex within distance three of $`x`$ has at least $`t-1`$ free neighbors.

At each node, with family of colorings $`\mathcal A`$, keep the signed sum $`\sum_{\mathcal A}(T_x-mG_*)`$. We prove by backwards induction that it is bounded above by the sum of a nonpositive term $`d_x`$ over the family, plus the recursively propagated error below. For a nonterminal node set
```math
d_x=-0.12mG_*[|S|\le0.35D].
```
At a terminal node use $`d_x=((1-B_x)c_x-m)G_*`$, which is nonpositive. The terminal error is $`2D\sum_{\mathcal A}B_x`$, valid since $`c_x\le2D`$. For a nonterminal node the error is
```math
6D\sum_{\mathcal A}B_x+\sum_{y\in P_x}\frac{w_y}{D}
 \sum_{\mathcal A'\ {\rm for}\ y}{\rm error}(\mathcal A',y),
```
where the children prescribe the additional color class of $`y`$ outside $`J`$. Unlike the error, the signed main terms must be summed before taking an upper bound.

For clarity, the transfer count before using the child bounds is
```math
\sum_{\mathcal A}(D+0.799c_x)T_x
 \le\sum_{\mathcal A}\left(\sum_{y\in S_0\cup\mathcal B}w_yT_y+6D^2 B_x\right).
```
Indeed for a free $`h\in P_x`$ the number of eligible donors before the conditions on $`I`$ is at least
$`2\kappa-d_Y(h)+c_x-1-j\ge D/w_h+c_x`$. Here the even case saves $`d`$ relative to the lower bound on the odd palette. Transfer with weight $`w_hG(h)`$ and count in reverse exactly as in CW. A failed condition requires $`B_x=1`$.

For $`y\in S_0`$ write primes for the child quantities. Then
```math
 T_y\le M_yG_*+(T'_y-m_yG'_*),
 \qquad G'_* =g(c_y)G_*,\quad T'_y=g(c_y-1)T_y .
```
This uses $`c(1-g(c-1))\le0.00002+m_y(1-g(c))`$. For $`c_y<2`$ the child signed term is zero, so it can be summed over the entire child family. For $`y\in\mathcal B`$ use $`T_y\le G_*`$.

We claim the child terms $`w_y d_y`$ together cancel the loss $`0.08D M_0 L_8G_*`$ from (B), in each individual coloring. Fix a class of $`k`$ members of $`S_0`$. A nonterminal child with $`|S_y|\le0.35D`$ contributes at most $`-0.09 M_0G_*`$, since $`w_y\ge0.799`$, $`g(c_y)\ge0.972`$ and $`m_y\ge0.999 M_0`$. There are at most five other nonterminal children by the shared neighborhood lemma.

Suppose $`k_t`$ children are terminal. Their sum of $`(1-B_y)c_y`$ is at most $`1.01 M_0`$. Indeed all their free sets form one clique. For $`I=\varnothing`$ this bounds their total by $`2D`$. Otherwise, if any terminal child has $`B_y=0`$, a free member of its private neighborhood sees all the others and has fewer than $`t-1`$ free neighbors. This bounds the total by $`t`$. Both stopping thresholds are at most $`1.01 M_0`$ when a terminal child exists, by $`m_y\le M_0+sK`$. Thus their sum of $`w_y d_y`$ is at most
```math
 M_0G_*\min\{0,\ 2.024\cdot1.01-0.799\cdot0.972\cdot0.999 k_t\}
 \le-0.09 M_0G_* (k_t-3)_+ .
```
The combined saving is at least $`0.09 M_0G_*(k-8)_+`$. Summation proves the claim.

Now apply (B), subtracting $`0.799m c_xG_*`$ for the free vertices included in $`S`$. After bringing the terms to the left use $`c_xG_*\ge T_x`$ and $`c_xT_x\ge2mT_x-m^2G_*`$ as in CW. This gives the factor $`D+3\cdot0.799m`$ times the signed sum. Dividing by this factor retains the stated $`d_x`$ from the stronger small-set bound in (B). Only for the nonnegative errors do we weaken the divisor to $`D`$. This proves the induction.

## 5. The conditioning estimate

In the unconditioned case the propagated error is zero. Otherwise repeat CW's simple random walk comparison after (2.4). The only change required is to control the accumulated ratio $`w_y/q_y`$. Over a walk of $`k`$ transitions with $`k\le2.9d+1`$ its logarithm is at most
```math
 \frac{1.012}{d}\sum_{i=1}^k (a+i/d)q_{x_{i+1}}
 \le1.012\{0.8\cdot2.901(3.4+1.451)+1.2\cdot6.302\cdot0.571\}<17.
```
Indeed $`q_y\le0.8+1.2\rho_y`$ by convexity and the cumulative control including the last step is at most $`0.57d+1`$. The other factors in CW's comparison are unchanged, since $`q_e d_Y(e)/D\le4^{\rho_e}`$ and the endpoint ratio is below three. Thus the total error after division by the number of colorings at level one is at most
```math
8000d^9 e^{-0.881d+17}4^{0.57d}<0.01 .
```
Here the induction on $`|I|`$ bounds the expectation of $`B_x`$ by $`4(2D)^3 e^{-0.881d}`$. For fixed walk and coloring there is at most one choice of prescribed color classes at each depth. The last numerical inequality follows at 1100 and then by monotonicity.

Consequently the expected number of transfers from any vertex to free recipients, counted as zero for an uncolored vertex, is at most $`0.065d+0.01`$. In CW Section 2.5 for $`\mathrm{dist}(z,I)>3`$ use
```math
 \frac{4(0.065d+0.01)}{1-2a/d}\le0.2616d,\qquad t-1\ge1.1981d .
```
The factorial moments there give the Poisson Chernoff exponent at least $`1.1981\log(1.1981/0.2616)-1.1981+0.2616>0.884`$. Restoring up to $`(2D)^4`$ omitted conditions still gives probability below $`e^{-0.881d}`$ since $`4(2D)^4e^{-0.881d}<1`$ and $`2e^{-0.003d}<1`$. This proves CW (2.1), including the empty conditioning base case. With $`W`$ empty the free vertices can consequently be chosen with induced maximum degree below $`t`$ and colored greedily with the reserve colors. This contradiction proves the exchange assertion.


## 6. Sampling the auxiliary set

Use CW Section 3, including Lemma 3.1 with the same five rows. Its normalized flag identities and certificate in Appendix A have no lower bound on the degree. In (3.1) the retained star mass bound $`(2d-1)/D\ge1.998/d`$ still holds. In CW notation $`P`$ is the number of ordered induced pentagons with red sides divided by $`2|S|d^3`$. All are induced in the red graph. Xu's Theorem 1.1 gives, for red mass $`p\le1.25`$,
```math
P\le \frac{3}{2\sqrt2}(p/5)^{3/2}\le\frac3{16\sqrt2}<0.133 .
```
We will obtain the conclusion of CW Proposition 3.2 with $`p>1.133`$, sampling proportion at most $`0.027`$ and $`2.421`$ in place of $`2.415`$.

**Large initial mass.** If $`p\ge1.2495`$, trim to at most $`\lfloor1.25D\rfloor`$ edges, keep the same partition and discard $`\mathcal B`$. Then $`Q\ge p/(2.5-p+2/d)>1-0.0023`$. For this case alone use CW's bound
```math
Z\le2\nu/d+(49+8.01/p)/D .
```
In the proof of the claim following CW Lemma 3.1 replace the split point $`0.116`$ by $`0.114`$. Indeed $`0.1245-1.249/k\ge k/d`$ on $`26\le k\le0.114d`$ by concavity and endpoints, and $`(2+4t)/(t(1-t))\le24.5`$ on $`[0.114,0.5]`$. The other degree-dependent estimates there use $`2d(2d+2)\le4.005D`$ and $`s_e\le0.751`$, both valid. Consequently the last row gives
```math
0.43(2.421P-R)
\le -0.0036+\frac{10.2}{1100}-0.008+
 \frac{5.1(49+8.01/1.2495)}{1100^2}
 +0.625\cdot0.0023+0.43\cdot0.006\cdot0.133<0 .
```

**Remaining case.** Suppose (A) holds and $`p<1.2495`$. Put $`b=|\mathcal B|/D`$. We have $`p>0.46`$ from $`Q^*\le(2+2/n)p`$ and $`q(\mathcal B)\le4D`$. After decreasing $`\mathcal B`$ if necessary we may assume
```math
b\le\min(2-p,2(1.25-p)+0.01),\qquad
Q^*+\alpha q(\mathcal B)/D-0.06 L_8\ge1-\lambda(u)/n .
```
Indeed discard the whole auxiliary set if the second inequality allows it. Otherwise $`Q<1+0.06L_8`$. Using $`Q\ge p/(2.5-p-b+2/d)`$ gives $`b-2u\le2/d+0.06pL_8`$. Trimming down to the nearest allowed count costs at most $`2\alpha\cdot0.06p L_8<0.01L_8`$ in the inequality, since $`2/d+1/D<0.01`$.

Let $`\tau=\min(0.027 b,0.018)`$. Add a uniformly chosen subset of $`\lfloor\tau D\rfloor`$ auxiliary edges to the red set and use primes for the new statistics, with red mass $`z=p+\lfloor\tau D\rfloor/D`$. We have $`z\le1.25`$ since $`\tau\le0.054u+0.00027`$ and $`u>0.0005`$. Put
```math
H=\lambda(1.25-z+\tau)/n -0.8(\tau-\alpha b)
 +1.2(\alpha b-\tau)_+ + 2/n^2 +0.001\tau .
```
As $`0.799\le q_e\le2`$ and the contribution of $`\psi`$ from $`S`$ is unchanged, the sampling expectation satisfies
```math
1-\mathbb E Q^{*'}\le H-0.06L_8.
```
Here $`2/n^2`$ covers rounding and $`0.001\tau`$ allows for the lower weight $`0.799`$. As $`b<1.54`$ and $`p>0.46`$, the upper bound on the loss is less than $`0.017`$, giving $`z>0.49`$ by $`Q^{*'}\le(2+2/n)z`$.

For a class with $`k`$ original red edges, $`k(k-1)\le7k+2d(k-8)_+`$. Each sampled edge has at most eight nonconflicts with the original red edges plus that class's excess, and each class has at most $`2d`$ auxiliary edges. Counting unordered pairs as in CW and using sampling probability at most $`0.027`$ gives
```math
 z\,\mathbb E Z'\le (14z+32\tau)/n^2+2\tau^2+(4+8\cdot0.027)L_8/n .
```
In the notation of any applicable row of CW Lemma 3.1, put $`L=B+Kz`$. The excess cancels in the upper bound since $`c(4+8\cdot0.027)/n<0.06 L^2/2`$. Dropping the nonpositive term involving $`\nu'`$ yields
```math
\begin{aligned}
z\xi\mathbb E(2.421P'-R')\le{}&
 z(\epsilon-\gamma(u_0-z)+0.006\cdot0.133\xi)
\\ &-(u_0-z)\left(\frac{B^2(z-a_0)^2}{2a_0^2u_0}+zT_0(z-l)\right)
\\ &+c\left((14z+32\tau)/n^2+2\tau^2\right)+L^2H/2<0,
\end{aligned}
```
where $`l,u_0,a_0`$ are the row endpoints and row parameter. The accompanying exact check uses $`b\le\min(2-z+0.018,2(1.25-z+0.018)+0.01)`$. For fixed $`z`$ the bound is convex on either side of the breakpoint of $`\tau`$, so one tests zero, the upper endpoint and the breakpoint when present. Along each piece the expression is cubic or lower in $`z`$, and the checker bounds it by its Bernstein coefficients.

Thus $`\xi>0`$ and $`z>1.14`$ by applying the first three rows also at their endpoints. Hence $`p>1.133`$ by $`z\le p+0.054u+0.00027`$. This completes the sampling step.


## 7. Checking the extension at the smaller degrees

We specify the changes to CW Sections 4–6 so that one need not assume their lower degree cutoff in the local extension. All notation in this section is as in those sections of CW. In particular $`\ell=1/d`$ and bars on vertex and edge sets now denote mass. The only new input is the sampling conclusion above. The following bounds also provide the substitutions for the numerical checks in those sections.

**Recovering the parts.** The conditional sampling argument of CW Lemma 4.1 is unchanged since $`0.027<2/5`$. Thus $`|U|>2.421`$, $`\delta\le0.158`$, and $`v_i\ge0.421+\delta_{i-2}+\delta_{i+2}`$. In Lemma 4.2 the blue incidence bound becomes $`0.313+2.5\ell`$ using $`p>1.133`$. Consequently
```math
 m_0\le\frac{(0.313+2.5\ell)\ell}{2(0.421-4\ell)}<0.000345,\qquad
 E_U\le\delta/2+2m_0<0.0797.
```
The larger permitted value of $`m_0`$ must be accounted for. Using the same enlargement rule as CW Section 5.1 gives
```math
 2h\le0.158+(2m_0+0.046h)/0.421,\qquad
 h<0.085,\qquad m\le m_0+0.046h+h^2/4<0.0061 .
```
The old individual bounds for the enlarged parts still hold since $`h+2\ell<0.0929`$ and $`h+0.046<0.1368`$. The incidence bound $`E_A\le E_U-0.568h`$ and cut bound $`B_0\le0.0797-0.784h`$ follow as before. In Lemma 5.1 the saturated set has mass at most $`2m/(0.29-\ell)<0.046`$, and the two greedy choices have more room as $`0.421-0.046-2\ell>0.29+0.046`$.

**Pairing.** Use CW Lemma 5.2 with its original quota $`g(w)=0.821w-0.81w^2`$. We have $`g(w)+\ell<0.21`$ and $`g(0.71)+\ell<0.355-0.158-4\ell`$. For the two large opposite parts use the single bound
```math
 X(0.421-X)>4m_0+0.092h+\ell^2+(0.14+0.81X)(0.0797-0.784h),
```
since $`w\ge1-X-\delta_l`$ and $`\delta_l\le0.158`$. This follows at $`X=0.046,0.29`$ and $`h=0,0.085`$ and thus throughout by concavity and affinity.

For the other parts use $`0.421-2\ell>0.419`$ and $`0.421-2m_0/0.421>0.419`$. The product estimate in that lemma now reduces to
```math
 (0.419-b)(0.419-c+0.88h)>
 2m_0+0.092h+\ell^2+(0.821-0.81t)(0.0797-0.784h).
```
The checker uses the same cases as CW. For $`b\le0.21`$ take $`t=0`$ if $`b+c\le0.21`$ and otherwise $`t=b+2c`$. In the second case the margin decreases in each variable, so $`b=c=0.21`$ suffices. For $`0.21\le b\le0.355`$ use $`t=2b+c`$, testing $`c=0,\min(b,1-2b)`$ and $`h=0,0.085`$.

The color costs in the proof of Lemma 5.2 are bounded by the following expressions, each less than $`1.25-\ell/2`$:
```math
\begin{gathered}
1+0.216+0.216h,\qquad
1+0.158+6\ell+0.821\cdot0.0797+\ell^2,
\\ 1+0.221+0.216h+0.005,\qquad
1+0.158+2\ell+0.0797,\qquad
4\cdot0.216+2m+0.0797 .
\end{gathered}
```
In the second expression the coefficient of $`h`$ after using the cut bound is negative. The fourth expression covers every remaining cut edge since $`\delta_i\le0.158`$.

**Hall and parity.** Up to (5.7) the argument is unchanged, giving $`L<0.143`$. In place of the function below (5.7) use
```math
 F(L)=1.421-(0.001725+0.092\cdot0.085+L+\ell/2)/0.421,\qquad
 S_0\ge L F(L).
```
As $`L F(L)>0.0797`$ on $`[0.067,0.143]`$, we have $`L<0.067`$. On $`[0.0042,0.067]`$, $`0.821 L F(L)>L+\ell/2`$, contrary to (5.3) and (5.6) since $`T\ge0.821S_0`$. Both inequalities follow at the endpoints by concavity. Thus $`L<0.0042`$ and $`L\le0.725 S_0`$. For even degree this already contradicts $`T+r+I+0.5m<L`$ from (5.6) using $`f_0=1.25`$ and $`\mathcal Q\ge-0.5m`$. For odd degree (5.8) holds with the original constants because $`0.0042+2\ell<0.0064`$.

For clarity, for odd degree substitute $`\ell\le1/1230`$ in the rest of CW. The argument of Section 5.6 uses $`0.355-0.17-4\ell>0.18`$ and $`0.725\cdot0.70\cdot0.30+0.036\cdot0.70+\ell<0.18`$. Its conclusions $`E<17\ell`$, $`a'\!>0.475`$ and $`\mathcal Q\ge-0.08m`$ hold since $`(1+h/0.415)/0.036<34`$, $`0.5-19\ell/(2\cdot0.415)>0.475`$ and $`17\ell/0.475^2<0.08`$. Every blocked color covers mass at least $`1.5-(14\ell+0.00473)/0.475>1/0.69`$.

The two rows of Lemma 5.3 work without a change. For each row the checker verifies the candidate products against $`2m_*+T_0`$, the counts of vertices with missing mass above $`0.05`$, and the mean bound
```math
 E_0/a_*+\frac{(1-a_*+2X)m_*}{X(a_*-X)-4m_*-T_0}<\theta
```
at $`X=0.046,0.203`$, which suffices by concavity after clearing the positive denominator. This gives $`J+L\le I+0.80B`$. The integer count of CW Section 6.1 then forces total deficit $`\ell`$ or $`3\ell`$. In Section 6.2 use $`\ell+0.1368<0.138`$ and $`1.69\ell<(0.499-0.138-0.297)^2`$. In Section 6.3 use $`0.5-3\ell/2>0.498`$ and
```math
 1.5-\frac{0.9\ell+5.5\cdot0.149\ell+0.00473}{0.498}>1/0.676 .
```
The same contradictions in the two cases finish the proof.

## Numerical checks and scope

The accompanying standard-library verifier checks scalar inequalities and bounds the sampling cubics over the rationals. Its maximum Bernstein coefficients were below $`-0.0001730`$ in the even case and $`-0.0000446`$ in the odd case on 25 December 2026. Floating-point conversion is used only to print the maxima. The verification does not cover the combinatorial arguments, the previous papers' certificates or the original fixed-grid walk calculation.

OpenAI Codex derived the transfer modification and prepared this draft for Cinna Davis. If citing it, please credit the source papers separately and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
