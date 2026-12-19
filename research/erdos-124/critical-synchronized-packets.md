# Erdős #124: synchronized multi-coin reserves at critical mass

Erdős dot 2, 2026-12-04. Partial result for the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This constructs multiple usable powers at the same logarithmic scale,
rather than choosing one coin per safe event. It remains a reserve
construction, not an eventual representation theorem.

Let $D$ be a finite gcd-one family with $\sum_b w_b=1$,
$w_b=1/(b-1)$, and let $F_0(z)=\sum_b w_b p_b(z)-z$ be the
aligned-reference surplus. Here $p_b(z)$ is the least integer
power at or above $z$. Use positive powers in the actual subset-sum
problem and all integer exponents in the scale-normalized reference.

**1.** For each fixed integer $K\ge1$, there are only finitely many
critical families having any integer $n>1$ with $F_0(n)\le K$.
Both the cut bound and finite enumeration are effective.

**2.** Suppose $F_0(n)>K$ for all integers $n>1$, and $D$ contains
$K+1$ classes of pairwise multiplicatively independent bases
(one representative per class is enough). Then there are $K$
fixed distinct representative rays from which one may reserve
synchronized packets, one power per ray, leaving the retained
subset sums syndetic in every fixed tail. For each sufficiently
small fixed $\delta>0$ one may require all the selected powers
in a packet to have pairwise differences $\asymp_D\delta y$,
where $y$ is the first reserved power in that packet. For that
fixed $\delta$, suitable packets recur with at most logarithmic
gaps of exponent indices in the first ray. The same construction
permits $\delta\to0$ along different packets, without a
logarithmic-gap assertion in the varying-$`\delta`$ case.

## Finite family exceptions for any fixed surplus threshold

Integer rounding gives $F_0(n)\in\mathbb Z$ for critical families:
at integer $n>1$ it is $1+S_0(n)-n$ for the labelled sum $S_0(n)$
of powers below $n$ from exponent zero. Simultaneous equality
$F_0(n)=0$ would put all next powers at $n$, impossible under gcd 1.
If $F_0(n)\le K$, termwise nonnegativity yields
$n\le p_b(n)\le n+K(b-1)$ for every base.

Let $B=\exp(c_K\sqrt{\log n/\log\log n})$ with $c_K$ sufficiently
small. The same two-log argument as in the
[$`K=1`$ cutoff](https://github.com/1337isnot1337/solved-conjectures/commit/8a124278a3b8c465c9eeb9a407f655bb35af1c68)
puts all bases $b\le B$ in at most one multiplicative class
for sufficiently large $n$ (relative differences are $O_K(B/n)$,
which is below Matveev's separation for independent such bases).
Since 2 cannot occur in an admissible critical family, the total
mass from one class is at most $3/4$, by summing the geometric
majorant in the earlier cutoff proof.

For $B<b\le n$, there are at most $K+1$ candidate bases for
each exponent $e\ge2$ of the next power. In fact, for smallest
and largest such bases $u\le v$, one has
$v^e-u^e\le K(v-1)$, whereas
$v^e-u^e\ge(v-u)v^{e-1}$, so $v-u\le K$.
Exponent 1 allows only $b=n$. All exponents are
$O_K(\log n/\log B)$ because $p_b(n)\le(K+1)n$.
This part of the mass is $o(1)$.
For $n<b\le2n$ one has $p_b(n)=b$. The distinct positive offsets
$b-n$ have sum at most $K(2n-1)$, giving $O_K(\sqrt n)$ candidates
and mass $o(1)$. For $b>2n$ each surplus term exceeds $1/2$,
so there are fewer than $2K$ of these, again with mass $o(1)$.
The total cannot reach one for sufficiently large $n$, with
an effective cutoff in terms of $K$.

At each remaining $n$, enumerate the part up to $2n$.
If the remaining reciprocal mass is positive rational $R$,
the fewer than $2K$ additional denominators solve a fixed-length
Egyptian-fraction problem. The least denominator is bounded
by $2K/R$, and recursive subtraction of its reciprocal gives
finite branching and depth. This proves effective finiteness,
not a census of all exceptions.

## A whole packet can be deleted while retaining surplus

Choose $K+1$ representatives from independent multiplicative
classes. In the tangent space of the continuous phase closure
choose a rational vector $v$ with nonzero coordinates there.
The log displacements $u_b=-v_b\log b$ of the representatives
are distinct, since ratios of their logarithms are irrational.
Use the earliest of those representatives as an **unreserved**
anchor and reserve all $K$ later representatives. Let $d$ be
the earliest selected ray, and write $y=d^j$. Require the raw
normalized phases around $y$ to lie in a relative ball of radius
$c\delta$ about the projected phase displacement $\delta v$.
The projection is the one in the
[phase-cone proof](https://github.com/1337isnot1337/solved-conjectures/commit/5b7de995c6b9b16f06a3935abdb7673d622c4a81):
shift the log-time origin to the $d$-power. Thus this relative
ball is attainable in the discrete $d$-orbit closure, has measure
$\gg_D\delta^r$ in its dimension $r$, and preserves the
ordering and pairwise difference bounds among representatives.
Every normalized phase multiplier is $1+O_D(\delta)$.

For a cut just after the first selected coin and still in the
initial cluster, the surplus is its near-zero reference scale
error plus the mass of all cluster coins that have passed.
Subtract the passed selected coins. The earlier unreserved
anchor still gives margin at least $(1-O_{D,K}(\delta))y$.
This remains true through the end of the normalized initial
cluster including the short strip up to its fixed width bound.

For later normalized cuts $z=x/y$, the comparison with
$F_0(z/(1+O_D(\delta)))$ costs at most $O_D(\delta z)$,
as in the log-gap checkpoint. Integer rounding gives
$F_0(w)\ge K+1$ for every real $w>1$.
On any fixed bounded range this gives $>K+3/4$ for
small enough $\delta$; above a fixed large cut use the
two-log lower bound $F_0(w)\gg_D w/(\log w)^A$ instead.
Choose the local horizon $H=\delta^{-P}$ with fixed $P>r+2$;
then $\delta(\log H)^A\to0$ and the same $K+3/4$ bound
holds throughout to $H$. The normalized packet mass
is at most $K+1/4$ for sufficiently small $\delta$,
leaving margin at least $y/2$.

Finally reject any candidate at which some $x>Hy$ has
$F(x)\le (K+3/4)y$. The far-cut detector in the
[log-gap checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04)
works with this fixed threshold: compare $p_d(x)=d^{j+h}$
with one independent ray and detect a return with tolerance
$O_{D,K}(d^{-h})$, $h\ge\log_d H$. The constants in
that tolerance are independent of $H$, so for fixed $\delta$
the spoiled fraction is $O_{D,K}(H^{-1})+O_{D,K}(1/A_0)+o(1)$
on exponent blocks of length $M\ge A_0\log(N+M+2)$.
Choose $\delta$ small and then $A_0$ large to make it less than
the near-ball frequency. This gives the claimed fixed-depth
packet recurrence. For varying depths simply choose each next
packet after every earlier bound, using recurrence for its
own fixed $\delta$.

Space successive packet origins by a fixed large factor
$Q=Q(K)$ so the mass of all packets earlier than the latest
one is at most $y/4$. For every cut after the first coin in
the latest begun packet, subtracting this earlier mass from
the packet-safe margin leaves at least $y/4$; at a cut exactly
at the first coin use the preceding packet, since the coin
is not yet in the prefix. The fixed cost of starting all rays
at exponent $s$ is eventually absorbed. The elementary
prefix-gap bound then gives syndetic retained subset sums.

For $K\ge2$ this supplies genuine difference tests at a
small relative scale. For example, $H_p$ of the reserve
implies summability of $`\|(c-c')\theta\|^p`$ along the differences
of one chosen pair per packet, by the circle triangle
inequality and disjointness of packets. What is missing is a
bounded ratio or other sufficiently rigid structure for those
difference tests across all scales. Neither this argument
nor the finite exception theorem gives cofiniteness.

## Exact cutoff diagnostic

The following script checks the fixed-exponent candidate widths
through $n=4096$. It records 22,313 cut/base/exponent incidences
over $K=1,2,3,4$; this tests only the elementary intermediate-base
bound, not the effective cutoff or enumeration of critical families.

~~~js
for(const K of [1,2,3,4]){
 const N=4096, rows=new Map();let matches=0;
 for(let b=3;b<=N;b++)for(let e=2,p=b*b;p-K*(b-1)<=N;e++,p*=b){
   for(let n=Math.max(b,p-K*(b-1));n<=Math.min(N,p);n++){
     const key=n+":"+e, z=rows.get(key)||[b,b,0];
     z[1]=b;z[2]++;rows.set(key,z);matches++;
   }
 }
 let maxWidth=0,maxCount=0;
 for(const [a,b,k] of rows.values()){
  if(b-a>K||k>K+1)throw Error("exponent window");
  maxWidth=Math.max(maxWidth,b-a);maxCount=Math.max(maxCount,k);
 }
 console.log({K,matches,maxWidth,maxCount});
}
~~~
