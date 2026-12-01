# Repeated residues at a rational base

Let $C=a/b>1$ be in lowest terms with $b>1$, and write $u_i=\lfloor C^i\rfloor$ and $f_i=C^i-u_i$. Fix a modulus $d$, a residue $r$, and an integer $L\ge1$ with $2a^{2L}<d$. The modulus need not be prime.

**Short returns have one rational center.** If there is a pair of occurrences of $r$ separated by at most $L$ indices, there is a rational $z=P/Q$ in lowest terms, with $Q>0$, such that every such pair with gap $g$ satisfies

```math
 u_{i+g}-z=C^g(u_i-z),\qquad f_i+z=C^{-g}(f_{i+g}+z).
```

Indeed let $\Delta_g=a^g-b^g$ and $e=b^g u_{i+g}-a^g u_i=a^g f_i-b^g f_{i+g}$. Then $|e|<a^g$ and $e\equiv-\Delta_g r\bmod d$. For any two short returns with data $(g,e)$ and $(h,e')$, the integer $\Delta_h e-\Delta_g e'$ is divisible by $d$ and has absolute value strictly smaller than $2a^{g+h}\le2a^{2L}<d$. Hence $z=-e/\Delta_g$ is the same for every short return in that residue, even at remote starting times. Substitution proves the identities. Also $|z|\le a/(a-b)$ and $Q$ divides $\Delta_g$ for every realized short gap.

**Two constraints on a cluster.** If occurrences at times $i$ through $i+h$ form a chain with each successive gap at most $L$, compose the identities. Then

```math
 |f_i+z|\le (1+a/(a-b))C^{-h},\qquad b^h\mid (Q u_i-P).
```

The divisibility follows by clearing denominators in $Q u_{i+h}-P=(a/b)^h(Q u_i-P)$. If the chain has $m\ge2$ occurrences, its shortest gap is at most $h/(m-1)$, so $Q<a^{h/(m-1)}$. Thus a window with many occurrences produces a rational approximation to the fractional part at the first occurrence with a denominator controlled by the *shortest* gap and an error controlled by the *whole* span. If $\gcd(d,b)=1$, there is also a coprime factor. From any short gap $g$ define $d'=d/\gcd(d,\Delta_g/Q)$. The defining congruence gives $d'\mid (Q u_i-P)$ for every $i$ in the residue class. Along a chain starting at $i$ we obtain $d'b^h\mid(Q u_i-P)$.

**What this leaves open.** At a fixed modulus and residue one can organize short returns by this rational center. The inverse-cover theorem permits many moduli, and it does not force a long chain at any specified one. Even a single long chain starting late can be compatible with the lower bound for a rational of denominator $b^i Q$. The known theory of fractional parts also distinguishes infinitely many limit points from frequency estimates. [Dubickas](https://arxiv.org/abs/math/0512314) · [Inverse-cover lemma](inverse-cover.md)
