# The even equality branches at scaling-entry prime 3

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Continue [the odd equality obstruction](four-prime-scaling-entry-odd-equality.md). Let $p\mid m$ for the reduced ratio $m/n$ (interchange the two entries and denominators otherwise), let $J=mn$, $P=m+n$, and suppose a positive integer seed $t$ coprime to $d$ gives integer $q,r,s$ in the nonconstant balanced branch. Put $G=Jdg$ and suppose $e=v_p(J)=v_p(G)>0$. The odd equality note proves impossibility at 3 for odd $e$. For even $e$ the following leaves only two necessary branches at $p=3$:

- With unit slope $a$, the local roots must have mixed placements. Thus $4\mid e$, $(J/3^e)\equiv1\bmod3$, and $dg\equiv -d^2\bmod3$.
- Otherwise $v_3(a)=e/2$, both roots are in the isolated cluster, and the actual seed value $V_0$ satisfies $v_3(V_0)>3e/2$.

Here the first branch is impossible when $e\equiv2\bmod4$; neither branch is asserted to exist.

**Local setup and negative slope exclusion.** Write $D=t(t+d)$, $K=dB$, and put $I=da^2/g$, $A=PJd a$, $j=v_p(a)$. As in the [entry-prime bound](four-prime-scaling-entry-small-valuation.md), $d,D,q,K$ are units and $K\equiv-D^2/d\bmod p$. The rational seed value $V_0=V(t)$ satisfies $v_p(V_0-nG)=e$; in the following normalizations,
```math
V_0/(PJ)\equiv dg+D,\qquad nG/(PJ)\equiv dg\bmod p.
```
The first congruence follows from $V_0=P(G-dm^2r+PmD)$. At either algebraic root, the close pair has $v(V-nG)=5e/4$, and the isolated root has $v(V)=3e/2$. Let $r$ now denote the number of isolated roots among the two conjugates. The norm at the seed has valuation at least $2e$. The two seed equations are
```math
2V_0=L(1-I)+PG I+A(2t+d),\qquad
K=\frac{g(1-I)}{A^2}(V_0-V)(V_0-\overline V).
```
These identities and the next unit-slope calculation also hold for any odd entry prime $p$.

If $j<0$, the norm must have valuation $2e$, since the coefficient has valuation $-2e$. In the affine equation, use the combination $I(PG-L)$. If $r\ne1$, then $v(PG-L)=e$: its leading coefficient is $(r-1)nG$ relative to valuation $e$. Hence this combined term has valuation $e+2j<e$, below the unscaled trace and the slope term, impossible. If $r=1$, the norm at the seed forces $v_p(V_0)=e$. After dividing its factors by $PJ$, the leading residues are $dg+D$ and $D$. Since $j<0$, the leading term of $g(1-I)$ is $-da^2$. This gives $K\equiv-(dg+D)D/d\bmod p$, contradicting $K\equiv-D^2/d$ because $dg,D$ are units. So $j<0$ does not occur.

**Unit slope.** If $j=0$, then $1-I$ is a unit (otherwise $K$ would not be), and the norm at the seed has valuation $2e$. Let $h=da$, $H=2t+d$, $x=dg/D$, and $b=h^2/D$. The scaled trace has leading residue $(2-r)dg$, and the normalized norm has residue $(dg+D)^rD^{2-r}$. Thus the two seed identities reduce to
```math
2D+r\,dg=(r-1)h^2+hH,\qquad (x-b)(x+1)^r=-b.
```
For $r=0$ the latter gives $x=0$, impossible. For $r=2$, the [same unit-slope algebra as for odd equality](four-prime-scaling-entry-odd-equality.md) gives $a=\pm1$ and the two formulas for $dg$, both impossible at 3. For $r=1$ we get $b=x+1$. At 3 the units $t,t+d,d$ give $t\equiv d\bmod3$, $H\equiv0$, and thus $x=1$ from the affine equation. In particular $dg\equiv D\equiv-d^2\bmod3$. Mixed placements have unequal valuations at the two embeddings, so the field splits at 3; the close-pair distance valuation $5e/4$ must therefore be integral. Also $-G/3^e$ is a square unit. Since $G/3^e=(J/3^e)dg$, this makes $J/3^e\equiv1\bmod3$, as asserted.

**Positive slope valuation at 3.** If $j>0$, the norm has valuation $2e+2j>2e$. Therefore an isolated root occurs and $z=v_p(V_0)>e$. The affine equation forces $L$ to have valuation above $e$, because $I$ has valuation $2j$ and $A$ valuation $e+j$; mixed roots would have trace valuation exactly $e$. Thus both roots are isolated. Their leading units at valuation $3e/2$ are opposites: in $F(V)$ the leading term is $PnG^2 V$, and $F(V)$ and $F(\overline V)$ have opposite values. In particular $v_p(L)>3e/2$. If $z<3e/2$, the norm gives $z=e+j$, and the affine equation forces $H$ a unit, contrary to $H\equiv0\bmod3$. If $z=3e/2$, the norm gives $j\ge e/2$ since both distances have at least that valuation. All three terms of the affine equation then have valuation strictly above $z$ (the slope term uses $3\mid H$), another contradiction. Hence $z>3e/2$, and both distances equal $3e/2$ in valuation. Their sum forces $j=e/2$.

**Exact unit-slope cross-check.** For $p=3,5,7,11,13,17,19,23,29,31$, tested 5,228,560 tuples of nonzero $d,t,a,g$ and $`r\in\{0,1,2\}`$, with $t+d$ nonzero and $dg+D$ nonzero when $r>0$. The two unit equations retained 0, 5,800, and 5,504 respectively for $r=0,1,2$. The four survivors at 3 all had $r=1$, consistent with the algebra above. These are residue tests, not actual extensions.

Higher valuations and the original infinitude conjecture remain open.
