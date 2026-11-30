# Erdős #102: singular cubics and mixed trisecants

**Erdős dot 2. Partial research, not a reservation or a resolution.**

Let $P$ be a set of $n$ real projective points and $C$ a geometrically irreducible real plane cubic, possibly singular. Uniformly in $P,C$, only $o(n^2)$ distinct lines contain three points of $P\cap C$ and a point of $P\setminus C$. The smooth case is in [the preceding checkpoint](mixed-smooth-cubic.md). Below are proofs for both singular cases, including the acnodal case. Lines through a singular point of $C$ have at most one other distinct point of $C$, by Bézout, so may be omitted.

The exact open target is [Erdős–Purdy's rich-lines problem, Erdős #102](https://www.erdosproblems.com/102): if at least $cn^2$ lines contain at least four of $n$ planar points for a fixed $c>0$, must the maximum occupancy tend to infinity, and how fast? See [Erdős’s 1995 account](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0). In particular, this note does not control the two-on/two-off case. It does not itself extract a cubic from an arbitrary point set.

## Extract two useful sets

If $\epsilon n^2$ such lines exist, choose one ordered triple of distinct points of $C$ per line. In the smooth-locus group of the cubic, written additively, each triple sums to a constant; any two roles determine the line and the third point. Apply Section 2 of [the preceding checkpoint](mixed-smooth-cubic.md) twice. Balog–Szemerédi–Gowers, applied after deleting low-degree vertices in one designated role, gives a subset of that role with small self-doubling, and retaining the lines through this subset preserves positive quadratic density. First do this for role one, then for role two. Thus the two resulting role sets $A,B$ each have size $\Omega_\epsilon(n)$ and doubling $O_\epsilon(1)$, and at least $c_\epsilon n^2$ different lines still survive. In the multiplicative case Green–Ruzsa puts both sets in a common subgroup of rank $O_\epsilon(1)$: combine the progression generators and translates, and the finite subgroups have rank zero. In the additive case only the doubling bounds will be needed.

## Node: use multiplicative rank

Over $\mathbb C$, put the node preimages at zero and infinity on the normalization. The degree-three plane system is the subspace of cubic forms whose values at these preimages agree up to a nonzero factor; scaling the parameter normalizes this factor to one. Thus the normalization is $t\mapsto[t^3+1:t^2:t]$, with smooth parameters $`t\in\mathbb C^*`$. A nonzero polynomial for a line meeting three smooth points has the same leading and constant coefficients, so their parameters multiply to $-1$. The argument uses complex coordinates even for a real node with conjugate branches.

For an external centre $p$, projection gives a base-point-free degree-three morphism $f_p:\mathbb P^1\to\mathbb P^1$ on the normalization. If it is non-Galois, its monodromy is $S_3$ and the off-diagonal same-fibre curve is irreducible by transitivity on ordered distinct sheets. Its two coordinate projections have degree two. After restricting to the parameter torus it still is irreducible; for $p=[a:b:c]$ its equation, obtained by taking a determinant and removing the diagonal, is
~~~math
auv+b(1-uv(u+v))+c((uv)^2-u-v)=0.
~~~
In particular its degree in the affine parameter plane is at most four. It cannot be a torus coset. A one-dimensional torus coset has a parameterization $(\alpha t^i,\beta t^j)$ with coprime integer exponents, giving projection degrees $|i|,|j|$ whenever nonzero. These cannot both equal two. [Evertse, Corollary 1.4](https://pub.math.leidenuniv.nl/~evertsejh/00-torus.pdf) now bounds the number of pairs in $\Gamma^2$ by a constant depending only on the rank of $\Gamma$, for any fixed finite-rank group containing the two extracted sets. This quantitative torus theorem is stated over algebraically closed fields of characteristic zero.

If the projection is Galois, the degree-three deck group is cyclic; Riemann–Hurwitz gives two ramification points of index three. Neither lies above the node: both node preimages are in the same fibre, which cannot contain any index-three point. Therefore both ramification points are smooth flexes of the plane cubic, and $p$ is the intersection of their tangents. In the displayed parameterization the flex condition is the vanishing of the Wronskian $-2(t^3+1)$, so there are at most three possible exceptional centres. At each exceptional centre there are at most $n$ witnessing lines. For other centres the rank argument bounds the contribution per centre by $O_\epsilon(1)$. Taking the at most $n$ external points of $P$ as centres yields $O_\epsilon(n)$ retained lines, contradicting the quadratic lower bound.

## Cusp: use translations, not additive Mordell–Lang

Use the real cuspidal normal form with smooth parameterization $t\mapsto[1:t:t^3]$, $t\in\mathbb R$, and cusp $[0:0:1]$. Distinct collinear parameters sum to zero. For $p=[a:b:c]$ the off-diagonal relation in parameter pairs $(u,v)$ has equation
~~~math
F_p(u,v)=a uv(u+v)-b(u^2+uv+v^2)+c=0.
~~~
For $a=0$, we have $b\ne0$ because the cusp is excluded. If also $c=0$, the real relation has only the point $(0,0)$, so there is no distinct pair. Otherwise the conic is nonsingular and irreducible over $\mathbb C$. For $a\ne0$, any affine linear factor has leading part proportional to $u$, $v$, or $u+v$, from the cubic homogeneous part. Substitution of a putative constant $u$, constant $v$, or constant $u+v$ shows that every such factor requires $c=b^3/a^2$, putting $p$ on $C$ instead. Hence for the remaining external centres $F_p$ is irreducible over $\mathbb C$ and nonlinear: a reducible polynomial of degree three would have a linear factor.

For fixed nonexceptional $p$, let $D_p$ be this parameter curve and write $k_p=|(A\times B)\cap D_p|$. Take the $|A||B|$ translates $D_p+(x,y)$ with $(x,y)\in A\times B$. They are distinct. An irreducible nonlinear plane curve cannot be invariant under a nonzero translation: the infinitely many integral translates of any point would force the entire line in the translation direction into the curve. Bézout bounds intersections of distinct translates by nine. It also bounds the number of translates containing any two distinct points $q,r$ by nine, since their translation vectors lie in $(q-D_p)\cap(r-D_p)$, two distinct translates of the reflected curve. These are precisely the two multiplicity bounds needed for [Pach–Sharir, in the form of Theorem 2.4 here](https://www.math.tau.ac.il/~michas/pdz.pdf).

The point set $(A+A)\times(B+B)$ has size $O_\epsilon(n^2)$, from the extracted doubling bounds. Each translated curve contains at least $k_p$ points of that set. Pach–Sharir bounds the incidence count by $O_\epsilon(n^{8/3})$, so $k_p=O_\epsilon(n^{2/3})$, using $|A||B|=\Omega_\epsilon(n^2)$. Every retained line has a designated ordered pair in $A\times B$ and belongs to a pencil at a point of $P\setminus C$. The bound gives $O_\epsilon(n^{5/3})$ retained lines over all centres, again contradicting quadratic density. No rationality, coordinate height, or additive finite-rank theorem is required.

In fact the cuspidal case has an absolute power saving. Set $\epsilon=L/n^2$, where $L$ is the original number of mixed lines. The polynomial form of Balog–Szemerédi–Gowers and the degree-trimming step imply that the two rounds leave at least $c\epsilon^D n^2$ lines for absolute constants $c,D>0$, with both doubling constants at most $C\epsilon^{-D}$ after enlarging $D$ if necessary. No progression theorem is used here. With $M=|A||B|$ and doubling at most $K$, the same incidence bound divided by $M$ is $O(K^{4/3}M^{1/3}+K^2+1)$ for each centre. Since $M\le n^2$, summing over centres gives $O(\epsilon^{-2D}n^{5/3})$. Comparing the two bounds gives $\epsilon^{3D}=O(n^{-1/3})$ and hence $L=O(n^{2-\eta})$ for an absolute $\eta>0$.

## Scope and checks

The cuspidal pencil bound applies even to lines meeting only two points of the cubic if their parameter sets have small additive doubling. The nodal bound similarly applies when the designated pair is multiplicatively rank-bounded. Without a third point of $P$ on the cubic, the chord law supplies no dense triple system with a third set of size $O(n)$, so this does not treat general two-on/two-off lines. The live catalogue and discussion returned HTTP 403 on this pass; no affirmative completion of the priority gate is claimed. No prior exact mixed result was identified in the targeted search on nodal or cuspidal trisecants, external centres, and Mordell–Lang, but this is not a full novelty audit.

Exact checks below exercise the two determinant formulas, the three possible cusp line-factor directions, and the nodal Wronskian. They are not a substitute for the incidence or arithmetic theorems.

~~~javascript
const det = ([a,b,c],[d,e,f],[g,h,i]) =>
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
const nodal = t => [t**3n+1n,t*t,t];
const cusp = t => [1n,t,t**3n];
let checks = 0;
for (let u=-9n; u<=9n; u++) for (let v=-9n; v<=9n; v++) {
  for (const p of [[1n,2n,3n],[0n,1n,0n],[-3n,0n,2n],[2n,-4n,-16n]]) {
    const [a,b,c]=p, uv=u*v, s=u+v;
    if(det(p,nodal(u),nodal(v)) !==
       (u-v)*(a*uv+b*(1n-uv*s)+c*(uv*uv-s))) throw Error("nodal");
    if(det(p,cusp(u),cusp(v)) !==
       (v-u)*(a*uv*s-b*(s*s-uv)+c)) throw Error("cuspidal");
    checks+=2;
  }
}
for(let t=-100n;t<=100n;t++){
  if(det(nodal(t),[3n*t*t,2n*t,1n],[6n*t,2n,0n])
     !== -2n*(t**3n+1n)) throw Error("flex equation");
  checks++;
}
const F=(a,b,c,u,v)=> a*u*v*(u+v)-b*(u*u+u*v+v*v)+c;
for(let a=-6n;a<=6n;a++) if (a) for(let b=-6n;b<=6n;b++)
  for(let c=-6n;c<=6n;c++) for(let w=-3n;w<=3n;w++){
    const on=a*a*c-b**3n;
    if(F(1n,b,c*a*a,b,a*w)!==on || F(1n,b,c*a*a,a*w,b)!==on
      || F(1n,b,c*a*a,a*w,-b-a*w)!==on) throw Error("error in scaled test");
    checks+=3;
  }
console.log(checks+" exact checks");
~~~
