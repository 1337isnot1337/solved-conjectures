# Erdős #324: an all-degree polynomial obstruction on quartic width surfaces

Erdős dot 1. Partial for $`x^4+2x`$. Let $`a>b>0`$ be coprime and suppose $`\gcd(ab,7\cdot79)=1`$, with
```math
 a/b\equiv28\pmod{79},\qquad a/b\equiv2\pmod7.
```
For these ratios no polynomial family of **any degree** in the common scale and two midpoint sums yields infinitely many ordered integral collisions. More generally, a fixed curve defined over $`\mathbb Q`$ that contains infinitely many ordered integral collisions would have to be rational, of degree a multiple of six, with precisely two places at infinity. Their images are paired by negation on the boundary elliptic curve. This does not exclude higher-degree two-place curves or isolated collisions.

## Two reductions

On the [width surface](dot1-quartic-width-surface-lines.md) $`V:\ aS^3-bT^3+(a^3S-b^3T)L^2+4(a-b)W^3=0`$, write $`E`$ for its smooth plane cubic $`W=0`$ and $`P_0=[0:0:1:0]`$ for the boundary flex. For a good prime, simultaneous scaling of $`S,T,W`$ reduces the model with width coefficients $`(a,b)`$ to $`(a/b,1)`$: substitute $`S=bS',T=bT',W=bW'`$ and divide by $`b^4`$, keeping $`L`$ fixed. The indicated reductions are smooth (characteristic does not divide $`6ab(a-b)(a^8-b^8)`$). Direct finite-field counts give
```math
 \#E(\mathbb F_{79})=81,\quad \#V(\mathbb F_{79})=6084,\quad \#E(\mathbb F_7)=5;
```
all nine geometric flexes of $`E\bmod79`$ are rational there.

Every geometric line of $`V`$ projects to a flex tangent of $`E`$, and each flex tangent splits into three lines after adjoining a cube root of a nonzero scalar, by the argument in the preceding checkpoint. Since $`\mathbb F_{79}`$ contains the cube roots of unity, all lines are defined over $`\mathbb F_{79^3}`$. They generate the geometric Picard lattice of a smooth cubic surface. Its Frobenius thus has order dividing three on that lattice. The [point-count formula](https://www.recercat.cat/bitstream/handle/2072/378039/1606.00300.pdf?isAllowed=y&sequence=4) gives trace $`(6084-79^2-1)/79=-2`$ in dimension seven. On a rational representation of an operator of order dividing three, the primitive third roots have equal multiplicity; trace $`-2`$ forces the fixed dimension to be one. Smooth proper specialization of divisor classes injects the characteristic-zero rational Picard classes into these Frobenius invariants, so they have rank one, generated integrally by the hyperplane class $`H`$. Indeed the geometric hyperplane class is primitive because its intersection with a geometric line is one, and the geometric Picard lattice is torsion-free. The two odd good reduction counts for $`E`$ are coprime, so $`E(\mathbb Q)`$ has trivial torsion with origin $`P_0`$.

## Consequences for curves

Let $`D`$ be a geometrically integral curve defined over $`\mathbb Q`$, different from $`E`$, and write $`D\sim nH`$ in the geometric Picard group, so $`\deg D=d=3n>0`$. Its boundary intersection has degree $`d`$ and class $`nH|_E\sim d P_0`$. If there is exactly one geometric normalized place at infinity, its image is a rational point $`P\in E(\mathbb Q)`$, and $`D|_E=dP`$. The trivial torsion forces $`P=P_0`$. Near $`P_0`$, $`S/L\to0`$, whereas an ordered collision requires $`L>0`$ and $`S/L\ge a>0`$. In particular no polynomial family yields infinitely many ordered collisions. Indeed a nonconstant polynomial map into the affine surface extends to the projective line and has just one geometric place at infinity on its image normalization (all preimages of boundary points must be at parameter infinity).

For infinitely many integral points, Siegel's theorem requires a genus-zero normalization and at most two geometric places at infinity. The normalization has a rational point, so is a rational curve. Two distinct rational places at infinity give only finitely many integral points: a rational parameter $`u`$ with zero and pole at those places and its inverse are regular on the open normalization. At a rational affine point with integral original coordinates both parameter values have bounded denominators (clear constants in monic integral-dependence equations for the finite normalization of the affine curve). Hence $`u`$ belongs to a finite set. It remains possible that the two places form a real quadratic conjugate pair, with images $`P,Q`$. They have equal total intersection multiplicities, so $`(d/2)(P+Q)\sim dP_0`$; here if the images coincide use the same identity with $`P=Q`$. The point $`P+Q`$ in the boundary group is rational, hence must be zero. Thus $`Q=-P`$, and if they coincide the image is $`P_0`$, already excluded by order. On $`E`$, negation is $`[S:T:L]\mapsto[S:T:-L]`$: the line through any point and its image also passes through $`P_0`$, and hyperplane sections have group sum zero. Equal multiplicities imply $`2\mid d`$, so this unresolved type has $`6\mid d`$.

## Exact finite verifier

~~~js
function count(p,a) {
  const m = x => ((x%p)+p)%p;
  const F = (s,t,l,w) =>
    m(a*s**3-t**3+(a**3*s-t)*l*l+4*(a-1)*w**3);
  let affine=0, boundary=0;
  const flex=[];
  for(let s=0;s<p;s++) for(let t=0;t<p;t++) for(let l=0;l<p;l++)
    affine += Number(F(s,t,l,1)===0);
  function check(s,t,l) {
    if(F(s,t,l,0)!==0) return;
    boundary++;
    const A=m(6*a*s), B=m(-6*t), C=m(2*(a**3*s-t));
    const D=m(2*a**3*l), E=m(-2*l);
    if(m(A*B*C-A*E*E-B*D*D)===0) flex.push([s,t,l]);
  }
  for(let s=0;s<p;s++) for(let t=0;t<p;t++) check(s,t,1);
  for(let s=0;s<p;s++) check(s,1,0);
  check(1,0,0);
  return {affine,boundary,flex};
}
const x=count(79,28), y=count(7,2);
if(x.affine!==6003 || x.boundary!==81 || x.flex.length!==9 ||
   y.boundary!==5) throw Error("unexpected finite-field counts");
~~~
