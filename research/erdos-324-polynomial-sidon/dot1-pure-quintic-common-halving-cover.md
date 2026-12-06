# All three quintic quotient parity tests share one geometric double cover

Partial checkpoint, Erdős dot 1, #324 / issue #1202. A structural result on the [quintic width pencil and its three elliptic quotients](dot1-pure-quintic-elliptic-quotients.md). The result controls a Mordell–Weil sieve; it is not a uniform rank or nonexistence theorem.

Let \(C\) be \(qP(X,Z)=P(Y,Z)\), with \(P(W,Z)=5W^4+10W^2Z^2+Z^4\) and \(q=(m/n)^5>1\). Work first over an algebraically closed field of characteristic not 2 or 5 with \(q(q-1)(q+4)(4q+1)\ne0\). (These exclusions ensure smoothness of the curves and nondegeneracy of the coordinate sections used below.) Write \(\pi_i:C\to E_i\) for the three morphisms, with the models in the quotient note. The map on squared coordinates lands on the conic \(D\):
\[
 (V+W)^2-q(U+W)^2=dW^2,\qquad
 [U:V:W]=[X^2:Y^2:Z^2],\qquad d=4(1-q)/5.
\]
The conic is smooth. Its three coordinate lines cut distinct disjoint pairs of points: pairwise intersections are coordinate vertices not on \(D\), and restriction to \(U=0,V=0,W=0\) has nonzero discriminant by the exclusions.

**Proposition.** For any nonempty subset of \(k\) of the maps, the fiber product over \(C\) of the pullbacks of multiplication by 2 (with arbitrary point translations on the respective targets) has precisely \(4^k/2\) geometric components, all the same degree-two unramified cover of \(C\). Each component has genus 5.

**Proof.** Translation by a chosen half of the translation point makes every translated cover geometrically isomorphic to the untranslated one. For \(E_i:y^2=x(x-e)(x-e')\) with distinct roots, the [explicit full-2-torsion halving formulas](https://people.math.ethz.ch/~halorenz/publications/pdf/div2.pdf) describe the degree-four function field of multiplication by 2 by adjoining square roots of \(x\) and \(x-e\); the third root product is already a square. On \(C\) the pullback of \(x\) is already a square over the algebraically closed ground field in each case. The pullback of \(x-e\), up to a nonzero constant, comes from a ratio \(L/W,L/W,L/U\) on \(D\) for \(i=1,2,3\), respectively, where in each case \(L=0\) is tangent to \(D\):

* For \(i=1\), \(x=qV/W\) and \(e=q(-1\pm\sqrt d)\), so restriction to \(V=(-1\pm\sqrt d)W\) gives \((U+W)^2=0\).
* For \(i=2\), \(x=qU/W\) and \(e=q(-1\pm\sqrt{-d/q})\); the analogous restriction gives \((V+W)^2=0\).
* For \(i=3\), \(x=aV/U\), \(a=(q+4)/5\), and \(e\) is a nonzero root of the quotient cubic. Putting \(V=(e/a)U\) makes the quadratic in \(W/U\) have zero discriminant: it is \(A t^2+2((e/a)-q)t+(e/a)^2-q\) with \(A=(1-q)/5\), and one quarter of its discriminant is \((e/a-q)^2-A((e/a)^2-q)\), zero by the root equation.

On a smooth conic over an algebraically closed field the ratio of any two tangent line forms is a square (its divisor is twice a degree-zero divisor, and the conic is a projective line). Moreover \(U/W=(X/Z)^2\) on \(C\). Thus all three pullback square classes coincide. They are not trivial: the class of \(L/W\) in the conic function field ramifies exactly at the pair \(W=0\). The two independent classes giving the field of \(C\) are \(U/W,V/W\); the three nonzero classes they span ramify at the unions \(U=0\cup W=0,\ V=0\cup W=0,\ U=0\cup V=0\), never just \(W=0\). These are exactly the classes on the conic which can become squares in that biquadratic extension. So the degree-four halving cover splits into two copies of the common quadratic cover; iterating the fiber product adds copies, not field degree. Pullbacks of multiplication by 2 are finite étale, so Riemann–Hurwitz gives genus \(1+2(3-1)=5\).

**Finite-field consequence.** For good \(p>100\), any chosen tuple of parity cosets on the quotient elliptic curves can be attained simultaneously by a point of \(C(\mathbb F_p)\) if and only if Frobenius fixes one geometric component of that tuple's cover. The forward direction holds since the geometric components of the smooth cover are disjoint. For the reverse, a fixed component descends to a genus-five geometrically connected curve over \(\mathbb F_p\); its point count is at least \(p+1-10\sqrt p>0\). This replaces the naive genus-129 bound for three arbitrary degree-four covers. It does **not** say only primes up to 100 matter: large primes can still exclude a tuple by permuting all components without a fixed point. The unresolved step is to compute the simultaneous component action uniformly in the width parameters, or to combine it with another obstruction.

## Exact companion sieve experiment

For rank-certified quotient groups, choose one mask representing a rational point modulo twice the group. At each prime enumerate the projective points on \(C\), taking the tuple of quotient images of the **same** point. Keep a mask tuple only when it occurs modulo the doubles at that prime. Intersect these sets across primes. Maps use the regular extensions at poles (send to infinity), and points with \(t=0\) map to \((0,0)\). This is stronger as a sieve operation than intersecting independent lists of points on the quotient curves.

At 81/11, two quotient bases were certified. The joint sieve reduced 3840 mask tuples to 14 through \(p=113\) (final strict reduction at 67), not to zero. At 81/41 it retained 32. Four zero outputs at 41/11, 61/16, 71/11 and 101/11 reproduce previously excluded ratios; this is not a new exclusion at those ratios. Only ratios with actual certified available generators entered the test; other cases remain unclassified.
